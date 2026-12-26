/-
  EssentialReads.lean
  ===================
  Lean 4.35.0 formalization of Theorem 9 (Exact Essential-Read Uniqueness
  Under Pointwise `PartialCertifier` Constraints and Arbitrary-Table Boundary):

  For any partial reading `ρ : List Val3`, winning bloc count `m : Nat`,
  `mode : Mode`, `cert : SubsetCert m`, and deterministic evaluator
  `f : List Bool → α` (`[DecidableEq α]`) over `cs := consistentCompletions mode cert ρ`:

  1. Coordinatewise AND (`bitAnd x y`) closes `consistentCompletions mode cert ρ`.
  2. Source-first clearing path (`dissenters ≥ m` -> certified nested winner `idx`
     -> remaining winners `< m`) keeps every intermediate completion inside
     `consistentCompletions mode cert ρ`, connecting any `x, y ∈ cs` via `bitAnd x y`
     using only single-coordinate flips at indices where `x` and `y` disagree.
  3. Necessity: every resolving subset `M` contains every index in `essentialIndices f ρ cs`.
  4. Sufficiency: `essentialIndices f ρ cs` resolves `f` on `cs`.
  5. Exact Uniqueness: whenever `cs ≠ []`, BOTH `minResolvingSubsets f ρ cs` AND
     `inclusionMinimalResolvingSubsets f ρ cs` equal `some [essentialIndices f ρ cs]`
     (and analogously for `minResolvingSubsetsMarks` under `certifiedNested idx`,
     with `essentialIndices f ρ cs = []` whenever `f` is constant on `cs`).
  6. Arbitrary-Table Counterexample: on the 2-row table `{00, 11}` with `f(τ) = τ₀`,
     `essentialIndices = []` fails to resolve `f`, while `[0]` and `[1]` both resolve
     and both `minResolvingSubsets` and `inclusionMinimalResolvingSubsets` equal
     `some [[0], [1]]`, proving why Theorem 9 depends on pointwise implication guards
     and why the generic list routines in `PartialCertifier` remain necessary for
     arbitrary finite tables.

  Core Lean 4 only; depends only on `PartialCertifier` (and transitively `MarksCore`).
  Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/
import PartialCertifier

namespace MarksIdentifiability

/-! ### Coordinatewise AND, One-Bit Neighbors, and Computable `essentialIndices` -/

/-- Coordinatewise Boolean conjunction (`x ∧ y`) of two total readings. -/
def bitAnd (x y : List Bool) : List Bool :=
  List.zipWith (· && ·) x y

/-- Pointwise order `z ≤ x`: equal lengths and every `true` bit in `z` is `true` in `x`. -/
def bitLe (z x : List Bool) : Prop :=
  z.length = x.length ∧ ∀ i, z.getD i false = true → x.getD i false = true

/-- Two Boolean vectors of equal length that differ at index `i` and nowhere else. -/
def differsOnlyAt (i : Nat) (τ1 τ2 : List Bool) : Prop :=
  τ1.length = τ2.length ∧
  τ1.getD i false ≠ τ2.getD i false ∧
  ∀ j, j ≠ i → τ1.getD j false = τ2.getD j false

/-- Computable 0→1 single-bit flip check matching `essential_reads.py`:
    `i` is essential if some `τ ∈ cs` has bit `i = false`, flipping bit `i` to `true`
    remains in `cs`, and `f` changes value across that single-bit edge. -/
def isEssentialFlipB {α : Type} [DecidableEq α] (f : List Bool → α)
    (cs : List (List Bool)) (i : Nat) : Bool :=
  cs.any (fun τ =>
    !(τ.getD i false) &&
    cs.contains (τ.set i true) &&
    decide (f τ ≠ f (τ.set i true)))

/-- The exact list of essential unknown indices for `f` on `cs`, preserving the
    strictly ascending order of `unknownIndices ρ`. -/
def essentialIndices {α : Type} [DecidableEq α] (f : List Bool → α)
    (ρ : List Val3) (cs : List (List Bool)) : List Nat :=
  (unknownIndices ρ).filter (isEssentialFlipB f cs)

/-- A chain in `cs` from `a` to `c` whose every edge flips a single coordinate `i`
    where the outer endpoints `x` and `y` disagree. -/
inductive OneBitPath (cs : List (List Bool)) (x y : List Bool) : List Bool → List Bool → Prop where
  | refl {a : List Bool} (ha : a ∈ cs) : OneBitPath cs x y a a
  | step {a b c : List Bool} {i : Nat}
      (ha : a ∈ cs) (hdiff : differsOnlyAt i a b) (hxy : x.getD i false ≠ y.getD i false)
      (hrest : OneBitPath cs x y b c) : OneBitPath cs x y a c

/-- Sequentially clear each index `i ∈ idxs` where `cur[i] = true` and `z[i] = false`. -/
def clearAll (z : List Bool) (cur : List Bool) : List Nat → List Bool
  | [] => cur
  | i :: rest =>
    let nxt := if cur.getD i false && !(z.getD i false) then cur.set i false else cur
    clearAll z nxt rest

/-! ### Auxiliary List, Bit, and Consistency Lemmas -/

private theorem getD_eq_false_of_ge (xs : List Bool) (i : Nat) (hi : xs.length ≤ i) :
    xs.getD i false = false := by
  simp [List.getD, List.getElem?_eq_none hi]

private theorem lt_of_getD_true (xs : List Bool) (i : Nat) (h : xs.getD i false = true) :
    i < xs.length := by
  by_cases hlt : i < xs.length
  · exact hlt
  · exfalso
    have hf := getD_eq_false_of_ge xs i (Nat.le_of_not_lt hlt)
    rw [h] at hf; cases hf

private theorem list_bool_ext (xs ys : List Bool)
    (hlen : xs.length = ys.length)
    (hget : ∀ i, xs.getD i false = ys.getD i false) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      have h0 : a = b := by
        have := hget 0
        simpa [List.getD] using this
      have htail : as = bs := ih bs (by simpa using hlen) (fun i => by
        have := hget (i + 1)
        simpa [List.getD] using this)
      rw [h0, htail]

private theorem getD_set_eq (xs : List Bool) (i : Nat) (b : Bool) (hi : i < xs.length) :
    (xs.set i b).getD i false = b := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => simp [List.set, List.getD]
    | succ i' =>
      simp only [List.set, List.getD, List.getElem?_cons_succ]
      exact ih i' (by simpa using hi)

private theorem getD_set_ne (xs : List Bool) (i j : Nat) (b : Bool) (hne : j ≠ i) :
    (xs.set i b).getD j false = xs.getD j false := by
  induction xs generalizing i j with
  | nil => simp [List.set]
  | cons a as ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ j' => simp [List.set, List.getD]
    | succ i' =>
      cases j with
      | zero => simp [List.set, List.getD]
      | succ j' =>
        simp only [List.set, List.getD, List.getElem?_cons_succ]
        exact ih i' j' (fun h => hne (congrArg Nat.succ h))

private theorem getD_bitAnd (x y : List Bool) (hlen : x.length = y.length) (i : Nat) :
    (bitAnd x y).getD i false = (x.getD i false && y.getD i false) := by
  induction x generalizing y i with
  | nil =>
    cases y with
    | nil => simp [bitAnd, List.getD]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases y with
    | nil => simp at hlen
    | cons b bs =>
      cases i with
      | zero => simp [bitAnd, List.getD]
      | succ i' =>
        simp only [bitAnd, List.zipWith_cons_cons, List.getD, List.getElem?_cons_succ]
        exact ih bs (by simpa using hlen) i'

private theorem length_bitAnd (x y : List Bool) (hlen : x.length = y.length) :
    (bitAnd x y).length = x.length := by
  simp [bitAnd, hlen]

private theorem agreesWith_length (ρ : List Val3) (τ : List Bool)
    (h : agreesWith ρ τ = true) : τ.length = ρ.length := by
  induction ρ generalizing τ with
  | nil =>
    cases τ with
    | nil => rfl
    | cons _ _ => simp [agreesWith] at h
  | cons v vs ih =>
    cases τ with
    | nil => simp [agreesWith] at h
    | cons b bs =>
      simp only [agreesWith, Bool.and_eq_true] at h
      simp [ih bs h.2]

private theorem agreesWith_sandwich (ρ : List Val3) (x z τ : List Bool)
    (hx : agreesWith ρ x = true) (hz : agreesWith ρ z = true)
    (hlen : τ.length = ρ.length)
    (hlo : ∀ i, z.getD i false = true → τ.getD i false = true)
    (hhi : ∀ i, τ.getD i false = true → x.getD i false = true) :
    agreesWith ρ τ = true := by
  induction ρ generalizing x z τ with
  | nil =>
    cases τ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons v vs ih =>
    cases x with
    | nil => simp [agreesWith] at hx
    | cons bx xs =>
      cases z with
      | nil => simp [agreesWith] at hz
      | cons bz zs =>
        cases τ with
        | nil => simp at hlen
        | cons bt ts =>
          simp only [agreesWith, Bool.and_eq_true] at hx hz ⊢
          constructor
          · cases v with
            | unknown => rfl
            | grant =>
              have hbz : bz = true := by cases bz <;> simp [agreesVal3] at hz ⊢
              have hbt : bt = true := by
                have := hlo 0
                simpa [List.getD, hbz] using this
              simp [agreesVal3, hbt]
            | deny =>
              have hbx : bx = false := by cases bx <;> simp [agreesVal3] at hx ⊢
              have hbt : bt = false := by
                cases hbtv : bt
                · rfl
                · have := hhi 0
                  simp [List.getD, hbtv, hbx] at this
              simp [agreesVal3, hbt]
          · apply ih xs zs ts hx.2 hz.2 (by simpa using hlen)
            · intro i hi
              have := hlo (i + 1)
              simpa [List.getD] using this hi
            · intro i hi
              have := hhi (i + 1)
              simpa [List.getD] using this hi

private theorem agreesWith_bitAnd (ρ : List Val3) (x y : List Bool)
    (hx : agreesWith ρ x = true) (hy : agreesWith ρ y = true) :
    agreesWith ρ (bitAnd x y) = true := by
  induction ρ generalizing x y with
  | nil =>
    cases x with
    | nil =>
      cases y with
      | nil => rfl
      | cons _ _ => simp [agreesWith] at hy
    | cons _ _ => simp [agreesWith] at hx
  | cons v vs ih =>
    cases x with
    | nil => simp [agreesWith] at hx
    | cons bx xs =>
      cases y with
      | nil => simp [agreesWith] at hy
      | cons by_ ys =>
        simp only [agreesWith, Bool.and_eq_true, bitAnd, List.zipWith_cons_cons] at hx hy ⊢
        constructor
        · cases v <;> cases bx <;> cases by_ <;> simp [agreesVal3] at hx hy ⊢
        · exact ih xs ys hx.2 hy.2

private theorem winAllTrue_iff (m : Nat) (τ : List Bool) :
    winAllTrue m τ = true ↔ ∀ j, j < m → j < τ.length → τ.getD j false = true := by
  unfold winAllTrue
  induction m generalizing τ with
  | zero => simp
  | succ m' ih =>
    cases τ with
    | nil => simp
    | cons b bs =>
      simp only [List.take_succ_cons, List.all_cons, id_eq, Bool.and_eq_true, ih,
        List.length_cons]
      constructor
      · rintro ⟨rfl, hrest⟩ j hjm hjlen
        cases j with
        | zero => simp [List.getD]
        | succ j' =>
          simpa [List.getD] using hrest j' (by omega) (by omega)
      · intro hall
        refine ⟨?_, fun j' hj'm hj'len => ?_⟩
        · simpa [List.getD] using hall 0 (by omega) (by omega)
        · simpa [List.getD] using hall (j' + 1) (by omega) (by omega)

private theorem dissAnyTrue_iff (m : Nat) (τ : List Bool) :
    dissAnyTrue m τ = true ↔ ∃ j, m ≤ j ∧ j < τ.length ∧ τ.getD j false = true := by
  unfold dissAnyTrue
  induction m generalizing τ with
  | zero =>
    simp only [List.drop_zero, Nat.zero_le, true_and]
    induction τ with
    | nil => simp
    | cons b bs ih =>
      simp only [List.any_cons, id_eq, Bool.or_eq_true, ih, List.length_cons]
      constructor
      · rintro (rfl | ⟨j, hjlen, hget⟩)
        · exact ⟨0, by omega, by simp [List.getD]⟩
        · exact ⟨j + 1, by omega, by simpa [List.getD] using hget⟩
      · rintro ⟨j, hjlen, hget⟩
        cases j with
        | zero => left; simpa [List.getD] using hget
        | succ j' => right; exact ⟨j', by omega, by simpa [List.getD] using hget⟩
  | succ m' ih =>
    cases τ with
    | nil => simp
    | cons b bs =>
      simp only [List.drop_succ_cons, ih, List.length_cons]
      constructor
      · rintro ⟨j, hjm, hjlen, hget⟩
        exact ⟨j + 1, by omega, by omega, by simpa [List.getD] using hget⟩
      · rintro ⟨j, hjm, hjlen, hget⟩
        cases j with
        | zero => omega
        | succ j' => exact ⟨j', by omega, by omega, by simpa [List.getD] using hget⟩

private theorem dissAnyTrue_false_of_le (m : Nat) (τ1 τ2 : List Bool)
    (hle : bitLe τ1 τ2) (hfalse : dissAnyTrue m τ2 = false) :
    dissAnyTrue m τ1 = false := by
  cases h : dissAnyTrue m τ1
  · rfl
  · exfalso
    rcases (dissAnyTrue_iff m τ1).mp h with ⟨j, hjm, hjlen, hget⟩
    have hlen_eq : τ1.length = τ2.length := hle.1
    have h2 : dissAnyTrue m τ2 = true :=
      (dissAnyTrue_iff m τ2).mpr ⟨j, hjm, by omega, hle.2 j hget⟩
    rw [hfalse] at h2
    cases h2

/-! ### Theorem 9(a): Coordinatewise-AND Closure of `consistentCompletions` -/

/-- T9(a): `consistentCompletions mode cert ρ` is closed under coordinatewise AND (`bitAnd`). -/
theorem bitAnd_mem_consistentCompletions {m : Nat} (mode : Mode) (cert : SubsetCert m)
    (ρ : List Val3) (x y : List Bool)
    (hx : x ∈ consistentCompletions mode cert ρ)
    (hy : y ∈ consistentCompletions mode cert ρ) :
    bitAnd x y ∈ consistentCompletions mode cert ρ := by
  rw [mem_consistentCompletions_iff] at hx hy ⊢
  rcases hx with ⟨hxag, hxcon⟩
  rcases hy with ⟨hyag, hycon⟩
  have hlenx : x.length = ρ.length := agreesWith_length ρ x hxag
  have hleny : y.length = ρ.length := agreesWith_length ρ y hyag
  have hxy : x.length = y.length := by omega
  have hlenz : (bitAnd x y).length = x.length := length_bitAnd x y hxy
  refine ⟨agreesWith_bitAnd ρ x y hxag hyag, ?_⟩
  simp only [isConsistent, Bool.and_eq_true] at hxcon hycon ⊢
  have hwin_both : winAllTrue m x = true → winAllTrue m y = true → winAllTrue m (bitAnd x y) = true := by
    intro hwx hwy
    rw [winAllTrue_iff] at hwx hwy ⊢
    intro j hjm hjlen
    rw [getD_bitAnd x y hxy j]
    rw [hwx j hjm (by omega), hwy j hjm (by omega)]
    rfl
  constructor
  · cases mode with
    | unconstrained => rfl
    | monotoneFarEnd =>
      simp only [modeOk, Bool.or_eq_true, Bool.not_eq_true'] at hxcon hycon ⊢
      cases hd : dissAnyTrue m (bitAnd x y) with
      | false => left; rfl
      | true =>
        right
        rcases (dissAnyTrue_iff m (bitAnd x y)).mp hd with ⟨j, hjm, hjlen, hget⟩
        rw [getD_bitAnd x y hxy j, Bool.and_eq_true] at hget
        have hdx : dissAnyTrue m x = true :=
          (dissAnyTrue_iff m x).mpr ⟨j, hjm, by omega, hget.1⟩
        have hdy : dissAnyTrue m y = true :=
          (dissAnyTrue_iff m y).mpr ⟨j, hjm, by omega, hget.2⟩
        have hwx : winAllTrue m x = true := by
          rcases hxcon.1 with hfx | hwx
          · rw [hdx] at hfx; cases hfx
          · exact hwx
        have hwy : winAllTrue m y = true := by
          rcases hycon.1 with hfy | hwy
          · rw [hdy] at hfy; cases hfy
          · exact hwy
        exact hwin_both hwx hwy
  · cases cert with
    | certifiedNoSubset => rfl
    | uncertified => rfl
    | certifiedNested idx =>
      simp only [subsetOk, Bool.or_eq_true, Bool.not_eq_true'] at hxcon hycon ⊢
      cases hidx : (bitAnd x y).getD idx.val false with
      | false => left; rfl
      | true =>
        right
        rw [getD_bitAnd x y hxy idx.val, Bool.and_eq_true] at hidx
        have hwx : winAllTrue m x = true := by
          rcases hxcon.2 with hfx | hwx
          · rw [hidx.1] at hfx; cases hfx
          · exact hwx
        have hwy : winAllTrue m y = true := by
          rcases hycon.2 with hfy | hwy
          · rw [hidx.2] at hfy; cases hfy
          · exact hwy
        exact hwin_both hwx hwy

/-! ### Theorem 9(b): Source-First Clearing Path & Adjacent-Flip Connectivity -/

private theorem oneBitPath_trans {cs : List (List Bool)} {x y a b c : List Bool}
    (p1 : OneBitPath cs x y a b) (p2 : OneBitPath cs x y b c) :
    OneBitPath cs x y a c := by
  induction p1 with
  | refl _ => exact p2
  | step ha hdiff hxy _ ih => exact OneBitPath.step ha hdiff hxy (ih p2)

private theorem differsOnlyAt_symm {i : Nat} {a b : List Bool}
    (h : differsOnlyAt i a b) : differsOnlyAt i b a :=
  ⟨h.1.symm, Ne.symm h.2.1, fun j hj => (h.2.2 j hj).symm⟩

private theorem oneBitPath_end_mem {cs : List (List Bool)} {x y a b : List Bool}
    (p : OneBitPath cs x y a b) : b ∈ cs := by
  induction p with
  | refl ha => exact ha
  | step _ _ _ _ ih => exact ih

private theorem oneBitPath_symm {cs : List (List Bool)} {x y a b : List Bool}
    (p : OneBitPath cs x y a b) : OneBitPath cs x y b a := by
  induction p with
  | refl ha => exact OneBitPath.refl ha
  | @step a' b' c' i ha hdiff hxy hrest ih =>
    have hb : b' ∈ cs := by
      cases hrest with
      | refl hb => exact hb
      | step hb _ _ _ => exact hb
    exact oneBitPath_trans ih (OneBitPath.step hb (differsOnlyAt_symm hdiff) hxy (OneBitPath.refl ha))

private theorem oneBitPath_weaken_endpoints {cs : List (List Bool)} {x y x' y' a b : List Bool}
    (himp : ∀ i, x.getD i false ≠ y.getD i false → x'.getD i false ≠ y'.getD i false)
    (p : OneBitPath cs x y a b) : OneBitPath cs x' y' a b := by
  induction p with
  | refl ha => exact OneBitPath.refl ha
  | step ha hdiff hxy _ ih => exact OneBitPath.step ha hdiff (himp _ hxy) ih

private theorem clearAll_path {cs : List (List Bool)} {x z : List Bool}
    (P : List Bool → Prop)
    (hstep : ∀ cur i, cur ∈ cs → P cur → bitLe z cur → bitLe cur x →
      cur.getD i false = true → z.getD i false = false →
      cur.set i false ∈ cs ∧ P (cur.set i false))
    (idxs : List Nat) (cur : List Bool)
    (hcur : cur ∈ cs) (hP : P cur) (hzle : bitLe z cur) (hle : bitLe cur x)
    (hidxs : ∀ i ∈ idxs, True) :
    OneBitPath cs x z cur (clearAll z cur idxs) ∧
    clearAll z cur idxs ∈ cs ∧
    P (clearAll z cur idxs) ∧
    bitLe z (clearAll z cur idxs) ∧
    bitLe (clearAll z cur idxs) x ∧
    (∀ i ∈ idxs, (clearAll z cur idxs).getD i false = z.getD i false) ∧
    (∀ j, j ∉ idxs → (clearAll z cur idxs).getD j false = cur.getD j false) := by
  induction idxs generalizing cur with
  | nil =>
    refine ⟨OneBitPath.refl hcur, hcur, hP, hzle, hle, ?_, ?_⟩
    · intro i hi; simp at hi
    · intro j _; rfl
  | cons i rest ih =>
    simp only [clearAll]
    by_cases htrig : cur.getD i false = true ∧ z.getD i false = false
    · have hcond : (cur.getD i false && !(z.getD i false)) = true := by
        rw [htrig.1, htrig.2]; rfl
      rw [hcond]
      simp only [↓reduceIte]
      have hilt : i < cur.length := lt_of_getD_true cur i htrig.1
      have ⟨hnxt_mem, hnxt_P⟩ := hstep cur i hcur hP hzle hle htrig.1 htrig.2
      have hnxt_zle : bitLe z (cur.set i false) := by
        refine ⟨by simp [hzle.1], fun j hj => ?_⟩
        by_cases hji : j = i
        · subst hji; rw [htrig.2] at hj; cases hj
        · rw [getD_set_ne cur i j false hji]; exact hzle.2 j hj
      have hnxt_lex : bitLe (cur.set i false) x := by
        refine ⟨by simp [hle.1], fun j hj => ?_⟩
        by_cases hji : j = i
        · subst hji; rw [getD_set_eq cur j false hilt] at hj; cases hj
        · rw [getD_set_ne cur i j false hji] at hj; exact hle.2 j hj
      have hdiff : differsOnlyAt i cur (cur.set i false) := by
        refine ⟨by simp, ?_, fun j hji => (getD_set_ne cur i j false hji).symm⟩
        rw [htrig.1, getD_set_eq cur i false hilt]
        decide
      have hxz : x.getD i false ≠ z.getD i false := by
        rw [hle.2 i htrig.1, htrig.2]; decide
      have ⟨hpath, hmem, hPend, hzle_end, hlex_end, hclr, hkeep⟩ :=
        ih (cur.set i false) hnxt_mem hnxt_P hnxt_zle hnxt_lex (fun j hj => trivial)
      refine ⟨OneBitPath.step hcur hdiff hxz hpath, hmem, hPend, hzle_end, hlex_end, ?_, ?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hkr
        · by_cases hkin : k ∈ rest
          · exact hclr k hkin
          · rw [hkeep k hkin, getD_set_eq cur k false hilt, htrig.2]
        · exact hclr k hkr
      · intro j hj
        have hji : j ≠ i := fun h => hj (List.mem_cons.mpr (Or.inl h))
        have hjr : j ∉ rest := fun h => hj (List.mem_cons.mpr (Or.inr h))
        rw [hkeep j hjr, getD_set_ne cur i j false hji]
    · have hcond : (cur.getD i false && !(z.getD i false)) = false := by
        cases hc : cur.getD i false <;> cases hz : z.getD i false
        · rfl
        · rfl
        · exact False.elim (htrig ⟨hc, hz⟩)
        · rfl
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have heq_i : cur.getD i false = z.getD i false := by
        cases hc : cur.getD i false with
        | false =>
          cases hz : z.getD i false with
          | false => rfl
          | true =>
            have := hzle.2 i hz
            rw [hc] at this; cases this
        | true =>
          cases hz : z.getD i false with
          | false => exact False.elim (htrig ⟨hc, hz⟩)
          | true => rfl
      have ⟨hpath, hmem, hPend, hzle_end, hlex_end, hclr, hkeep⟩ :=
        ih cur hcur hP hzle hle (fun j hj => trivial)
      refine ⟨hpath, hmem, hPend, hzle_end, hlex_end, ?_, ?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hkr
        · by_cases hkin : k ∈ rest
          · exact hclr k hkin
          · rw [hkeep k hkin, heq_i]
        · exact hclr k hkr
      · intro j hj
        have hjr : j ∉ rest := fun h => hj (List.mem_cons.mpr (Or.inr h))
        exact hkeep j hjr

/-- T9(b1): Source-first clearing path from `x` down to `z ≤ x` inside `consistentCompletions`:
    clearing dissenters (`≥ m`), then any certified nested winner (`idx`), then remaining
    winners (`< m`) keeps every intermediate vector consistent and reaches `z`. -/
theorem source_first_clearing_path {m : Nat} (mode : Mode) (cert : SubsetCert m)
    (ρ : List Val3) (x z : List Bool)
    (hx : x ∈ consistentCompletions mode cert ρ)
    (hz : z ∈ consistentCompletions mode cert ρ)
    (hle : bitLe z x) :
    OneBitPath (consistentCompletions mode cert ρ) x z x z := by
  have hx_parts := (mem_consistentCompletions_iff mode cert ρ x).mp hx
  have hz_parts := (mem_consistentCompletions_iff mode cert ρ z).mp hz
  have hlenx : x.length = ρ.length := agreesWith_length ρ x hx_parts.1
  have hlenz : z.length = ρ.length := agreesWith_length ρ z hz_parts.1
  -- Phase 1: clear dissenting indices (i ≥ m)
  let dissIdxs := (List.range ρ.length).filter (fun i => decide (m ≤ i))
  have hstep1 : ∀ cur i,
      cur ∈ consistentCompletions mode cert ρ →
      (∀ k, k < m → cur.getD k false = x.getD k false) →
      bitLe z cur → bitLe cur x →
      cur.getD i false = true → z.getD i false = false →
      (m ≤ i) →
      cur.set i false ∈ consistentCompletions mode cert ρ ∧
      (∀ k, k < m → (cur.set i false).getD k false = x.getD k false) := by
    intro cur i hcur hwin hzc hcx hci hzi hmi
    have hcur_parts := (mem_consistentCompletions_iff mode cert ρ cur).mp hcur
    have hlenc : cur.length = ρ.length := agreesWith_length ρ cur hcur_parts.1
    have hwin_eq : ∀ k, k < m → (cur.set i false).getD k false = cur.getD k false :=
      fun k hkm => getD_set_ne cur i k false (by omega)
    have hwin_all_eq : winAllTrue m (cur.set i false) = winAllTrue m cur := by
      cases hw : winAllTrue m cur with
      | true =>
        rw [winAllTrue_iff] at hw ⊢
        intro k hkm hklen
        rw [hwin_eq k hkm]
        exact hw k hkm (by simpa using hklen)
      | false =>
        cases hw' : winAllTrue m (cur.set i false) with
        | false => rfl
        | true =>
          exfalso
          have hwt : winAllTrue m cur = true := by
            rw [winAllTrue_iff] at hw' ⊢
            intro k hkm hklen
            rw [← hwin_eq k hkm]
            exact hw' k hkm (by simpa using hklen)
          rw [hw] at hwt; cases hwt
    have hle_step : bitLe (cur.set i false) cur := by
      refine ⟨by simp, fun j hj => ?_⟩
      by_cases hji : j = i
      · subst hji
        have hilt : j < cur.length := lt_of_getD_true cur j hci
        rw [getD_set_eq cur j false hilt] at hj; cases hj
      · rw [getD_set_ne cur i j false hji] at hj; exact hj
    refine ⟨(mem_consistentCompletions_iff mode cert ρ _).mpr ⟨?_, ?_⟩,
            fun k hkm => by rw [hwin_eq k hkm, hwin k hkm]⟩
    · apply agreesWith_sandwich ρ x z (cur.set i false) hx_parts.1 hz_parts.1 (by simp [hlenc])
      · intro j hj
        by_cases hji : j = i
        · subst hji; rw [hzi] at hj; cases hj
        · rw [getD_set_ne cur i j false hji]; exact hzc.2 j hj
      · intro j hj
        exact hcx.2 j (hle_step.2 j hj)
    · have hc_ok := hcur_parts.2
      simp only [isConsistent, Bool.and_eq_true] at hc_ok ⊢
      constructor
      · cases mode with
        | unconstrained => rfl
        | monotoneFarEnd =>
          simp only [modeOk, Bool.or_eq_true, Bool.not_eq_true'] at hc_ok ⊢
          rcases hc_ok.1 with hd_f | hw_t
          · left; exact dissAnyTrue_false_of_le m (cur.set i false) cur hle_step hd_f
          · right; rw [hwin_all_eq, hw_t]
      · cases cert with
        | certifiedNoSubset => rfl
        | uncertified => rfl
        | certifiedNested idx =>
          simp only [subsetOk, Bool.or_eq_true, Bool.not_eq_true'] at hc_ok ⊢
          rw [getD_set_ne cur i idx.val false (by have := idx.isLt; omega), hwin_all_eq]
          exact hc_ok.2
  -- Restrict clearAll_path to dissIdxs by threading `m ≤ i` via a specialized induction on dissIdxs
  have hphase1 : ∃ τ1,
      OneBitPath (consistentCompletions mode cert ρ) x z x τ1 ∧
      τ1 ∈ consistentCompletions mode cert ρ ∧
      bitLe z τ1 ∧ bitLe τ1 x ∧
      (∀ i, m ≤ i → i < ρ.length → τ1.getD i false = z.getD i false) := by
    have hall_ge : ∀ i ∈ dissIdxs, m ≤ i := by
      intro i hi
      have := (List.mem_filter.mp hi).2
      simpa using this
    suffices h : ∀ (idxs : List Nat) (cur : List Bool),
        (∀ i ∈ idxs, m ≤ i) →
        cur ∈ consistentCompletions mode cert ρ →
        (∀ k, k < m → cur.getD k false = x.getD k false) →
        bitLe z cur → bitLe cur x →
        OneBitPath (consistentCompletions mode cert ρ) x z cur (clearAll z cur idxs) ∧
        clearAll z cur idxs ∈ consistentCompletions mode cert ρ ∧
        bitLe z (clearAll z cur idxs) ∧ bitLe (clearAll z cur idxs) x ∧
        (∀ i ∈ idxs, (clearAll z cur idxs).getD i false = z.getD i false) ∧
        (∀ j, j ∉ idxs → (clearAll z cur idxs).getD j false = cur.getD j false) by
      have ⟨hp, hmem, hzc, hcx, hclr, _⟩ :=
        h dissIdxs x hall_ge hx (fun _ _ => rfl) hle ⟨rfl, fun _ h => h⟩
      refine ⟨clearAll z x dissIdxs, hp, hmem, hzc, hcx, fun i hmi hilt => ?_⟩
      apply hclr i
      rw [List.mem_filter]
      exact ⟨List.mem_range.mpr hilt, by simpa using hmi⟩
    intro idxs
    induction idxs with
    | nil =>
      intro cur _ hcur _ hzc hcx
      exact ⟨OneBitPath.refl hcur, hcur, hzc, hcx, fun _ hi => by simp at hi, fun _ _ => rfl⟩
    | cons i rest ih =>
      intro cur hge hcur hwin hzc hcx
      have hmi : m ≤ i := hge i (by simp)
      have hrest_ge : ∀ j ∈ rest, m ≤ j := fun j hj => hge j (List.mem_cons_of_mem i hj)
      simp only [clearAll]
      by_cases htrig : cur.getD i false = true ∧ z.getD i false = false
      · have hcond : (cur.getD i false && !(z.getD i false)) = true := by
          rw [htrig.1, htrig.2]; rfl
        rw [hcond]
        simp only [↓reduceIte]
        have hilt : i < cur.length := lt_of_getD_true cur i htrig.1
        have ⟨hnxt_mem, hnxt_win⟩ := hstep1 cur i hcur hwin hzc hcx htrig.1 htrig.2 hmi
        have hnxt_zc : bitLe z (cur.set i false) := by
          refine ⟨by simp [hzc.1], fun j hj => ?_⟩
          by_cases hji : j = i
          · subst hji; rw [htrig.2] at hj; cases hj
          · rw [getD_set_ne cur i j false hji]; exact hzc.2 j hj
        have hnxt_cx : bitLe (cur.set i false) x := by
          refine ⟨by simp [hcx.1], fun j hj => ?_⟩
          by_cases hji : j = i
          · subst hji; rw [getD_set_eq cur j false hilt] at hj; cases hj
          · rw [getD_set_ne cur i j false hji] at hj; exact hcx.2 j hj
        have hdiff : differsOnlyAt i cur (cur.set i false) :=
          ⟨by simp, by rw [htrig.1, getD_set_eq cur i false hilt]; decide,
           fun j hji => (getD_set_ne cur i j false hji).symm⟩
        have hxz : x.getD i false ≠ z.getD i false := by
          rw [hcx.2 i htrig.1, htrig.2]; decide
        have ⟨hp, hmem, hzc2, hcx2, hclr, hkeep⟩ :=
          ih (cur.set i false) hrest_ge hnxt_mem hnxt_win hnxt_zc hnxt_cx
        refine ⟨OneBitPath.step hcur hdiff hxz hp, hmem, hzc2, hcx2, ?_, ?_⟩
        · intro k hk
          rcases List.mem_cons.mp hk with rfl | hkr
          · by_cases hkin : k ∈ rest
            · exact hclr k hkin
            · rw [hkeep k hkin, getD_set_eq cur k false hilt, htrig.2]
          · exact hclr k hkr
        · intro j hj
          have hji : j ≠ i := fun h => hj (List.mem_cons.mpr (Or.inl h))
          have hjr : j ∉ rest := fun h => hj (List.mem_cons.mpr (Or.inr h))
          rw [hkeep j hjr, getD_set_ne cur i j false hji]
      · have hcond : (cur.getD i false && !(z.getD i false)) = false := by
          cases hc : cur.getD i false <;> cases hzv : z.getD i false
          · rfl
          · rfl
          · exact False.elim (htrig ⟨hc, hzv⟩)
          · rfl
        rw [hcond]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have heq_i : cur.getD i false = z.getD i false := by
          cases hc : cur.getD i false with
          | false =>
            cases hzv : z.getD i false with
            | false => rfl
            | true => have := hzc.2 i hzv; rw [hc] at this; cases this
          | true =>
            cases hzv : z.getD i false with
            | false => exact False.elim (htrig ⟨hc, hzv⟩)
            | true => rfl
        have ⟨hp, hmem, hzc2, hcx2, hclr, hkeep⟩ := ih cur hrest_ge hcur hwin hzc hcx
        refine ⟨hp, hmem, hzc2, hcx2, ?_, ?_⟩
        · intro k hk
          rcases List.mem_cons.mp hk with rfl | hkr
          · by_cases hkin : k ∈ rest
            · exact hclr k hkin
            · rw [hkeep k hkin, heq_i]
          · exact hclr k hkr
        · intro j hj
          exact hkeep j (fun h => hj (List.mem_cons.mpr (Or.inr h)))
  rcases hphase1 with ⟨τ1, hp1, hτ1_mem, hzle1, hle1x, hτ1_diss⟩
  have hlen1 : τ1.length = ρ.length := by have := hzle1.1; omega
  -- Case split on `winAllTrue m z`
  cases hwz : winAllTrue m z with
  | true =>
    have hτ1_eq_z : τ1 = z := by
      apply list_bool_ext τ1 z (by omega)
      intro j
      by_cases hlt : j < ρ.length
      · by_cases hjm : j < m
        · have hzj : z.getD j false = true := (winAllTrue_iff m z).mp hwz j hjm (by omega)
          rw [hzj, hzle1.2 j hzj]
        · exact hτ1_diss j (Nat.le_of_not_lt hjm) hlt
      · rw [getD_eq_false_of_ge τ1 j (by omega), getD_eq_false_of_ge z j (by omega)]
    rw [hτ1_eq_z] at hp1
    exact hp1
  | false =>
    -- Since `winAllTrue m z = false` and `z` is consistent:
    -- (1) if `mode = monotoneFarEnd`, `dissAnyTrue m z = false`, hence `dissAnyTrue m τ1 = false`.
    have hmode_safe1 : mode = .monotoneFarEnd → dissAnyTrue m τ1 = false := by
      intro hmode
      subst hmode
      have hzcon := hz_parts.2
      simp only [isConsistent, modeOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        hwz, Bool.false_eq_true, or_false] at hzcon
      cases hd : dissAnyTrue m τ1 with
      | false => rfl
      | true =>
        exfalso
        rcases (dissAnyTrue_iff m τ1).mp hd with ⟨j, hjm, hjlen, hget⟩
        have hzj : z.getD j false = true := by
          rw [← hτ1_diss j hjm (by omega)]
          exact hget
        have hdz : dissAnyTrue m z = true := (dissAnyTrue_iff m z).mpr ⟨j, hjm, by omega, hzj⟩
        rw [hzcon.1] at hdz; cases hdz
    -- (2) Phase 2: if `cert = certifiedNested idx`, clear bit `idx.val`
    have hphase2 : ∃ τ2,
        OneBitPath (consistentCompletions mode cert ρ) x z τ1 τ2 ∧
        τ2 ∈ consistentCompletions mode cert ρ ∧
        bitLe z τ2 ∧ bitLe τ2 x ∧
        (mode = .monotoneFarEnd → dissAnyTrue m τ2 = false) ∧
        (∀ idx : Fin m, cert = .certifiedNested idx → τ2.getD idx.val false = false) := by
      cases cert with
      | certifiedNoSubset =>
        exact ⟨τ1, OneBitPath.refl hτ1_mem, hτ1_mem, hzle1, hle1x, hmode_safe1,
               fun _ h => by cases h⟩
      | uncertified =>
        exact ⟨τ1, OneBitPath.refl hτ1_mem, hτ1_mem, hzle1, hle1x, hmode_safe1,
               fun _ h => by cases h⟩
      | certifiedNested idx =>
        have hz_idx_f : z.getD idx.val false = false := by
          have hzcon := hz_parts.2
          simp only [isConsistent, subsetOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
            hwz, Bool.false_eq_true, or_false] at hzcon
          exact hzcon.2
        cases hτ1_idx : τ1.getD idx.val false with
        | false =>
          refine ⟨τ1, OneBitPath.refl hτ1_mem, hτ1_mem, hzle1, hle1x, hmode_safe1, ?_⟩
          intro idx' hceq
          injection hceq with hi
          subst hi
          exact hτ1_idx
        | true =>
          have hilt : idx.val < τ1.length := lt_of_getD_true τ1 idx.val hτ1_idx
          let τ2 := τ1.set idx.val false
          have hle21 : bitLe τ2 τ1 := by
            refine ⟨by simp [τ2], fun j hj => ?_⟩
            by_cases hji : j = idx.val
            · rw [hji] at hj; rw [getD_set_eq τ1 idx.val false hilt] at hj; cases hj
            · rw [getD_set_ne τ1 idx.val j false hji] at hj; exact hj
          have hzle2 : bitLe z τ2 := by
            refine ⟨by simp [τ2, hzle1.1], fun j hj => ?_⟩
            by_cases hji : j = idx.val
            · subst hji; rw [hz_idx_f] at hj; cases hj
            · rw [getD_set_ne τ1 idx.val j false hji]; exact hzle1.2 j hj
          have hle2x : bitLe τ2 x :=
            ⟨by simp [τ2, hle1x.1], fun j hj => hle1x.2 j (hle21.2 j hj)⟩
          have hmode_safe2 : mode = .monotoneFarEnd → dissAnyTrue m τ2 = false :=
            fun hm => dissAnyTrue_false_of_le m τ2 τ1 hle21 (hmode_safe1 hm)
          have hτ2_idx : τ2.getD idx.val false = false := getD_set_eq τ1 idx.val false hilt
          have hτ2_mem : τ2 ∈ consistentCompletions mode (.certifiedNested idx) ρ := by
            rw [mem_consistentCompletions_iff]
            refine ⟨agreesWith_sandwich ρ x z τ2 hx_parts.1 hz_parts.1 (by simp [τ2, hlen1]) hzle2.2 hle2x.2, ?_⟩
            simp only [isConsistent, Bool.and_eq_true]
            constructor
            · cases mode with
              | unconstrained => rfl
              | monotoneFarEnd => simp [modeOk, hmode_safe2 rfl]
            · dsimp only [subsetOk]; rw [hτ2_idx]; rfl
          have hdiff2 : differsOnlyAt idx.val τ1 τ2 :=
            ⟨by simp [τ2], by rw [hτ1_idx, hτ2_idx]; decide,
             fun j hji => (getD_set_ne τ1 idx.val j false hji).symm⟩
          have hxz2 : x.getD idx.val false ≠ z.getD idx.val false := by
            rw [hle1x.2 idx.val hτ1_idx, hz_idx_f]; decide
          refine ⟨τ2, OneBitPath.step hτ1_mem hdiff2 hxz2 (OneBitPath.refl hτ2_mem),
                  hτ2_mem, hzle2, hle2x, hmode_safe2, ?_⟩
          intro idx' hceq
          injection hceq with hi
          subst hi
          exact hτ2_idx
    rcases hphase2 with ⟨τ2, hp2, hτ2_mem, hzle2, hle2x, hmode_safe2, hsub_safe2⟩
    -- (3) Phase 3: clear all remaining coordinates (full `List.range ρ.length`)
    let P3 : List Bool → Prop := fun cur =>
      (mode = .monotoneFarEnd → dissAnyTrue m cur = false) ∧
      (∀ idx : Fin m, cert = .certifiedNested idx → cur.getD idx.val false = false)
    have hstep3 : ∀ cur i, cur ∈ consistentCompletions mode cert ρ → P3 cur →
        bitLe z cur → bitLe cur x → cur.getD i false = true → z.getD i false = false →
        cur.set i false ∈ consistentCompletions mode cert ρ ∧ P3 (cur.set i false) := by
      intro cur i hcur ⟨hm_s, hs_s⟩ hzc hcx hci hzi
      have hcur_parts := (mem_consistentCompletions_iff mode cert ρ cur).mp hcur
      have hlenc : cur.length = ρ.length := agreesWith_length ρ cur hcur_parts.1
      have hilt : i < cur.length := lt_of_getD_true cur i hci
      have hle_step : bitLe (cur.set i false) cur := by
        refine ⟨by simp, fun j hj => ?_⟩
        by_cases hji : j = i
        · subst hji; rw [getD_set_eq cur j false hilt] at hj; cases hj
        · rw [getD_set_ne cur i j false hji] at hj; exact hj
      have hm_s' : mode = .monotoneFarEnd → dissAnyTrue m (cur.set i false) = false :=
        fun hm => dissAnyTrue_false_of_le m (cur.set i false) cur hle_step (hm_s hm)
      have hs_s' : ∀ idx : Fin m, cert = .certifiedNested idx → (cur.set i false).getD idx.val false = false := by
        intro idx hc
        by_cases hji : idx.val = i
        · rw [hji]; exact getD_set_eq cur i false hilt
        · rw [getD_set_ne cur i idx.val false hji]; exact hs_s idx hc
      refine ⟨(mem_consistentCompletions_iff mode cert ρ _).mpr ⟨?_, ?_⟩, ⟨hm_s', hs_s'⟩⟩
      · apply agreesWith_sandwich ρ x z (cur.set i false) hx_parts.1 hz_parts.1 (by simp [hlenc])
        · intro j hj
          by_cases hji : j = i
          · subst hji; rw [hzi] at hj; cases hj
          · rw [getD_set_ne cur i j false hji]; exact hzc.2 j hj
        · intro j hj
          exact hcx.2 j (hle_step.2 j hj)
      · simp only [isConsistent, Bool.and_eq_true]
        constructor
        · cases mode with
          | unconstrained => rfl
          | monotoneFarEnd => simp [modeOk, hm_s' rfl]
        · cases cert with
          | certifiedNoSubset => rfl
          | uncertified => rfl
          | certifiedNested idx => dsimp only [subsetOk]; rw [hs_s' idx rfl]; rfl
    have ⟨hp3, _, _, hzle3, _, hclr3, _⟩ :=
      clearAll_path P3 hstep3 (List.range ρ.length) τ2 hτ2_mem ⟨hmode_safe2, hsub_safe2⟩
        hzle2 hle2x (fun _ _ => trivial)
    have hτ3_eq_z : clearAll z τ2 (List.range ρ.length) = z := by
      apply list_bool_ext _ z (by have := hzle3.1; omega)
      intro j
      by_cases hlt : j < ρ.length
      · exact hclr3 j (List.mem_range.mpr hlt)
      · have hlen3 : (clearAll z τ2 (List.range ρ.length)).length = ρ.length := by
          have := hzle3.1; omega
        rw [getD_eq_false_of_ge _ j (by omega), getD_eq_false_of_ge z j (by omega)]
    rw [hτ3_eq_z] at hp3
    exact oneBitPath_trans hp1 (oneBitPath_trans hp2 hp3)

/-- T9(b2): Any two completions `x, y ∈ consistentCompletions mode cert ρ` are joined by a
    single-bit-flip path inside `consistentCompletions mode cert ρ` changing only coordinates
    where `x` and `y` disagree (routed through `bitAnd x y`). -/
theorem consistentCompletions_adjacent_path {m : Nat} (mode : Mode) (cert : SubsetCert m)
    (ρ : List Val3) (x y : List Bool)
    (hx : x ∈ consistentCompletions mode cert ρ)
    (hy : y ∈ consistentCompletions mode cert ρ) :
    OneBitPath (consistentCompletions mode cert ρ) x y x y := by
  have hxag := ((mem_consistentCompletions_iff mode cert ρ x).mp hx).1
  have hyag := ((mem_consistentCompletions_iff mode cert ρ y).mp hy).1
  have hlenx := agreesWith_length ρ x hxag
  have hleny := agreesWith_length ρ y hyag
  have hxy : x.length = y.length := by omega
  let z := bitAnd x y
  have hz : z ∈ consistentCompletions mode cert ρ :=
    bitAnd_mem_consistentCompletions mode cert ρ x y hx hy
  have hzx : bitLe z x := by
    refine ⟨length_bitAnd x y hxy, fun i hi => ?_⟩
    rw [getD_bitAnd x y hxy i, Bool.and_eq_true] at hi
    exact hi.1
  have hzy : bitLe z y := by
    refine ⟨by rw [length_bitAnd x y hxy, hxy], fun i hi => ?_⟩
    rw [getD_bitAnd x y hxy i, Bool.and_eq_true] at hi
    exact hi.2
  have hpxz := source_first_clearing_path mode cert ρ x z hx hz hzx
  have hpyz := source_first_clearing_path mode cert ρ y z hy hz hzy
  have hpxz' : OneBitPath (consistentCompletions mode cert ρ) x y x z :=
    oneBitPath_weaken_endpoints (fun i hne heq => by
      apply hne
      rw [getD_bitAnd x y hxy i, heq, Bool.and_self]) hpxz
  have hpyz' : OneBitPath (consistentCompletions mode cert ρ) x y y z :=
    oneBitPath_weaken_endpoints (fun i hne heq => by
      apply hne
      rw [getD_bitAnd x y hxy i, ← heq, Bool.and_self]) hpyz
  exact oneBitPath_trans hpxz' (oneBitPath_symm hpyz')

/-! ### Theorem 9(c)–(e): Characterization, Necessity, Sufficiency, and Uniqueness -/

/-- T9(c0): Computable `essentialIndices f ρ cs` matches the exact mathematical
    single-coordinate flip definition whenever all rows in `cs` have length `ρ.length`. -/
theorem mem_essentialIndices_iff {α : Type} [DecidableEq α]
    (f : List Bool → α) (ρ : List Val3) (cs : List (List Bool))
    (hlen : ∀ τ ∈ cs, τ.length = ρ.length) (i : Nat) :
    i ∈ essentialIndices f ρ cs ↔
      i ∈ unknownIndices ρ ∧
      ∃ τ1 ∈ cs, ∃ τ2 ∈ cs, differsOnlyAt i τ1 τ2 ∧ f τ1 ≠ f τ2 := by
  unfold essentialIndices isEssentialFlipB
  rw [List.mem_filter]
  have hlt_of_u : ∀ k ∈ unknownIndices ρ, k < ρ.length := by
    have aux : ∀ (base : Nat) (l : List Val3) (k : Nat),
        k ∈ unknownIndicesAux base l → k < base + l.length := by
      intro base l
      induction l generalizing base with
      | nil => intro k hk; simp [unknownIndicesAux] at hk
      | cons v vs ih =>
        intro k hk
        cases v <;> simp only [unknownIndicesAux, List.mem_cons, List.length_cons] at hk ⊢
        · have := ih (base + 1) k hk; omega
        · have := ih (base + 1) k hk; omega
        · rcases hk with rfl | hkr
          · omega
          · have := ih (base + 1) k hkr; omega
    intro k hk
    have := aux 0 ρ k hk
    omega
  constructor
  · rintro ⟨hu, hany⟩
    refine ⟨hu, ?_⟩
    rw [List.any_eq_true] at hany
    rcases hany with ⟨τ, hτ, hcond⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hbit0, hset_mem⟩, hne⟩
    have hilt : i < τ.length := by rw [hlen τ hτ]; exact hlt_of_u i hu
    refine ⟨τ, hτ, τ.set i true, hset_mem, ?_, hne⟩
    refine ⟨by simp, ?_, fun j hji => (getD_set_ne τ i j true hji).symm⟩
    rw [hbit0, getD_set_eq τ i true hilt]
    decide
  · rintro ⟨hu, τ1, h1, τ2, h2, hdiff, hne⟩
    refine ⟨hu, ?_⟩
    rw [List.any_eq_true]
    have hlen1 : τ1.length = ρ.length := hlen τ1 h1
    have hlen2 : τ2.length = ρ.length := hlen τ2 h2
    have hilt : i < ρ.length := hlt_of_u i hu
    cases hb1 : τ1.getD i false with
    | false =>
      have hb2 : τ2.getD i false = true := by
        cases h : τ2.getD i false
        · exact False.elim (hdiff.2.1 (by rw [hb1, h]))
        · rfl
      have hset_eq : τ1.set i true = τ2 := by
        apply list_bool_ext (τ1.set i true) τ2 (by simp [hlen1, hlen2])
        intro j
        by_cases hji : j = i
        · subst hji; rw [getD_set_eq τ1 j true (by omega), hb2]
        · rw [getD_set_ne τ1 i j true hji]; exact hdiff.2.2 j hji
      refine ⟨τ1, h1, ?_⟩
      rw [hb1, hset_eq]
      simp [h2, hne]
    | true =>
      have hb2 : τ2.getD i false = false := by
        cases h : τ2.getD i false
        · rfl
        · exact False.elim (hdiff.2.1 (by rw [hb1, h]))
      have hset_eq : τ2.set i true = τ1 := by
        apply list_bool_ext (τ2.set i true) τ1 (by simp [hlen1, hlen2])
        intro j
        by_cases hji : j = i
        · subst hji; rw [getD_set_eq τ2 j true (by omega), hb1]
        · rw [getD_set_ne τ2 i j true hji]; exact (hdiff.2.2 j hji).symm
      refine ⟨τ2, h2, ?_⟩
      rw [hb2, hset_eq]
      simp [h1, Ne.symm hne]

/-- T9(c): **Necessity** — every resolving subset `M` of `f` over `cs` must contain
    every index in `essentialIndices f ρ cs`. -/
theorem essentialIndices_subset_of_resolves {α : Type} [DecidableEq α]
    (f : List Bool → α) (ρ : List Val3) (cs : List (List Bool)) (M : List Nat)
    (hlen : ∀ τ ∈ cs, τ.length = ρ.length)
    (hres : resolvesB f cs M = true) :
    ∀ i ∈ essentialIndices f ρ cs, i ∈ M := by
  intro i hi
  have ⟨_, τ1, h1, τ2, h2, hdiff, hne⟩ := (mem_essentialIndices_iff f ρ cs hlen i).mp hi
  by_cases hin : i ∈ M
  · exact hin
  · exfalso
    have heq : f τ1 = f τ2 := (resolvesB_iff f cs M).mp hres τ1 h1 τ2 h2 (fun j hj =>
      hdiff.2.2 j (fun hji => hin (hji ▸ hj)))
    exact hne heq

private theorem unknown_of_agreesWith_diff (ρ : List Val3) (τ1 τ2 : List Bool) (i : Nat)
    (h1 : agreesWith ρ τ1 = true) (h2 : agreesWith ρ τ2 = true)
    (hneq : τ1.getD i false ≠ τ2.getD i false) :
    i ∈ unknownIndices ρ := by
  have aux : ∀ (base : Nat) (l : List Val3) (a b : List Bool) (k : Nat),
      agreesWith l a = true → agreesWith l b = true →
      a.getD k false ≠ b.getD k false →
      (base + k) ∈ unknownIndicesAux base l := by
    intro base l
    induction l generalizing base with
    | nil =>
      intro a b k ha hb hne
      cases a <;> cases b <;> simp [agreesWith] at ha hb
      simp [List.getD] at hne
    | cons v vs ih =>
      intro a b k ha hb hne
      cases a with
      | nil => simp [agreesWith] at ha
      | cons ba as =>
        cases b with
        | nil => simp [agreesWith] at hb
        | cons bb bs =>
          simp only [agreesWith, Bool.and_eq_true] at ha hb
          cases k with
          | zero =>
            simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hne
            cases v with
            | grant => cases ba <;> cases bb <;> simp [agreesVal3] at ha hb hne
            | deny => cases ba <;> cases bb <;> simp [agreesVal3] at ha hb hne
            | unknown => simp [unknownIndicesAux]
          | succ k' =>
            simp only [List.getD, List.getElem?_cons_succ] at hne
            have hrec := ih (base + 1) as bs k' ha.2 hb.2 hne
            have hshift : base + (k' + 1) = (base + 1) + k' := by omega
            rw [hshift]
            cases v <;> simp [unknownIndicesAux, hrec]
  have := aux 0 ρ τ1 τ2 i h1 h2 hneq
  simpa [unknownIndices] using this

/-- T9(d): **Sufficiency** — `essentialIndices f ρ (consistentCompletions mode cert ρ)`
    resolves `f` over `consistentCompletions mode cert ρ`. -/
theorem resolvesB_essentialIndices {α : Type} [DecidableEq α] {m : Nat}
    (mode : Mode) (cert : SubsetCert m) (f : List Bool → α) (ρ : List Val3) :
    resolvesB f (consistentCompletions mode cert ρ)
      (essentialIndices f ρ (consistentCompletions mode cert ρ)) = true := by
  let cs := consistentCompletions mode cert ρ
  have hlen : ∀ τ ∈ cs, τ.length = ρ.length := fun τ hτ =>
    agreesWith_length ρ τ ((mem_consistentCompletions_iff mode cert ρ τ).mp hτ).1
  rw [resolvesB_iff]
  intro x hx y hy hagree
  have hpath := consistentCompletions_adjacent_path mode cert ρ x y hx hy
  suffices hconst : ∀ a b, OneBitPath cs x y a b → f a = f b from hconst x y hpath
  intro a b hp
  induction hp with
  | refl _ => rfl
  | @step a' b' c' i ha' hdiff hxy hrest ih =>
    have hb' : b' ∈ cs := by
      cases hrest with
      | refl hb => exact hb
      | step hb _ _ _ => exact hb
    have hnotE : i ∉ essentialIndices f ρ cs := fun hi => hxy (hagree i hi)
    have hfa_fb : f a' = f b' := by
      by_cases heq : f a' = f b'
      · exact heq
      · exfalso
        have hu : i ∈ unknownIndices ρ :=
          unknown_of_agreesWith_diff ρ a' b' i
            ((mem_consistentCompletions_iff mode cert ρ a').mp ha').1
            ((mem_consistentCompletions_iff mode cert ρ b').mp hb').1
            hdiff.2.1
        have hiE : i ∈ essentialIndices f ρ cs :=
          (mem_essentialIndices_iff f ρ cs hlen i).mpr ⟨hu, a', ha', b', hb', hdiff, heq⟩
        exact hnotE hiE
    rw [hfa_fb, ih]

/-! ### List Ordering & Uniqueness Helpers for `powerSubsets (unknownIndices ρ)` -/

private theorem filter_mem_powerSubsets (U : List Nat) (p : Nat → Bool) :
    U.filter p ∈ powerSubsets U := by
  induction U with
  | nil => simp [powerSubsets]
  | cons x xs ih =>
    simp only [List.filter_cons, powerSubsets, List.mem_append, List.mem_map]
    cases p x with
    | false => left; exact ih
    | true => right; exact ⟨xs.filter p, ih, rfl⟩

/-- Strictly increasing predicate on `List Nat`. -/
private def StrictlySorted : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x < y) ∧ StrictlySorted xs

private theorem unknownIndicesAux_ge' (base : Nat) (l : List Val3) :
    ∀ x ∈ unknownIndicesAux base l, base ≤ x := by
  induction l generalizing base with
  | nil => intro x hx; simp [unknownIndicesAux] at hx
  | cons v vs ih =>
    intro x hx
    cases v <;> simp only [unknownIndicesAux, List.mem_cons] at hx
    · have := ih (base + 1) x hx; omega
    · have := ih (base + 1) x hx; omega
    · rcases hx with rfl | hxr
      · exact Nat.le_refl _
      · have := ih (base + 1) x hxr; omega

private theorem unknownIndicesAux_strictlySorted (base : Nat) (l : List Val3) :
    StrictlySorted (unknownIndicesAux base l) := by
  induction l generalizing base with
  | nil => trivial
  | cons v vs ih =>
    cases v <;> simp only [unknownIndicesAux]
    · exact ih (base + 1)
    · exact ih (base + 1)
    · refine ⟨fun y hy => ?_, ih (base + 1)⟩
      have := unknownIndicesAux_ge' (base + 1) vs y hy
      omega

private theorem unknownIndices_strictlySorted (ρ : List Val3) :
    StrictlySorted (unknownIndices ρ) :=
  unknownIndicesAux_strictlySorted 0 ρ

private theorem strictlySorted_of_mem_powerSubsets {U M : List Nat}
    (hU : StrictlySorted U) (hM : M ∈ powerSubsets U) :
    StrictlySorted M ∧ ∀ x ∈ M, x ∈ U := by
  induction U generalizing M with
  | nil =>
    simp [powerSubsets] at hM; subst hM; exact ⟨trivial, fun _ h => by simp at h⟩
  | cons a as ih =>
    simp only [powerSubsets, List.mem_append, List.mem_map] at hM
    rcases hM with h1 | ⟨s, hs, rfl⟩
    · have ⟨hss, hsub⟩ := ih hU.2 h1
      exact ⟨hss, fun x hx => List.mem_cons_of_mem a (hsub x hx)⟩
    · have ⟨hss, hsub⟩ := ih hU.2 hs
      refine ⟨⟨fun y hy => hU.1 y (hsub y hy), hss⟩, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (hsub x hxs)

private theorem strictlySorted_subset_length_le_and_eq {A B : List Nat}
    (hA : StrictlySorted A) (hB : StrictlySorted B)
    (hsub : ∀ x ∈ A, x ∈ B) :
    A.length ≤ B.length ∧ (B.length ≤ A.length → A = B) := by
  induction A generalizing B with
  | nil =>
    refine ⟨Nat.zero_le _, fun hle => ?_⟩
    cases B with
    | nil => rfl
    | cons _ _ => simp at hle
  | cons a as ih =>
    cases B with
    | nil =>
      exfalso
      have := hsub a (by simp)
      simp at this
    | cons b bs =>
      have hab : a ∈ b :: bs := hsub a (by simp)
      rcases List.mem_cons.mp hab with rfl | h_in_bs
      · have hsub_tail : ∀ x ∈ as, x ∈ bs := by
          intro x hx
          have hxin := hsub x (List.mem_cons_of_mem a hx)
          rcases List.mem_cons.mp hxin with rfl | hxb
          · have hlt := hA.1 x hx; omega
          · exact hxb
        have ⟨hlen, heq⟩ := ih hA.2 hB.2 hsub_tail
        exact ⟨Nat.succ_le_succ hlen, fun hle => congrArg (a :: ·) (heq (Nat.le_of_succ_le_succ hle))⟩
      · have hba : b < a := hB.1 a h_in_bs
        have hsub_bs : ∀ x ∈ a :: as, x ∈ bs := by
          intro x hx
          have hxin := hsub x hx
          rcases List.mem_cons.mp hxin with rfl | hxb
          · rcases List.mem_cons.mp hx with rfl | hxas
            · omega
            · have := hA.1 x hxas; omega
          · exact hxb
        -- Apply induction on B: since `a :: as ⊆ bs`, `(a :: as).length ≤ bs.length < (b :: bs).length`!
        have hlt_len : (a :: as).length ≤ bs.length := by
          -- Sub-induction on `bs` via strong induction on `B.length`
          clear ih
          have gen : ∀ (L1 L2 : List Nat), StrictlySorted L1 → StrictlySorted L2 →
              (∀ x ∈ L1, x ∈ L2) → L1.length ≤ L2.length := by
            intro L1
            induction L1 with
            | nil => intro _ _ _ _; exact Nat.zero_le _
            | cons x1 xs1 ih1 =>
              intro L2 h1 h2 hs
              induction L2 with
              | nil => exfalso; exact List.not_mem_nil (hs x1 (by simp))
              | cons x2 xs2 ih2 =>
                rcases List.mem_cons.mp (hs x1 (by simp)) with rfl | hx1_in
                · have hs' : ∀ y ∈ xs1, y ∈ xs2 := by
                    intro y hy
                    rcases List.mem_cons.mp (hs y (List.mem_cons_of_mem x1 hy)) with rfl | hy2
                    · have := h1.1 y hy; omega
                    · exact hy2
                  exact Nat.succ_le_succ (ih1 xs2 h1.2 h2.2 hs')
                · have hx21 : x2 < x1 := h2.1 x1 hx1_in
                  have hs' : ∀ y ∈ x1 :: xs1, y ∈ xs2 := by
                    intro y hy
                    rcases List.mem_cons.mp (hs y hy) with rfl | hy2
                    · rcases List.mem_cons.mp hy with rfl | hy1
                      · omega
                      · have := h1.1 y hy1; omega
                    · exact hy2
                  exact Nat.le_trans (ih2 h2.2 hs') (Nat.le_succ _)
          exact gen (a :: as) bs hA hB.2 hsub_bs
        exact ⟨Nat.le_trans hlt_len (Nat.le_succ _), fun hle => by
          simp only [List.length_cons] at hlt_len hle; omega⟩

private theorem nodup_map_cons {α : Type} (a : α) (xs : List (List α))
    (hnd : xs.Nodup) : (xs.map (fun s => a :: s)).Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih hnd'⟩
    intro hin
    rcases List.mem_map.mp hin with ⟨t, ht, heq⟩
    injection heq with _ hteq
    exact hnot (hteq ▸ ht)

private theorem nodup_powerSubsets {U : List Nat} (hU : StrictlySorted U) :
    (powerSubsets U).Nodup := by
  induction U with
  | nil => simp [powerSubsets]
  | cons a as ih =>
    have hnd := ih hU.2
    simp only [powerSubsets, List.nodup_append]
    refine ⟨hnd, nodup_map_cons a _ hnd, ?_⟩
    · intro s1 hs1 s2 hs2
      rcases List.mem_map.mp hs2 with ⟨t, _, rfl⟩
      intro heq
      subst heq
      have hmem : a ∈ as := (strictlySorted_of_mem_powerSubsets hU.2 hs1).2 a (by simp)
      have := hU.1 a hmem
      omega

private theorem nodup_insertSortedLex {x : List Nat} {xs : List (List Nat)}
    (hx : x ∉ xs) (hnd : xs.Nodup) : (insertSortedLex x xs).Nodup := by
  induction xs with
  | nil => simp [insertSortedLex]
  | cons y ys ih =>
    simp only [insertSortedLex]
    split
    · exact List.nodup_cons.mpr ⟨hx, hnd⟩
    · have ⟨hy_not, hnd_ys⟩ := List.nodup_cons.mp hnd
      have hx_ne_y : x ≠ y := fun h => hx (by simp [h])
      have hx_not_ys : x ∉ ys := fun h => hx (List.mem_cons_of_mem y h)
      refine List.nodup_cons.mpr ⟨?_, ih hx_not_ys hnd_ys⟩
      intro hy_in
      -- Membership in `insertSortedLex x ys` is `y = x ∨ y ∈ ys`
      have aux : ∀ (a b : List Nat) (l : List (List Nat)), a ∈ insertSortedLex b l → a = b ∨ a ∈ l := by
        intro a b l
        induction l with
        | nil => intro h; simp [insertSortedLex] at h; exact Or.inl h
        | cons z zs ihz =>
          intro h
          simp only [insertSortedLex] at h
          split at h
          · rcases List.mem_cons.mp h with rfl | hz
            · exact Or.inl rfl
            · exact Or.inr hz
          · rcases List.mem_cons.mp h with rfl | hrec
            · exact Or.inr (by simp)
            · rcases ihz hrec with rfl | hzs
              · exact Or.inl rfl
              · exact Or.inr (List.mem_cons_of_mem z hzs)
      rcases aux y x ys hy_in with rfl | hys
      · exact hx_ne_y rfl
      · exact hy_not hys

private theorem nodup_sortLex {xs : List (List Nat)} (hnd : xs.Nodup) : (sortLex xs).Nodup := by
  induction xs with
  | nil => simp [sortLex]
  | cons x xs ih =>
    have ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    have hx_not_sort : x ∉ sortLex xs := by
      intro h
      have aux : ∀ (a : List Nat) (l : List (List Nat)), a ∈ sortLex l → a ∈ l := by
        intro a l
        induction l with
        | nil => intro h; simp [sortLex] at h
        | cons z zs ihz =>
          intro h
          simp only [sortLex] at h
          have ins : ∀ (u v : List Nat) (r : List (List Nat)), u ∈ insertSortedLex v r → u = v ∨ u ∈ r := by
            intro u v r
            induction r with
            | nil => intro hm; simp [insertSortedLex] at hm; exact Or.inl hm
            | cons w ws ihw =>
              intro hm; simp only [insertSortedLex] at hm
              split at hm
              · rcases List.mem_cons.mp hm with rfl | hr
                · exact Or.inl rfl
                · exact Or.inr hr
              · rcases List.mem_cons.mp hm with rfl | hr
                · exact Or.inr (by simp)
                · rcases ihw hr with rfl | hws
                  · exact Or.inl rfl
                  · exact Or.inr (List.mem_cons_of_mem w hws)
          rcases ins a z (sortLex zs) h with rfl | hzs
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem z (ihz hzs)
      exact hx_not (aux x xs h)
    exact nodup_insertSortedLex hx_not_sort (ih hnd_xs)

private theorem eq_singleton_of_nodup {α : Type} {ms : List α} {e : α}
    (hnd : ms.Nodup) (hne : ms ≠ []) (hall : ∀ x ∈ ms, x = e) : ms = [e] := by
  cases ms with
  | nil => contradiction
  | cons a rest =>
    have ha : a = e := hall a (by simp)
    subst ha
    cases rest with
    | nil => rfl
    | cons b bs =>
      exfalso
      have hb : b = a := hall b (by simp)
      subst hb
      have ⟨hnot, _⟩ := List.nodup_cons.mp hnd
      exact hnot (by simp)

/-- T9(e1): Whenever `consistentCompletions mode cert ρ` is nonempty, `minResolvingSubsets`
    equals `some [essentialIndices f ρ cs]` (unique minimum-cardinality resolving set). -/
theorem minResolvingSubsets_eq_essentialIndices {α : Type} [DecidableEq α] {m : Nat}
    (mode : Mode) (cert : SubsetCert m) (f : List Bool → α) (ρ : List Val3)
    (hne : consistentCompletions mode cert ρ ≠ []) :
    minResolvingSubsets f ρ (consistentCompletions mode cert ρ) =
      some [essentialIndices f ρ (consistentCompletions mode cert ρ)] := by
  let cs := consistentCompletions mode cert ρ
  let E := essentialIndices f ρ cs
  have hag : ∀ τ ∈ cs, agreesWith ρ τ = true := fun τ hτ =>
    ((mem_consistentCompletions_iff mode cert ρ τ).mp hτ).1
  have hlen : ∀ τ ∈ cs, τ.length = ρ.length := fun τ hτ => agreesWith_length ρ τ (hag τ hτ)
  have hU_ss : StrictlySorted (unknownIndices ρ) := unknownIndices_strictlySorted ρ
  have hE_pow : E ∈ powerSubsets (unknownIndices ρ) := filter_mem_powerSubsets (unknownIndices ρ) _
  have hE_ss : StrictlySorted E := (strictlySorted_of_mem_powerSubsets hU_ss hE_pow).1
  have hE_res : resolvesB f cs E = true := resolvesB_essentialIndices mode cert f ρ
  rcases minResolvingSubsets_complete_and_nonempty f ρ cs hne hag with ⟨ms, hms_eq, hms_ne, hms_iff⟩
  have hms_nd : ms.Nodup := by
    cases hcs : cs with
    | nil => exact False.elim (hne hcs)
    | cons w rest =>
      rw [hcs] at hms_eq
      simp only [minResolvingSubsets, Option.some.injEq] at hms_eq
      rw [← hms_eq]
      exact nodup_sortLex (((nodup_powerSubsets hU_ss).filter _).filter _)
  have hall_eq : ∀ M ∈ ms, M = E := by
    intro M hM
    rcases (hms_iff M).mp hM with ⟨hM_pow, hM_res, hM_min⟩
    have hM_ss : StrictlySorted M := (strictlySorted_of_mem_powerSubsets hU_ss hM_pow).1
    have hsub : ∀ i ∈ E, i ∈ M := essentialIndices_subset_of_resolves f ρ cs M hlen hM_res
    have hlen_le : M.length ≤ E.length := hM_min E hE_pow hE_res
    exact ((strictlySorted_subset_length_le_and_eq hE_ss hM_ss hsub).2 hlen_le).symm
  rw [hms_eq, eq_singleton_of_nodup hms_nd hms_ne hall_eq]

/-- T9(e2): Whenever `consistentCompletions mode cert ρ` is nonempty,
    `inclusionMinimalResolvingSubsets` ALSO equals `some [essentialIndices f ρ cs]`
    (unique inclusion-minimal resolving set). -/
theorem inclusionMinimalResolvingSubsets_eq_essentialIndices {α : Type} [DecidableEq α] {m : Nat}
    (mode : Mode) (cert : SubsetCert m) (f : List Bool → α) (ρ : List Val3)
    (hne : consistentCompletions mode cert ρ ≠ []) :
    inclusionMinimalResolvingSubsets f ρ (consistentCompletions mode cert ρ) =
      some [essentialIndices f ρ (consistentCompletions mode cert ρ)] := by
  let cs := consistentCompletions mode cert ρ
  let E := essentialIndices f ρ cs
  have hag : ∀ τ ∈ cs, agreesWith ρ τ = true := fun τ hτ =>
    ((mem_consistentCompletions_iff mode cert ρ τ).mp hτ).1
  have hlen : ∀ τ ∈ cs, τ.length = ρ.length := fun τ hτ => agreesWith_length ρ τ (hag τ hτ)
  have hU_ss : StrictlySorted (unknownIndices ρ) := unknownIndices_strictlySorted ρ
  have hE_pow : E ∈ powerSubsets (unknownIndices ρ) := filter_mem_powerSubsets (unknownIndices ρ) _
  have hE_ss : StrictlySorted E := (strictlySorted_of_mem_powerSubsets hU_ss hE_pow).1
  have hE_res : resolvesB f cs E = true := resolvesB_essentialIndices mode cert f ρ
  rcases inclusionMinimalResolvingSubsets_sound_and_complete f ρ cs hne hag with
    ⟨ms, hms_eq, hms_ne, hms_iff⟩
  have hms_nd : ms.Nodup := by
    cases hcs : cs with
    | nil => exact False.elim (hne hcs)
    | cons w rest =>
      rw [hcs] at hms_eq
      simp only [inclusionMinimalResolvingSubsets, Option.some.injEq] at hms_eq
      rw [← hms_eq]
      exact nodup_sortLex (((nodup_powerSubsets hU_ss).filter _).filter _)
  have hall_eq : ∀ M ∈ ms, M = E := by
    intro M hM
    rcases (hms_iff M).mp hM with ⟨hM_pow, hM_res, hM_inc⟩
    have hM_ss : StrictlySorted M := (strictlySorted_of_mem_powerSubsets hU_ss hM_pow).1
    have hsub : ∀ i ∈ E, i ∈ M := essentialIndices_subset_of_resolves f ρ cs M hlen hM_res
    have ⟨hE_le_M, hEq_of_le⟩ := strictlySorted_subset_length_le_and_eq hE_ss hM_ss hsub
    by_cases hlt : E.length < M.length
    · exfalso
      have hsubB : isSubsetList E M = true := by
        unfold isSubsetList
        rw [List.all_eq_true]
        intro x hx
        exact List.contains_iff_mem.mpr (hsub x hx)
      exact hM_inc E hE_pow hE_res ⟨hlt, hsubB⟩
    · exact (hEq_of_le (Nat.le_of_not_lt hlt)).symm
  rw [hms_eq, eq_singleton_of_nodup hms_nd hms_ne hall_eq]

/-- T9(e3): Under pointwise `PartialCertifier` constraints, minimum-cardinality and
    inclusion-minimal resolving subsets coincide identically with `some [essentialIndices]`. -/
theorem minResolvingSubsets_eq_inclusionMinimal_consistent {α : Type} [DecidableEq α] {m : Nat}
    (mode : Mode) (cert : SubsetCert m) (f : List Bool → α) (ρ : List Val3)
    (hne : consistentCompletions mode cert ρ ≠ []) :
    minResolvingSubsets f ρ (consistentCompletions mode cert ρ) =
      inclusionMinimalResolvingSubsets f ρ (consistentCompletions mode cert ρ) ∧
    minResolvingSubsets f ρ (consistentCompletions mode cert ρ) =
      some [essentialIndices f ρ (consistentCompletions mode cert ρ)] := by
  have h1 := minResolvingSubsets_eq_essentialIndices mode cert f ρ hne
  have h2 := inclusionMinimalResolvingSubsets_eq_essentialIndices mode cert f ρ hne
  exact ⟨by rw [h1, h2], h1⟩

/-- T9(e4): Corollary for `minResolvingSubsetsMarks` under a certified nested winning bloc. -/
theorem minResolvingSubsetsMarks_eq_essentialIndices {m : Nat}
    (mode : Mode) (idx : Fin m) (ρ : List Val3)
    (hne : consistentCompletions mode (.certifiedNested idx) ρ ≠ []) :
    minResolvingSubsetsMarks mode (.certifiedNested idx) ρ =
      some [essentialIndices (evalNestedIdx idx) ρ
        (consistentCompletions mode (.certifiedNested idx) ρ)] := by
  unfold minResolvingSubsetsMarks
  cases hcs : consistentCompletions mode (.certifiedNested idx) ρ with
  | nil => exact False.elim (hne hcs)
  | cons w rest =>
    have h := minResolvingSubsets_eq_essentialIndices mode (.certifiedNested idx) (evalNestedIdx idx) ρ hne
    rw [hcs] at h
    exact h

/-- T9(e5): Whenever `f` is constant on `cs`, `essentialIndices f ρ cs = []`. -/
theorem essentialIndices_nil_of_const {α : Type} [DecidableEq α]
    (f : List Bool → α) (ρ : List Val3) (cs : List (List Bool))
    (hconst : ∀ τ1 ∈ cs, ∀ τ2 ∈ cs, f τ1 = f τ2) :
    essentialIndices f ρ cs = [] := by
  unfold essentialIndices
  rw [List.filter_eq_nil_iff]
  intro i _
  unfold isEssentialFlipB
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem,
    decide_eq_true_eq, not_exists, not_and]
  intro τ hτ hpair hne
  exact hne (hconst τ hτ (τ.set i true) hpair.2)

/-! ### Theorem 9(f): Explicit 2-Row Arbitrary-Table Counterexample (`{00, 11}`) -/

/-- T9(f): Sharp boundary showing why Theorem 9 requires pointwise `PartialCertifier`
    implication constraints: on the 2-row arbitrary table `{[false, false], [true, true]}`
    with `f(τ) = τ₀`, there are no single-bit edges so `essentialIndices = []`, yet `[]`
    fails to resolve `f` while both `[0]` and `[1]` resolve, and both `minResolvingSubsets`
    and `inclusionMinimalResolvingSubsets` return `some [[0], [1]]` (non-unique). -/
theorem arbitrary_table_two_row_counterexample :
    let ρ : List Val3 := [.unknown, .unknown]
    let cs : List (List Bool) := [[false, false], [true, true]]
    let f : List Bool → Bool := fun τ => τ.getD 0 false
    essentialIndices f ρ cs = [] ∧
    resolvesB f cs [] = false ∧
    resolvesB f cs [0] = true ∧
    resolvesB f cs [1] = true ∧
    minResolvingSubsets f ρ cs = some [[0], [1]] ∧
    inclusionMinimalResolvingSubsets f ρ cs = some [[0], [1]] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end MarksIdentifiability

#print axioms MarksIdentifiability.bitAnd_mem_consistentCompletions
#print axioms MarksIdentifiability.source_first_clearing_path
#print axioms MarksIdentifiability.consistentCompletions_adjacent_path
#print axioms MarksIdentifiability.mem_essentialIndices_iff
#print axioms MarksIdentifiability.essentialIndices_subset_of_resolves
#print axioms MarksIdentifiability.resolvesB_essentialIndices
#print axioms MarksIdentifiability.minResolvingSubsets_eq_essentialIndices
#print axioms MarksIdentifiability.inclusionMinimalResolvingSubsets_eq_essentialIndices
#print axioms MarksIdentifiability.minResolvingSubsets_eq_inclusionMinimal_consistent
#print axioms MarksIdentifiability.minResolvingSubsetsMarks_eq_essentialIndices
#print axioms MarksIdentifiability.essentialIndices_nil_of_const
#print axioms MarksIdentifiability.arbitrary_table_two_row_counterexample
