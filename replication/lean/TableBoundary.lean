/-
  TableBoundary.lean
  ==================
  Lean 4.35.0 formalization of Theorem 10 (General-Table Boundary for Least
  Resolving Sets and Partial-Cube / Isometric-Subgraph Equivalence):

  Part A — Fixed-Function Intersection Characterization (Arbitrary Tables):
  For any finite table `C : List (List Bool)` whose rows agree with partial
  reading `ρ : List Val3` (`∀ τ ∈ C, agreesWith ρ τ = true`) and any
  deterministic evaluator `f : List Bool → α` (`[DecidableEq α]`):
  1. `essentialIndices f ρ C` equals the exact intersection of all resolving
     subsets of `unknownIndices ρ` (and indeed of all resolving index lists
     `R : List Nat`).
  2. The family of resolving subsets has a least member `L` (contained in every
     resolving subset) if and only if `essentialIndices f ρ C` itself resolves
     `f` on `C`, in which case `L = essentialIndices f ρ C`.
  3. Whenever `C ≠ []`, having a unique inclusion-minimal resolving subset is
     equivalent to `essentialIndices f ρ C` resolving `f` on `C` (with that
     unique member equal to `essentialIndices f ρ C`).
  4. Concrete 3-coordinate witnesses:
     - `C_xor = {000, 001, 110, 111}`, `f(a,b,c) = xor a c`: `E = [2]` is
       nonempty yet fails to resolve `f`, while `[0,2]` and `[1,2]` are both
       minimal resolving sets — showing why fallback triggered only on `E = []`
       is unsound on arbitrary tables.
     - `C_min = {000, 001, 010, 111}`, `f(a,b,c) = a`: `minResolvingSubsets`
       is the singleton `[[0]]` (unique minimum cardinality), yet `[1,2]` is a
       second inclusion-minimal resolving set and `E = []` fails to resolve —
       showing why unique smallest size is strictly weaker than a least set.

  Part B — Universal Isometric-Subgraph / Connected-Slice Equivalence:
  For any finite Boolean table `C` of uniform row length `n` (`∀ τ ∈ C, τ.length = n`):
  5. Three-way equivalence across all deterministic functions:
       `(∀ f : List Bool → Bool, resolvesB f C (essentialIndices f (List.replicate n .unknown) C) = true)`
       `↔ AllSlicesConnected n C`
       `↔ IsIsometricSubgraph n C`
     (and equivalently `∀ x ∈ C, ∀ y ∈ C, OneBitPath C x y x y`, connecting
     arbitrary tables directly to isometric subgraphs of hypercubes / partial cubes).
  6. Corollary: `consistentCompletions mode cert ρ` satisfies
     `IsIsometricSubgraph ρ.length` (directly from `consistentCompletions_adjacent_path`),
     recovering `resolvesB_essentialIndices` via the universal table boundary.

  Core Lean 4 only; imports only `EssentialReads` (and transitively
  `PartialCertifier` and `MarksCore`).
  Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/
import EssentialReads

namespace MarksIdentifiability

/-! ### Part A & Part B Core Definitions -/

/-- `L` is a least resolving subset of `unknownIndices ρ` for `f` on `C`:
    `L` is a subset of `unknownIndices ρ`, resolves `f` on `C`, and is contained
    elementwise in every resolving subset `R ∈ powerSubsets (unknownIndices ρ)`. -/
def IsLeastResolving {α : Type} [DecidableEq α]
    (f : List Bool → α) (ρ : List Val3) (C : List (List Bool)) (L : List Nat) : Prop :=
  L ∈ powerSubsets (unknownIndices ρ) ∧
  resolvesB f C L = true ∧
  ∀ R ∈ powerSubsets (unknownIndices ρ), resolvesB f C R = true → ∀ i ∈ L, i ∈ R

/-- Hamming distance between two Boolean vectors (count of differing coordinates). -/
def hammingDist : List Bool → List Bool → Nat
  | [], [] => 0
  | a :: as, b :: bs => (if a != b then 1 else 0) + hammingDist as bs
  | [], _ :: _ => 0
  | _ :: _, [] => 0

/-- A single-bit flip path inside table `S` from `a` to `b` of exact step length `k`. -/
inductive FlipPathLen (S : List (List Bool)) : List Bool → List Bool → Nat → Prop where
  | refl {a : List Bool} (ha : a ∈ S) : FlipPathLen S a a 0
  | step {a b c : List Bool} {i k : Nat}
      (ha : a ∈ S) (hdiff : differsOnlyAt i a b) (hrest : FlipPathLen S b c k) :
      FlipPathLen S a c (k + 1)

/-- Existence of a single-bit flip path inside `S` connecting `a` to `b`. -/
def FlipConnected (S : List (List Bool)) (a b : List Bool) : Prop :=
  ∃ k, FlipPathLen S a b k

/-- Coordinate-fixing slice of `C` retaining all rows agreeing with `base` on every index in `J`. -/
def coordSlice (C : List (List Bool)) (J : List Nat) (base : List Bool) : List (List Bool) :=
  C.filter (agreeOn J base)

/-- Every coordinate-fixing slice of `C` (fixing any indices `< n` to match any `base`)
    is connected by single-bit flip paths inside that slice. -/
def AllSlicesConnected (n : Nat) (C : List (List Bool)) : Prop :=
  ∀ (J : List Nat), (∀ j ∈ J, j < n) → ∀ (base : List Bool),
    ∀ x ∈ coordSlice C J base, ∀ y ∈ coordSlice C J base,
      FlipConnected (coordSlice C J base) x y

/-- `C` is an isometric subgraph of the `n`-cube `{0,1}^n` in its given coordinates:
    all rows have length `n`, and every pair `x, y ∈ C` is joined by a single-bit
    flip path inside `C` of exact length `hammingDist x y`. -/
def IsIsometricSubgraph (n : Nat) (C : List (List Bool)) : Prop :=
  (∀ τ ∈ C, τ.length = n) ∧
  ∀ x ∈ C, ∀ y ∈ C, FlipPathLen C x y (hammingDist x y)

/-! ### Private Auxiliary Lemmas (List, Sorting, Coordinates, Hamming Distance) -/

private theorem tb_list_bool_ext (xs ys : List Bool)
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

private theorem tb_getD_eq_false_of_ge (xs : List Bool) (i : Nat) (hi : xs.length ≤ i) :
    xs.getD i false = false := by
  simp [List.getD, List.getElem?_eq_none hi]

private theorem tb_agreesWith_length (ρ : List Val3) (τ : List Bool)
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

private theorem tb_unknown_of_agreesWith_diff (ρ : List Val3) (τ1 τ2 : List Bool) (i : Nat)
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

private theorem tb_lt_of_mem_unknownIndices (ρ : List Val3) (i : Nat)
    (hi : i ∈ unknownIndices ρ) : i < ρ.length := by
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
  have := aux 0 ρ i hi
  omega

private theorem tb_agreesWith_replicate_unknown (n : Nat) (τ : List Bool) :
    agreesWith (List.replicate n Val3.unknown) τ = true ↔ τ.length = n := by
  induction n generalizing τ with
  | zero =>
    cases τ with
    | nil => simp [agreesWith]
    | cons _ _ => simp [agreesWith]
  | succ n' ih =>
    cases τ with
    | nil => simp [agreesWith]
    | cons b bs =>
      simp only [List.replicate_succ, agreesWith, agreesVal3, Bool.true_and,
        List.length_cons, ih]
      omega

private theorem tb_filter_mem_powerSubsets (U : List Nat) (p : Nat → Bool) :
    U.filter p ∈ powerSubsets U := by
  induction U with
  | nil => simp [powerSubsets]
  | cons x xs ih =>
    simp only [List.filter_cons, powerSubsets, List.mem_append, List.mem_map]
    cases p x with
    | false => left; exact ih
    | true => right; exact ⟨xs.filter p, ih, rfl⟩

private theorem tb_self_mem_powerSubsets (U : List Nat) : U ∈ powerSubsets U := by
  induction U with
  | nil => simp [powerSubsets]
  | cons x xs ih =>
    simp only [powerSubsets, List.mem_append, List.mem_map]
    right
    exact ⟨xs, ih, rfl⟩

private def TBStrictlySorted : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x < y) ∧ TBStrictlySorted xs

private theorem tb_unknownIndices_strictlySorted (ρ : List Val3) :
    TBStrictlySorted (unknownIndices ρ) := by
  have hge : ∀ (base : Nat) (l : List Val3) (x : Nat),
      x ∈ unknownIndicesAux base l → base ≤ x := by
    intro base l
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
  have hss : ∀ (base : Nat) (l : List Val3), TBStrictlySorted (unknownIndicesAux base l) := by
    intro base l
    induction l generalizing base with
    | nil => trivial
    | cons v vs ih =>
      cases v <;> simp only [unknownIndicesAux]
      · exact ih (base + 1)
      · exact ih (base + 1)
      · refine ⟨fun y hy => ?_, ih (base + 1)⟩
        have := hge (base + 1) vs y hy
        omega
  exact hss 0 ρ

private theorem tb_strictlySorted_of_mem_powerSubsets {U M : List Nat}
    (hU : TBStrictlySorted U) (hM : M ∈ powerSubsets U) :
    TBStrictlySorted M ∧ ∀ x ∈ M, x ∈ U := by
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

private theorem tb_strictlySorted_eq_of_mem_iff {A B : List Nat}
    (hA : TBStrictlySorted A) (hB : TBStrictlySorted B)
    (hiff : ∀ x, x ∈ A ↔ x ∈ B) : A = B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons b bs =>
      have := (hiff b).mpr (by simp)
      simp at this
  | cons a as ih =>
    cases B with
    | nil =>
      have := (hiff a).mp (by simp)
      simp at this
    | cons b bs =>
      have haB : a ∈ b :: bs := (hiff a).mp (by simp)
      have hbA : b ∈ a :: as := (hiff b).mpr (by simp)
      have hab : a = b := by
        rcases List.mem_cons.mp haB with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp hbA with rfl | hb_as
          · rfl
          · have h1 := hB.1 a ha_bs
            have h2 := hA.1 b hb_as
            omega
      subst hab
      apply congrArg (a :: ·)
      apply ih hA.2 hB.2
      intro x
      constructor
      · intro hx
        have hlt := hA.1 x hx
        have hxB := (hiff x).mp (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hxB with rfl | hx_bs
        · omega
        · exact hx_bs
      · intro hx
        have hlt := hB.1 x hx
        have hxA := (hiff x).mpr (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hxA with rfl | hx_as
        · omega
        · exact hx_as

private theorem tb_strictlySorted_length_le {A B : List Nat}
    (hA : TBStrictlySorted A) (hB : TBStrictlySorted B)
    (hsub : ∀ x ∈ A, x ∈ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    induction B with
    | nil => exact False.elim (List.not_mem_nil (hsub a (by simp)))
    | cons b bs ihB =>
      rcases List.mem_cons.mp (hsub a (by simp)) with rfl | ha_bs
      · have hsub' : ∀ y ∈ as, y ∈ bs := by
          intro y hy
          rcases List.mem_cons.mp (hsub y (List.mem_cons_of_mem a hy)) with rfl | hy_bs
          · have := hA.1 y hy; omega
          · exact hy_bs
        exact Nat.succ_le_succ (ih hA.2 hB.2 hsub')
      · have hba : b < a := hB.1 a ha_bs
        have hsub' : ∀ y ∈ a :: as, y ∈ bs := by
          intro y hy
          rcases List.mem_cons.mp (hsub y hy) with rfl | hy_bs
          · rcases List.mem_cons.mp hy with rfl | hy_as
            · omega
            · have := hA.1 y hy_as; omega
          · exact hy_bs
        exact Nat.le_trans (ihB hB.2 hsub') (Nat.le_succ _)

private theorem tb_nodup_map_cons {α : Type} (a : α) (xs : List (List α))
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

private theorem tb_nodup_powerSubsets {U : List Nat} (hU : TBStrictlySorted U) :
    (powerSubsets U).Nodup := by
  induction U with
  | nil => simp [powerSubsets]
  | cons a as ih =>
    have hnd := ih hU.2
    simp only [powerSubsets, List.nodup_append]
    refine ⟨hnd, tb_nodup_map_cons a _ hnd, ?_⟩
    intro s1 hs1 s2 hs2
    rcases List.mem_map.mp hs2 with ⟨t, _, rfl⟩
    intro heq
    subst heq
    have hmem : a ∈ as := (tb_strictlySorted_of_mem_powerSubsets hU.2 hs1).2 a (by simp)
    have := hU.1 a hmem
    omega

private theorem tb_mem_insertSortedLex_imp {a b : List Nat} {l : List (List Nat)}
    (h : a ∈ insertSortedLex b l) : a = b ∨ a ∈ l := by
  induction l with
  | nil => simp [insertSortedLex] at h; exact Or.inl h
  | cons z zs ih =>
    simp only [insertSortedLex] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | hz
      · exact Or.inl rfl
      · exact Or.inr hz
    · rcases List.mem_cons.mp h with rfl | hrec
      · exact Or.inr (by simp)
      · rcases ih hrec with rfl | hzs
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem z hzs)

private theorem tb_nodup_insertSortedLex {x : List Nat} {xs : List (List Nat)}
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
      rcases tb_mem_insertSortedLex_imp hy_in with rfl | hys
      · exact hx_ne_y rfl
      · exact hy_not hys

private theorem tb_nodup_sortLex {xs : List (List Nat)} (hnd : xs.Nodup) : (sortLex xs).Nodup := by
  induction xs with
  | nil => simp [sortLex]
  | cons x xs ih =>
    have ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    have hx_not_sort : x ∉ sortLex xs := by
      intro h
      have aux : ∀ (a : List Nat) (l : List (List Nat)), a ∈ sortLex l → a ∈ l := by
        intro a l
        induction l with
        | nil => intro hm; simp [sortLex] at hm
        | cons z zs ihz =>
          intro hm
          simp only [sortLex] at hm
          rcases tb_mem_insertSortedLex_imp hm with rfl | hzs
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem z (ihz hzs)
      exact hx_not (aux x xs h)
    exact tb_nodup_insertSortedLex hx_not_sort (ih hnd_xs)

private theorem tb_eq_singleton_of_nodup {α : Type} {ms : List α} {e : α}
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

/-! ### Part A: Fixed-Function Intersection & Least-Resolving-Set Characterization -/

private theorem resolvesB_erase_nonEssential {α : Type} [DecidableEq α]
    (f : List Bool → α) (ρ : List Val3) (C : List (List Bool))
    (hag : ∀ τ ∈ C, agreesWith ρ τ = true) (i : Nat)
    (hiu : i ∈ unknownIndices ρ)
    (hnotE : i ∉ essentialIndices f ρ C) :
    resolvesB f C ((unknownIndices ρ).filter (fun j => decide (j ≠ i))) = true := by
  have hlen : ∀ τ ∈ C, τ.length = ρ.length := fun τ hτ => tb_agreesWith_length ρ τ (hag τ hτ)
  rw [resolvesB_iff]
  intro τ1 h1 τ2 h2 hagree
  have hother : ∀ j, j ≠ i → τ1.getD j false = τ2.getD j false := by
    intro j hji
    by_cases hju : j ∈ unknownIndices ρ
    · exact hagree j (List.mem_filter.mpr ⟨hju, by simpa using hji⟩)
    · by_cases heq : τ1.getD j false = τ2.getD j false
      · exact heq
      · exfalso
        exact hju (tb_unknown_of_agreesWith_diff ρ τ1 τ2 j (hag τ1 h1) (hag τ2 h2) heq)
  by_cases hi_eq : τ1.getD i false = τ2.getD i false
  · have hτ : τ1 = τ2 := tb_list_bool_ext τ1 τ2 (by rw [hlen τ1 h1, hlen τ2 h2]) (fun j => by
      by_cases hji : j = i
      · subst hji; exact hi_eq
      · exact hother j hji)
    rw [hτ]
  · by_cases hf : f τ1 = f τ2
    · exact hf
    · exfalso
      have hdiff : differsOnlyAt i τ1 τ2 := ⟨by rw [hlen τ1 h1, hlen τ2 h2], hi_eq, hother⟩
      exact hnotE ((mem_essentialIndices_iff f ρ C hlen i).mpr ⟨hiu, τ1, h1, τ2, h2, hdiff, hf⟩)

/-- T10(a1): On ANY finite table `C` agreeing with `ρ`, `essentialIndices f ρ C` equals
    the exact intersection of all resolving subsets `R ∈ powerSubsets (unknownIndices ρ)`. -/
theorem mem_essentialIndices_iff_mem_all_resolving {α : Type} [DecidableEq α]
    (f : List Bool → α) (ρ : List Val3) (C : List (List Bool))
    (hag : ∀ τ ∈ C, agreesWith ρ τ = true) (i : Nat) :
    i ∈ essentialIndices f ρ C ↔
      ∀ R ∈ powerSubsets (unknownIndices ρ), resolvesB f C R = true → i ∈ R := by
  have hlen : ∀ τ ∈ C, τ.length = ρ.length := fun τ hτ => tb_agreesWith_length ρ τ (hag τ hτ)
  constructor
  · intro hi R _ hres
    exact essentialIndices_subset_of_resolves f ρ C R hlen hres i hi
  · intro hall
    have hiu : i ∈ unknownIndices ρ :=
      hall (unknownIndices ρ) (tb_self_mem_powerSubsets _) (resolvesB_unknownIndices f ρ C hag)
    by_cases hiE : i ∈ essentialIndices f ρ C
    · exact hiE
    · exfalso
      let M := (unknownIndices ρ).filter (fun j => decide (j ≠ i))
      have hM_pow : M ∈ powerSubsets (unknownIndices ρ) := tb_filter_mem_powerSubsets _ _
      have hM_res : resolvesB f C M = true := resolvesB_erase_nonEssential f ρ C hag i hiu hiE
      have hin : i ∈ M := hall M hM_pow hM_res
      simp [M] at hin

/-- T10(a2): Unconstrained version — `essentialIndices f ρ C` equals the exact
    intersection of ALL resolving index lists `R : List Nat`. -/
theorem mem_essentialIndices_iff_mem_all_resolving_any {α : Type} [DecidableEq α]
    (f : List Bool → α) (ρ : List Val3) (C : List (List Bool))
    (hag : ∀ τ ∈ C, agreesWith ρ τ = true) (i : Nat) :
    i ∈ essentialIndices f ρ C ↔
      ∀ R : List Nat, resolvesB f C R = true → i ∈ R := by
  have hlen : ∀ τ ∈ C, τ.length = ρ.length := fun τ hτ => tb_agreesWith_length ρ τ (hag τ hτ)
  constructor
  · intro hi R hres
    exact essentialIndices_subset_of_resolves f ρ C R hlen hres i hi
  · intro hall
    exact (mem_essentialIndices_iff_mem_all_resolving f ρ C hag i).mpr (fun R _ hres => hall R hres)

/-- T10(a3): `L` is a least resolving subset of `U(ρ)` iff `L = essentialIndices f ρ C`
    and `essentialIndices f ρ C` itself resolves `f` on `C`. -/
theorem isLeastResolving_iff_eq_essentialIndices {α : Type} [DecidableEq α]
    (f : List Bool → α) (ρ : List Val3) (C : List (List Bool))
    (hag : ∀ τ ∈ C, agreesWith ρ τ = true) (L : List Nat) :
    IsLeastResolving f ρ C L ↔
      L = essentialIndices f ρ C ∧ resolvesB f C (essentialIndices f ρ C) = true := by
  let E := essentialIndices f ρ C
  have hlen : ∀ τ ∈ C, τ.length = ρ.length := fun τ hτ => tb_agreesWith_length ρ τ (hag τ hτ)
  have hU_ss : TBStrictlySorted (unknownIndices ρ) := tb_unknownIndices_strictlySorted ρ
  have hE_pow : E ∈ powerSubsets (unknownIndices ρ) := tb_filter_mem_powerSubsets _ _
  have hE_ss : TBStrictlySorted E := (tb_strictlySorted_of_mem_powerSubsets hU_ss hE_pow).1
  constructor
  · rintro ⟨hL_pow, hL_res, hL_least⟩
    have hL_ss : TBStrictlySorted L := (tb_strictlySorted_of_mem_powerSubsets hU_ss hL_pow).1
    have hEq : L = E := tb_strictlySorted_eq_of_mem_iff hL_ss hE_ss (fun i => by
      constructor
      · intro hiL
        exact (mem_essentialIndices_iff_mem_all_resolving f ρ C hag i).mpr
          (fun R hRpow hRres => hL_least R hRpow hRres i hiL)
      · intro hiE
        exact essentialIndices_subset_of_resolves f ρ C L hlen hL_res i hiE)
    exact ⟨hEq, by change resolvesB f C E = true; rw [← hEq]; exact hL_res⟩
  · rintro ⟨rfl, hE_res⟩
    exact ⟨hE_pow, hE_res, fun R _ hRres i hiE =>
      essentialIndices_subset_of_resolves f ρ C R hlen hRres i hiE⟩

/-- T10(a4): The resolving-subset family has a least member iff `essentialIndices f ρ C`
    resolves `f` on `C`. -/
theorem hasLeastResolving_iff_resolvesB_essentialIndices {α : Type} [DecidableEq α]
    (f : List Bool → α) (ρ : List Val3) (C : List (List Bool))
    (hag : ∀ τ ∈ C, agreesWith ρ τ = true) :
    (∃ L, IsLeastResolving f ρ C L) ↔ resolvesB f C (essentialIndices f ρ C) = true := by
  constructor
  · rintro ⟨L, hL⟩
    exact ((isLeastResolving_iff_eq_essentialIndices f ρ C hag L).mp hL).2
  · intro hres
    exact ⟨essentialIndices f ρ C,
      (isLeastResolving_iff_eq_essentialIndices f ρ C hag _).mpr ⟨rfl, hres⟩⟩

/-- T10(a5): On any nonempty finite table `C` agreeing with `ρ`,
    `inclusionMinimalResolvingSubsets f ρ C = some [essentialIndices f ρ C]`
    iff `essentialIndices f ρ C` resolves `f` on `C`. -/
theorem inclusionMinimalResolvingSubsets_eq_singleton_essential_iff {α : Type} [DecidableEq α]
    (f : List Bool → α) (ρ : List Val3) (C : List (List Bool))
    (hne : C ≠ []) (hag : ∀ τ ∈ C, agreesWith ρ τ = true) :
    inclusionMinimalResolvingSubsets f ρ C = some [essentialIndices f ρ C] ↔
      resolvesB f C (essentialIndices f ρ C) = true := by
  let E := essentialIndices f ρ C
  have hlen : ∀ τ ∈ C, τ.length = ρ.length := fun τ hτ => tb_agreesWith_length ρ τ (hag τ hτ)
  have hU_ss : TBStrictlySorted (unknownIndices ρ) := tb_unknownIndices_strictlySorted ρ
  have hE_pow : E ∈ powerSubsets (unknownIndices ρ) := tb_filter_mem_powerSubsets _ _
  have hE_ss : TBStrictlySorted E := (tb_strictlySorted_of_mem_powerSubsets hU_ss hE_pow).1
  rcases inclusionMinimalResolvingSubsets_sound_and_complete f ρ C hne hag with
    ⟨ms, hms_eq, hms_ne, hms_iff⟩
  constructor
  · intro hsing
    rw [hms_eq, Option.some.injEq] at hsing
    have hEin : E ∈ ms := by rw [hsing]; simp [E]
    exact ((hms_iff E).mp hEin).2.1
  · intro hE_res
    have hms_nd : ms.Nodup := by
      cases hC : C with
      | nil => exact False.elim (hne hC)
      | cons w rest =>
        rw [hC] at hms_eq
        simp only [inclusionMinimalResolvingSubsets, Option.some.injEq] at hms_eq
        rw [← hms_eq]
        exact tb_nodup_sortLex (((tb_nodup_powerSubsets hU_ss).filter _).filter _)
    have hall_eq : ∀ M ∈ ms, M = E := by
      intro M hM
      rcases (hms_iff M).mp hM with ⟨hM_pow, hM_res, hM_inc⟩
      have hM_ss : TBStrictlySorted M := (tb_strictlySorted_of_mem_powerSubsets hU_ss hM_pow).1
      have hsub : ∀ i ∈ E, i ∈ M := essentialIndices_subset_of_resolves f ρ C M hlen hM_res
      have hle : E.length ≤ M.length := tb_strictlySorted_length_le hE_ss hM_ss hsub
      by_cases hlt : E.length < M.length
      · exfalso
        have hsubB : isSubsetList E M = true := by
          unfold isSubsetList
          rw [List.all_eq_true]
          intro x hx
          exact List.contains_iff_mem.mpr (hsub x hx)
        exact hM_inc E hE_pow hE_res ⟨hlt, hsubB⟩
      · have hlen_eq : E.length = M.length := by omega
        have heq : E = M := by
          have aux : ∀ (A B : List Nat), TBStrictlySorted A → TBStrictlySorted B →
              (∀ x ∈ A, x ∈ B) → B.length ≤ A.length → A = B := by
            intro A
            induction A with
            | nil =>
              intro B _ _ _ hleB
              cases B with
              | nil => rfl
              | cons _ _ => simp at hleB
            | cons a as iha =>
              intro B hA hB hsubA hleB
              cases B with
              | nil => exact False.elim (List.not_mem_nil (hsubA a (by simp)))
              | cons b bs =>
                rcases List.mem_cons.mp (hsubA a (by simp)) with rfl | ha_bs
                · have hsub' : ∀ y ∈ as, y ∈ bs := by
                    intro y hy
                    rcases List.mem_cons.mp (hsubA y (List.mem_cons_of_mem a hy)) with rfl | hy_bs
                    · have := hA.1 y hy; omega
                    · exact hy_bs
                  exact congrArg (a :: ·) (iha bs hA.2 hB.2 hsub' (Nat.le_of_succ_le_succ hleB))
                · have hba : b < a := hB.1 a ha_bs
                  have hsub' : ∀ y ∈ a :: as, y ∈ bs := by
                    intro y hy
                    rcases List.mem_cons.mp (hsubA y hy) with rfl | hy_bs
                    · rcases List.mem_cons.mp hy with rfl | hy_as
                      · omega
                      · have := hA.1 y hy_as; omega
                    · exact hy_bs
                  have hle' := tb_strictlySorted_length_le hA hB.2 hsub'
                  simp only [List.length_cons] at hleB hle'
                  omega
          exact aux E M hE_ss hM_ss hsub (by omega)
        exact heq.symm
    rw [hms_eq, tb_eq_singleton_of_nodup hms_nd hms_ne hall_eq]

/-- T10(a6): On any nonempty finite table `C` agreeing with `ρ`, having a unique
    inclusion-minimal resolving subset is equivalent to `essentialIndices f ρ C`
    resolving `f` on `C` (and that unique member is necessarily `essentialIndices f ρ C`). -/
theorem unique_inclusionMinimal_iff_resolvesB_essentialIndices {α : Type} [DecidableEq α]
    (f : List Bool → α) (ρ : List Val3) (C : List (List Bool))
    (hne : C ≠ []) (hag : ∀ τ ∈ C, agreesWith ρ τ = true) :
    (∃ M, inclusionMinimalResolvingSubsets f ρ C = some [M]) ↔
      resolvesB f C (essentialIndices f ρ C) = true := by
  constructor
  · rintro ⟨M, hsing⟩
    rcases inclusionMinimalResolvingSubsets_sound_and_complete f ρ C hne hag with
      ⟨ms, hms_eq, _, hms_iff⟩
    rw [hms_eq, Option.some.injEq] at hsing
    subst hsing
    have hM_parts := (hms_iff M).mp (by simp)
    -- Every resolving `R ∈ powerSubsets (unknownIndices ρ)` contains an inclusion-minimal
    -- resolving subset, which must equal `M`. Prove by strong induction on `R.length`.
    have hcontains : ∀ (k : Nat) (R : List Nat), R.length ≤ k →
        R ∈ powerSubsets (unknownIndices ρ) → resolvesB f C R = true →
        ∀ i ∈ M, i ∈ R := by
      intro k
      induction k with
      | zero =>
        intro R hRlen hRpow hRres
        have hRmin : ∀ R' ∈ powerSubsets (unknownIndices ρ), resolvesB f C R' = true →
            ¬ (R'.length < R.length ∧ isSubsetList R' R = true) := by
          intro R' _ _ ⟨hlt, _⟩; omega
        have hRin : R ∈ [M] := (hms_iff R).mpr ⟨hRpow, hRres, hRmin⟩
        simp only [List.mem_singleton] at hRin
        subst hRin
        exact fun _ hi => hi
      | succ k' ih =>
        intro R hRlen hRpow hRres
        by_cases hRmin : ∀ R' ∈ powerSubsets (unknownIndices ρ), resolvesB f C R' = true →
            ¬ (R'.length < R.length ∧ isSubsetList R' R = true)
        · have hRin : R ∈ [M] := (hms_iff R).mpr ⟨hRpow, hRres, hRmin⟩
          simp only [List.mem_singleton] at hRin
          subst hRin
          exact fun _ hi => hi
        · -- Using Classical.not_forall to extract a strictly smaller resolving subset `R' ⊆ R`
          have hex : ∃ R' ∈ powerSubsets (unknownIndices ρ), resolvesB f C R' = true ∧
              R'.length < R.length ∧ isSubsetList R' R = true := by
            refine Classical.byContradiction (fun hnone => ?_)
            apply hRmin
            intro R' hR'pow hR'res hpair
            exact hnone ⟨R', hR'pow, hR'res, hpair⟩
          rcases hex with ⟨R', hR'pow, hR'res, hlt, hsubB⟩
          have hM_sub_R' := ih R' (by omega) hR'pow hR'res
          intro i hiM
          have hiR' := hM_sub_R' i hiM
          unfold isSubsetList at hsubB
          exact List.contains_iff_mem.mp (List.all_eq_true.mp hsubB i hiR')
    have hleast : IsLeastResolving f ρ C M :=
      ⟨hM_parts.1, hM_parts.2.1, fun R hRpow hRres => hcontains R.length R (Nat.le_refl _) hRpow hRres⟩
    exact ((isLeastResolving_iff_eq_essentialIndices f ρ C hag M).mp hleast).2
  · intro hres
    exact ⟨essentialIndices f ρ C,
      (inclusionMinimalResolvingSubsets_eq_singleton_essential_iff f ρ C hne hag).mpr hres⟩

/-- T10(a7): Concrete 3-coordinate witness (`a = b`, `f(a,b,c) = xor a c`):
    `essentialIndices = [2]` is NONEMPTY yet fails to resolve `f`, while `[0, 2]` and
    `[1, 2]` are both minimal resolving sets — proving why fallback triggered only
    on `E = []` is unsound on arbitrary tables. -/
theorem nonempty_essential_not_resolving_xor_witness :
    let ρ : List Val3 := [.unknown, .unknown, .unknown]
    let C_xor : List (List Bool) :=
      [[false, false, false], [false, false, true], [true, true, false], [true, true, true]]
    let f : List Bool → Bool := fun τ => xor (τ.getD 0 false) (τ.getD 2 false)
    essentialIndices f ρ C_xor = [2] ∧
    essentialIndices f ρ C_xor ≠ [] ∧
    resolvesB f C_xor [2] = false ∧
    resolvesB f C_xor [0, 2] = true ∧
    resolvesB f C_xor [1, 2] = true ∧
    minResolvingSubsets f ρ C_xor = some [[0, 2], [1, 2]] ∧
    inclusionMinimalResolvingSubsets f ρ C_xor = some [[0, 2], [1, 2]] := by
  refine ⟨rfl, by decide, rfl, rfl, rfl, rfl, rfl⟩

/-- T10(a8): Concrete 3-coordinate witness showing unique minimum cardinality is strictly
    weaker than having a least resolving set: on `{000, 001, 010, 111}` with `f(a,b,c) = a`,
    `minResolvingSubsets = some [[0]]` (unique smallest size), yet `inclusionMinimal`
    returns `some [[0], [1, 2]]` and `essentialIndices = []` fails to resolve `f`. -/
theorem unique_minCard_not_least_witness :
    let ρ : List Val3 := [.unknown, .unknown, .unknown]
    let C_min : List (List Bool) :=
      [[false, false, false], [false, false, true], [false, true, false], [true, true, true]]
    let f : List Bool → Bool := fun τ => τ.getD 0 false
    essentialIndices f ρ C_min = [] ∧
    resolvesB f C_min [] = false ∧
    minResolvingSubsets f ρ C_min = some [[0]] ∧
    inclusionMinimalResolvingSubsets f ρ C_min = some [[0], [1, 2]] := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-! ### Part B: Auxiliary Lemmas for `FlipPathLen`, `hammingDist`, and `coordSlice` -/

private theorem flipPathLen_start_mem {S : List (List Bool)} {a b : List Bool} {k : Nat}
    (p : FlipPathLen S a b k) : a ∈ S := by
  cases p with
  | refl ha => exact ha
  | step ha _ _ => exact ha

private theorem flipPathLen_end_mem {S : List (List Bool)} {a b : List Bool} {k : Nat}
    (p : FlipPathLen S a b k) : b ∈ S := by
  induction p with
  | refl ha => exact ha
  | step _ _ _ ih => exact ih

private theorem flipPathLen_length_eq {S : List (List Bool)} {a b : List Bool} {k : Nat}
    (p : FlipPathLen S a b k) : a.length = b.length := by
  induction p with
  | refl _ => rfl
  | step _ hdiff _ ih => exact hdiff.1.trans ih

private theorem flipPathLen_trans {S : List (List Bool)} {a b c : List Bool} {k1 k2 : Nat}
    (p1 : FlipPathLen S a b k1) (p2 : FlipPathLen S b c k2) :
    FlipPathLen S a c (k1 + k2) := by
  induction p1 with
  | refl _ => simpa using p2
  | step ha hdiff _ ih =>
    have h := FlipPathLen.step ha hdiff (ih p2)
    simpa [Nat.succ_add] using h

private theorem hammingDist_self (x : List Bool) : hammingDist x x = 0 := by
  induction x with
  | nil => rfl
  | cons a as ih => simp [hammingDist, ih]

private theorem eq_of_hammingDist_zero (x y : List Bool)
    (hlen : x.length = y.length) (h0 : hammingDist x y = 0) : x = y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases y with
    | nil => simp at hlen
    | cons b bs =>
      simp only [hammingDist, List.length_cons] at h0 hlen
      have hab : a = b := by
        cases a <;> cases b <;> simp at h0 ⊢
      have hbs : hammingDist as bs = 0 := by
        rw [hab] at h0
        simpa using h0
      rw [hab, ih bs (by omega) hbs]

private theorem hammingDist_differsOnlyAt_step (i : Nat) (a b c : List Bool)
    (hdiff : differsOnlyAt i a b) (hlen : b.length = c.length) :
    (a.getD i false = c.getD i false → hammingDist b c = hammingDist a c + 1) ∧
    (a.getD i false ≠ c.getD i false → hammingDist a c = hammingDist b c + 1) := by
  have hlen_ac : a.length = c.length := hdiff.1.trans hlen
  induction a generalizing b c i with
  | nil =>
    cases b with
    | nil =>
      have := hdiff.2.1
      simp [List.getD] at this
    | cons _ _ => have := hdiff.1; simp at this
  | cons x xs ih =>
    cases b with
    | nil => have := hdiff.1; simp at this
    | cons y ys =>
      cases c with
      | nil => simp at hlen
      | cons z zs =>
        cases i with
        | zero =>
          have hxy : x ≠ y := by simpa [List.getD] using hdiff.2.1
          have hxs_ys : xs = ys := by
            apply tb_list_bool_ext xs ys (by simpa using hdiff.1)
            intro j
            have := hdiff.2.2 (j + 1) (Nat.succ_ne_zero j)
            simpa [List.getD] using this
          subst hxs_ys
          simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, hammingDist]
          constructor <;> intro h <;> cases x <;> cases y <;> cases z <;>
            simp_all <;> omega
        | succ i' =>
          have hxy : x = y := by
            have := hdiff.2.2 0 (by omega)
            simpa [List.getD] using this
          subst hxy
          have hdiff' : differsOnlyAt i' xs ys := by
            refine ⟨by simpa using hdiff.1, ?_, fun j hj => ?_⟩
            · simpa [List.getD] using hdiff.2.1
            · have := hdiff.2.2 (j + 1) (fun h => hj (Nat.succ.inj h))
              simpa [List.getD] using this
          have ⟨h1, h2⟩ := ih i' ys zs hdiff' (by simpa using hlen) (by simpa using hlen_ac)
          simp only [List.getD, List.getElem?_cons_succ, hammingDist]
          constructor
          · intro heq; have := h1 heq; omega
          · intro hne; have := h2 hne; omega

private theorem hammingDist_le_of_flipPathLen {S : List (List Bool)} {a b : List Bool} {k : Nat}
    (p : FlipPathLen S a b k) : hammingDist a b ≤ k := by
  induction p with
  | refl _ => rw [hammingDist_self]; exact Nat.zero_le _
  | @step a' b' c' i k' _ hdiff hrest ih =>
    have hlen_bc : b'.length = c'.length := flipPathLen_length_eq hrest
    have ⟨hinc, hdec⟩ := hammingDist_differsOnlyAt_step i a' b' c' hdiff hlen_bc
    by_cases heq : a'.getD i false = c'.getD i false
    · have := hinc heq; omega
    · have := hdec heq; omega

private theorem mem_coordSlice_iff (C : List (List Bool)) (J : List Nat) (base τ : List Bool) :
    τ ∈ coordSlice C J base ↔ τ ∈ C ∧ ∀ j ∈ J, base.getD j false = τ.getD j false := by
  unfold coordSlice agreeOn
  simp [List.mem_filter, List.all_eq_true]

private theorem isometric_path_stays_in_slice {C : List (List Bool)} {J : List Nat}
    {base x y : List Bool} {k : Nat}
    (p : FlipPathLen C x y k) (hk : hammingDist x y = k)
    (hx : ∀ j ∈ J, base.getD j false = x.getD j false)
    (hy : ∀ j ∈ J, base.getD j false = y.getD j false) :
    FlipPathLen (coordSlice C J base) x y k := by
  induction p with
  | refl ha =>
    exact FlipPathLen.refl ((mem_coordSlice_iff C J base _).mpr ⟨ha, hx⟩)
  | @step a b c i k' ha hdiff hrest ih =>
    have hlen_bc : b.length = c.length := flipPathLen_length_eq hrest
    have hbc_le : hammingDist b c ≤ k' := hammingDist_le_of_flipPathLen hrest
    have ⟨hinc, hdec⟩ := hammingDist_differsOnlyAt_step i a b c hdiff hlen_bc
    have hi_ne : a.getD i false ≠ c.getD i false := by
      intro heq
      have := hinc heq
      omega
    have hbc_eq : hammingDist b c = k' := by
      have := hdec hi_ne
      omega
    have hb_slice : ∀ j ∈ J, base.getD j false = b.getD j false := by
      intro j hj
      have hji : j ≠ i := by
        intro heq
        subst heq
        apply hi_ne
        rw [← hx j hj, ← hy j hj]
      rw [hx j hj, hdiff.2.2 j hji]
    have ha_slice : a ∈ coordSlice C J base := (mem_coordSlice_iff C J base _).mpr ⟨ha, hx⟩
    exact FlipPathLen.step ha_slice hdiff (ih hbc_eq hb_slice hy)

private theorem isometric_path_to_oneBitPath {C : List (List Bool)} {x y a c : List Bool} {k : Nat}
    (p : FlipPathLen C a c k) (hk : hammingDist a c = k)
    (hagree_a : ∀ j, x.getD j false = y.getD j false → a.getD j false = x.getD j false)
    (hagree_c : ∀ j, x.getD j false = y.getD j false → c.getD j false = x.getD j false) :
    OneBitPath C x y a c := by
  induction p with
  | refl ha => exact OneBitPath.refl ha
  | @step a' b' c' i k' ha' hdiff hrest ih =>
    have hlen_bc : b'.length = c'.length := flipPathLen_length_eq hrest
    have hbc_le : hammingDist b' c' ≤ k' := hammingDist_le_of_flipPathLen hrest
    have ⟨hinc, hdec⟩ := hammingDist_differsOnlyAt_step i a' b' c' hdiff hlen_bc
    have hi_ne_ac : a'.getD i false ≠ c'.getD i false := by
      intro heq; have := hinc heq; omega
    have hbc_eq : hammingDist b' c' = k' := by
      have := hdec hi_ne_ac; omega
    have hxy_ne : x.getD i false ≠ y.getD i false := by
      intro hxy
      apply hi_ne_ac
      rw [hagree_a i hxy, hagree_c i hxy]
    have hagree_b : ∀ j, x.getD j false = y.getD j false → b'.getD j false = x.getD j false := by
      intro j hxy
      have hji : j ≠ i := fun h => hxy_ne (h ▸ hxy)
      rw [← hdiff.2.2 j hji, hagree_a j hxy]
    exact OneBitPath.step ha' hdiff hxy_ne (ih hbc_eq hagree_b hagree_c)

private theorem oneBitPath_to_slice_connected {C : List (List Bool)} {J : List Nat}
    {base x y a c : List Bool}
    (p : OneBitPath C x y a c)
    (hxy : ∀ j ∈ J, x.getD j false = y.getD j false)
    (ha_slice : ∀ j ∈ J, base.getD j false = a.getD j false) :
    FlipConnected (coordSlice C J base) a c := by
  induction p with
  | refl ha =>
    exact ⟨0, FlipPathLen.refl ((mem_coordSlice_iff C J base _).mpr ⟨ha, ha_slice⟩)⟩
  | @step a' b' c' i ha' hdiff hxy_ne _ ih =>
    have hb_slice : ∀ j ∈ J, base.getD j false = b'.getD j false := by
      intro j hj
      have hji : j ≠ i := fun h => hxy_ne (h ▸ hxy j hj)
      rw [ha_slice j hj, hdiff.2.2 j hji]
    rcases ih hb_slice with ⟨k, hp⟩
    exact ⟨k + 1, FlipPathLen.step ((mem_coordSlice_iff C J base _).mpr ⟨ha', ha_slice⟩) hdiff hp⟩

/-! ### Part B: Universal Isometric-Subgraph / Connected-Slice Equivalence (Theorem 10B) -/

/-- T10(b1): For any finite Boolean table `C` of uniform row length `n`,
    every coordinate-fixing slice is connected by single-bit flips iff `C` is
    an isometric subgraph of the `n`-cube `{0,1}^n`. -/
theorem allSlicesConnected_iff_isIsometricSubgraph (n : Nat) (C : List (List Bool))
    (hlen : ∀ τ ∈ C, τ.length = n) :
    AllSlicesConnected n C ↔ IsIsometricSubgraph n C := by
  constructor
  · intro hconn
    refine ⟨hlen, ?_⟩
    -- Prove by strong induction on `d` that `hammingDist x y ≤ d → FlipPathLen C x y (hammingDist x y)`
    suffices hind : ∀ (d : Nat) (x y : List Bool),
        x ∈ C → y ∈ C → hammingDist x y = d → FlipPathLen C x y d by
      intro x hx y hy
      exact hind (hammingDist x y) x y hx hy rfl
    intro d
    induction d with
    | zero =>
      intro x y hx hy h0
      have heq := eq_of_hammingDist_zero x y (by rw [hlen x hx, hlen y hy]) h0
      subst heq
      exact FlipPathLen.refl hx
    | succ d' ih =>
      intro x y hx hy hd
      let J := (List.range n).filter (fun j => decide (x.getD j false = y.getD j false))
      have hJlt : ∀ j ∈ J, j < n := fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1
      have hxS : x ∈ coordSlice C J x :=
        (mem_coordSlice_iff C J x x).mpr ⟨hx, fun _ _ => rfl⟩
      have hyS : y ∈ coordSlice C J x :=
        (mem_coordSlice_iff C J x y).mpr ⟨hy, fun j hj => by
          have := (List.mem_filter.mp hj).2
          simpa using this⟩
      rcases hconn J hJlt x x hxS y hyS with ⟨k, hp⟩
      cases hp with
      | refl =>
        rw [hammingDist_self] at hd
        omega
      | @step _ b _ i k' _ hdiff hrest =>
        have hbS : b ∈ coordSlice C J x := flipPathLen_start_mem hrest
        have ⟨hbC, hbJ⟩ := (mem_coordSlice_iff C J x b).mp hbS
        have hilt : i < n := by
          refine Classical.byContradiction (fun hge => ?_)
          have hxi := tb_getD_eq_false_of_ge x i (by rw [hlen x hx]; omega)
          have hbi := tb_getD_eq_false_of_ge b i (by rw [hlen b hbC]; omega)
          exact hdiff.2.1 (by rw [hxi, hbi])
        have hxy_ne : x.getD i false ≠ y.getD i false := by
          intro hxy
          have hiJ : i ∈ J := List.mem_filter.mpr ⟨List.mem_range.mpr hilt, by simpa using hxy⟩
          exact hdiff.2.1 (hbJ i hiJ)
        have hdec := (hammingDist_differsOnlyAt_step i x b y hdiff
          (by rw [hlen b hbC, hlen y hy])).2 hxy_ne
        have hby_d : hammingDist b y = d' := by omega
        exact FlipPathLen.step hx hdiff (ih b y hbC hy hby_d)
  · rintro ⟨_, hiso⟩ J _ base x hxS y hyS
    have ⟨hxC, hxJ⟩ := (mem_coordSlice_iff C J base x).mp hxS
    have ⟨hyC, hyJ⟩ := (mem_coordSlice_iff C J base y).mp hyS
    exact ⟨hammingDist x y, isometric_path_stays_in_slice (hiso x hxC y hyC) rfl hxJ hyJ⟩

/-- T10(b2): For any equal-length table `C`, `AllSlicesConnected n C` is also equivalent
    to `OneBitPath`-connectivity (every pair `x, y ∈ C` connected by a single-bit flip path
    in `C` touching only coordinates where `x` and `y` disagree). -/
theorem allSlicesConnected_iff_oneBitPath (n : Nat) (C : List (List Bool))
    (hlen : ∀ τ ∈ C, τ.length = n) :
    AllSlicesConnected n C ↔ (∀ x ∈ C, ∀ y ∈ C, OneBitPath C x y x y) := by
  constructor
  · intro hconn x hx y hy
    have ⟨_, hiso⟩ := (allSlicesConnected_iff_isIsometricSubgraph n C hlen).mp hconn
    exact isometric_path_to_oneBitPath (hiso x hx y hy) rfl (fun _ _ => rfl) (fun j h => h.symm)
  · intro hpath J _ base x hxS y hyS
    have ⟨hxC, hxJ⟩ := (mem_coordSlice_iff C J base x).mp hxS
    have ⟨hyC, hyJ⟩ := (mem_coordSlice_iff C J base y).mp hyS
    have hxy : ∀ j ∈ J, x.getD j false = y.getD j false := fun j hj => by
      rw [← hxJ j hj, ← hyJ j hj]
    exact oneBitPath_to_slice_connected (hpath x hxC y hyC) hxy hxJ

/-- T10(b3): Sufficiency for ANY codomain `α` (`[DecidableEq α]`) and ANY partial reading `ρ`
    matching `C`: if `AllSlicesConnected ρ.length C`, then `essentialIndices f ρ C`
    resolves `f` on `C`. -/
theorem resolvesB_essentialIndices_of_allSlicesConnected {α : Type} [DecidableEq α]
    (ρ : List Val3) (C : List (List Bool))
    (hag : ∀ τ ∈ C, agreesWith ρ τ = true)
    (hconn : AllSlicesConnected ρ.length C)
    (f : List Bool → α) :
    resolvesB f C (essentialIndices f ρ C) = true := by
  let E := essentialIndices f ρ C
  have hlen : ∀ τ ∈ C, τ.length = ρ.length := fun τ hτ => tb_agreesWith_length ρ τ (hag τ hτ)
  have hElt : ∀ j ∈ E, j < ρ.length := fun j hj =>
    tb_lt_of_mem_unknownIndices ρ j (List.mem_filter.mp hj).1
  rw [resolvesB_iff]
  intro x hx y hy hagree
  have hxS : x ∈ coordSlice C E x := (mem_coordSlice_iff C E x x).mpr ⟨hx, fun _ _ => rfl⟩
  have hyS : y ∈ coordSlice C E x := (mem_coordSlice_iff C E x y).mpr ⟨hy, hagree⟩
  rcases hconn E hElt x x hxS y hyS with ⟨k, hp⟩
  suffices hconst : ∀ a c m, FlipPathLen (coordSlice C E x) a c m → f a = f c from hconst x y k hp
  intro a0 c0 m0 hp0
  induction hp0 with
  | refl _ => rfl
  | @step a b c i k' haS hdiff hrest ih =>
    have hbS : b ∈ coordSlice C E x := flipPathLen_start_mem hrest
    have ⟨haC, haE⟩ := (mem_coordSlice_iff C E x a).mp haS
    have ⟨hbC, hbE⟩ := (mem_coordSlice_iff C E x b).mp hbS
    have hi_notE : i ∉ E := by
      intro hiE
      exact hdiff.2.1 (by rw [← haE i hiE, ← hbE i hiE])
    have hfab : f a = f b := by
      by_cases heq : f a = f b
      · exact heq
      · exfalso
        have hiu : i ∈ unknownIndices ρ :=
          tb_unknown_of_agreesWith_diff ρ a b i (hag a haC) (hag b hbC) hdiff.2.1
        exact hi_notE ((mem_essentialIndices_iff f ρ C hlen i).mpr ⟨hiu, a, haC, b, hbC, hdiff, heq⟩)
    rw [hfab, ih]

/-- T10(b4): General universal equivalence for ANY partial reading `ρ` matching `C`:
    `essentialIndices f ρ C` resolves every Boolean function `f : List Bool → Bool` on `C`
    if and only if every coordinate-fixing slice of `C` is flip-connected. -/
theorem universal_essential_resolves_iff_allSlicesConnected
    (ρ : List Val3) (C : List (List Bool))
    (hag : ∀ τ ∈ C, agreesWith ρ τ = true) :
    (∀ f : List Bool → Bool, resolvesB f C (essentialIndices f ρ C) = true) ↔
      AllSlicesConnected ρ.length C := by
  have hlen : ∀ τ ∈ C, τ.length = ρ.length := fun τ hτ => tb_agreesWith_length ρ τ (hag τ hτ)
  constructor
  · intro hall J _ base x hxS y hyS
    refine Classical.byContradiction (fun hnotconn => ?_)
    let S := coordSlice C J base
    let f : List Bool → Bool := fun τ => @decide (FlipConnected S x τ) (Classical.propDecidable _)
    have hfx : f x = true := by
      simp only [f, decide_eq_true_eq]
      exact ⟨0, FlipPathLen.refl hxS⟩
    have hfy : f y = false := by
      simp only [f, decide_eq_false_iff_not]
      exact hnotconn
    have hE_sub_J : ∀ i ∈ essentialIndices f ρ C, i ∈ J := by
      intro i hiE
      refine Classical.byContradiction (fun hi_notJ => ?_)
      have ⟨_, τ1, h1, τ2, h2, hdiff, hne⟩ := (mem_essentialIndices_iff f ρ C hlen i).mp hiE
      have hstep_conn : ∀ u v, u ∈ C → v ∈ C → differsOnlyAt i u v →
          f u = true → f v = false → False := by
        intro u v _ hvC hduv hfu hfv
        simp only [f, decide_eq_true_eq] at hfu
        simp only [f, decide_eq_false_iff_not] at hfv
        rcases hfu with ⟨k, hp⟩
        have huS : u ∈ S := flipPathLen_end_mem hp
        have ⟨_, huJ⟩ := (mem_coordSlice_iff C J base u).mp huS
        have hvS : v ∈ S := (mem_coordSlice_iff C J base v).mpr ⟨hvC, fun j hj => by
          have hji : j ≠ i := fun h => hi_notJ (h ▸ hj)
          rw [huJ j hj, hduv.2.2 j hji]⟩
        exact hfv ⟨k + 1, flipPathLen_trans hp (FlipPathLen.step huS hduv (FlipPathLen.refl hvS))⟩
      cases hf1 : f τ1 with
      | true =>
        cases hf2 : f τ2 with
        | true => exact hne (by rw [hf1, hf2])
        | false => exact hstep_conn τ1 τ2 h1 h2 hdiff hf1 hf2
      | false =>
        cases hf2 : f τ2 with
        | true =>
          have hdiff_symm : differsOnlyAt i τ2 τ1 :=
            ⟨hdiff.1.symm, Ne.symm hdiff.2.1, fun j hj => (hdiff.2.2 j hj).symm⟩
          exact hstep_conn τ2 τ1 h2 h1 hdiff_symm hf2 hf1
        | false => exact hne (by rw [hf1, hf2])
    have ⟨hxC, hxJ⟩ := (mem_coordSlice_iff C J base x).mp hxS
    have ⟨hyC, hyJ⟩ := (mem_coordSlice_iff C J base y).mp hyS
    have hagreeE : ∀ i ∈ essentialIndices f ρ C, x.getD i false = y.getD i false := fun i hiE => by
      have hiJ := hE_sub_J i hiE
      rw [← hxJ i hiJ, ← hyJ i hiJ]
    have hfeq : f x = f y := (resolvesB_iff f C (essentialIndices f ρ C)).mp (hall f) x hxC y hyC hagreeE
    rw [hfx, hfy] at hfeq
    cases hfeq
  · intro hconn f
    exact resolvesB_essentialIndices_of_allSlicesConnected ρ C hag hconn f

/-- T10(b5): Full three-way equivalence over arbitrary equal-length Boolean tables `C`
    of width `n` (with all coordinates unknown, `ρ = List.replicate n .unknown`):
    universal essential-read resolution ↔ connected coordinate slices ↔ isometric subgraph
    of `{0,1}^n` (partial cube in its given coordinates). -/
theorem universal_essential_resolves_iff_isIsometricSubgraph (n : Nat) (C : List (List Bool))
    (hlen : ∀ τ ∈ C, τ.length = n) :
    ((∀ f : List Bool → Bool,
        resolvesB f C (essentialIndices f (List.replicate n Val3.unknown) C) = true) ↔
      AllSlicesConnected n C) ∧
    (AllSlicesConnected n C ↔ IsIsometricSubgraph n C) := by
  have hag : ∀ τ ∈ C, agreesWith (List.replicate n Val3.unknown) τ = true := fun τ hτ =>
    (tb_agreesWith_replicate_unknown n τ).mpr (hlen τ hτ)
  have h1 := universal_essential_resolves_iff_allSlicesConnected (List.replicate n Val3.unknown) C hag
  rw [List.length_replicate] at h1
  exact ⟨h1, allSlicesConnected_iff_isIsometricSubgraph n C hlen⟩

/-! ### Part B Corollary: `consistentCompletions` Is an Isometric Subgraph -/

/-- T10(c1): Every guarded completion space `consistentCompletions mode cert ρ` is an
    isometric subgraph of `{0,1}^{|ρ|}` (proved directly from Theorem 9(b2)'s
    `consistentCompletions_adjacent_path`). -/
theorem consistentCompletions_isIsometricSubgraph {m : Nat} (mode : Mode) (cert : SubsetCert m)
    (ρ : List Val3) :
    IsIsometricSubgraph ρ.length (consistentCompletions mode cert ρ) := by
  let cs := consistentCompletions mode cert ρ
  have hlen : ∀ τ ∈ cs, τ.length = ρ.length := fun τ hτ =>
    tb_agreesWith_length ρ τ ((mem_consistentCompletions_iff mode cert ρ τ).mp hτ).1
  exact (allSlicesConnected_iff_isIsometricSubgraph ρ.length cs hlen).mp
    ((allSlicesConnected_iff_oneBitPath ρ.length cs hlen).mpr
      (fun x hx y hy => consistentCompletions_adjacent_path mode cert ρ x y hx hy))

/-- T10(c2): Direct recovery of Theorem 9(d) (`resolvesB_essentialIndices`) as a corollary
    of the general partial-cube / isometric-subgraph boundary Theorem 10. -/
theorem resolvesB_essentialIndices_via_tableBoundary {α : Type} [DecidableEq α] {m : Nat}
    (mode : Mode) (cert : SubsetCert m) (f : List Bool → α) (ρ : List Val3) :
    resolvesB f (consistentCompletions mode cert ρ)
      (essentialIndices f ρ (consistentCompletions mode cert ρ)) = true := by
  let cs := consistentCompletions mode cert ρ
  have hag : ∀ τ ∈ cs, agreesWith ρ τ = true := fun τ hτ =>
    ((mem_consistentCompletions_iff mode cert ρ τ).mp hτ).1
  have hiso := consistentCompletions_isIsometricSubgraph mode cert ρ
  have hconn := (allSlicesConnected_iff_isIsometricSubgraph ρ.length cs hiso.1).mpr hiso
  exact resolvesB_essentialIndices_of_allSlicesConnected ρ cs hag hconn f

end MarksIdentifiability

#print axioms MarksIdentifiability.mem_essentialIndices_iff_mem_all_resolving
#print axioms MarksIdentifiability.mem_essentialIndices_iff_mem_all_resolving_any
#print axioms MarksIdentifiability.isLeastResolving_iff_eq_essentialIndices
#print axioms MarksIdentifiability.hasLeastResolving_iff_resolvesB_essentialIndices
#print axioms MarksIdentifiability.inclusionMinimalResolvingSubsets_eq_singleton_essential_iff
#print axioms MarksIdentifiability.unique_inclusionMinimal_iff_resolvesB_essentialIndices
#print axioms MarksIdentifiability.nonempty_essential_not_resolving_xor_witness
#print axioms MarksIdentifiability.unique_minCard_not_least_witness
#print axioms MarksIdentifiability.allSlicesConnected_iff_isIsometricSubgraph
#print axioms MarksIdentifiability.allSlicesConnected_iff_oneBitPath
#print axioms MarksIdentifiability.resolvesB_essentialIndices_of_allSlicesConnected
#print axioms MarksIdentifiability.universal_essential_resolves_iff_allSlicesConnected
#print axioms MarksIdentifiability.universal_essential_resolves_iff_isIsometricSubgraph
#print axioms MarksIdentifiability.consistentCompletions_isIsometricSubgraph
#print axioms MarksIdentifiability.resolvesB_essentialIndices_via_tableBoundary
