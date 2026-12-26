/-
Stage 1 Prototype (Revision 3): Structural Regimes, Index-Based Sharp Equivalence,
Odd-Unanimous All-Blocs-Spare, and Even-Bench Tie Attainability (Core Lean 4.35.0).

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
Resolves Stage 1 Round 2 findings R2-1 (Fin-index `SingleRefusalRealized`, removing
the `S.Nodup` requirement and matching DESIGN.md 1-to-1) and Lean traceability checks.
-/

namespace MarksIdentifiability

structure Op (X : Type) where
  n : Nat
  r : X → Bool

variable {X : Type}

def size : List (Op X) → Nat
  | [] => 0
  | o :: os => o.n + size os

def yes : List (Op X) → X → Nat
  | [], _ => 0
  | o :: os, x => (if o.r x then o.n else 0) + yes os x

inductive Tri where
  | grant
  | deny
  | tie
  deriving DecidableEq, Repr

@[reducible] def Votes (S D : List (Op X)) (q : Nat) (x : X) : Prop :=
  q ≤ yes S x + yes D x

def FullVotes3 (S D : List (Op X)) (q : Nat) (x : X) : Tri :=
  let y := yes S x + yes D x
  let tot := size S + size D
  if q ≤ y then .grant
  else if q ≤ tot - y then .deny
  else .tie

@[reducible] def PlainGrant (S : List (Op X)) (x : X) : Prop :=
  ∀ o ∈ S, o.r x = true

@[reducible] def Needed (S : List (Op X)) (q : Nat) : Prop :=
  q ≤ size S ∧ ∀ o ∈ S, size S < q + o.n

@[reducible] def FarEnd (S D : List (Op X)) : Prop :=
  ∀ x, ∀ d ∈ D, d.r x = true → ∀ o ∈ S, o.r x = true

@[reducible] def Nested (S : List (Op X)) (k : Op X) : Prop :=
  ∀ x, k.r x = true → ∀ o ∈ S, o.r x = true

@[reducible] def ValidFractured (S D : List (Op X)) (q : Nat) : Prop :=
  0 < q ∧
  q ≤ size S ∧
  (∀ o ∈ S, 0 < o.n ∧ o.n < q) ∧
  (∀ d ∈ D, 0 < d.n)

@[reducible] def OddBench (S D : List (Op X)) (q : Nat) : Prop :=
  size S + size D + 1 = 2 * q

@[reducible] def EvenBench (S D : List (Op X)) (q : Nat) : Prop :=
  size S + size D + 2 = 2 * q

/-- Exact sharp necessary-and-sufficient condition for `Votes ↔ PlainGrant`. -/
@[reducible] def NoSplitMajority (S D : List (Op X)) (q : Nat) : Prop :=
  ∀ x, (∃ b ∈ S, b.r x = false) → yes S x + yes D x < q

/-- Index-based single-bloc refusal realizability (R2-1: requires NO `S.Nodup` hypothesis,
    remaining valid even when two distinct blocs carry identical `(n, r)` records). -/
@[reducible] def SingleRefusalRealizedIdx (S : List (Op X)) : Prop :=
  ∀ i : Fin S.length, ∃ x : X,
    (S.get i).r x = false ∧ ∀ j : Fin S.length, j ≠ i → (S.get j).r x = true

/-! ### Basic Counting Lemmas -/

theorem yes_all {S : List (Op X)} {x : X} (h : ∀ o ∈ S, o.r x = true) :
    yes S x = size S := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    have ha : a.r x = true := h a (by simp)
    have ht := ih (fun o ho => h o (by simp [ho]))
    simp [yes, size, ha, ht]

theorem yes_none {S : List (Op X)} {x : X} (h : ∀ o ∈ S, o.r x = false) :
    yes S x = 0 := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    have ha : a.r x = false := h a (by simp)
    have ht := ih (fun o ho => h o (by simp [ho]))
    simp [yes, ha, ht]

theorem yes_le_size (S : List (Op X)) (x : X) : yes S x ≤ size S := by
  induction S with
  | nil => simp [yes, size]
  | cons a S ih =>
    simp only [yes, size]
    split <;> omega

theorem yes_refuse {S : List (Op X)} {x : X} {o : Op X}
    (ho : o ∈ S) (hr : o.r x = false) :
    yes S x + o.n ≤ size S := by
  induction S with
  | nil => simp at ho
  | cons a S ih =>
    simp only [yes, size]
    rcases List.mem_cons.mp ho with rfl | h
    · have := yes_le_size S x
      simp [hr]; omega
    · have := ih h
      split <;> omega

/-- Index-based single-refusal sum identity: holds for ANY list `S` (no `Nodup` needed). -/
theorem yes_all_except_idx (S : List (Op X)) (x : X) (i : Fin S.length)
    (hif : (S.get i).r x = false)
    (hother : ∀ j : Fin S.length, j ≠ i → (S.get j).r x = true) :
    yes S x + (S.get i).n = size S := by
  induction S with
  | nil => exact Fin.elim0 i
  | cons a S ih =>
    cases i using Fin.cases with
    | zero =>
      have hbf : a.r x = false := hif
      have hall : ∀ o ∈ S, o.r x = true := by
        intro o ho
        rcases List.mem_iff_get.mp ho with ⟨k, rfl⟩
        exact hother k.succ (Fin.succ_ne_zero k)
      have hy := yes_all hall
      simp [yes, size, hbf, hy]; omega
    | succ i' =>
      have hat : a.r x = true := hother 0 (Fin.succ_ne_zero i').symm
      have ht := ih i' hif (fun j hj => hother j.succ (fun heq => hj (Fin.succ_inj.mp heq)))
      simp only [yes, size, hat, ↓reduceIte, List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ] at ht ⊢
      omega

/-! ### T3: Odd-Bench Unanimous All-Blocs-Spare & MECE Regimes A–D -/

theorem odd_unanimous_every_bloc_spare {S : List (Op X)} {q : Nat}
    (hvalid : ValidFractured S ([] : List (Op X)) q)
    (hodd : OddBench S ([] : List (Op X)) q) :
    ∀ o ∈ S, q ≤ size S - o.n := by
  rcases hvalid with ⟨_, _, hS, _⟩
  intro o ho
  have hon : o.n < q := (hS o ho).2
  simp [OddBench, size] at hodd
  omega

theorem odd_unanimous_never_needed {S : List (Op X)} {q : Nat}
    (hvalid : ValidFractured S ([] : List (Op X)) q)
    (hodd : OddBench S ([] : List (Op X)) q) :
    ¬ Needed S q := by
  intro hn
  have hqpos := hvalid.1
  have hqle := hvalid.2.1
  cases S with
  | nil =>
    simp [size] at hqle
    omega
  | cons o os =>
    have hsp := odd_unanimous_every_bloc_spare hvalid hodd o (by simp)
    have hneed := hn.2 o (by simp)
    omega

inductive Regime where
  | A -- Odd ∧ Needed ∧ |D| = 1
  | B -- Odd ∧ Needed ∧ |D| ≥ 2
  | C -- ¬ Needed (spare winning bloc, including all odd unanimous fractures)
  | D -- Even ∧ Needed
  deriving DecidableEq, Repr

@[reducible] def InRegime (S D : List (Op X)) (q : Nat) : Regime → Prop
  | .A => OddBench S D q ∧ Needed S q ∧ D.length = 1
  | .B => OddBench S D q ∧ Needed S q ∧ 2 ≤ D.length
  | .C => ¬ Needed S q
  | .D => EvenBench S D q ∧ Needed S q

theorem regimes_exhaustive {S D : List (Op X)} {q : Nat}
    (hvalid : ValidFractured S D q)
    (hbench : OddBench S D q ∨ EvenBench S D q) :
    InRegime S D q .A ∨ InRegime S D q .B ∨ InRegime S D q .C ∨ InRegime S D q .D := by
  by_cases hn : Needed S q
  · rcases hbench with hodd | heven
    · cases D with
      | nil =>
        exfalso
        exact odd_unanimous_never_needed hvalid hodd hn
      | cons d ds =>
        cases ds with
        | nil => exact Or.inl ⟨hodd, hn, rfl⟩
        | cons d2 ds2 => exact Or.inr (Or.inl ⟨hodd, hn, by simp⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨heven, hn⟩))
  · exact Or.inr (Or.inr (Or.inl hn))

theorem regimes_mutually_exclusive {S D : List (Op X)} {q : Nat}
    {r1 r2 : Regime} (h1 : InRegime S D q r1) (h2 : InRegime S D q r2) :
    r1 = r2 := by
  cases r1 <;> cases r2
  all_goals first
    | rfl
    | (rcases h1 with ⟨_, hn1, _⟩; exact absurd hn1 h2)
    | (rcases h2 with ⟨_, hn2, _⟩; exact absurd hn2 h1)
    | (rcases h1 with ⟨_, hn1⟩; exact absurd hn1 h2)
    | (rcases h2 with ⟨_, hn2⟩; exact absurd hn2 h1)
    | (rcases h1 with ⟨_, _, hl1⟩; rcases h2 with ⟨_, _, hl2⟩; omega)
    | (rcases h1 with ⟨ho, _, _⟩; rcases h2 with ⟨he, _⟩; simp [OddBench, EvenBench] at ho he; omega)
    | (rcases h1 with ⟨he, _⟩; rcases h2 with ⟨ho, _, _⟩; simp [OddBench, EvenBench] at ho he; omega)

theorem regimes_mece {S D : List (Op X)} {q : Nat}
    (hvalid : ValidFractured S D q)
    (hbench : OddBench S D q ∨ EvenBench S D q) :
    ∃ r : Regime, InRegime S D q r ∧ ∀ r', InRegime S D q r' → r' = r := by
  rcases regimes_exhaustive hvalid hbench with hA | hB | hC | hD
  · exact ⟨.A, hA, fun _ hr => regimes_mutually_exclusive hr hA⟩
  · exact ⟨.B, hB, fun _ hr => regimes_mutually_exclusive hr hB⟩
  · exact ⟨.C, hC, fun _ hr => regimes_mutually_exclusive hr hC⟩
  · exact ⟨.D, hD, fun _ hr => regimes_mutually_exclusive hr hD⟩

/-! ### T1 & T2: Sharp Necessary-and-Sufficient Equivalence and Separation from FarEnd -/

theorem votes_iff_plain_iff_noSplitMajority {S D : List (Op X)} {q : Nat}
    (hq : q ≤ size S) :
    (∀ x, Votes S D q x ↔ PlainGrant S x) ↔ NoSplitMajority S D q := by
  constructor
  · intro heq x ⟨b, hb, hbf⟩
    have hnot : ¬ Votes S D q x := by
      intro hv
      have hp := (heq x).mp hv b hb
      rw [hbf] at hp
      cases hp
    exact Nat.lt_of_not_le hnot
  · intro hnsm x
    constructor
    · intro hv o ho
      cases hr : o.r x with
      | true => rfl
      | false =>
        have hlt := hnsm x ⟨o, ho, hr⟩
        exact absurd hv (Nat.not_le_of_lt hlt)
    · intro hp
      have hy := yes_all hp
      show q ≤ yes S x + yes D x
      omega

/-- **T1(b) (Index-Formulated, No `Nodup` Needed — R2-1):** Under `FarEnd` and
    `SingleRefusalRealizedIdx`, `NoSplitMajority S D q ↔ Needed S q`. -/
theorem needed_iff_noSplitMajority_under_farend {S D : List (Op X)} {q : Nat}
    (hq : q ≤ size S) (hf : FarEnd S D) (hreal : SingleRefusalRealizedIdx S) :
    NoSplitMajority S D q ↔ Needed S q := by
  constructor
  · intro hnsm
    refine ⟨hq, fun b hb => ?_⟩
    rcases List.mem_iff_get.mp hb with ⟨i, rfl⟩
    rcases hreal i with ⟨x, hif, hother⟩
    have hlt := hnsm x ⟨S.get i, List.get_mem S i, hif⟩
    have hy := yes_all_except_idx S x i hif hother
    omega
  · intro hn x ⟨b, hb, hbf⟩
    have hD : yes D x = 0 := yes_none (fun d hd => by
      cases hdx : d.r x with
      | false => rfl
      | true => exact absurd (hf x d hd hdx b hb) (by simp [hbf]))
    have hr := yes_refuse hb hbf
    have hnb := hn.2 b hb
    omega

theorem noSplitMajority_iff_crossover_lt_gap {S D : List (Op X)} {q : Nat} :
    NoSplitMajority S D q ↔
      ∀ x, (∃ b ∈ S, b.r x = false) → yes S x < q ∧ yes D x < q - yes S x := by
  constructor
  · intro h x hsplit
    have hlt := h x hsplit
    omega
  · intro h x hsplit
    have ⟨_, h2⟩ := h x hsplit
    omega

theorem noSplitMajority_strictly_weaker_than_farend :
    ∃ (S D : List (Op Bool)) (q : Nat),
      ValidFractured S D q ∧ OddBench S D q ∧ Needed S q ∧
      NoSplitMajority S D q ∧ ¬ FarEnd S D := by
  let s1 : Op Bool := ⟨4, fun x => !x⟩
  let s2 : Op Bool := ⟨1, fun _ => true⟩
  let d1 : Op Bool := ⟨2, fun x => x⟩
  let d2 : Op Bool := ⟨2, fun _ => false⟩
  refine ⟨[s1, s2], [d1, d2], 5, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> decide
    · intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> decide
  · decide
  · refine ⟨by decide, ?_⟩
    intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> decide
  · intro x hsplit
    cases x
    · rcases hsplit with ⟨b, hb, hbf⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> simp [s1, s2] at hbf
    · decide
  · intro hf
    have h := hf true d1 (by simp) rfl s1 (by simp)
    simp [s1] at h

theorem subset_grant_never_conflicts {S D : List (Op X)} {q : Nat} {k : Op X}
    (hq : q ≤ size S) (hnest : Nested S k) (x : X) (hk : k.r x = true) :
    Votes S D q x := by
  have hy := yes_all (hnest x hk)
  show q ≤ yes S x + yes D x
  omega

theorem subset_conflict_decomp {S D : List (Op X)} {q : Nat} {k : Op X}
    (x : X) :
    (k.r x = false ∧ Votes S D q x) ↔
      (k.r x = false ∧ q ≤ yes S x) ∨
      (k.r x = false ∧ yes S x < q ∧ 0 < yes D x ∧ q ≤ yes S x + yes D x) := by
  constructor
  · rintro ⟨hkf, hv⟩
    by_cases hS : q ≤ yes S x
    · exact Or.inl ⟨hkf, hS⟩
    · refine Or.inr ⟨hkf, Nat.lt_of_not_le hS, ?_, hv⟩
      show 0 < yes D x
      have : q ≤ yes S x + yes D x := hv
      omega
  · rintro (⟨hkf, hS⟩ | ⟨hkf, _, _, hv⟩)
    · exact ⟨hkf, by show q ≤ yes S x + yes D x; omega⟩
    · exact ⟨hkf, hv⟩

/-! ### T4: Even-Bench Pointwise Tie Criterion & D1 vs D2 Witnesses -/

theorem even_bench_tie_iff_yes_eq_q_sub_one {S D : List (Op X)} {q : Nat} {x : X}
    (heven : EvenBench S D q) (hn : Needed S q) (hf : FarEnd S D)
    (hsplit : ∃ b ∈ S, b.r x = false) :
    FullVotes3 S D q x = .tie ↔ yes S x + 1 = q := by
  rcases hsplit with ⟨b, hb, hbf⟩
  have hD : yes D x = 0 := yes_none (fun d hd => by
    cases hdx : d.r x with
    | false => rfl
    | true => exact absurd (hf x d hd hdx b hb) (by simp [hbf]))
  have hr := yes_refuse hb hbf
  have hnb := hn.2 b hb
  have hylt : yes S x < q := by omega
  simp only [FullVotes3, hD, Nat.add_zero]
  have hnotq : ¬ (q ≤ yes S x) := Nat.not_le_of_lt hylt
  simp only [hnotq, ↓reduceIte]
  simp only [EvenBench] at heven
  constructor
  · intro htie
    by_cases hdeny : q ≤ size S + size D - yes S x
    · simp [hdeny] at htie
    · omega
  · intro heq
    have hnotd : ¬ (q ≤ size S + size D - yes S x) := by omega
    simp [hnotd]

theorem even_4_1_3_admits_tie :
    let s1 : Op Unit := ⟨4, fun _ => true⟩
    let s2 : Op Unit := ⟨1, fun _ => false⟩
    let d1 : Op Unit := ⟨3, fun _ => false⟩
    EvenBench [s1, s2] [d1] 5 ∧ Needed [s1, s2] 5 ∧ FullVotes3 [s1, s2] [d1] 5 () = .tie := by
  refine ⟨by decide, ⟨by decide, ?_⟩, by decide⟩
  intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl <;> decide

theorem even_3_3_2_tie_free {X : Type} (r1 r2 rd : X → Bool)
    (hf : FarEnd [⟨3, r1⟩, ⟨3, r2⟩] [⟨2, rd⟩]) (x : X)
    (hsplit : r1 x = false ∨ r2 x = false) :
    FullVotes3 [⟨3, r1⟩, ⟨3, r2⟩] [⟨2, rd⟩] 5 x = .deny := by
  have hrd : rd x = false := by
    cases h : rd x with
    | false => rfl
    | true =>
      rcases hsplit with h1 | h2
      · have := hf x ⟨2, rd⟩ (by simp) h ⟨3, r1⟩ (by simp); simp [h1] at this
      · have := hf x ⟨2, rd⟩ (by simp) h ⟨3, r2⟩ (by simp); simp [h2] at this
  cases h1 : r1 x <;> cases h2 : r2 x <;> simp [FullVotes3, yes, size, hrd, h1, h2] at hsplit ⊢

end MarksIdentifiability

#print axioms MarksIdentifiability.odd_unanimous_every_bloc_spare
#print axioms MarksIdentifiability.odd_unanimous_never_needed
#print axioms MarksIdentifiability.regimes_mece
#print axioms MarksIdentifiability.votes_iff_plain_iff_noSplitMajority
#print axioms MarksIdentifiability.needed_iff_noSplitMajority_under_farend
#print axioms MarksIdentifiability.noSplitMajority_iff_crossover_lt_gap
#print axioms MarksIdentifiability.noSplitMajority_strictly_weaker_than_farend
#print axioms MarksIdentifiability.subset_grant_never_conflicts
#print axioms MarksIdentifiability.subset_conflict_decomp
#print axioms MarksIdentifiability.even_bench_tie_iff_yes_eq_q_sub_one
#print axioms MarksIdentifiability.even_4_1_3_admits_tie
#print axioms MarksIdentifiability.even_3_3_2_tie_free
