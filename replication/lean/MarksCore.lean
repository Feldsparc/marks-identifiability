/-
  MarksCore.lean
  ==============
  Full Stage 2 Lean 4.35.0 formalization of Theorems T1–T5 for
  `studies/marks-identifiability/`.

  Core Lean 4 only (no Mathlib, no external imports, zero `sorry`,
  zero `admit`, zero `native_decide`, zero custom axioms).
-/

namespace MarksIdentifiability

/-- An opinion bloc with seat count `n` and scenario predicate `r : X → Bool`. -/
structure Op (X : Type) where
  n : Nat
  r : X → Bool

/-- Total seats across a list of opinion blocs. -/
def size {X : Type} : List (Op X) → Nat
  | [] => 0
  | o :: os => o.n + size os

/-- Total seats granting (`true`) on scenario `x`. -/
def yes {X : Type} : List (Op X) → X → Nat
  | [], _ => 0
  | o :: os, x => (if o.r x then o.n else 0) + yes os x

/-- Total seats refusing (`false`) on scenario `x`. -/
def no {X : Type} : List (Op X) → X → Nat
  | [], _ => 0
  | o :: os, x => (if o.r x then 0 else o.n) + no os x

/-- Three-valued outcome for full-court vote counting and doctrinal comparison. -/
inductive VoteOut where
  | grant
  | deny
  | tie
  deriving DecidableEq, Repr

/-- Three-valued outcome for Shared-Agreement (Williams 2017; Re 2019). -/
inductive SharedOut where
  | grant
  | deny
  | open_
  deriving DecidableEq, Repr

/-- Valid fractured precedent preconditions (excluding majority opinions). -/
def ValidFractured {X : Type} (S D : List (Op X)) (q : Nat) : Prop :=
  0 < q ∧ q ≤ size S ∧ (∀ o ∈ S, 0 < o.n ∧ o.n < q) ∧ (∀ d ∈ D, 0 < d.n)

/-- Odd participating bench (`N = 2q - 1`, e.g., 5, 7, 9). -/
def OddBench {X : Type} (S D : List (Op X)) (q : Nat) : Prop :=
  size S + size D + 1 = 2 * q

/-- Even participating bench (`N = 2q - 2`, e.g., 6, 8). -/
def EvenBench {X : Type} (S D : List (Op X)) (q : Nat) : Prop :=
  size S + size D + 2 = 2 * q

/-- Every winning opinion bloc is pivotal for quorum `q`. -/
def Needed {X : Type} (S : List (Op X)) (q : Nat) : Prop :=
  q ≤ size S ∧ ∀ o ∈ S, size S < q + o.n

/-- Monotone dissent: no dissenter grants unless every winning bloc grants. -/
def FarEnd {X : Type} (S D : List (Op X)) : Prop :=
  ∀ x, ∀ d ∈ D, d.r x = true → ∀ o ∈ S, o.r x = true

/-- Binary Asymmetric Plain-Refusal (`true` iff all winning blocs grant). -/
def PlainGrant {X : Type} (S : List (Op X)) (x : X) : Prop :=
  ∀ o ∈ S, o.r x = true

/-- Computable `VoteOut` version of Asymmetric Plain-Refusal. -/
def plainRefusal {X : Type} (S : List (Op X)) (x : X) : VoteOut :=
  if S.all (fun o => o.r x) then .grant else .deny

/-- Computable `SharedOut` version of Shared-Agreement. -/
def sharedAgreement {X : Type} (S : List (Op X)) (x : X) : SharedOut :=
  if S.all (fun o => o.r x) then .grant
  else if S.all (fun o => !(o.r x)) then .deny
  else .open_

/-- Binary full-court vote counting (`yes(S) + yes(D) ≥ q`). -/
def Votes {X : Type} (S D : List (Op X)) (q : Nat) (x : X) : Prop :=
  q ≤ yes S x + yes D x

/-- Three-valued full-court vote counting distinguishing even-bench ties. -/
def FullVotes3 {X : Type} (S D : List (Op X)) (q : Nat) (x : X) : VoteOut :=
  let y := yes S x + yes D x
  let n := size S + size D - y
  if q ≤ y then .grant
  else if q ≤ n then .deny
  else .tie

/-- Logical-subset *Marks* nesting condition for a winning bloc `k ∈ S`. -/
def Nested {X : Type} (S : List (Op X)) (k : Op X) : Prop :=
  ∀ x, k.r x = true → ∀ o ∈ S, o.r x = true

/-- Logical-subset *Marks* outcome given a nested winning bloc `k`. -/
def marksSubsetOf {X : Type} (k : Op X) (x : X) : VoteOut :=
  if k.r x then .grant else .deny

/-- Exact necessary-and-sufficient condition for `Votes ↔ PlainGrant`. -/
def NoSplitMajority {X : Type} (S D : List (Op X)) (q : Nat) : Prop :=
  ∀ x, (∃ b ∈ S, b.r x = false) → yes S x + yes D x < q

/-- Index-based domain richness: every winning slot `i : Fin S.length` has a
    scenario where only slot `i` refuses and all other slots `j ≠ i` grant.
    Requires no `S.Nodup` hypothesis. -/
def SingleRefusalRealizedIdx {X : Type} (S : List (Op X)) : Prop :=
  ∀ i : Fin S.length, ∃ x : X,
    (S.get i).r x = false ∧ ∀ j : Fin S.length, j ≠ i → (S.get j).r x = true

/-- Full Boolean winning-split domain richness (every Boolean vector on `S` is realized). -/
def FullWinningDomain {X : Type} (S : List (Op X)) : Prop :=
  ∀ f : Fin S.length → Bool, ∃ x : X, ∀ i : Fin S.length, (S.get i).r x = f i

/-- Seat sum of a Boolean mask over `Fin S.length`. -/
def yesMask {X : Type} : (S : List (Op X)) → (Fin S.length → Bool) → Nat
  | [], _ => 0
  | o :: os, f => (if f 0 then o.n else 0) + yesMask os (fun i => f i.succ)

/-- Four-regime structural partition of fractured precedents. -/
inductive Regime where
  | A -- Odd, Needed, |D| = 1
  | B -- Odd, Needed, |D| ≥ 2
  | C -- ¬Needed (spare winning bloc, including all odd unanimous fractures)
  | D -- Even, Needed
  deriving DecidableEq, Repr

/-- Exact structural regime membership predicate. -/
def inRegime {X : Type} (S D : List (Op X)) (q : Nat) : Regime → Prop
  | .A => OddBench S D q ∧ Needed S q ∧ D.length = 1
  | .B => OddBench S D q ∧ Needed S q ∧ 2 ≤ D.length
  | .C => ¬ Needed S q
  | .D => EvenBench S D q ∧ Needed S q

/-- Tie-free even-bench sub-regime D2 (no proper winning mask sums to `q - 1`). -/
def inRegimeD2 {X : Type} (S D : List (Op X)) (q : Nat) : Prop :=
  inRegime S D q .D ∧ ¬ (∃ f : Fin S.length → Bool, (∃ i, f i = false) ∧ yesMask S f + 1 = q)

/-! ### Helper arithmetic lemmas -/

theorem yes_le_size {X : Type} (L : List (Op X)) (x : X) : yes L x ≤ size L := by
  induction L with
  | nil => simp [yes, size]
  | cons o os ih =>
    simp only [yes, size]
    split <;> omega

theorem yes_add_no {X : Type} (L : List (Op X)) (x : X) : yes L x + no L x = size L := by
  induction L with
  | nil => simp [yes, no, size]
  | cons o os ih =>
    simp only [yes, no, size]
    split <;> omega

theorem yes_all {X : Type} {L : List (Op X)} {x : X} (h : ∀ o ∈ L, o.r x = true) :
    yes L x = size L := by
  induction L with
  | nil => rfl
  | cons o os ih =>
    have ho : o.r x = true := h o (by simp)
    have hos : ∀ a ∈ os, a.r x = true := fun a ha => h a (by simp [ha])
    simp [yes, size, ho, ih hos]

theorem yes_none {X : Type} {L : List (Op X)} {x : X} (h : ∀ o ∈ L, o.r x = false) :
    yes L x = 0 := by
  induction L with
  | nil => rfl
  | cons o os ih =>
    have ho : o.r x = false := h o (by simp)
    have hos : ∀ a ∈ os, a.r x = false := fun a ha => h a (by simp [ha])
    simp [yes, ho, ih hos]

theorem yes_le_size_sub_refuser {X : Type} {S : List (Op X)} {o : Op X} {x : X}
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

theorem yes_ge_granter {X : Type} {S : List (Op X)} {o : Op X} {x : X}
    (ho : o ∈ S) (hr : o.r x = true) :
    o.n ≤ yes S x := by
  induction S with
  | nil => simp at ho
  | cons a S ih =>
    simp only [yes]
    rcases List.mem_cons.mp ho with rfl | h
    · simp [hr]
    · have := ih h
      split <;> omega

theorem yes_all_except_idx {X : Type} (S : List (Op X)) (x : X) (i : Fin S.length)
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
      simp only [yes, size, hat, ↓reduceIte, List.get_eq_getElem, Fin.val_succ,
        List.getElem_cons_succ] at ht ⊢
      omega

theorem yes_eq_yesMask {X : Type} (S : List (Op X)) (x : X) :
    yes S x = yesMask S (fun i => (S.get i).r x) := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    simp only [yes, yesMask, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ] at ih ⊢
    rw [ih]
    rfl

theorem plainRefusal_deny_of_refuser {X : Type} {S : List (Op X)} {x : X}
    (href : ∃ b ∈ S, b.r x = false) :
    plainRefusal S x = .deny := by
  rcases href with ⟨b, hb, hbf⟩
  unfold plainRefusal
  have hnot : S.all (fun o => o.r x) = false := by
    rw [List.all_eq_false]
    exact ⟨b, hb, by simp [hbf]⟩
  simp [hnot]

/-! ### T1: Sharp Equivalence, Index-Based Necessity & Strict Separation from `FarEnd` -/

/-- T1(a): `Votes ↔ PlainGrant` everywhere iff `NoSplitMajority`. -/
theorem votes_iff_plain_iff_noSplitMajority {X : Type} {S D : List (Op X)} {q : Nat}
    (hq : q ≤ size S) :
    (∀ x, Votes S D q x ↔ PlainGrant S x) ↔ NoSplitMajority S D q := by
  constructor
  · intro h x ⟨b, hb, hbf⟩
    have hnp : ¬ PlainGrant S x := fun hp => by
      have := hp b hb
      rw [hbf] at this; contradiction
    have hnv : ¬ Votes S D q x := fun hv => hnp ((h x).mp hv)
    unfold Votes at hnv
    omega
  · intro hnsm x
    constructor
    · intro hv o ho
      cases hor : o.r x with
      | true => rfl
      | false =>
        have hlt := hnsm x ⟨o, ho, hor⟩
        unfold Votes at hv
        omega
    · intro hp
      unfold Votes
      have hy := yes_all hp
      omega

/-- T1(b): Under `FarEnd` and index-based `SingleRefusalRealizedIdx`,
    `NoSplitMajority ↔ Needed` (no `S.Nodup` hypothesis needed). -/
theorem needed_iff_noSplitMajority_under_farend {X : Type} {S D : List (Op X)} {q : Nat}
    (hq : q ≤ size S)
    (hfar : FarEnd S D)
    (hrich : SingleRefusalRealizedIdx S) :
    NoSplitMajority S D q ↔ Needed S q := by
  constructor
  · intro hnsm
    refine ⟨hq, fun o ho => ?_⟩
    rcases List.mem_iff_get.mp ho with ⟨i, rfl⟩
    rcases hrich i with ⟨x, hif, hother⟩
    have hsum := yes_all_except_idx S x i hif hother
    have hlt := hnsm x ⟨S.get i, List.get_mem S i, hif⟩
    omega
  · intro hneed x ⟨b, hb, hbf⟩
    have hyS : yes S x + b.n ≤ size S := yes_le_size_sub_refuser hb hbf
    have hbn : size S < q + b.n := hneed.2 b hb
    have hyD : yes D x = 0 := yes_none (fun d hd => by
      cases hdr : d.r x with
      | false => rfl
      | true =>
        have hbt := hfar x d hd hdr b hb
        rw [hbf] at hbt; contradiction)
    omega

/-- T1(c1): Exact crossover-gap characterization of `NoSplitMajority`. -/
theorem noSplitMajority_iff_crossover_lt_gap {X : Type} {S D : List (Op X)} {q : Nat} :
    NoSplitMajority S D q ↔
      ∀ x, (∃ b ∈ S, b.r x = false) → yes S x < q ∧ yes D x < q - yes S x := by
  constructor
  · intro h x href
    have hlt := h x href
    omega
  · intro h x href
    have ⟨h1, h2⟩ := h x href
    omega

/-- T1(c2): Constructive witness showing `NoSplitMajority` is strictly weaker
    than `FarEnd` even on a valid 9-Justice odd `Needed` bench:
    `S = (4, 1), D = (2, 2), q = 5`, with crossover `(D, G | G, D)`. -/
theorem noSplitMajority_strictly_weaker_than_farend :
    let S : List (Op Bool) := [⟨4, fun x => x⟩, ⟨1, fun _ => true⟩]
    let D : List (Op Bool) := [⟨2, fun x => !x⟩, ⟨2, fun _ => false⟩]
    ValidFractured S D 5 ∧ OddBench S D 5 ∧ Needed S 5 ∧
      NoSplitMajority S D 5 ∧ ¬ FarEnd S D := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · intro o ho; simp at ho; rcases ho with rfl | rfl <;> decide
    · intro d hd; simp at hd; rcases hd with rfl | rfl <;> decide
  · simp [OddBench, size]
  · refine ⟨by decide, ?_⟩
    intro o ho; simp at ho; rcases ho with rfl | rfl <;> decide
  · intro x href
    cases x
    · simp [yes]
    · rcases href with ⟨b, hb, hbf⟩
      simp at hb
      rcases hb with rfl | rfl <;> simp at hbf
  · intro hfar
    have h := hfar false ⟨2, fun x => !x⟩ (by simp) (by rfl) ⟨4, fun x => x⟩ (by simp)
    simp at h

/-! ### T2: Conflict Decomposition for Logical-Subset *Marks* -/

/-- T2(a): A nested winning bloc never conflicts with `Votes` when granting. -/
theorem subset_grant_never_conflicts {X : Type} {S D : List (Op X)} {q : Nat} {k : Op X}
    (hq : q ≤ size S) (hnest : Nested S k) :
    ∀ x, k.r x = true → Votes S D q x := by
  intro x hk
  unfold Votes
  have hy := yes_all (hnest x hk)
  omega

/-- T2(b): Exact two-mechanism conflict decomposition when a nested bloc refuses. -/
theorem subset_conflict_decomp {X : Type} {S D : List (Op X)} {q : Nat} {k : Op X}
    (_hk : k ∈ S) (_hnest : Nested S k) :
    ∀ x, (k.r x = false ∧ Votes S D q x) ↔
      (k.r x = false ∧ (q ≤ yes S x ∨ (yes S x < q ∧ 0 < yes D x ∧ q ≤ yes S x + yes D x))) := by
  intro x
  unfold Votes
  constructor
  · intro ⟨hkf, hv⟩
    refine ⟨hkf, ?_⟩
    by_cases hs : q ≤ yes S x
    · exact Or.inl hs
    · right
      refine ⟨by omega, ?_, hv⟩
      omega
  · intro ⟨hkf, hdisj⟩
    refine ⟨hkf, ?_⟩
    rcases hdisj with h1 | ⟨_, _, h2⟩ <;> omega

/-! ### T3: Odd-Bench Unanimous All-Blocs-Spare & MECE Four-Regime Partition -/

/-- T3(a1): On an odd bench with `D = []`, every winning bloc is spare. -/
theorem odd_unanimous_every_bloc_spare {X : Type} {S : List (Op X)} {q : Nat}
    (hvalid : ValidFractured S ([] : List (Op X)) q)
    (hodd : OddBench S ([] : List (Op X)) q) :
    ∀ o ∈ S, q ≤ size S - o.n := by
  rcases hvalid with ⟨_, _, hS, _⟩
  intro o ho
  have hon : o.n < q := (hS o ho).2
  simp [OddBench, size] at hodd
  omega

/-- T3(a2): Every odd-bench unanimous fracture has `¬Needed S q` (hence Regime C2). -/
theorem odd_unanimous_never_needed {X : Type} {S : List (Op X)} {q : Nat}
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

/-- T3(b): Mutual exclusivity and collective exhaustiveness of Regimes A, B, C, D. -/
theorem regimes_mece {X : Type} {S D : List (Op X)} {q : Nat}
    (hvalid : ValidFractured S D q)
    (hbench : OddBench S D q ∨ EvenBench S D q) :
    (∃ r : Regime, inRegime S D q r) ∧
      (∀ r1 r2 : Regime, inRegime S D q r1 → inRegime S D q r2 → r1 = r2) := by
  constructor
  · by_cases hneed : Needed S q
    · rcases hbench with hodd | heven
      · cases D with
        | nil => exact False.elim (odd_unanimous_never_needed hvalid hodd hneed)
        | cons d ds =>
          cases ds with
          | nil => exact ⟨.A, hodd, hneed, rfl⟩
          | cons d2 ds2 => exact ⟨.B, hodd, hneed, by simp⟩
      · exact ⟨.D, heven, hneed⟩
    · exact ⟨.C, hneed⟩
  · intro r1 r2 h1 h2
    have hne : ¬ (OddBench S D q ∧ EvenBench S D q) := by
      intro ⟨ho, he⟩
      unfold OddBench at ho
      unfold EvenBench at he
      omega
    cases r1 <;> cases r2 <;> simp only [inRegime] at h1 h2
    · rfl
    · omega
    · exact False.elim (h2 h1.2.1)
    · exact False.elim (hne ⟨h1.1, h2.1⟩)
    · omega
    · rfl
    · exact False.elim (h2 h1.2.1)
    · exact False.elim (hne ⟨h1.1, h2.1⟩)
    · exact False.elim (h1 h2.2.1)
    · exact False.elim (h1 h2.2.1)
    · rfl
    · exact False.elim (h1 h2.2)
    · exact False.elim (hne ⟨h2.1, h1.1⟩)
    · exact False.elim (hne ⟨h2.1, h1.1⟩)
    · exact False.elim (h2 h1.2)
    · rfl

/-! ### T4: Even-Bench Tie Attainability Dichotomy (D1 vs. D2) -/

/-- T4(a): On an even bench under `Needed ∧ FarEnd`, a split yields `.tie`
    iff `yes S x + 1 = q`. -/
theorem even_bench_tie_iff_yes_eq_q_sub_one {X : Type} {S D : List (Op X)} {q : Nat}
    (heven : EvenBench S D q)
    (hneed : Needed S q)
    (hfar : FarEnd S D) :
    ∀ x, (∃ b ∈ S, b.r x = false) →
      (FullVotes3 S D q x = .tie ↔ yes S x + 1 = q) := by
  intro x ⟨b, hb, hbf⟩
  have hyS : yes S x + b.n ≤ size S := yes_le_size_sub_refuser hb hbf
  have hbn : size S < q + b.n := hneed.2 b hb
  have hyD : yes D x = 0 := yes_none (fun d hd => by
    cases hdr : d.r x with
    | false => rfl
    | true =>
      have hbt := hfar x d hd hdr b hb
      rw [hbf] at hbt; contradiction)
  have hN : size S + size D = 2 * q - 2 := by unfold EvenBench at heven; omega
  unfold FullVotes3
  simp only [hyD, Nat.add_zero]
  have hnotg : ¬ (q ≤ yes S x) := by omega
  simp only [hnotg, ↓reduceIte]
  constructor
  · intro htie
    by_cases hden : q ≤ size S + size D - yes S x
    · simp [hden] at htie
    · omega
  · intro heq
    have hnotd : ¬ (q ≤ size S + size D - yes S x) := by omega
    simp [hnotd]

/-- T4(b): Over any full Boolean winning-split domain, an even-bench tie exists
    under `Needed ∧ FarEnd` iff some proper winning mask sums to `q - 1`. -/
theorem even_bench_tie_subset_realizable {X : Type} {S D : List (Op X)} {q : Nat}
    (heven : EvenBench S D q)
    (hneed : Needed S q)
    (hfar : FarEnd S D)
    (hdom : FullWinningDomain S) :
    (∃ x : X, (∃ b ∈ S, b.r x = false) ∧ FullVotes3 S D q x = .tie) ↔
      (∃ f : Fin S.length → Bool, (∃ i, f i = false) ∧ yesMask S f + 1 = q) := by
  constructor
  · rintro ⟨x, href, htie⟩
    have hy := (even_bench_tie_iff_yes_eq_q_sub_one heven hneed hfar x href).mp htie
    refine ⟨fun i => (S.get i).r x, ?_, ?_⟩
    · rcases href with ⟨b, hb, hbf⟩
      rcases List.mem_iff_get.mp hb with ⟨i, rfl⟩
      exact ⟨i, hbf⟩
    · rw [← yes_eq_yesMask S x]
      exact hy
  · rintro ⟨f, ⟨i, hfi⟩, hsum⟩
    rcases hdom f with ⟨x, hx⟩
    have href : ∃ b ∈ S, b.r x = false :=
      ⟨S.get i, List.get_mem S i, by rw [hx i, hfi]⟩
    refine ⟨x, href, ?_⟩
    rw [even_bench_tie_iff_yes_eq_q_sub_one heven hneed hfar x href]
    rw [yes_eq_yesMask S x]
    have hfeq : (fun j : Fin S.length => (S.get j).r x) = f := funext hx
    rw [hfeq]
    exact hsum

/-- Concrete Regime D1 witness (`8` seats): `S = (4, 1), D = (3), q = 5` admits a tie. -/
theorem even_4_1_3_admits_tie :
    let S : List (Op Bool) := [⟨4, fun _ => true⟩, ⟨1, fun x => x⟩]
    let D : List (Op Bool) := [⟨3, fun _ => false⟩]
    ValidFractured S D 5 ∧ inRegime S D 5 .D ∧ FarEnd S D ∧
      FullVotes3 S D 5 false = .tie := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · intro o ho; simp at ho; rcases ho with rfl | rfl <;> decide
    · intro d hd; simp at hd; rcases hd with rfl; decide
  · refine ⟨by simp [EvenBench, size], by decide, ?_⟩
    intro o ho; simp at ho; rcases ho with rfl | rfl <;> decide
  · intro x d hd hdr
    simp at hd; rcases hd with rfl; simp at hdr
  · decide

/-- Concrete Regime D2 witness (`8` seats): `S = (3, 3), D = (2), q = 5` is tie-free under `FarEnd`. -/
theorem even_3_3_2_tie_free {X : Type} (r1 r2 rd : X → Bool)
    (hfar : FarEnd [⟨3, r1⟩, ⟨3, r2⟩] [⟨2, rd⟩]) :
    ∀ x, (∃ b ∈ ([⟨3, r1⟩, ⟨3, r2⟩] : List (Op X)), b.r x = false) →
      FullVotes3 [⟨3, r1⟩, ⟨3, r2⟩] [⟨2, rd⟩] 5 x = .deny := by
  intro x href
  have hyD : yes ([⟨2, rd⟩] : List (Op X)) x = 0 := yes_none (fun d hd => by
    cases hdr : d.r x with
    | false => rfl
    | true =>
      rcases href with ⟨b, hb, hbf⟩
      have := hfar x d hd hdr b hb
      rw [hbf] at this; contradiction)
  rcases href with ⟨b, hb, hbf⟩
  have hyS : yes ([⟨3, r1⟩, ⟨3, r2⟩] : List (Op X)) x ≤ 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> simp only [yes] <;> cases h1 : r1 x <;> cases h2 : r2 x <;> simp_all
  unfold FullVotes3
  have hsize : size ([⟨3, r1⟩, ⟨3, r2⟩] : List (Op X)) + size ([⟨2, rd⟩] : List (Op X)) = 8 := by
    simp [size]
  rw [hyD, Nat.add_zero, hsize]
  have hng : ¬ (5 ≤ yes ([⟨3, r1⟩, ⟨3, r2⟩] : List (Op X)) x) := by omega
  have hnd : 5 ≤ 8 - yes ([⟨3, r1⟩, ⟨3, r2⟩] : List (Op X)) x := by omega
  simp [hng, hnd]

/-! ### T5: Exact Observational Coincidence in Regimes A, B, and D2 -/

/-- T5(a): Under `FarEnd`, in Regimes A, B, and D2, on every split scenario `x`,
    `plainRefusal`, `FullVotes3`, every nested `marksSubsetOf k`, and every
    dissenter `d ∈ D` all produce `Deny` (`false`). -/
theorem regimes_A_B_D2_monotone_coincidence {X : Type} {S D : List (Op X)} {q : Nat}
    (_hvalid : ValidFractured S D q)
    (hfar : FarEnd S D)
    (hreg : inRegime S D q .A ∨ inRegime S D q .B ∨ inRegimeD2 S D q) :
    ∀ x, (∃ b ∈ S, b.r x = false) →
      plainRefusal S x = .deny ∧
      FullVotes3 S D q x = .deny ∧
      (∀ k ∈ S, Nested S k → marksSubsetOf k x = .deny) ∧
      (∀ d ∈ D, d.r x = false) := by
  intro x href
  rcases href with ⟨b, hb, hbf⟩
  have hdall : ∀ d ∈ D, d.r x = false := by
    intro d hd
    cases hdr : d.r x with
    | false => rfl
    | true =>
      have := hfar x d hd hdr b hb
      rw [hbf] at this; contradiction
  have hyD : yes D x = 0 := yes_none hdall
  have hplain : plainRefusal S x = .deny := plainRefusal_deny_of_refuser ⟨b, hb, hbf⟩
  have hmarks : ∀ k ∈ S, Nested S k → marksSubsetOf k x = .deny := by
    intro k _ hnest
    unfold marksSubsetOf
    cases hkr : k.r x with
    | false => rfl
    | true =>
      have := hnest x hkr b hb
      rw [hbf] at this; contradiction
  have hneed : Needed S q := by
    rcases hreg with hA | hB | hD2
    · exact hA.2.1
    · exact hB.2.1
    · exact hD2.1.2
  have hyS_lt : yes S x < q := by
    have h1 := yes_le_size_sub_refuser hb hbf
    have h2 := hneed.2 b hb
    omega
  have hvotes : FullVotes3 S D q x = .deny := by
    unfold FullVotes3
    simp only [hyD, Nat.add_zero]
    have hng : ¬ (q ≤ yes S x) := by omega
    simp only [hng, ↓reduceIte]
    rcases hreg with hA | hB | hD2
    · have hodd := hA.1
      unfold OddBench at hodd
      have hden : q ≤ size S + size D - yes S x := by omega
      simp [hden]
    · have hodd := hB.1
      unfold OddBench at hodd
      have hden : q ≤ size S + size D - yes S x := by omega
      simp [hden]
    · have heven := hD2.1.1
      have hnotie := hD2.2
      unfold EvenBench at heven
      have hne : yes S x + 1 ≠ q := by
        intro heq
        apply hnotie
        refine ⟨fun i => (S.get i).r x, ?_, ?_⟩
        · rcases List.mem_iff_get.mp hb with ⟨i, rfl⟩
          exact ⟨i, hbf⟩
        · rw [← yes_eq_yesMask S x]; exact heq
      have hden : q ≤ size S + size D - yes S x := by omega
      simp [hden]
  exact ⟨hplain, hvotes, hmarks, hdall⟩

/-- T5(b): In Regime A (`OddBench ∧ Needed ∧ D = [d]`), even WITHOUT `FarEnd`,
    on every genuine winning split (`∃ a ∈ S, a.r x = true` and `∃ b ∈ S, b.r x = false`),
    `FullVotes3` tracks the lone dissent `d` identically. -/
theorem regime_A_split_follows_dissent {X : Type} {S : List (Op X)} {d : Op X} {q : Nat}
    (hodd : OddBench S [d] q)
    (hneed : Needed S q) :
    ∀ x, (∃ a ∈ S, a.r x = true) → (∃ b ∈ S, b.r x = false) →
      FullVotes3 S [d] q x = (if d.r x then .grant else .deny) := by
  intro x ⟨a, ha, hat⟩ ⟨b, hb, hbf⟩
  have hN : size S + d.n + 1 = 2 * q := by
    simpa [OddBench, size] using hodd
  have ha_ge : a.n ≤ yes S x := yes_ge_granter ha hat
  have ha_need : size S < q + a.n := hneed.2 a ha
  have hb_le : yes S x + b.n ≤ size S := yes_le_size_sub_refuser hb hbf
  have hb_need : size S < q + b.n := hneed.2 b hb
  unfold FullVotes3
  cases hdr : d.r x with
  | true =>
    have hyD : yes [d] x = d.n := by simp [yes, hdr]
    have hq_le : q ≤ yes S x + yes [d] x := by omega
    simp [hq_le]
  | false =>
    have hyD : yes [d] x = 0 := by simp [yes, hdr]
    have hng : ¬ (q ≤ yes S x + yes [d] x) := by omega
    have hden : q ≤ size S + size [d] - (yes S x + yes [d] x) := by
      simp only [size, Nat.add_zero, hyD] at *
      omega
    simp [hng, hden]

end MarksIdentifiability

#print axioms MarksIdentifiability.votes_iff_plain_iff_noSplitMajority
#print axioms MarksIdentifiability.needed_iff_noSplitMajority_under_farend
#print axioms MarksIdentifiability.noSplitMajority_iff_crossover_lt_gap
#print axioms MarksIdentifiability.noSplitMajority_strictly_weaker_than_farend
#print axioms MarksIdentifiability.subset_grant_never_conflicts
#print axioms MarksIdentifiability.subset_conflict_decomp
#print axioms MarksIdentifiability.odd_unanimous_every_bloc_spare
#print axioms MarksIdentifiability.odd_unanimous_never_needed
#print axioms MarksIdentifiability.regimes_mece
#print axioms MarksIdentifiability.even_bench_tie_iff_yes_eq_q_sub_one
#print axioms MarksIdentifiability.even_bench_tie_subset_realizable
#print axioms MarksIdentifiability.even_4_1_3_admits_tie
#print axioms MarksIdentifiability.even_3_3_2_tie_free
#print axioms MarksIdentifiability.regimes_A_B_D2_monotone_coincidence
#print axioms MarksIdentifiability.regime_A_split_follows_dissent
