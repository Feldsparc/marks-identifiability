/-
  SpatialSeparation.lean
  ======================
  Full Stage 2 Lean 4.35.0 formalization of Theorem T6(a) (Tied-Tier 1D
  Threshold Separation sharpening Kornhauser & Sager 1993 pp. 46–47 and
  Stearns 2021) and Theorem T6(b) (2D Cross-Cutting Non-Nesting with
  explicit odd/even bench parity).

  Core Lean 4 only; depends only on `MarksCore`.
-/
import MarksCore

namespace MarksIdentifiability

/-! ### T6(a): Tied-Tier 1D Spatial Threshold Separation -/

/-- A 1D threshold opinion bloc: weight `n` and integer threshold `t`,
    granting on scenario `x : Nat` iff `x ≤ t`. -/
structure ThOp where
  n : Nat
  t : Nat
  deriving DecidableEq, Repr

/-- Convert a 1D threshold bloc to a general `Op Nat`. -/
def ThOp.toOp (o : ThOp) : Op Nat :=
  ⟨o.n, fun x => decide (x ≤ o.t)⟩

/-- Convert a list of threshold blocs to `List (Op Nat)`. -/
def toOps (L : List ThOp) : List (Op Nat) :=
  L.map ThOp.toOp

/-- Minimum winning threshold across a non-empty list of threshold blocs. -/
def minThresh : List ThOp → Nat
  | [] => 0
  | [o] => o.t
  | o :: o2 :: os => min o.t (minThresh (o2 :: os))

/-- Total seat weight of winning blocs with threshold `≥ c`. -/
def survivingWeight : List ThOp → Nat → Nat
  | [], _ => 0
  | o :: os, c => (if c ≤ o.t then o.n else 0) + survivingWeight os c

/-- Total seat weight of winning blocs at the exact minimum threshold `t_min`. -/
def minTierWeight (S : List ThOp) (tmin : Nat) : Nat :=
  match S with
  | [] => 0
  | o :: os => (if o.t = tmin then o.n else 0) + minTierWeight os tmin

/-- Valid 1D threshold fractured precedent at original case `x0`. -/
def ValidThresh (S D : List ThOp) (x0 q : Nat) : Prop :=
  ValidFractured (toOps S) (toOps D) q ∧
  (∀ o ∈ S, x0 ≤ o.t) ∧
  (∀ d ∈ D, d.t < x0)

theorem size_toOps (L : List ThOp) :
    size (toOps L) = L.foldr (fun o acc => o.n + acc) 0 := by
  induction L with
  | nil => rfl
  | cons o os ih =>
    simp only [toOps, List.map_cons, size, ThOp.toOp, List.foldr_cons] at ih ⊢
    omega

theorem yes_toOps_eq_survivingWeight (L : List ThOp) (x : Nat) :
    yes (toOps L) x = survivingWeight L x := by
  induction L with
  | nil => rfl
  | cons o os ih =>
    simp only [toOps, List.map_cons, yes, ThOp.toOp, survivingWeight, decide_eq_true_eq] at ih ⊢
    rw [ih]

theorem minThresh_le {S : List ThOp} {o : ThOp} (ho : o ∈ S) :
    minThresh S ≤ o.t := by
  induction S with
  | nil => simp at ho
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp at ho
      subst ho
      simp [minThresh]
    | cons b rest' =>
      simp only [minThresh]
      rcases List.mem_cons.mp ho with rfl | h
      · exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (ih h)

theorem exists_mem_minThresh {S : List ThOp} (hne : S ≠ []) :
    ∃ k ∈ S, k.t = minThresh S := by
  induction S with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨a, by simp, rfl⟩
    | cons b rest' =>
      have ⟨k, hk, hkt⟩ := ih (by simp)
      simp only [minThresh]
      by_cases hle : a.t ≤ minThresh (b :: rest')
      · refine ⟨a, by simp, ?_⟩
        omega
      · refine ⟨k, List.mem_cons_of_mem a hk, ?_⟩
        omega

theorem survivingWeight_antitone (S : List ThOp) {c1 c2 : Nat} (hle : c1 ≤ c2) :
    survivingWeight S c2 ≤ survivingWeight S c1 := by
  induction S with
  | nil => exact Nat.le_refl 0
  | cons o os ih =>
    simp only [survivingWeight]
    split <;> split <;> omega

theorem survivingWeight_succ_add_minTierWeight (S : List ThOp) (tmin : Nat)
    (hall : ∀ o ∈ S, tmin ≤ o.t) :
    survivingWeight S (tmin + 1) + minTierWeight S tmin = size (toOps S) := by
  induction S with
  | nil => simp [survivingWeight, minTierWeight, toOps, size]
  | cons o os ih =>
    have ho : tmin ≤ o.t := hall o (by simp)
    have hos : ∀ a ∈ os, tmin ≤ a.t := fun a ha => hall a (by simp [ha])
    have hrec := ih hos
    simp only [survivingWeight, minTierWeight, toOps, List.map_cons, size, ThOp.toOp] at hrec ⊢
    by_cases heq : o.t = tmin
    · have hnot : ¬ (tmin + 1 ≤ o.t) := by omega
      simp only [hnot, ↓reduceIte]; simp only [heq, ↓reduceIte]; omega
    · have hgt : tmin + 1 ≤ o.t := by omega
      simp only [hgt, ↓reduceIte]; simp only [heq, ↓reduceIte]; omega

/-- T6(a)(i): Every valid 1D threshold profile automatically satisfies `FarEnd`. -/
theorem threshold_farend {S D : List ThOp} {x0 q : Nat}
    (hv : ValidThresh S D x0 q) :
    FarEnd (toOps S) (toOps D) := by
  intro x d hd hdr o ho
  rcases List.mem_map.mp hd with ⟨d', hd', rfl⟩
  rcases List.mem_map.mp ho with ⟨o', ho', rfl⟩
  simp only [ThOp.toOp, decide_eq_true_eq] at hdr ⊢
  have h1 : d'.t < x0 := hv.2.2 d' hd'
  have h2 : x0 ≤ o'.t := hv.2.1 o' ho'
  omega

/-- T6(a)(i'): Every winning bloc at the minimum threshold `t_min` is `Nested`. -/
theorem threshold_min_tier_nested {S : List ThOp} {k : ThOp}
    (_hk : k ∈ S) (hkt : k.t = minThresh S) :
    Nested (toOps S) k.toOp := by
  intro x hkr o ho
  rcases List.mem_map.mp ho with ⟨o', ho', rfl⟩
  simp only [ThOp.toOp, decide_eq_true_eq] at hkr ⊢
  have hle : minThresh S ≤ o'.t := minThresh_le ho'
  omega

/-- T6(a)(ii): Grant-vs-Deny separation between `FullVotes3` (1D order-statistic)
    and `MarksSubset` exists iff the ENTIRE minimum-threshold tier is spare:
    `q ≤ size (toOps S) - minTierWeight S (minThresh S)`. -/
theorem threshold_grant_separation_iff {S D : List ThOp} {x0 q : Nat} {k : ThOp}
    (hv : ValidThresh S D x0 q) (hk : k ∈ S) (hkt : k.t = minThresh S) :
    (∃ x : Nat, FullVotes3 (toOps S) (toOps D) q x = .grant ∧ k.toOp.r x = false) ↔
      q ≤ size (toOps S) - minTierWeight S (minThresh S) := by
  have hS_ge_min : ∀ o ∈ S, minThresh S ≤ o.t := fun o ho => minThresh_le ho
  have hsum := survivingWeight_succ_add_minTierWeight S (minThresh S) hS_ge_min
  have hmin_ge_x0 : x0 ≤ minThresh S := by
    rw [← hkt]; exact hv.2.1 k hk
  constructor
  · rintro ⟨x, hg, hkf⟩
    simp only [ThOp.toOp, decide_eq_false_iff_not] at hkf
    have hxgt : minThresh S + 1 ≤ x := by omega
    have hyD : yes (toOps D) x = 0 := yes_none (fun d hd => by
      rcases List.mem_map.mp hd with ⟨d', hd', rfl⟩
      simp only [ThOp.toOp, decide_eq_false_iff_not]
      have hdlt : d'.t < x0 := hv.2.2 d' hd'
      omega)
    unfold FullVotes3 at hg
    simp only [hyD, Nat.add_zero] at hg
    by_cases hqg : q ≤ yes (toOps S) x
    · rw [yes_toOps_eq_survivingWeight] at hqg
      have hanti := survivingWeight_antitone S hxgt
      omega
    · simp only [hqg, ↓reduceIte] at hg
      split at hg <;> cases hg
  · intro hspare
    refine ⟨minThresh S + 1, ?_, ?_⟩
    · have hyD : yes (toOps D) (minThresh S + 1) = 0 := yes_none (fun d hd => by
        rcases List.mem_map.mp hd with ⟨d', hd', rfl⟩
        simp only [ThOp.toOp, decide_eq_false_iff_not]
        have hdlt : d'.t < x0 := hv.2.2 d' hd'
        omega)
      unfold FullVotes3
      rw [hyD, Nat.add_zero, yes_toOps_eq_survivingWeight]
      have hqg : q ≤ survivingWeight S (minThresh S + 1) := by omega
      simp [hqg]
    · simp only [ThOp.toOp, decide_eq_false_iff_not]
      omega

/-- T6(a)(iii): On an even bench, Tie-vs-Deny separation between `FullVotes3`
    and `MarksSubset` exists iff some cutoff `c > t_min` has surviving winning
    weight exactly `q - 1` (accommodating arbitrary multi-tier thresholds). -/
theorem threshold_even_tie_separation_iff {S D : List ThOp} {x0 q : Nat} {k : ThOp}
    (hv : ValidThresh S D x0 q)
    (heven : EvenBench (toOps S) (toOps D) q)
    (hk : k ∈ S) (hkt : k.t = minThresh S) :
    (∃ x : Nat, FullVotes3 (toOps S) (toOps D) q x = .tie ∧ k.toOp.r x = false) ↔
      (∃ c : Nat, minThresh S < c ∧ survivingWeight S c + 1 = q) := by
  have hmin_ge_x0 : x0 ≤ minThresh S := by
    rw [← hkt]; exact hv.2.1 k hk
  have hN : size (toOps S) + size (toOps D) = 2 * q - 2 := by
    unfold EvenBench at heven; omega
  constructor
  · rintro ⟨x, htie, hkf⟩
    simp only [ThOp.toOp, decide_eq_false_iff_not] at hkf
    have hxgt : minThresh S < x := by omega
    have hyD : yes (toOps D) x = 0 := yes_none (fun d hd => by
      rcases List.mem_map.mp hd with ⟨d', hd', rfl⟩
      simp only [ThOp.toOp, decide_eq_false_iff_not]
      have hdlt : d'.t < x0 := hv.2.2 d' hd'
      omega)
    unfold FullVotes3 at htie
    simp only [hyD, Nat.add_zero, yes_toOps_eq_survivingWeight] at htie
    by_cases hqg : q ≤ survivingWeight S x
    · simp [hqg] at htie
    · simp only [hqg, ↓reduceIte] at htie
      by_cases hqd : q ≤ size (toOps S) + size (toOps D) - survivingWeight S x
      · simp [hqd] at htie
      · exact ⟨x, hxgt, by omega⟩
  · rintro ⟨c, hcgt, hsurv⟩
    refine ⟨c, ?_, ?_⟩
    · have hyD : yes (toOps D) c = 0 := yes_none (fun d hd => by
        rcases List.mem_map.mp hd with ⟨d', hd', rfl⟩
        simp only [ThOp.toOp, decide_eq_false_iff_not]
        have hdlt : d'.t < x0 := hv.2.2 d' hd'
        omega)
      unfold FullVotes3
      simp only [hyD, Nat.add_zero, yes_toOps_eq_survivingWeight]
      have hng : ¬ (q ≤ survivingWeight S c) := by omega
      have hnd : ¬ (q ≤ size (toOps S) + size (toOps D) - survivingWeight S c) := by omega
      simp [hng, hnd]
    · simp only [ThOp.toOp, decide_eq_false_iff_not]
      omega

/-- Concrete T6(a)(iii) multi-tier even-bench witness (`R2-2`):
    `S = [(4, t=3), (1, t=2), (1, t=1)], D = [(2, t=0)], q = 5` (`N = 8`):
    at `x = 2`, `FullVotes3 = .grant` (surviving = 5); at `x = 3`, `FullVotes3 = .tie` (surviving = 4)! -/
theorem even_multi_tier_4_1_1_2_witness :
    let S : List ThOp := [⟨4, 3⟩, ⟨1, 2⟩, ⟨1, 1⟩]
    let D : List ThOp := [⟨2, 0⟩]
    ValidThresh S D 1 5 ∧ EvenBench (toOps S) (toOps D) 5 ∧
      FullVotes3 (toOps S) (toOps D) 5 2 = .grant ∧
      FullVotes3 (toOps S) (toOps D) 5 3 = .tie ∧
      (ThOp.toOp ⟨1, 1⟩).r 3 = false := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, by simp [EvenBench, toOps, size, ThOp.toOp], by decide, by decide, by decide⟩
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · intro o ho; simp [toOps, ThOp.toOp] at ho; rcases ho with rfl | rfl | rfl <;> decide
    · intro d hd; simp [toOps, ThOp.toOp] at hd; rcases hd with rfl; decide
  · intro o ho; simp at ho; rcases ho with rfl | rfl | rfl <;> decide
  · intro d hd; simp at hd; rcases hd with rfl; decide

/-! ### T6(b): 2D Cross-Cutting Non-Nesting with Explicit Bench Parity -/

/-- Canonical 2D coordinate opinion blocs on `Bool × Bool`. -/
def opDimA (n : Nat) : Op (Bool × Bool) := ⟨n, fun p => p.1⟩
def opDimB (n : Nat) : Op (Bool × Bool) := ⟨n, fun p => p.2⟩

/-- A predicate on `Bool × Bool` implies `a ∧ b` iff every scenario where it
    grants satisfies both `p.1 = true` and `p.2 = true`. -/
def ImpliesBoth (o : Op (Bool × Bool)) : Prop :=
  ∀ p : Bool × Bool, o.r p = true → p.1 = true ∧ p.2 = true

/-- T6(b): Exact frozen hypothesis (`DESIGN.md` §4): on `Bool × Bool`, if `S`
    contains both cross-cutting coordinate blocs `opDimA nA` and `opDimB nB`,
    and NO winning bloc `o ∈ S` implies `a ∧ b` (`∀ o ∈ S, ¬ ImpliesBoth o`,
    strictly covering predicates such as `fun p => decide (p.1 = p.2)`), then:
    (1) NO winning bloc is nested (`MarksSubset` abstains);
    (2) on both mixed quadrants `sharedAgreement = .open_` and `plainRefusal = .deny`;
    (3) on any odd bench `FullVotes3` is never `.tie` (definite `.grant` or `.deny`). -/
theorem cross_cutting_2D_non_nesting {S D : List (Op (Bool × Bool))} {nA nB q : Nat}
    (hA : opDimA nA ∈ S)
    (hB : opDimB nB ∈ S)
    (hno_impl : ∀ o ∈ S, ¬ ImpliesBoth o) :
    (¬ ∃ k ∈ S, Nested S k) ∧
    sharedAgreement S (true, false) = .open_ ∧
    plainRefusal S (true, false) = .deny ∧
    sharedAgreement S (false, true) = .open_ ∧
    plainRefusal S (false, true) = .deny ∧
    (OddBench S D q →
      FullVotes3 S D q (true, false) ≠ .tie ∧
      FullVotes3 S D q (false, true) ≠ .tie) := by
  have hno_nest : ¬ ∃ k ∈ S, Nested S k := by
    rintro ⟨k, hk, hnest⟩
    apply hno_impl k hk
    intro p hkp
    exact ⟨hnest p hkp (opDimA nA) hA, hnest p hkp (opDimB nB) hB⟩
  have hplain1 : plainRefusal S (true, false) = .deny :=
    plainRefusal_deny_of_refuser ⟨opDimB nB, hB, rfl⟩
  have hplain2 : plainRefusal S (false, true) = .deny :=
    plainRefusal_deny_of_refuser ⟨opDimA nA, hA, rfl⟩
  have hshared1 : sharedAgreement S (true, false) = .open_ := by
    unfold sharedAgreement
    have hnall : S.all (fun o => o.r (true, false)) = false := by
      rw [List.all_eq_false]; exact ⟨opDimB nB, hB, by simp [opDimB]⟩
    have hnnone : S.all (fun o => !(o.r (true, false))) = false := by
      rw [List.all_eq_false]; exact ⟨opDimA nA, hA, by simp [opDimA]⟩
    simp [hnall, hnnone]
  have hshared2 : sharedAgreement S (false, true) = .open_ := by
    unfold sharedAgreement
    have hnall : S.all (fun o => o.r (false, true)) = false := by
      rw [List.all_eq_false]; exact ⟨opDimA nA, hA, by simp [opDimA]⟩
    have hnnone : S.all (fun o => !(o.r (false, true))) = false := by
      rw [List.all_eq_false]; exact ⟨opDimB nB, hB, by simp [opDimB]⟩
    simp [hnall, hnnone]
  have hodd_notie : OddBench S D q →
      FullVotes3 S D q (true, false) ≠ .tie ∧
      FullVotes3 S D q (false, true) ≠ .tie := by
    intro hodd
    have hnotie : ∀ p : Bool × Bool, FullVotes3 S D q p ≠ .tie := by
      intro p
      unfold FullVotes3 OddBench at *
      have hyle : yes S p + yes D p ≤ size S + size D :=
        Nat.add_le_add (yes_le_size S p) (yes_le_size D p)
      by_cases h1 : q ≤ yes S p + yes D p
      · simp [h1]
      · have h2 : q ≤ size S + size D - (yes S p + yes D p) := by omega
        simp [h1, h2]
    exact ⟨hnotie (true, false), hnotie (false, true)⟩
  exact ⟨hno_nest, hshared1, hplain1, hshared2, hplain2, hodd_notie⟩

/-- Even-bench 2D cross-cutting witness showing `.tie` is attainable on `(true, false)`
    (`S = [opDimA 4, opDimB 1], D = [⟨3, fun _ => false⟩], q = 5`). -/
theorem cross_cutting_2D_even_tie_witness :
    let S : List (Op (Bool × Bool)) := [opDimA 4, opDimB 1]
    let D : List (Op (Bool × Bool)) := [⟨3, fun _ => false⟩]
    ValidFractured S D 5 ∧ EvenBench S D 5 ∧
      (¬ ∃ k ∈ S, Nested S k) ∧
      FullVotes3 S D 5 (true, false) = .tie := by
  dsimp only
  refine ⟨?_, by simp [EvenBench, size, opDimA, opDimB], ?_, by decide⟩
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · intro o ho; simp [opDimA, opDimB] at ho; rcases ho with rfl | rfl <;> decide
    · intro d hd; simp at hd; rcases hd with rfl; decide
  · exact (cross_cutting_2D_non_nesting (D := [⟨3, fun _ => false⟩]) (nA := 4) (nB := 1) (q := 5) (by simp) (by simp) (by
      intro o ho himpl
      simp at ho
      rcases ho with rfl | rfl
      · have := himpl (true, false) rfl; exact Bool.noConfusion this.2
      · have := himpl (false, true) rfl; exact Bool.noConfusion this.1)).1

/-- Witness demonstrating T6(b) covers predicates like `fun p => decide (p.1 = p.2)`
    that grant on `(false, false)` while refusing on both mixed quadrants. -/
theorem cross_cutting_2D_iff_bloc_admitted :
    let opEq : Op (Bool × Bool) := ⟨1, fun p => decide (p.1 = p.2)⟩
    let S : List (Op (Bool × Bool)) := [opDimA 2, opDimB 2, opEq]
    ¬ ∃ k ∈ S, Nested S k := by
  dsimp only
  exact (cross_cutting_2D_non_nesting (D := []) (nA := 2) (nB := 2) (q := 3) (by simp) (by simp) (by
    intro o ho himpl
    simp at ho
    rcases ho with rfl | rfl | rfl
    · have := himpl (true, false) rfl; exact Bool.noConfusion this.2
    · have := himpl (false, true) rfl; exact Bool.noConfusion this.1
    · have := himpl (false, false) (by decide); exact Bool.noConfusion this.1)).1

end MarksIdentifiability

#print axioms MarksIdentifiability.threshold_farend
#print axioms MarksIdentifiability.threshold_min_tier_nested
#print axioms MarksIdentifiability.threshold_grant_separation_iff
#print axioms MarksIdentifiability.threshold_even_tie_separation_iff
#print axioms MarksIdentifiability.even_multi_tier_4_1_1_2_witness
#print axioms MarksIdentifiability.cross_cutting_2D_non_nesting
#print axioms MarksIdentifiability.cross_cutting_2D_even_tie_witness
#print axioms MarksIdentifiability.cross_cutting_2D_iff_bloc_admitted
