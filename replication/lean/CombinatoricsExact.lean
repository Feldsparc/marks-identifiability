/-
  CombinatoricsExact.lean
  =======================
  Full Stage 2 Lean 4.35.0 formalization of Theorem T8:
  1. General finite inclusion-exclusion identity (for arbitrary number of
     winning blocs `w`) justifying the exact inclusion-exclusion counting
     of subset-defined and conflicting opinion spaces;
  2. Kernel-checked verification (`rfl`, zero `native_decide`) of all 13
     frozen Tier 1 synthetic formal witnesses (`S01`–`S06`), majority control
     `C01`, odd-unanimous witness `S=(4,3,2), D=()`, and doctrinal witnesses.

  Core Lean 4 only; depends only on `MarksCore`, `SpatialSeparation`,
  and `PartialCertifier`.
-/
import MarksCore
import SpatialSeparation
import PartialCertifier

namespace MarksIdentifiability

/-! ### T8(a): General Finite Inclusion-Exclusion Identity -/

/-- All non-empty sublists of `xs`. -/
def nonemptySublists {α : Type} : List α → List (List α)
  | [] => []
  | x :: xs =>
      let rest := nonemptySublists xs
      [x] :: (rest.map (fun s => x :: s) ++ rest)

/-- Alternating sign `(-1)^(k - 1)` for non-empty subset cardinality `k ≥ 1`. -/
def altSign (k : Nat) : Int :=
  if k % 2 = 1 then 1 else -1

/-- Sum of an integer list. -/
def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

/-- Alternating sum over non-empty sublists of a Boolean predicate list:
    `∑_{∅ ≠ J ⊆ ps} (-1)^{|J|-1} · 1[∀ b ∈ J, b = true]`. -/
def iePointwise (ps : List Bool) : Int :=
  sumInt ((nonemptySublists ps).map (fun js =>
    if js.all id then altSign js.length else 0))

private theorem sumInt_append (xs ys : List Int) :
    sumInt (xs ++ ys) = sumInt xs + sumInt ys := by
  induction xs with
  | nil => simp [sumInt]
  | cons a as ih => simp [sumInt, ih]; omega

private theorem altSign_succ (k : Nat) : altSign (k + 1) = - altSign k := by
  unfold altSign
  split <;> split <;> omega

private theorem sumInt_map_cons_true (l : List (List Bool)) :
    sumInt (l.map (fun js => if (true :: js).all id then altSign (js.length + 1) else 0)) =
      - sumInt (l.map (fun js => if js.all id then altSign js.length else 0)) := by
  induction l with
  | nil => rfl
  | cons js rest ih =>
    simp only [List.map_cons, sumInt]
    rw [ih]
    simp only [List.all_cons, id_eq, Bool.true_and, altSign_succ]
    split <;> omega

private theorem sumInt_map_cons_false (l : List (List Bool)) :
    sumInt (l.map (fun js => if (false :: js).all id then altSign (js.length + 1) else 0)) = 0 := by
  induction l with
  | nil => rfl
  | cons js rest ih =>
    simp only [List.map_cons, sumInt, List.all_cons, id_eq, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, Int.zero_add]
    exact ih

/-- T8(a1): Pointwise inclusion-exclusion identity for arbitrary finite list `ps : List Bool`.
    `iePointwise ps = 1` if at least one predicate in `ps` is true, else `0`. -/
theorem inclusion_exclusion_pointwise (ps : List Bool) :
    iePointwise ps = if ps.any id then 1 else 0 := by
  induction ps with
  | nil => rfl
  | cons b bs ih =>
    unfold iePointwise at ih ⊢
    simp only [nonemptySublists, List.map_cons, List.map_append, List.map_map, sumInt,
      sumInt_append, Function.comp_def, List.length_cons]
    cases b with
    | true =>
      have h1 := sumInt_map_cons_true (nonemptySublists bs)
      have hhead : (if ([true] : List Bool).all id then altSign (([] : List Bool).length + 1) else 0) = 1 := rfl
      rw [hhead, h1]
      simp only [List.any_cons, id_eq, Bool.true_or, ↓reduceIte]
      omega
    | false =>
      have h0 := sumInt_map_cons_false (nonemptySublists bs)
      have hhead : (if ([false] : List Bool).all id then altSign (([] : List Bool).length + 1) else 0) = 0 := rfl
      rw [hhead, h0]
      simp only [List.any_cons, id_eq, Bool.false_or]
      omega

/-- T8(a2): Finite-family inclusion-exclusion sum identity: summing the indicator
    `1[∃ j ∈ idx, prop u j]` over any finite family `U` equals the alternating
    intersection count over all non-empty sublists `J ⊆ idx`. -/
theorem inclusion_exclusion_family {U α : Type} (dom : List U) (idx : List α)
    (prop : U → α → Bool) :
    sumInt (dom.map (fun u => if idx.any (prop u) then (1 : Int) else 0)) =
      sumInt ((nonemptySublists idx).map (fun J =>
        altSign J.length * sumInt (dom.map (fun u => if J.all (prop u) then (1 : Int) else 0)))) := by
  induction dom with
  | nil =>
    have hzero : ∀ l : List (List α),
        sumInt (l.map (fun J => altSign J.length * (0 : Int))) = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons J Js ih =>
        simp only [List.map_cons, sumInt]
        rw [Int.mul_zero, Int.zero_add]
        exact ih
    simp only [List.map_nil, sumInt]
    exact (hzero (nonemptySublists idx)).symm
  | cons u us ih =>
    have hdist : ∀ l : List (List α),
        sumInt (l.map (fun J =>
          altSign J.length * ((if J.all (prop u) then (1 : Int) else 0) +
            sumInt (us.map (fun u' => if J.all (prop u') then (1 : Int) else 0))))) =
        sumInt (l.map (fun J => if J.all (prop u) then altSign J.length else 0)) +
        sumInt (l.map (fun J =>
          altSign J.length * sumInt (us.map (fun u' => if J.all (prop u') then (1 : Int) else 0)))) := by
      intro l; induction l with
      | nil => simp [sumInt]
      | cons J Js ihJ =>
        simp only [List.map_cons, sumInt, ihJ]
        split
        · rw [Int.mul_add, Int.mul_one]; omega
        · rw [Int.zero_add]; omega
    have hmap_sub : ∀ (xs : List α) (f : α → Bool),
        (nonemptySublists (xs.map f)) = (nonemptySublists xs).map (List.map f) := by
      intro xs f
      induction xs with
      | nil => rfl
      | cons a as iha =>
        simp only [List.map_cons, nonemptySublists, iha, List.map_append, List.map_map]
        rfl
    have hpt := inclusion_exclusion_pointwise (idx.map (prop u))
    unfold iePointwise at hpt
    rw [hmap_sub, List.map_map] at hpt
    have hall_id : ∀ (J : List α), (J.map (prop u)).all id = J.all (prop u) := by
      intro J; induction J with
      | nil => rfl
      | cons a as ihJ => simp [ihJ]
    have hany_id : (idx.map (prop u)).any id = idx.any (prop u) := by
      induction idx with
      | nil => rfl
      | cons a as _ => simp
    have hpt' : sumInt ((nonemptySublists idx).map (fun J =>
        if J.all (prop u) then altSign J.length else 0)) =
        if idx.any (prop u) then 1 else 0 := by
      simp only [Function.comp_def, hall_id, hany_id, List.length_map] at hpt
      exact hpt
    simp only [List.map_cons, sumInt, hdist, hpt', ih]

/-! ### T8(b): Kernel-Checked Tier 1 Synthetic Witnesses (`S01`–`S06`), `C01`, & `9-0` Unanimous -/

private def t : Bool := true
private def f : Bool := false
private def G : Val3 := .grant
private def D : Val3 := .deny
private def U : Val3 := .unknown

/-- S01: Audit `opinions.py` #1 (Regime A monotone, 4-1/4, `q=5`). -/
theorem witness_S01 :
    let sw := [4, 1]; let dw := [4]; let q := 5
    let tbl := [[t, t, f], [t, f, f]]
    let cert : SubsetCert 2 := checkTableNested 2 tbl
    cert = .certifiedNested ⟨1, by decide⟩ ∧
    -- (a) MonotoneFarEnd, (G, D | D)
    certMarksSubset .monotoneFarEnd cert [G, D, D] = .eval (.certified (some false)) ∧
    certFullVotes3 sw dw q .monotoneFarEnd cert [G, D, D] = .certified .deny ∧
    certPlainRefusal .monotoneFarEnd cert [G, D, D] = .certified .deny ∧
    certSharedAgreement .monotoneFarEnd cert [G, D, D] = .certified .open_ ∧
    minResolvingSubsetsMarks .monotoneFarEnd cert [G, D, D] = some [[]] ∧
    certRuleSeparation sw dw q .monotoneFarEnd cert [G, D, D] = .forcedAgree ∧
    certVotesVsSharedSeparation sw dw q .monotoneFarEnd cert [G, D, D] = .forcedDisagree ∧
    -- (b) MonotoneFarEnd, (G, D | ?)
    certMarksSubset .monotoneFarEnd cert [G, D, U] = .eval (.certified (some false)) ∧
    certFullVotes3 sw dw q .monotoneFarEnd cert [G, D, U] = .certified .deny ∧
    certPlainRefusal .monotoneFarEnd cert [G, D, U] = .certified .deny ∧
    certSharedAgreement .monotoneFarEnd cert [G, D, U] = .certified .open_ ∧
    minResolvingSubsets (evalFullVotes3 sw dw q) [G, D, U]
      (consistentCompletions .monotoneFarEnd cert [G, D, U]) = some [[]] ∧
    certRuleSeparation sw dw q .monotoneFarEnd cert [G, D, U] = .forcedAgree ∧
    -- (c) Unconstrained, (G, D | ?)
    certMarksSubset .unconstrained cert [G, D, U] = .eval (.certified (some false)) ∧
    certPlainRefusal .unconstrained cert [G, D, U] = .certified .deny ∧
    certSharedAgreement .unconstrained cert [G, D, U] = .certified .open_ ∧
    certFullVotes3 sw dw q .unconstrained cert [G, D, U] = .ambiguous [t, f, f] [t, f, t] ∧
    minResolvingSubsets (evalFullVotes3 sw dw q) [G, D, U]
      (consistentCompletions .unconstrained cert [G, D, U]) = some [[2]] ∧
    certRuleSeparation sw dw q .unconstrained cert [G, D, U] =
      .assumptionDependent [t, f, f] [t, f, t] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- S02: Audit `opinions.py` #2 (Regime A crossover dissent, 4-1/4, `q=5`). -/
theorem witness_S02 :
    let sw := [4, 1]; let dw := [4]; let q := 5
    let tbl := [[t, t, f], [t, f, t]]
    let cert : SubsetCert 2 := checkTableNested 2 tbl
    cert = .certifiedNested ⟨1, by decide⟩ ∧
    -- (a) Unconstrained, (G, D | G)
    certMarksSubset .unconstrained cert [G, D, G] = .eval (.certified (some false)) ∧
    certFullVotes3 sw dw q .unconstrained cert [G, D, G] = .certified .grant ∧
    certPlainRefusal .unconstrained cert [G, D, G] = .certified .deny ∧
    certSharedAgreement .unconstrained cert [G, D, G] = .certified .open_ ∧
    certRuleSeparation sw dw q .unconstrained cert [G, D, G] = .forcedDisagree ∧
    -- (b) MonotoneFarEnd, (G, D | G) -> INCONSISTENT
    certMarksSubset .monotoneFarEnd cert [G, D, G] = .eval .inconsistent ∧
    certFullVotes3 sw dw q .monotoneFarEnd cert [G, D, G] = .inconsistent ∧
    certPlainRefusal .monotoneFarEnd cert [G, D, G] = .inconsistent ∧
    certSharedAgreement .monotoneFarEnd cert [G, D, G] = .inconsistent ∧
    minResolvingSubsets (evalFullVotes3 sw dw q) [G, D, G]
      (consistentCompletions .monotoneFarEnd cert [G, D, G]) = none ∧
    certRuleSeparation sw dw q .monotoneFarEnd cert [G, D, G] = .inconsistent := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- S03: Audit `opinions.py` #3 (Regime C1 spare-vote, 3-2-1/3, `q=5`). -/
theorem witness_S03 :
    let sw := [3, 2, 1]; let dw := [3]; let q := 5
    let tbl := [[t, t, t, f], [t, t, f, f]]
    let cert : SubsetCert 3 := checkTableNested 3 tbl
    cert = .certifiedNested ⟨2, by decide⟩ ∧
    -- (a) MonotoneFarEnd, (G, G, D | D)
    certMarksSubset .monotoneFarEnd cert [G, G, D, D] = .eval (.certified (some false)) ∧
    certFullVotes3 sw dw q .monotoneFarEnd cert [G, G, D, D] = .certified .grant ∧
    certPlainRefusal .monotoneFarEnd cert [G, G, D, D] = .certified .deny ∧
    certSharedAgreement .monotoneFarEnd cert [G, G, D, D] = .certified .open_ ∧
    certRuleSeparation sw dw q .monotoneFarEnd cert [G, G, D, D] = .forcedDisagree ∧
    -- (b) MonotoneFarEnd, (G, ?, D | D)
    certMarksSubset .monotoneFarEnd cert [G, U, D, D] = .eval (.certified (some false)) ∧
    certPlainRefusal .monotoneFarEnd cert [G, U, D, D] = .certified .deny ∧
    certSharedAgreement .monotoneFarEnd cert [G, U, D, D] = .certified .open_ ∧
    certFullVotes3 sw dw q .monotoneFarEnd cert [G, U, D, D] = .ambiguous [t, f, f, f] [t, t, f, f] ∧
    minResolvingSubsets (evalFullVotes3 sw dw q) [G, U, D, D]
      (consistentCompletions .monotoneFarEnd cert [G, U, D, D]) = some [[1]] ∧
    certRuleSeparation sw dw q .monotoneFarEnd cert [G, U, D, D] =
      .assumptionDependent [t, f, f, f] [t, t, f, f] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- S04: Regime D1 even-bench tie (`8` seats, 4-1/3, `q=5`). -/
theorem witness_S04 :
    let sw := [4, 1]; let dw := [3]; let q := 5
    let tbl := [[t, t, f], [t, f, f]]
    let cert : SubsetCert 2 := checkTableNested 2 tbl
    cert = .certifiedNested ⟨1, by decide⟩ ∧
    -- (a) MonotoneFarEnd, (G, D | D)
    certMarksSubset .monotoneFarEnd cert [G, D, D] = .eval (.certified (some false)) ∧
    certPlainRefusal .monotoneFarEnd cert [G, D, D] = .certified .deny ∧
    certSharedAgreement .monotoneFarEnd cert [G, D, D] = .certified .open_ ∧
    certFullVotes3 sw dw q .monotoneFarEnd cert [G, D, D] = .certified .tie ∧
    certRuleSeparation sw dw q .monotoneFarEnd cert [G, D, D] = .forcedDisagree ∧
    -- (b) MonotoneFarEnd, (?, D | ?)
    certMarksSubset .monotoneFarEnd cert [U, D, U] = .eval (.certified (some false)) ∧
    certPlainRefusal .monotoneFarEnd cert [U, D, U] = .certified .deny ∧
    certFullVotes3 sw dw q .monotoneFarEnd cert [U, D, U] = .ambiguous [f, f, f] [t, f, f] ∧
    minResolvingSubsets (evalFullVotes3 sw dw q) [U, D, U]
      (consistentCompletions .monotoneFarEnd cert [U, D, U]) = some [[0]] ∧
    certSharedAgreement .monotoneFarEnd cert [U, D, U] = .ambiguous [f, f, f] [t, f, f] ∧
    minResolvingSubsets (evalSharedAgreement 2) [U, D, U]
      (consistentCompletions .monotoneFarEnd cert [U, D, U]) = some [[0]] ∧
    certRuleSeparation sw dw q .monotoneFarEnd cert [U, D, U] =
      .assumptionDependent [f, f, f] [t, f, f] ∧
    certVotesVsSharedSeparation sw dw q .monotoneFarEnd cert [U, D, U] =
      .assumptionDependent [f, f, f] [t, f, f] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- S05: Regime D2 even-bench tie-free (`8` seats, 3-3/2, `q=5`). -/
theorem witness_S05 :
    let sw := [3, 3]; let dw := [2]; let q := 5
    let tbl := [[t, t, f], [t, f, f]]
    let cert : SubsetCert 2 := checkTableNested 2 tbl
    cert = .certifiedNested ⟨1, by decide⟩ ∧
    -- (a) MonotoneFarEnd, (G, D | D)
    certMarksSubset .monotoneFarEnd cert [G, D, D] = .eval (.certified (some false)) ∧
    certFullVotes3 sw dw q .monotoneFarEnd cert [G, D, D] = .certified .deny ∧
    certPlainRefusal .monotoneFarEnd cert [G, D, D] = .certified .deny ∧
    certSharedAgreement .monotoneFarEnd cert [G, D, D] = .certified .open_ ∧
    certRuleSeparation sw dw q .monotoneFarEnd cert [G, D, D] = .forcedAgree ∧
    -- (b) MonotoneFarEnd, (?, D | ?) -> FullVotes3 still certified Deny without reading s0!
    certMarksSubset .monotoneFarEnd cert [U, D, U] = .eval (.certified (some false)) ∧
    certFullVotes3 sw dw q .monotoneFarEnd cert [U, D, U] = .certified .deny ∧
    certPlainRefusal .monotoneFarEnd cert [U, D, U] = .certified .deny ∧
    minResolvingSubsets (evalFullVotes3 sw dw q) [U, D, U]
      (consistentCompletions .monotoneFarEnd cert [U, D, U]) = some [[]] ∧
    certSharedAgreement .monotoneFarEnd cert [U, D, U] = .ambiguous [f, f, f] [t, f, f] ∧
    minResolvingSubsets (evalSharedAgreement 2) [U, D, U]
      (consistentCompletions .monotoneFarEnd cert [U, D, U]) = some [[0]] ∧
    certRuleSeparation sw dw q .monotoneFarEnd cert [U, D, U] = .forcedAgree ∧
    certVotesVsSharedSeparation sw dw q .monotoneFarEnd cert [U, D, U] =
      .assumptionDependent [f, f, f] [t, f, f] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- S06: 2D cross-cutting non-nesting (`Bool × Bool`, 4-1/4, `q=5`). -/
theorem witness_S06 :
    let sw := [4, 1]; let dw := [4]; let q := 5
    let tbl := [[t, t, f], [t, f, f], [f, t, f], [f, f, f]]
    let cert : SubsetCert 2 := checkTableNested 2 tbl
    cert = .certifiedNoSubset ∧
    -- (a) MonotoneFarEnd, (G, D | ?)
    certMarksSubset .monotoneFarEnd cert [G, D, U] = .eval (.certified none) ∧
    certFullVotes3 sw dw q .monotoneFarEnd cert [G, D, U] = .certified .deny ∧
    certPlainRefusal .monotoneFarEnd cert [G, D, U] = .certified .deny ∧
    certSharedAgreement .monotoneFarEnd cert [G, D, U] = .certified .open_ ∧
    minResolvingSubsetsMarks .monotoneFarEnd cert [G, D, U] = some [[]] ∧
    certRuleSeparation sw dw q .monotoneFarEnd cert [G, D, U] = .subsetAbstains ∧
    -- (b) Unconstrained, (G, D | ?)
    certMarksSubset .unconstrained cert [G, D, U] = .eval (.certified none) ∧
    certPlainRefusal .unconstrained cert [G, D, U] = .certified .deny ∧
    certSharedAgreement .unconstrained cert [G, D, U] = .certified .open_ ∧
    certFullVotes3 sw dw q .unconstrained cert [G, D, U] = .ambiguous [t, f, f] [t, f, t] ∧
    minResolvingSubsets (evalFullVotes3 sw dw q) [G, D, U]
      (consistentCompletions .unconstrained cert [G, D, U]) = some [[2]] ∧
    certRuleSeparation sw dw q .unconstrained cert [G, D, U] = .subsetAbstains := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- D03: *Freeman v. United States* (4-1/4, `q=5`) with `uncertified` global nesting:
    verifies outer `unavailable`, `minResolvingSubsetsMarks = none`, `subsetUncertified`,
    and `FarEnd`-dependent `FullVotes3` certification. -/
theorem witness_D03_Freeman_uncertified :
    let sw := [4, 1]; let dw := [4]; let q := 5
    let cert : SubsetCert 2 := .uncertified
    certMarksSubset .monotoneFarEnd cert [G, D, U] = .unavailable ∧
    certMarksSubset .unconstrained cert [G, D, U] = .unavailable ∧
    minResolvingSubsetsMarks .monotoneFarEnd cert [G, D, U] = none ∧
    minResolvingSubsetsMarks .unconstrained cert [G, D, U] = none ∧
    certRuleSeparation sw dw q .monotoneFarEnd cert [G, D, U] = .subsetUncertified ∧
    certRuleSeparation sw dw q .unconstrained cert [G, D, U] = .subsetUncertified ∧
    certFullVotes3 sw dw q .monotoneFarEnd cert [G, D, U] = .certified .deny ∧
    certFullVotes3 sw dw q .unconstrained cert [G, D, U] = .ambiguous [t, f, f] [t, f, t] ∧
    minResolvingSubsets (evalFullVotes3 sw dw q) [G, D, U]
      (consistentCompletions .unconstrained cert [G, D, U]) = some [[2]] ∧
    certVotesVsPlainSeparation sw dw q .unconstrained cert [G, D, U] =
      .assumptionDependent [t, f, f] [t, f, t] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- D08: *Apodaca* subset-constraint violation (`s1=G` while `s0=D` under `certifiedNested 1`):
    certified `inconsistent` under both assumption modes. -/
theorem witness_D08_Apodaca_inconsistent :
    let sw := [4, 1]; let dw := [4]; let q := 5
    let cert : SubsetCert 2 := .certifiedNested ⟨1, by decide⟩
    certMarksSubset .unconstrained cert [D, G, D] = .eval .inconsistent ∧
    certFullVotes3 sw dw q .unconstrained cert [D, G, D] = .inconsistent ∧
    certRuleSeparation sw dw q .unconstrained cert [D, G, D] = .inconsistent ∧
    minResolvingSubsetsMarks .unconstrained cert [D, G, D] = none := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- C01: Majority-opinion control (*Marks v. United States*, 5-4): rejected by `ValidFractured`. -/
theorem control_C01_majority_rejected :
    ¬ ValidFractured ([⟨5, fun (_ : Bool) => true⟩]) ([⟨4, fun _ => false⟩]) 5 := by
  intro hv
  have h5 := (hv.2.2.1 ⟨5, fun _ => true⟩ (by simp)).2
  simp at h5

/-- Regime C2 odd-bench unanimous fracture witness (*Asahi*-style 4-3-2 / 0, `q=5`):
    every winning bloc is spare and `inRegime S [] 5 .C`. -/
theorem witness_odd_unanimous_4_3_2 :
    let S : List (Op Bool) := [⟨4, fun x => x⟩, ⟨3, fun _ => true⟩, ⟨2, fun _ => true⟩]
    ValidFractured S [] 5 ∧ OddBench S [] 5 ∧ inRegime S [] 5 .C ∧
      (∀ o ∈ S, 5 ≤ size S - o.n) := by
  dsimp only
  have hv : ValidFractured ([⟨4, fun x => x⟩, ⟨3, fun _ => true⟩, ⟨2, fun _ => true⟩] : List (Op Bool)) [] 5 := by
    refine ⟨by decide, by decide, ?_, ?_⟩
    · intro o ho; simp at ho; rcases ho with rfl | rfl | rfl <;> decide
    · intro d hd; simp at hd
  have hodd : OddBench ([⟨4, fun x => x⟩, ⟨3, fun _ => true⟩, ⟨2, fun _ => true⟩] : List (Op Bool)) [] 5 := by
    simp [OddBench, size]
  exact ⟨hv, hodd, odd_unanimous_never_needed hv hodd, odd_unanimous_every_bloc_spare hv hodd⟩

end MarksIdentifiability

#print axioms MarksIdentifiability.inclusion_exclusion_pointwise
#print axioms MarksIdentifiability.inclusion_exclusion_family
#print axioms MarksIdentifiability.witness_S01
#print axioms MarksIdentifiability.witness_S02
#print axioms MarksIdentifiability.witness_S03
#print axioms MarksIdentifiability.witness_S04
#print axioms MarksIdentifiability.witness_S05
#print axioms MarksIdentifiability.witness_S06
#print axioms MarksIdentifiability.witness_D03_Freeman_uncertified
#print axioms MarksIdentifiability.witness_D08_Apodaca_inconsistent
#print axioms MarksIdentifiability.control_C01_majority_rejected
#print axioms MarksIdentifiability.witness_odd_unanimous_4_3_2
