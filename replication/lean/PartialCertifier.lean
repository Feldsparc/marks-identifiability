/-
  PartialCertifier.lean
  =====================
  Full Stage 2 Lean 4.35.0 formalization of Theorem T7:
  Sound, complete, inconsistency-aware 3-valued partial-reading certifier
  with bounded winning-index `SubsetCert m`, table-verified global nesting
  (`checkTableNested`), deterministic ambiguity witnesses, sound-and-complete
  nonempty universal minimum-cardinality & inclusion-minimal resolving subsets,
  and witness-carrying rule-separation certification (`FullVotes3` vs.
  `MarksSubset`, `PlainRefusal`, and `SharedAgreement`).

  Core Lean 4 only; depends only on `MarksCore`.
  Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/
import MarksCore

namespace MarksIdentifiability

/-- Three-valued pointwise bloc reading (`grant`, `deny`, or `unknown`). -/
inductive Val3 where
  | grant
  | deny
  | unknown
  deriving DecidableEq, Repr

/-- Assumption regime governing consistent completions. -/
inductive Mode where
  | unconstrained
  | monotoneFarEnd
  deriving DecidableEq, Repr

/-- Explicit 3-valued global nesting certificate parameterized by the winning
    bloc count `m` so invalid winning indices are statically impossible. -/
inductive SubsetCert (m : Nat) where
  | certifiedNested (idx : Fin m)
  | certifiedNoSubset
  | uncertified
  deriving DecidableEq, Repr

/-- Generic 3-way certified output with deterministic ambiguity witnesses. -/
inductive CertOut (α : Type) where
  | inconsistent
  | certified (v : α)
  | ambiguous (w1 w2 : List Bool)
  deriving DecidableEq, Repr

/-- Outer evaluation output for `MarksSubset`, separating missing global
    nesting certificates (`unavailable`) from `CertOut`'s 3 constructors. -/
inductive MarksCertOut where
  | eval (c : CertOut (Option Bool))
  | unavailable
  deriving DecidableEq, Repr

/-- Rule-separation certification carrying concrete separating completions
    `(wAgree, wDisagree)` in the `assumptionDependent` branch. -/
inductive SepOut where
  | inconsistent
  | forcedAgree
  | forcedDisagree
  | assumptionDependent (wAgree wDisagree : List Bool)
  | subsetAbstains
  | subsetUncertified
  deriving DecidableEq, Repr

/-! ### Completion Space & Consistency Semantics -/

def agreesVal3 : Val3 → Bool → Bool
  | .grant, true => true
  | .deny, false => true
  | .unknown, _ => true
  | _, _ => false

def agreesWith : List Val3 → List Bool → Bool
  | [], [] => true
  | v :: vs, b :: bs => agreesVal3 v b && agreesWith vs bs
  | _, _ => false

/-- Deterministically enumerate all total Boolean completions agreeing with `ρ`
    in lexicographic order (`false < true`). -/
def allCompletions : List Val3 → List (List Bool)
  | [] => [[]]
  | .grant :: vs => (allCompletions vs).map (fun bs => true :: bs)
  | .deny :: vs => (allCompletions vs).map (fun bs => false :: bs)
  | .unknown :: vs =>
      (allCompletions vs).map (fun bs => false :: bs) ++
      (allCompletions vs).map (fun bs => true :: bs)

def winAllTrue (m : Nat) (τ : List Bool) : Bool :=
  (τ.take m).all id

def dissAnyTrue (m : Nat) (τ : List Bool) : Bool :=
  (τ.drop m).any id

def modeOk (m : Nat) (mode : Mode) (τ : List Bool) : Bool :=
  match mode with
  | .unconstrained => true
  | .monotoneFarEnd => !(dissAnyTrue m τ) || winAllTrue m τ

def subsetOk {m : Nat} (cert : SubsetCert m) (τ : List Bool) : Bool :=
  match cert with
  | .certifiedNested idx => !(τ.getD idx.val false) || winAllTrue m τ
  | .certifiedNoSubset => true
  | .uncertified => true

def isConsistent {m : Nat} (mode : Mode) (cert : SubsetCert m) (τ : List Bool) : Bool :=
  modeOk m mode τ && subsetOk cert τ

def consistentCompletions {m : Nat} (mode : Mode) (cert : SubsetCert m) (ρ : List Val3) :
    List (List Bool) :=
  (allCompletions ρ).filter (isConsistent mode cert)

/-! ### Pointwise Total-Completion Evaluators -/

def dotWeight : List Nat → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | w :: ws, b :: bs => (if b then w else 0) + dotWeight ws bs

def sumNat : List Nat → Nat
  | [] => 0
  | w :: ws => w + sumNat ws

def evalFullVotes3 (sw dw : List Nat) (q : Nat) (τ : List Bool) : VoteOut :=
  let y := dotWeight (sw ++ dw) τ
  let n := sumNat sw + sumNat dw - y
  if q ≤ y then .grant
  else if q ≤ n then .deny
  else .tie

def evalPlainRefusal (m : Nat) (τ : List Bool) : VoteOut :=
  if winAllTrue m τ then .grant else .deny

def evalSharedAgreement (m : Nat) (τ : List Bool) : SharedOut :=
  if (τ.take m).all id then .grant
  else if (τ.take m).all (fun b => !b) then .deny
  else .open_

def evalNestedIdx {m : Nat} (idx : Fin m) (τ : List Bool) : Option Bool :=
  some (τ.getD idx.val false)

def evalNestedVote {m : Nat} (idx : Fin m) (τ : List Bool) : VoteOut :=
  if τ.getD idx.val false then .grant else .deny

/-- Definite-outcome agreement between `FullVotes3` (`VoteOut`) and `SharedAgreement` (`SharedOut`). -/
def voteMatchesShared : VoteOut → SharedOut → Bool
  | .grant, .grant => true
  | .deny, .deny => true
  | _, _ => false

/-! ### Generic Sound-and-Complete Certifier & Rule Certifiers -/

def certOverC {α : Type} [DecidableEq α] (f : List Bool → α) (cs : List (List Bool)) :
    CertOut α :=
  match cs with
  | [] => .inconsistent
  | w1 :: rest =>
    match rest.find? (fun w2 => decide (f w2 ≠ f w1)) with
    | none => .certified (f w1)
    | some w2 => .ambiguous w1 w2

def certFullVotes3 (sw dw : List Nat) (q : Nat) (mode : Mode) (cert : SubsetCert sw.length)
    (ρ : List Val3) : CertOut VoteOut :=
  certOverC (evalFullVotes3 sw dw q) (consistentCompletions mode cert ρ)

def certPlainRefusal {m : Nat} (mode : Mode) (cert : SubsetCert m)
    (ρ : List Val3) : CertOut VoteOut :=
  certOverC (evalPlainRefusal m) (consistentCompletions mode cert ρ)

def certSharedAgreement {m : Nat} (mode : Mode) (cert : SubsetCert m)
    (ρ : List Val3) : CertOut SharedOut :=
  certOverC (evalSharedAgreement m) (consistentCompletions mode cert ρ)

def certMarksSubset {m : Nat} (mode : Mode) (cert : SubsetCert m)
    (ρ : List Val3) : MarksCertOut :=
  let cs := consistentCompletions mode cert ρ
  match cs with
  | [] => .eval .inconsistent
  | _ =>
    match cert with
    | .certifiedNested idx => .eval (certOverC (evalNestedIdx idx) cs)
    | .certifiedNoSubset => .eval (.certified none)
    | .uncertified => .unavailable

/-! ### Table-Based Global Nesting Verifier -/

def isNestedInTable (m : Nat) (table : List (List Bool)) (idx : Fin m) : Bool :=
  table.all (fun row => !(row.getD idx.val false) || winAllTrue m row)

def checkTableNested (m : Nat) (table : List (List Bool)) : SubsetCert m :=
  match (List.finRange m).find? (fun idx => isNestedInTable m table idx) with
  | some idx => .certifiedNested idx
  | none => .certifiedNoSubset

/-! ### Universal Resolving-Subset Algorithm -/

def unknownIndicesAux : Nat → List Val3 → List Nat
  | _, [] => []
  | i, .unknown :: vs => i :: unknownIndicesAux (i + 1) vs
  | i, _ :: vs => unknownIndicesAux (i + 1) vs

def unknownIndices (ρ : List Val3) : List Nat :=
  unknownIndicesAux 0 ρ

def agreeOn (M : List Nat) (τ1 τ2 : List Bool) : Bool :=
  M.all (fun i => decide (τ1.getD i false = τ2.getD i false))

def resolvesB {α : Type} [DecidableEq α] (f : List Bool → α)
    (cs : List (List Bool)) (M : List Nat) : Bool :=
  cs.all (fun τ1 => cs.all (fun τ2 => !(agreeOn M τ1 τ2) || decide (f τ1 = f τ2)))

/-- All subsets of `U`, ordered by inclusion from `[]` upward. -/
def powerSubsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs =>
    let rest := powerSubsets xs
    rest ++ rest.map (fun s => x :: s)

def minLen : List (List Nat) → Nat
  | [] => 0
  | [s] => s.length
  | s :: s2 :: ss => min s.length (minLen (s2 :: ss))

def listLexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else listLexLt as bs

def insertSortedLex (x : List Nat) : List (List Nat) → List (List Nat)
  | [] => [x]
  | y :: ys => if listLexLt x y then x :: y :: ys else y :: insertSortedLex x ys

def sortLex : List (List Nat) → List (List Nat)
  | [] => []
  | x :: xs => insertSortedLex x (sortLex xs)

def minResolvingSubsets {α : Type} [DecidableEq α] (f : List Bool → α)
    (ρ : List Val3) (cs : List (List Bool)) : Option (List (List Nat)) :=
  match cs with
  | [] => none
  | _ =>
    let allRes := (powerSubsets (unknownIndices ρ)).filter (resolvesB f cs)
    let k := minLen allRes
    some (sortLex (allRes.filter (fun M => M.length == k)))

def isSubsetList (A B : List Nat) : Bool :=
  A.all (fun x => B.contains x)

def inclusionMinimalResolvingSubsets {α : Type} [DecidableEq α] (f : List Bool → α)
    (ρ : List Val3) (cs : List (List Bool)) : Option (List (List Nat)) :=
  match cs with
  | [] => none
  | _ =>
    let allRes := (powerSubsets (unknownIndices ρ)).filter (resolvesB f cs)
    let mins := allRes.filter (fun M =>
      allRes.all (fun M' => !(M'.length < M.length && isSubsetList M' M)))
    some (sortLex mins)

def minResolvingSubsetsMarks {m : Nat} (mode : Mode) (cert : SubsetCert m)
    (ρ : List Val3) : Option (List (List Nat)) :=
  let cs := consistentCompletions mode cert ρ
  match cs with
  | [] => none
  | _ =>
    match cert with
    | .certifiedNested idx => minResolvingSubsets (evalNestedIdx idx) ρ cs
    | .certifiedNoSubset => some [[]]
    | .uncertified => none

/-! ### Witness-Carrying Rule-Separation Certification -/

/-- Generic relational rule separation carrying concrete `(wAgree, wDisagree)` witnesses. -/
def certRelSeparation (agrees : List Bool → Bool) (cs : List (List Bool)) : SepOut :=
  match cs with
  | [] => .inconsistent
  | _ =>
    match cs.find? agrees, cs.find? (fun τ => !(agrees τ)) with
    | some _, none => .forcedAgree
    | none, some _ => .forcedDisagree
    | some wA, some wD => .assumptionDependent wA wD
    | none, none => .inconsistent

def certPairSeparation (f g : List Bool → VoteOut) (cs : List (List Bool)) : SepOut :=
  certRelSeparation (fun τ => decide (f τ = g τ)) cs

def certRuleSeparation (sw dw : List Nat) (q : Nat) (mode : Mode) (cert : SubsetCert sw.length)
    (ρ : List Val3) : SepOut :=
  let cs := consistentCompletions mode cert ρ
  match cs with
  | [] => .inconsistent
  | _ =>
    match cert with
    | .certifiedNested idx =>
      certPairSeparation (evalFullVotes3 sw dw q) (evalNestedVote idx) cs
    | .certifiedNoSubset => .subsetAbstains
    | .uncertified => .subsetUncertified

def certVotesVsPlainSeparation (sw dw : List Nat) (q : Nat) (mode : Mode)
    (cert : SubsetCert sw.length) (ρ : List Val3) : SepOut :=
  certPairSeparation (evalFullVotes3 sw dw q) (evalPlainRefusal sw.length)
    (consistentCompletions mode cert ρ)

def certVotesVsSharedSeparation (sw dw : List Nat) (q : Nat) (mode : Mode)
    (cert : SubsetCert sw.length) (ρ : List Val3) : SepOut :=
  certRelSeparation
    (fun τ => voteMatchesShared (evalFullVotes3 sw dw q τ) (evalSharedAgreement sw.length τ))
    (consistentCompletions mode cert ρ)

/-! ### Kernel-Verified Soundness & Completeness Proofs (Theorem T7) -/

theorem mem_allCompletions_iff (ρ : List Val3) (τ : List Bool) :
    τ ∈ allCompletions ρ ↔ agreesWith ρ τ = true := by
  induction ρ generalizing τ with
  | nil =>
    cases τ with
    | nil => simp [allCompletions, agreesWith]
    | cons b bs => simp [allCompletions, agreesWith]
  | cons v vs ih =>
    cases τ with
    | nil =>
      cases v <;> simp [allCompletions, agreesWith]
    | cons b bs =>
      cases v <;> cases b <;> simp [allCompletions, agreesWith, agreesVal3, ih]

theorem mem_consistentCompletions_iff {m : Nat} (mode : Mode) (cert : SubsetCert m)
    (ρ : List Val3) (τ : List Bool) :
    τ ∈ consistentCompletions mode cert ρ ↔
      agreesWith ρ τ = true ∧ isConsistent mode cert τ = true := by
  simp [consistentCompletions, List.mem_filter, mem_allCompletions_iff]

/-- T7(a): `certOverC` returns `inconsistent` iff the consistent completion set is empty. -/
theorem certOverC_inconsistent_iff {α : Type} [DecidableEq α]
    (f : List Bool → α) (cs : List (List Bool)) :
    certOverC f cs = .inconsistent ↔ cs = [] := by
  cases cs with
  | nil => simp [certOverC]
  | cons w1 rest =>
    simp only [certOverC]
    cases rest.find? (fun w2 => decide (f w2 ≠ f w1)) <;> simp

/-- T7(b): `certOverC` returns `certified v` iff `cs` is nonempty and every completion maps to `v`. -/
theorem certOverC_certified_iff {α : Type} [DecidableEq α]
    (f : List Bool → α) (cs : List (List Bool)) (v : α) :
    certOverC f cs = .certified v ↔ (cs ≠ [] ∧ ∀ τ ∈ cs, f τ = v) := by
  cases cs with
  | nil => simp [certOverC]
  | cons w1 rest =>
    simp only [certOverC]
    cases hfind : rest.find? (fun w2 => decide (f w2 ≠ f w1)) with
    | some w2 =>
      constructor
      · intro h; cases h
      · intro ⟨_, hall⟩
        have hpred := List.find?_some hfind
        have hmem := List.mem_of_find?_eq_some hfind
        have h1 : f w1 = v := hall w1 (by simp)
        have h2 : f w2 = v := hall w2 (by simp [hmem])
        simp [h1, h2] at hpred
    | none =>
      constructor
      · intro h
        injection h with hv
        subst hv
        refine ⟨by simp, fun τ hτ => ?_⟩
        rcases List.mem_cons.mp hτ with rfl | hr
        · rfl
        · have hnf := List.find?_eq_none.mp hfind τ hr
          simp at hnf
          exact hnf
      · intro ⟨_, hall⟩
        have h1 : f w1 = v := hall w1 (by simp)
        exact congrArg CertOut.certified h1

/-- T7(c1): Any ambiguity witness pair returned by `certOverC` consists of two
    valid consistent completions yielding distinct outcomes. -/
theorem certOverC_ambiguous_sound {α : Type} [DecidableEq α]
    (f : List Bool → α) (cs : List (List Bool)) (w1 w2 : List Bool)
    (h : certOverC f cs = .ambiguous w1 w2) :
    w1 ∈ cs ∧ w2 ∈ cs ∧ f w1 ≠ f w2 := by
  cases cs with
  | nil => simp [certOverC] at h
  | cons x rest =>
    simp only [certOverC] at h
    cases hfind : rest.find? (fun y => decide (f y ≠ f x)) with
    | none => rw [hfind] at h; cases h
    | some y =>
      rw [hfind] at h
      injection h with hx hy
      subst hx; subst hy
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp at hpred
      exact ⟨by simp, List.mem_cons_of_mem x hmem, Ne.symm hpred⟩

/-- T7(c2): Existential ambiguity biconditional for `certOverC`. -/
theorem certOverC_ambiguous_iff {α : Type} [DecidableEq α]
    (f : List Bool → α) (cs : List (List Bool)) :
    (∃ w1 w2, certOverC f cs = .ambiguous w1 w2) ↔
      (∃ w1 w2, w1 ∈ cs ∧ w2 ∈ cs ∧ f w1 ≠ f w2) := by
  constructor
  · rintro ⟨w1, w2, h⟩
    exact ⟨w1, w2, certOverC_ambiguous_sound f cs w1 w2 h⟩
  · rintro ⟨a, b, ha, hb, hne⟩
    cases cs with
    | nil => simp at ha
    | cons x rest =>
      simp only [certOverC]
      cases hfind : rest.find? (fun y => decide (f y ≠ f x)) with
      | some y => exact ⟨x, y, rfl⟩
      | none =>
        have hall : ∀ τ ∈ x :: rest, f τ = f x := by
          intro τ hτ
          rcases List.mem_cons.mp hτ with rfl | hr
          · rfl
          · have hnf := List.find?_eq_none.mp hfind τ hr
            simp at hnf; exact hnf
        have h1 := hall a ha
        have h2 := hall b hb
        exact False.elim (hne (by rw [h1, h2]))

/-- T7(d1): Soundness of `checkTableNested` when certifying a nested winning bloc (`idx : Fin m`). -/
theorem checkTableNested_nested_sound (m : Nat) (table : List (List Bool)) (idx : Fin m)
    (h : checkTableNested m table = .certifiedNested idx) :
    ∀ row ∈ table, row.getD idx.val false = true → winAllTrue m row = true := by
  unfold checkTableNested at h
  cases hfind : (List.finRange m).find? (fun i => isNestedInTable m table i) with
  | none => rw [hfind] at h; cases h
  | some k =>
    rw [hfind] at h
    injection h with hk
    subst hk
    have hpred : isNestedInTable m table k = true := List.find?_some hfind
    intro row hrow htrue
    unfold isNestedInTable at hpred
    have hrowok := List.all_eq_true.mp hpred row hrow
    rw [htrue] at hrowok
    simpa using hrowok

/-- T7(d2): Soundness of `checkTableNested` when certifying non-existence of a nested bloc. -/
theorem checkTableNested_noSubset_sound (m : Nat) (table : List (List Bool))
    (h : checkTableNested m table = .certifiedNoSubset) :
    ∀ idx : Fin m, ∃ row ∈ table, row.getD idx.val false = true ∧ winAllTrue m row = false := by
  unfold checkTableNested at h
  cases hfind : (List.finRange m).find? (fun i => isNestedInTable m table i) with
  | some k => rw [hfind] at h; cases h
  | none =>
    intro idx
    have hnf := List.find?_eq_none.mp hfind idx (List.mem_finRange idx)
    have hfalse : isNestedInTable m table idx = false := by
      cases hval : isNestedInTable m table idx
      · rfl
      · exact False.elim (hnf hval)
    unfold isNestedInTable at hfalse
    rw [List.all_eq_false] at hfalse
    rcases hfalse with ⟨row, hrow, hbad⟩
    refine ⟨row, hrow, ?_, ?_⟩
    · cases h1 : row.getD idx.val false
      · rw [h1] at hbad; simp at hbad
      · rfl
    · cases h2 : winAllTrue m row
      · rfl
      · rw [h2] at hbad; simp at hbad

/-- T7(e1): Exact semantics of `resolvesB`. -/
theorem resolvesB_iff {α : Type} [DecidableEq α] (f : List Bool → α)
    (cs : List (List Bool)) (M : List Nat) :
    resolvesB f cs M = true ↔
      ∀ τ1 ∈ cs, ∀ τ2 ∈ cs, (∀ i ∈ M, τ1.getD i false = τ2.getD i false) → f τ1 = f τ2 := by
  unfold resolvesB agreeOn
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · intro h τ1 h1 τ2 h2 hagree
    have hstep := h τ1 h1 τ2 h2
    rcases hstep with hfalse | heq
    · exfalso
      rw [List.all_eq_false] at hfalse
      rcases hfalse with ⟨i, hi, hneq⟩
      have heqi := hagree i hi
      rw [heqi] at hneq
      simp at hneq
    · exact heq
  · intro h τ1 h1 τ2 h2
    by_cases hag : (M.all fun i => decide (τ1.getD i false = τ2.getD i false)) = true
    · right
      apply h τ1 h1 τ2 h2
      intro i hi
      have := List.all_eq_true.mp hag i hi
      simpa using this
    · left
      cases hval : (M.all fun i => decide (τ1.getD i false = τ2.getD i false))
      · rfl
      · exact False.elim (hag hval)

private theorem mem_insertSortedLex (x a : List Nat) (xs : List (List Nat)) :
    a ∈ insertSortedLex x xs ↔ a = x ∨ a ∈ xs := by
  induction xs with
  | nil => simp [insertSortedLex]
  | cons y ys ih =>
    unfold insertSortedLex
    split
    · simp
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

private theorem mem_sortLex (a : List Nat) (xs : List (List Nat)) :
    a ∈ sortLex xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [sortLex]
  | cons x xs ih =>
    simp [sortLex, mem_insertSortedLex, ih]

private theorem minLen_le {xs : List (List Nat)} {s : List Nat} (hs : s ∈ xs) :
    minLen xs ≤ s.length := by
  induction xs with
  | nil => simp at hs
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp at hs; subst hs; simp [minLen]
    | cons b rest' =>
      simp only [minLen]
      rcases List.mem_cons.mp hs with rfl | hr
      · exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (ih hr)

private theorem exists_mem_minLen {xs : List (List Nat)} (hne : xs ≠ []) :
    ∃ s ∈ xs, s.length = minLen xs := by
  induction xs with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨a, by simp, rfl⟩
    | cons b rest' =>
      have ⟨s, hs, hsl⟩ := ih (by simp)
      simp only [minLen]
      by_cases hle : a.length ≤ minLen (b :: rest')
      · exact ⟨a, by simp, by omega⟩
      · exact ⟨s, List.mem_cons_of_mem a hs, by omega⟩

private theorem self_mem_powerSubsets (U : List Nat) : U ∈ powerSubsets U := by
  induction U with
  | nil => simp [powerSubsets]
  | cons x xs ih =>
    simp only [powerSubsets, List.mem_append, List.mem_map]
    right
    exact ⟨xs, ih, rfl⟩

private theorem unknownIndicesAux_ge (m : Nat) (l : List Val3) :
    ∀ x ∈ unknownIndicesAux m l, m ≤ x := by
  induction l generalizing m with
  | nil => intro x hx; simp [unknownIndicesAux] at hx
  | cons a as iha =>
    intro x hx
    cases a <;> simp only [unknownIndicesAux, List.mem_cons] at hx
    · exact Nat.le_trans (Nat.le_succ m) (iha (m + 1) x hx)
    · exact Nat.le_trans (Nat.le_succ m) (iha (m + 1) x hx)
    · rcases hx with rfl | hx'
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ m) (iha (m + 1) x hx')

private theorem mem_unknownIndicesAux_shift (k : Nat) (ρ : List Val3) (j : Nat) :
    (k + j) ∈ unknownIndicesAux k ρ ↔ j ∈ unknownIndicesAux 0 ρ := by
  induction ρ generalizing k j with
  | nil => simp [unknownIndicesAux]
  | cons v vs ih =>
    cases j with
    | zero =>
      cases v <;> simp only [unknownIndicesAux, Nat.add_zero, List.mem_cons]
      · constructor
        · intro h; have := unknownIndicesAux_ge (k + 1) vs k h; omega
        · intro h; have := unknownIndicesAux_ge 1 vs 0 h; omega
      · constructor
        · intro h; have := unknownIndicesAux_ge (k + 1) vs k h; omega
        · intro h; have := unknownIndicesAux_ge 1 vs 0 h; omega
      · simp
    | succ j' =>
      have h1 : k + (j' + 1) = (k + 1) + j' := by omega
      have h2 : j' + 1 = 1 + j' := by omega
      cases v <;> simp only [unknownIndicesAux, List.mem_cons]
      · rw [h1, ih (k + 1) j', Nat.zero_add, h2, ih 1 j']
      · rw [h1, ih (k + 1) j', Nat.zero_add, h2, ih 1 j']
      · constructor
        · rintro (heq | hmem)
          · omega
          · right; rw [h1] at hmem; rw [ih (k + 1) j'] at hmem
            rw [Nat.zero_add, h2]; exact (ih 1 j').mpr hmem
        · rintro (heq | hmem)
          · omega
          · right; rw [Nat.zero_add, h2] at hmem; rw [h1]
            exact (ih (k + 1) j').mpr ((ih 1 j').mp hmem)

private theorem eq_of_agreesWith_and_unknown_eq (ρ : List Val3) (τ1 τ2 : List Bool)
    (h1 : agreesWith ρ τ1 = true) (h2 : agreesWith ρ τ2 = true)
    (hu : ∀ i ∈ unknownIndices ρ, τ1.getD i false = τ2.getD i false) :
    τ1 = τ2 := by
  induction ρ generalizing τ1 τ2 with
  | nil =>
    cases τ1 <;> cases τ2 <;> simp [agreesWith] at h1 h2 ⊢
  | cons v vs ih =>
    cases τ1 with
    | nil => simp [agreesWith] at h1
    | cons b1 bs1 =>
      cases τ2 with
      | nil => simp [agreesWith] at h2
      | cons b2 bs2 =>
        simp only [agreesWith, Bool.and_eq_true] at h1 h2
        have htail_u : ∀ i ∈ unknownIndices vs, bs1.getD i false = bs2.getD i false := by
          intro i hi
          have hmem : (i + 1) ∈ unknownIndices (v :: vs) := by
            unfold unknownIndices at hi ⊢
            have hshift := (mem_unknownIndicesAux_shift 1 vs i).mpr hi
            have heq : 1 + i = i + 1 := by omega
            rw [heq] at hshift
            cases v <;> simp [unknownIndicesAux, hshift]
          have hget := hu (i + 1) hmem
          simpa [List.getD] using hget
        have hbs : bs1 = bs2 := ih bs1 bs2 h1.2 h2.2 htail_u
        have hb : b1 = b2 := by
          cases v with
          | grant =>
            cases b1 <;> cases b2 <;> simp [agreesVal3] at h1 h2 ⊢
          | deny =>
            cases b1 <;> cases b2 <;> simp [agreesVal3] at h1 h2 ⊢
          | unknown =>
            have h0 : 0 ∈ unknownIndices (.unknown :: vs) := by
              simp [unknownIndices, unknownIndicesAux]
            have hget := hu 0 h0
            simpa [List.getD] using hget
        rw [hb, hbs]

/-- Reading all `unknownIndices ρ` always resolves any function `f` over completions agreeing with `ρ`. -/
theorem resolvesB_unknownIndices {α : Type} [DecidableEq α] (f : List Bool → α)
    (ρ : List Val3) (cs : List (List Bool))
    (hag : ∀ τ ∈ cs, agreesWith ρ τ = true) :
    resolvesB f cs (unknownIndices ρ) = true := by
  rw [resolvesB_iff]
  intro τ1 h1 τ2 h2 hu
  have heq := eq_of_agreesWith_and_unknown_eq ρ τ1 τ2 (hag τ1 h1) (hag τ2 h2) hu
  rw [heq]

/-- T7(e2): `minResolvingSubsets` returns `none` iff `cs = []`. -/
theorem minResolvingSubsets_none_iff {α : Type} [DecidableEq α]
    (f : List Bool → α) (ρ : List Val3) (cs : List (List Bool)) :
    minResolvingSubsets f ρ cs = none ↔ cs = [] := by
  cases cs <;> simp [minResolvingSubsets]

/-- T7(e3): Full soundness, completeness, and nonemptiness of `minResolvingSubsets`
    whenever `cs ≠ []` and all `τ ∈ cs` agree with `ρ`. -/
theorem minResolvingSubsets_complete_and_nonempty {α : Type} [DecidableEq α]
    (f : List Bool → α) (ρ : List Val3) (cs : List (List Bool))
    (hne : cs ≠ []) (hag : ∀ τ ∈ cs, agreesWith ρ τ = true) :
    ∃ ms, minResolvingSubsets f ρ cs = some ms ∧ ms ≠ [] ∧
      ∀ M, M ∈ ms ↔
        (M ∈ powerSubsets (unknownIndices ρ) ∧
         resolvesB f cs M = true ∧
         ∀ M' ∈ powerSubsets (unknownIndices ρ), resolvesB f cs M' = true → M.length ≤ M'.length) := by
  cases cs with
  | nil => contradiction
  | cons w rest =>
    let allRes := (powerSubsets (unknownIndices ρ)).filter (resolvesB f (w :: rest))
    have hallRes_ne : allRes ≠ [] := by
      intro hemp
      have hmem : unknownIndices ρ ∈ allRes :=
        List.mem_filter.mpr ⟨self_mem_powerSubsets _, resolvesB_unknownIndices f ρ (w :: rest) hag⟩
      rw [hemp] at hmem
      simp at hmem
    let k := minLen allRes
    let ms := sortLex (allRes.filter (fun M => M.length == k))
    refine ⟨ms, rfl, ?_, ?_⟩
    · intro hms_emp
      rcases exists_mem_minLen hallRes_ne with ⟨s, hs, hsl⟩
      have hsin : s ∈ ms := by
        rw [mem_sortLex, List.mem_filter]
        exact ⟨hs, by simp [k, hsl]⟩
      rw [hms_emp] at hsin
      simp at hsin
    · intro M
      rw [mem_sortLex, List.mem_filter, List.mem_filter]
      constructor
      · rintro ⟨⟨hpow, hres⟩, hlen⟩
        simp only [beq_iff_eq] at hlen
        refine ⟨hpow, hres, fun M' hM'pow hM'res => ?_⟩
        have hM'in : M' ∈ allRes := List.mem_filter.mpr ⟨hM'pow, hM'res⟩
        have hle := minLen_le hM'in
        omega
      · rintro ⟨hpow, hres, hmin⟩
        have hMin : M ∈ allRes := List.mem_filter.mpr ⟨hpow, hres⟩
        have hle1 : k ≤ M.length := minLen_le hMin
        rcases exists_mem_minLen hallRes_ne with ⟨s, hs, hsl⟩
        have hs_parts := List.mem_filter.mp hs
        have hle2 : M.length ≤ s.length := hmin s hs_parts.1 hs_parts.2
        have hlen_eq : M.length = k := by omega
        exact ⟨⟨hpow, hres⟩, by simp [hlen_eq]⟩

/-- T7(e4): When `cs` is nonempty and `f` is constant on `cs`, `minResolvingSubsets`
    returns `some [[]]` (unique empty resolving subset). -/
theorem minResolvingSubsets_certified_empty {α : Type} [DecidableEq α]
    (f : List Bool → α) (ρ : List Val3) (cs : List (List Bool))
    (hne : cs ≠ []) (hconst : ∀ τ1 ∈ cs, ∀ τ2 ∈ cs, f τ1 = f τ2) :
    minResolvingSubsets f ρ cs = some [[]] := by
  cases cs with
  | nil => contradiction
  | cons w rest =>
    have hnil_pow : ∀ U : List Nat, [] ∈ powerSubsets U := by
      intro U; induction U with
      | nil => simp [powerSubsets]
      | cons x xs ih => simp [powerSubsets, ih]
    have hnil_res : resolvesB f (w :: rest) [] = true := by
      rw [resolvesB_iff]
      intro τ1 h1 τ2 h2 _
      exact hconst τ1 h1 τ2 h2
    have hnil_in : [] ∈ (powerSubsets (unknownIndices ρ)).filter (resolvesB f (w :: rest)) :=
      List.mem_filter.mpr ⟨hnil_pow _, hnil_res⟩
    have hk0 : minLen ((powerSubsets (unknownIndices ρ)).filter (resolvesB f (w :: rest))) = 0 := by
      have hle := minLen_le hnil_in
      simp at hle
      exact hle
    have huniq : ∀ U : List Nat,
        ((powerSubsets U).filter (resolvesB f (w :: rest))).filter (fun M => M.length == 0) = [[]] := by
      intro U
      induction U with
      | nil => simp [powerSubsets, hnil_res]
      | cons x xs ih =>
        have hmap_empty :
            (((powerSubsets xs).map (fun s => x :: s)).filter (resolvesB f (w :: rest))).filter
              (fun M => M.length == 0) = [] := by
          rw [List.filter_eq_nil_iff]
          intro M hM
          have hM' := (List.mem_filter.mp hM).1
          rcases List.mem_map.mp hM' with ⟨s, _, rfl⟩
          simp
        simp only [powerSubsets, List.filter_append, ih, hmap_empty, List.append_nil]
    simp only [minResolvingSubsets, hk0, huniq, sortLex, insertSortedLex]

/-- T7(e5): Full soundness, completeness, and nonemptiness of `inclusionMinimalResolvingSubsets`. -/
theorem inclusionMinimalResolvingSubsets_sound_and_complete {α : Type} [DecidableEq α]
    (f : List Bool → α) (ρ : List Val3) (cs : List (List Bool))
    (hne : cs ≠ []) (hag : ∀ τ ∈ cs, agreesWith ρ τ = true) :
    ∃ ms, inclusionMinimalResolvingSubsets f ρ cs = some ms ∧ ms ≠ [] ∧
      ∀ M, M ∈ ms ↔
        (M ∈ powerSubsets (unknownIndices ρ) ∧
         resolvesB f cs M = true ∧
         ∀ M' ∈ powerSubsets (unknownIndices ρ), resolvesB f cs M' = true →
           ¬ (M'.length < M.length ∧ isSubsetList M' M = true)) := by
  cases cs with
  | nil => contradiction
  | cons w rest =>
    let allRes := (powerSubsets (unknownIndices ρ)).filter (resolvesB f (w :: rest))
    have hallRes_ne : allRes ≠ [] := by
      intro hemp
      have hmem : unknownIndices ρ ∈ allRes :=
        List.mem_filter.mpr ⟨self_mem_powerSubsets _, resolvesB_unknownIndices f ρ (w :: rest) hag⟩
      rw [hemp] at hmem; simp at hmem
    let mins := allRes.filter (fun M =>
      allRes.all (fun M' => !(M'.length < M.length && isSubsetList M' M)))
    let ms := sortLex mins
    refine ⟨ms, rfl, ?_, ?_⟩
    · intro hms_emp
      rcases exists_mem_minLen hallRes_ne with ⟨s, hs, hsl⟩
      have hs_min : s ∈ mins := by
        rw [List.mem_filter]
        refine ⟨hs, ?_⟩
        rw [List.all_eq_true]
        intro M' hM'
        have hle := minLen_le hM'
        have hnotlt : ¬ (M'.length < s.length) := by omega
        simp [hnotlt]
      have hsin : s ∈ ms := (mem_sortLex s mins).mpr hs_min
      rw [hms_emp] at hsin; simp at hsin
    · intro M
      rw [mem_sortLex, List.mem_filter, List.mem_filter]
      simp only [List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      constructor
      · rintro ⟨⟨hpow, hres⟩, hmin⟩
        refine ⟨hpow, hres, fun M' hM'pow hM'res ⟨hlt, hsub⟩ => ?_⟩
        rcases hmin M' (List.mem_filter.mpr ⟨hM'pow, hM'res⟩) with hnl | hns
        · exact hnl hlt
        · rw [hsub] at hns; cases hns
      · rintro ⟨hpow, hres, hmin⟩
        refine ⟨⟨hpow, hres⟩, fun M' hM'in => ?_⟩
        rcases List.mem_filter.mp hM'in with ⟨hM'pow, hM'res⟩
        by_cases hlt : M'.length < M.length
        · right
          cases hsub : isSubsetList M' M
          · rfl
          · exact False.elim (hmin M' hM'pow hM'res ⟨hlt, hsub⟩)
        · exact Or.inl hlt

/-- T7(f): Complete soundness & witness verification of `certRelSeparation`
    (covering `Votes`-vs-`MarksSubset`, `Votes`-vs-`PlainRefusal`, and `Votes`-vs-`SharedAgreement`). -/
theorem certRelSeparation_sound (agrees : List Bool → Bool) (cs : List (List Bool)) :
    (certRelSeparation agrees cs = .inconsistent ↔ cs = []) ∧
    (certRelSeparation agrees cs = .forcedAgree ↔ cs ≠ [] ∧ ∀ τ ∈ cs, agrees τ = true) ∧
    (certRelSeparation agrees cs = .forcedDisagree ↔ cs ≠ [] ∧ ∀ τ ∈ cs, agrees τ = false) ∧
    (∀ wA wD, certRelSeparation agrees cs = .assumptionDependent wA wD →
      wA ∈ cs ∧ agrees wA = true ∧ wD ∈ cs ∧ agrees wD = false) ∧
    ((∃ wA wD, certRelSeparation agrees cs = .assumptionDependent wA wD) ↔
      (∃ wA ∈ cs, agrees wA = true) ∧ (∃ wD ∈ cs, agrees wD = false)) := by
  cases cs with
  | nil =>
    simp [certRelSeparation]
  | cons w rest =>
    simp only [certRelSeparation]
    cases hA : (w :: rest).find? agrees with
    | none =>
      have hallF : ∀ τ ∈ w :: rest, agrees τ = false := by
        intro τ hτ
        have hnf := List.find?_eq_none.mp hA τ hτ
        cases hv : agrees τ
        · rfl
        · exact False.elim (hnf hv)
      cases hD : (w :: rest).find? (fun τ => !(agrees τ)) with
      | none =>
        exfalso
        have hnf := List.find?_eq_none.mp hD w (by simp)
        have hw := hallF w (by simp)
        simp [hw] at hnf
      | some wD =>
        have hnoT : ¬ (∀ τ ∈ w :: rest, agrees τ = true) := fun ht => by
          have h1 := ht w (by simp)
          have h2 := hallF w (by simp)
          rw [h1] at h2; cases h2
        have hnoExT : ¬ (∃ x ∈ w :: rest, agrees x = true) := by
          rintro ⟨x, hx, hxt⟩
          have hxf := hallF x hx
          rw [hxt] at hxf; cases hxf
        refine ⟨by simp, ?_, ?_, ?_, ?_⟩
        · exact ⟨fun h => False.elim (SepOut.noConfusion h), fun ⟨_, ht⟩ => False.elim (hnoT ht)⟩
        · exact ⟨fun _ => ⟨by simp, hallF⟩, fun _ => rfl⟩
        · intro a b h; exact False.elim (SepOut.noConfusion h)
        · exact ⟨fun ⟨_, _, h⟩ => False.elim (SepOut.noConfusion h), fun ⟨hex, _⟩ => False.elim (hnoExT hex)⟩
    | some wA =>
      have hwA_mem : wA ∈ w :: rest := List.mem_of_find?_eq_some hA
      have hwA_true : agrees wA = true := List.find?_some hA
      cases hD : (w :: rest).find? (fun τ => !(agrees τ)) with
      | none =>
        have hallT : ∀ τ ∈ w :: rest, agrees τ = true := by
          intro τ hτ
          have hnf := List.find?_eq_none.mp hD τ hτ
          cases hv : agrees τ
          · simp [hv] at hnf
          · rfl
        have hnoF : ¬ (∀ τ ∈ w :: rest, agrees τ = false) := fun hf => by
          have h1 := hf wA hwA_mem
          rw [hwA_true] at h1; cases h1
        have hnoExF : ¬ (∃ x ∈ w :: rest, agrees x = false) := by
          rintro ⟨x, hx, hxf⟩
          have hxt := hallT x hx
          rw [hxt] at hxf; cases hxf
        refine ⟨by simp, ?_, ?_, ?_, ?_⟩
        · exact ⟨fun _ => ⟨by simp, hallT⟩, fun _ => rfl⟩
        · exact ⟨fun h => False.elim (SepOut.noConfusion h), fun ⟨_, hf⟩ => False.elim (hnoF hf)⟩
        · intro a b h; exact False.elim (SepOut.noConfusion h)
        · exact ⟨fun ⟨_, _, h⟩ => False.elim (SepOut.noConfusion h), fun ⟨_, hex⟩ => False.elim (hnoExF hex)⟩
      | some wD =>
        have hwD_mem : wD ∈ w :: rest := List.mem_of_find?_eq_some hD
        have hwD_false : agrees wD = false := by
          have hp := List.find?_some hD
          cases hv : agrees wD <;> simp [hv] at hp ⊢
        have hnoT : ¬ (∀ τ ∈ w :: rest, agrees τ = true) := fun ht => by
          have h1 := ht wD hwD_mem
          rw [hwD_false] at h1; cases h1
        have hnoF : ¬ (∀ τ ∈ w :: rest, agrees τ = false) := fun hf => by
          have h1 := hf wA hwA_mem
          rw [hwA_true] at h1; cases h1
        refine ⟨by simp, ?_, ?_, ?_, ?_⟩
        · exact ⟨fun h => False.elim (SepOut.noConfusion h), fun ⟨_, ht⟩ => False.elim (hnoT ht)⟩
        · exact ⟨fun h => False.elim (SepOut.noConfusion h), fun ⟨_, hf⟩ => False.elim (hnoF hf)⟩
        · intro a b h
          injection h with ha hb
          subst ha; subst hb
          exact ⟨hwA_mem, hwA_true, hwD_mem, hwD_false⟩
        · exact ⟨fun _ => ⟨⟨wA, hwA_mem, hwA_true⟩, ⟨wD, hwD_mem, hwD_false⟩⟩,
                 fun _ => ⟨wA, wD, rfl⟩⟩

end MarksIdentifiability

#print axioms MarksIdentifiability.mem_allCompletions_iff
#print axioms MarksIdentifiability.mem_consistentCompletions_iff
#print axioms MarksIdentifiability.certOverC_inconsistent_iff
#print axioms MarksIdentifiability.certOverC_certified_iff
#print axioms MarksIdentifiability.certOverC_ambiguous_sound
#print axioms MarksIdentifiability.certOverC_ambiguous_iff
#print axioms MarksIdentifiability.checkTableNested_nested_sound
#print axioms MarksIdentifiability.checkTableNested_noSubset_sound
#print axioms MarksIdentifiability.resolvesB_iff
#print axioms MarksIdentifiability.resolvesB_unknownIndices
#print axioms MarksIdentifiability.minResolvingSubsets_none_iff
#print axioms MarksIdentifiability.minResolvingSubsets_complete_and_nonempty
#print axioms MarksIdentifiability.minResolvingSubsets_certified_empty
#print axioms MarksIdentifiability.inclusionMinimalResolvingSubsets_sound_and_complete
#print axioms MarksIdentifiability.certRelSeparation_sound
