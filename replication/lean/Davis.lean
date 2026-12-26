import PartialCertifier

/- A finite, stipulated illustration of a dispute over Freeman.
   Columns: plurality, concurrence, dissent. No interpretation of legal
   language or assertion about other scenarios is made by this check. -/
namespace MarksIdentifiability.Davis
def partialTable := [[true, true, false], [true, false, false]]
def largerTable := partialTable ++ [[false, true, false]]

theorem crossing :
    checkTableNested 2 partialTable = .certifiedNested ⟨1, by decide⟩ ∧
    checkTableNested 2 largerTable = .certifiedNoSubset ∧
    certMarksSubset .unconstrained (checkTableNested 2 partialTable)
      [.deny, .grant, .deny] = .eval .inconsistent ∧
    certMarksSubset .unconstrained (checkTableNested 2 largerTable)
      [.grant, .deny, .deny] = .eval (.certified none) ∧
    certMarksSubset .unconstrained (m := 2) .uncertified
      [.grant, .deny, .deny] = .unavailable := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- In the rival reading, considering the range suffices for the plurality.
-- Changing that one entry restores inclusion on the stated domain.
theorem consideration :
    checkTableNested 2 (partialTable ++ [[true, true, false]]) =
      .certifiedNested ⟨1, by decide⟩ := by
  rfl

#print axioms crossing
#print axioms consideration
end MarksIdentifiability.Davis
