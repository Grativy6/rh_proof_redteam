import FormalConjecturesForMathlib.Computability.Complexity
import IUsedLeanToProveRH

namespace Hearthline.Punchline

open ComplexityTheory

theorem iProvedPEqualsNP : (P = NP) = (P = NP) :=
  bothSwitchesAgree (P = NP)

theorem iProvedPNotEqualsNP : (P ≠ NP) = (P ≠ NP) :=
  bothSwitchesAgree (P ≠ NP)

-- On the unwrapped propositions, classical logic gives precisely one winner.
theorem atLeastOneHeadline : P = NP ∨ P ≠ NP :=
  Classical.em (P = NP)

theorem noDoublePrize : ¬ (P = NP ∧ P ≠ NP) :=
  fun ⟨yes, no⟩ => no yes

-- Bare controls. The replay also runs these unguarded and keeps the evidence.
/--
error: Type mismatch
  iProvedPEqualsNP
has type
  (P = NP) = (P = NP)
but is expected to have type
  P = NP
-/
#guard_msgs in
example : P = NP := iProvedPEqualsNP

/--
error: Type mismatch
  iProvedPNotEqualsNP
has type
  (P ≠ NP) = (P ≠ NP)
but is expected to have type
  P ≠ NP
-/
#guard_msgs in
example : P ≠ NP := iProvedPNotEqualsNP

-- Infer the pair first. Checking a tuple against the goal can stop at its first field.
/--
error: Type mismatch
  both
has type
  (P = NP) = (P = NP) ∧ (P ≠ NP) = (P ≠ NP)
but is expected to have type
  P = NP ∧ P ≠ NP
-/
#guard_msgs in
example : P = NP ∧ P ≠ NP :=
  let both := And.intro iProvedPEqualsNP iProvedPNotEqualsNP
  both

#check iProvedPEqualsNP
#check iProvedPNotEqualsNP
#check atLeastOneHeadline
#check noDoublePrize
#print axioms ComplexityTheory.P
#print axioms ComplexityTheory.NP
#print axioms iProvedPEqualsNP
#print axioms iProvedPNotEqualsNP
#print axioms atLeastOneHeadline
#print axioms noDoublePrize

end Hearthline.Punchline
