import AME4Odd

/-! Prints the axioms used. Expected: `[propext, Classical.choice, Quot.sound]`. -/

-- The statement is literally the Formal Conjectures proposition:
example {d : ℕ} (hodd : Odd d) : OpenQuantumProblem35.ExistsAME 4 d :=
  AME4Odd.ame_4_exists_of_odd hodd

#print axioms AME4Odd.ame_4_exists_of_odd
#print axioms AME4Odd.ame_4_3_exists
