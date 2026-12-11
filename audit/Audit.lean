/-
Copyright (c) 2026 Rafael Batista. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rafael Batista
-/
module

import AME4Odd

/-!
# Audit

The statement `Solution` proves under Formal Conjectures' name has exactly the type of the
repository's own headline theorem, and depends only on the standard axioms. The benchmark case
`ame_4_3_exists` of Formal Conjectures follows too.
-/

/-- Formal Conjectures' name and the headline have the same type. -/
example : type_of% @OpenQuantumProblem35.ame_4_exists_of_odd := @AME4Odd.ame_4_exists_of_odd

/-- AME(4, 3), Formal Conjectures' `ame_4_3_exists`, from the family. -/
example : OpenQuantumProblem35.ExistsAME 4 3 :=
  OpenQuantumProblem35.ame_4_exists_of_odd ⟨1, rfl⟩

/- `combineFirst` differs from Formal Conjectures' text in one proof step (see `Challenge.lean`).
Here is Formal Conjectures' original, with `omega`, under another name; it is the same function. -/

namespace OpenQuantumProblem35

/--
Merge a configuration on the first $m$ parties and a configuration on the remaining $n-m$
parties into a configuration on all $n$ parties.
-/
def combineFirstFC {n d : ℕ} (m : ℕ) (hm : m ≤ n)
    (x : Config m d) (y : Config (n - m) d) : Config n d :=
  fun i =>
    if hi : i.1 < m then
      x ⟨i.1, hi⟩
    else
      y ⟨i.1 - m, by
        have him : m ≤ i.1 := Nat.le_of_not_gt hi
        omega⟩

example : @combineFirstFC = @combineFirst := rfl

end OpenQuantumProblem35

/--
info: 'OpenQuantumProblem35.ame_4_exists_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OpenQuantumProblem35.ame_4_exists_of_odd

/-- info: 'AME4Odd.ame_4_exists_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AME4Odd.ame_4_exists_of_odd
