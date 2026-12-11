/-
Copyright (c) 2026 Rafael Batista. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rafael Batista
-/
module

public import AME4Odd.Code

/-!
# The headline: AME(4, d) exists for every odd d

The witness `AME4Odd.ame4 d` is the uniform superposition over the code
`{(s, t, s + t, s + 2t) : s, t ∈ ℤ/d}`, which is MDS for odd `d` (`AME4Odd.isCode_mds`), so every
two-party reduction is maximally mixed (`AME4Odd.hasMM_of_isMDS`, `AME4Odd.IsMDS.perm`).

The statement is Formal Conjectures' own `OpenQuantumProblem35.ame_4_exists_of_odd`, proved here
under that name, which is the name `Challenge.lean` and Palomar's Comparator check.
-/

@[expose] public section

namespace AME4Odd

open OpenQuantumProblem35

/-- **AME(4, d) exists for every odd `d`.** -/
theorem ame_4_exists_of_odd {d : ℕ} (hodd : Odd d) : ExistsAME 4 d := by
  have : NeZero d := ⟨by obtain ⟨k, hk⟩ := hodd; omega⟩
  exact ⟨ame4 d, ame4_isAME hodd⟩

/-- The benchmark case AME(4, 3). -/
theorem ame_4_3_exists : ExistsAME 4 3 := ame_4_exists_of_odd ⟨1, rfl⟩

/-- A further concrete case, AME(4, 5). -/
theorem ame_4_5_exists : ExistsAME 4 5 := ame_4_exists_of_odd ⟨2, rfl⟩

end AME4Odd

/- ## Formal Conjectures' name -/

namespace OpenQuantumProblem35

/-- Formal Conjectures' `ame_4_exists_of_odd`: an AME(4, d) state exists for every odd `d`. -/
theorem ame_4_exists_of_odd {d : ℕ} (hodd : Odd d) : ExistsAME 4 d :=
  AME4Odd.ame_4_exists_of_odd hodd

end OpenQuantumProblem35
