/-
Copyright (c) 2026 Rafael Batista. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rafael Batista
-/
import AME4Odd.Code

/-!
# The Formal Conjectures target

States and proves, against the pinned Formal Conjectures definitions of Open Quantum Problem 35,
that an AME(4,d) state exists for every odd local dimension `d`. The existing benchmark statement
`OpenQuantumProblem35.ame_4_3_exists` is the case `d = 3`.
-/

namespace AME4Odd

open OpenQuantumProblem35

/-- An $\mathrm{AME}(4,d)$ state exists for every odd local dimension $d$. -/
theorem ame_4_exists_of_odd {d : ℕ} (hodd : Odd d) : ExistsAME 4 d := by
  have : NeZero d := ⟨by obtain ⟨k, hk⟩ := hodd; omega⟩
  exact ⟨ame4 d, ame4_isAME hodd⟩

/-- The existing benchmark case `ame_4_3_exists`. -/
theorem ame_4_3_exists : ExistsAME 4 3 := ame_4_exists_of_odd ⟨1, rfl⟩

/-- A further concrete case. -/
theorem ame_4_5_exists : ExistsAME 4 5 := ame_4_exists_of_odd ⟨2, rfl⟩

end AME4Odd
