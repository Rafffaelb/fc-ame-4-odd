/-
Copyright (c) 2026 Rafael Batista. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rafael Batista
-/
module

public import AME4Odd.Defs
public import AME4Odd.Basic
public import AME4Odd.Code
public import AME4Odd.FormalTarget

/-!
# AME(4, d) for odd d

A Lean 4 proof of Formal Conjectures' `OpenQuantumProblem35.ame_4_exists_of_odd`: an absolutely
maximally entangled state of four parties exists in every odd local dimension `d`.

* `AME4Odd.Defs`: Formal Conjectures' definitions and lemmas for Open Quantum Problem 35, copied;
* `AME4Odd.Basic`: an MDS criterion for maximally mixed two-party reductions on four parties;
* `AME4Odd.Code`: the code `(s, t, s + t, s + 2t)` over `ℤ/d`, MDS for odd `d`, and the witness;
* `AME4Odd.FormalTarget`: the headline theorem, also under Formal Conjectures' name.
-/
