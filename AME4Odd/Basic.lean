/-
Copyright (c) 2026 Rafael Batista. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rafael Batista
-/
module

public import AME4Odd.Defs

/-!
# An MDS criterion for maximally mixed two-party reductions on four parties

Uses the definitions of Open Quantum Problem 35 of Formal Conjectures, copied in `AME4Odd.Defs`.
`IsMDS S` says that, on four parties, any two distinct positions determine a member of `S` and every pair of values at
those positions occurs. `hasMM_of_isMDS` shows that a uniform superposition over such a set has
maximally mixed reduction on the first two parties; `IsMDS.perm` shows the property survives any
permutation of the parties, so all 24 permutations in `IsAME` are handled at once.
-/

@[expose] public section

namespace AME4Odd

open OpenQuantumProblem35


/-- On 4 parties: any two distinct positions determine a member of `S`, and every pair of
values at those positions is realised. -/
def IsMDS {d : ℕ} (S : Config 4 d → Prop) : Prop :=
  (∀ i j : Fin 4, i ≠ j → ∀ a b : Fin d, ∃ u, S u ∧ u i = a ∧ u j = b) ∧
  (∀ i j : Fin 4, i ≠ j → ∀ u v, S u → S v → u i = v i → u j = v j → u = v)

/-- Permuting the parties preserves the MDS property (positions are just relabelled). -/
lemma IsMDS.perm {d : ℕ} {S : Config 4 d → Prop} (hS : IsMDS S) (π : Equiv.Perm (Fin 4)) :
    IsMDS (fun w => S (permuteConfig π w)) := by
  refine ⟨?_, ?_⟩
  · intro i j hij a b
    obtain ⟨u, hu, hui, huj⟩ := hS.1 (π.symm i) (π.symm j) (π.symm.injective.ne hij) a b
    refine ⟨permuteConfig π.symm u, ?_, hui, huj⟩
    have hback : permuteConfig π (permuteConfig π.symm u) = u := by
      funext k; simp [permuteConfig]
    show S (permuteConfig π (permuteConfig π.symm u))
    rw [hback]; exact hu
  · intro i j hij w v hw hv hwi hwj
    have key := hS.2 (π.symm i) (π.symm j) (π.symm.injective.ne hij)
      (permuteConfig π w) (permuteConfig π v) hw hv
      (by simpa [permuteConfig] using hwi) (by simpa [permuteConfig] using hwj)
    funext k
    have := congrFun key (π.symm k)
    simpa [permuteConfig] using this

/-- Splitting a configuration into its first 2 and last 2 entries and recombining is the
identity. -/
lemma combineFirst_split {n d m : ℕ} (hm : m ≤ n) (u : Config n d) :
    combineFirst (n := n) (d := d) m hm (fun i => u (leftIndex hm i))
      (fun i => u (rightIndex hm i)) = u := by
  funext k
  by_cases hk : k.1 < m
  · simp only [combineFirst, dif_pos hk]
    exact congrArg u (Fin.ext rfl)
  · simp only [combineFirst, dif_neg hk]
    exact congrArg u (Fin.ext (show m + (k.1 - m) = k.1 by omega))

/-- Core lemma: a uniform superposition over an MDS set has maximally mixed reduction on the
first two parties. The "completion" (last two entries as a function of the first two) exists,
is unique, and is injective, all by the MDS property. -/
lemma hasMM_of_isMDS {d : ℕ} (hm : 2 ≤ 4) (S : Config 4 d → Prop) [DecidablePred S]
    (hS : IsMDS S) (ψ : StateVector 4 d) (coeff : ℂ)
    (hψ : ∀ w, ψ w = if S w then coeff else 0)
    (hnorm : coeff * star coeff = ((Fintype.card (Config 2 d) : ℂ)⁻¹)) :
    HasMaximallyMixedFirstReduction (n := 4) (d := d) 2 hm ψ := by
  classical
  -- the two left positions (0,1) and the two right positions (2,3) are distinct
  have hl : leftIndex hm (0 : Fin 2) ≠ leftIndex hm 1 := by
    intro h; have := congrArg Fin.val h; simp [leftIndex] at this
  let r0 : Fin (4 - 2) := ⟨0, by norm_num⟩
  let r1 : Fin (4 - 2) := ⟨1, by norm_num⟩
  have hr : rightIndex hm r0 ≠ rightIndex hm r1 := by
    intro h; have := congrArg Fin.val h; simp [rightIndex, r0, r1] at this
  -- existence of a completion
  have hex : ∀ x : Config 2 d, ∃ z, S (combineFirst 2 hm x z) := by
    intro x
    obtain ⟨u, hu, hu0, hu1⟩ := hS.1 _ _ hl (x 0) (x 1)
    refine ⟨fun k => u (rightIndex hm k), ?_⟩
    have hx : x = fun i => u (leftIndex hm i) := by
      funext i
      fin_cases i
      · exact hu0.symm
      · exact hu1.symm
    rw [hx, combineFirst_split]
    exact hu
  -- uniqueness: the first two entries determine the last two
  have huniq : ∀ x z z', S (combineFirst 2 hm x z) → S (combineFirst 2 hm x z') → z = z' := by
    intro x z z' hz hz'
    have h := hS.2 _ _ hl _ _ hz hz' (by simp) (by simp)
    funext k
    have := congrArg (fun w => w (rightIndex hm k)) h
    simpa using this
  -- injectivity: the last two entries determine the first two
  have hinj : ∀ x y z, S (combineFirst 2 hm x z) → S (combineFirst 2 hm y z) → x = y := by
    intro x y z hx hy
    have h := hS.2 _ _ hr _ _ hx hy (by simp) (by simp)
    funext k
    have := congrArg (fun w => w (leftIndex hm k)) h
    simpa using this
  choose f hf using hex
  refine hasMaximallyMixedFirstReduction_of_completion hm ψ f coeff ?_ ?_ hnorm
  · intro x z
    rw [hψ]
    by_cases hz : z = f x
    · subst hz
      rw [if_pos (hf x), if_pos rfl]
    · have hnS : ¬ S (combineFirst 2 hm x z) := fun hS' => hz (huniq x z (f x) hS' (hf x))
      rw [if_neg hnS, if_neg hz]
  · intro x y hxy
    apply hinj x y (f x) (hf x)
    rw [hxy]
    exact hf y

end AME4Odd
