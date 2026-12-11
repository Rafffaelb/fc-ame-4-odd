/-
Copyright (c) 2026 Rafael Batista. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rafael Batista
-/
module

public import AME4Odd.Basic

/-!
# The code `(s, t, s + t, s + 2t)` over `ℤ/d`

For odd `d` this code is MDS: any two positions determine `(s, t)`. Equivalently, the Latin
squares `L₁(s,t) = s + t` and `L₂(s,t) = s + 2t` are orthogonal. The only place where oddness is
used is `dbl_inj` (cancelling a factor `2`), needed for the position pair `(0, 3)`.
The witness `ame4 d` is the uniform superposition over the `d²` codewords.
-/

@[expose] public section

namespace AME4Odd

open OpenQuantumProblem35


section Code

variable {d : ℕ}

/-- The codeword with parameters `s, t` (written with additions only: `s + 2t = s + t + t`). -/
def code (s t : Fin d) : Config 4 d :=
  fun k => if k = 0 then s else if k = 1 then t else if k = 2 then s + t else s + t + t

@[simp]
lemma code_0 (s t : Fin d) : code s t 0 = s := by simp [code]
@[simp]
lemma code_1 (s t : Fin d) : code s t 1 = t := by simp [code]
@[simp]
lemma code_2 (s t : Fin d) : code s t 2 = s + t := by simp [code]
@[simp]
lemma code_3 (s t : Fin d) : code s t 3 = s + t + t := by simp [code]

/-- In odd dimension, doubling is injective on `ℤ/d`: `2t = 2t'` forces `t = t'`.
(Proof on the underlying naturals: `2t mod d` is either `2t` or `2t - d`, and a mismatch would
make `d` even.) -/
lemma dbl_inj (hodd : Odd d) {t t' : Fin d} (h : t + t = t' + t') : t = t' := by
  have hv := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_add] at hv
  obtain ⟨k, hk⟩ := hodd
  have ht := t.isLt
  have ht' := t'.isLt
  have key : ∀ a, a < 2 * d → a % d = if a < d then a else a - d := by
    intro a ha
    split_ifs with h'
    · exact Nat.mod_eq_of_lt h'
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [key _ (by omega), key _ (by omega)] at hv
  apply Fin.ext
  split_ifs at hv <;> omega

variable {s t s' t' : Fin d}

/- The six unordered pairs of positions: from the two values we recover `(s, t)`. -/

lemma inj01 (h1 : code s t 0 = code s' t' 0) (h2 : code s t 1 = code s' t' 1) :
    s = s' ∧ t = t' := by
  simp only [code_0, code_1] at h1 h2
  exact ⟨h1, h2⟩

lemma inj02 (h1 : code s t 0 = code s' t' 0) (h2 : code s t 2 = code s' t' 2) :
    s = s' ∧ t = t' := by
  simp only [code_0, code_2] at h1 h2
  subst h1
  exact ⟨rfl, add_left_cancel h2⟩

lemma inj03 (hodd : Odd d) (h1 : code s t 0 = code s' t' 0) (h2 : code s t 3 = code s' t' 3) :
    s = s' ∧ t = t' := by
  simp only [code_0, code_3] at h1 h2
  subst h1
  refine ⟨rfl, dbl_inj hodd ?_⟩
  rw [add_assoc, add_assoc] at h2
  exact add_left_cancel h2

lemma inj12 (h1 : code s t 1 = code s' t' 1) (h2 : code s t 2 = code s' t' 2) :
    s = s' ∧ t = t' := by
  simp only [code_1, code_2] at h1 h2
  subst h1
  exact ⟨add_right_cancel h2, rfl⟩

lemma inj13 (h1 : code s t 1 = code s' t' 1) (h2 : code s t 3 = code s' t' 3) :
    s = s' ∧ t = t' := by
  simp only [code_1, code_3] at h1 h2
  subst h1
  exact ⟨add_right_cancel (add_right_cancel h2), rfl⟩

lemma inj23 (h1 : code s t 2 = code s' t' 2) (h2 : code s t 3 = code s' t' 3) :
    s = s' ∧ t = t' := by
  simp only [code_2, code_3] at h1 h2
  rw [h1] at h2
  have ht : t = t' := add_left_cancel h2
  subst ht
  exact ⟨add_right_cancel h1, rfl⟩

/-- Any two distinct positions determine `(s, t)`: dispatch to the six cases above. -/
lemma code_pair_inj (hodd : Odd d) (i j : Fin 4) (hij : i ≠ j) (s t s' t' : Fin d)
    (h1 : code s t i = code s' t' i) (h2 : code s t j = code s' t' j) :
    s = s' ∧ t = t' := by
  fin_cases i <;> fin_cases j <;>
  first
  | exact absurd rfl hij
  | exact inj01 h1 h2 | exact inj01 h2 h1
  | exact inj02 h1 h2 | exact inj02 h2 h1
  | exact inj03 hodd h1 h2 | exact inj03 hodd h2 h1
  | exact inj12 h1 h2 | exact inj12 h2 h1
  | exact inj13 h1 h2 | exact inj13 h2 h1
  | exact inj23 h1 h2 | exact inj23 h2 h1

/-- The values of the codeword at two positions. -/
def pairMap (i j : Fin 4) (st : Fin d × Fin d) : Fin d × Fin d :=
  (code st.1 st.2 i, code st.1 st.2 j)

lemma pairMap_injective (hodd : Odd d) (i j : Fin 4) (hij : i ≠ j) :
    Function.Injective (pairMap (d := d) i j) := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  have h1 : code s t i = code s' t' i := congrArg Prod.fst h
  have h2 : code s t j = code s' t' j := congrArg Prod.snd h
  obtain ⟨rfl, rfl⟩ := code_pair_inj hodd i j hij s t s' t' h1 h2
  rfl

/-- A configuration is a codeword iff it equals the codeword built from its first two entries. -/
def IsCode (u : Config 4 d) : Prop := u = code (u 0) (u 1)

instance : DecidablePred (IsCode (d := d)) :=
  fun u => inferInstanceAs (Decidable (u = code (u 0) (u 1)))

lemma isCode_code (s t : Fin d) : IsCode (code s t) := by
  show code s t = code (code s t 0) (code s t 1)
  rw [code_0, code_1]

/-- The code is MDS. Existence of a codeword with prescribed values at two positions follows
from injectivity of `pairMap` on the finite set `Fin d × Fin d` (injective ⇒ surjective). -/
lemma isCode_mds (hodd : Odd d) : IsMDS (IsCode (d := d)) := by
  refine ⟨?_, ?_⟩
  · intro i j hij a b
    obtain ⟨⟨s, t⟩, hst⟩ :=
      (Finite.injective_iff_surjective.mp (pairMap_injective hodd i j hij)) (a, b)
    exact ⟨code s t, isCode_code s t, congrArg Prod.fst hst, congrArg Prod.snd hst⟩
  · intro i j hij u v hu hv hi hj
    have hu' : u = code (u 0) (u 1) := hu
    have hv' : v = code (v 0) (v 1) := hv
    have hi' : code (u 0) (u 1) i = code (v 0) (v 1) i := by rw [← hu', ← hv']; exact hi
    have hj' : code (u 0) (u 1) j = code (v 0) (v 1) j := by rw [← hu', ← hv']; exact hj
    obtain ⟨h0, h1⟩ := code_pair_inj hodd i j hij _ _ _ _ hi' hj'
    calc u = code (u 0) (u 1) := hu'
      _ = code (v 0) (v 1) := by rw [h0, h1]
      _ = v := hv'.symm

variable (d) in
/-- The witness state: amplitude `1/d` on each of the `d²` codewords. -/
noncomputable def ame4 : StateVector 4 d :=
  mkStateVector fun u => if IsCode u then ((d : ℂ)⁻¹) else 0

lemma code_injective : Function.Injective (fun st : Fin d × Fin d => code st.1 st.2) := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  have h0 : s = s' := by simpa using congrFun h 0
  have h1 : t = t' := by simpa using congrFun h 1
  rw [h0, h1]

lemma ame4_normalized [NeZero d] : IsNormalized (ame4 d) := by
  rw [isNormalized_iff_norm_sq_eq_one]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have himg : (Finset.univ.filter (IsCode (d := d))) =
      Finset.univ.image (fun st : Fin d × Fin d => code st.1 st.2) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists]
    constructor
    · intro h; exact ⟨u 0, u 1, Eq.symm h⟩
    · rintro ⟨s, t, rfl⟩; exact isCode_code s t
  have hcard : (Finset.univ.filter (IsCode (d := d))).card = d ^ 2 := by
    rw [himg, Finset.card_image_of_injective _ code_injective]
    simp [sq]
  calc ‖ame4 d‖ ^ 2 = ∑ u, ‖ame4 d u‖ ^ 2 := by simpa using EuclideanSpace.norm_sq_eq (ame4 d)
    _ = ∑ u ∈ Finset.univ.filter (IsCode (d := d)), ((d : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        show ‖(if IsCode u then ((d : ℂ)⁻¹) else 0)‖ ^ 2 = _
        by_cases h : IsCode u
        · simp [h, inv_pow]
        · simp [h]
    _ = 1 := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        push_cast
        field_simp

/-- The code state is AME(4,d) for odd `d`. -/
theorem ame4_isAME [NeZero d] (hodd : Odd d) : IsAME (n := 4) (d := d) (ame4 d) := by
  refine ⟨ame4_normalized, fun π => ?_⟩
  show HasMaximallyMixedFirstReduction (n := 4) (d := d) 2 (by norm_num) (permuteState π (ame4 d))
  refine hasMM_of_isMDS (by norm_num) (fun w => IsCode (permuteConfig π w))
    ((isCode_mds hodd).perm π) _ ((d : ℂ)⁻¹) (fun w => rfl) ?_
  have hstar : star ((d : ℂ)⁻¹) = (d : ℂ)⁻¹ := by simp
  rw [hstar, card_config]
  push_cast
  ring

end Code

end AME4Odd
