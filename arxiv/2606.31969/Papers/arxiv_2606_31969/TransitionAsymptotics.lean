module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Joye, Marco Merkli, "The contact
   temperature of arbitrary quantum states", arXiv:2606.31969 (v1),
   https://arxiv.org/abs/2606.31969. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31969.TransitionSpectrum

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Transition-Matrix Remarks and Appendix A.2 (`G⁻(β)` Spectral Lemma)

Formalization of Proposition 1 Remarks (i)–(iv) (`\label{ginfini}`, entire complex analyticity,
`β = 0` spectrum, `β → +∞` upper-triangular limit, and negative-`β` non-positivity) and the
Appendix A.2 `G⁻(β)` spectral lemma from Joye and Merkli, *The contact
temperature of arbitrary quantum states* (`arXiv:2606.31969v1`).

## Main declarations

- **Proposition 1 Remarks (i)–(iv)**: `upperTransitionMatrix_add_const`, `upperTransitionMatrixℂ`,
  `analyticOnNhd_upperTransitionMatrixℂ`, `upperTransitionMatrix_zero_mulVec_of_sum_eq_one`,
  `charpoly_upperTransitionMatrix_zero`, `charpoly_map_upperTransitionMatrix_zero`,
  `upperTransitionMatrixInfty`, `tendsto_upperTransitionMatrix_atTop`,
  `isUpperTriangular_upperTransitionMatrixInfty`, `charpoly_map_upperTransitionMatrixInfty`,
  `upperTransitionMatrixInfty_mulVec_eigenstateDensity_zero`,
  `eventually_upperTransitionMatrix_atBot_neg`,
  `eventually_upperTransitionMatrix_update_lastIdx_neg`,
  `eventually_upperTransitionMatrix_update_lastIdx_penultimate_neg`.
- **Appendix A.2 (`G⁻(β)`)**: `lowerTransitionMatrix_eq_upperTransitionMatrix_revNeg`,
  `lowerTransitionMatrix_sharp_lower_bound`, `lowerTransitionMatrix_pos`,
  `isPrimitive_lowerTransitionMatrix`, `lowerTransitionMatrix_mulVec_systemGibbs`,
  `rootMultiplicity_one_lowerTransitionMatrix`,
  `mem_Ioc_zero_one_of_mem_spectrum_lowerTransitionMatrix`.

## Source correspondence

Corresponds to Section 4 (Remarks (i)–(iv)) and Appendix A.2
of `arXiv:2606.31969v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Polynomial Topology
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2606_31969

/-! ### Private Helpers -/

private lemma tendsto_finset_sum_nhds' {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {l : Filter α} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_upperTransitionMatrix_entry_atTop {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} (hε : StrictMono ε) (j j' : Fin d) :
    Tendsto (fun β ↦ upperTransitionMatrix ε β j j') atTop
      (𝓝 (if j ≤ j' then (j'.1 + 1 : ℝ)⁻¹ else 0)) := by
  simp_rw [upperTransitionMatrix_entry_eq_shift]
  have hexp0 : ∀ u : Fin d, j' < u →
      Tendsto (fun β : ℝ ↦ Real.exp (-β * (ε u - ε j'))) atTop (𝓝 0) := fun u hu ↦
    Real.tendsto_exp_atBot.comp
      ((Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos (sub_pos.mpr (hε hu))) tendsto_id).congr
        fun β ↦ by dsimp; ring)
  by_cases hj : j ≤ j'
  · rw [ite_eq_left hj]; have hmax : max j j' = j' := max_eq_right hj
    by_cases hj'_last : j'.1 + 1 < d
    · have hsum : Tendsto (fun β ↦ ∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
          (s.1 + 1 : ℝ)⁻¹ *
            (Real.exp (-β * (ε s - ε j')) - Real.exp (-β * (ε ⟨s.1 + 1, h.2⟩ - ε j'))) else 0)
          atTop (𝓝 (∑ s : Fin d, if s = j' then (j'.1 + 1 : ℝ)⁻¹ else 0)) :=
        tendsto_finset_sum_nhds' Finset.univ fun s _ ↦ by
          by_cases h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d
          · simp_rw [dite_eq_left h]
            have hs_ge : j' ≤ s := Fin.le_iff_val_le_val.mpr (by rw [hmax] at h; exact h.1)
            have hsucc : j' < ⟨s.1 + 1, h.2⟩ :=
              Fin.lt_def.mpr (Nat.lt_of_le_of_lt hs_ge (Nat.lt_succ_self s.1))
            by_cases hsj' : s = j'
            · subst hsj'; simp only [↓reduceIte, sub_self, mul_zero, Real.exp_zero]
              simpa using (tendsto_const_nhds (x := (s.1 + 1 : ℝ)⁻¹)).mul
                ((tendsto_const_nhds (x := (1 : ℝ))).sub (hexp0 _ hsucc))
            · rw [ite_eq_right hsj']
              simpa using (tendsto_const_nhds (x := (s.1 + 1 : ℝ)⁻¹)).mul
                ((hexp0 s (lt_of_le_of_ne hs_ge (Ne.symm hsj'))).sub (hexp0 _ hsucc))
          · simp_rw [dite_eq_right h]
            have hsne : s ≠ j' := fun heq ↦ h ⟨by rw [heq, hmax], heq ▸ hj'_last⟩
            rw [ite_eq_right hsne]
            exact tendsto_const_nhds
      simpa using hsum.add
        ((tendsto_const_nhds (x := (d : ℝ)⁻¹)).mul
          (hexp0 (lastIdx d) (Fin.lt_def.mpr (by rw [val_lastIdx]; omega))))
    · have hj'_eq : j' = lastIdx d := Fin.ext (by rw [val_lastIdx]; have := j'.isLt; omega)
      have hnone : ∀ s : Fin d, ¬((max j j').1 ≤ s.1 ∧ s.1 + 1 < d) := fun s h ↦ by
        rw [hmax, hj'_eq, val_lastIdx] at h; omega
      have hlim_eq : (fun β ↦ (∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
          (s.1 + 1 : ℝ)⁻¹ *
            (Real.exp (-β * (ε s - ε j')) - Real.exp (-β * (ε ⟨s.1 + 1, h.2⟩ - ε j'))) else 0) +
          (d : ℝ)⁻¹ * Real.exp (-β * (ε (lastIdx d) - ε j'))) =
          fun _ ↦ (j'.1 + 1 : ℝ)⁻¹ := funext fun β ↦ by
        rw [Finset.sum_eq_zero fun s _ ↦ dite_eq_right (hnone s), zero_add, hj'_eq, sub_self,
          mul_zero, Real.exp_zero, mul_one, val_lastIdx, Nat.cast_sub (NeZero.pos d), Nat.cast_one]
        ring
      rw [hlim_eq]; exact tendsto_const_nhds
  · rw [ite_eq_right hj]; have hj'j : j' < j := lt_of_not_ge hj
    have hlt_last : j' < lastIdx d :=
      lt_of_lt_of_le hj'j (Fin.le_iff_val_le_val.mpr (by rw [val_lastIdx]; have := j.isLt; omega))
    have hsum : Tendsto (fun β ↦ ∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
        (s.1 + 1 : ℝ)⁻¹ *
          (Real.exp (-β * (ε s - ε j')) - Real.exp (-β * (ε ⟨s.1 + 1, h.2⟩ - ε j'))) else 0)
        atTop (𝓝 (∑ _ : Fin d, (0 : ℝ))) :=
      tendsto_finset_sum_nhds' Finset.univ fun s _ ↦ by
        by_cases h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d
        · simp_rw [dite_eq_left h]
          have hlt1 : j' < s := Fin.lt_def.mpr (lt_of_lt_of_le (Fin.lt_def.mp hj'j)
            (le_trans (Fin.le_iff_val_le_val.mp (le_max_left j j')) h.1))
          simpa using (tendsto_const_nhds (x := (s.1 + 1 : ℝ)⁻¹)).mul
            ((hexp0 s hlt1).sub (hexp0 _ (lt_trans hlt1 (Fin.lt_def.mpr (Nat.lt_succ_self s.1)))))
        · simp_rw [dite_eq_right h]; exact tendsto_const_nhds
    simpa using hsum.add ((tendsto_const_nhds (x := (d : ℝ)⁻¹)).mul (hexp0 (lastIdx d) hlt_last))

/-! ### 1. Proposition 1 Remarks (i)–(iv) -/

section PropOneRemarks

/-- Energy-shift invariance of `upperTransitionMatrix` (Proposition 1, Remark (i)). -/
theorem upperTransitionMatrix_add_const {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (α β : ℝ) :
    upperTransitionMatrix (fun j ↦ ε j + α) β = upperTransitionMatrix ε β := by
  ext j j'; simp only [upperTransitionMatrix_entry_eq_shift]; congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d
    · rw [dite_eq_left h, dite_eq_left h, show (ε s + α) - (ε j' + α) = ε s - ε j' by ring,
        show (ε ⟨s.1 + 1, h.2⟩ + α) - (ε j' + α) = ε ⟨s.1 + 1, h.2⟩ - ε j' by ring]
    · rw [dite_eq_right h, dite_eq_right h]
  · rw [show (ε (lastIdx d) + α) - (ε j' + α) = ε (lastIdx d) - ε j' by ring]

/-- Entire complex analytic extension of `upperTransitionMatrix` to `z ∈ ℂ` (Proposition 1,
Remark (ii)). -/
def upperTransitionMatrixℂ {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (z : ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun j j' ↦ Complex.exp (z * (ε j' : ℂ)) *
    ((∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then ((s.1 + 1 : ℂ)⁻¹) *
        (Complex.exp (-z * (ε s : ℂ)) - Complex.exp (-z * (ε ⟨s.1 + 1, h.2⟩ : ℂ))) else 0) +
    ((d : ℂ)⁻¹) * Complex.exp (-z * (ε (lastIdx d) : ℂ)))

/-- Definitional expansion of `upperTransitionMatrixℂ`. -/
theorem upperTransitionMatrixℂ_def {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (z : ℂ) :
    upperTransitionMatrixℂ ε z = Matrix.of fun j j' ↦ Complex.exp (z * (ε j' : ℂ)) *
      ((∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then ((s.1 + 1 : ℂ)⁻¹) *
          (Complex.exp (-z * (ε s : ℂ)) - Complex.exp (-z * (ε ⟨s.1 + 1, h.2⟩ : ℂ))) else 0) +
      ((d : ℂ)⁻¹) * Complex.exp (-z * (ε (lastIdx d) : ℂ))) := by rfl

/-- Entrywise evaluation of `upperTransitionMatrixℂ`. -/
@[simp, grind =]
theorem upperTransitionMatrixℂ_apply {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (z : ℂ) (j j' : Fin d) :
    upperTransitionMatrixℂ ε z j j' = Complex.exp (z * (ε j' : ℂ)) *
      ((∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then ((s.1 + 1 : ℂ)⁻¹) *
          (Complex.exp (-z * (ε s : ℂ)) - Complex.exp (-z * (ε ⟨s.1 + 1, h.2⟩ : ℂ))) else 0) +
      ((d : ℂ)⁻¹) * Complex.exp (-z * (ε (lastIdx d) : ℂ))) := by rfl

/-- Restriction of `upperTransitionMatrixℂ` to `ℝ` agrees with `upperTransitionMatrix`. -/
@[grind =]
theorem upperTransitionMatrixℂ_ofReal {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (β : ℝ) (j j' : Fin d) :
    upperTransitionMatrixℂ ε (β : ℂ) j j' = (upperTransitionMatrix ε β j j' : ℂ) := by
  rw [upperTransitionMatrixℂ_apply, upperTransitionMatrix_apply]
  have he : ∀ x : ℝ, Complex.exp ((β : ℂ) * (x : ℂ)) = (Real.exp (β * x) : ℂ) := fun x ↦ by
    rw [← Complex.ofReal_mul, Complex.ofReal_exp]
  have he' : ∀ x : ℝ, Complex.exp (-(β : ℂ) * (x : ℂ)) = (Real.exp (-β * x) : ℂ) := fun x ↦ by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_exp]
  rw [he (ε j'), he' (ε (lastIdx d)), Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
  congr 2; refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d
  · rw [dite_eq_left h, dite_eq_left h, he' (ε s), he' (ε ⟨s.1 + 1, h.2⟩)]; push_cast; rfl
  · rw [dite_eq_right h, dite_eq_right h, Complex.ofReal_zero]

/-- Entire complex analyticity of each entry `z ↦ upperTransitionMatrixℂ ε z j j'` on `ℂ`
(Proposition 1, Remark (ii)). -/
theorem analyticOnNhd_upperTransitionMatrixℂ {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (j j' : Fin d) :
    AnalyticOnNhd ℂ (fun z ↦ upperTransitionMatrixℂ ε z j j') Set.univ := by
  rw [show (fun z ↦ upperTransitionMatrixℂ ε z j j') = fun z ↦ Complex.exp (z * (ε j' : ℂ)) *
      ((∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then ((s.1 + 1 : ℂ)⁻¹) *
          (Complex.exp (-z * (ε s : ℂ)) - Complex.exp (-z * (ε ⟨s.1 + 1, h.2⟩ : ℂ))) else 0) +
      ((d : ℂ)⁻¹) * Complex.exp (-z * (ε (lastIdx d) : ℂ))) from
    funext fun z ↦ upperTransitionMatrixℂ_apply ε z j j']
  refine (analyticOnNhd_id.mul analyticOnNhd_const).cexp.mul
    ((Finset.analyticOnNhd_fun_sum Finset.univ fun s _ ↦ ?_).add
      (analyticOnNhd_const.mul (analyticOnNhd_id.neg.mul analyticOnNhd_const).cexp))
  by_cases h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d
  · simp_rw [dite_eq_left h]
    exact analyticOnNhd_const.mul ((analyticOnNhd_id.neg.mul analyticOnNhd_const).cexp.sub
      (analyticOnNhd_id.neg.mul analyticOnNhd_const).cexp)
  · simp_rw [dite_eq_right h]; exact analyticOnNhd_const

/-- Action at `β = 0`: `upperTransitionMatrix ε 0 *ᵥ p` is the uniform distribution `fun _ ↦ d⁻¹`
for any normalized vector `∑ j, p j = 1` (Proposition 1, Remark (iii)). -/
theorem upperTransitionMatrix_zero_mulVec_of_sum_eq_one {d : ℕ} [NeZero d] (ε : Fin d → ℝ)
    {p : Fin d → ℝ} (hp : ∑ j : Fin d, p j = 1) :
    upperTransitionMatrix ε 0 *ᵥ p = fun _ ↦ (d : ℝ)⁻¹ := by
  ext j
  simp only [Matrix.mulVec, dotProduct, upperTransitionMatrix_zero, ← Finset.mul_sum, hp, mul_one]

/-- Characteristic polynomial of `upperTransitionMatrix ε 0` over `ℝ` equals `X^(d - 1) * (X - 1)`
(Proposition 1, Remark (iii)). -/
theorem charpoly_upperTransitionMatrix_zero {d : ℕ} [NeZero d] (ε : Fin d → ℝ) :
    (upperTransitionMatrix ε 0).charpoly = Polynomial.X ^ (d - 1) * (Polynomial.X - 1) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.pos d).ne'
  let P : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j ↦ if j = 0 then 1 else if i = j then 1 else if i = 0 then -1 else 0
  let Q : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (d : ℝ)⁻¹ else (if j = i then 1 else 0) - (d : ℝ)⁻¹
  have hsumP : ∀ j : Fin d, j ≠ 0 → ∑ m : Fin d, P m j = 0 := fun j hj ↦ by
    have h1 : ∀ m : Fin d, P m j = (if m = j then (1 : ℝ) else 0) - (if m = 0 then 1 else 0) :=
      fun m ↦ by simp only [P, Matrix.of_apply, ite_eq_right hj]; split_ifs <;> simp_all
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left trivial,
      sub_self]
  have hQP : Q * P = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : i = 0
    · subst hi
      simp_rw [show ∀ m, Q 0 m = (d : ℝ)⁻¹ from fun _ ↦ by simp [Q], ← Finset.mul_sum]
      by_cases hj : j = 0
      · subst hj; simp [P, hd_ne]
      · rw [ite_eq_right (Ne.symm hj), hsumP j hj, mul_zero]
    · simp_rw [show ∀ m, Q i m = (if m = i then 1 else 0) - (d : ℝ)⁻¹ from fun m ↦ by
          simp [Q, hi], sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left trivial, ← Finset.mul_sum]
      by_cases hj : j = 0
      · subst hj; simp [P, hi, hd_ne]
      · rw [hsumP j hj, mul_zero, sub_zero]
        by_cases hij : i = j <;> simp [P, hi, hj, hij]
  have hP_det : P.det ≠ 0 := fun h0 ↦ by
    have h1 := congrArg Matrix.det hQP
    rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h1; exact zero_ne_one h1
  let D₀ : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun j : Fin d ↦ if j = 0 then 1 else 0
  have hsim : upperTransitionMatrix ε 0 * P = P * D₀ := by
    ext i j; rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simp only [upperTransitionMatrix_zero, ← Finset.mul_sum]
    by_cases hj : j = 0
    · subst hj; simp [P, hd_ne]
    · rw [ite_eq_right hj, mul_zero, hsumP j hj, mul_zero]
  rw [Matrix.charpoly_eq_of_mul_eq_mul hP_det hsim, Matrix.charpoly_diagonal,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin d))]
  have hrest : (∏ j ∈ Finset.univ.erase (0 : Fin d),
      (Polynomial.X - Polynomial.C (if j = 0 then (1 : ℝ) else 0))) = Polynomial.X ^ (d - 1) := by
    have hprod : (∏ j ∈ Finset.univ.erase (0 : Fin d),
        (Polynomial.X - Polynomial.C (if j = 0 then (1 : ℝ) else 0))) =
        ∏ _ ∈ Finset.univ.erase (0 : Fin d), (Polynomial.X : ℝ[X]) := Finset.prod_congr rfl
      fun j hj ↦ by rw [ite_eq_right (Finset.mem_erase.mp hj).1, map_zero, sub_zero]
    rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin d)),
      Finset.card_fin]
  rw [show (Polynomial.X - Polynomial.C (if (0 : Fin d) = 0 then (1 : ℝ) else 0)) =
    Polynomial.X - 1 by simp, hrest, mul_comm]

/-- Characteristic polynomial of `(upperTransitionMatrix ε 0).map Complex.ofReal` equals
`X^(d - 1) * (X - 1)` (Proposition 1, Remark (iii)). -/
theorem charpoly_map_upperTransitionMatrix_zero {d : ℕ} [NeZero d] (ε : Fin d → ℝ) :
    ((upperTransitionMatrix ε 0).map Complex.ofReal).charpoly =
      Polynomial.X ^ (d - 1) * (Polynomial.X - 1) := by
  have hmap : (upperTransitionMatrix ε 0).map Complex.ofReal =
      (upperTransitionMatrix ε 0).map (algebraMap ℝ ℂ) := rfl
  rw [hmap, Matrix.charpoly_map, charpoly_upperTransitionMatrix_zero]; simp

/-- Upper-triangular infinite-`β` limit matrix `G⁺(∞)` with entries
`1_{j ≤ j'} / (j' + 1)`. -/
def upperTransitionMatrixInfty (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j j' ↦ if j ≤ j' then (j'.1 + 1 : ℝ)⁻¹ else 0

/-- Definitional expansion of `upperTransitionMatrixInfty`. -/
theorem upperTransitionMatrixInfty_def (d : ℕ) :
    upperTransitionMatrixInfty d = Matrix.of fun j j' ↦ if j ≤ j' then (j'.1 + 1 : ℝ)⁻¹ else 0 :=
  by rfl

/-- Entrywise evaluation of `upperTransitionMatrixInfty`. -/
@[simp, grind =]
theorem upperTransitionMatrixInfty_apply (d : ℕ) (j j' : Fin d) :
    upperTransitionMatrixInfty d j j' = if j ≤ j' then (j'.1 + 1 : ℝ)⁻¹ else 0 := by rfl

/-- Infinite-`β` convergence `G⁺(β) → G⁺(∞)` (`\label{ginfini}`, Proposition 1, Remark (iii)). -/
theorem tendsto_upperTransitionMatrix_atTop {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} (hε : StrictMono ε) :
    Tendsto (upperTransitionMatrix ε) atTop (𝓝 (upperTransitionMatrixInfty d)) :=
  tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun j' ↦
    tendsto_upperTransitionMatrix_entry_atTop hε j j'

/-- Upper-triangularity of `upperTransitionMatrixInfty d`. -/
theorem isUpperTriangular_upperTransitionMatrixInfty (d : ℕ) :
    (upperTransitionMatrixInfty d).IsUpperTriangular := fun i j hij ↦ by
  dsimp at hij; rw [upperTransitionMatrixInfty_apply, ite_eq_right (not_le.mpr hij)]

/-- Characteristic polynomial of `(upperTransitionMatrixInfty d).map Complex.ofReal`. -/
theorem charpoly_map_upperTransitionMatrixInfty (d : ℕ) :
    ((upperTransitionMatrixInfty d).map Complex.ofReal).charpoly =
      ∏ j : Fin d, (Polynomial.X - Polynomial.C ((j.1 + 1 : ℝ)⁻¹ : ℂ)) := by
  have hmap : (upperTransitionMatrixInfty d).map Complex.ofReal =
      (upperTransitionMatrixInfty d).map (algebraMap ℝ ℂ) := rfl
  rw [hmap, Matrix.charpoly_map,
    Matrix.charpoly_of_isUpperTriangular _ (isUpperTriangular_upperTransitionMatrixInfty d),
    Polynomial.map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by simp [upperTransitionMatrixInfty_apply]

/-- Ground-state invariance `G⁺(∞) *ᵥ e₀ = e₀`. -/
theorem upperTransitionMatrixInfty_mulVec_eigenstateDensity_zero {d : ℕ} [NeZero d] :
    upperTransitionMatrixInfty d *ᵥ population (eigenstateDensity 0) =
      population (eigenstateDensity 0) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, upperTransitionMatrixInfty_apply,
    population_eigenstateDensity]
  rw [Finset.sum_eq_single 0]
  · by_cases hj : j = 0
    · subst hj; simp
    · simp [hj, (show ¬(j ≤ 0) from fun h ↦ hj (le_antisymm h (Fin.zero_le j)))]
  · intro j' _ hj'; simp [hj']
  · intro h0; exact (h0 (Finset.mem_univ 0)).elim

/-- Negative entries of `upperTransitionMatrix ε β` for sufficiently negative `β < 0` when
`(max j j').1 + 1 < d` (Proposition 1, Remark (iv)). -/
theorem eventually_upperTransitionMatrix_atBot_neg {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} (hε : StrictMono ε) {j j' : Fin d} (hmax : (max j j').1 + 1 < d) :
    ∀ᶠ β : ℝ in atBot, upperTransitionMatrix ε β j j' < 0 := by
  have hmax_v : max j.1 j'.1 + 1 < d := by simpa [Fin.val_max] using hmax
  let l : Fin d := lastIdx d; let s₀ : Fin d := ⟨d - 2, by omega⟩
  have hd2 : 2 ≤ d := by omega
  have hmax_s₀ : (max j j').1 ≤ s₀.1 := by rw [Fin.val_max]; dsimp [s₀]; omega
  have hs₀_lt : s₀.1 + 1 < d := by dsimp [s₀]; omega
  let C : ℝ → ℝ := fun β ↦
    (∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then (s.1 + 1 : ℝ)⁻¹ *
      (Real.exp (-β * (ε s - ε l)) - Real.exp (-β * (ε ⟨s.1 + 1, h.2⟩ - ε l))) else 0) +
    (d : ℝ)⁻¹
  have hfac : ∀ β : ℝ, upperTransitionMatrix ε β j j' =
      Real.exp (β * ε j') * Real.exp (-β * ε l) * C β := fun β ↦ by
    rw [upperTransitionMatrix_apply]
    have hmul : Real.exp (-β * ε l) * C β =
        (∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
          (s.1 + 1 : ℝ)⁻¹ * (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩)) else 0) +
        (d : ℝ)⁻¹ * Real.exp (-β * ε l) := by
      have hexp : ∀ x : ℝ, Real.exp (-β * ε l) * Real.exp (-β * (x - ε l)) = Real.exp (-β * x) :=
        fun x ↦ by rw [← Real.exp_add]; congr 1; ring
      rw [mul_add, Finset.mul_sum]; congr 1
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d
        · rw [dite_eq_left h, dite_eq_left h, mul_left_comm, mul_sub, hexp, hexp]
        · rw [dite_eq_right h, dite_eq_right h, mul_zero]
      · ring
    rw [← hmul, mul_assoc]
  have hexp0 : ∀ u : Fin d, u < l →
      Tendsto (fun β : ℝ ↦ Real.exp (-β * (ε u - ε l))) atBot (𝓝 0) := fun u hu ↦
    Real.tendsto_exp_atBot.comp (by
      simpa using Tendsto.atTop_mul_const_of_neg (sub_neg.mpr (hε hu)) tendsto_neg_atBot_atTop)
  have hlim_sum : Tendsto (fun β ↦ ∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
      (s.1 + 1 : ℝ)⁻¹ *
        (Real.exp (-β * (ε s - ε l)) - Real.exp (-β * (ε ⟨s.1 + 1, h.2⟩ - ε l))) else 0)
      atBot (𝓝 (∑ s : Fin d, if s = s₀ then -((d : ℝ) - 1)⁻¹ else 0)) :=
    tendsto_finset_sum_nhds' Finset.univ fun s _ ↦ by
      by_cases h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d
      · simp_rw [dite_eq_left h]
        have hsl : s < l := Fin.lt_def.mpr (by simp only [l, val_lastIdx]; omega)
        by_cases hs : s = s₀
        · subst hs
          have hsucc : (⟨s₀.1 + 1, h.2⟩ : Fin d) = l :=
            Fin.ext (by simp only [s₀, l, val_lastIdx]; omega)
          have hscast : (s₀.1 : ℝ) + 1 = (d : ℝ) - 1 := by
            simp only [s₀, Nat.cast_sub hd2, Nat.cast_ofNat]; ring
          rw [ite_eq_left rfl, hsucc, hscast]
          simp only [sub_self, mul_zero, Real.exp_zero]
          simpa [zero_sub, mul_neg, mul_one] using
            (tendsto_const_nhds (x := ((d : ℝ) - 1)⁻¹)).mul
              ((hexp0 s₀ hsl).sub (tendsto_const_nhds (x := (1 : ℝ))))
        · rw [ite_eq_right hs]
          have hsucc_lt : ⟨s.1 + 1, h.2⟩ < l := Fin.lt_def.mpr (by
            have : s.1 ≠ d - 2 := fun h1 ↦ hs (Fin.ext h1); simp only [l, val_lastIdx]; omega)
          simpa using (tendsto_const_nhds (x := (s.1 + 1 : ℝ)⁻¹)).mul
            ((hexp0 s hsl).sub (hexp0 _ hsucc_lt))
      · simp_rw [dite_eq_right h]
        rw [ite_eq_right fun h1 ↦ by subst h1; exact h ⟨hmax_s₀, hs₀_lt⟩]; exact tendsto_const_nhds
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hlim_sum
  have hneg_lim : -(d - 1 : ℝ)⁻¹ + (d : ℝ)⁻¹ < 0 := by
    have h2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd2
    linarith [inv_strictAnti₀ (by linarith : (0 : ℝ) < (d : ℝ) - 1) (by linarith : (d : ℝ) - 1 < d)]
  exact ((hlim_sum.add tendsto_const_nhds).eventually (gt_mem_nhds hneg_lim)).mono fun β hC ↦ by
    rw [hfac β]; exact mul_neg_of_pos_of_neg (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hC

/-- For fixed `β < 0` and `(max j j').1 + 1 < d`, replacing the top energy `ε (lastIdx d)` by
sufficiently large `E` makes `upperTransitionMatrix (Function.update ε (lastIdx d) E) β j j' < 0`
(Proposition 1, Remark (iv)). -/
theorem eventually_upperTransitionMatrix_update_lastIdx_neg {d : ℕ} [NeZero d]
    (ε : Fin d → ℝ) {β : ℝ} (hβ : β < 0) {j j' : Fin d} (hmax : (max j j').1 + 1 < d) :
    ∀ᶠ E : ℝ in atTop,
      upperTransitionMatrix (Function.update ε (lastIdx d) E) β j j' < 0 := by
  have hmax_v : max j.1 j'.1 + 1 < d := by simpa [Fin.val_max] using hmax
  let l : Fin d := lastIdx d; let s₀ : Fin d := ⟨d - 2, by omega⟩
  have hd2 : 2 ≤ d := by omega
  have hj'_ne : j' ≠ l := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [l, val_lastIdx] at hv; omega
  have hmax_s₀ : (max j j').1 ≤ s₀.1 := by rw [Fin.val_max]; dsimp [s₀]; omega
  have hs₀_lt : s₀.1 + 1 < d := by dsimp [s₀]; omega
  let A : ℝ :=
    (∑ s ∈ Finset.univ.erase s₀, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
      (s.1 + 1 : ℝ)⁻¹ * (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩)) else 0) +
    ((d - 1 : ℝ)⁻¹) * Real.exp (-β * ε s₀)
  have heq : ∀ E : ℝ, upperTransitionMatrix (Function.update ε l E) β j j' =
      Real.exp (β * ε j') * (A + ((d : ℝ)⁻¹ - (d - 1 : ℝ)⁻¹) * Real.exp (-β * E)) := fun E ↦ by
    rw [upperTransitionMatrix_apply, Function.update_of_ne hj'_ne, Function.update_self]; congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀)]
    have hs₀_ne : s₀ ≠ l := fun h ↦ by
      have hv := congrArg Fin.val h; simp only [s₀, l, val_lastIdx] at hv; omega
    have hsucc : (⟨s₀.1 + 1, hs₀_lt⟩ : Fin d) = l :=
      Fin.ext (by simp only [s₀, l, val_lastIdx]; omega)
    have hscast : (s₀.1 : ℝ) + 1 = (d : ℝ) - 1 := by
      simp only [s₀, Nat.cast_sub hd2, Nat.cast_ofNat]; ring
    have hs₀_term : (if h : (max j j').1 ≤ s₀.1 ∧ s₀.1 + 1 < d then
        (s₀.1 + 1 : ℝ)⁻¹ * (Real.exp (-β * Function.update ε l E s₀) -
          Real.exp (-β * Function.update ε l E ⟨s₀.1 + 1, h.2⟩)) else 0) =
        ((d - 1 : ℝ)⁻¹) * (Real.exp (-β * ε s₀) - Real.exp (-β * E)) := by
      rw [dite_eq_left ⟨hmax_s₀, hs₀_lt⟩, Function.update_of_ne hs₀_ne, hsucc,
        Function.update_self, hscast]
    have herase : (∑ s ∈ Finset.univ.erase s₀, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
        (s.1 + 1 : ℝ)⁻¹ * (Real.exp (-β * Function.update ε l E s) -
          Real.exp (-β * Function.update ε l E ⟨s.1 + 1, h.2⟩)) else 0) =
        ∑ s ∈ Finset.univ.erase s₀, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
          (s.1 + 1 : ℝ)⁻¹ * (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩)) else 0 := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      by_cases h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d
      · have hsne : s ≠ l := fun h1 ↦ by
          have hv := congrArg Fin.val h1; simp only [l, val_lastIdx] at hv; omega
        have hsucc_ne : (⟨s.1 + 1, h.2⟩ : Fin d) ≠ l := fun h1 ↦ by
          have hv := congrArg Fin.val h1
          have hval : s.1 ≠ d - 2 := fun h2 ↦ (Finset.mem_erase.mp hs).1 (Fin.ext h2)
          simp only [l, val_lastIdx] at hv; omega
        rw [dite_eq_left h, dite_eq_left h, Function.update_of_ne hsne,
          Function.update_of_ne hsucc_ne]
      · rw [dite_eq_right h, dite_eq_right h]
    rw [hs₀_term, herase]; dsimp only [A]; ring
  have hcoeff : (d : ℝ)⁻¹ - (d - 1 : ℝ)⁻¹ < 0 := by
    have h2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd2
    linarith [inv_strictAnti₀ (by linarith : (0 : ℝ) < (d : ℝ) - 1) (by linarith : (d : ℝ) - 1 < d)]
  have hexp_top : Tendsto (fun E : ℝ ↦ Real.exp (-β * E)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (neg_pos.mpr hβ) tendsto_id)
  have hbot : Tendsto (fun E : ℝ ↦ upperTransitionMatrix (Function.update ε l E) β j j')
      atTop atBot := by
    simp_rw [heq]
    exact Tendsto.const_mul_atBot (Real.exp_pos _)
      (tendsto_const_nhds.add_atBot (Tendsto.const_mul_atTop_of_neg hcoeff hexp_top))
  exact hbot.eventually (eventually_lt_atBot 0)

/-- Specialization of `eventually_upperTransitionMatrix_update_lastIdx_neg` to the penultimate
initial column `j' = ⟨d - 2, _⟩` (Proposition 1, Remark (iv)). -/
theorem eventually_upperTransitionMatrix_update_lastIdx_penultimate_neg {d : ℕ} [NeZero d]
    (hd : 2 ≤ d) (ε : Fin d → ℝ) {β : ℝ} (hβ : β < 0) {j : Fin d} (hj : j.1 + 1 < d) :
    ∀ᶠ E : ℝ in atTop,
      upperTransitionMatrix (Function.update ε (lastIdx d) E) β j ⟨d - 2, by omega⟩ < 0 :=
  eventually_upperTransitionMatrix_update_lastIdx_neg ε hβ
    (j := j) (j' := ⟨d - 2, by omega⟩) (by simp only [Fin.val_max]; omega)

end PropOneRemarks

/-! ### 2. Appendix A.2: Lemma for `G⁻(β)` -/

section AppendixA2

/-- Negated-reversal matrix relation `G⁻(β, ε)_{j j'} = G⁺(-β, -rev(ε))_{d-1-j, d-1-j'}`. -/
theorem lowerTransitionMatrix_eq_upperTransitionMatrix_revNeg {d : ℕ} [NeZero d]
    (ε : Fin d → ℝ) (β : ℝ) (j j' : Fin d) :
    lowerTransitionMatrix ε β j j' =
      upperTransitionMatrix (revNeg ε) (-β) (Fin.rev j) (Fin.rev j') := by
  rw [lowerTransitionMatrix_eq_upperTransitionMatrix_revVec, upperTransitionMatrix_apply,
    upperTransitionMatrix_apply]
  have hneg : ∀ s : Fin d, -(-β) * revNeg ε s = -β * revVec ε s := fun s ↦ by
    simp [revNeg_apply, revVec_apply]
  have hneg' : (-β) * revNeg ε (Fin.rev j') = β * revVec ε (Fin.rev j') := by
    simp [revNeg_apply, revVec_apply]
  rw [← hneg', ← hneg (lastIdx d)]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : (max (Fin.rev j) (Fin.rev j')).1 ≤ s.1 ∧ s.1 + 1 < d
  · rw [dite_eq_left h, dite_eq_left h, hneg s, hneg ⟨s.1 + 1, h.2⟩]
  · rw [dite_eq_right h, dite_eq_right h]

/-- Sharp lower bound on entries of `G⁻(β)` for strictly increasing `ε` and `β < 0`: `exp(|β|
(ε₀ - ε_{j'})) / d ≤ G⁻(β)_{j j'}` with `<` iff `0 < min j j'`. -/
theorem lowerTransitionMatrix_sharp_lower_bound {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} (hε : StrictMono ε) {β : ℝ} (hβ : β < 0) (j j' : Fin d) :
    Real.exp (|β| * (ε 0 - ε j')) / (d : ℝ) ≤ lowerTransitionMatrix ε β j j' ∧
      (Real.exp (|β| * (ε 0 - ε j')) / (d : ℝ) < lowerTransitionMatrix ε β j j' ↔
        0 < (min j j').1) := by
  rw [lowerTransitionMatrix_apply, mul_add]
  have hbdry : Real.exp (β * ε j') * ((d : ℝ)⁻¹ * Real.exp (-β * ε 0)) =
      Real.exp (|β| * (ε 0 - ε j')) / (d : ℝ) := by
    calc Real.exp (β * ε j') * ((d : ℝ)⁻¹ * Real.exp (-β * ε 0))
      _ = (Real.exp (β * ε j') * Real.exp (-β * ε 0)) / (d : ℝ) := by ring
      _ = Real.exp (|β| * (ε 0 - ε j')) / (d : ℝ) := by
        rw [← Real.exp_add, abs_of_neg hβ]; congr 2; ring
  have hsum_eq : Real.exp (β * ε j') * (-(∑ s : Fin d, if h : s.1 < (min j j').1 then
      (d - 1 - s.1 : ℝ)⁻¹ * (Real.exp (-β * ε s) -
        Real.exp (-β * ε ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩))
      else 0)) =
      Real.exp (β * ε j') * ∑ s : Fin d, if h : s.1 < (min j j').1 then
        (d - 1 - s.1 : ℝ)⁻¹ *
          (Real.exp (-β * ε ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩) -
            Real.exp (-β * ε s)) else 0 := by
    congr 1; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : s.1 < (min j j').1
    · rw [dite_eq_left h, dite_eq_left h]; ring
    · rw [dite_eq_right h, dite_eq_right h, neg_zero]
  have hterm_pos : ∀ (s : Fin d) (h : s.1 < (min j j').1),
      0 < (d - 1 - s.1 : ℝ)⁻¹ *
        (Real.exp (-β * ε ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩) -
          Real.exp (-β * ε s)) := fun s h ↦ by
    have hm := (min j j').isLt
    have hs_den : (0 : ℝ) < (d : ℝ) - 1 - (s.1 : ℝ) := by
      have hle : (s.1 : ℝ) + 1 < d := by exact_mod_cast (by omega : s.1 + 1 < d)
      linarith
    have hexp : Real.exp (-β * ε s) <
        Real.exp (-β * ε ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) hm⟩) := by
      rw [Real.exp_lt_exp]
      nlinarith [hε (show s < ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) hm⟩
        from Fin.lt_def.mpr (Nat.lt_succ_self s.1))]
    exact mul_pos (inv_pos.mpr hs_den) (sub_pos.mpr hexp)
  have hsum_nn : 0 ≤ ∑ s : Fin d, if h : s.1 < (min j j').1 then
      (d - 1 - s.1 : ℝ)⁻¹ *
        (Real.exp (-β * ε ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩) -
          Real.exp (-β * ε s)) else 0 := Finset.sum_nonneg fun s _ ↦ by
    by_cases h : s.1 < (min j j').1
    · rw [dite_eq_left h]; exact (hterm_pos s h).le
    · rw [dite_eq_right h]
  rw [hbdry, hsum_eq]
  refine ⟨le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le hsum_nn), ?_⟩
  rw [lt_add_iff_pos_left, mul_pos_iff_of_pos_left (Real.exp_pos _)]
  constructor
  · intro hpos; by_contra h0
    have hm0 : (min j j').1 = 0 := Nat.eq_zero_of_not_pos h0
    have hzero : (∑ s : Fin d, if h : s.1 < (min j j').1 then (d - 1 - s.1 : ℝ)⁻¹ *
        (Real.exp (-β * ε ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩) -
          Real.exp (-β * ε s)) else 0) = 0 := Finset.sum_eq_zero fun s _ ↦ dite_eq_right (by omega)
    linarith
  · intro hm_pos; let z₀ : Fin d := ⟨0, NeZero.pos d⟩
    refine Finset.sum_pos' (fun s _ ↦ ?_) ⟨z₀, Finset.mem_univ z₀, ?_⟩
    · by_cases h : s.1 < (min j j').1
      · rw [dite_eq_left h]; exact (hterm_pos s h).le
      · rw [dite_eq_right h]
    · have hz : z₀.1 < (min j j').1 := hm_pos
      rw [dite_eq_left hz]; exact hterm_pos z₀ hz

/-- Strict positivity of all entries of `lowerTransitionMatrix ε β` for strictly increasing `ε`
and `β < 0`. -/
theorem lowerTransitionMatrix_pos {d : ℕ} [NeZero d] {ε : Fin d → ℝ} (hε : StrictMono ε)
    {β : ℝ} (hβ : β < 0) (j j' : Fin d) : 0 < lowerTransitionMatrix ε β j j' :=
  lt_of_lt_of_le (div_pos (Real.exp_pos _) (Nat.cast_pos.mpr (NeZero.pos d)))
    (lowerTransitionMatrix_sharp_lower_bound hε hβ j j').1

/-- Primitivity of `lowerTransitionMatrix ε β` for strictly increasing `ε` and `β < 0`. -/
theorem isPrimitive_lowerTransitionMatrix {d : ℕ} [NeZero d] {ε : Fin d → ℝ} (hε : StrictMono ε)
    {β : ℝ} (hβ : β < 0) : (lowerTransitionMatrix ε β).IsPrimitive :=
  ⟨fun i j ↦ (lowerTransitionMatrix_pos hε hβ i j).le, 1, zero_lt_one,
    fun i j ↦ by simpa [pow_one] using lowerTransitionMatrix_pos hε hβ i j⟩

/-- Stationary Gibbs distribution: `G⁻(β) *ᵥ p_Gibbs = p_Gibbs`. -/
theorem lowerTransitionMatrix_mulVec_systemGibbs {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (β : ℝ) :
    lowerTransitionMatrix ε β *ᵥ population (systemGibbs ε β) = population (systemGibbs ε β) := by
  have hgibbs_rev : ∀ j' : Fin d,
      population (systemGibbs ε β) j' =
        population (systemGibbs (revNeg ε) (-β)) (Fin.rev j') := fun j' ↦ by
    simp only [population_systemGibbs, revNeg_apply, Fin.rev_rev]
    congr 1
    · congr 1; ring
    · exact (Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ by
        simp only [Fin.revPerm_apply]; congr 1; ring).symm
  ext j
  simp only [Matrix.mulVec, dotProduct, lowerTransitionMatrix_eq_upperTransitionMatrix_revNeg]
  have hsum := Fintype.sum_equiv Fin.revPerm
    (fun j' ↦ upperTransitionMatrix (revNeg ε) (-β) (Fin.rev j) (Fin.rev j') *
      population (systemGibbs ε β) j')
    (fun j' ↦ upperTransitionMatrix (revNeg ε) (-β) (Fin.rev j) j' *
      population (systemGibbs (revNeg ε) (-β)) j')
    fun j' ↦ by simp only [Fin.revPerm_apply, hgibbs_rev j']
  rw [hsum]
  have hmul := congrFun (upperTransitionMatrix_mulVec_systemGibbs (revNeg ε) (-β)) (Fin.rev j)
  simp only [Matrix.mulVec, dotProduct] at hmul
  rw [hmul, ← hgibbs_rev j]

private lemma charpoly_map_lowerTransitionMatrix_eq {d : ℕ} [NeZero d]
    (ε : Fin d → ℝ) (β : ℝ) :
    ((lowerTransitionMatrix ε β).map Complex.ofReal).charpoly =
      ((upperTransitionMatrix (revNeg ε) (-β)).map Complex.ofReal).charpoly := by
  have hreindex : (lowerTransitionMatrix ε β).map Complex.ofReal =
      Matrix.reindex Fin.revPerm Fin.revPerm
        ((upperTransitionMatrix (revNeg ε) (-β)).map Complex.ofReal) := by
    ext j j'
    simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Fin.revPerm_symm,
      Fin.revPerm_apply, lowerTransitionMatrix_eq_upperTransitionMatrix_revNeg]
  rw [hreindex, Matrix.charpoly_reindex]

/-- Algebraic simplicity (`rootMultiplicity 1 = 1`) of the Perron-Frobenius eigenvalue `1` of
`lowerTransitionMatrix ε β` for strictly increasing `ε` and `β < 0`. -/
theorem rootMultiplicity_one_lowerTransitionMatrix {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} (hε : StrictMono ε) {β : ℝ} (hβ : β < 0) :
    ((lowerTransitionMatrix ε β).map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 := by
  rw [charpoly_map_lowerTransitionMatrix_eq]
  exact rootMultiplicity_one_upperTransitionMatrix (strictMono_revNeg hε) (neg_pos.mpr hβ)

/-- Reality, strict positivity, and spectral bound `σ(G⁻(β)) ⊆ (0, 1]` for strictly increasing `ε`
and `β < 0`. -/
theorem mem_Ioc_zero_one_of_mem_spectrum_lowerTransitionMatrix {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} (hε : StrictMono ε) {β : ℝ} (hβ : β < 0) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((lowerTransitionMatrix ε β).map Complex.ofReal)) :
    μ.im = 0 ∧ 0 < μ.re ∧ μ.re ≤ 1 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_map_lowerTransitionMatrix_eq,
    ← Matrix.mem_spectrum_iff_isRoot_charpoly] at hμ
  exact mem_Ioc_zero_one_of_mem_spectrum_upperTransitionMatrix (strictMono_revNeg hε)
    (neg_pos.mpr hβ) hμ

end AppendixA2

end Papers.arxiv_2606_31969

end
