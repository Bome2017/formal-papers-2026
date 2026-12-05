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

public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import Papers.arxiv_2606_31969.TheoremOne

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Spectral Properties of `G⁺(β)` (Proposition 1)

Formalization of Proposition 1 from Joye and
Merkli, *The contact temperature of arbitrary quantum states* (`arXiv:2606.31969v1`), including the
detailed-balance congruence factorization `Γ(β) = T P(β) Tᵀ`, positive definiteness of `Γ(β)`,
strict positivity and algebraic simplicity of eigenvalue `1`, and propagation to
`thermometerStochasticMatrix`; see `Papers.arxiv-2606.31969.TransitionAsymptotics` for Remarks
(i)–(iv) and the Appendix A.2 `G⁻(β)` lemma.

## Main declarations

- **Proposition 1**: `upperTransitionMatrix_pos`, `isPrimitive_upperTransitionMatrix`,
  `upperStepSum`, `upperStepSum_pos`, `strictAnti_upperStepSum`, `upperGamma`, `isSymm_upperGamma`,
  `upperTransitionMatrix_eq_upperGamma_mul_diagonal`, `upperTransitionMatrix_mulVec_systemGibbs`,
  `detailed_balance_upperTransitionMatrix`, `upperTriangularT`, `upperDiagP`,
  `upperGamma_eq_mul_transpose`, `posDef_upperGamma`,
  `rootMultiplicity_one_upperTransitionMatrix`,
  `mem_Ioc_zero_one_of_mem_spectrum_upperTransitionMatrix`,
  `norm_lt_one_of_mem_spectrum_upperTransitionMatrix`.
- **Propagation to thermal processes**: `isPrimitive_thermometerStochasticMatrix_of_uniform`,
  `rootMultiplicity_one_thermometerStochasticMatrix_of_uniform`,
  `mem_Ioc_zero_one_of_mem_spectrum_thermometerStochasticMatrix_of_uniform`.

## Source correspondence

Corresponds to Section 4 of `arXiv:2606.31969v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Polynomial Topology
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2606_31969

/-! ### Proposition 1, Detailed Balance, Positivity Factorization, and Propagation -/

section PropositionOne

private lemma population_systemGibbs_pos' {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (β : ℝ) (j : Fin d) :
    0 < population (systemGibbs ε β) j := by
  rw [population_systemGibbs]
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩)

/-- Strict positivity of all entries of `upperTransitionMatrix ε β` for strictly increasing `ε`
and `0 < β` (Proposition 1). -/
theorem upperTransitionMatrix_pos {d : ℕ} [NeZero d] {ε : Fin d → ℝ} (hε : StrictMono ε)
    {β : ℝ} (hβ : 0 < β) (j j' : Fin d) : 0 < upperTransitionMatrix ε β j j' := by
  rw [upperTransitionMatrix_apply]
  refine mul_pos (Real.exp_pos _) (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun s _ ↦ ?_)
    (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))) (Real.exp_pos _)))
  by_cases hs : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d
  · rw [dite_eq_left hs]
    refine mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_))
    nlinarith [hε (show s < ⟨s.1 + 1, hs.2⟩ from Fin.lt_def.mpr (Nat.lt_succ_self s.1))]
  · rw [dite_eq_right hs]

/-- Primitivity of `upperTransitionMatrix ε β` for strictly increasing `ε` and `0 < β`. -/
theorem isPrimitive_upperTransitionMatrix {d : ℕ} [NeZero d] {ε : Fin d → ℝ} (hε : StrictMono ε)
    {β : ℝ} (hβ : 0 < β) : (upperTransitionMatrix ε β).IsPrimitive :=
  ⟨fun i j ↦ (upperTransitionMatrix_pos hε hβ i j).le, 1, zero_lt_one,
    fun i j ↦ by simpa [pow_one] using upperTransitionMatrix_pos hε hβ i j⟩

/-- Tail-sum vector `g j` representing the `(j, j)` factor of
`upperTransitionMatrix`. -/
def upperStepSum {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) (j : Fin d) : ℝ :=
  ∑ s : Fin d, if j.1 ≤ s.1 then (s.1 + 1 : ℝ)⁻¹ *
    (Real.exp (-β * ε s) - if h' : s.1 + 1 < d then Real.exp (-β * ε ⟨s.1 + 1, h'⟩) else 0)
  else 0

/-- Definitional expansion of `upperStepSum`. -/
theorem upperStepSum_def {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) (j : Fin d) :
    upperStepSum ε β j = ∑ s : Fin d, if j.1 ≤ s.1 then (s.1 + 1 : ℝ)⁻¹ *
      (Real.exp (-β * ε s) - if h' : s.1 + 1 < d then Real.exp (-β * ε ⟨s.1 + 1, h'⟩) else 0)
    else 0 := by rfl

/-- Evaluation of `upperStepSum`. -/
@[simp, grind =]
theorem upperStepSum_apply {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) (j : Fin d) :
    upperStepSum ε β j = ∑ s : Fin d, if j.1 ≤ s.1 then (s.1 + 1 : ℝ)⁻¹ *
      (Real.exp (-β * ε s) - if h' : s.1 + 1 < d then Real.exp (-β * ε ⟨s.1 + 1, h'⟩) else 0)
    else 0 := by rfl

private lemma upperStepSum_term_pos {d : ℕ} {ε : Fin d → ℝ} (hε : StrictMono ε)
    {β : ℝ} (hβ : 0 < β) (s : Fin d) :
    0 < (s.1 + 1 : ℝ)⁻¹ *
      (Real.exp (-β * ε s) - if h' : s.1 + 1 < d then Real.exp (-β * ε ⟨s.1 + 1, h'⟩) else 0) := by
  refine mul_pos (by positivity) ?_
  by_cases h' : s.1 + 1 < d
  · rw [dite_eq_left h', sub_pos, Real.exp_lt_exp]
    nlinarith [hε (show s < ⟨s.1 + 1, h'⟩ from Fin.lt_def.mpr (Nat.lt_succ_self s.1))]
  · rw [dite_eq_right h', sub_zero]; exact Real.exp_pos _

/-- Strict positivity of `upperStepSum ε β j` for strictly increasing `ε` and
`0 < β`. -/
theorem upperStepSum_pos {d : ℕ} {ε : Fin d → ℝ} (hε : StrictMono ε) {β : ℝ} (hβ : 0 < β)
    (j : Fin d) : 0 < upperStepSum ε β j := by
  rw [upperStepSum_apply]
  refine Finset.sum_pos' (fun s _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · by_cases h : j.1 ≤ s.1 <;> [rw [ite_eq_left h]; rw [ite_eq_right h]]
    exact (upperStepSum_term_pos hε hβ s).le
  · rw [ite_eq_left le_rfl]; exact upperStepSum_term_pos hε hβ j

/-- Strict monotonicity (decreasing) `g₀ > g₁ > ... > g_{d-1} > 0` of `upperStepSum` for
strictly increasing `ε` and `0 < β`. -/
theorem strictAnti_upperStepSum {d : ℕ} {ε : Fin d → ℝ} (hε : StrictMono ε) {β : ℝ} (hβ : 0 < β) :
    StrictAnti (upperStepSum ε β) := fun j₁ j₂ hj ↦ by
  have hjv : j₁.1 < j₂.1 := hj
  rw [upperStepSum_apply, upperStepSum_apply]
  refine Finset.sum_lt_sum (fun s _ ↦ ?_) ⟨j₁, Finset.mem_univ j₁, ?_⟩
  · by_cases h₂ : j₂.1 ≤ s.1
    · rw [ite_eq_left h₂, ite_eq_left (le_trans hjv.le h₂)]
    · rw [ite_eq_right h₂]
      by_cases h₁ : j₁.1 ≤ s.1
      · rw [ite_eq_left h₁]; exact (upperStepSum_term_pos hε hβ s).le
      · rw [ite_eq_right h₁]
  · rw [ite_eq_right (not_le.mpr hjv), ite_eq_left le_rfl]; exact upperStepSum_term_pos hε hβ j₁

/-- Symmetric kernel matrix `Γ(β)` with `Γ_{j j'} = upperStepSum ε β (max j j')`.
-/
def upperGamma {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j j' ↦ upperStepSum ε β (max j j')

/-- Definitional expansion of `upperGamma`. -/
theorem upperGamma_def {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) :
    upperGamma ε β = Matrix.of fun j j' ↦ upperStepSum ε β (max j j') := by rfl

/-- Entrywise evaluation of `upperGamma`. -/
@[simp, grind =]
theorem upperGamma_apply {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) (j j' : Fin d) :
    upperGamma ε β j j' = upperStepSum ε β (max j j') := by rfl

/-- Real symmetry of `upperGamma`. -/
theorem isSymm_upperGamma {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) : (upperGamma ε β).IsSymm := by
  ext j j'; simp [Matrix.transpose_apply, max_comm]

/-- Factorization `G⁺(β) = Γ(β) D⁻¹`, where
`D = \mathrm{diag}(e^{-\beta \varepsilon})`. -/
theorem upperTransitionMatrix_eq_upperGamma_mul_diagonal {d : ℕ} [NeZero d]
    (ε : Fin d → ℝ) (β : ℝ) :
    upperTransitionMatrix ε β = upperGamma ε β * Matrix.diagonal (fun j ↦ Real.exp (β * ε j)) := by
  ext j j'
  rw [upperTransitionMatrix_apply, Matrix.mul_diagonal, upperGamma_apply, upperStepSum_apply,
    mul_comm]
  congr 1; have hd_pos := NeZero.pos d; let l : Fin d := lastIdx d
  conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)]
  have hl_term : (if (max j j').1 ≤ l.1 then (l.1 + 1 : ℝ)⁻¹ *
      (Real.exp (-β * ε l) - if h' : l.1 + 1 < d then Real.exp (-β * ε ⟨l.1 + 1, h'⟩) else 0)
      else 0) = (d : ℝ)⁻¹ * Real.exp (-β * ε l) := by
    have hle : (max j j').1 ≤ l.1 := by simp only [l, val_lastIdx]; have := (max j j').isLt; omega
    have hnot : ¬(l.1 + 1 < d) := by simp only [l, val_lastIdx]; omega
    have hcast : (l.1 : ℝ) + 1 = (d : ℝ) := by
      simp only [l, val_lastIdx, Nat.cast_sub hd_pos, Nat.cast_one]; ring
    rw [ite_eq_left hle, dite_eq_right hnot, sub_zero, hcast]
  have herase : (∑ s ∈ Finset.univ.erase l, if (max j j').1 ≤ s.1 then (s.1 + 1 : ℝ)⁻¹ *
      (Real.exp (-β * ε s) - if h' : s.1 + 1 < d then Real.exp (-β * ε ⟨s.1 + 1, h'⟩) else 0)
      else 0) = ∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
        (s.1 + 1 : ℝ)⁻¹ * (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩)) else 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l),
      dite_eq_right (fun h : (max j j').1 ≤ l.1 ∧ l.1 + 1 < d ↦ by
        simp only [l, val_lastIdx] at h; omega), zero_add]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 : s.1 + 1 < d := by
      have := s.isLt
      have : s.1 ≠ d - 1 := fun h ↦
        (Finset.mem_erase.mp hs).1 (Fin.ext (h.trans (val_lastIdx d).symm))
      omega
    by_cases hle : (max j j').1 ≤ s.1
    · rw [ite_eq_left hle, dite_eq_left hs1, dite_eq_left ⟨hle, hs1⟩]
    · rw [ite_eq_right hle, dite_eq_right fun h ↦ hle h.1]
  rw [hl_term, herase, add_comm]

/-- Stationary Gibbs distribution: `G⁺(β) *ᵥ p_Gibbs = p_Gibbs` (Proposition 1). -/
theorem upperTransitionMatrix_mulVec_systemGibbs {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (β : ℝ) :
    upperTransitionMatrix ε β *ᵥ population (systemGibbs ε β) = population (systemGibbs ε β) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, upperTransitionMatrix_eq_upperGamma_mul_diagonal,
    Matrix.mul_diagonal, population_systemGibbs]
  have hexp_mul : ∀ x : ℝ, Real.exp (-β * x) * Real.exp (β * x) = 1 := fun x ↦ by
    rw [← Real.exp_add, show -β * x + β * x = 0 by ring, Real.exp_zero]
  have hcol : ∑ j' : Fin d, upperGamma ε β j' j = Real.exp (-β * ε j) := by
    have hsum := sum_col_upperTransitionMatrix ε β j
    simp_rw [upperTransitionMatrix_eq_upperGamma_mul_diagonal, Matrix.mul_diagonal,
      ← Finset.sum_mul] at hsum
    linear_combination congrArg (Real.exp (-β * ε j) * ·) hsum -
      (∑ j' : Fin d, upperGamma ε β j' j) * hexp_mul (ε j)
  have hrow : ∑ j' : Fin d, upperGamma ε β j j' = Real.exp (-β * ε j) :=
    (Finset.sum_congr rfl fun j' _ ↦ (isSymm_upperGamma ε β).apply j' j).trans hcol
  have hterm : ∀ j' : Fin d, upperGamma ε β j j' * Real.exp (β * ε j') *
      (Real.exp (-β * ε j') / ∑ k : Fin d, Real.exp (-β * ε k)) =
      upperGamma ε β j j' / ∑ k : Fin d, Real.exp (-β * ε k) := fun j' ↦ by
    rw [mul_div_assoc', mul_assoc, mul_comm (Real.exp (β * ε j')), hexp_mul (ε j'), mul_one]
  rw [Finset.sum_congr rfl fun j' _ ↦ hterm j', ← Finset.sum_div, hrow]

/-- Detailed balance `D⁻¹ G⁺(β) = (G⁺(β))ᵀ D⁻¹` for `D⁻¹ = \mathrm{diag}(e^{\beta \varepsilon})`
(Proposition 1). -/
theorem detailed_balance_upperTransitionMatrix {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (β : ℝ) :
    Matrix.diagonal (fun j ↦ Real.exp (β * ε j)) * upperTransitionMatrix ε β =
      (upperTransitionMatrix ε β)ᵀ * Matrix.diagonal (fun j ↦ Real.exp (β * ε j)) := by
  rw [upperTransitionMatrix_eq_upperGamma_mul_diagonal, Matrix.transpose_mul,
    Matrix.diagonal_transpose, (isSymm_upperGamma ε β).eq, Matrix.mul_assoc]

/-- Upper-triangular `{0, 1}` matrix `T` with `T_{j s} = 1_{j ≤ s}`. -/
def upperTriangularT (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j s ↦ if j ≤ s then 1 else 0

/-- Definitional expansion of `upperTriangularT`. -/
theorem upperTriangularT_def (d : ℕ) :
    upperTriangularT d = Matrix.of fun j s ↦ if j ≤ s then 1 else 0 := by rfl

/-- Entrywise evaluation of `upperTriangularT`. -/
@[simp, grind =]
theorem upperTriangularT_apply (d : ℕ) (j s : Fin d) :
    upperTriangularT d j s = if j ≤ s then 1 else 0 := by rfl

/-- Positive diagonal factor `P(β)` in `Γ(β) = T P(β) Tᵀ`. -/
def upperDiagP {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun s : Fin d ↦ (s.1 + 1 : ℝ)⁻¹ *
    (Real.exp (-β * ε s) - if h' : s.1 + 1 < d then Real.exp (-β * ε ⟨s.1 + 1, h'⟩) else 0)

/-- Definitional expansion of `upperDiagP`. -/
theorem upperDiagP_def {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) :
    upperDiagP ε β = Matrix.diagonal fun s : Fin d ↦ (s.1 + 1 : ℝ)⁻¹ *
      (Real.exp (-β * ε s) - if h' : s.1 + 1 < d then Real.exp (-β * ε ⟨s.1 + 1, h'⟩) else 0) := by
  rfl

/-- Entrywise evaluation of `upperDiagP`. -/
@[simp, grind =]
theorem upperDiagP_apply {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) (s t : Fin d) :
    upperDiagP ε β s t = if s = t then (s.1 + 1 : ℝ)⁻¹ *
      (Real.exp (-β * ε s) - if h' : s.1 + 1 < d then Real.exp (-β * ε ⟨s.1 + 1, h'⟩) else 0)
    else 0 := by
  by_cases h : s = t <;> simp [upperDiagP_def, h]

/-- Congruence factorization `Γ(β) = T P(β) Tᵀ`. -/
theorem upperGamma_eq_mul_transpose {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) :
    upperGamma ε β = upperTriangularT d * upperDiagP ε β * (upperTriangularT d)ᵀ := by
  ext j j'
  rw [upperGamma_apply, upperStepSum_apply, upperDiagP_def, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply, upperTriangularT_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have heqv : (max j j').1 ≤ s.1 ↔ j ≤ s ∧ j' ≤ s := by
    simp only [Fin.val_max, max_le_iff, Fin.le_iff_val_le_val]
  by_cases h : j ≤ s ∧ j' ≤ s
  · rw [ite_eq_left (heqv.mpr h), ite_eq_left h.1, ite_eq_left h.2]; ring
  · have hmax : ¬((max j j').1 ≤ s.1) := fun h1 ↦ h (heqv.mp h1)
    rw [ite_eq_right hmax]
    by_cases h1 : j ≤ s
    · have h2 : ¬(j' ≤ s) := fun h2 ↦ h ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]

private lemma upperTriangularT_vecMul_injective (d : ℕ) :
    Function.Injective (upperTriangularT d).vecMul := by
  intro x y hxy; ext s
  induction hk : s.1 using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    have hs := congrFun hxy s
    simp only [Matrix.vecMul, dotProduct, upperTriangularT_apply, mul_ite, mul_one, mul_zero] at hs
    have hsplit : ∀ v : Fin d → ℝ,
        (∑ j : Fin d, if j ≤ s then v j else 0) = v s + ∑ j : Fin d, if j < s then v j else 0 :=
      fun v ↦ by
        have h1 : ∀ j : Fin d, (if j ≤ s then v j else 0) =
            (if j = s then v s else 0) + (if j < s then v j else 0) := fun j ↦ by
          rcases lt_trichotomy j s with hlt | rfl | hgt
          · simp [hlt.le, hlt.ne, hlt]
          · simp
          · simp [not_le.mpr hgt, hgt.ne', not_lt.mpr hgt.le]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          ite_eq_left trivial]
    rw [hsplit x, hsplit y] at hs
    have hsum : (∑ j : Fin d, if j < s then x j else 0) =
        ∑ j : Fin d, if j < s then y j else 0 := Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : j < s
      · rw [ite_eq_left hj, ite_eq_left hj, ih j.1 (hk ▸ hj) j rfl]
      · rw [ite_eq_right hj, ite_eq_right hj]
    linarith

/-- Positive definiteness of `upperGamma ε β` for strictly increasing `ε` and
`0 < β`. -/
theorem posDef_upperGamma {d : ℕ} {ε : Fin d → ℝ} (hε : StrictMono ε) {β : ℝ} (hβ : 0 < β) :
    (upperGamma ε β).PosDef := by
  rw [upperGamma_eq_mul_transpose]
  have hP : (upperDiagP ε β).PosDef :=
    Matrix.PosDef.diagonal fun s ↦ upperStepSum_term_pos hε hβ s
  simpa using hP.mul_mul_conjTranspose_same (upperTriangularT_vecMul_injective d)

private lemma symmSimilarity_posDef {d : ℕ} {ε : Fin d → ℝ} (hε : StrictMono ε)
    {β : ℝ} (hβ : 0 < β) :
    (Matrix.diagonal (fun j ↦ Real.exp (β * ε j / 2)) * upperGamma ε β *
      Matrix.diagonal (fun j ↦ Real.exp (β * ε j / 2))).PosDef := by
  let Dhi : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun j ↦ Real.exp (β * ε j / 2)
  have hinj : Function.Injective Dhi.vecMul := fun x y hxy ↦ by
    ext j; have hj := congrFun hxy j; simp only [Dhi, Matrix.vecMul_diagonal] at hj
    exact mul_right_cancel₀ (Real.exp_pos _).ne' hj
  simpa [Dhi] using (posDef_upperGamma hε hβ).mul_mul_conjTranspose_same hinj

/-- Algebraic simplicity (`rootMultiplicity 1 = 1`) of the Perron-Frobenius eigenvalue `1` of
`upperTransitionMatrix ε β` for strictly increasing `ε` and `0 < β`. -/
theorem rootMultiplicity_one_upperTransitionMatrix {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} (hε : StrictMono ε) {β : ℝ} (hβ : 0 < β) :
    ((upperTransitionMatrix ε β).map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 := by
  have hGv : upperTransitionMatrix ε β *ᵥ population (systemGibbs ε β) =
      (1 : ℝ) • population (systemGibbs ε β) := by
    rw [one_smul]; exact upperTransitionMatrix_mulVec_systemGibbs ε β
  have hreal :=
    (isPrimitive_upperTransitionMatrix hε hβ).isIrreducible.rootMultiplicity_charpoly_eq_one
      (population_systemGibbs_pos' ε β) hGv
  have hmap : (upperTransitionMatrix ε β).map Complex.ofReal =
      (upperTransitionMatrix ε β).map (algebraMap ℝ ℂ) := rfl
  rw [hmap, Matrix.charpoly_map _ (algebraMap ℝ ℂ),
    show (1 : ℂ) = algebraMap ℝ ℂ 1 from (map_one _).symm,
    ← Polynomial.eq_rootMultiplicity_map (RingHom.injective (algebraMap ℝ ℂ)) 1]
  exact hreal

/-- Reality, strict positivity, and spectral bound `σ(G⁺(β)) ⊆ (0, 1]` for strictly increasing `ε`
and `0 < β`. -/
theorem mem_Ioc_zero_one_of_mem_spectrum_upperTransitionMatrix {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} (hε : StrictMono ε) {β : ℝ} (hβ : 0 < β) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((upperTransitionMatrix ε β).map Complex.ofReal)) :
    μ.im = 0 ∧ 0 < μ.re ∧ μ.re ≤ 1 := by
  let Dhi : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun j ↦ Real.exp (β * ε j / 2)
  let Dh : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun j ↦ Real.exp (-β * ε j / 2)
  let S : Matrix (Fin d) (Fin d) ℝ := Dhi * upperGamma ε β * Dhi
  have hDh_inv : Dh * Dhi = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Dh, Dhi, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, ← Real.exp_add]
      rw [show -β * ε i / 2 + β * ε i / 2 = 0 by ring, Real.exp_zero]
    · simp [Dh, Dhi, hij]
  have hD_prod : Matrix.diagonal (fun j ↦ Real.exp (β * ε j)) * Dh = Dhi := by
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Dh, Dhi, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, ← Real.exp_add]
      congr 1; ring
    · simp [Dh, Dhi, hij]
  have hS_eq : S = Dhi * (upperTransitionMatrix ε β * Dh) := by
    dsimp only [S]; rw [upperTransitionMatrix_eq_upperGamma_mul_diagonal]
    conv_rhs => rw [Matrix.mul_assoc, hD_prod]
    rw [Matrix.mul_assoc]
  have hcp_real : S.charpoly = (upperTransitionMatrix ε β).charpoly := by
    rw [hS_eq, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hDh_inv, Matrix.mul_one]
  have hS_pos : S.PosDef := symmSimilarity_posDef hε hβ
  have hS_herm : S.IsHermitian := hS_pos.isHermitian
  have hroot : Polynomial.IsRoot (S.charpoly.map (algebraMap ℝ ℂ)) μ := by
    rw [hcp_real, ← Matrix.charpoly_map (upperTransitionMatrix ε β) (algebraMap ℝ ℂ)]
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ
  rw [hS_herm.charpoly_eq, Polynomial.map_prod, Polynomial.IsRoot.def, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff] at hroot
  obtain ⟨i, _, hi⟩ := hroot
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  have him : μ.im = 0 := by rw [hi]; exact Complex.ofReal_im _
  have hre_pos : 0 < μ.re := by
    rw [hi, Complex.coe_algebraMap, Complex.ofReal_re]
    exact hS_herm.posDef_iff_eigenvalues_pos.mp hS_pos i
  refine ⟨him, hre_pos, ?_⟩
  by_cases hμ1 : μ = 1
  · subst hμ1; simp
  · have hGv : upperTransitionMatrix ε β *ᵥ population (systemGibbs ε β) =
        (1 : ℝ) • population (systemGibbs ε β) := by
      rw [one_smul]; exact upperTransitionMatrix_mulVec_systemGibbs ε β
    have hlt := (isPrimitive_upperTransitionMatrix hε hβ).norm_lt_of_mem_spectrum
      (population_systemGibbs_pos' ε β) hGv hμ (by simpa using hμ1)
    rw [show μ = (μ.re : ℂ) from Complex.ext rfl (by simp [him]),
      Complex.norm_real, Real.norm_eq_abs, abs_lt] at hlt
    exact hlt.2.le

/-- Strict spectral gap `‖μ‖ < 1` for all eigenvalues `μ ≠ 1` of `upperTransitionMatrix ε β`
when `ε` is strictly increasing and `0 < β`. -/
theorem norm_lt_one_of_mem_spectrum_upperTransitionMatrix {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} (hε : StrictMono ε) {β : ℝ} (hβ : 0 < β) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((upperTransitionMatrix ε β).map Complex.ofReal)) (hμ1 : μ ≠ 1) :
    ‖μ‖ < 1 := by
  have hGv : upperTransitionMatrix ε β *ᵥ population (systemGibbs ε β) =
      (1 : ℝ) • population (systemGibbs ε β) := by
    rw [one_smul]; exact upperTransitionMatrix_mulVec_systemGibbs ε β
  exact (isPrimitive_upperTransitionMatrix hε hβ).norm_lt_of_mem_spectrum
    (population_systemGibbs_pos' ε β) hGv hμ (by simpa using hμ1)

section PropagatedToProcess

variable {d m_B : ℕ} {H_AB : Type*} [NormedAddCommGroup H_AB] [InnerProductSpace ℂ H_AB]
  [CompleteSpace H_AB]

/-- Under `(S)` and `(G)`, `thermometerStochasticMatrix` is primitive for all `0 < β`. -/
theorem isPrimitive_thermometerStochasticMatrix_of_uniform [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {β : ℝ} (hβ : 0 < β) :
    (thermometerStochasticMatrix ψAB η U β).IsPrimitive := by
  rw [thermometerStochasticMatrix_eq_upperTransitionMatrix_of_uniform hS hε ψAB hU hβ]
  exact isPrimitive_upperTransitionMatrix hS.strictMono hβ

/-- Under `(S)` and `(G)`, the eigenvalue `1` of `thermometerStochasticMatrix` has algebraic
multiplicity `1` for all `0 < β`. -/
theorem rootMultiplicity_one_thermometerStochasticMatrix_of_uniform [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {β : ℝ} (hβ : 0 < β) :
    ((thermometerStochasticMatrix ψAB η U β).map Complex.ofReal).charpoly.rootMultiplicity 1 =
      1 := by
  rw [thermometerStochasticMatrix_eq_upperTransitionMatrix_of_uniform hS hε ψAB hU hβ]
  exact rootMultiplicity_one_upperTransitionMatrix hS.strictMono hβ

/-- Under `(S)` and `(G)`, every complex eigenvalue of `thermometerStochasticMatrix` is real and
lies in `(0, 1]` for all `0 < β`. -/
theorem mem_Ioc_zero_one_of_mem_spectrum_thermometerStochasticMatrix_of_uniform
    [NeZero d] [NeZero m_B] {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ}
    (hS : IsCommensurateSpectrum ε η N) {l : Fin d → ℕ}
    (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {β : ℝ} (hβ : 0 < β) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((thermometerStochasticMatrix ψAB η U β).map Complex.ofReal)) :
    μ.im = 0 ∧ 0 < μ.re ∧ μ.re ≤ 1 := by
  rw [thermometerStochasticMatrix_eq_upperTransitionMatrix_of_uniform hS hε ψAB hU hβ] at hμ
  exact mem_Ioc_zero_one_of_mem_spectrum_upperTransitionMatrix hS.strictMono hβ hμ

end PropagatedToProcess

end PropositionOne

end Papers.arxiv_2606_31969

end
