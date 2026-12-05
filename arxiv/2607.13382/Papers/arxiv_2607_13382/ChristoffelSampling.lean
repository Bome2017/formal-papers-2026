module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Linghu, Yangshuai Wang,
   "Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs",
   arXiv:2607.13382, https://arxiv.org/abs/2607.13382. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_13382/README.md.
-/

public import Papers.arxiv_2607_13382.LeastSquares

import PaperLib.Analysis.Matrix.EffectiveRank
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Population Residual-Christoffel Sampling and Reference Quadrature Grams

Formalizes the population residual-Christoffel sampling measures, inverse-Christoffel weights,
row-norm and spectral-norm bounds, i.i.d. product sample unbiasedness, and reference quadrature
Gram factorizations of Linghu and Wang (2026) under standard Lean axioms.

## Main declarations

- Scalar population sampling: `christoffelDensity`, `christoffelMeasure`,
  `isProbabilityMeasure_christoffelMeasure`, `christoffelWeight`,
  `christoffelWeight_mul_norm_sq_le`, `christoffelWeight_mul_norm_sq_eq`,
  `christoffelWeight_mul_norm_sq_ae_eq`, `l2_opNorm_christoffelContribution_le`,
  `l2_opNorm_christoffelContribution_eq`, `christoffelContribution_le_smul_one`,
  `integral_christoffelWeight_smul_vecMulVec`.
- System population sampling: `systemChristoffel_nonneg`, `systemChristoffel_eq_zero_iff`,
  `systemChristoffelDensity`, `systemChristoffelMeasure`,
  `isProbabilityMeasure_systemChristoffelMeasure`, `systemChristoffelWeight`,
  `trace_systemChristoffelContribution_le`, `l2_opNorm_systemChristoffelContribution_le`,
  `systemChristoffelContribution_le_smul_one`,
  `integral_systemChristoffelWeight_smul_contribution`.
- Product sample laws: `christoffelSampleMeasure`,
  `isProbabilityMeasure_christoffelSampleMeasure`,
  `integral_empiricalWhitenedGram_christoffelSampleMeasure`,
  `systemChristoffelSampleMeasure`, `isProbabilityMeasure_systemChristoffelSampleMeasure`,
  `integral_systemEmpiricalWhitenedGram_systemChristoffelSampleMeasure`.
- Reference quadrature Grams: `quadratureGram`, `systemQuadratureGram`, `weightedDiracMeasure`,
  `quadratureResidualMatrix`, `weightedResidualSketchMatrix`,
  `quadratureGram_eq_transpose_mul_diagonal_mul`, `posSemidef_quadratureGram`,
  `posSemidef_systemQuadratureGram`, `isProbabilityMeasure_weightedDiracMeasure`,
  `integral_weightedDiracMeasure`, `quadratureGram_eq_residualGram`,
  `systemQuadratureGram_eq_systemGram`, `quadratureGram_eq_transpose_mul_self`.

## Source correspondence

Section 3 (`\label{sec:algorithms}`, lines 335–385 and 506–528) of Jiale Linghu and Yangshuai
Wang, "Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs",
arXiv:2607.13382 (2026-07-15, CC0 1.0), `body.tex`:
`\eqref{eq:population-christoffel-design}`, `\eqref{eq:population-row-norm}`,
`\eqref{eq:population-unbiased-row}`, and `\label{sec:design-cost}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13382

open MeasureTheory
open scoped InnerProductSpace Matrix MatrixOrder

/-! ### 1. Population Residual-Christoffel Measure, Weights, and Row Bounds -/

section Helpers

open scoped Matrix.Norms.L2Operator

private noncomputable def matrixMulBothCLM {k m n l : ℕ} (L : Matrix (Fin k) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin l) ℝ) : Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin k) (Fin l) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ L * A * R
      map_add' := fun _ _ ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    (‖L‖ * ‖R‖) fun A ↦
      calc ‖L * A * R‖ ≤ ‖L * A‖ * ‖R‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖L‖ * ‖A‖) * ‖R‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ = ‖L‖ * ‖R‖ * ‖A‖ := by ring

private lemma l2_opNorm_vecMulVec_self {r : ℕ} (v : Fin r → ℝ) :
    ‖Matrix.vecMulVec v v‖ = ‖WithLp.toLp 2 v‖ ^ 2 := by
  have htr : (Matrix.vecMulVec v v).trace = ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, sq]
  refine le_antisymm ((Matrix.posSemidef_vecMulVec_self_star v).l2_opNorm_le_trace.trans_eq htr) ?_
  by_cases hv : WithLp.toLp 2 v = 0
  · simp [hv]
  set x := WithLp.toLp 2 v
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hx0]
  have hdot : ∑ j : Fin r, v j * u.ofLp j = ‖x‖ := by
    have hsq : ∑ j : Fin r, v j * v j = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [x, Real.norm_eq_abs, sq]
    simp only [u, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, x]
    rw [show (∑ j : Fin r, v j * (‖x‖⁻¹ * v j)) = ‖x‖⁻¹ * ∑ j : Fin r, v j * v j by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        hsq, sq, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
  have hmul : Matrix.vecMulVec v v *ᵥ u.ofLp = ‖x‖ • v := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul, mul_assoc, ← Finset.mul_sum, hdot, mul_comm]
  calc ‖WithLp.toLp 2 v‖ ^ 2 = ‖‖x‖ • x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), sq]
    _ = ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (Matrix.vecMulVec v v *ᵥ u.ofLp)‖ := by
        rw [hmul]; rfl
    _ ≤ ‖Matrix.vecMulVec v v‖ * ‖u‖ := (Matrix.vecMulVec v v).l2_opNorm_mulVec u
    _ = ‖Matrix.vecMulVec v v‖ := by rw [hu, mul_one]

private lemma loewner_le_smul_one_of_posSemidef_norm_le {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.PosSemidef) {B : ℝ} (hB : ‖A‖ ≤ B) : A ≤ B • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  have hdiff : ((B - ‖A‖) • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sub_nonneg.mpr hB)
  rw [Matrix.le_iff]
  convert hA.l2_opNorm_smul_one_sub_posSemidef.add hdiff using 1
  rw [sub_smul]; abel

private lemma guardedDiv_nonneg {c k : ℝ} {N : ℕ} (hc : 0 ≤ c) (hk : 0 ≤ k) :
    0 ≤ (if k = 0 then 0 else c / ((N : ℝ) * k)) := by
  split_ifs
  exacts [le_rfl, div_nonneg hc (mul_nonneg (Nat.cast_nonneg _) hk)]

private lemma guardedDiv_mul_le {c k : ℝ} {N : ℕ} (hc : 0 ≤ c) :
    (if k = 0 then 0 else c / ((N : ℝ) * k)) * k ≤ c / (N : ℝ) := by
  by_cases hk0 : k = 0
  · rw [hk0, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), zero_mul]
    exact div_nonneg hc (Nat.cast_nonneg _)
  · by_cases hN : (N : ℝ) = 0
    · simp [hN]
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hk0 h),
      show c / ((N : ℝ) * k) * k = c / (N : ℝ) by field_simp [hN, hk0]]

private lemma guardedDiv_mul_eq {c k : ℝ} {N : ℕ} (hN : 1 ≤ N) (hk : 0 < k) :
    (if k = 0 then 0 else c / ((N : ℝ) * k)) * k = c / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hk.ne' h)]
  field_simp [hN0, hk.ne']

private lemma integrable_matrix_of_entries {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m n : ℕ} {F : X → Matrix (Fin m) (Fin n) ℝ} (hF : ∀ i j, Integrable (fun x ↦ F x i j) μ) :
    Integrable F μ := by
  have hsum : (fun x ↦ ∑ i : Fin m, ∑ j : Fin n, F x i j • Matrix.single i j (1 : ℝ)) = F := by
    ext x i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun _ _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha])
        (fun h ↦ False.elim (h (Finset.mem_univ _))), Finset.sum_eq_single j
        (fun _ _ hb ↦ by simp [hb]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp
  rw [← hsum]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (hF i j).smul_const (Matrix.single i j (1 : ℝ))

private lemma integrable_matrix_withDensity_of_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {d : X → ℝ} (hd_int : Integrable d μ) (hd_nn : ∀ x, 0 ≤ d x) {r : ℕ}
    {F : X → Matrix (Fin r) (Fin r) ℝ} (hF_meas : ∀ i j, AEMeasurable (fun x ↦ F x i j) μ)
    {B : ℝ} (hF_bdd : ∀ x, ‖F x‖ ≤ B) :
    Integrable F (μ.withDensity (fun x ↦ ENNReal.ofReal (d x))) := by
  have : IsFiniteMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (d x))) :=
    isFiniteMeasure_withDensity (by
      rw [← ofReal_integral_eq_lintegral_ofReal hd_int (ae_of_all _ hd_nn)]
      exact ENNReal.ofReal_ne_top)
  exact integrable_matrix_of_entries fun i j ↦ Integrable.of_bound
    ((hF_meas i j).mono_ac (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable B
    (ae_of_all _ fun x ↦ (Matrix.norm_apply_le_l2_opNorm (F x) i j).trans (hF_bdd x))

private lemma aemeasurable_guarded_div {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K : X → ℝ} (hK : AEMeasurable K μ) (c : ℝ) (N : ℕ) :
    AEMeasurable (fun x ↦ if K x = 0 then (0 : ℝ) else c / ((N : ℝ) * K x)) μ :=
  (Measurable.ite (measurable_id (measurableSet_singleton (0 : ℝ))) measurable_const
    (measurable_const.div (measurable_const.mul measurable_id))).comp_aemeasurable hK

private lemma isProbabilityMeasure_withDensity_of_div {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {K : X → ℝ} (hK_int : Integrable K μ) (hK_nn : ∀ x, 0 ≤ K x)
    {r : ℕ} (hr : 1 ≤ r) (hint_eq : ∫ x, K x ∂μ = (r : ℝ)) :
    IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (K x / (r : ℝ)))) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hK_int.div_const _)
          (ae_of_all _ fun x ↦ div_nonneg (hK_nn x) (Nat.cast_nonneg _)),
        integral_div, hint_eq, div_self (Nat.cast_ne_zero.mpr (by omega)), ENNReal.ofReal_one]⟩

private lemma integral_guardedWeight_withDensity {d r N : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin r) (Fin r) ℝ}
    (hK_int : Integrable K μ) (hK_nn : ∀ x, 0 ≤ K x) (hr : 1 ≤ r) (hN : 1 ≤ N)
    (hzero : ∀ x, K x = 0 → F x = 0) (hF_int : ∫ x, F x ∂μ = (1 : Matrix (Fin r) (Fin r) ℝ)) :
    ∫ x, (if K x = 0 then 0 else (r : ℝ) / ((N : ℝ) * K x)) • F x
      ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (K x / (r : ℝ)))) = ((N : ℝ)⁻¹) • 1 := by
  have hm := (hK_int.aestronglyMeasurable.aemeasurable.div_const (r : ℝ)).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hpt (x : EuclideanSpace ℝ (Fin d)) : (ENNReal.ofReal (K x / (r : ℝ))).toReal •
      ((if K x = 0 then 0 else (r : ℝ) / ((N : ℝ) * K x)) • F x) = ((N : ℝ)⁻¹) • F x := by
    rw [ENNReal.toReal_ofReal (div_nonneg (hK_nn x) (Nat.cast_nonneg _)), smul_smul]
    by_cases hK : K x = 0
    · rw [hzero x hK, smul_zero, smul_zero]
    · have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hK h)]
      congr 1; field_simp [hr0, hN0, hK]
  rw [integral_congr_ae (ae_of_all _ hpt), integral_smul, hF_int]

private lemma integral_sum_eval_pi {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {N r : ℕ} {f : X → Matrix (Fin r) (Fin r) ℝ} (hf : Integrable f ν) :
    ∫ idx : Fin N → X, ∑ i : Fin N, f (idx i) ∂(Measure.pi fun _ : Fin N ↦ ν) =
      (N : ℝ) • ∫ x, f x ∂ν := by
  have hterm (i : Fin N) :
      Integrable (fun idx : Fin N → X ↦ f (idx i)) (Measure.pi fun _ : Fin N ↦ ν) ∧
      ∫ idx : Fin N → X, f (idx i) ∂(Measure.pi fun _ : Fin N ↦ ν) = ∫ x, f x ∂ν := by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ ν) i
    refine ⟨(integrable_map_measure (hmp.map_eq.symm ▸ hf.aestronglyMeasurable)
        (measurable_pi_apply i).aemeasurable).mp (hmp.map_eq.symm ▸ hf), ?_⟩
    rw [← integral_map (measurable_pi_apply i).aemeasurable
        (hmp.map_eq.symm ▸ hf.aestronglyMeasurable), hmp.map_eq]
  rw [integral_finsetSum _ fun i _ ↦ (hterm i).1]
  simp_rw [fun i ↦ (hterm i).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]

end Helpers

section PopulationScalar

open scoped Matrix.Norms.L2Operator

section

variable {d M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)

/-- Population residual-Christoffel density `K_M(x) / r`. -/
noncomputable def christoffelDensity (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  residualChristoffel G r ψ x / (r : ℝ)

theorem christoffelDensity_def (x : EuclideanSpace ℝ (Fin d)) :
    christoffelDensity G r ψ x = residualChristoffel G r ψ x / (r : ℝ) := by rfl

theorem christoffelDensity_nonneg (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ christoffelDensity G r ψ x :=
  div_nonneg (residualChristoffel_nonneg G r ψ x) (Nat.cast_nonneg r)

/-- Population residual-Christoffel sampling measure `dp = (K_M / r) dμ`. -/
noncomputable def christoffelMeasure (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (christoffelDensity G r ψ x))

theorem christoffelMeasure_def (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    christoffelMeasure G r ψ μ =
      μ.withDensity (fun x ↦ ENNReal.ofReal (christoffelDensity G r ψ x)) := by rfl

section

variable (N : ℕ) (x : EuclideanSpace ℝ (Fin d))

/-- Inverse-Christoffel population weight `ω(x) = r / (N K_M(x))` (guarded at `K_M(x) = 0`). -/
noncomputable def christoffelWeight : ℝ :=
  if residualChristoffel G r ψ x = 0 then 0 else (r : ℝ) / ((N : ℝ) * residualChristoffel G r ψ x)

theorem christoffelWeight_def : christoffelWeight G r ψ N x = if residualChristoffel G r ψ x = 0
    then 0 else (r : ℝ) / ((N : ℝ) * residualChristoffel G r ψ x) := by rfl

theorem christoffelWeight_nonneg : 0 ≤ christoffelWeight G r ψ N x :=
  guardedDiv_nonneg (Nat.cast_nonneg _) (residualChristoffel_nonneg _ _ _ _)

/-- Weighted squared Euclidean row-norm bound `ω(x) ‖ψ^⊥(x)‖_2^2 ≤ r / N`. -/
theorem christoffelWeight_mul_norm_sq_le :
    christoffelWeight G r ψ N x * ‖WithLp.toLp 2 (whitenedResidual G r ψ x)‖ ^ 2 ≤
      (r : ℝ) / (N : ℝ) := by
  rw [← residualChristoffel_eq_norm_sq, christoffelWeight_def]
  exact guardedDiv_mul_le (Nat.cast_nonneg _)

/-- Spectral-norm bound `‖ω(x) ψ^⊥(x) ψ^⊥(x)^⊤‖ ≤ r / N` everywhere on `ℝ^d`. -/
theorem l2_opNorm_christoffelContribution_le :
    ‖christoffelWeight G r ψ N x • Matrix.vecMulVec (whitenedResidual G r ψ x)
        (whitenedResidual G r ψ x)‖ ≤ (r : ℝ) / (N : ℝ) := by
  rw [norm_smul, Real.norm_of_nonneg (christoffelWeight_nonneg G r ψ N x), l2_opNorm_vecMulVec_self]
  exact christoffelWeight_mul_norm_sq_le G r ψ N x

/-- Loewner matrix bound `ω(x) ψ^⊥(x) ψ^⊥(x)^⊤ ≤ (r / N) • I_r`. -/
theorem christoffelContribution_le_smul_one :
    christoffelWeight G r ψ N x • Matrix.vecMulVec (whitenedResidual G r ψ x)
        (whitenedResidual G r ψ x) ≤ ((r : ℝ) / (N : ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ) :=
  loewner_le_smul_one_of_posSemidef_norm_le
    ((Matrix.posSemidef_vecMulVec_self_star _).smul (christoffelWeight_nonneg G r ψ N x))
    (l2_opNorm_christoffelContribution_le G r ψ N x)

end

end

section

variable {d M r N : ℕ} {G : Matrix (Fin M) (Fin M) ℝ}
  {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ} {x : EuclideanSpace ℝ (Fin d)}

theorem christoffelWeight_of_pos (hx : 0 < residualChristoffel G r ψ x) :
    christoffelWeight G r ψ N x = (r : ℝ) / ((N : ℝ) * residualChristoffel G r ψ x) := by
  rw [christoffelWeight_def, ite_eq_right_iff]; exact fun h ↦ False.elim (hx.ne' h)

@[simp, grind =]
theorem christoffelWeight_of_eq_zero (hx : residualChristoffel G r ψ x = 0) :
    christoffelWeight G r ψ N x = 0 := by
  rw [christoffelWeight_def, ite_eq_left_iff]; exact fun h ↦ False.elim (h hx)

/-- Exact weighted squared row-norm equality `ω(x) ‖ψ^⊥(x)‖_2^2 = r / N` on `K_M(x) > 0` for
`1 ≤ N`. -/
theorem christoffelWeight_mul_norm_sq_eq (hN : 1 ≤ N) (hx : 0 < residualChristoffel G r ψ x) :
    christoffelWeight G r ψ N x * ‖WithLp.toLp 2 (whitenedResidual G r ψ x)‖ ^ 2 =
      (r : ℝ) / (N : ℝ) := by
  rw [← residualChristoffel_eq_norm_sq, christoffelWeight_def]; exact guardedDiv_mul_eq hN hx

/-- Exact spectral-norm equality `‖ω(x) ψ^⊥(x) ψ^⊥(x)^⊤‖ = r / N` for `0 < K_M(x)` and `1 ≤ N`. -/
theorem l2_opNorm_christoffelContribution_eq (hN : 1 ≤ N) (hx : 0 < residualChristoffel G r ψ x) :
    ‖christoffelWeight G r ψ N x • Matrix.vecMulVec (whitenedResidual G r ψ x)
        (whitenedResidual G r ψ x)‖ = (r : ℝ) / (N : ℝ) := by
  rw [norm_smul, Real.norm_of_nonneg (christoffelWeight_nonneg G r ψ N x), l2_opNorm_vecMulVec_self]
  exact christoffelWeight_mul_norm_sq_eq hN hx

end

section

variable {d M : ℕ}

private lemma aemeasurable_whitenedResidual_entries (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) (j : Fin r) :
    AEMeasurable (fun x ↦ whitenedResidual G r ψ x j) μ := by
  simp only [whitenedResidual_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact (memLp_finsetSum _ fun m _ ↦ (hψ m).const_mul _).aestronglyMeasurable.aemeasurable

/-- Under `L²(μ)` membership, `1 ≤ r ≤ M`, and `0 < λ_r`, `christoffelMeasure` is a probability
measure. -/
theorem isProbabilityMeasure_christoffelMeasure {r : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) (hr1 : 1 ≤ r) (hrM : r ≤ M)
    (hpos : 0 < eigenval0 (posSemidef_residualGram hψ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩) :
    IsProbabilityMeasure (christoffelMeasure (residualGram ψ μ) r ψ μ) :=
  isProbabilityMeasure_withDensity_of_div (integrable_residualChristoffel _ r hψ)
    (residualChristoffel_nonneg _ r ψ) hr1 (integral_residualChristoffel hψ hr1 hrM hpos)

/-- Almost-everywhere weighted squared row-norm equality under `christoffelMeasure` when `1 ≤ r`
and `1 ≤ N`. -/
theorem christoffelWeight_mul_norm_sq_ae_eq (G : Matrix (Fin M) (Fin M) ℝ) {r : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N) (hm : AEMeasurable (fun x ↦ residualChristoffel G r ψ x) μ) :
    ∀ᵐ x ∂(christoffelMeasure G r ψ μ),
      christoffelWeight G r ψ N x * ‖WithLp.toLp 2 (whitenedResidual G r ψ x)‖ ^ 2 =
        (r : ℝ) / (N : ℝ) := by
  rw [christoffelMeasure_def]; simp_rw [christoffelDensity_def]
  rw [ae_withDensity_iff' (hm.div_const _).ennreal_ofReal]; filter_upwards with x hx
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  exact christoffelWeight_mul_norm_sq_eq hN (by
    by_contra! hle
    exact hx (ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg hle hrpos.le)))

/-- Measurability of `whitenedResidual` under `christoffelMeasure`. -/
theorem aemeasurable_whitenedResidual_christoffelMeasure (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) :
    AEMeasurable (whitenedResidual G r ψ) (christoffelMeasure G r ψ μ) := by
  rw [christoffelMeasure_def]
  exact (aemeasurable_pi_iff.mpr
    (aemeasurable_whitenedResidual_entries G r hψ)).mono_ac (withDensity_absolutelyContinuous _ _)

/-- Integrability of the weighted rank-one summand under `christoffelMeasure`. -/
theorem integrable_christoffelWeight_smul_vecMulVec (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) (N : ℕ) :
    Integrable (fun x ↦ christoffelWeight G r ψ N x •
      Matrix.vecMulVec (whitenedResidual G r ψ x) (whitenedResidual G r ψ x))
      (christoffelMeasure G r ψ μ) := by
  have hm_w := aemeasurable_whitenedResidual_entries G r hψ
  have hm_wt := aemeasurable_guarded_div
    (integrable_residualChristoffel G r hψ).aestronglyMeasurable.aemeasurable (r : ℝ) N
  rw [christoffelMeasure_def]
  exact integrable_matrix_withDensity_of_bound ((integrable_residualChristoffel G r hψ).div_const _)
    (christoffelDensity_nonneg G r ψ) (fun i j ↦ hm_wt.mul ((hm_w i).mul (hm_w j)))
    (l2_opNorm_christoffelContribution_le G r ψ N)

/-- Unbiasedness of each population residual-Christoffel row:
`∫ x, ω(x) ψ^⊥(x) ψ^⊥(x)^⊤ dp = N⁻¹ • I_r`. -/
theorem integral_christoffelWeight_smul_vecMulVec {r N : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) (hN : 1 ≤ N) (hr1 : 1 ≤ r) (hrM : r ≤ M)
    (hpos : 0 < eigenval0 (posSemidef_residualGram hψ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩) :
    ∫ x, christoffelWeight (residualGram ψ μ) r ψ N x •
        Matrix.vecMulVec (whitenedResidual (residualGram ψ μ) r ψ x)
          (whitenedResidual (residualGram ψ μ) r ψ x)
      ∂(christoffelMeasure (residualGram ψ μ) r ψ μ) = ((N : ℝ)⁻¹) • 1 := by
  simp_rw [christoffelMeasure_def, christoffelDensity_def, christoffelWeight_def]
  exact integral_guardedWeight_withDensity (integrable_residualChristoffel _ r hψ)
    (residualChristoffel_nonneg _ r ψ) hr1 hN
    (fun x hx ↦ by rw [(residualChristoffel_eq_zero_iff _ r ψ x).mp hx, Matrix.vecMulVec_zero])
    (integral_vecMulVec_whitenedResidual hψ hr1 hrM hpos)

end

end PopulationScalar

section PopulationSystem

open scoped Matrix.Norms.L2Operator

section

variable {d s M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
  (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)

/-- `systemChristoffel G r Ψ x` is everywhere nonnegative. -/
theorem systemChristoffel_nonneg (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ systemChristoffel G r Ψ x := by
  rw [systemChristoffel_eq_sum_residualChristoffel]
  exact Finset.sum_nonneg fun j _ ↦ residualChristoffel_nonneg G r (fun y ↦ Ψ y j) x

/-- `systemChristoffel G r Ψ x = 0` if and only if `Ψ x * whiteningMatrix G r = 0`. -/
theorem systemChristoffel_eq_zero_iff (x : EuclideanSpace ℝ (Fin d)) :
    systemChristoffel G r Ψ x = 0 ↔ Ψ x * whiteningMatrix G r = 0 := by
  rw [systemChristoffel_eq_sum_residualChristoffel,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ residualChristoffel_nonneg G r (fun y ↦ Ψ y j) x]
  refine ⟨fun h ↦ ?_, fun h j _ ↦ ?_⟩
  · ext j m
    have hj := (residualChristoffel_eq_zero_iff G r (fun y ↦ Ψ y j) x).mp
      (h j (Finset.mem_univ j))
    simpa only [whitenedResidual_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.mul_apply, mul_comm, Pi.zero_apply, Matrix.zero_apply] using congrFun hj m
  · refine (residualChristoffel_eq_zero_iff G r (fun y ↦ Ψ y j) x).mpr ?_
    ext m
    simpa only [whitenedResidual_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.mul_apply, mul_comm, Pi.zero_apply, Matrix.zero_apply] using congrFun (congrFun h j) m

/-- System population residual-Christoffel density `K_{M,sys}(x) / r`. -/
noncomputable def systemChristoffelDensity (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  systemChristoffel G r Ψ x / (r : ℝ)

theorem systemChristoffelDensity_def (x : EuclideanSpace ℝ (Fin d)) :
    systemChristoffelDensity G r Ψ x = systemChristoffel G r Ψ x / (r : ℝ) := by rfl

theorem systemChristoffelDensity_nonneg (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ systemChristoffelDensity G r Ψ x :=
  div_nonneg (systemChristoffel_nonneg G r Ψ x) (Nat.cast_nonneg r)

/-- System population residual-Christoffel sampling measure `dp = (K_{M,sys} / r) dμ`. -/
noncomputable def systemChristoffelMeasure (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (systemChristoffelDensity G r Ψ x))

theorem systemChristoffelMeasure_def (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    systemChristoffelMeasure G r Ψ μ =
      μ.withDensity (fun x ↦ ENNReal.ofReal (systemChristoffelDensity G r Ψ x)) := by rfl

section

variable (N : ℕ) (x : EuclideanSpace ℝ (Fin d))

/-- System inverse-Christoffel sampling weight `ω(x) = r / (N K_{M,sys}(x))` (guarded at `0`). -/
noncomputable def systemChristoffelWeight : ℝ :=
  if systemChristoffel G r Ψ x = 0 then 0 else (r : ℝ) / ((N : ℝ) * systemChristoffel G r Ψ x)

theorem systemChristoffelWeight_def : systemChristoffelWeight G r Ψ N x =
    if systemChristoffel G r Ψ x = 0 then 0
    else (r : ℝ) / ((N : ℝ) * systemChristoffel G r Ψ x) := by rfl

theorem systemChristoffelWeight_nonneg : 0 ≤ systemChristoffelWeight G r Ψ N x :=
  guardedDiv_nonneg (Nat.cast_nonneg _) (systemChristoffel_nonneg _ _ _ _)

/-- Trace bound on each weighted system block `tr(ω(x) T_r^⊤ Ψ(x)^⊤ Ψ(x) T_r) ≤ r / N`. -/
theorem trace_systemChristoffelContribution_le :
    (systemChristoffelWeight G r Ψ N x • ((whiteningMatrix G r)ᵀ * (Ψ x)ᵀ * Ψ x *
        whiteningMatrix G r)).trace ≤ (r : ℝ) / (N : ℝ) := by
  rw [trace_systemGramContribution, systemChristoffelWeight_def]
  exact guardedDiv_mul_le (Nat.cast_nonneg _)

/-- Spectral-norm bound `‖ω(x) T_r^⊤ Ψ(x)^⊤ Ψ(x) T_r‖ ≤ r / N` for the system block. -/
theorem l2_opNorm_systemChristoffelContribution_le :
    ‖systemChristoffelWeight G r Ψ N x •
        ((whiteningMatrix G r)ᵀ * (Ψ x)ᵀ * Ψ x * whiteningMatrix G r)‖ ≤ (r : ℝ) / (N : ℝ) :=
  (l2_opNorm_systemGramContribution_le G r Ψ x (systemChristoffelWeight_nonneg G r Ψ N x)).trans
    (by rw [← trace_systemGramContribution]; exact trace_systemChristoffelContribution_le G r Ψ N x)

/-- Loewner matrix bound `ω(x) T_r^⊤ Ψ(x)^⊤ Ψ(x) T_r ≤ (r / N) • I_r`. -/
theorem systemChristoffelContribution_le_smul_one :
    systemChristoffelWeight G r Ψ N x • ((whiteningMatrix G r)ᵀ * (Ψ x)ᵀ * Ψ x *
        whiteningMatrix G r) ≤ ((r : ℝ) / (N : ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ) :=
  loewner_le_smul_one_of_posSemidef_norm_le
    (posSemidef_systemGramContribution G r Ψ x (systemChristoffelWeight_nonneg G r Ψ N x))
    (l2_opNorm_systemChristoffelContribution_le G r Ψ N x)

end

end

section

variable {d s M r N : ℕ} {G : Matrix (Fin M) (Fin M) ℝ}
  {Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ} {x : EuclideanSpace ℝ (Fin d)}

theorem systemChristoffelWeight_of_pos (hx : 0 < systemChristoffel G r Ψ x) :
    systemChristoffelWeight G r Ψ N x = (r : ℝ) / ((N : ℝ) * systemChristoffel G r Ψ x) := by
  rw [systemChristoffelWeight_def, ite_eq_right_iff]; exact fun h ↦ False.elim (hx.ne' h)

@[simp, grind =]
theorem systemChristoffelWeight_of_eq_zero (hx : systemChristoffel G r Ψ x = 0) :
    systemChristoffelWeight G r Ψ N x = 0 := by
  rw [systemChristoffelWeight_def, ite_eq_left_iff]; exact fun h ↦ False.elim (h hx)

end

section

variable {d s M : ℕ}

/-- Under entrywise `L²(μ)` membership, `systemChristoffel G r Ψ` is `μ`-integrable. -/
theorem integrable_systemChristoffel (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    {Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hΨ : ∀ (a : Fin s) (m : Fin M), MemLp (fun x ↦ Ψ x a m) 2 μ) :
    Integrable (fun x ↦ systemChristoffel G r Ψ x) μ := by
  simp_rw [systemChristoffel_eq_sum_residualChristoffel]
  exact integrable_finsetSum _ fun j _ ↦ integrable_residualChristoffel G r (hΨ j)

/-- Under entrywise `L²(μ)` membership, `1 ≤ r ≤ M`, and `0 < λ_r`, `systemChristoffelMeasure`
is a probability measure. -/
theorem isProbabilityMeasure_systemChristoffelMeasure {r : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hΨ : ∀ (a : Fin s) (m : Fin M), MemLp (fun x ↦ Ψ x a m) 2 μ) (hr1 : 1 ≤ r) (hrM : r ≤ M)
    (hpos : 0 < eigenval0 (posSemidef_systemGram hΨ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩) :
    IsProbabilityMeasure (systemChristoffelMeasure (systemGram Ψ μ) r Ψ μ) :=
  isProbabilityMeasure_withDensity_of_div (integrable_systemChristoffel _ r hΨ)
    (systemChristoffel_nonneg _ r Ψ) hr1 (integral_systemChristoffel hΨ hr1 hrM hpos)

/-- Integrability of the weighted system block contribution under `systemChristoffelMeasure`. -/
theorem integrable_systemChristoffelWeight_smul_contribution (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    {Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hΨ : ∀ (a : Fin s) (m : Fin M), MemLp (fun x ↦ Ψ x a m) 2 μ) (N : ℕ) :
    Integrable (fun x ↦ systemChristoffelWeight G r Ψ N x •
      ((whiteningMatrix G r)ᵀ * (Ψ x)ᵀ * Ψ x * whiteningMatrix G r))
      (systemChristoffelMeasure G r Ψ μ) := by
  have hm_entry (a : Fin s) (j : Fin r) :
      AEMeasurable (fun x ↦ (Ψ x * whiteningMatrix G r) a j) μ := by
    simp only [Matrix.mul_apply]
    exact (memLp_finsetSum _ fun m _ ↦ (hΨ a m).mul_const _).aestronglyMeasurable.aemeasurable
  have hm_wt := aemeasurable_guarded_div
    (integrable_systemChristoffel G r hΨ).aestronglyMeasurable.aemeasurable (r : ℝ) N
  have hm_mat (i j : Fin r) : AEMeasurable (fun x ↦
      ((whiteningMatrix G r)ᵀ * (Ψ x)ᵀ * Ψ x * whiteningMatrix G r) i j) μ := by
    have heq (x : EuclideanSpace ℝ (Fin d)) :
        ((whiteningMatrix G r)ᵀ * (Ψ x)ᵀ * Ψ x * whiteningMatrix G r) i j =
          ∑ a : Fin s, (Ψ x * whiteningMatrix G r) a i * (Ψ x * whiteningMatrix G r) a j := by
      rw [show (whiteningMatrix G r)ᵀ * (Ψ x)ᵀ * Ψ x * whiteningMatrix G r =
          (Ψ x * whiteningMatrix G r)ᵀ * (Ψ x * whiteningMatrix G r) by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc], Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
    simp_rw [heq]
    exact Finset.univ.aemeasurable_fun_sum fun a _ ↦ (hm_entry a i).mul (hm_entry a j)
  rw [systemChristoffelMeasure_def]
  exact integrable_matrix_withDensity_of_bound ((integrable_systemChristoffel G r hΨ).div_const _)
    (systemChristoffelDensity_nonneg G r Ψ) (fun i j ↦ hm_wt.mul (hm_mat i j))
    (l2_opNorm_systemChristoffelContribution_le G r Ψ N)

/-- Unbiasedness of each system residual-Christoffel block:
`∫ x, ω(x) (T_r^⊤ Ψ(x)^⊤ Ψ(x) T_r) dp = N⁻¹ • I_r`. -/
theorem integral_systemChristoffelWeight_smul_contribution {r N : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hΨ : ∀ (a : Fin s) (m : Fin M), MemLp (fun x ↦ Ψ x a m) 2 μ) (hN : 1 ≤ N)
    (hr1 : 1 ≤ r) (hrM : r ≤ M) (hpos : 0 < eigenval0 (posSemidef_systemGram hΨ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩) :
    ∫ x, systemChristoffelWeight (systemGram Ψ μ) r Ψ N x •
        ((whiteningMatrix (systemGram Ψ μ) r)ᵀ * (Ψ x)ᵀ * Ψ x * whiteningMatrix (systemGram Ψ μ) r)
      ∂(systemChristoffelMeasure (systemGram Ψ μ) r Ψ μ) = ((N : ℝ)⁻¹) • 1 := by
  let G := systemGram Ψ μ
  let T := whiteningMatrix G r
  have hF_int : ∫ x, Tᵀ * (Ψ x)ᵀ * Ψ x * T ∂μ = (1 : Matrix (Fin r) (Fin r) ℝ) := by
    simp_rw [show ∀ x, Tᵀ * (Ψ x)ᵀ * Ψ x * T = matrixMulBothCLM Tᵀ T ((Ψ x)ᵀ * Ψ x) from
      fun x ↦ by change _ = Tᵀ * ((Ψ x)ᵀ * Ψ x) * T; simp only [Matrix.mul_assoc]]
    rw [(matrixMulBothCLM Tᵀ T).integral_comp_comm (integrable_transpose_mul_system hΨ),
      show (matrixMulBothCLM Tᵀ T) (∫ x, (Ψ x)ᵀ * Ψ x ∂μ) = Tᵀ * systemGram Ψ μ * T by
        rw [← systemGram_def]; rfl,
      transpose_whiteningMatrix_mul_gram_mul (posSemidef_systemGram hΨ) hr1 hrM hpos]
  simp_rw [systemChristoffelMeasure_def, systemChristoffelDensity_def, systemChristoffelWeight_def]
  exact integral_guardedWeight_withDensity (integrable_systemChristoffel _ r hΨ)
    (systemChristoffel_nonneg _ r Ψ) hr1 hN (fun x hx ↦ by
      rw [show Tᵀ * (Ψ x)ᵀ * Ψ x * T = (Ψ x * T)ᵀ * (Ψ x * T) by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc],
        (systemChristoffel_eq_zero_iff G r Ψ x).mp hx, Matrix.transpose_zero, Matrix.zero_mul])
    hF_int

end

end PopulationSystem

section ProductSampleMeasures

open scoped Matrix.Norms.L2Operator

section

variable {d s M : ℕ} (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)

/-- I.i.d. `N`-sample product measure with marginal `christoffelMeasure G r ψ μ`. -/
noncomputable def christoffelSampleMeasure (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin N ↦ christoffelMeasure G r ψ μ

theorem christoffelSampleMeasure_def (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (N : ℕ) : christoffelSampleMeasure G r ψ μ N =
    Measure.pi fun _ : Fin N ↦ christoffelMeasure G r ψ μ := by rfl

/-- I.i.d. `N`-sample product measure for the system residual-Christoffel law. -/
noncomputable def systemChristoffelSampleMeasure
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin N ↦ systemChristoffelMeasure G r Ψ μ

theorem systemChristoffelSampleMeasure_def
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (N : ℕ) : systemChristoffelSampleMeasure G r Ψ μ N =
    Measure.pi fun _ : Fin N ↦ systemChristoffelMeasure G r Ψ μ := by rfl

end

section

variable {d s M r N : ℕ}

/-- `christoffelSampleMeasure` is a probability measure under `L²(μ)` regularity and `0 < λ_r`. -/
theorem isProbabilityMeasure_christoffelSampleMeasure {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ)
    (hr1 : 1 ≤ r) (hrM : r ≤ M) (hpos : 0 < eigenval0 (posSemidef_residualGram hψ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩) :
    IsProbabilityMeasure (christoffelSampleMeasure (residualGram ψ μ) r ψ μ N) := by
  have := isProbabilityMeasure_christoffelMeasure hψ hr1 hrM hpos
  rw [christoffelSampleMeasure_def]; infer_instance

/-- Unbiasedness of the i.i.d. population empirical whitened Gram: `E[Ĝ^⊥] = I_r`. -/
theorem integral_empiricalWhitenedGram_christoffelSampleMeasure
    {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) (hN : 1 ≤ N) (hr1 : 1 ≤ r) (hrM : r ≤ M)
    (hpos : 0 < eigenval0 (posSemidef_residualGram hψ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩) :
    ∫ pts, empiricalWhitenedGram (residualGram ψ μ) r ψ pts
        (fun i ↦ christoffelWeight (residualGram ψ μ) r ψ N (pts i))
      ∂(christoffelSampleMeasure (residualGram ψ μ) r ψ μ N) = (1 : Matrix (Fin r) (Fin r) ℝ) := by
  have := isProbabilityMeasure_christoffelMeasure hψ hr1 hrM hpos
  simp_rw [empiricalWhitenedGram_def, christoffelSampleMeasure_def]
  rw [integral_sum_eval_pi (integrable_christoffelWeight_smul_vecMulVec _ r hψ N),
    integral_christoffelWeight_smul_vecMulVec hψ hN hr1 hrM hpos, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]

/-- `systemChristoffelSampleMeasure` is a probability measure under `L²(μ)` regularity and
`0 < λ_r`. -/
theorem isProbabilityMeasure_systemChristoffelSampleMeasure
    {Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hΨ : ∀ (a : Fin s) (m : Fin M), MemLp (fun x ↦ Ψ x a m) 2 μ) (hr1 : 1 ≤ r) (hrM : r ≤ M)
    (hpos : 0 < eigenval0 (posSemidef_systemGram hΨ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩) :
    IsProbabilityMeasure (systemChristoffelSampleMeasure (systemGram Ψ μ) r Ψ μ N) := by
  have := isProbabilityMeasure_systemChristoffelMeasure hΨ hr1 hrM hpos
  rw [systemChristoffelSampleMeasure_def]; infer_instance

/-- Unbiasedness of the i.i.d. population system empirical whitened Gram: `E[Ĝ_sys^⊥] = I_r`. -/
theorem integral_systemEmpiricalWhitenedGram_systemChristoffelSampleMeasure
    {Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hΨ : ∀ (a : Fin s) (m : Fin M), MemLp (fun x ↦ Ψ x a m) 2 μ) (hN : 1 ≤ N) (hr1 : 1 ≤ r)
    (hrM : r ≤ M) (hpos : 0 < eigenval0 (posSemidef_systemGram hΨ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩) :
    ∫ pts, systemEmpiricalWhitenedGram (systemGram Ψ μ) r Ψ pts
        (fun i ↦ systemChristoffelWeight (systemGram Ψ μ) r Ψ N (pts i))
      ∂(systemChristoffelSampleMeasure (systemGram Ψ μ) r Ψ μ N) = 1 := by
  have := isProbabilityMeasure_systemChristoffelMeasure hΨ hr1 hrM hpos
  simp_rw [systemEmpiricalWhitenedGram_def, systemChristoffelSampleMeasure_def]
  rw [integral_sum_eval_pi (integrable_systemChristoffelWeight_smul_contribution _ r hΨ N),
    integral_systemChristoffelWeight_smul_contribution hΨ hN hr1 hrM hpos, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]

end

end ProductSampleMeasures

/-! ### 2. Reference Quadrature Grams and Weighted Sketch Factorizations -/

section ReferenceQuadrature

open scoped Matrix.Norms.L2Operator

section

variable {d s M Q : ℕ} (xQ : Fin Q → EuclideanSpace ℝ (Fin d)) (wQ : Fin Q → ℝ)

/-- Reference quadrature Gram `G_Q = ∑ q, w_q ψ(x̃_q) ψ(x̃_q)^⊤`. -/
def quadratureGram (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  ∑ q : Fin Q, wQ q • Matrix.vecMulVec (ψ (xQ q)) (ψ (xQ q))

theorem quadratureGram_def (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) :
    quadratureGram xQ wQ ψ = ∑ q : Fin Q, wQ q • Matrix.vecMulVec (ψ (xQ q)) (ψ (xQ q)) := by rfl

/-- System reference quadrature Gram `G_Q = ∑ q, w_q Ψ(x̃_q)^⊤ Ψ(x̃_q)`. -/
def systemQuadratureGram (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ) :
    Matrix (Fin M) (Fin M) ℝ := ∑ q : Fin Q, wQ q • ((Ψ (xQ q))ᵀ * Ψ (xQ q))

theorem systemQuadratureGram_def (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ) :
    systemQuadratureGram xQ wQ Ψ = ∑ q : Fin Q, wQ q • ((Ψ (xQ q))ᵀ * Ψ (xQ q)) := by rfl

/-- Weighted empirical Dirac measure `∑ q, w_q δ_{x_q}` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def weightedDiracMeasure : Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ q : Fin Q, ENNReal.ofReal (wQ q) • Measure.dirac (xQ q)

theorem weightedDiracMeasure_def :
    weightedDiracMeasure xQ wQ = ∑ q : Fin Q, ENNReal.ofReal (wQ q) • Measure.dirac (xQ q) := by rfl

/-- Reference residual matrix `Ψ_Q ∈ ℝ^{Q × M}` with row `q` equal to `ψ(x̃_q)^⊤`. -/
def quadratureResidualMatrix (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) :
    Matrix (Fin Q) (Fin M) ℝ := Matrix.of fun q m ↦ ψ (xQ q) m

theorem quadratureResidualMatrix_def (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) :
    quadratureResidualMatrix xQ ψ = Matrix.of fun q m ↦ ψ (xQ q) m := by rfl

@[simp, grind =]
theorem quadratureResidualMatrix_apply
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (q : Fin Q) (m : Fin M) :
    quadratureResidualMatrix xQ ψ q m = ψ (xQ q) m := by rfl

/-- Weighted sketch matrix `R_Q = W^{1/2} Ψ_Q ∈ ℝ^{Q × M}`. -/
noncomputable def weightedResidualSketchMatrix (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) :
    Matrix (Fin Q) (Fin M) ℝ :=
  Matrix.diagonal (fun q ↦ Real.sqrt (wQ q)) * quadratureResidualMatrix xQ ψ

theorem weightedResidualSketchMatrix_def (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) :
    weightedResidualSketchMatrix xQ wQ ψ =
      Matrix.diagonal (fun q ↦ Real.sqrt (wQ q)) * quadratureResidualMatrix xQ ψ := by rfl

/-- Algebraic factorization `G_Q = Ψ_Q^⊤ diag(wQ) Ψ_Q`. -/
theorem quadratureGram_eq_transpose_mul_diagonal_mul (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) :
    quadratureGram xQ wQ ψ =
      (quadratureResidualMatrix xQ ψ)ᵀ * Matrix.diagonal wQ * quadratureResidualMatrix xQ ψ := by
  ext m₁ m₂
  simp only [quadratureGram_def, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, quadratureResidualMatrix_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end

section

variable {d s M Q : ℕ} (xQ : Fin Q → EuclideanSpace ℝ (Fin d)) {wQ : Fin Q → ℝ}
  (hwQ : ∀ q, 0 ≤ wQ q)

include hwQ

/-- For nonnegative quadrature weights `wQ q ≥ 0`, `quadratureGram xQ wQ ψ` is positive
semidefinite. -/
theorem posSemidef_quadratureGram (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) :
    (quadratureGram xQ wQ ψ).PosSemidef := by
  rw [quadratureGram_def]
  exact Matrix.posSemidef_sum _ fun q _ ↦
    (Matrix.posSemidef_vecMulVec_self_star (ψ (xQ q))).smul (hwQ q)

/-- For nonnegative quadrature weights `wQ q ≥ 0`, `systemQuadratureGram xQ wQ Ψ` is positive
semidefinite. -/
theorem posSemidef_systemQuadratureGram (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ) :
    (systemQuadratureGram xQ wQ Ψ).PosSemidef := by
  rw [systemQuadratureGram_def]
  exact Matrix.posSemidef_sum _ fun q _ ↦ by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self (Ψ (xQ q))).smul (hwQ q)

/-- When `∀ q, 0 ≤ wQ q` and `∑ q, wQ q = 1`, `weightedDiracMeasure xQ wQ` is a probability
measure. -/
theorem isProbabilityMeasure_weightedDiracMeasure (hsum : ∑ q : Fin Q, wQ q = 1) :
    IsProbabilityMeasure (weightedDiracMeasure xQ wQ) := ⟨by
  rw [weightedDiracMeasure_def, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ,
    tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ hwQ q), hsum, ENNReal.ofReal_one]⟩

/-- Integration against `weightedDiracMeasure xQ wQ` equals the finite weighted sum when
`∀ q, 0 ≤ wQ q`. -/
theorem integral_weightedDiracMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : EuclideanSpace ℝ (Fin d) → E) :
    ∫ x, f x ∂(weightedDiracMeasure xQ wQ) = ∑ q : Fin Q, wQ q • f (xQ q) := by
  rw [weightedDiracMeasure_def, ← Measure.sum_fintype,
    integral_sum_measure (integrable_sum_measure
      (fun q ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne)
      (hasSum_fintype _).summable), tsum_fintype]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hwQ q)]

/-- Equivalence `quadratureGram xQ wQ ψ = residualGram ψ (weightedDiracMeasure xQ wQ)`. -/
theorem quadratureGram_eq_residualGram (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) :
    quadratureGram xQ wQ ψ = residualGram ψ (weightedDiracMeasure xQ wQ) := by
  rw [residualGram_def, integral_weightedDiracMeasure xQ hwQ, quadratureGram_def]

/-- Equivalence `systemQuadratureGram xQ wQ Ψ = systemGram Ψ (weightedDiracMeasure xQ wQ)`. -/
theorem systemQuadratureGram_eq_systemGram
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ) :
    systemQuadratureGram xQ wQ Ψ = systemGram Ψ (weightedDiracMeasure xQ wQ) := by
  rw [systemGram_def, integral_weightedDiracMeasure xQ hwQ, systemQuadratureGram_def]

/-- Sketch factorization `G_Q = R_Q^⊤ R_Q` for `wQ q ≥ 0`. -/
theorem quadratureGram_eq_transpose_mul_self (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) :
    quadratureGram xQ wQ ψ =
      (weightedResidualSketchMatrix xQ wQ ψ)ᵀ * weightedResidualSketchMatrix xQ wQ ψ := by
  have hsq : Matrix.diagonal (fun q ↦ Real.sqrt (wQ q)) *
      Matrix.diagonal (fun q ↦ Real.sqrt (wQ q)) = Matrix.diagonal wQ := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext q; exact Real.mul_self_sqrt (hwQ q)
  rw [quadratureGram_eq_transpose_mul_diagonal_mul, weightedResidualSketchMatrix_def,
    Matrix.transpose_mul, Matrix.diagonal_transpose, ← hsq]
  simp only [Matrix.mul_assoc]

end

end ReferenceQuadrature

end Papers.arxiv_2607_13382
