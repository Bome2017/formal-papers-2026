module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Enrique Aguilar, David Kohns,
   Eric Yanchenko, Shonosuke Sugasawa, Kaoru Irie, Aki Vehtari, and Paul-Christian Bürkner,
   "Proximal R2 Priors for Structured Variance Allocation", arXiv:2610.38879 (v1),
   https://arxiv.org/abs/2610.38879. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38879.PriorMassBound

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

/-!
# Armagan--Dunson--Lee Posterior Consistency Criterion and Strong Posterior Consistency

Formalizes the triangular-array Armagan--Dunson--Lee posterior consistency criterion (`lem:adl`)
and strong posterior consistency (`thm:consistency`) of
*Proximal R2 Priors for Structured Variance Allocation* (`arXiv:2610.38879v1`, Section 4.2 and
Appendix C.2).

## Main results

- `Papers.«arxiv-2610.38879».projMatrix`: orthogonal projection matrix
  `Z (Zᵀ Z)⁻¹ Zᵀ` onto the column space of `Z`, together with symmetry, idempotency,
  rank bound `≤ d`, and `{0, 1}` spectrum under full column rank.
- `Papers.«arxiv-2610.38879».armaganDunsonLee_posterior_consistency` (`lem:adl`):
  almost-sure posterior consistency in growing-dimensional Gaussian linear regression whenever
  `dₙ / n → 0`, `DesignAsmp` holds, and shrinking small-ball prior mass decays strictly slower
  than `exp (-c n)` for admissible `(Δ, c)`.
- `Papers.«arxiv-2610.38879».strong_posterior_consistency` (`thm:consistency`):
  strong posterior consistency for `proxR2ArrayPrior` under `DimAsmp`--`StrictFeasibilityAsmp`,
  uniformly over any sequence of positive smoothing parameters `λₙ > 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2610_38879

section ProjectionMatrixHelpers

/-- Orthogonal projection matrix `Z (Zᵀ Z)⁻¹ Zᵀ` onto the column space of `Z`. -/
def projMatrix {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Z * (gramMatrix Z)⁻¹ * Zᵀ

/-- Definitional unfolding of `projMatrix`. -/
theorem projMatrix_def {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) :
    projMatrix Z = Z * (gramMatrix Z)⁻¹ * Zᵀ := (rfl)

/-- `projMatrix Z` is symmetric (Hermitian). -/
theorem projMatrix_isHermitian {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) :
    (projMatrix Z).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, projMatrix_def,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, gramMatrix_transpose, Matrix.mul_assoc]

/-- Under full column rank (`IsUnit (gramMatrix Z).det`), `projMatrix Z` is idempotent. -/
theorem projMatrix_mul_self {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (hZ : IsUnit (gramMatrix Z).det) :
    projMatrix Z * projMatrix Z = projMatrix Z := by
  rw [projMatrix_def]
  calc (Z * (gramMatrix Z)⁻¹ * Zᵀ) * (Z * (gramMatrix Z)⁻¹ * Zᵀ)
      = Z * ((gramMatrix Z)⁻¹ * (Zᵀ * Z)) * (gramMatrix Z)⁻¹ * Zᵀ := by
        simp only [Matrix.mul_assoc]
    _ = Z * (1 : Matrix (Fin d) (Fin d) ℝ) * (gramMatrix Z)⁻¹ * Zᵀ := by
        rw [← gramMatrix_def, Matrix.nonsing_inv_mul _ hZ]
    _ = Z * (gramMatrix Z)⁻¹ * Zᵀ := by simp

/-- Under full column rank, `projMatrix Z` fixes every vector in the column space of `Z`. -/
theorem projMatrix_mul_eq {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (hZ : IsUnit (gramMatrix Z).det) :
    projMatrix Z * Z = Z := by
  rw [projMatrix_def, Matrix.mul_assoc, Matrix.mul_assoc, ← gramMatrix_def,
    Matrix.nonsing_inv_mul _ hZ, Matrix.mul_one]

/-- The rank of `projMatrix Z` is at most `d`. -/
theorem projMatrix_rank_le {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) :
    (projMatrix Z).rank ≤ d := by
  rw [projMatrix_def, Matrix.mul_assoc]
  exact (Matrix.rank_mul_le_left Z ((gramMatrix Z)⁻¹ * Zᵀ)).trans (Matrix.rank_le_width Z)

private lemma projMatrix_toEuclideanLin_mul {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (hZ : IsUnit (gramMatrix Z).det) (u : EuclideanSpace ℝ (Fin d)) :
    (projMatrix Z).toEuclideanLin (Z.toEuclideanLin u) = Z.toEuclideanLin u := by
  apply WithLp.ofLp_injective 2
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, projMatrix_mul_eq Z hZ]

private lemma projMatrix_norm_sq_eq_inner {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (hZ : IsUnit (gramMatrix Z).det) (x : EuclideanSpace ℝ (Fin n)) :
    ‖(projMatrix Z).toEuclideanLin x‖ ^ 2 = ⟪x, (projMatrix Z).toEuclideanLin x⟫ := by
  rw [← real_inner_self_eq_norm_sq,
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (projMatrix_isHermitian Z)]
  congr 1
  apply WithLp.ofLp_injective 2
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, projMatrix_mul_self Z hZ]

private lemma projMatrix_eigenvalues_zero_or_one {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (hZ : IsUnit (gramMatrix Z).det) (i : Fin n) :
    (projMatrix_isHermitian Z).eigenvalues i = 0 ∨
      (projMatrix_isHermitian Z).eigenvalues i = 1 := by
  let hP := projMatrix_isHermitian Z
  have hv1 : (projMatrix Z).toEuclideanLin (hP.eigenvectorBasis i) =
      hP.eigenvalues i • hP.eigenvectorBasis i :=
    hP.toEuclideanLin_eigenvectorBasis i
  have hv2 : (projMatrix Z).toEuclideanLin
      ((projMatrix Z).toEuclideanLin (hP.eigenvectorBasis i)) =
      (projMatrix Z).toEuclideanLin (hP.eigenvectorBasis i) := by
    apply WithLp.ofLp_injective 2
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, projMatrix_mul_self Z hZ]
  rw [hv1, map_smul, hv1, smul_smul] at hv2
  have hsq : hP.eigenvalues i * hP.eigenvalues i = hP.eigenvalues i := by
    have hinner := congrArg (fun w ↦ ⟪hP.eigenvectorBasis i, w⟫) hv2
    have hnorm : ‖hP.eigenvectorBasis i‖ = 1 := hP.eigenvectorBasis.norm_eq_one i
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm,
      one_pow, mul_one, mul_one] at hinner
    exact hinner
  rcases mul_eq_zero.mp (by linarith : hP.eigenvalues i * (hP.eigenvalues i - 1) = 0) with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

end ProjectionMatrixHelpers

section GaussianProjectionTail

private lemma multivariateGaussian_smul_one_eq_map {n : ℕ} {σSq : ℝ} (hσ : 0 < σSq) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (σSq • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun z ↦ Real.sqrt σSq • z) := by
  have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one 0 (Real.sqrt σSq)
  simp only [zero_add, smul_zero, Real.sq_sqrt hσ.le,
    ProbabilityTheory.multivariateGaussian_zero_one] at hmap
  exact hmap.symm

private lemma projMatrix_quad_mgf_bound {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (hZ : IsUnit (gramMatrix Z).det) {σSq : ℝ} (hσ : 0 < σSq)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → EuclideanSpace ℝ (Fin n)}
    (hε : HasLaw ε (multivariateGaussian 0 (σSq • (1 : Matrix (Fin n) (Fin n) ℝ))) P) :
    let X : Ω → ℝ := fun ω ↦ ‖(projMatrix Z).toEuclideanLin (ε ω)‖ ^ 2
    let t : ℝ := 1 / (4 * σSq)
    Integrable (fun ω ↦ Real.exp (t * X ω)) P ∧ mgf X P t ≤ (2 : ℝ) ^ d := by
  intro X t
  let Pn := projMatrix Z
  let hPn := projMatrix_isHermitian Z
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪x, Pn.toEuclideanLin x⟫
  have hX_eq : X = f ∘ ε := by
    ext ω
    exact projMatrix_norm_sq_eq_inner Z hZ (ε ω)
  have hf_smul : ∀ z : EuclideanSpace ℝ (Fin n),
      f (Real.sqrt σSq • z) = σSq * f z := fun z ↦ by
    simp only [f, map_smul, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, Real.mul_self_sqrt hσ.le]
  have htf_smul : ∀ z : EuclideanSpace ℝ (Fin n),
      t * f (Real.sqrt σSq • z) = (1 / 4 : ℝ) * f z := fun z ↦ by
    rw [hf_smul]
    simp only [t]
    field_simp [hσ.ne']
  have heig_lt : ∀ j : Fin n, 2 * (1 / 4 : ℝ) * hPn.eigenvalues j < 1 := fun j ↦ by
    rcases projMatrix_eigenvalues_zero_or_one Z hZ j with h0 | h1 <;> linarith
  have hint_std : Integrable (fun z ↦ Real.exp ((1 / 4 : ℝ) * f z))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_stdGaussian_iff hPn
      (1 / 4)).mpr heig_lt
  have hgauss : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (σSq • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun z ↦ Real.sqrt σSq • z) :=
    multivariateGaussian_smul_one_eq_map hσ
  have hf_meas : Measurable f :=
    (continuous_id.inner Pn.toEuclideanLin.continuous_of_finiteDimensional).measurable
  have hexp_meas : Measurable (fun x ↦ Real.exp (t * f x)) :=
    (hf_meas.const_mul t).exp
  have hsmul_meas : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt σSq • z) :=
    (continuous_const_smul (Real.sqrt σSq)).measurable
  have hint_mv : Integrable (fun x ↦ Real.exp (t * f x))
      (multivariateGaussian 0 (σSq • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
    rw [hgauss, integrable_map_measure hexp_meas.aestronglyMeasurable hsmul_meas.aemeasurable]
    simpa only [Function.comp_def, htf_smul] using hint_std
  have hint_P : Integrable (fun ω ↦ Real.exp (t * X ω)) P := by
    rw [hX_eq]
    have hcomp : Integrable ((fun x ↦ Real.exp (t * f x)) ∘ ε) P ↔
        Integrable (fun x ↦ Real.exp (t * f x)) (P.map ε) :=
      (integrable_map_measure hexp_meas.aestronglyMeasurable hε.aemeasurable).symm
    exact hcomp.mpr (by rwa [hε.map_eq])
  refine ⟨hint_P, ?_⟩
  have hmgf_eq : mgf X P t = mgf f (stdGaussian (EuclideanSpace ℝ (Fin n))) (1 / 4) := by
    have h1 : ∫ ω, Real.exp (t * f (ε ω)) ∂P = ∫ x, Real.exp (t * f x) ∂(P.map ε) :=
      (integral_map hε.aemeasurable hexp_meas.aestronglyMeasurable).symm
    have h2 :
        ∫ x, Real.exp (t * f x)
            ∂((stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun z ↦ Real.sqrt σSq • z)) =
          ∫ z, Real.exp (t * f (Real.sqrt σSq • z))
            ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) :=
      integral_map hsmul_meas.aemeasurable hexp_meas.aestronglyMeasurable
    rw [mgf, mgf, hX_eq]
    simp only [Function.comp_apply]
    rw [h1, hε.map_eq, hgauss, h2]
    simp_rw [htf_smul]
  rw [hmgf_eq, TauCeti.Probability.mgf_inner_toEuclideanLin_stdGaussian hPn heig_lt]
  have hprod_filter :
      ∏ j : Fin n, (1 - 2 * (1 / 4 : ℝ) * hPn.eigenvalues j) ^ (-1 / 2 : ℝ) =
        ∏ j ∈ Finset.univ.filter (fun j ↦ hPn.eigenvalues j ≠ 0),
          (1 - 2 * (1 / 4 : ℝ) * hPn.eigenvalues j) ^ (-1 / 2 : ℝ) := by
    symm
    refine Finset.prod_filter_of_ne fun j _ hne ↦ ?_
    by_cases hj0 : hPn.eigenvalues j = 0
    · exact False.elim (hne (by simp [hj0]))
    · exact hj0
  rw [hprod_filter]
  have hterm_le : ∀ j ∈ Finset.univ.filter (fun j ↦ hPn.eigenvalues j ≠ 0),
      (1 - 2 * (1 / 4 : ℝ) * hPn.eigenvalues j) ^ (-1 / 2 : ℝ) ≤ (2 : ℝ) := fun j hj ↦ by
    have hj_ne : hPn.eigenvalues j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hj_one : hPn.eigenvalues j = 1 :=
      (projMatrix_eigenvalues_zero_or_one Z hZ j).resolve_left hj_ne
    rw [hj_one]
    have hhalf : (1 - 2 * (1 / 4 : ℝ) * 1) ^ (-1 / 2 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show 1 - 2 * (1 / 4 : ℝ) * 1 = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two]
      congr 1; norm_num
    rw [hhalf]
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_one 2)
  have hprod_le :
      ∏ j ∈ Finset.univ.filter (fun j ↦ hPn.eigenvalues j ≠ 0),
          (1 - 2 * (1 / 4 : ℝ) * hPn.eigenvalues j) ^ (-1 / 2 : ℝ) ≤
        ∏ _j ∈ Finset.univ.filter (fun j ↦ hPn.eigenvalues j ≠ 0), (2 : ℝ) :=
    Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (by linarith [heig_lt j]) _) hterm_le
  refine hprod_le.trans ?_
  rw [Finset.prod_const]
  have hcard_le : (Finset.univ.filter (fun j ↦ hPn.eigenvalues j ≠ 0)).card ≤ d := by
    calc (Finset.univ.filter (fun j ↦ hPn.eigenvalues j ≠ 0)).card
        = Fintype.card {j // hPn.eigenvalues j ≠ 0} := (Fintype.card_subtype _).symm
      _ = Pn.rank := hPn.rank_eq_card_non_zero_eigs.symm
      _ ≤ d := projMatrix_rank_le Z
  exact pow_le_pow_right₀ one_le_two hcard_le

private lemma ae_eventually_proj_norm_le {d : ℕ → ℕ}
    {Z : ∀ n, Matrix (Fin n) (Fin (d n)) ℝ} {Λmin Λmax σSq δ : ℝ}
    (hd_div : Tendsto (fun n ↦ (d n : ℝ) / n) atTop (nhds 0))
    (hdes : DesignAsmp d Z Λmin Λmax) (hσ : 0 < σSq) (hδ : 0 < δ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ∀ n, Ω → EuclideanSpace ℝ (Fin n)}
    (hε : ∀ n, HasLaw (ε n) (multivariateGaussian 0 (σSq • (1 : Matrix (Fin n) (Fin n) ℝ))) P) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ‖(projMatrix (Z n)).toEuclideanLin (ε n ω)‖ ≤ δ * Real.sqrt n := by
  let t : ℝ := 1 / (4 * σSq)
  have ht_pos : 0 < t := by positivity
  let κ : ℝ := t * δ ^ 2 / 2
  have hκ_pos : 0 < κ := by positivity
  have hdn_ev : ∀ᶠ n : ℕ in atTop, Real.log 2 * ((d n : ℝ) / n) ≤ κ := by
    have htend : Tendsto (fun n : ℕ ↦ Real.log 2 * ((d n : ℝ) / n)) atTop (nhds 0) := by
      simpa only [mul_zero] using hd_div.const_mul (Real.log 2)
    exact (htend.eventually (gt_mem_nhds hκ_pos)).mono fun _n hn ↦ hn.le
  have hgood_ev : ∀ᶠ n : ℕ in atTop,
      IsUnit (gramMatrix (Z n)).det ∧ 1 ≤ n ∧ Real.log 2 * ((d n : ℝ) / n) ≤ κ := by
    filter_upwards [posDef_gramMatrix_of_designAsmp hdes, eventually_ge_atTop 1, hdn_ev]
      with n hgram hn1 hd
    exact ⟨hgram.2, hn1, hd⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hgood_ev
  let bad : ℕ → Set Ω := fun n ↦
    if N₀ ≤ n then {ω | δ ^ 2 * (n : ℝ) ≤ ‖(projMatrix (Z n)).toEuclideanLin (ε n ω)‖ ^ 2}
    else ∅
  have hbad_mem : ∀ n : ℕ, N₀ ≤ n →
      bad n = {ω | δ ^ 2 * (n : ℝ) ≤ ‖(projMatrix (Z n)).toEuclideanLin (ε n ω)‖ ^ 2} :=
    fun _n hn ↦ ite_eq_left hn
  have hbad_bound : ∀ n : ℕ, P (bad n) ≤ ENNReal.ofReal (Real.exp (-κ * (n : ℝ))) := fun n ↦ by
    by_cases hn : N₀ ≤ n
    · obtain ⟨hZ_unit, hn1, hdn_le⟩ := hN₀ n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      let X : Ω → ℝ := fun ω ↦ ‖(projMatrix (Z n)).toEuclideanLin (ε n ω)‖ ^ 2
      have hmgf := projMatrix_quad_mgf_bound (Z n) hZ_unit hσ (hε n)
      have hchernoff := measure_ge_le_exp_mul_mgf (μ := P) (X := X)
        (δ ^ 2 * (n : ℝ)) ht_pos.le hmgf.1
      have hexp_le : Real.exp (-t * (δ ^ 2 * (n : ℝ))) * mgf X P t ≤
          Real.exp (-κ * (n : ℝ)) := by
        have h2d : (2 : ℝ) ^ d n = Real.exp (Real.log 2 * (d n : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, mul_comm]
        have hmul_le : Real.exp (-t * (δ ^ 2 * (n : ℝ))) * mgf X P t ≤
            Real.exp (-t * (δ ^ 2 * (n : ℝ))) * Real.exp (Real.log 2 * (d n : ℝ)) := by
          rw [← h2d]
          exact mul_le_mul_of_nonneg_left hmgf.2 (Real.exp_pos _).le
        refine hmul_le.trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        have hd_mul : Real.log 2 * (d n : ℝ) ≤ κ * (n : ℝ) := by
          calc Real.log 2 * (d n : ℝ) = (Real.log 2 * ((d n : ℝ) / n)) * (n : ℝ) := by
                field_simp [hn_pos.ne']
            _ ≤ κ * (n : ℝ) := mul_le_mul_of_nonneg_right hdn_le hn_pos.le
        linarith [show -t * (δ ^ 2 * (n : ℝ)) + Real.log 2 * (d n : ℝ) =
          -(2 * κ) * (n : ℝ) + Real.log 2 * (d n : ℝ) by simp only [κ]; ring]
      have hreal_le : P.real (bad n) ≤ Real.exp (-κ * (n : ℝ)) := by
        rw [hbad_mem n hn]
        exact hchernoff.trans hexp_le
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (bad n))]
      exact ENNReal.ofReal_le_ofReal (by simpa only [Measure.real] using hreal_le)
    · rw [show bad n = ∅ from ite_eq_right hn]
      simp
  have hsummable : Summable (fun n : ℕ ↦ Real.exp (-κ * (n : ℝ))) := by
    have heq : (fun n : ℕ ↦ Real.exp (-κ * (n : ℝ))) = fun n : ℕ ↦ (Real.exp (-κ)) ^ n := by
      ext n; rw [← Real.exp_nat_mul, mul_comm]
    rw [heq]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hκ_pos))
  have htsum_ne_top : ∑' n : ℕ, P (bad n) ≠ ⊤ := by
    have hle : ∑' n : ℕ, P (bad n) ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-κ * (n : ℝ))) :=
      tsum_le_tsum hbad_bound
    exact ne_top_of_le_ne_top hsummable.tsum_ofReal_ne_top hle
  filter_upwards [ae_eventually_notMem htsum_ne_top] with ω hω
  filter_upwards [hω, eventually_ge_atTop N₀] with n hn_not hn_ge
  rw [hbad_mem n hn_ge] at hn_not
  simp only [Set.mem_ofPred_eq, not_le] at hn_not
  have hsq_le : ‖(projMatrix (Z n)).toEuclideanLin (ε n ω)‖ ^ 2 ≤ (δ * Real.sqrt n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact hn_not.le
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ.le (Real.sqrt_nonneg n))).mp hsq_le

end GaussianProjectionTail

section ConsistencyTheorems

/-- **Armagan--Dunson--Lee posterior consistency criterion (`lem:adl`)**:
if `dₙ / n → 0`, `DesignAsmp d Z Λmin Λmax` holds, and for an admissible `(Δ, c)` the prior
places at least `exp (-c n)` mass on shrinking Euclidean balls around `βₙ*`, then the Gaussian
regression posterior concentrates around `βₙ*` almost surely. -/
theorem armaganDunsonLee_posterior_consistency
    {d : ℕ → ℕ} {Z : ∀ n, Matrix (Fin n) (Fin (d n)) ℝ}
    {βStar : ∀ n, EuclideanSpace ℝ (Fin (d n))}
    {Λmin Λmax σSq ε₀ ρ Δ c : ℝ}
    (hd_div : Tendsto (fun n ↦ (d n : ℝ) / n) atTop (nhds 0))
    (hdes : DesignAsmp d Z Λmin Λmax) (hσ : 0 < σSq)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ∀ n, Ω → EuclideanSpace ℝ (Fin n)}
    (hε : ∀ n, HasLaw (ε n) (multivariateGaussian 0 (σSq • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (Q : ∀ n, Measure (EuclideanSpace ℝ (Fin (d n))))
    [∀ n, IsProbabilityMeasure (Q n)]
    (hε₀ : 0 < ε₀) (hρ : 0 < ρ)
    (hΔ : 0 < Δ ∧ Δ < ε₀ ^ 2 * Λmin ^ 2 / (48 * Λmax ^ 2))
    (hc : 0 < c ∧ c < ε₀ ^ 2 * Λmin ^ 2 / (32 * σSq) - 3 * Δ * Λmax ^ 2 / (2 * σSq))
    (hQ : ∀ᶠ n : ℕ in atTop,
      Real.exp (-c * (n : ℝ)) < (Q n).real {β | ‖β - βStar n‖ < Δ * (n : ℝ) ^ (-ρ / 2)}) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ (gaussianRegPosterior (Z n) ((Z n).toEuclideanLin (βStar n) + ε n ω) σSq
        (Q n)).real {β | ε₀ < ‖β - βStar n‖})
      atTop (nhds 0) := by
  have hΛmin : 0 < Λmin := hdes.1
  have hΛmax : 0 < Λmax := lt_of_lt_of_le hΛmin hdes.2.1
  let δ : ℝ := ε₀ * Λmin / 4
  have hδ_pos : 0 < δ := by positivity
  let rate : ℝ := ε₀ ^ 2 * Λmin ^ 2 / (4 * σSq)
  have hc_lt_32 : c < ε₀ ^ 2 * Λmin ^ 2 / (32 * σSq) := by
    have hpen_pos : 0 < 3 * Δ * Λmax ^ 2 / (2 * σSq) := by
      have hΔ_pos := hΔ.1
      positivity
    linarith [hc.2]
  have hgap_pos : 0 < rate - c := by
    have h32_le : ε₀ ^ 2 * Λmin ^ 2 / (32 * σSq) ≤ rate := by
      simp only [rate]
      have hnum_nn : 0 ≤ ε₀ ^ 2 * Λmin ^ 2 := by positivity
      exact div_le_div_of_nonneg_left hnum_nn (by positivity) (by linarith)
    linarith
  let gap : ℝ := rate - c
  let rSeq : ℕ → ℝ := fun n ↦ Δ * (n : ℝ) ^ (-ρ / 2)
  let ηSeq : ℕ → ℝ := fun n ↦ (2 * δ * Λmax * rSeq n + Λmax ^ 2 * rSeq n ^ 2) / (2 * σSq)
  have hr_tend : Tendsto rSeq atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-ρ / 2)) atTop (nhds 0) := by
      simpa only [Function.comp_def, neg_div] using
        (tendsto_rpow_neg_atTop (half_pos hρ)).comp tendsto_natCast_atTop_atTop
    simpa only [rSeq, mul_zero] using hpow.const_mul Δ
  have hη_tend : Tendsto ηSeq atTop (nhds 0) := by
    have hnum : Tendsto (fun n ↦ 2 * δ * Λmax * rSeq n + Λmax ^ 2 * rSeq n ^ 2) atTop (nhds 0) := by
      simpa using ((hr_tend.const_mul (2 * δ * Λmax)).add
        ((hr_tend.pow 2).const_mul (Λmax ^ 2)))
    simpa only [ηSeq, zero_div] using hnum.div_const (2 * σSq)
  have hη_ev : ∀ᶠ n in atTop, ηSeq n ≤ gap / 2 :=
    (hη_tend.eventually (gt_mem_nhds (half_pos hgap_pos))).mono fun _n hn ↦ hn.le
  filter_upwards [ae_eventually_proj_norm_le hd_div hdes hσ hδ_pos hε] with ω hω_proj
  refine squeeze_zero' (g := fun n : ℕ ↦ Real.exp (-(gap / 2) * (n : ℝ)))
    (Eventually.of_forall fun _n ↦ ENNReal.toReal_nonneg) ?_ ?_
  · filter_upwards [hω_proj, hdes.2.2, posDef_gramMatrix_of_designAsmp hdes, hQ, hη_ev,
        eventually_ge_atTop 1] with n hproj hray hgram hQn hη_le hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    let y : EuclideanSpace ℝ (Fin n) := (Z n).toEuclideanLin (βStar n) + ε n ω
    let An : Set (EuclideanSpace ℝ (Fin (d n))) := {β | ε₀ < ‖β - βStar n‖}
    let Bn : Set (EuclideanSpace ℝ (Fin (d n))) := {β | ‖β - βStar n‖ < rSeq n}
    have hAn_meas : MeasurableSet An :=
      measurableSet_lt measurable_const (continuous_id.sub continuous_const).norm.measurable
    have hBn_meas : MeasurableSet Bn :=
      measurableSet_lt (continuous_id.sub continuous_const).norm.measurable measurable_const
    let K : ℝ≥0∞ := ENNReal.ofReal (Real.exp (‖ε n ω‖ ^ 2 / (2 * σSq)))
    have hK0 : K ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hKtop : K ≠ ⊤ := ENNReal.ofReal_ne_top
    have hquad_id : ∀ β : EuclideanSpace ℝ (Fin (d n)),
        ‖ε n ω‖ ^ 2 - ‖y - (Z n).toEuclideanLin β‖ ^ 2 =
          2 * ⟪(projMatrix (Z n)).toEuclideanLin (ε n ω),
              (Z n).toEuclideanLin (β - βStar n)⟫ -
            ‖(Z n).toEuclideanLin (β - βStar n)‖ ^ 2 := fun β ↦ by
      let u := β - βStar n
      have hy_diff : y - (Z n).toEuclideanLin β = ε n ω - (Z n).toEuclideanLin u := by
        simp only [y, u, map_sub]
        abel
      have hsymm : ⟪ε n ω, (Z n).toEuclideanLin u⟫ =
          ⟪(projMatrix (Z n)).toEuclideanLin (ε n ω), (Z n).toEuclideanLin u⟫ := by
        conv_lhs => rw [← projMatrix_toEuclideanLin_mul (Z n) hgram.2 u]
        exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr (projMatrix_isHermitian (Z n)))
          (ε n ω) ((Z n).toEuclideanLin u) |>.symm
      rw [hy_diff, norm_sub_sq_real, hsymm]
      ring
    have hlik_eq : ∀ β : EuclideanSpace ℝ (Fin (d n)),
        K * ENNReal.ofReal (Real.exp (-‖y - (Z n).toEuclideanLin β‖ ^ 2 / (2 * σSq))) =
          ENNReal.ofReal (Real.exp
            ((‖ε n ω‖ ^ 2 - ‖y - (Z n).toEuclideanLin β‖ ^ 2) / (2 * σSq))) := fun β ↦ by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    have hnum_pt : ∀ β ∈ An,
        K * ENNReal.ofReal (Real.exp (-‖y - (Z n).toEuclideanLin β‖ ^ 2 / (2 * σSq))) ≤
          ENNReal.ofReal (Real.exp (-rate * (n : ℝ))) := fun β hβ ↦ by
      rw [hlik_eq β]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      rw [hquad_id β]
      let w := (Z n).toEuclideanLin (β - βStar n)
      have hw_lo : 4 * δ * Real.sqrt n ≤ ‖w‖ := by
        have h1 : Λmin * Real.sqrt n * ε₀ ≤ Λmin * Real.sqrt n * ‖β - βStar n‖ :=
          mul_le_mul_of_nonneg_left hβ.le (mul_nonneg hΛmin.le (Real.sqrt_nonneg n))
        have h2 : Λmin * Real.sqrt n * ‖β - βStar n‖ ≤ ‖w‖ := (hray (β - βStar n)).1
        calc 4 * δ * Real.sqrt n = Λmin * Real.sqrt n * ε₀ := by simp only [δ]; ring
          _ ≤ ‖w‖ := h1.trans h2
      have hcs : ⟪(projMatrix (Z n)).toEuclideanLin (ε n ω), w⟫ ≤ δ * Real.sqrt n * ‖w‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hproj (norm_nonneg w))
      have hquad_le : 2 * ⟪(projMatrix (Z n)).toEuclideanLin (ε n ω), w⟫ - ‖w‖ ^ 2 ≤
          -(1 / 2 : ℝ) * (ε₀ ^ 2 * Λmin ^ 2 * (n : ℝ)) := by
        have hprod : 2 * (δ * Real.sqrt n * ‖w‖) - ‖w‖ ^ 2 ≤ -(1 / 2 : ℝ) * ‖w‖ ^ 2 := by
          nlinarith [norm_nonneg w]
        have hw_sq : ε₀ ^ 2 * Λmin ^ 2 * (n : ℝ) ≤ ‖w‖ ^ 2 := by
          calc ε₀ ^ 2 * Λmin ^ 2 * (n : ℝ) = (4 * δ * Real.sqrt n) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hn_pos.le]; simp only [δ]; ring
            _ ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (by positivity) hw_lo 2
        linarith
      calc (2 * ⟪(projMatrix (Z n)).toEuclideanLin (ε n ω), w⟫ - ‖w‖ ^ 2) / (2 * σSq)
          ≤ (-(1 / 2 : ℝ) * (ε₀ ^ 2 * Λmin ^ 2 * (n : ℝ))) / (2 * σSq) :=
            div_le_div_of_nonneg_right hquad_le (by positivity)
        _ = -rate * (n : ℝ) := by simp only [rate]; ring
    have hnum_le :
        ∫⁻ β in An, K * ENNReal.ofReal (Real.exp (-‖y - (Z n).toEuclideanLin β‖ ^ 2 / (2 * σSq)))
          ∂(Q n) ≤ ENNReal.ofReal (Real.exp (-rate * (n : ℝ))) := by
      calc ∫⁻ β in An, K * ENNReal.ofReal
              (Real.exp (-‖y - (Z n).toEuclideanLin β‖ ^ 2 / (2 * σSq))) ∂(Q n)
          ≤ ∫⁻ _β in An, ENNReal.ofReal (Real.exp (-rate * (n : ℝ))) ∂(Q n) :=
            setLIntegral_mono' hAn_meas hnum_pt
        _ = ENNReal.ofReal (Real.exp (-rate * (n : ℝ))) * (Q n) An := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (Real.exp (-rate * (n : ℝ))) * 1 :=
            mul_le_mul_right prob_le_one _
        _ = ENNReal.ofReal (Real.exp (-rate * (n : ℝ))) := mul_one _
    have hden_pt : ∀ β ∈ Bn,
        ENNReal.ofReal (Real.exp (-ηSeq n * (n : ℝ))) ≤
          K * ENNReal.ofReal (Real.exp (-‖y - (Z n).toEuclideanLin β‖ ^ 2 / (2 * σSq))) :=
      fun β hβ ↦ by
        rw [hlik_eq β]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        rw [hquad_id β]
        let w := (Z n).toEuclideanLin (β - βStar n)
        have hw_hi : ‖w‖ ≤ Λmax * Real.sqrt n * rSeq n :=
          (hray (β - βStar n)).2.trans
            (mul_le_mul_of_nonneg_left hβ.le (mul_nonneg hΛmax.le (Real.sqrt_nonneg n)))
        have hcs : -(δ * Real.sqrt n * (Λmax * Real.sqrt n * rSeq n)) ≤
            ⟪(projMatrix (Z n)).toEuclideanLin (ε n ω), w⟫ := by
          have hneg := real_inner_le_norm (-((projMatrix (Z n)).toEuclideanLin (ε n ω))) w
          rw [inner_neg_left, norm_neg] at hneg
          have hmul : ‖(projMatrix (Z n)).toEuclideanLin (ε n ω)‖ * ‖w‖ ≤
              δ * Real.sqrt n * (Λmax * Real.sqrt n * rSeq n) :=
            mul_le_mul hproj hw_hi (norm_nonneg w) (mul_nonneg hδ_pos.le (Real.sqrt_nonneg n))
          linarith
        have hw_sq : ‖w‖ ^ 2 ≤ (Λmax * Real.sqrt n * rSeq n) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg w) hw_hi 2
        have hr_nn : 0 ≤ rSeq n := mul_nonneg hΔ.1.le (Real.rpow_nonneg hn_pos.le _)
        have hquad_ge : -(2 * δ * Λmax * rSeq n + Λmax ^ 2 * rSeq n ^ 2) * (n : ℝ) ≤
            2 * ⟪(projMatrix (Z n)).toEuclideanLin (ε n ω), w⟫ - ‖w‖ ^ 2 := by
          have hid : 2 * (δ * Real.sqrt n * (Λmax * Real.sqrt n * rSeq n)) +
              (Λmax * Real.sqrt n * rSeq n) ^ 2 =
              (2 * δ * Λmax * rSeq n + Λmax ^ 2 * rSeq n ^ 2) * (n : ℝ) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]
            calc 2 * (δ * Real.sqrt n * (Λmax * Real.sqrt n * rSeq n)) +
                  Λmax ^ 2 * (n : ℝ) * rSeq n ^ 2
                = 2 * δ * Λmax * rSeq n * (Real.sqrt n * Real.sqrt n) +
                  Λmax ^ 2 * rSeq n ^ 2 * (n : ℝ) := by ring
              _ = (2 * δ * Λmax * rSeq n + Λmax ^ 2 * rSeq n ^ 2) * (n : ℝ) := by
                  rw [Real.mul_self_sqrt hn_pos.le]; ring
          linarith
        calc -ηSeq n * (n : ℝ)
            = (-(2 * δ * Λmax * rSeq n + Λmax ^ 2 * rSeq n ^ 2) * (n : ℝ)) / (2 * σSq) := by
              simp only [ηSeq]; ring
          _ ≤ (2 * ⟪(projMatrix (Z n)).toEuclideanLin (ε n ω), w⟫ - ‖w‖ ^ 2) / (2 * σSq) :=
              div_le_div_of_nonneg_right hquad_ge (by positivity)
    have hden_le :
        ENNReal.ofReal (Real.exp (-(c + ηSeq n) * (n : ℝ))) ≤
          ∫⁻ β, K * ENNReal.ofReal (Real.exp (-‖y - (Z n).toEuclideanLin β‖ ^ 2 / (2 * σSq)))
            ∂(Q n) := by
      have hQn_enn : ENNReal.ofReal (Real.exp (-c * (n : ℝ))) ≤ (Q n) Bn := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top (Q n) Bn)]
        exact ENNReal.ofReal_le_ofReal (by simpa only [Measure.real] using hQn.le)
      calc ENNReal.ofReal (Real.exp (-(c + ηSeq n) * (n : ℝ)))
          = ENNReal.ofReal (Real.exp (-ηSeq n * (n : ℝ))) *
              ENNReal.ofReal (Real.exp (-c * (n : ℝ))) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2; ring
        _ ≤ ENNReal.ofReal (Real.exp (-ηSeq n * (n : ℝ))) * (Q n) Bn :=
            mul_le_mul_right hQn_enn _
        _ = ∫⁻ _β in Bn, ENNReal.ofReal (Real.exp (-ηSeq n * (n : ℝ))) ∂(Q n) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ β in Bn, K * ENNReal.ofReal
              (Real.exp (-‖y - (Z n).toEuclideanLin β‖ ^ 2 / (2 * σSq))) ∂(Q n) :=
            setLIntegral_mono' hBn_meas hden_pt
        _ ≤ ∫⁻ β, K * ENNReal.ofReal
              (Real.exp (-‖y - (Z n).toEuclideanLin β‖ ^ 2 / (2 * σSq))) ∂(Q n) :=
            setLIntegral_le_lintegral _ _
    rw [gaussianRegPosterior_real_eq_div (Z n) y hσ (Q n) hAn_meas K hK0 hKtop]
    have hdiv_enn :
        (∫⁻ β in An, K * ENNReal.ofReal
            (Real.exp (-‖y - (Z n).toEuclideanLin β‖ ^ 2 / (2 * σSq))) ∂(Q n)) /
          (∫⁻ β, K * ENNReal.ofReal
            (Real.exp (-‖y - (Z n).toEuclideanLin β‖ ^ 2 / (2 * σSq))) ∂(Q n)) ≤
          ENNReal.ofReal (Real.exp (-rate * (n : ℝ))) /
            ENNReal.ofReal (Real.exp (-(c + ηSeq n) * (n : ℝ))) :=
      ENNReal.div_le_div hnum_le hden_le
    have hdiv_ne_top :
        ENNReal.ofReal (Real.exp (-rate * (n : ℝ))) /
          ENNReal.ofReal (Real.exp (-(c + ηSeq n) * (n : ℝ))) ≠ ⊤ :=
      ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hreal_bound :
        ((∫⁻ β in An, K * ENNReal.ofReal
            (Real.exp (-‖y - (Z n).toEuclideanLin β‖ ^ 2 / (2 * σSq))) ∂(Q n)) /
          (∫⁻ β, K * ENNReal.ofReal
            (Real.exp (-‖y - (Z n).toEuclideanLin β‖ ^ 2 / (2 * σSq))) ∂(Q n))).toReal ≤
          Real.exp (-rate * (n : ℝ) - -(c + ηSeq n) * (n : ℝ)) := by
      refine (ENNReal.toReal_mono hdiv_ne_top hdiv_enn).trans_eq ?_
      rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_sub]
    refine hreal_bound.trans (Real.exp_le_exp.mpr ?_)
    have hsub : -rate * (n : ℝ) - -(c + ηSeq n) * (n : ℝ) = -(gap - ηSeq n) * (n : ℝ) := by
      simp only [gap]; ring
    rw [hsub]
    exact mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
  · have hpow_eq : (fun n : ℕ ↦ Real.exp (-(gap / 2) * (n : ℝ))) =
        fun n : ℕ ↦ (Real.exp (-(gap / 2))) ^ n := by
      ext n; rw [← Real.exp_nat_mul, mul_comm]
    rw [hpow_eq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))

/-- **Strong posterior consistency (`thm:consistency`)**:
under `DimAsmp`--`StrictFeasibilityAsmp` and `0 < σ²`, for any sequence of positive smoothing
parameters `λₙ > 0` and any `ε₀ > 0`, the marginal Prox-R2 posterior concentrates on
`{β | ‖β - βₙ*‖ ≤ ε₀}` almost surely under the triangular-array sampling law. -/
theorem strong_posterior_consistency
    {d m : ℕ → ℕ} {Z : ∀ n, Matrix (Fin n) (Fin (d n)) ℝ}
    {βStar μEta : ∀ n, EuclideanSpace ℝ (Fin (d n))}
    {SigmaEta : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    {G : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n))}
    {Λmin Λmax Mβ a b Mμ σL σU Mη σSq : ℝ}
    (hdim : DimAsmp d) (hdes : DesignAsmp d Z Λmin Λmax)
    (htruth : BoundedTruthAsmp d βStar Mβ)
    (hhyper : HyperAsmp d μEta SigmaEta a b Mμ σL σU)
    (hfeas : StrictFeasibilityAsmp d m G Mη)
    (hσ : 0 < σSq)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ∀ n, Ω → EuclideanSpace ℝ (Fin n)}
    (hε : ∀ n, HasLaw (ε n) (multivariateGaussian 0 (σSq • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ (gaussianRegPosterior (Z n) ((Z n).toEuclideanLin (βStar n) + ε n ω) σSq
        (proxR2ArrayPrior d m Z μEta SigmaEta G a b σSq lam n)).real
          {β | ε₀ < ‖β - βStar n‖})
      atTop (nhds 0) := by
  have hΛmin : 0 < Λmin := hdes.1
  have hΛmax : 0 < Λmax := lt_of_lt_of_le hΛmin hdes.2.1
  let Δ : ℝ := ε₀ ^ 2 * Λmin ^ 2 / (96 * Λmax ^ 2)
  have hΔ_pos : 0 < Δ := by positivity
  have hΔ : 0 < Δ ∧ Δ < ε₀ ^ 2 * Λmin ^ 2 / (48 * Λmax ^ 2) := by
    refine ⟨hΔ_pos, ?_⟩
    simp only [Δ]
    exact div_lt_div_of_pos_left (by positivity) (by positivity)
      (by nlinarith [sq_pos_of_pos hΛmax])
  let c : ℝ := ε₀ ^ 2 * Λmin ^ 2 / (128 * σSq)
  have hc_pos : 0 < c := by positivity
  have hc : 0 < c ∧ c < ε₀ ^ 2 * Λmin ^ 2 / (32 * σSq) - 3 * Δ * Λmax ^ 2 / (2 * σSq) := by
    refine ⟨hc_pos, ?_⟩
    have hrhs : ε₀ ^ 2 * Λmin ^ 2 / (32 * σSq) - 3 * Δ * Λmax ^ 2 / (2 * σSq) =
        ε₀ ^ 2 * Λmin ^ 2 / (64 * σSq) := by
      simp only [Δ]
      field_simp [hΛmax.ne', hσ.ne']
      ring
    rw [hrhs]
    simp only [c]
    exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  obtain ⟨CΔ, hCΔ⟩ := proxR2ArrayPrior_smallBall_lower_bound hdim hdes htruth hhyper hfeas hσ hΔ_pos
  have hsmall_ev : ∀ᶠ n in atTop, CΔ * ((d n : ℝ) * Real.log n / n) < c := by
    have htend : Tendsto (fun n ↦ CΔ * ((d n : ℝ) * Real.log n / n)) atTop (nhds 0) := by
      simpa only [mul_zero] using hdim.2.const_mul CΔ
    exact htend.eventually (gt_mem_nhds hc_pos)
  have hQ : ∀ᶠ n : ℕ in atTop,
      Real.exp (-c * (n : ℝ)) <
        (proxR2ArrayPrior d m Z μEta SigmaEta G a b σSq lam n).real
          {β | ‖β - βStar n‖ < Δ * (n : ℝ) ^ (-(1 : ℝ) / 2)} := by
    filter_upwards [hCΔ, hsmall_ev, eventually_ge_atTop 1] with n hn hsmall hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    obtain ⟨hpos, hlog_le⟩ := hn lam hlam
    have hlog_le' :
        -Real.log ((proxR2ArrayPrior d m Z μEta SigmaEta G a b σSq lam n).real
          {β | ‖β - βStar n‖ < Δ * (n : ℝ) ^ (-(1 : ℝ) / 2)}) ≤
          CΔ * (d n : ℝ) * Real.log n := by
      simpa only [neg_div] using hlog_le
    have hbound : CΔ * (d n : ℝ) * Real.log n < c * (n : ℝ) :=
      (div_lt_iff₀ hn_pos).mp (by simpa only [← mul_div_assoc, ← mul_assoc] using hsmall)
    have hneg_lt : -c * (n : ℝ) <
        Real.log ((proxR2ArrayPrior d m Z μEta SigmaEta G a b σSq lam n).real
          {β | ‖β - βStar n‖ < Δ * (n : ℝ) ^ (-(1 : ℝ) / 2)}) := by
      linarith
    have hpos' : 0 < (proxR2ArrayPrior d m Z μEta SigmaEta G a b σSq lam n).real
        {β | ‖β - βStar n‖ < Δ * (n : ℝ) ^ (-(1 : ℝ) / 2)} := by
      simpa only [neg_div] using hpos
    rw [← Real.exp_log hpos']
    exact Real.exp_lt_exp.mpr hneg_lt
  have _ : ∀ n, IsProbabilityMeasure (proxR2ArrayPrior d m Z μEta SigmaEta G a b σSq lam n) :=
    fun n ↦ isProbabilityMeasure_proxR2ArrayPrior d m Z μEta SigmaEta G
      hhyper.1 hhyper.2.1 σSq n (hlam n)
  exact armaganDunsonLee_posterior_consistency (tendsto_dim_div_atTop_of_dimAsmp hdim)
    hdes hσ hε (fun n ↦ proxR2ArrayPrior d m Z μEta SigmaEta G a b σSq lam n)
    hε₀ zero_lt_one hΔ hc hQ

end ConsistencyTheorems

end Papers.arxiv_2610_38879
