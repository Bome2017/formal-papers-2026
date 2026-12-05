module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravindran Kannan, Kijun Shin, David
   Woodruff, "SVD Provably Denoises Nearest Neighbor Data", arXiv:2604.03831,
   https://arxiv.org/abs/2604.03831. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
public import Papers.arxiv_2604_03831.GaussianConcentration
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Cover
import Papers.arxiv_2604_03831.SudakovFernique
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Expected Gaussian Matrix Operator Norm, Lemma 2.3, and Disjoint-Block Tails

Self-contained proofs under standard Lean axioms of:

* **Expected spectral norm of a standard Gaussian matrix**
  (`integral_spectralOpNorm_stdGaussian_le_normMean_add`,
  `integral_spectralOpNorm_stdGaussian_le_sqrt_add`,
  `integral_spectralOpNorm_stdGaussian_le_normMean_mul`): via Sudakov--Fernique comparison
  (`sudakov_fernique_fin`), `𝔼[‖G‖_op] ≤ E_χ(d) + E_χ(n) ≤ √d + √n` and `𝔼[‖G‖_op] ≤ E_χ(d * n)`,
  with exact Gamma recurrence for `gaussianNormMean`.
* **Lemma 2.3** (`lemma_gaussian_matrix_norm`, `main.tex:232-236`, citing Rudelson--Vershynin 2010
  Equation 2.3): for an i.i.d. `N(0, σ²)` matrix `E ∈ ℝ^{d × n}` (`σ > 0`) and `t ≥ 0`,
  `Pr[‖E‖_op > σ (√n + √d) + t] ≤ 2 exp(-t² / (2 σ²))` (proved via the sharper one-sided bound
  `gaussian_matrix_spectralOpNorm_tail_sharp`).
* **Disjoint 3-block Gaussian spectral norm concentration** (`stdGaussian_three_block_opNorm_tail`):
  joint Lipschitz Gaussian concentration for nonnegative combinations of spectral norms of the
  disjoint blocks `(block11, block21, blockR)`, used in Lemma 2.6.
-/

public section

namespace Papers.arxiv_2604_03831

open MeasureTheory ProbabilityTheory Matrix.OrderedSVD Real Set Filter
open scoped ENNReal NNReal ContDiff Topology RealInnerProductSpace

/-! ### Section 1: Expected Norm of a Gaussian Vector and Gaussian Matrix Operator Norm -/

section ExpectedGaussianOpNorm

/-- Reshaping a Euclidean vector in `ℝ^{d × n}` into a `d × n` real matrix. -/
def vecToMatrix {d n : ℕ} (x : EuclideanSpace ℝ (Fin d × Fin n)) : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun i j ↦ x.ofLp (i, j)

theorem vecToMatrix_toLp {d n : ℕ} (M : Matrix (Fin d) (Fin n) ℝ) :
    vecToMatrix (WithLp.toLp 2 (fun p : Fin d × Fin n ↦ M p.1 p.2)) = M := by
  ext i j; rfl

theorem vecToMatrix_apply {d n : ℕ} (x : EuclideanSpace ℝ (Fin d × Fin n)) (i : Fin d) (j : Fin n) :
    vecToMatrix x i j = x.ofLp (i, j) := by
  unfold vecToMatrix; rfl

theorem vecToMatrix_add {d n : ℕ} (x y : EuclideanSpace ℝ (Fin d × Fin n)) :
    vecToMatrix (x + y) = vecToMatrix x + vecToMatrix y := by
  ext i j; rfl

theorem vecToMatrix_smul {d n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d × Fin n)) :
    vecToMatrix (c • x) = c • vecToMatrix x := by
  ext i j; rfl

/-- Expected Euclidean norm `E_χ(k) = 𝔼[‖g‖]` of a standard Gaussian vector `g ~ N(0, I_k)`. -/
noncomputable def gaussianNormMean (k : ℕ) : ℝ :=
  ∫ g : EuclideanSpace ℝ (Fin k), ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))

theorem gaussianNormMean_nonneg (k : ℕ) : 0 ≤ gaussianNormMean k :=
  integral_nonneg fun _ ↦ norm_nonneg _

/-- `E_χ(k)² ≤ k`, hence `E_χ(k) ≤ √k`. -/
theorem gaussianNormMean_le_sqrt (k : ℕ) : gaussianNormMean k ≤ √(k : ℝ) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin k))
  have hnorm_sq : ∫ g : EuclideanSpace ℝ (Fin k), ‖g‖ ^ 2 ∂μ = (k : ℝ) := by
    have hlaw :
        μ.map (fun g : EuclideanSpace ℝ (Fin k) ↦ ‖(⊤ : Submodule ℝ _).starProjection g‖ ^ 2) =
        TauCeti.Probability.chiSquaredMeasure
          (Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin k)))) :=
      Submodule.map_norm_sq_starProjection_stdGaussian ⊤
    have hfin : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) = k := by simp
    rw [hfin] at hlaw
    have hme : Measurable (fun g : EuclideanSpace ℝ (Fin k) ↦
        ‖(⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin k))).starProjection g‖ ^ 2) := by fun_prop
    have h1 := TauCeti.Probability.integral_id_chiSquaredMeasure (k := (k : ℝ)) (Nat.cast_nonneg k)
    change ∫ y : ℝ, id y ∂(TauCeti.Probability.chiSquaredMeasure (k : ℝ)) = (k : ℝ) at h1
    rw [← hlaw, integral_map hme.aemeasurable measurable_id.aestronglyMeasurable] at h1
    simpa only [Submodule.starProjection_top, ContinuousLinearMap.id_apply, id_eq] using h1
  have hint_norm : Integrable (fun g : EuclideanSpace ℝ (Fin k) ↦ ‖g‖) μ :=
    (IsGaussian.integrable_id (μ := μ)).norm
  have hint_sq : Integrable (fun g : EuclideanSpace ℝ (Fin k) ↦ ‖g‖ ^ 2) μ :=
    (IsGaussian.memLp_two_id (μ := μ)).norm.integrable_sq
  have hsq_le : gaussianNormMean k ^ 2 ≤ (k : ℝ) := by
    have hnn : 0 ≤ ∫ g : EuclideanSpace ℝ (Fin k), (‖g‖ - gaussianNormMean k) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ g : EuclideanSpace ℝ (Fin k),
        (‖g‖ - gaussianNormMean k) ^ 2 =
          ‖g‖ ^ 2 - 2 * gaussianNormMean k * ‖g‖ + gaussianNormMean k ^ 2 := fun g ↦ by ring
    simp_rw [hexp] at hnn
    have hint_sub : Integrable (fun g : EuclideanSpace ℝ (Fin k) ↦
        ‖g‖ ^ 2 - 2 * gaussianNormMean k * ‖g‖) μ :=
      hint_sq.sub (hint_norm.const_mul _)
    rw [integral_add hint_sub (integrable_const _),
      integral_sub hint_sq (hint_norm.const_mul _), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul, hnorm_sq] at hnn
    change 0 ≤ (k : ℝ) - 2 * gaussianNormMean k * gaussianNormMean k + gaussianNormMean k ^ 2 at hnn
    linarith
  calc gaussianNormMean k = √(gaussianNormMean k ^ 2) :=
        (Real.sqrt_sq (gaussianNormMean_nonneg k)).symm
    _ ≤ √(k : ℝ) := Real.sqrt_le_sqrt hsq_le

/-- Exact Gamma formula for `gaussianNormMean k` (`k ≥ 1`):
`gaussianNormMean k = √2 * Γ((k + 1) / 2) / Γ(k / 2)`. -/
theorem gaussianNormMean_eq_gamma {k : ℕ} (hk : 1 ≤ k) :
    gaussianNormMean k = √2 * Real.Gamma (((k : ℝ) + 1) / 2) / Real.Gamma ((k : ℝ) / 2) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin k))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlaw : μ.map (fun g : EuclideanSpace ℝ (Fin k) ↦ ‖g‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure (k : ℝ) := by
    have h := Submodule.map_norm_sq_starProjection_stdGaussian
      (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
    have hfin : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) = k := by simp
    rw [hfin] at h
    convert h using 2
    ext g
    simp only [Submodule.starProjection_top, ContinuousLinearMap.id_apply]
  have hgamma := TauCeti.Probability.integral_rpow_chiSquaredMeasure hk_pos
    (q := (1 / 2 : ℝ)) (by linarith)
  rw [← hlaw, integral_map (by fun_prop) (by fun_prop)] at hgamma
  have heq : (fun g : EuclideanSpace ℝ (Fin k) ↦ (‖g‖ ^ 2) ^ (1 / 2 : ℝ)) =
      fun g ↦ ‖g‖ := by
    ext g
    rw [← Real.rpow_natCast ‖g‖ 2, ← Real.rpow_mul (norm_nonneg g)]
    norm_num
  rw [heq] at hgamma
  rw [show gaussianNormMean k = ∫ g, ‖g‖ ∂μ from rfl, hgamma, Real.sqrt_eq_rpow,
    show ((k : ℝ) + 1) / 2 = (k : ℝ) / 2 + 1 / 2 by ring]

theorem gaussianNormMean_one : gaussianNormMean 1 = √(2 / π) := by
  rw [gaussianNormMean_eq_gamma le_rfl]
  have h1 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
  rw [h1, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.Gamma_one, mul_one,
    show ((1 : ℕ) : ℝ) / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]

theorem gaussianNormMean_two : gaussianNormMean 2 = √(π / 2) := by
  rw [gaussianNormMean_eq_gamma (by omega : 1 ≤ 2)]
  have hnum : (((2 : ℕ) : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 := by norm_num
  have hden : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  rw [hnum, hden, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, Real.Gamma_one,
    div_one, Real.sqrt_div Real.pi_pos.le]
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp [hs2]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem gaussianNormMean_add_two {k : ℕ} (hk : 1 ≤ k) :
    gaussianNormMean (k + 2) = (((k : ℝ) + 1) / (k : ℝ)) * gaussianNormMean k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [gaussianNormMean_eq_gamma (by omega : 1 ≤ k + 2), gaussianNormMean_eq_gamma hk]
  have h1 : (((k + 2 : ℕ) : ℝ) + 1) / 2 = ((k : ℝ) + 1) / 2 + 1 := by push_cast; ring
  have h2 : ((k + 2 : ℕ) : ℝ) / 2 = (k : ℝ) / 2 + 1 := by push_cast; ring
  rw [h1, h2, Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity)]
  have hg_ne : Real.Gamma ((k : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hk_pos.ne', hg_ne]

/-- `spectralOpNorm (vecToMatrix x) ≤ ‖x‖` (operator norm bounded by Frobenius norm). -/
theorem spectralOpNorm_vecToMatrix_le_norm {d n : ℕ}
    (x : EuclideanSpace ℝ (Fin d × Fin n)) :
    spectralOpNorm (vecToMatrix x) ≤ ‖x‖ := by
  open scoped Matrix.Norms.Frobenius in
  have hfrob : ‖vecToMatrix x‖ = ‖x‖ := by
    have h1 : ‖vecToMatrix x‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [Matrix.frobenius_norm_def, vecToMatrix, Matrix.of_apply, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type]
      have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin n, ‖x.ofLp (i, j)‖ ^ (2 : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
      norm_num
    nlinarith [norm_nonneg (vecToMatrix x), norm_nonneg x]
  have hle : spectralOpNorm (vecToMatrix x) ≤ schattenNorm 2 (vecToMatrix x) := by
    rw [spectralOpNorm_def]
    split_ifs with h
    · have hsq : singVal (vecToMatrix x) ⟨0, h⟩ ^ 2 ≤ schattenNorm 2 (vecToMatrix x) ^ 2 := by
        rw [schattenNorm_two_sq]
        exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
      nlinarith [singVal_nonneg (vecToMatrix x) ⟨0, h⟩, schattenNorm_nonneg 2 (vecToMatrix x)]
    · exact schattenNorm_nonneg 2 (vecToMatrix x)
  rw [schattenNorm_two_eq_frobenius_norm, hfrob] at hle
  exact hle

/-- `x ↦ spectralOpNorm (vecToMatrix x)` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin d × Fin n)`. -/
theorem lipschitzWith_spectralOpNorm_vecToMatrix (d n : ℕ) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin d × Fin n) ↦
      spectralOpNorm (vecToMatrix x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  have hsub : vecToMatrix x - vecToMatrix y = vecToMatrix (x - y) := by
    ext i j; simp [vecToMatrix]
  have h1 : spectralOpNorm (vecToMatrix x) - spectralOpNorm (vecToMatrix y) ≤
      spectralOpNorm (vecToMatrix (x - y)) := by
    have h := spectralOpNorm_add_le (vecToMatrix (x - y)) (vecToMatrix y)
    rw [← hsub, sub_add_cancel, hsub] at h
    linarith
  have h2 : spectralOpNorm (vecToMatrix y) - spectralOpNorm (vecToMatrix x) ≤
      spectralOpNorm (vecToMatrix (x - y)) := by
    have h := spectralOpNorm_add_le (vecToMatrix (y - x)) (vecToMatrix x)
    have hsub' : vecToMatrix y - vecToMatrix x = vecToMatrix (y - x) := by
      ext i j; simp [vecToMatrix]
    rw [← hsub', sub_add_cancel, hsub'] at h
    have hneg : spectralOpNorm (vecToMatrix (y - x)) = spectralOpNorm (vecToMatrix (x - y)) := by
      have : vecToMatrix (y - x) = -vecToMatrix (x - y) := by ext i j; simp [vecToMatrix]
      rw [this, spectralOpNorm_neg]
    rw [hneg] at h
    linarith
  exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans (spectralOpNorm_vecToMatrix_le_norm (x - y))

/-- Deterministic `ε`-net upper bound for `spectralOpNorm G`:
if `N_d ⊆ S^{d-1}` and `N_n ⊆ S^{n-1}` are finite `ε`-covers (`0 ≤ ε < 1/2`), then
`(1 - 2 ε) * spectralOpNorm G ≤ max_{(u, v) ∈ N_d × N_n} ⟪u, G v⟫`. -/
private theorem spectralOpNorm_le_net_sup {d n : ℕ} (G : Matrix (Fin d) (Fin n) ℝ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    {Nd : Finset (EuclideanSpace ℝ (Fin d))} {Nn : Finset (EuclideanSpace ℝ (Fin n))}
    (hNd_ne : Nd.Nonempty) (hNn_ne : Nn.Nonempty)
    (hNd_sub : ∀ u ∈ Nd, ‖u‖ = 1) (hNn_sub : ∀ v ∈ Nn, ‖v‖ = 1)
    (hNd_cov : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → ∃ u' ∈ Nd, ‖u - u'‖ ≤ ε)
    (hNn_cov : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ∃ v' ∈ Nn, ‖v - v'‖ ≤ ε) :
    (1 - 2 * ε) * spectralOpNorm G ≤
      (Nd ×ˢ Nn).sup' (hNd_ne.product hNn_ne)
        (fun p ↦ ⟪p.1, Matrix.toEuclideanLin G p.2⟫) := by
  rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
  set T := (Matrix.toEuclideanLin G).toContinuousLinearMap
  have hT_apply : ∀ v : EuclideanSpace ℝ (Fin n), T v = Matrix.toEuclideanLin G v := fun _ ↦ rfl
  simp_rw [← hT_apply]
  set M := (Nd ×ˢ Nn).sup' (hNd_ne.product hNn_ne)
    (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) ↦ ⟪p.1, T p.2⟫)
  have hM_ge : ∀ u ∈ Nd, ∀ v ∈ Nn, ⟪u, T v⟫ ≤ M := fun u hu v hv ↦
    Finset.le_sup' (s := Nd ×ˢ Nn) (b := (u, v))
      (f := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) ↦ ⟪p.1, T p.2⟫)
      (Finset.mem_product.mpr ⟨hu, hv⟩)
  have h1m2 : 0 < 1 - 2 * ε := by linarith
  -- Show for every `v` that `(1 - 2ε) * ‖T v‖ ≤ (M + 2ε * ‖T‖ - 2ε * ‖T‖) ...`, i.e., `‖T‖ ≤ M + 2ε
  -- * ‖T‖`!
  suffices hT : ‖T‖ ≤ M + 2 * ε * ‖T‖ by linarith
  refine ContinuousLinearMap.opNorm_le_bound T ?_ fun v ↦ ?_
  · -- First show `0 ≤ M + 2ε * ‖T‖` (in fact `0 ≤ M + 2ε * ‖T‖` since for any `v₀ ∈ Nn` we can pick
    -- `u₀` aligned with `T v₀` or `-u₀` so `max ≥ -2ε ‖T‖`!).
    obtain ⟨u, hu⟩ := hNd_ne
    obtain ⟨v, hv⟩ := hNn_ne
    -- Use `hNd_cov (-u)`!
    obtain ⟨u', hu', hdist⟩ := hNd_cov (-u) (by rw [norm_neg]; exact hNd_sub u hu)
    have h1 := hM_ge u hu v hv
    have h2 := hM_ge u' hu' v hv
    have hsum : ⟪u, T v⟫ + ⟪u', T v⟫ = ⟪u + u', T v⟫ := (inner_add_left u u' (T v)).symm
    have hnorm_add : ‖u + u'‖ ≤ ε := by
      have : u + u' = -((-u) - u') := by abel
      rw [this, norm_neg]; exact hdist
    have hcs : |⟪u + u', T v⟫| ≤ ε * ‖T‖ := by
      calc |⟪u + u', T v⟫| ≤ ‖u + u'‖ * ‖T v‖ := abs_real_inner_le_norm _ _
        _ ≤ ε * (‖T‖ * ‖v‖) := mul_le_mul hnorm_add (T.le_opNorm v) (norm_nonneg _) hε0
        _ = ε * ‖T‖ := by rw [hNn_sub v hv, mul_one]
    have hneg : -(ε * ‖T‖) ≤ ⟪u + u', T v⟫ := by linarith [neg_abs_le ⟪u + u', T v⟫]
    nlinarith [norm_nonneg T]
  · by_cases hv0 : v = 0
    · simp only [hv0, map_zero, norm_zero, mul_zero, le_refl]
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    set v₀ := ‖v‖⁻¹ • v
    have hv₀_norm : ‖v₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnv, inv_mul_cancel₀ hnv.ne']
    by_cases hTv0 : T v₀ = 0
    · have hTv : T v = 0 := by
        have hv_eq : v = ‖v‖ • v₀ := by
          simp [v₀, smul_smul, mul_inv_cancel₀ hnv.ne']
        rw [hv_eq, map_smul, hTv0, smul_zero]
      rw [hTv, norm_zero]
      -- `0 ≤ (M + 2ε ‖T‖) * ‖v‖`:
      obtain ⟨u, hu⟩ := hNd_ne
      obtain ⟨v', hv'⟩ := hNn_ne
      obtain ⟨u', hu', hdist⟩ := hNd_cov (-u) (by rw [norm_neg]; exact hNd_sub u hu)
      have h1 := hM_ge u hu v' hv'
      have h2 := hM_ge u' hu' v' hv'
      have hnorm_add : ‖u + u'‖ ≤ ε := by
        have : u + u' = -((-u) - u') := by abel
        rw [this, norm_neg]; exact hdist
      have hcs : |⟪u + u', T v'⟫| ≤ ε * ‖T‖ := by
        calc |⟪u + u', T v'⟫| ≤ ‖u + u'‖ * ‖T v'‖ := abs_real_inner_le_norm _ _
          _ ≤ ε * (‖T‖ * ‖v'‖) := mul_le_mul hnorm_add (T.le_opNorm v') (norm_nonneg _) hε0
          _ = ε * ‖T‖ := by rw [hNn_sub v' hv', mul_one]
      have hpos : 0 ≤ M + 2 * ε * ‖T‖ := by
        have hsum : ⟪u, T v'⟫ + ⟪u', T v'⟫ = ⟪u + u', T v'⟫ := (inner_add_left _ _ _).symm
        nlinarith [neg_abs_le ⟪u + u', T v'⟫, norm_nonneg T]
      exact mul_nonneg hpos hnv.le
    set u₀ := ‖T v₀‖⁻¹ • T v₀
    have hnTv0 : 0 < ‖T v₀‖ := norm_pos_iff.mpr hTv0
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnTv0, inv_mul_cancel₀ hnTv0.ne']
    obtain ⟨u', hu', hdu⟩ := hNd_cov u₀ hu₀_norm
    obtain ⟨v', hv', hdv⟩ := hNn_cov v₀ hv₀_norm
    have hinner_eq : ⟪u₀, T v₀⟫ = ‖T v₀‖ := by
      rw [inner_smul_left, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial]
      field_simp [hnTv0.ne']
    have hdiff : ⟪u₀, T v₀⟫ - ⟪u', T v'⟫ = ⟪u₀ - u', T v₀⟫ + ⟪u', T (v₀ - v')⟫ := by
      rw [inner_sub_left, map_sub, inner_sub_right]; ring
    have h1 : |⟪u₀ - u', T v₀⟫| ≤ ε * ‖T‖ := by
      calc |⟪u₀ - u', T v₀⟫| ≤ ‖u₀ - u'‖ * ‖T v₀‖ := abs_real_inner_le_norm _ _
        _ ≤ ε * (‖T‖ * ‖v₀‖) := mul_le_mul hdu (T.le_opNorm v₀) (norm_nonneg _) hε0
        _ = ε * ‖T‖ := by rw [hv₀_norm, mul_one]
    have h2 : |⟪u', T (v₀ - v')⟫| ≤ ε * ‖T‖ := by
      calc |⟪u', T (v₀ - v')⟫| ≤ ‖u'‖ * ‖T (v₀ - v')‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * (‖T‖ * ‖v₀ - v'‖) :=
          mul_le_mul (hNd_sub u' hu').le (T.le_opNorm _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (‖T‖ * ε) := by gcongr
        _ = ε * ‖T‖ := by ring
    have hTv0_le : ‖T v₀‖ ≤ M + 2 * ε * ‖T‖ := by
      have hM' := hM_ge u' hu' v' hv'
      linarith [le_abs_self ⟪u₀ - u', T v₀⟫, le_abs_self ⟪u', T (v₀ - v')⟫]
    have hTv_eq : ‖T v‖ = ‖T v₀‖ * ‖v‖ := by
      have hv_eq : v = ‖v‖ • v₀ := by simp [v₀, smul_smul, mul_inv_cancel₀ hnv.ne']
      conv_lhs => rw [hv_eq, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hnv, mul_comm]
    rw [hTv_eq]
    exact mul_le_mul_of_nonneg_right hTv0_le hnv.le

private theorem continuous_finset_sup'_gmn {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (hs : s.Nonempty) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x ↦ s.sup' hs (fun b ↦ f b x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton b =>
    simpa only [Finset.sup'_singleton] using hf b (Finset.mem_singleton_self b)
  | cons a t ha ht ih =>
    have hcont_a : Continuous (f a) := hf a (Finset.mem_cons_self a t)
    have hcont_t : Continuous (fun x ↦ t.sup' ht (fun b ↦ f b x)) :=
      ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb)
    simpa only [Finset.sup'_cons ht] using hcont_a.max hcont_t

/-- **Gordon--Chevet expected operator norm bound** (sharp `E_χ` version):
for `1 ≤ d` and `1 ≤ n`,
`𝔼[‖G‖_op] ≤ gaussianNormMean d + gaussianNormMean n`. -/
theorem integral_spectralOpNorm_stdGaussian_le_normMean_add {d n : ℕ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ∫ x : EuclideanSpace ℝ (Fin d × Fin n), spectralOpNorm (vecToMatrix x)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d × Fin n))) ≤
      gaussianNormMean d + gaussianNormMean n := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d × Fin n))
  have hint_op : Integrable (fun x : EuclideanSpace ℝ (Fin d × Fin n) ↦
      spectralOpNorm (vecToMatrix x)) μ :=
    ((IsGaussian.integrable_id (μ := μ)).norm).mono'
      (lipschitzWith_spectralOpNorm_vecToMatrix d n).continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (spectralOpNorm_nonneg _)]
        exact spectralOpNorm_vecToMatrix_le_norm x)
  have hε_bound : ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
      (1 - 2 * ε) * ∫ x, spectralOpNorm (vecToMatrix x) ∂μ ≤
        gaussianNormMean d + gaussianNormMean n := by
    intro ε hε0 hε
    -- Compact unit spheres in `ℝ^d` and `ℝ^n` have finite `ε`-covers!
    have hcomp_d : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      isCompact_sphere 0 1
    have hcomp_n : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      isCompact_sphere 0 1
    obtain ⟨Sd, hSd_sub, hSd_fin, hSd_cov⟩ :=
      (Metric.isCompact_closure_iff_exists_finite_isCover (ε := ⟨ε, hε0.le⟩)
        (by intro h; exact hε0.ne' (congrArg NNReal.toReal h))).mp
        (by rwa [hcomp_d.isClosed.closure_eq])
    obtain ⟨Sn, hSn_sub, hSn_fin, hSn_cov⟩ :=
      (Metric.isCompact_closure_iff_exists_finite_isCover (ε := ⟨ε, hε0.le⟩)
        (by intro h; exact hε0.ne' (congrArg NNReal.toReal h))).mp
        (by rwa [hcomp_n.isClosed.closure_eq])
    let Nd : Finset (EuclideanSpace ℝ (Fin d)) := hSd_fin.toFinset
    let Nn : Finset (EuclideanSpace ℝ (Fin n)) := hSn_fin.toFinset
    have hNd_sub : ∀ u ∈ Nd, ‖u‖ = 1 := fun u hu ↦ by
      have h := hSd_sub (hSd_fin.mem_toFinset.mp hu)
      simpa [Metric.mem_sphere, dist_zero_right] using h
    have hNn_sub : ∀ v ∈ Nn, ‖v‖ = 1 := fun v hv ↦ by
      have h := hSn_sub (hSn_fin.mem_toFinset.mp hv)
      simpa [Metric.mem_sphere, dist_zero_right] using h
    have hNd_cov : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → ∃ u' ∈ Nd, ‖u - u'‖ ≤ ε := by
      intro u hu
      have hum : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hu
      obtain ⟨u', hu', hdist⟩ := hSd_cov hum
      refine ⟨u', hSd_fin.mem_toFinset.mpr hu', ?_⟩
      let ε_nn : ℝ≥0 := ⟨ε, hε0.le⟩
      have hdist' : edist u u' ≤ (ε_nn : ℝ≥0∞) := hdist
      have hεeq : (ε_nn : ℝ≥0∞) = ENNReal.ofReal ε := (ENNReal.ofReal_eq_coe_nnreal hε0.le).symm
      rw [edist_dist, dist_eq_norm, hεeq] at hdist'
      exact (ENNReal.ofReal_le_ofReal_iff hε0.le).mp hdist'
    have hNn_cov : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ∃ v' ∈ Nn, ‖v - v'‖ ≤ ε := by
      intro v hv
      have hvm : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hv
      obtain ⟨v', hv', hdist⟩ := hSn_cov hvm
      refine ⟨v', hSn_fin.mem_toFinset.mpr hv', ?_⟩
      let ε_nn : ℝ≥0 := ⟨ε, hε0.le⟩
      have hdist' : edist v v' ≤ (ε_nn : ℝ≥0∞) := hdist
      have hεeq : (ε_nn : ℝ≥0∞) = ENNReal.ofReal ε := (ENNReal.ofReal_eq_coe_nnreal hε0.le).symm
      rw [edist_dist, dist_eq_norm, hεeq] at hdist'
      exact (ENNReal.ofReal_le_ofReal_iff hε0.le).mp hdist'
    have hNd_ne : Nd.Nonempty := by
      obtain ⟨u', hu', _⟩ := hNd_cov (EuclideanSpace.single ⟨0, by omega⟩ 1) (by simp)
      exact ⟨u', hu'⟩
    have hNn_ne : Nn.Nonempty := by
      obtain ⟨v', hv', _⟩ := hNn_cov (EuclideanSpace.single ⟨0, by omega⟩ 1) (by simp)
      exact ⟨v', hv'⟩
    -- Index `Nd ×ˢ Nn` by `Fin L`:
    let Pset := Nd ×ˢ Nn
    have hPne : Pset.Nonempty := hNd_ne.product hNn_ne
    let L := Pset.card
    have hL : 0 < L := Finset.card_pos.mpr hPne
    let eP : Fin L ≃ Pset := (Fintype.equivFinOfCardEq (Fintype.card_coe Pset)).symm
    let a : Fin L → EuclideanSpace ℝ (Fin d × Fin n) := fun l ↦
      WithLp.toLp 2 fun pq ↦ (eP l).1.1.ofLp pq.1 * (eP l).1.2.ofLp pq.2
    let b : Fin L → EuclideanSpace ℝ (Fin d ⊕ Fin n) := fun l ↦
      WithLp.toLp 2 (Sum.elim (eP l).1.1.ofLp (eP l).1.2.ofLp)
    have ha_inner : ∀ (l : Fin L) (x : EuclideanSpace ℝ (Fin d × Fin n)),
        ⟪a l, x⟫ = ⟪(eP l).1.1, Matrix.toEuclideanLin (vecToMatrix x) (eP l).1.2⟫ := by
      intro l x
      rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      simp only [Matrix.mulVec, dotProduct, vecToMatrix, Matrix.of_apply,
        a, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hinner_a : ∀ j k : Fin L,
        ⟪a j, a k⟫ = ⟪(eP j).1.1, (eP k).1.1⟫ * ⟪(eP j).1.2, (eP k).1.2⟫ := by
      intro j k
      rw [PiLp.inner_apply, Fintype.sum_prod_type, PiLp.inner_apply, PiLp.inner_apply,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by simp [a]; ring
    have hinner_b : ∀ j k : Fin L,
        ⟪b j, b k⟫ = ⟪(eP j).1.1, (eP k).1.1⟫ + ⟪(eP j).1.2, (eP k).1.2⟫ := by
      intro j k
      rw [PiLp.inner_apply, Fintype.sum_sum_type, PiLp.inner_apply, PiLp.inner_apply]
      simp [b]
    -- Verify the Sudakov--Fernique increment inequality `‖a j - a k‖² ≤ ‖b j - b k‖²`!
    have hinc : ∀ j k : Fin L, ‖a j - a k‖ ^ 2 ≤ ‖b j - b k‖ ^ 2 := by
      intro j k
      set u₁ := (eP j).1.1; set v₁ := (eP j).1.2
      set u₂ := (eP k).1.1; set v₂ := (eP k).1.2
      have hu₁ : ‖u₁‖ = 1 := hNd_sub u₁ (Finset.mem_product.mp (eP j).2).1
      have hv₁ : ‖v₁‖ = 1 := hNn_sub v₁ (Finset.mem_product.mp (eP j).2).2
      have hu₂ : ‖u₂‖ = 1 := hNd_sub u₂ (Finset.mem_product.mp (eP k).2).1
      have hv₂ : ‖v₂‖ = 1 := hNn_sub v₂ (Finset.mem_product.mp (eP k).2).2
      have hna_j : ‖a j‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hinner_a j j, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, hu₁, hv₁]; ring
      have hna_k : ‖a k‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hinner_a k k, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, hu₂, hv₂]; ring
      have hnb_j : ‖b j‖ ^ 2 = 2 := by
        rw [← real_inner_self_eq_norm_sq, hinner_b j j, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, hu₁, hv₁]; norm_num
      have hnb_k : ‖b k‖ ^ 2 = 2 := by
        rw [← real_inner_self_eq_norm_sq, hinner_b k k, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, hu₂, hv₂]; norm_num
      rw [norm_sub_sq_real, norm_sub_sq_real, hna_j, hna_k, hnb_j, hnb_k,
        hinner_a j k, hinner_b j k]
      have hcu : ⟪u₁, u₂⟫ ≤ 1 := (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (by rw [hu₁, hu₂, mul_one]))
      have hcv : ⟪v₁, v₂⟫ ≤ 1 := (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (by rw [hv₁, hv₂, mul_one]))
      nlinarith
    -- Apply Sudakov--Fernique!
    have hsf := sudakov_fernique_fin hL a b hinc
    -- Relate LHS to `(1 - 2ε) * ∫ spectralOpNorm (vecToMatrix x)`:
    have hLHS : (1 - 2 * ε) * ∫ x, spectralOpNorm (vecToMatrix x) ∂μ ≤
        ∫ x, Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ (fun l ↦ ⟪a l, x⟫) ∂μ := by
      rw [← integral_const_mul]
      have hint_sup : Integrable
          (fun x ↦ Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ (fun l ↦ ⟪a l, x⟫)) μ := by
        have hc : Continuous (fun x ↦ Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ (fun l ↦ ⟪a l,
          x⟫)) :=
          continuous_finset_sup'_gmn _ _ (fun l x ↦ ⟪a l, x⟫)
            fun l _ ↦ continuous_const.inner continuous_id
        have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d × Fin n) ↦ ‖x‖) μ :=
          (IsGaussian.integrable_id (μ := μ)).norm
        refine hdom.mono' hc.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        have hna : ∀ l, ‖a l‖ = 1 := fun l ↦ by
          have h1 : ‖a l‖ ^ 2 = 1 := by
            rw [← real_inner_self_eq_norm_sq, hinner_a l l, real_inner_self_eq_norm_sq,
              real_inner_self_eq_norm_sq, hNd_sub _ (Finset.mem_product.mp (eP l).2).1,
              hNn_sub _ (Finset.mem_product.mp (eP l).2).2]
            ring
          nlinarith [norm_nonneg (a l)]
        rw [Real.norm_eq_abs, abs_le]
        refine ⟨?_, ?_⟩
        · have h0 := Finset.le_sup' (fun l ↦ ⟪a l, x⟫) (Finset.mem_univ (⟨0, hL⟩ : Fin L))
          have h1 := (abs_real_inner_le_norm (a ⟨0, hL⟩) x).trans (by rw [hna, one_mul])
          linarith [neg_abs_le ⟪a ⟨0, hL⟩, x⟫]
        · refine Finset.sup'_le _ _ fun l _ ↦
            (le_abs_self _).trans ((abs_real_inner_le_norm (a l) x).trans (by rw [hna, one_mul]))
      refine integral_mono (hint_op.const_mul _) hint_sup fun x ↦ ?_
      have hnet := spectralOpNorm_le_net_sup (vecToMatrix x) hε0.le hε hNd_ne hNn_ne
        hNd_sub hNn_sub hNd_cov hNn_cov
      refine hnet.trans ?_
      refine Finset.sup'_le _ _ fun p hp ↦ ?_
      let l : Fin L := eP.symm ⟨p, hp⟩
      have hl : (eP l).1 = p := by simp [l]
      have hle := Finset.le_sup' (fun r : Fin L ↦ ⟪a r, x⟫) (Finset.mem_univ l)
      rwa [ha_inner l x, hl] at hle
    -- Relate RHS to `gaussianNormMean d + gaussianNormMean n`:
    have hRHS : ∫ y : EuclideanSpace ℝ (Fin d ⊕ Fin n),
        Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ (fun l ↦ ⟪b l, y⟫)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin n))) ≤
        gaussianNormMean d + gaussianNormMean n := by
      let π₁ : EuclideanSpace ℝ (Fin d ⊕ Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
        { toFun := fun y ↦ WithLp.toLp 2 (fun i ↦ y.ofLp (Sum.inl i))
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
            (continuous_apply (Sum.inl i)).comp (PiLp.continuous_ofLp 2 _)) }
      let π₂ : EuclideanSpace ℝ (Fin d ⊕ Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        { toFun := fun y ↦ WithLp.toLp 2 (fun j ↦ y.ofLp (Sum.inr j))
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
            (continuous_apply (Sum.inr j)).comp (PiLp.continuous_ofLp 2 _)) }
      have hπ₁ : ∀ (y : EuclideanSpace ℝ (Fin d ⊕ Fin n)) (i : Fin d),
          (π₁ y).ofLp i = y.ofLp (Sum.inl i) := fun _ _ ↦ rfl
      have hπ₂ : ∀ (y : EuclideanSpace ℝ (Fin d ⊕ Fin n)) (j : Fin n),
          (π₂ y).ofLp j = y.ofLp (Sum.inr j) := fun _ _ ↦ rfl
      have hpoint : ∀ y : EuclideanSpace ℝ (Fin d ⊕ Fin n),
          Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ (fun l ↦ ⟪b l, y⟫) ≤
            ‖π₁ y‖ + ‖π₂ y‖ := fun y ↦ by
        refine Finset.sup'_le _ _ fun l _ ↦ ?_
        have hsplit : ⟪b l, y⟫ = ⟪(eP l).1.1, π₁ y⟫ + ⟪(eP l).1.2, π₂ y⟫ := by
          rw [PiLp.inner_apply, Fintype.sum_sum_type, PiLp.inner_apply, PiLp.inner_apply]
          simp [b, hπ₁, hπ₂]
        rw [hsplit]
        have h1 : ⟪(eP l).1.1, π₁ y⟫ ≤ ‖π₁ y‖ :=
          (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
            (by rw [hNd_sub _ (Finset.mem_product.mp (eP l).2).1, one_mul]))
        have h2 : ⟪(eP l).1.2, π₂ y⟫ ≤ ‖π₂ y‖ :=
          (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
            (by rw [hNn_sub _ (Finset.mem_product.mp (eP l).2).2, one_mul]))
        linarith
      have hint_π₁ : Integrable (fun y : EuclideanSpace ℝ (Fin d ⊕ Fin n) ↦ ‖π₁ y‖)
          (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin n))) :=
        ((IsGaussian.integrable_id (μ := stdGaussian _)).norm.const_mul ‖π₁‖).mono'
          π₁.continuous.norm.aestronglyMeasurable
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact π₁.le_opNorm y)
      have hint_π₂ : Integrable (fun y : EuclideanSpace ℝ (Fin d ⊕ Fin n) ↦ ‖π₂ y‖)
          (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin n))) :=
        ((IsGaussian.integrable_id (μ := stdGaussian _)).norm.const_mul ‖π₂‖).mono'
          π₂.continuous.norm.aestronglyMeasurable
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact π₂.le_opNorm y)
      have hint_sup_b : Integrable (fun y : EuclideanSpace ℝ (Fin d ⊕ Fin n) ↦
          Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ (fun l ↦ ⟪b l, y⟫))
          (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin n))) := by
        have hc : Continuous (fun y ↦ Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ (fun l ↦ ⟪b l,
          y⟫)) :=
          continuous_finset_sup'_gmn _ _ (fun l y ↦ ⟪b l, y⟫)
            fun l _ ↦ continuous_const.inner continuous_id
        have hdom_b : Integrable (fun y : EuclideanSpace ℝ (Fin d ⊕ Fin n) ↦ ‖π₁ y‖ + ‖π₂ y‖)
            (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin n))) := hint_π₁.add hint_π₂
        refine hdom_b.mono' hc.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_le]
        refine ⟨?_, hpoint y⟩
        have h0 := Finset.le_sup' (fun l ↦ ⟪b l, y⟫) (Finset.mem_univ (⟨0, hL⟩ : Fin L))
        have hsplit : ⟪b ⟨0, hL⟩, y⟫ = ⟪(eP ⟨0, hL⟩).1.1, π₁ y⟫ + ⟪(eP ⟨0, hL⟩).1.2, π₂ y⟫ := by
          rw [PiLp.inner_apply, Fintype.sum_sum_type, PiLp.inner_apply, PiLp.inner_apply]
          simp [b, hπ₁, hπ₂]
        have h1 : |⟪(eP ⟨0, hL⟩).1.1, π₁ y⟫| ≤ ‖π₁ y‖ :=
          (abs_real_inner_le_norm _ _).trans
            (by rw [hNd_sub _ (Finset.mem_product.mp (eP ⟨0, hL⟩).2).1, one_mul])
        have h2 : |⟪(eP ⟨0, hL⟩).1.2, π₂ y⟫| ≤ ‖π₂ y‖ :=
          (abs_real_inner_le_norm _ _).trans
            (by rw [hNn_sub _ (Finset.mem_product.mp (eP ⟨0, hL⟩).2).2, one_mul])
        linarith [neg_abs_le ⟪(eP ⟨0, hL⟩).1.1, π₁ y⟫, neg_abs_le ⟪(eP ⟨0, hL⟩).1.2, π₂ y⟫]
      -- Show `(stdGaussian (ℝ^{d ⊕ n})).map π₁ = stdGaussian (ℝ^d)` and similarly for `π₂`!
      have hmap₁ : (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin n))).map π₁ =
          stdGaussian (EuclideanSpace ℝ (Fin d)) := by
        rw [← ProbabilityTheory.map_pi_eq_stdGaussian, ← ProbabilityTheory.map_pi_eq_stdGaussian,
          Measure.map_map π₁.continuous.measurable (WithLp.measurable_toLp 2 _)]
        have hcomp : (⇑π₁ ∘ (WithLp.toLp 2 : (Fin d ⊕ Fin n → ℝ) → _)) =
            (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ∘
              (fun x : Fin d ⊕ Fin n → ℝ ↦ fun i ↦ x (Sum.inl i)) := rfl
        rw [hcomp, ← Measure.map_map (WithLp.measurable_toLp 2 _) (by fun_prop)]
        congr 1
        have hsum_mp := MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
          (fun _ : Fin d ⊕ Fin n ↦ gaussianReal 0 1)
        have hfst_mp := measurePreserving_fst (μ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
          (ν := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        have hproj_mp : MeasurePreserving (fun x : Fin d ⊕ Fin n → ℝ ↦ fun i ↦ x (Sum.inl i))
            (Measure.pi fun _ : Fin d ⊕ Fin n ↦ gaussianReal 0 1)
            (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) :=
          hfst_mp.comp hsum_mp.symm
        exact hproj_mp.map_eq
      have hmap₂ : (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin n))).map π₂ =
          stdGaussian (EuclideanSpace ℝ (Fin n)) := by
        rw [← ProbabilityTheory.map_pi_eq_stdGaussian, ← ProbabilityTheory.map_pi_eq_stdGaussian,
          Measure.map_map π₂.continuous.measurable (WithLp.measurable_toLp 2 _)]
        have hcomp : (⇑π₂ ∘ (WithLp.toLp 2 : (Fin d ⊕ Fin n → ℝ) → _)) =
            (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ∘
              (fun x : Fin d ⊕ Fin n → ℝ ↦ fun j ↦ x (Sum.inr j)) := rfl
        rw [hcomp, ← Measure.map_map (WithLp.measurable_toLp 2 _) (by fun_prop)]
        congr 1
        have hsum_mp := MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
          (fun _ : Fin d ⊕ Fin n ↦ gaussianReal 0 1)
        have hsnd_mp := measurePreserving_snd (μ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
          (ν := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        have hproj_mp : MeasurePreserving (fun x : Fin d ⊕ Fin n → ℝ ↦ fun j ↦ x (Sum.inr j))
            (Measure.pi fun _ : Fin d ⊕ Fin n ↦ gaussianReal 0 1)
            (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
          hsnd_mp.comp hsum_mp.symm
        exact hproj_mp.map_eq
      have hint1 : ∫ y, ‖π₁ y‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin n))) =
          gaussianNormMean d := by
        rw [gaussianNormMean, ← hmap₁, integral_map π₁.continuous.measurable.aemeasurable
          continuous_norm.aestronglyMeasurable]
      have hint2 : ∫ y, ‖π₂ y‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin n))) =
          gaussianNormMean n := by
        rw [gaussianNormMean, ← hmap₂, integral_map π₂.continuous.measurable.aemeasurable
          continuous_norm.aestronglyMeasurable]
      calc ∫ y, Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ (fun l ↦ ⟪b l, y⟫) ∂(stdGaussian _)
          ≤ ∫ y, (‖π₁ y‖ + ‖π₂ y‖) ∂(stdGaussian _) :=
            integral_mono hint_sup_b (hint_π₁.add hint_π₂) hpoint
        _ = (∫ y, ‖π₁ y‖ ∂(stdGaussian _)) + (∫ y, ‖π₂ y‖ ∂(stdGaussian _)) :=
            integral_add hint_π₁ hint_π₂
        _ = gaussianNormMean d + gaussianNormMean n := by rw [hint1, hint2]
    exact (hLHS.trans hsf).trans hRHS
  -- Send `ε → 0⁺`:
  have hlim : Tendsto (fun m : ℕ ↦ (1 - 2 * (1 / (3 * ((m : ℝ) + 1)))) *
      ∫ x, spectralOpNorm (vecToMatrix x) ∂μ) atTop
      (𝓝 (∫ x, spectralOpNorm (vecToMatrix x) ∂μ)) := by
    have h0 : Tendsto (fun m : ℕ ↦ 1 / (3 * ((m : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
    simpa only [mul_zero, sub_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (h0.const_mul 2)).mul_const
        (∫ x, spectralOpNorm (vecToMatrix x) ∂μ)
  exact le_of_tendsto hlim (Eventually.of_forall fun m ↦ hε_bound (by positivity) (by
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith))

/-- Expected operator norm of a standard Gaussian matrix bounded by `√d + √n` (for all `d, n`). -/
theorem integral_spectralOpNorm_stdGaussian_le_sqrt_add (d n : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d × Fin n), spectralOpNorm (vecToMatrix x)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d × Fin n))) ≤
      √(d : ℝ) + √(n : ℝ) := by
  by_cases hdn : 1 ≤ d ∧ 1 ≤ n
  · exact (integral_spectralOpNorm_stdGaussian_le_normMean_add hdn.1 hdn.2).trans
      (add_le_add (gaussianNormMean_le_sqrt d) (gaussianNormMean_le_sqrt n))
  · have hzero : ∀ x : EuclideanSpace ℝ (Fin d × Fin n), spectralOpNorm (vecToMatrix x) = 0 := by
      intro x
      rw [spectralOpNorm_def]
      have hmin : min d n = 0 := by omega
      simp [hmin]
    simp_rw [hzero, integral_zero]
    positivity

/-- Expected operator norm bounded by `gaussianNormMean (d * n)` (tight when `d = 1` or `n = 1`). -/
theorem integral_spectralOpNorm_stdGaussian_le_normMean_mul (d n : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d × Fin n), spectralOpNorm (vecToMatrix x)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d × Fin n))) ≤
      gaussianNormMean (d * n) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d × Fin n))
  have hint_op : Integrable (fun x : EuclideanSpace ℝ (Fin d × Fin n) ↦
      spectralOpNorm (vecToMatrix x)) μ :=
    ((IsGaussian.integrable_id (μ := μ)).norm).mono'
      (lipschitzWith_spectralOpNorm_vecToMatrix d n).continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (spectralOpNorm_nonneg _)]
        exact spectralOpNorm_vecToMatrix_le_norm x)
  have h1 : ∫ x, spectralOpNorm (vecToMatrix x) ∂μ ≤ ∫ x, ‖x‖ ∂μ :=
    integral_mono hint_op (IsGaussian.integrable_id (μ := μ)).norm
      spectralOpNorm_vecToMatrix_le_norm
  refine h1.trans_eq ?_
  let e : Fin d × Fin n ≃ Fin (d * n) := finProdFinEquiv
  let L' : EuclideanSpace ℝ (Fin d × Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d * n)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hmap : μ.map L' = stdGaussian (EuclideanSpace ℝ (Fin (d * n))) :=
    ProbabilityTheory.stdGaussian_map L'
  rw [gaussianNormMean, ← hmap, integral_map L'.continuous.measurable.aemeasurable
    continuous_norm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact (L'.norm_map x).symm

end ExpectedGaussianOpNorm

/-! ### Section 3: Lemma 2.3 (Gaussian Random Matrix Spectral Norm Tail) and Block Tails -/

section Lemma23

private theorem measurable_vecToMatrix_inv (d n : ℕ) :
    Measurable (fun f : Fin d × Fin n → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  exact measurable_pi_apply (i, j)

private theorem continuous_spectralOpNorm (d n : ℕ) :
    Continuous (fun M : Matrix (Fin d) (Fin n) ℝ ↦ spectralOpNorm M) := by
  have heq : (fun M : Matrix (Fin d) (Fin n) ℝ ↦ spectralOpNorm M) =
      (fun x : EuclideanSpace ℝ (Fin d × Fin n) ↦ spectralOpNorm (vecToMatrix x)) ∘
        (fun M : Matrix (Fin d) (Fin n) ℝ ↦ WithLp.toLp 2 (fun p : Fin d × Fin n ↦ M p.1 p.2)) := by
    ext M; rfl
  rw [heq]
  exact (lipschitzWith_spectralOpNorm_vecToMatrix d n).continuous.comp
    ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)))

private theorem map_scale_vecToMatrix_stdGaussian {d n : ℕ} (σ : ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d × Fin n))).map
        (fun x : EuclideanSpace ℝ (Fin d × Fin n) ↦ σ • vecToMatrix x) =
      (Measure.pi fun _ : Fin d × Fin n ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).map
        (fun f : Fin d × Fin n → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d × Fin n))
  let φ : (Fin d × Fin n → ℝ) → Matrix (Fin d) (Fin n) ℝ := fun f ↦ Matrix.of fun i j ↦ f (i, j)
  have hm_φ : Measurable φ := measurable_vecToMatrix_inv d n
  have hm_scale : Measurable (fun x : EuclideanSpace ℝ (Fin d × Fin n) ↦ σ • vecToMatrix x) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    exact measurable_const.mul ((measurable_pi_apply (i,
      j)).comp (PiLp.continuous_ofLp 2 _).measurable)
  have h1 : μ = (Measure.pi fun _ : Fin d × Fin n ↦ gaussianReal 0 1).map (WithLp.toLp 2) :=
    ProbabilityTheory.map_pi_eq_stdGaussian.symm
  change μ.map (fun x ↦ σ • vecToMatrix x) = _
  rw [h1, Measure.map_map hm_scale (WithLp.measurable_toLp 2 _)]
  have hcomp : (fun x : EuclideanSpace ℝ (Fin d × Fin n) ↦ σ • vecToMatrix x) ∘ WithLp.toLp 2 =
      φ ∘ (fun f (p : Fin d × Fin n) ↦ σ * f p) := by
    ext f i j; simp [φ, vecToMatrix]
  rw [hcomp, ← Measure.map_map hm_φ (by fun_prop)]
  congr 1
  have hsf : ∀ p : Fin d × Fin n, SigmaFinite ((gaussianReal 0 1).map (fun x : ℝ ↦ σ * x)) :=
    fun _ ↦ by rw [gaussianReal_map_const_mul]; infer_instance
  rw [Measure.pi_map_pi (f := fun (_ : Fin d × Fin n) (x : ℝ) ↦ σ * x) (fun _ ↦ by fun_prop)]
  congr 1; funext p
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · apply Subtype.ext; simp

/-- Sharp one-sided spectral norm tail for an i.i.d. `N(0, σ²)` matrix `E ∈ ℝ^{d × n}` (`σ > 0`):
for every `t ≥ 0`,
`P.real {w | σ * (√n + √d) + t < spectralOpNorm (E w)} ≤ exp(-t² / (2 * σ²))`. -/
theorem gaussian_matrix_spectralOpNorm_tail_sharp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {E : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hE : HasLaw (fun w (p : Fin d × Fin n) ↦ E w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin n ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {w | σ * (√(n : ℝ) + √(d : ℝ)) + t < spectralOpNorm (E w)} ≤
      Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d × Fin n))
  let φ : (Fin d × Fin n → ℝ) → Matrix (Fin d) (Fin n) ℝ := fun f ↦ Matrix.of fun i j ↦ f (i, j)
  have hm_φ : Measurable φ := measurable_vecToMatrix_inv d n
  have hE_eq : E = φ ∘ (fun w (p : Fin d × Fin n) ↦ E w p.1 p.2) := rfl
  have hE_aem : AEMeasurable E P := hm_φ.comp_aemeasurable hE.aemeasurable
  have hlaw_E : P.map E = μ.map (fun x : EuclideanSpace ℝ (Fin d × Fin n) ↦ σ • vecToMatrix x) := by
    rw [hE_eq, ← AEMeasurable.map_map_of_aemeasurable hm_φ.aemeasurable hE.aemeasurable,
      hE.map_eq, ← map_scale_vecToMatrix_stdGaussian σ]
  let S : Set (Matrix (Fin d) (Fin n) ℝ) :=
    {M | σ * (√(n : ℝ) + √(d : ℝ)) + t < spectralOpNorm M}
  have hmS : MeasurableSet S :=
    measurableSet_lt measurable_const (continuous_spectralOpNorm d n).measurable
  have hm_scale : Measurable (fun x : EuclideanSpace ℝ (Fin d × Fin n) ↦ σ • vecToMatrix x) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    exact measurable_const.mul ((measurable_pi_apply (i,
      j)).comp (PiLp.continuous_ofLp 2 _).measurable)
  have hprob_eq : P.real {w | σ * (√(n : ℝ) + √(d : ℝ)) + t < spectralOpNorm (E w)} =
      μ.real {x : EuclideanSpace ℝ (Fin d × Fin n) |
        σ * (√(n : ℝ) + √(d : ℝ)) + t < spectralOpNorm (σ • vecToMatrix x)} := by
    have h1 : P.real (E ⁻¹' S) = (P.map E).real S := by
      rw [Measure.real_def, Measure.real_def, Measure.map_apply_of_aemeasurable hE_aem hmS]
    have h2 : μ.real ((fun x ↦ σ • vecToMatrix x) ⁻¹' S) =
        (μ.map (fun x ↦ σ • vecToMatrix x)).real S := by
      rw [Measure.real_def, Measure.real_def, Measure.map_apply hm_scale hmS]
    exact h1.trans (by rw [hlaw_E, ← h2]; rfl)
  rw [hprob_eq]
  have hsub : {x : EuclideanSpace ℝ (Fin d × Fin n) |
        σ * (√(n : ℝ) + √(d : ℝ)) + t < spectralOpNorm (σ • vecToMatrix x)} ⊆
      {x : EuclideanSpace ℝ (Fin d × Fin n) |
        (∫ y, spectralOpNorm (vecToMatrix y) ∂μ) + t / σ < spectralOpNorm (vecToMatrix x)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [spectralOpNorm_smul, Real.norm_eq_abs, abs_of_pos hσ] at hx
    have hmean : ∫ y, spectralOpNorm (vecToMatrix y) ∂μ ≤ √(n : ℝ) + √(d : ℝ) := by
      linarith [integral_spectralOpNorm_stdGaussian_le_sqrt_add d n]
    have hmul : σ * (∫ y, spectralOpNorm (vecToMatrix y) ∂μ + t / σ) ≤
        σ * (√(n : ℝ) + √(d : ℝ)) + t := by
      have : σ * (t / σ) = t := mul_div_cancel₀ t hσ.ne'
      nlinarith
    have hlt : σ * (∫ y, spectralOpNorm (vecToMatrix y) ∂μ + t / σ) <
        σ * spectralOpNorm (vecToMatrix x) := lt_of_le_of_lt hmul hx
    exact (mul_lt_mul_iff_right₀ hσ).mp hlt
  have htail := stdGaussian_lipschitz_upper_tail_lt (lipschitzWith_spectralOpNorm_vecToMatrix d n)
    (div_nonneg ht hσ.le)
  refine (measureReal_mono hsub).trans (htail.trans_eq ?_)
  congr 1
  simp only [NNReal.coe_one]
  field_simp [hσ.ne']

/-- **Lemma 2.3** (`lemma:gaussian-matrix-norm`, `main.tex:232-236`, Rudelson--Vershynin 2010
Eq. 2.3): for an i.i.d. `N(0, σ²)` matrix `E ∈ ℝ^{d × n}` (`σ > 0`) and every `t ≥ 0`,
`Pr[‖E‖_op > σ * (√n + √d) + t] ≤ 2 * exp(-t² / (2 * σ²))`. -/
theorem lemma_gaussian_matrix_norm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {E : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hE : HasLaw (fun w (p : Fin d × Fin n) ↦ E w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin n ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {w | σ * (√(n : ℝ) + √(d : ℝ)) + t < spectralOpNorm (E w)} ≤
      2 * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  have h := gaussian_matrix_spectralOpNorm_tail_sharp hσ hE ht
  linarith [Real.exp_pos (-t ^ 2 / (2 * σ ^ 2))]

/-- Coordinate restriction of a standard Gaussian along any injective index map `f : ι₁ → ι₂`
remains standard Gaussian. -/
theorem map_coordProj_stdGaussian {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (f : ι₁ → ι₂) (hf : Function.Injective f) :
    (stdGaussian (EuclideanSpace ℝ ι₂)).map
        (fun x : EuclideanSpace ℝ ι₂ ↦ WithLp.toLp 2 (fun i : ι₁ ↦ x.ofLp (f i))) =
      stdGaussian (EuclideanSpace ℝ ι₁) := by
  classical
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian, ← ProbabilityTheory.map_pi_eq_stdGaussian]
  have hm_proj : Measurable (fun x : EuclideanSpace ℝ ι₂ ↦
      WithLp.toLp 2 (fun i : ι₁ ↦ x.ofLp (f i))) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply (f i)).comp (PiLp.continuous_ofLp 2 _).measurable)
  rw [Measure.map_map hm_proj (WithLp.measurable_toLp 2 _)]
  have hcomp : (fun x : EuclideanSpace ℝ ι₂ ↦ WithLp.toLp 2 (fun i : ι₁ ↦ x.ofLp (f i))) ∘
      WithLp.toLp 2 = (WithLp.toLp 2 : (ι₁ → ℝ) → EuclideanSpace ℝ ι₁) ∘
        (fun g : ι₂ → ℝ ↦ fun i : ι₁ ↦ g (f i)) := rfl
  rw [hcomp, ← Measure.map_map (WithLp.measurable_toLp 2 _) (by fun_prop)]
  congr 1
  -- Restrict `Measure.pi` to `Set.range f`, then reindex along `Equiv.ofInjective f hf`:
  let eRange : ι₁ ≃ {j : ι₂ // j ∈ Set.range f} := Equiv.ofInjective f hf
  have hmp_split := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : ι₂ ↦ gaussianReal 0 1) (fun j : ι₂ ↦ j ∈ Set.range f)
  have hmp_reidx : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eRange.symm)
      (@Measure.pi {j : ι₂ // j ∈ Set.range f} (fun _ ↦ ℝ)
        (Subtype.fintype fun j ↦ j ∈ Set.range f) _ fun _ ↦ gaussianReal 0 1)
      (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
    convert MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : ι₁ ↦ gaussianReal 0 1) eRange.symm
  have hmp := (hmp_reidx.comp (measurePreserving_fst.comp hmp_split)).map_eq
  convert hmp using 2
  ext g i
  simp [eRange, MeasurableEquiv.piCongrLeft, MeasurableEquiv.piEquivPiSubtypeProd,
    Equiv.piCongrLeft, Equiv.piEquivPiSubtypeProd]

/-- Top-left `k × k` block of a `d × m` matrix. -/
def block11 {d m k : ℕ} (hkd : k ≤ d) (hkm : k ≤ m) (G : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ G ⟨i.1, by omega⟩ ⟨j.1, by omega⟩

theorem block11_apply {d m k : ℕ} (hkd : k ≤ d) (hkm : k ≤ m) (G : Matrix (Fin d) (Fin m) ℝ)
    (i j : Fin k) : block11 hkd hkm G i j = G ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by
  unfold block11; rfl

/-- Bottom-left `(d - k) × k` block of a `d × m` matrix. -/
def block21 {d m k : ℕ} (hkd : k ≤ d) (hkm : k ≤ m) (G : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (Fin (d - k)) (Fin k) ℝ :=
  Matrix.of fun i j ↦ G ⟨k + i.1, by omega⟩ ⟨j.1, by omega⟩

theorem block21_apply {d m k : ℕ} (hkd : k ≤ d) (hkm : k ≤ m) (G : Matrix (Fin d) (Fin m) ℝ)
    (i : Fin (d - k)) (j : Fin k) :
    block21 hkd hkm G i j = G ⟨k + i.1, by omega⟩ ⟨j.1, by omega⟩ := by
  unfold block21; rfl

/-- Right `d × (m - k)` block of a `d × m` matrix. -/
def blockR {d m k : ℕ} (hkm : k ≤ m) (G : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (Fin d) (Fin (m - k)) ℝ :=
  Matrix.of fun i j ↦ G i ⟨k + j.1, by omega⟩

theorem blockR_apply {d m k : ℕ} (hkm : k ≤ m) (G : Matrix (Fin d) (Fin m) ℝ)
    (i : Fin d) (j : Fin (m - k)) :
    blockR hkm G i j = G i ⟨k + j.1, by omega⟩ := by
  unfold blockR; rfl

/-- Joint Gaussian concentration for a nonnegative linear combination of spectral norms of the
three disjoint blocks `(block11, block21, blockR)` of a standard Gaussian matrix `G ∈ ℝ^{d × m}`. -/
theorem stdGaussian_three_block_opNorm_tail {d m k : ℕ} (hkd : k ≤ d) (hkm : k ≤ m)
    {a b c L t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hL : 0 < L) (ht : 0 ≤ t)
    (hL_sq : a ^ 2 + b ^ 2 + (if k < m then c ^ 2 else 0) ≤ L ^ 2) :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin d × Fin m))
    let E1 := ∫ y, spectralOpNorm (vecToMatrix y) ∂(stdGaussian (EuclideanSpace ℝ (Fin k × Fin k)))
    let E2 := ∫ y, spectralOpNorm (vecToMatrix y)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin (d - k) × Fin k)))
    let ER := ∫ y, spectralOpNorm (vecToMatrix y)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d × Fin (m - k))))
    μ.real {x | a * E1 + b * E2 + c * ER + L * t <
        a * spectralOpNorm (block11 hkd hkm (vecToMatrix x)) +
          b * spectralOpNorm (block21 hkd hkm (vecToMatrix x)) +
          c * spectralOpNorm (blockR hkm (vecToMatrix x))} ≤
      Real.exp (-t ^ 2 / 2) := by
  intro μ E1 E2 ER
  let f11 : Fin k × Fin k → Fin d × Fin m := fun p ↦ (⟨p.1.1, by omega⟩, ⟨p.2.1, by omega⟩)
  let f21 : Fin (d - k) × Fin k → Fin d × Fin m :=
    fun p ↦ (⟨k + p.1.1, by omega⟩, ⟨p.2.1, by omega⟩)
  let fR : Fin d × Fin (m - k) → Fin d × Fin m := fun p ↦ (p.1, ⟨k + p.2.1, by omega⟩)
  have hf11 : Function.Injective f11 := fun p q h ↦ by
    simp only [f11, Prod.mk.injEq, Fin.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have hf21 : Function.Injective f21 := fun p q h ↦ by
    simp only [f21, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext h.2)
  have hfR : Function.Injective fR := fun p q h ↦ by
    simp only [fR, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext h.1 (Fin.ext (by omega))
  let p11 : EuclideanSpace ℝ (Fin d × Fin m) → EuclideanSpace ℝ (Fin k × Fin k) :=
    fun x ↦ WithLp.toLp 2 (fun q ↦ x.ofLp (f11 q))
  let p21 : EuclideanSpace ℝ (Fin d × Fin m) → EuclideanSpace ℝ (Fin (d - k) × Fin k) :=
    fun x ↦ WithLp.toLp 2 (fun q ↦ x.ofLp (f21 q))
  let pR : EuclideanSpace ℝ (Fin d × Fin m) → EuclideanSpace ℝ (Fin d × Fin (m - k)) :=
    fun x ↦ WithLp.toLp 2 (fun q ↦ x.ofLp (fR q))
  let F : EuclideanSpace ℝ (Fin d × Fin m) → ℝ := fun x ↦
    a * spectralOpNorm (vecToMatrix (p11 x)) +
      b * spectralOpNorm (vecToMatrix (p21 x)) +
      c * spectralOpNorm (vecToMatrix (pR x))
  have hpyth : ∀ z : EuclideanSpace ℝ (Fin d × Fin m),
      ‖p11 z‖ ^ 2 + ‖p21 z‖ ^ 2 + ‖pR z‖ ^ 2 = ‖z‖ ^ 2 := by
    intro z
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, p11, p21, pR,
      Fintype.sum_prod_type]
    have hsplit_col : ∀ i : Fin d,
        (∑ j : Fin m, z.ofLp (i, j) ^ 2) =
          (∑ j : Fin k, z.ofLp (i, ⟨j.1, by omega⟩) ^ 2) +
            (∑ j : Fin (m - k), z.ofLp (i, ⟨k + j.1, by omega⟩) ^ 2) := by
      intro i
      have hcast : m = k + (m - k) := (Nat.add_sub_cancel' hkm).symm
      trans ∑ j : Fin (k + (m - k)), z.ofLp (i, ⟨j.1, by omega⟩) ^ 2
      · exact Fintype.sum_equiv (finCongr hcast) _ _ fun _ ↦ rfl
      · rw [Fin.sum_univ_add]; rfl
    have hsplit_row : ∀ j : Fin k,
        (∑ i : Fin d, z.ofLp (i, ⟨j.1, by omega⟩) ^ 2) =
          (∑ i : Fin k, z.ofLp (⟨i.1, by omega⟩, ⟨j.1, by omega⟩) ^ 2) +
            (∑ i : Fin (d - k), z.ofLp (⟨k + i.1, by omega⟩, ⟨j.1, by omega⟩) ^ 2) := by
      intro j
      have hcast : d = k + (d - k) := (Nat.add_sub_cancel' hkd).symm
      trans ∑ i : Fin (k + (d - k)), z.ofLp (⟨i.1, by omega⟩, ⟨j.1, by omega⟩) ^ 2
      · exact Fintype.sum_equiv (finCongr hcast) _ _ fun _ ↦ rfl
      · rw [Fin.sum_univ_add]; rfl
    simp_rw [hsplit_col, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (i : Fin d) (j : Fin k) ↦ z.ofLp (i, ⟨j.1, by omega⟩) ^ 2)]
    simp_rw [hsplit_row, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun (j : Fin k) (i : Fin k) ↦ _),
      Finset.sum_comm (f := fun (j : Fin k) (i : Fin (d - k)) ↦ _)]
  have hLip : LipschitzWith ⟨L, hL.le⟩ F := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    have h1 := (lipschitzWith_spectralOpNorm_vecToMatrix k k).dist_le_mul (p11 x) (p11 y)
    have h2 := (lipschitzWith_spectralOpNorm_vecToMatrix (d - k) k).dist_le_mul (p21 x) (p21 y)
    have h3 := (lipschitzWith_spectralOpNorm_vecToMatrix d (m - k)).dist_le_mul (pR x) (pR y)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs] at h1 h2 h3
    have hp11_sub : p11 x - p11 y = p11 (x - y) := rfl
    have hp21_sub : p21 x - p21 y = p21 (x - y) := rfl
    have hpR_sub : pR x - pR y = pR (x - y) := rfl
    rw [hp11_sub] at h1; rw [hp21_sub] at h2; rw [hpR_sub] at h3
    set c' : ℝ := if k < m then c else 0
    have hc'_nn : 0 ≤ c' := by dsimp only [c']; split_ifs <;> linarith
    have hc'_diff : |c * (spectralOpNorm (vecToMatrix (pR x)) -
        spectralOpNorm (vecToMatrix (pR y)))| ≤ c' * ‖pR (x - y)‖ := by
      by_cases hlt : k < m
      · simp only [c', hlt, ↓reduceIte, abs_mul, abs_of_nonneg hc]
        exact mul_le_mul_of_nonneg_left h3 hc
      · have hmk : m - k = 0 := by omega
        have hz : ∀ u : EuclideanSpace ℝ (Fin d × Fin (m - k)),
            spectralOpNorm (vecToMatrix u) = 0 := fun u ↦ by
          rw [spectralOpNorm_def]; simp [hmk]
        simp [c', hlt, hz]
    have htri : |F x - F y| ≤ a * ‖p11 (x - y)‖ + b * ‖p21 (x - y)‖ + c' * ‖pR (x - y)‖ := by
      set d1 := spectralOpNorm (vecToMatrix (p11 x)) - spectralOpNorm (vecToMatrix (p11 y))
      set d2 := spectralOpNorm (vecToMatrix (p21 x)) - spectralOpNorm (vecToMatrix (p21 y))
      set d3 := spectralOpNorm (vecToMatrix (pR x)) - spectralOpNorm (vecToMatrix (pR y))
      have hdecomp : F x - F y = a * d1 + b * d2 + c * d3 := by dsimp only [F, d1, d2, d3]; ring
      rw [hdecomp]
      calc |a * d1 + b * d2 + c * d3|
          ≤ |a * d1 + b * d2| + |c * d3| := abs_add_le _ _
        _ ≤ |a * d1| + |b * d2| + |c * d3| := by linarith [abs_add_le (a * d1) (b * d2)]
        _ ≤ a * ‖p11 (x - y)‖ + b * ‖p21 (x - y)‖ + c' * ‖pR (x - y)‖ := by
            rw [abs_mul, abs_of_nonneg ha, abs_mul, abs_of_nonneg hb]
            linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
    have hcs_sq : (a * ‖p11 (x - y)‖ + b * ‖p21 (x - y)‖ + c' * ‖pR (x - y)‖) ^ 2 ≤
        (a ^ 2 + b ^ 2 + c' ^ 2) * (‖p11 (x - y)‖ ^ 2 + ‖p21 (x - y)‖ ^ 2 + ‖pR (x - y)‖ ^ 2) := by
      nlinarith [sq_nonneg (a * ‖p21 (x - y)‖ - b * ‖p11 (x - y)‖),
        sq_nonneg (a * ‖pR (x - y)‖ - c' * ‖p11 (x - y)‖),
        sq_nonneg (b * ‖pR (x - y)‖ - c' * ‖p21 (x - y)‖)]
    have hc'_sq : c' ^ 2 = if k < m then c ^ 2 else 0 := by dsimp only [c']; split_ifs <;> simp
    rw [hpyth (x - y), hc'_sq] at hcs_sq
    have hsq_le : |F x - F y| ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
      have h1' : (a * ‖p11 (x - y)‖ + b * ‖p21 (x - y)‖ + c' * ‖pR (x - y)‖) ^ 2 ≤
          L ^ 2 * ‖x - y‖ ^ 2 :=
        hcs_sq.trans (mul_le_mul_of_nonneg_right hL_sq (sq_nonneg _))
      have hnn : 0 ≤ a * ‖p11 (x - y)‖ + b * ‖p21 (x - y)‖ + c' * ‖pR (x - y)‖ := by positivity
      nlinarith [abs_nonneg (F x - F y)]
    have hnnL : 0 ≤ L * ‖x - y‖ := by positivity
    change |F x - F y| ≤ L * ‖x - y‖
    nlinarith [abs_nonneg (F x - F y)]
  -- Compute `∫ F ∂μ = a * E1 + b * E2 + c * ER`:
  have hmap11 : μ.map p11 = stdGaussian (EuclideanSpace ℝ (Fin k × Fin k)) :=
    map_coordProj_stdGaussian f11 hf11
  have hmap21 : μ.map p21 = stdGaussian (EuclideanSpace ℝ (Fin (d - k) × Fin k)) :=
    map_coordProj_stdGaussian f21 hf21
  have hmapR : μ.map pR = stdGaussian (EuclideanSpace ℝ (Fin d × Fin (m - k))) :=
    map_coordProj_stdGaussian fR hfR
  have hm11 : Measurable p11 := (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun q ↦
    (measurable_pi_apply (f11 q)).comp (PiLp.continuous_ofLp 2 _).measurable)
  have hm21 : Measurable p21 := (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun q ↦
    (measurable_pi_apply (f21 q)).comp (PiLp.continuous_ofLp 2 _).measurable)
  have hmR : Measurable pR := (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun q ↦
    (measurable_pi_apply (fR q)).comp (PiLp.continuous_ofLp 2 _).measurable)
  have hint_op : ∀ (a' b' : ℕ),
      Integrable (fun y : EuclideanSpace ℝ (Fin a' × Fin b') ↦ spectralOpNorm (vecToMatrix y))
        (stdGaussian (EuclideanSpace ℝ (Fin a' × Fin b'))) := fun a' b' ↦
    ((IsGaussian.integrable_id (μ := stdGaussian _)).norm).mono'
      (lipschitzWith_spectralOpNorm_vecToMatrix a' b').continuous.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (spectralOpNorm_nonneg _)]
        exact spectralOpNorm_vecToMatrix_le_norm y)
  have hint11 : Integrable (fun x ↦ spectralOpNorm (vecToMatrix (p11 x))) μ := by
    have h := hint_op k k; rw [← hmap11] at h
    exact (integrable_map_measure h.1 hm11.aemeasurable).mp h
  have hint21 : Integrable (fun x ↦ spectralOpNorm (vecToMatrix (p21 x))) μ := by
    have h := hint_op (d - k) k; rw [← hmap21] at h
    exact (integrable_map_measure h.1 hm21.aemeasurable).mp h
  have hintR : Integrable (fun x ↦ spectralOpNorm (vecToMatrix (pR x))) μ := by
    have h := hint_op d (m - k); rw [← hmapR] at h
    exact (integrable_map_measure h.1 hmR.aemeasurable).mp h
  have hmean_F : ∫ x, F x ∂μ = a * E1 + b * E2 + c * ER := by
    dsimp only [F]
    have hint12 : Integrable (fun x ↦ a * spectralOpNorm (vecToMatrix (p11 x)) +
        b * spectralOpNorm (vecToMatrix (p21 x))) μ :=
      (hint11.const_mul a).add (hint21.const_mul b)
    rw [integral_add hint12 (hintR.const_mul c),
      integral_add (hint11.const_mul a) (hint21.const_mul b),
      integral_const_mul, integral_const_mul, integral_const_mul]
    have he1 : ∫ x, spectralOpNorm (vecToMatrix (p11 x)) ∂μ = E1 := by
      rw [show E1 = ∫ y, spectralOpNorm (vecToMatrix y) ∂(μ.map p11) by rw [hmap11],
        integral_map hm11.aemeasurable
          (lipschitzWith_spectralOpNorm_vecToMatrix k k).continuous.aestronglyMeasurable]
    have he2 : ∫ x, spectralOpNorm (vecToMatrix (p21 x)) ∂μ = E2 := by
      rw [show E2 = ∫ y, spectralOpNorm (vecToMatrix y) ∂(μ.map p21) by rw [hmap21],
        integral_map hm21.aemeasurable
          (lipschitzWith_spectralOpNorm_vecToMatrix (d - k) k).continuous.aestronglyMeasurable]
    have heR : ∫ x, spectralOpNorm (vecToMatrix (pR x)) ∂μ = ER := by
      rw [show ER = ∫ y, spectralOpNorm (vecToMatrix y) ∂(μ.map pR) by rw [hmapR],
        integral_map hmR.aemeasurable
          (lipschitzWith_spectralOpNorm_vecToMatrix d (m - k)).continuous.aestronglyMeasurable]
    rw [he1, he2, heR]
  have htail := stdGaussian_lipschitz_upper_tail_lt hLip (mul_nonneg hL.le ht)
  rw [hmean_F] at htail
  refine htail.trans_eq ?_
  congr 1
  change -(L * t) ^ 2 / (2 * L ^ 2) = -t ^ 2 / 2
  field_simp [hL.ne']

end Lemma23

end Papers.arxiv_2604_03831
