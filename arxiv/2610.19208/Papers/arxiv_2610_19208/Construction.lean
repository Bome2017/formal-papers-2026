module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nora Serdyukova, "Pointwise minimax lower bounds under a multi-index constraint: the price of an
unknown orientation", arXiv:2610.19208 (v1, 2026-10-13), https://arxiv.org/abs/2610.19208v1.
Original paper copyright (c) 2026 Nora Serdyukova, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2610_19208.Model

/-!
# Common Multi-Index Hypothesis Construction and Geometric Helpers (`arXiv:2610.19208v1`)

This module formalizes the common anisotropic bump construction, scaling exponents, diagonal
likelihood-ratio bound, and reduction to cross-moment bounds from Section 3.2 of Nora
Serdyukova, *"Pointwise minimax lower bounds under a
multi-index constraint: the price of an unknown orientation"* (`arXiv:2610.19208v1`), together with
shared determinant, Jordan-inequality, and linear change-of-variables helpers used in the $m < d$
and $m = d$ lower-bound proofs.

## Main declarations

- `constrA`, `constrAK`: the scaling exponents
  $a = 2\gamma / (2\gamma + 1)$ and $a_k = a / \beta_k$, satisfying $a = \beta_k a_k$ and
  $2a + \sum_{k=1}^m a_k = 2$.
- `stdBump`, `bumpCoeff`, `productBump`,
  `bumpL2NormSq`: the one-dimensional smooth bump $w$ supported in $(-1/2, 1/2)$,
  the rescaling constant $c_w > 0$, the tensor-product bump $W(z) = c_w \prod_k w(z_k)$ in
  $\mathbb{H}_m(\boldsymbol{\beta}, 1)$, and its squared $L^2(\mathbb{R}^m)$-norm $\|W\|_2^2$.
- `constrDelta`, `scaledLink`,
  `scaledRegressionHyp`: the scale sequence
  $\delta = \mathfrak{a} L^{-1} \sqrt{n^{-1} \ln n}$, scaled link $f_V$, and multi-index
  hypothesis $F_V(x) = f_V(V x)$ in $\mathbb{F}_{m, d}(\boldsymbol{\beta}, L)$, together with
  separation at $t$, $L^\infty$ decay, and the diagonal $L^2(\mu_X)$-bound.
- `constrScaleParam`,
  `minimax_erisk_ge_of_cross_moment_asymptotic`,
  `minimax_erisk_ge_of_cross_moment_tendsto`: choice of $\mathfrak{a}$ and
  KLP reduction from off-diagonal cross-moments $n \mathbb{E}|F_i(X) F_j(X)|$ to an explicit
  minimax lower bound $\kappa \psi_n(\gamma, L)$ with $\kappa > 0$ independent of $n$ and $L$.
- `angleGrid`, `two_div_pi_N_le_abs_sin_angleGrid_sub`:
  uniform angle grid $\varphi_j = j / N$ and Jordan lower bound $|\sin(\varphi_i - \varphi_j)| \ge
  2 / (\pi N)$ for $i \ne j$.
- `integral_comp_toEuclideanLin_sub`, `abs_det_fromBlocks_twoBlockDiag`,
  `integral_abs_stdBump_div_prod`: linear change-of-variables formula for
  `Matrix.toEuclideanLin M (x - t₀)`, absolute determinant of $2 \times 2$ block-diagonal
  submatrices, and product integral of rescaled one-dimensional bumps.

## Source correspondence

From `multi-index_reg_submission_1.tex` (`arXiv:2610.19208v1`),
Section 3.2:

- `\label{eq:exponents}`: `constrA`, `constrAK`,
  `mul_constrAK_eq_constrA`, `two_mul_constrA_add_sum_constrAK`.
- Bump and scaling:
  `stdBump`, `productBump`, `constrDelta`,
  `scaledLink`, `scaledRegressionHyp`,
  `scaledRegressionHyp_mem_multiIndexClass`,
  `scaledRegressionHyp_apply_self`, `eq_L2A2h`,
  `integral_sq_scaledRegressionHyp_le`.
- Choice of $\mathfrak{a}$ and KLP reduction:
  `constrScaleParam`,
  `minimax_erisk_ge_of_cross_moment_asymptotic`,
  `minimax_erisk_ge_of_cross_moment_tendsto`.
- Angle grid and Jordan bound: `angleGrid`,
  `two_div_pi_N_le_abs_sin_angleGrid_sub`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2610_19208

/-! ### 1. Shared product-integral helper on `EuclideanSpace ℝ (Fin m)` -/

section ProductIntegralAux

private lemma integrable_and_integral_euclidean_prod {m : ℕ} (g : Fin m → ℝ → ℝ)
    (hg_int : ∀ k, Integrable (g k) volume) :
    Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦ ∏ k : Fin m, g k (z k)) volume ∧
      ∫ z : EuclideanSpace ℝ (Fin m), ∏ k : Fin m, g k (z k) =
        ∏ k : Fin m, ∫ u : ℝ, g k u := by
  have hpi_int : Integrable (fun z : Fin m → ℝ ↦ ∏ k : Fin m, g k (z k)) volume :=
    Integrable.fintype_prod hg_int
  have hpi_eq : ∫ z : Fin m → ℝ, ∏ k : Fin m, g k (z k) = ∏ k : Fin m, ∫ u : ℝ, g k u :=
    MeasureTheory.integral_fintype_prod_volume_eq_prod g
  let e := (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)
  have hcomp_int :
      Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦ ∏ k : Fin m, g k (z k)) volume := by
    have h := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hpi_int
    exact h.congr (ae_of_all _ fun _ ↦ rfl)
  refine ⟨hcomp_int, ?_⟩
  have hint := hmp.integral_comp' (g := fun z : Fin m → ℝ ↦ ∏ k : Fin m, g k (z k))
  simpa only [Function.comp_def, e, MeasurableEquiv.coe_toLp_symm] using hint.trans hpi_eq

end ProductIntegralAux

/-! ### 2. Scaling exponents (`eq:exponents`) -/


section Exponents

/-- Primary scaling exponent $a := 2\gamma / (2\gamma + 1)$ associated with the smoothness vector
`β : Fin m → ℝ` (`eq:exponents`). -/
noncomputable def constrA {m : ℕ} (β : Fin m → ℝ) : ℝ :=
  2 * harmonicSmoothness β / (2 * harmonicSmoothness β + 1)

/-- Definitional unfolding of `constrA`. -/
lemma constrA_def {m : ℕ} (β : Fin m → ℝ) :
    constrA β = 2 * harmonicSmoothness β / (2 * harmonicSmoothness β + 1) := rfl

/-- Coordinate bandwidth scaling exponent $a_k := a / \beta_k$ (`eq:exponents`). -/
noncomputable def constrAK {m : ℕ} (β : Fin m → ℝ) (k : Fin m) : ℝ :=
  constrA β / β k

/-- Definitional unfolding of `constrAK`. -/
lemma constrAK_def {m : ℕ} (β : Fin m → ℝ) (k : Fin m) :
    constrAK β k = constrA β / β k := rfl

/-- For `1 ≤ m` and strictly positive `β`, `0 < constrA β`. -/
theorem constrA_pos {m : ℕ} (hm : 1 ≤ m) {β : Fin m → ℝ} (hβ : ∀ k, 0 < β k) :
    0 < constrA β := by
  have hγ : 0 < harmonicSmoothness β := harmonicSmoothness_pos hm hβ
  rw [constrA_def]
  positivity

/-- For strictly positive `β` (and arbitrary `m`), `constrA β < 1`. -/
theorem constrA_lt_one {m : ℕ} {β : Fin m → ℝ} (hβ : ∀ k, 0 < β k) :
    constrA β < 1 := by
  have hγ : 0 ≤ harmonicSmoothness β := by
    rw [harmonicSmoothness_def]
    exact inv_nonneg.mpr (Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (hβ k).le)
  rw [constrA_def, div_lt_one (by linarith)]
  linarith

/-- For `1 ≤ m` and strictly positive `β`, `0 < constrAK β k` for all `k`. -/
theorem constrAK_pos {m : ℕ} (hm : 1 ≤ m) {β : Fin m → ℝ} (hβ : ∀ k, 0 < β k) (k : Fin m) :
    0 < constrAK β k :=
  div_pos (constrA_pos hm hβ) (hβ k)

/-- Relation $\beta_k a_k = a$ whenever $\beta_k \neq 0$ (`eq:exponents`). -/
@[simp, grind =]
lemma mul_constrAK_eq_constrA {m : ℕ} {β : Fin m → ℝ} {k : Fin m} (hβk : β k ≠ 0) :
    β k * constrAK β k = constrA β := by
  rw [constrAK_def, mul_div_cancel₀ _ hβk]

/-- Exponent sum identity $2a + \sum_{k=1}^m a_k = 2$ for `1 ≤ m` and strictly positive `β`
(`eq:exponents`). -/
theorem two_mul_constrA_add_sum_constrAK {m : ℕ} (hm : 1 ≤ m) {β : Fin m → ℝ}
    (hβ : ∀ k, 0 < β k) :
    2 * constrA β + ∑ k : Fin m, constrAK β k = 2 := by
  have hγ : 0 < harmonicSmoothness β := harmonicSmoothness_pos hm hβ
  have hsum : ∑ k : Fin m, constrAK β k = constrA β * (harmonicSmoothness β)⁻¹ := by
    simp only [constrAK_def, div_eq_mul_inv, ← Finset.mul_sum, inv_harmonicSmoothness]
  rw [hsum, constrA_def]
  field_simp [hγ.ne', show 2 * harmonicSmoothness β + 1 ≠ 0 by linarith]

/-- Identity $1 - a = 1 / (2\gamma + 1)$ whenever $\beta$ has strictly positive components. -/
theorem one_sub_constrA {m : ℕ} {β : Fin m → ℝ} (hβ : ∀ k, 0 < β k) :
    1 - constrA β = 1 / (2 * harmonicSmoothness β + 1) := by
  have hγ : 0 ≤ harmonicSmoothness β := by
    rw [harmonicSmoothness_def]
    exact inv_nonneg.mpr (Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (hβ k).le)
  rw [constrA_def]
  field_simp [show 2 * harmonicSmoothness β + 1 ≠ 0 by linarith]
  ring

/-- Identity $a / 2 = \gamma / (2\gamma + 1)$. -/
theorem constrA_div_two {m : ℕ} (β : Fin m → ℝ) :
    constrA β / 2 = harmonicSmoothness β / (2 * harmonicSmoothness β + 1) := by
  rw [constrA_def]
  ring

end Exponents

/-! ### 3. Smooth bump and tensor-product bump (`sec:construction`) -/

section Bump

/-- Canonical 1D smooth bump function `w : ContDiffBump (0 : ℝ)` with `rIn = 1 / 4` and
`rOut = 1 / 2`, so `supp w ⊂ (-1 / 2, 1 / 2)` and `w 0 = 1`. -/
noncomputable def stdBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- `stdBump 0 = 1`. -/
@[simp, grind =]
lemma stdBump_zero : stdBump (0 : ℝ) = 1 :=
  stdBump.one_of_mem_closedBall (Metric.mem_closedBall_self stdBump.rIn_pos.le)

/-- `stdBump u = 0` whenever `1 / 2 ≤ |u|`. -/
lemma stdBump_eq_zero_of_abs_ge {u : ℝ} (hu : 1 / 2 ≤ |u|) : stdBump u = 0 :=
  stdBump.zero_of_le_dist (by simpa [stdBump, Real.dist_eq, sub_zero] using hu)

/-- Nonnegativity of `stdBump`. -/
lemma stdBump_nonneg (u : ℝ) : 0 ≤ stdBump u :=
  stdBump.nonneg

/-- Upper bound `stdBump u ≤ 1`. -/
lemma stdBump_le_one (u : ℝ) : stdBump u ≤ 1 :=
  stdBump.le_one

/-- `u ↦ |stdBump u|` is Lebesgue integrable on `ℝ`. -/
theorem integrable_stdBump_abs : Integrable (fun u : ℝ ↦ |stdBump u|) volume :=
  stdBump.continuous.abs.integrable_of_hasCompactSupport stdBump.hasCompactSupport.abs

/-- `u ↦ stdBump u ^ 2` is Lebesgue integrable on `ℝ`. -/
theorem integrable_stdBump_sq : Integrable (fun u : ℝ ↦ stdBump u ^ 2) volume := by
  refine integrable_stdBump_abs.mono' (stdBump.continuous.pow 2).aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq, abs_of_nonneg (stdBump_nonneg u)]
  exact mul_le_of_le_one_left (stdBump_nonneg u) (stdBump_le_one u)

private lemma stdBump_eq_one_of_mem_Icc {u : ℝ} (hu : u ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)) :
    stdBump u = 1 :=
  stdBump.one_of_mem_closedBall (by
    simpa [stdBump, Metric.mem_closedBall, Real.dist_eq, sub_zero] using abs_le.mpr hu)

/-- Strict positivity `0 < ∫ u : ℝ, |stdBump u|`. -/
theorem integral_stdBump_abs_pos : 0 < ∫ u : ℝ, |stdBump u| := by
  let s : Set ℝ := Icc (-(1 / 4 : ℝ)) (1 / 4)
  have hs : MeasurableSet s := measurableSet_Icc
  have h1_int : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne) |>.integrable_indicator hs
  have hmono : ∫ u : ℝ, s.indicator (fun _ ↦ (1 : ℝ)) u ≤ ∫ u : ℝ, |stdBump u| := by
    refine integral_mono h1_int integrable_stdBump_abs fun u ↦ ?_
    by_cases hu : u ∈ s
    · simp [hu, stdBump_eq_one_of_mem_Icc hu]
    · simp [hu, abs_nonneg]
  have hind : ∫ u : ℝ, s.indicator (fun _ ↦ (1 : ℝ)) u = 1 / 2 := by
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  linarith

/-- Strict positivity `0 < ∫ u : ℝ, stdBump u ^ 2`. -/
theorem integral_stdBump_sq_pos : 0 < ∫ u : ℝ, stdBump u ^ 2 := by
  let s : Set ℝ := Icc (-(1 / 4 : ℝ)) (1 / 4)
  have hs : MeasurableSet s := measurableSet_Icc
  have h1_int : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne) |>.integrable_indicator hs
  have hmono : ∫ u : ℝ, s.indicator (fun _ ↦ (1 : ℝ)) u ≤ ∫ u : ℝ, stdBump u ^ 2 := by
    refine integral_mono h1_int integrable_stdBump_sq fun u ↦ ?_
    by_cases hu : u ∈ s
    · simp [hu, stdBump_eq_one_of_mem_Icc hu]
    · simp [hu, sq_nonneg]
  have hind : ∫ u : ℝ, s.indicator (fun _ ↦ (1 : ℝ)) u = 1 / 2 := by
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  linarith

/-- Rescaling coefficient $c_w > 0$ ensuring that the tensor-product bump $W$ lies in
$\mathbb{H}_m(\boldsymbol{\beta}, 1)$. -/
noncomputable def bumpCoeff {m : ℕ} (β : Fin m → ℝ) (hβ : ∀ k, 0 < β k) : ℝ :=
  Classical.choose (EuclideanSpace.exists_pos_product_bump_isAnisotropicHolder β hβ stdBump)

/-- Strict positivity `0 < bumpCoeff β hβ`. -/
theorem bumpCoeff_pos {m : ℕ} (β : Fin m → ℝ) (hβ : ∀ k, 0 < β k) :
    0 < bumpCoeff β hβ :=
  (Classical.choose_spec
    (EuclideanSpace.exists_pos_product_bump_isAnisotropicHolder β hβ stdBump)).1

/-- Tensor-product bump function $W(z) = c_w \prod_{k=1}^m w(z_k)$ on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def productBump {m : ℕ} (β : Fin m → ℝ) (hβ : ∀ k, 0 < β k)
    (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  bumpCoeff β hβ * ∏ k : Fin m, stdBump (z k)

/-- Definitional unfolding of `productBump`. -/
lemma productBump_def {m : ℕ} (β : Fin m → ℝ) (hβ : ∀ k, 0 < β k)
    (z : EuclideanSpace ℝ (Fin m)) :
    productBump β hβ z = bumpCoeff β hβ * ∏ k : Fin m, stdBump (z k) := rfl

/-- `productBump β hβ` belongs to `EuclideanSpace.anisotropicHolderClass β 1`. -/
theorem productBump_isAnisotropicHolder {m : ℕ} (β : Fin m → ℝ) (hβ : ∀ k, 0 < β k) :
    EuclideanSpace.IsAnisotropicHolder β 1 (productBump β hβ) :=
  (Classical.choose_spec
    (EuclideanSpace.exists_pos_product_bump_isAnisotropicHolder β hβ stdBump)).2.2

/-- Continuity of `productBump β hβ`. -/
lemma continuous_productBump {m : ℕ} (β : Fin m → ℝ) (hβ : ∀ k, 0 < β k) :
    Continuous (productBump β hβ) :=
  (Classical.choose_spec
    (EuclideanSpace.exists_pos_product_bump_isAnisotropicHolder β hβ stdBump)).2.1.continuous

/-- Evaluation of `productBump β hβ` at `0`: `productBump β hβ 0 = bumpCoeff β hβ`. -/
@[simp, grind =]
lemma productBump_zero {m : ℕ} (β : Fin m → ℝ) (hβ : ∀ k, 0 < β k) :
    productBump β hβ 0 = bumpCoeff β hβ := by
  simp [productBump_def]

/-- Uniform bound `|productBump β hβ z| ≤ 1` for `1 ≤ m`. -/
theorem abs_productBump_le {m : ℕ} (hm : 1 ≤ m) (β : Fin m → ℝ) (hβ : ∀ k, 0 < β k)
    (z : EuclideanSpace ℝ (Fin m)) :
    |productBump β hβ z| ≤ 1 := by
  have : NeZero m := ⟨by omega⟩
  exact (productBump_isAnisotropicHolder β hβ).abs_le z

/-- `z ↦ productBump β hβ z ^ 2` is Lebesgue integrable on `EuclideanSpace ℝ (Fin m)`. -/
theorem integrable_sq_productBump {m : ℕ} (β : Fin m → ℝ) (hβ : ∀ k, 0 < β k) :
    Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦ productBump β hβ z ^ 2) volume := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin m) ↦ productBump β hβ z ^ 2) =
      fun z ↦ bumpCoeff β hβ ^ 2 * ∏ k : Fin m, stdBump (z k) ^ 2 := by
    ext z
    rw [productBump_def, mul_pow, Finset.prod_pow]
  rw [hfun]
  exact (integrable_and_integral_euclidean_prod (fun _ u ↦ stdBump u ^ 2)
    (fun _ ↦ integrable_stdBump_sq)).1.const_mul _

/-- Squared $L^2(\mathbb{R}^m)$-norm $\|W\|_2^2 := \int_{\mathbb{R}^m} W(z)^2\,\mathrm{d}z$. -/
noncomputable def bumpL2NormSq {m : ℕ} (β : Fin m → ℝ) (hβ : ∀ k, 0 < β k) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin m), productBump β hβ z ^ 2

/-- Definitional unfolding of `bumpL2NormSq`. -/
lemma bumpL2NormSq_def {m : ℕ} (β : Fin m → ℝ) (hβ : ∀ k, 0 < β k) :
    bumpL2NormSq β hβ = ∫ z : EuclideanSpace ℝ (Fin m), productBump β hβ z ^ 2 := rfl

/-- Product formula `bumpL2NormSq β hβ = bumpCoeff β hβ ^ 2 * (∫ u, stdBump u ^ 2) ^ m`. -/
theorem bumpL2NormSq_eq {m : ℕ} (β : Fin m → ℝ) (hβ : ∀ k, 0 < β k) :
    bumpL2NormSq β hβ = bumpCoeff β hβ ^ 2 * (∫ u : ℝ, stdBump u ^ 2) ^ m := by
  rw [bumpL2NormSq_def]
  have hfun : (fun z : EuclideanSpace ℝ (Fin m) ↦ productBump β hβ z ^ 2) =
      fun z ↦ bumpCoeff β hβ ^ 2 * ∏ k : Fin m, stdBump (z k) ^ 2 := by
    ext z
    rw [productBump_def, mul_pow, Finset.prod_pow]
  rw [hfun, integral_const_mul,
    (integrable_and_integral_euclidean_prod (fun _ u ↦ stdBump u ^ 2)
      (fun _ ↦ integrable_stdBump_sq)).2,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Strict positivity `0 < bumpL2NormSq β hβ`. -/
theorem bumpL2NormSq_pos {m : ℕ} (β : Fin m → ℝ) (hβ : ∀ k, 0 < β k) :
    0 < bumpL2NormSq β hβ := by
  rw [bumpL2NormSq_eq]
  exact mul_pos (sq_pos_of_pos (bumpCoeff_pos β hβ)) (pow_pos integral_stdBump_sq_pos m)

end Bump

/-! ### 4. Scaling sequence, scaled link, and multi-index hypotheses (`eq:FV`, `eq:lambda`) -/

section Scaling

/-- Scaling parameter $\delta_n = \mathfrak{a} L^{-1} \sqrt{n^{-1} \ln n}$ (`sec:construction`). -/
noncomputable def constrDelta (𝔞 L : ℝ) (n : ℕ) : ℝ :=
  𝔞 * L⁻¹ * Real.sqrt ((n : ℝ)⁻¹ * Real.log n)

/-- Definitional unfolding of `constrDelta`. -/
lemma constrDelta_def (𝔞 L : ℝ) (n : ℕ) :
    constrDelta 𝔞 L n = 𝔞 * L⁻¹ * Real.sqrt ((n : ℝ)⁻¹ * Real.log n) := rfl

/-- Positivity `0 < constrDelta 𝔞 L n` for `0 < 𝔞`, `0 < L`, and `2 ≤ n`. -/
theorem constrDelta_pos {𝔞 L : ℝ} (h𝔞 : 0 < 𝔞) (hL : 0 < L) {n : ℕ} (hn : 2 ≤ n) :
    0 < constrDelta 𝔞 L n := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.log n := Real.log_pos hn1
  have hn0 : (0 : ℝ) < n := by positivity
  rw [constrDelta_def]
  exact mul_pos (mul_pos h𝔞 (inv_pos.mpr hL)) (Real.sqrt_pos.mpr (mul_pos (inv_pos.mpr hn0) hlog))

/-- Convergence `constrDelta 𝔞 L n → 0` as `n → ∞`. -/
theorem tendsto_constrDelta_zero (𝔞 L : ℝ) :
    Tendsto (constrDelta 𝔞 L) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
    have h2 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (1 : ℝ)) atTop (𝓝 0) :=
      h1.comp tendsto_natCast_atTop_atTop
    refine h2.congr' (Eventually.of_forall fun n ↦ ?_)
    rw [Real.rpow_one, div_eq_inv_mul]
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ)⁻¹ * Real.log n)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hlog
    rw [Real.sqrt_zero] at h
    exact h
  have hmul : Tendsto (fun n : ℕ ↦ 𝔞 * L⁻¹ * Real.sqrt ((n : ℝ)⁻¹ * Real.log n)) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := 𝔞 * L⁻¹)).mul hsqrt
  exact hmul

/-- Scaled anisotropic link function
$f_V(z) := L A\, W(h^{-1}(z - z_0))$ (`eq:FV`), with $A = \delta^a$ and
$h_k = \delta^{a_k}$. -/
noncomputable def scaledLink {m : ℕ} (β : Fin m → ℝ) (hβ : ∀ k, 0 < β k) (L δ : ℝ)
    (z₀ z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  L * δ ^ constrA β * productBump β hβ (WithLp.toLp 2 fun k ↦ (z k - z₀ k) / δ ^ constrAK β k)

/-- Definitional unfolding of `scaledLink`. -/
lemma scaledLink_def {m : ℕ} (β : Fin m → ℝ) (hβ : ∀ k, 0 < β k) (L δ : ℝ)
    (z₀ z : EuclideanSpace ℝ (Fin m)) :
    scaledLink β hβ L δ z₀ z =
      L * δ ^ constrA β *
        productBump β hβ (WithLp.toLp 2 fun k ↦ (z k - z₀ k) / δ ^ constrAK β k) := rfl

/-- Multi-index regression hypothesis $F_V(x) := f_V(V x)$ (`eq:FV`) centered at `t`. -/
noncomputable def scaledRegressionHyp {m d : ℕ} (β : Fin m → ℝ) (hβ : ∀ k, 0 < β k) (L δ : ℝ)
    (t : EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  scaledLink β hβ L δ (Matrix.toEuclideanLin V t) (Matrix.toEuclideanLin V x)

/-- Definitional unfolding of `scaledRegressionHyp`. -/
lemma scaledRegressionHyp_def {m d : ℕ} (β : Fin m → ℝ) (hβ : ∀ k, 0 < β k) (L δ : ℝ)
    (t : EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    scaledRegressionHyp β hβ L δ t V x =
      scaledLink β hβ L δ (Matrix.toEuclideanLin V t) (Matrix.toEuclideanLin V x) := rfl

/-- Representation of `scaledRegressionHyp` in terms of `y = x - t`. -/
lemma scaledRegressionHyp_eq_productBump_sub {m d : ℕ} (β : Fin m → ℝ) (hβ : ∀ k, 0 < β k)
    (L δ : ℝ) (t : EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    scaledRegressionHyp β hβ L δ t V x =
      L * δ ^ constrA β *
        productBump β hβ
          (WithLp.toLp 2 fun k ↦ (Matrix.toEuclideanLin V (x - t) k) / δ ^ constrAK β k) := by
  rw [scaledRegressionHyp_def, scaledLink_def, map_sub]
  rfl

/-- Continuity of `x ↦ scaledRegressionHyp β hβ L δ t V x`. -/
lemma continuous_scaledRegressionHyp {m d : ℕ} (β : Fin m → ℝ) (hβ : ∀ k, 0 < β k) (L δ : ℝ)
    (t : EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin m) (Fin d) ℝ) :
    Continuous (scaledRegressionHyp β hβ L δ t V) := by
  have hmap : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 fun k : Fin m ↦
        (Matrix.toEuclideanLin V x k - Matrix.toEuclideanLin V t k) / δ ^ constrAK β k) :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp <|
      continuous_pi fun k ↦
        (((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) k).comp
          (LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin V))).sub
          continuous_const).div_const _
  exact continuous_const.mul ((continuous_productBump β hβ).comp hmap)

/-- Measurability of `x ↦ scaledRegressionHyp β hβ L δ t V x`. -/
lemma measurable_scaledRegressionHyp {m d : ℕ} (β : Fin m → ℝ) (hβ : ∀ k, 0 < β k) (L δ : ℝ)
    (t : EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin m) (Fin d) ℝ) :
    Measurable (scaledRegressionHyp β hβ L δ t V) :=
  (continuous_scaledRegressionHyp β hβ L δ t V).measurable

/-- Membership `(scaledLink ... z₀) ∈ EuclideanSpace.anisotropicHolderClass β L` for `1 ≤ m`,
`∀ k, 0 < β k`, `0 < L`, `0 < δ`, and `δ ≤ 1`. -/
theorem scaledLink_mem_anisotropicHolderClass {m : ℕ} (hm : 1 ≤ m) {β : Fin m → ℝ}
    (hβ : ∀ k, 0 < β k) {L δ : ℝ} (hL : 0 < L) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (z₀ : EuclideanSpace ℝ (Fin m)) :
    scaledLink β hβ L δ z₀ ∈ EuclideanSpace.anisotropicHolderClass β L := by
  rw [EuclideanSpace.mem_anisotropicHolderClass_iff]
  have ha : 0 < constrA β := constrA_pos hm hβ
  have hcomp := (productBump_isAnisotropicHolder β hβ).comp_anisotropicScale_shift
    hβ hL hδ0 hδ1 ha z₀
  dsimp only at hcomp
  have hfun : (fun z : EuclideanSpace ℝ (Fin m) ↦
      L * δ ^ constrA β *
        productBump β hβ (WithLp.toLp 2 fun k ↦ (z k - z₀ k) / δ ^ (constrA β / β k))) =
      scaledLink β hβ L δ z₀ := by
    ext z
    rw [scaledLink_def]
    simp only [constrAK_def]
  rwa [hfun] at hcomp

/-- Membership `scaledRegressionHyp β hβ L δ t V ∈ multiIndexClass m d β L`
(`sec:construction` (i)). -/
theorem scaledRegressionHyp_mem_multiIndexClass {m d : ℕ} (hm : 1 ≤ m) {β : Fin m → ℝ}
    (hβ : ∀ k, 0 < β k) {L δ : ℝ} (hL : 0 < L) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (t : EuclideanSpace ℝ (Fin d)) {V : Matrix (Fin m) (Fin d) ℝ}
    (hV : V ∈ stiefelMatrices m d) :
    scaledRegressionHyp β hβ L δ t V ∈ multiIndexClass m d β L :=
  ⟨V, hV, scaledLink β hβ L δ (Matrix.toEuclideanLin V t),
    scaledLink_mem_anisotropicHolderClass hm hβ hL hδ0 hδ1 _, rfl⟩

/-- Separation at `t` (`eq:lambda`): with $\delta_n = \mathrm{constrDelta}\,\mathfrak{a}\,L\,n$,
`scaledRegressionHyp β hβ L (constrDelta 𝔞 L n) t V t` equals
`bumpCoeff β hβ * 𝔞 ^ constrA β * multiIndexMinimaxRate n (harmonicSmoothness β) L`. -/
theorem scaledRegressionHyp_apply_self {m d : ℕ} {β : Fin m → ℝ} (hβ : ∀ k, 0 < β k)
    {𝔞 L : ℝ} (h𝔞 : 0 < 𝔞) (hL : 0 < L) {n : ℕ} (hn : 2 ≤ n)
    (t : EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin m) (Fin d) ℝ) :
    scaledRegressionHyp β hβ L (constrDelta 𝔞 L n) t V t =
      bumpCoeff β hβ * 𝔞 ^ constrA β * multiIndexMinimaxRate n (harmonicSmoothness β) L := by
  have hzero_arg : (WithLp.toLp 2 fun k : Fin m ↦
      (Matrix.toEuclideanLin V t k - Matrix.toEuclideanLin V t k) /
        constrDelta 𝔞 L n ^ constrAK β k) = 0 := by
    ext k; simp
  rw [scaledRegressionHyp_def, scaledLink_def, hzero_arg, productBump_zero, constrDelta_def,
    multiIndexMinimaxRate_def]
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.log n := Real.log_pos hn1
  have hn0 : (0 : ℝ) < n := by positivity
  have hrate_pos : 0 < (n : ℝ)⁻¹ * Real.log n := mul_pos (inv_pos.mpr hn0) hlog
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ)⁻¹ * Real.log n) := Real.sqrt_pos.mpr hrate_pos
  have haL_pos : 0 < 𝔞 * L⁻¹ := mul_pos h𝔞 (inv_pos.mpr hL)
  rw [Real.mul_rpow haL_pos.le hsqrt_pos.le,
    Real.mul_rpow h𝔞.le (inv_pos.mpr hL).le,
    Real.inv_rpow hL.le, ← Real.rpow_neg hL.le,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hrate_pos.le,
    ← one_sub_constrA hβ, ← constrA_div_two β,
    show (1 / 2 : ℝ) * constrA β = constrA β / 2 by ring]
  have hL_pow : L * L ^ (-constrA β) = L ^ (1 - constrA β) := by
    conv_lhs => arg 1; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL, ← sub_eq_add_neg]
  calc L * (𝔞 ^ constrA β * L ^ (-constrA β) *
          ((n : ℝ)⁻¹ * Real.log n) ^ (constrA β / 2)) * bumpCoeff β hβ
      = bumpCoeff β hβ * 𝔞 ^ constrA β *
          ((L * L ^ (-constrA β)) * ((n : ℝ)⁻¹ * Real.log n) ^ (constrA β / 2)) := by ring
    _ = bumpCoeff β hβ * 𝔞 ^ constrA β *
          (L ^ (1 - constrA β) * ((n : ℝ)⁻¹ * Real.log n) ^ (constrA β / 2)) := by
        rw [hL_pow]

/-- Uniform $L^\infty$ bound `|scaledRegressionHyp β hβ L δ t V x| ≤ L * δ ^ constrA β` for
`1 ≤ m`, `0 ≤ L`, and `0 ≤ δ`. -/
theorem abs_scaledRegressionHyp_le {m d : ℕ} (hm : 1 ≤ m) {β : Fin m → ℝ} (hβ : ∀ k, 0 < β k)
    {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) (t : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin m) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |scaledRegressionHyp β hβ L δ t V x| ≤ L * δ ^ constrA β := by
  rw [scaledRegressionHyp_def, scaledLink_def, abs_mul]
  have hpref_nn : 0 ≤ L * δ ^ constrA β := mul_nonneg hL (Real.rpow_nonneg hδ _)
  rw [abs_of_nonneg hpref_nn]
  exact mul_le_of_le_one_right hpref_nn (abs_productBump_le hm β hβ _)

/-- Asymptotic $L^\infty$ decay: for any `q > 0`, eventually `|F_V(x)| ≤ q` uniformly in `V` and
`x` (`sec:construction` (iii)). -/
theorem eventually_abs_scaledRegressionHyp_le {m d : ℕ} (hm : 1 ≤ m) {β : Fin m → ℝ}
    (hβ : ∀ k, 0 < β k) {𝔞 L q : ℝ} (h𝔞 : 0 < 𝔞) (hL : 0 < L) (hq : 0 < q)
    (t : EuclideanSpace ℝ (Fin d)) :
    ∀ᶠ n in atTop, ∀ (V : Matrix (Fin m) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)),
      |scaledRegressionHyp β hβ L (constrDelta 𝔞 L n) t V x| ≤ q := by
  have ha : 0 < constrA β := constrA_pos hm hβ
  have hlim : Tendsto (fun n : ℕ ↦ L * constrDelta 𝔞 L n ^ constrA β) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun n : ℕ ↦ constrDelta 𝔞 L n ^ constrA β) atTop (𝓝 0) := by
      have h := (Real.continuous_rpow_const ha.le).tendsto 0 |>.comp (tendsto_constrDelta_zero 𝔞 L)
      rw [Real.zero_rpow ha.ne'] at h
      exact h
    simpa [mul_zero] using (tendsto_const_nhds (x := L)).mul hrpow
  have hev_bd : ∀ᶠ n in atTop, L * constrDelta 𝔞 L n ^ constrA β ≤ q :=
    hlim.eventually (Iic_mem_nhds hq)
  filter_upwards [hev_bd, eventually_ge_atTop 2] with n hn_bd hn2 V x
  have hδ0 : 0 ≤ constrDelta 𝔞 L n := (constrDelta_pos h𝔞 hL hn2).le
  exact (abs_scaledRegressionHyp_le hm hβ hL.le hδ0 t V x).trans hn_bd

/-- Volume-scaling identity (`eq:L2A2h`):
$L^2 A^2 \prod_{k=1}^m h_k = \mathfrak{a}^2 n^{-1} \ln n$. -/
theorem eq_L2A2h {m : ℕ} (hm : 1 ≤ m) {β : Fin m → ℝ} (hβ : ∀ k, 0 < β k) {𝔞 L : ℝ}
    (h𝔞 : 0 < 𝔞) (hL : 0 < L) {n : ℕ} (hn : 2 ≤ n) :
    L ^ 2 * (constrDelta 𝔞 L n ^ constrA β) ^ 2 * ∏ k : Fin m, constrDelta 𝔞 L n ^ constrAK β k =
      𝔞 ^ 2 * ((n : ℝ)⁻¹ * Real.log n) := by
  set δ := constrDelta 𝔞 L n
  have hδ : 0 < δ := constrDelta_pos h𝔞 hL hn
  have hA2 : (δ ^ constrA β) ^ 2 = δ ^ (2 * constrA β) := by
    rw [← Real.rpow_natCast (δ ^ constrA β) 2, ← Real.rpow_mul hδ.le]
    ring_nf
  have hprod : ∏ k : Fin m, δ ^ constrAK β k = δ ^ ∑ k : Fin m, constrAK β k :=
    (Real.rpow_sum_of_pos hδ _ _).symm
  rw [hA2, hprod, mul_assoc (L ^ 2), ← Real.rpow_add hδ,
    two_mul_constrA_add_sum_constrAK hm hβ]
  have hrate_nn : 0 ≤ (n : ℝ)⁻¹ * Real.log n := by
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hn0 : (0 : ℝ) < n := by positivity
    exact mul_nonneg (inv_nonneg.mpr hn0.le) (Real.log_nonneg hn1.le)
  calc L ^ 2 * δ ^ (2 : ℝ)
      = L ^ 2 * (𝔞 * L⁻¹ * Real.sqrt ((n : ℝ)⁻¹ * Real.log n)) ^ 2 := by
        dsimp only [δ]
        rw [Real.rpow_two, constrDelta_def]
    _ = (L * L⁻¹) ^ 2 * 𝔞 ^ 2 * (Real.sqrt ((n : ℝ)⁻¹ * Real.log n)) ^ 2 := by ring
    _ = 𝔞 ^ 2 * ((n : ℝ)⁻¹ * Real.log n) := by
        rw [mul_inv_cancel₀ hL.ne', one_pow, one_mul, Real.sq_sqrt hrate_nn]

private lemma integrable_and_integral_sq_scaledLink {m : ℕ} {β : Fin m → ℝ}
    (hβ : ∀ k, 0 < β k) {L δ : ℝ} (hδ : 0 < δ) (z₀ : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦ scaledLink β hβ L δ z₀ z ^ 2) volume ∧
      ∫ z : EuclideanSpace ℝ (Fin m), scaledLink β hβ L δ z₀ z ^ 2 =
        bumpL2NormSq β hβ * L ^ 2 * (δ ^ constrA β) ^ 2 * ∏ k : Fin m, δ ^ constrAK β k := by
  let s : Fin m → ℝ := fun k ↦ δ ^ constrAK β k
  have hs_pos : ∀ k, 0 < s k := fun k ↦ Real.rpow_pos_of_pos hδ _
  let g : Fin m → ℝ → ℝ := fun k u ↦ stdBump ((u - z₀ k) / s k) ^ 2
  have hg_int : ∀ k, Integrable (g k) volume := fun k ↦
    (integrable_stdBump_sq.comp_div (hs_pos k).ne').comp_sub_right (z₀ k)
  have hg_val : ∀ k, ∫ u : ℝ, g k u = s k * ∫ u : ℝ, stdBump u ^ 2 := fun k ↦ by
    calc ∫ u : ℝ, stdBump ((u - z₀ k) / s k) ^ 2
        = ∫ u : ℝ, stdBump (u / s k) ^ 2 :=
          integral_sub_right_eq_self (fun u : ℝ ↦ stdBump (u / s k) ^ 2) (z₀ k)
      _ = |s k| * ∫ u : ℝ, stdBump u ^ 2 := Measure.integral_comp_div (fun u ↦ stdBump u ^ 2) (s k)
      _ = s k * ∫ u : ℝ, stdBump u ^ 2 := by rw [abs_of_pos (hs_pos k)]
  have hprod := integrable_and_integral_euclidean_prod g hg_int
  have hfun : (fun z : EuclideanSpace ℝ (Fin m) ↦ scaledLink β hβ L δ z₀ z ^ 2) =
      fun z ↦ (L * δ ^ constrA β * bumpCoeff β hβ) ^ 2 * ∏ k : Fin m, g k (z k) := by
    ext z
    rw [scaledLink_def, productBump_def]
    simp only [g, s]
    rw [← mul_assoc, mul_pow, Finset.prod_pow]
  rw [hfun]
  refine ⟨hprod.1.const_mul _, ?_⟩
  rw [integral_const_mul, hprod.2]
  simp_rw [hg_val, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [bumpL2NormSq_eq]
  simp only [s]
  ring

/-- Diagonal $L^2(\mu_X)$-bound (`sec:construction`, diagonal terms):
under `HasBoundedProjectedDensities μX 𝔤`, for `1 ≤ m ≤ d`, `0 < L`, `0 < 𝔞`, `2 ≤ n`, and
`V ∈ stiefelMatrices m d`, `x ↦ scaledRegressionHyp β hβ L (constrDelta 𝔞 L n) t V x ^ 2`
is `μX`-integrable with integral at most
`𝔤 * bumpL2NormSq β hβ * 𝔞 ^ 2 * ((n : ℝ)⁻¹ * Real.log n)`. -/
theorem integral_sq_scaledRegressionHyp_le {m d : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d)
    {β : Fin m → ℝ} (hβ : ∀ k, 0 < β k) {L 𝔞 : ℝ} (hL : 0 < L) (h𝔞 : 0 < 𝔞)
    {n : ℕ} (hn : 2 ≤ n) (t : EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin m) (Fin d) ℝ} (hV : V ∈ stiefelMatrices m d)
    {μX : Measure (EuclideanSpace ℝ (Fin d))} {𝔤 : ℝ}
    (hdesign : HasBoundedProjectedDensities μX 𝔤) :
    Integrable
        (fun x ↦ scaledRegressionHyp β hβ L (constrDelta 𝔞 L n) t V x ^ 2) μX ∧
      ∫ x, scaledRegressionHyp β hβ L (constrDelta 𝔞 L n) t V x ^ 2 ∂μX ≤
        𝔤 * bumpL2NormSq β hβ * 𝔞 ^ 2 * ((n : ℝ)⁻¹ * Real.log n) := by
  set δ := constrDelta 𝔞 L n
  have hδ : 0 < δ := constrDelta_pos h𝔞 hL hn
  let f : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun z ↦ scaledLink β hβ L δ (Matrix.toEuclideanLin V t) z ^ 2
  have hf_meas : Measurable f := by
    have hcont : Continuous f := by
      have hm_cont : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦
          WithLp.toLp 2 fun k : Fin m ↦ (z k - Matrix.toEuclideanLin V t k) / δ ^ constrAK β k) :=
        (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp <|
          continuous_pi fun k ↦
            ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) k).sub continuous_const).div_const _
      exact (continuous_const.mul ((continuous_productBump β hβ).comp hm_cont)).pow 2
    exact hcont.measurable
  have hf_nn : ∀ z, 0 ≤ f z := fun z ↦ sq_nonneg _
  have hf_int := integrable_and_integral_sq_scaledLink (L := L) hβ hδ (Matrix.toEuclideanLin V t)
  obtain ⟨hcomp_int, hcomp_le⟩ :=
    integral_comp_stiefel_le hm hmd hdesign hV hf_meas hf_nn hf_int.1
  have hcomp_eq : (fun x ↦ scaledRegressionHyp β hβ L δ t V x ^ 2) =
      fun x ↦ f (Matrix.toEuclideanLin V x) := rfl
  rw [hcomp_eq]
  refine ⟨hcomp_int, hcomp_le.trans_eq ?_⟩
  rw [hf_int.2]
  calc 𝔤 * (bumpL2NormSq β hβ * L ^ 2 * (δ ^ constrA β) ^ 2 * ∏ k : Fin m, δ ^ constrAK β k)
      = 𝔤 * bumpL2NormSq β hβ * (L ^ 2 * (δ ^ constrA β) ^ 2 * ∏ k : Fin m, δ ^ constrAK β k) := by
        ring
    _ = 𝔤 * bumpL2NormSq β hβ * (𝔞 ^ 2 * ((n : ℝ)⁻¹ * Real.log n)) := by
        rw [eq_L2A2h hm hβ h𝔞 hL hn]
    _ = 𝔤 * bumpL2NormSq β hβ * 𝔞 ^ 2 * ((n : ℝ)⁻¹ * Real.log n) := by ring

end Scaling

/-! ### 5. Choice of `𝔞` and KLP cross-moment reduction (`eq:choice-a`, `eq:cross-goal`) -/

section KLPReduction

/-- Choice of scaling parameter $\mathfrak{a} := \sqrt{b / (2 Q \mathfrak{g} \|W\|_2^2)}$
(`eq:choice-a`). -/
noncomputable def constrScaleParam (b Q 𝔤 : ℝ) {m : ℕ} (β : Fin m → ℝ) (hβ : ∀ k, 0 < β k) : ℝ :=
  Real.sqrt (b / (2 * Q * 𝔤 * bumpL2NormSq β hβ))

/-- Definitional unfolding of `constrScaleParam`. -/
lemma constrScaleParam_def (b Q 𝔤 : ℝ) {m : ℕ} (β : Fin m → ℝ) (hβ : ∀ k, 0 < β k) :
    constrScaleParam b Q 𝔤 β hβ = Real.sqrt (b / (2 * Q * 𝔤 * bumpL2NormSq β hβ)) := rfl

/-- Positivity `0 < constrScaleParam b Q 𝔤 β hβ` for `0 < b`, `0 < Q`, and `0 < 𝔤`. -/
theorem constrScaleParam_pos {b Q 𝔤 : ℝ} (hb : 0 < b) (hQ : 0 < Q) (h𝔤 : 0 < 𝔤) {m : ℕ}
    (β : Fin m → ℝ) (hβ : ∀ k, 0 < β k) :
    0 < constrScaleParam b Q 𝔤 β hβ := by
  rw [constrScaleParam_def]
  have hW : 0 < bumpL2NormSq β hβ := bumpL2NormSq_pos β hβ
  exact Real.sqrt_pos.mpr (by positivity)

/-- KLP reduction from off-diagonal cross-moment bounds (`sec:construction`, `eq:choice-a` and
`eq:cross-goal`): if the off-diagonal cross-moments satisfy
`(n : ℝ) * Q * ∫ x, |F_i(x) F_j(x)| ∂μX ≤ Real.log (3 / 2)` eventually, then the minimax
pointwise extended-real $L^r$-risk is bounded below by `κ * multiIndexMinimaxRate n γ L` for
all large `n`, with `κ > 0` independent of `n` and `L`. -/
theorem minimax_erisk_ge_of_cross_moment_asymptotic {m d : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d)
    {β : Fin m → ℝ} (hβ : ∀ k, 0 < β k) {r : ℝ} (hr : 1 ≤ r)
    (t : EuclideanSpace ℝ (Fin d))
    (μX : Measure (EuclideanSpace ℝ (Fin d))) (με : Measure ℝ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure με]
    {p : ℝ → ℝ} (hp : HasPositiveNoiseDensity με p)
    {q Q : ℝ} (hnoise : HasNoiseRatioBound p q Q)
    {𝔤 : ℝ} (hdesign : HasBoundedProjectedDensities μX 𝔤)
    {b : ℝ} (hb : 0 < b)
    (V : (n : ℕ) → Fin (Nat.floor ((n : ℝ) ^ b)) → Matrix (Fin m) (Fin d) ℝ)
    (hV : ∀ᶠ n in atTop, ∀ j, V n j ∈ stiefelMatrices m d)
    (hcross : ∀ {L : ℝ}, 0 < L →
      ∀ᶠ (n : ℕ) in atTop, ∀ i j : Fin (Nat.floor ((n : ℝ) ^ b)), i ≠ j →
        (n : ℝ) * Q *
          ∫ x, |scaledRegressionHyp β hβ L (constrDelta (constrScaleParam b Q 𝔤 β hβ) L n) t
              (V n i) x *
            scaledRegressionHyp β hβ L (constrDelta (constrScaleParam b Q 𝔤 β hβ) L n) t
              (V n j) x| ∂μX ≤
          Real.log (3 / 2)) :
    ∃ κ > 0, ∀ {L : ℝ}, 0 < L → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ENNReal.ofReal (κ * multiIndexMinimaxRate n (harmonicSmoothness β) L) ≤
        ⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat},
          ⨆ F : multiIndexClass m d β L,
            pointwiseRegressionERisk n r t μX με Fhat.1 F.1 := by
  have hq : 0 < q := hnoise.1
  have hQ : 0 < Q := hnoise.2.1
  have h𝔤 : 0 < 𝔤 := hdesign.1
  set 𝔞 := constrScaleParam b Q 𝔤 β hβ
  have h𝔞 : 0 < 𝔞 := constrScaleParam_pos hb hQ h𝔤 β hβ
  have hW : 0 < bumpL2NormSq β hβ := bumpL2NormSq_pos β hβ
  have ha_sq : 𝔞 ^ 2 = b / (2 * Q * 𝔤 * bumpL2NormSq β hβ) := by
    rw [show 𝔞 = Real.sqrt (b / (2 * Q * 𝔤 * bumpL2NormSq β hβ)) from rfl]
    exact Real.sq_sqrt (by positivity)
  have ha_const : Q * 𝔤 * bumpL2NormSq β hβ * 𝔞 ^ 2 = b / 2 := by
    rw [ha_sq]
    field_simp [hQ.ne', h𝔤.ne', hW.ne']
  set κ : ℝ := klpMinimaxFactor 2 * bumpCoeff β hβ * 𝔞 ^ constrA β
  have hκ_pos : 0 < κ :=
    mul_pos (mul_pos (klpMinimaxFactor_pos (by norm_num)) (bumpCoeff_pos β hβ))
      (Real.rpow_pos_of_pos h𝔞 _)
  refine ⟨κ, hκ_pos, fun {L} hL ↦ ?_⟩
  have hev_delta1 : ∀ᶠ n in atTop, constrDelta 𝔞 L n ≤ 1 :=
    (tendsto_constrDelta_zero 𝔞 L).eventually (Iic_mem_nhds one_pos)
  have hev_bd : ∀ᶠ n in atTop, ∀ (M : Matrix (Fin m) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)),
      |scaledRegressionHyp β hβ L (constrDelta 𝔞 L n) t M x| ≤ q :=
    eventually_abs_scaledRegressionHyp_le hm hβ h𝔞 hL hq t
  have hev_N : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ b / 2 ≤ (Nat.floor ((n : ℝ) ^ b) : ℝ) := by
    have hlim_nb : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ b) atTop atTop :=
      (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
    filter_upwards [hlim_nb.eventually_ge_atTop 2] with n hn2
    have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ b)
    linarith
  have hev_decay : ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) ^ (-b / 2) ≤ 1 / 2 := by
    have hlim_pow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-b / 2)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < b / 2)).comp
        tendsto_natCast_atTop_atTop).congr (fun n ↦ by
          simp only [Function.comp_apply]
          congr 1
          ring)
    have hlim2 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-b / 2)) atTop (𝓝 0) := by
      simpa [mul_zero] using hlim_pow.const_mul 2
    exact hlim2.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev_all :=
    ((((eventually_ge_atTop 2).and hev_delta1).and (hev_bd.and hV)).and
      ((hev_N.and hev_decay).and (hcross hL)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_all
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rcases hN₀ n hn with ⟨⟨⟨hn2, hδ1⟩, ⟨hbd, hVn⟩⟩, ⟨⟨hN_half, hdec⟩, hcross_n⟩⟩
  set N : ℕ := Nat.floor ((n : ℝ) ^ b)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnb_pos : (0 : ℝ) < (n : ℝ) ^ b := Real.rpow_pos_of_pos hn_pos b
  have hN_pos_real : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN_half
  have hN_pos : 0 < N := by exact_mod_cast hN_pos_real
  set δ : ℝ := constrDelta 𝔞 L n
  have hδ0 : 0 < δ := constrDelta_pos h𝔞 hL hn2
  let Θ := multiIndexClass m d β L
  let F₀ : EuclideanSpace ℝ (Fin d) → ℝ := 0
  have hF₀_mem : F₀ ∈ Θ := zero_mem_multiIndexClass hmd hL.le
  let Fj : Fin N → EuclideanSpace ℝ (Fin d) → ℝ := fun j ↦
    scaledRegressionHyp β hβ L δ t (V n j)
  have hFj_mem : ∀ j, Fj j ∈ Θ := fun j ↦
    scaledRegressionHyp_mem_multiIndexClass hm hβ hL hδ0 hδ1 t (hVn j)
  have hFj_meas : ∀ j, Measurable (Fj j) := fun j ↦
    measurable_scaledRegressionHyp β hβ L δ t (V n j)
  let P : (EuclideanSpace ℝ (Fin d) → ℝ) → Measure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
    fun F ↦ regressionSampleLaw n F μX με
  have hP : ∀ F ∈ Θ, IsProbabilityMeasure (P F) := fun F hF ↦
    isProbabilityMeasure_regressionSampleLaw n
      (measurable_of_mem_multiIndexClass hm hF) μX με
  let Z : Fin N → (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ := fun j ↦
    sampleLR n p (Fj j)
  have hp_meas : Measurable p := hp.1
  have hp_pos : ∀ y, 0 < p y := hp.2.1
  have hZ_meas : ∀ j, Measurable (Z j) := fun j ↦ measurable_sampleLR n hp_meas (hFj_meas j)
  have hZ_nn : ∀ j ω, 0 ≤ Z j ω := fun j ω ↦ sampleLR_nonneg n hp_pos (Fj j) ω
  have hZ_dens : ∀ j, P (Fj j) = (P F₀).withDensity (fun ω ↦ ENNReal.ofReal (Z j ω)) := fun j ↦
    regressionSampleLaw_eq_withDensity_sampleLR n hp (hFj_meas j)
  set lam : ℝ := bumpCoeff β hβ * 𝔞 ^ constrA β *
    multiIndexMinimaxRate n (harmonicSmoothness β) L
  have hlam_nn : 0 ≤ lam :=
    mul_nonneg (mul_nonneg (bumpCoeff_pos β hβ).le (Real.rpow_nonneg h𝔞.le _))
      (multiIndexMinimaxRate_pos hn2 _ hL).le
  have hsep : ∀ j, lam ≤ dist (Fj j t) (F₀ t) := fun j ↦ by
    have hval := scaledRegressionHyp_apply_self hβ h𝔞 hL hn2 t (V n j)
    have hF₀t : F₀ t = 0 := rfl
    rw [Real.dist_eq, hF₀t, sub_zero]
    change _ ≤ |scaledRegressionHyp β hβ L δ t (V n j) t|
    rw [hval]
    have hlam_eq : lam = bumpCoeff β hβ * 𝔞 ^ constrA β *
        multiIndexMinimaxRate n (harmonicSmoothness β) L := rfl
    rw [← hlam_eq]
    exact le_abs_self lam
  have hcross_pair : ∀ i j : Fin N,
      Integrable (fun ω ↦ Z i ω * Z j ω) (P F₀) ∧
        ∫ ω, Z i ω * Z j ω ∂(P F₀) ≤
          Real.exp ((n : ℝ) * Q * ∫ x, |Fj i x * Fj j x| ∂μX) := fun i j ↦
    integral_sampleLR_mul_le_exp n hp hnoise (hFj_meas i) (hFj_meas j)
      (hbd (V n i)) (hbd (V n j))
  have hZ_int : Integrable (fun ω ↦ ((N : ℝ)⁻¹ * ∑ j : Fin N, Z j ω) ^ 2) (P F₀) := by
    have hfun : (fun ω ↦ ((N : ℝ)⁻¹ * ∑ j : Fin N, Z j ω) ^ 2) =
        fun ω ↦ (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, Z i ω * Z j ω := by
      ext ω
      rw [mul_pow, sq (∑ j : Fin N, Z j ω), Finset.sum_mul_sum]
    rw [hfun]
    exact (integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hcross_pair i j).1).const_mul _
  have hdiag : ∀ j : Fin N, ∫ ω, Z j ω * Z j ω ∂(P F₀) ≤ (n : ℝ) ^ (b / 2) := fun j ↦ by
    have hdiag_x := integral_sq_scaledRegressionHyp_le hm hmd hβ hL h𝔞 hn2 t (hVn j) hdesign
    have hsq_eq : (fun x ↦ |Fj j x * Fj j x|) = fun x ↦ Fj j x ^ 2 := by
      ext x; rw [← sq, abs_sq]
    have h_exp_le : (n : ℝ) * Q * ∫ x, |Fj j x * Fj j x| ∂μX ≤
        (b / 2) * Real.log n := by
      rw [hsq_eq]
      have h1 : (n : ℝ) * Q * ∫ x, Fj j x ^ 2 ∂μX ≤
          (n : ℝ) * Q * (𝔤 * bumpL2NormSq β hβ * 𝔞 ^ 2 * ((n : ℝ)⁻¹ * Real.log n)) :=
        mul_le_mul_of_nonneg_left hdiag_x.2 (by positivity)
      refine h1.trans_eq ?_
      calc (n : ℝ) * Q * (𝔤 * bumpL2NormSq β hβ * 𝔞 ^ 2 * ((n : ℝ)⁻¹ * Real.log n))
          = ((n : ℝ) * (n : ℝ)⁻¹) * (Q * 𝔤 * bumpL2NormSq β hβ * 𝔞 ^ 2) * Real.log n := by ring
        _ = (b / 2) * Real.log n := by
            rw [mul_inv_cancel₀ hn_pos.ne', one_mul, ha_const]
    calc ∫ ω, Z j ω * Z j ω ∂(P F₀)
        ≤ Real.exp ((n : ℝ) * Q * ∫ x, |Fj j x * Fj j x| ∂μX) := (hcross_pair j j).2
      _ ≤ Real.exp ((b / 2) * Real.log n) := Real.exp_le_exp.mpr h_exp_le
      _ = (n : ℝ) ^ (b / 2) := by rw [mul_comm, Real.rpow_def_of_pos hn_pos]
  have hoff : ∀ i j : Fin N, i ≠ j → ∫ ω, Z i ω * Z j ω ∂(P F₀) ≤ 3 / 2 := fun i j hij ↦ by
    calc ∫ ω, Z i ω * Z j ω ∂(P F₀)
        ≤ Real.exp ((n : ℝ) * Q * ∫ x, |Fj i x * Fj j x| ∂μX) := (hcross_pair i j).2
      _ ≤ Real.exp (Real.log (3 / 2)) := Real.exp_le_exp.mpr (hcross_n i j hij)
      _ = 3 / 2 := Real.exp_log (by norm_num)
  have hZ_bound : ∫ ω, ((N : ℝ)⁻¹ * ∑ j : Fin N, Z j ω) ^ 2 ∂(P F₀) ≤ 2 := by
    have hfun : (fun ω ↦ ((N : ℝ)⁻¹ * ∑ j : Fin N, Z j ω) ^ 2) =
        fun ω ↦ (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, Z i ω * Z j ω := by
      ext ω
      rw [mul_pow, sq (∑ j : Fin N, Z j ω), Finset.sum_mul_sum]
    rw [hfun, integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ (hcross_pair i j).1]
    simp_rw [integral_finsetSum Finset.univ fun j _ ↦ (hcross_pair _ j).1]
    have hsplit : ∀ i : Fin N,
        ∑ j : Fin N, ∫ ω, Z i ω * Z j ω ∂(P F₀) ≤
          (n : ℝ) ^ (b / 2) + ((N : ℝ) - 1) * (3 / 2) := fun i ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ∫ ω, Z i ω * Z j ω ∂(P F₀))
        (Finset.mem_univ i)]
      refine add_le_add (hdiag i) ?_
      have hcard : (Finset.univ.erase i : Finset (Fin N)).card = N - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      calc ∑ j ∈ Finset.univ.erase i, ∫ ω, Z i ω * Z j ω ∂(P F₀)
          ≤ ∑ _j ∈ Finset.univ.erase i, (3 / 2 : ℝ) :=
            Finset.sum_le_sum fun j hj ↦ hoff i j (Finset.ne_of_mem_erase hj).symm
        _ = ((N - 1 : ℕ) : ℝ) * (3 / 2) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ = ((N : ℝ) - 1) * (3 / 2) := by rw [Nat.cast_sub hN_pos, Nat.cast_one]
    have hsum_le : ∑ i : Fin N, ∑ j : Fin N, ∫ ω, Z i ω * Z j ω ∂(P F₀) ≤
        (N : ℝ) * (n : ℝ) ^ (b / 2) + (N : ℝ) * ((N : ℝ) - 1) * (3 / 2) := by
      calc ∑ i : Fin N, ∑ j : Fin N, ∫ ω, Z i ω * Z j ω ∂(P F₀)
          ≤ ∑ _i : Fin N, ((n : ℝ) ^ (b / 2) + ((N : ℝ) - 1) * (3 / 2)) :=
            Finset.sum_le_sum fun i _ ↦ hsplit i
        _ = (N : ℝ) * ((n : ℝ) ^ (b / 2) + ((N : ℝ) - 1) * (3 / 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (N : ℝ) * (n : ℝ) ^ (b / 2) + (N : ℝ) * ((N : ℝ) - 1) * (3 / 2) := by ring
    have hdiag_scaled : (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * (n : ℝ) ^ (b / 2)) ≤ 1 / 2 := by
      have hinvN : (N : ℝ)⁻¹ ≤ 2 * (n : ℝ) ^ (-b) := by
        have hrhs : (0 : ℝ) < (n : ℝ) ^ b / 2 := by positivity
        calc (N : ℝ)⁻¹ ≤ ((n : ℝ) ^ b / 2)⁻¹ := inv_anti₀ hrhs hN_half
          _ = 2 * ((n : ℝ) ^ b)⁻¹ := by rw [inv_div, div_eq_mul_inv]
          _ = 2 * (n : ℝ) ^ (-b) := by rw [Real.rpow_neg hn_pos.le]
      have hprod_pow : (n : ℝ) ^ (-b) * (n : ℝ) ^ (b / 2) = (n : ℝ) ^ (-b / 2) := by
        rw [← Real.rpow_add hn_pos]
        congr 1
        ring
      calc (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * (n : ℝ) ^ (b / 2))
          = (N : ℝ)⁻¹ * (n : ℝ) ^ (b / 2) := by field_simp [hN_pos_real.ne']
        _ ≤ (2 * (n : ℝ) ^ (-b)) * (n : ℝ) ^ (b / 2) :=
            mul_le_mul_of_nonneg_right hinvN (Real.rpow_nonneg hn_pos.le _)
        _ = 2 * (n : ℝ) ^ (-b / 2) := by rw [mul_assoc, hprod_pow]
        _ ≤ 1 / 2 := hdec
    have hoff_scaled : (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * ((N : ℝ) - 1) * (3 / 2)) ≤ 3 / 2 := by
      have h1 : (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * ((N : ℝ) - 1) * (3 / 2)) =
          ((N : ℝ) - 1) / (N : ℝ) * (3 / 2) := by
        field_simp [hN_pos_real.ne']
      rw [h1]
      have hfrac : ((N : ℝ) - 1) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hN_pos_real]
        linarith
      nlinarith
    calc (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∫ ω, Z i ω * Z j ω ∂(P F₀)
        ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * (n : ℝ) ^ (b / 2) + (N : ℝ) * ((N : ℝ) - 1) * (3 / 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * (n : ℝ) ^ (b / 2)) +
            (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * ((N : ℝ) - 1) * (3 / 2)) := by ring
      _ ≤ 1 / 2 + 3 / 2 := add_le_add hdiag_scaled hoff_scaled
      _ = 2 := by norm_num
  have hklp := minimax_erisk_ge_of_many_hypotheses_chiSq_measurable
    (Θ := Θ) P hP (fun F ↦ F t) hN_pos hF₀_mem hFj_mem Z hZ_meas hZ_nn hZ_dens
    hlam_nn hr hsep hZ_int hZ_bound
  have hκ_eq : klpMinimaxFactor 2 * lam =
      κ * multiIndexMinimaxRate n (harmonicSmoothness β) L := by
    dsimp only [κ, lam]
    ring
  rw [hκ_eq] at hklp
  exact hklp

/-- KLP reduction from a sequence `u n → 0` bounding `n * E|F_i(X) F_j(X)|` uniformly for `i ≠ j`
(`eq:cross-goal`). -/
theorem minimax_erisk_ge_of_cross_moment_tendsto {m d : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d)
    {β : Fin m → ℝ} (hβ : ∀ k, 0 < β k) {r : ℝ} (hr : 1 ≤ r)
    (t : EuclideanSpace ℝ (Fin d))
    (μX : Measure (EuclideanSpace ℝ (Fin d))) (με : Measure ℝ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure με]
    {p : ℝ → ℝ} (hp : HasPositiveNoiseDensity με p)
    {q Q : ℝ} (hnoise : HasNoiseRatioBound p q Q)
    {𝔤 : ℝ} (hdesign : HasBoundedProjectedDensities μX 𝔤)
    {b : ℝ} (hb : 0 < b)
    (V : (n : ℕ) → Fin (Nat.floor ((n : ℝ) ^ b)) → Matrix (Fin m) (Fin d) ℝ)
    (hV : ∀ᶠ n in atTop, ∀ j, V n j ∈ stiefelMatrices m d)
    (hcross : ∀ {L : ℝ}, 0 < L → ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧
      ∀ᶠ (n : ℕ) in atTop, ∀ i j : Fin (Nat.floor ((n : ℝ) ^ b)), i ≠ j →
        (n : ℝ) *
          ∫ x, |scaledRegressionHyp β hβ L (constrDelta (constrScaleParam b Q 𝔤 β hβ) L n) t
              (V n i) x *
            scaledRegressionHyp β hβ L (constrDelta (constrScaleParam b Q 𝔤 β hβ) L n) t
              (V n j) x| ∂μX ≤
          u n) :
    ∃ κ > 0, ∀ {L : ℝ}, 0 < L → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ENNReal.ofReal (κ * multiIndexMinimaxRate n (harmonicSmoothness β) L) ≤
        ⨅ Fhat : {Fhat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ | Measurable Fhat},
          ⨆ F : multiIndexClass m d β L,
            pointwiseRegressionERisk n r t μX με Fhat.1 F.1 := by
  refine minimax_erisk_ge_of_cross_moment_asymptotic hm hmd hβ hr t μX με hp hnoise hdesign
    hb V hV fun {L} hL ↦ ?_
  obtain ⟨u, hu_lim, hu_bd⟩ := hcross hL
  have hQ : 0 < Q := hnoise.2.1
  have hQu_lim : Tendsto (fun n : ℕ ↦ Q * u n) atTop (𝓝 0) := by
    simpa [mul_zero] using hu_lim.const_mul Q
  have hev_log : ∀ᶠ n in atTop, Q * u n ≤ Real.log (3 / 2) :=
    hQu_lim.eventually (Iic_mem_nhds (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)))
  filter_upwards [hu_bd, hev_log] with n hn_bd hn_log i j hij
  calc (n : ℝ) * Q *
        ∫ x, |scaledRegressionHyp β hβ L (constrDelta (constrScaleParam b Q 𝔤 β hβ) L n) t
            (V n i) x *
          scaledRegressionHyp β hβ L (constrDelta (constrScaleParam b Q 𝔤 β hβ) L n) t
            (V n j) x| ∂μX
      = Q * ((n : ℝ) *
          ∫ x, |scaledRegressionHyp β hβ L (constrDelta (constrScaleParam b Q 𝔤 β hβ) L n) t
              (V n i) x *
            scaledRegressionHyp β hβ L (constrDelta (constrScaleParam b Q 𝔤 β hβ) L n) t
              (V n j) x| ∂μX) := by ring
    _ ≤ Q * u n := mul_le_mul_of_nonneg_left (hn_bd i j hij) hQ.le
    _ ≤ Real.log (3 / 2) := hn_log

end KLPReduction

/-! ### 6. Angle grid and Jordan lower bound (`eq:sin`) -/

section AngleGrid

/-- Uniform angle grid $\varphi_j := j / N$ (`sec:construction`). -/
noncomputable def angleGrid (N : ℕ) (j : Fin N) : ℝ :=
  (j : ℝ) / N

/-- Definitional unfolding of `angleGrid`. -/
lemma angleGrid_def (N : ℕ) (j : Fin N) : angleGrid N j = (j : ℝ) / N := rfl

/-- Jordan lower bound (`eq:sin`): for `1 ≤ N` and distinct `i, j : Fin N`,
$2 / (\pi N) \le |\sin(\varphi_i - \varphi_j)|$. -/
theorem two_div_pi_N_le_abs_sin_angleGrid_sub {N : ℕ} (hN : 1 ≤ N) {i j : Fin N} (hij : i ≠ j) :
    2 / (Real.pi * N) ≤ |Real.sin (angleGrid N i - angleGrid N j)| := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  have hi_ge : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hj_ge : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hi_lt : (i : ℝ) < N := by exact_mod_cast i.isLt
  have hj_lt : (j : ℝ) < N := by exact_mod_cast j.isLt
  have hsub_eq : angleGrid N i - angleGrid N j = ((i : ℝ) - j) / N := by
    rw [angleGrid_def, angleGrid_def, sub_div]
  have habs_le1 : |angleGrid N i - angleGrid N j| ≤ 1 := by
    rw [hsub_eq, abs_div, abs_of_pos hNpos, div_le_one hNpos, abs_le]
    constructor <;> linarith
  have habs_ge_inv : (N : ℝ)⁻¹ ≤ |angleGrid N i - angleGrid N j| := by
    rw [hsub_eq, abs_div, abs_of_pos hNpos, inv_eq_one_div]
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    have hnat : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hnat with h | h
    · have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]
      linarith
    · have hle : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hjord := Real.mul_abs_le_abs_sin (habs_le1.trans hpi2)
  calc 2 / (Real.pi * N) = (2 / Real.pi) * (N : ℝ)⁻¹ := by
        rw [div_mul_eq_div_div, div_eq_mul_inv]
    _ ≤ (2 / Real.pi) * |angleGrid N i - angleGrid N j| :=
        mul_le_mul_of_nonneg_left habs_ge_inv (by positivity)
    _ ≤ |Real.sin (angleGrid N i - angleGrid N j)| := hjord

/-- Positivity `0 < |Real.sin (angleGrid N i - angleGrid N j)|` for `i ≠ j`. -/
theorem abs_sin_angleGrid_sub_pos {N : ℕ} (hN : 1 ≤ N) {i j : Fin N} (hij : i ≠ j) :
    0 < |Real.sin (angleGrid N i - angleGrid N j)| := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpos : 0 < 2 / (Real.pi * N) := div_pos two_pos (mul_pos Real.pi_pos hNpos)
  exact hpos.trans_le (two_div_pi_N_le_abs_sin_angleGrid_sub hN hij)

/-- Nonvanishing `Real.sin (angleGrid N i - angleGrid N j) ≠ 0` for `i ≠ j`. -/
theorem sin_angleGrid_sub_ne_zero {N : ℕ} (hN : 1 ≤ N) {i j : Fin N} (hij : i ≠ j) :
    Real.sin (angleGrid N i - angleGrid N j) ≠ 0 :=
  abs_ne_zero.mp (abs_sin_angleGrid_sub_pos hN hij).ne'

end AngleGrid


/-! ### 7. Shared linear change-of-variables, block determinant, and product bump integrals -/

section SharedHelpers

/-- Linear change-of-variables formula on `EuclideanSpace ℝ (Fin d)` for an invertible matrix
`M : Matrix (Fin d) (Fin d) ℝ` and translation `t₀`:
`x ↦ h (Matrix.toEuclideanLin M (x - t₀))` is Lebesgue integrable with integral
`|M.det|⁻¹ * ∫ v, h v`. -/
theorem integral_comp_toEuclideanLin_sub {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0) (t₀ : EuclideanSpace ℝ (Fin d))
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh_meas : Measurable h)
    (hh_int : Integrable h volume) :
    Integrable (fun x ↦ h (Matrix.toEuclideanLin M (x - t₀))) volume ∧
      ∫ x, h (Matrix.toEuclideanLin M (x - t₀)) = |M.det|⁻¹ * ∫ v, h v := by
  have hpi_map : Measure.map (Matrix.toLin' M) (volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal |M.det|⁻¹ • volume := by
    simpa [abs_inv] using Real.map_matrix_volume_pi_eq_smul_volume_pi hM
  have htoLp := PiLp.volume_preserving_toLp (Fin d)
  have hofLp := PiLp.volume_preserving_ofLp (Fin d)
  have hT_meas : Measurable (Matrix.toEuclideanLin M) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hcomp_eq : (Matrix.toEuclideanLin M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      (@WithLp.toLp 2 (Fin d → ℝ)) ∘ (Matrix.toLin' M) ∘ (@WithLp.ofLp 2 (Fin d → ℝ)) := by
    ext x i
    rfl
  have hT_map :
      Measure.map (Matrix.toEuclideanLin M) (volume : Measure (EuclideanSpace ℝ (Fin d))) =
        ENNReal.ofReal |M.det|⁻¹ • volume := by
    have hMlin_meas : Measurable (Matrix.toLin' M) :=
      (LinearMap.continuous_of_finiteDimensional _).measurable
    rw [hcomp_eq, ← Measure.map_map htoLp.measurable (hMlin_meas.comp hofLp.measurable),
      ← Measure.map_map hMlin_meas hofLp.measurable,
      hofLp.map_eq, hpi_map, Measure.map_smul _ htoLp.measurable.aemeasurable, htoLp.map_eq]
  have hdet_inv_pos : 0 < |M.det|⁻¹ := inv_pos.mpr (abs_pos.mpr hM)
  have hh_map_int : Integrable h (Measure.map (Matrix.toEuclideanLin M) volume) := by
    rw [hT_map]
    exact hh_int.smul_measure ENNReal.ofReal_ne_top
  have hlin_int : Integrable (fun x ↦ h (Matrix.toEuclideanLin M x)) volume :=
    (integrable_map_measure hh_meas.aestronglyMeasurable hT_meas.aemeasurable).mp hh_map_int
  have hlin_val : ∫ x, h (Matrix.toEuclideanLin M x) = |M.det|⁻¹ * ∫ v, h v := by
    rw [← integral_map hT_meas.aemeasurable hh_meas.aestronglyMeasurable, hT_map,
      integral_smul_measure, ENNReal.toReal_ofReal hdet_inv_pos.le, smul_eq_mul]
  refine ⟨hlin_int.comp_sub_right t₀, ?_⟩
  rw [integral_sub_right_eq_self (fun x ↦ h (Matrix.toEuclideanLin M x)) t₀, hlin_val]

/-- Absolute determinant of a matrix `M : Matrix (Fin d) (Fin d) ℝ` that becomes block-diagonal
with `p` identical $2 \times 2$ blocks `!![c₁, s₁; c₂, s₂]` and a `q × q` identity block after
permuting rows and columns by `e₁, e₂ : (Fin 2 × Fin p) ⊕ Fin q ≃ Fin d`. -/
theorem abs_det_fromBlocks_twoBlockDiag {d p q : ℕ} {c₁ s₁ c₂ s₂ : ℝ}
    (e₁ e₂ : (Fin 2 × Fin p) ⊕ Fin q ≃ Fin d) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.submatrix e₁ e₂ =
      Matrix.fromBlocks (Matrix.blockDiagonal fun _ : Fin p ↦ !![c₁, s₁; c₂, s₂]) 0 0 1) :
    |M.det| = |c₁ * s₂ - s₁ * c₂| ^ p := by
  have hsub := Matrix.abs_det_submatrix_equiv_equiv e₁ e₂ M
  rw [hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_blockDiagonal,
    Matrix.det_fin_two_of, Finset.prod_const, Finset.card_univ, Fintype.card_fin, abs_pow] at hsub
  exact hsub.symm

/-- Product integral of rescaled one-dimensional bumps on `EuclideanSpace ℝ (Fin d)`:
for `s : Fin d → ℝ` with `∀ k, 0 < s k`, `v ↦ ∏ k, |stdBump (v k / s k)|` is integrable with
integral `(∫ u, |stdBump u|) ^ d * ∏ k, s k`. -/
theorem integral_abs_stdBump_div_prod {d : ℕ} {s : Fin d → ℝ}
    (hs : ∀ k, 0 < s k) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
        ∏ k : Fin d, |stdBump (v k / s k)|) volume ∧
      ∫ v : EuclideanSpace ℝ (Fin d), ∏ k : Fin d, |stdBump (v k / s k)| =
        (∫ u : ℝ, |stdBump u|) ^ d * ∏ k : Fin d, s k := by
  let g : Fin d → ℝ → ℝ := fun k u ↦ |stdBump (u / s k)|
  have hg_int : ∀ k, Integrable (g k) volume := fun k ↦
    integrable_stdBump_abs.comp_div (hs k).ne'
  have hg_val : ∀ k, ∫ u : ℝ, g k u = s k * ∫ u : ℝ, |stdBump u| := fun k ↦ by
    calc ∫ u : ℝ, |stdBump (u / s k)|
        = |s k| * ∫ u : ℝ, |stdBump u| :=
          Measure.integral_comp_div (fun u ↦ |stdBump u|) (s k)
      _ = s k * ∫ u : ℝ, |stdBump u| := by rw [abs_of_pos (hs k)]
  obtain ⟨hint, heq⟩ := integrable_and_integral_euclidean_prod g hg_int
  refine ⟨hint, ?_⟩
  rw [heq]
  simp_rw [hg_val, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

end SharedHelpers

end Papers.arxiv_2610_19208
