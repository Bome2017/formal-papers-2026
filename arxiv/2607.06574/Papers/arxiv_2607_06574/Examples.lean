module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zhang, Bing-Zhao Li, "Spectral Graph
   Uncertainty Principles via the Graph Fractional Fourier Transform", arXiv:2607.06574 (v1),
   https://arxiv.org/abs/2607.06574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06574.NumericalRangeUncertainty
public import Papers.arxiv_2607_06574.SandwichedUncertainty

/-!
# Localization Filter Examples and Intended-Domain Non-Vacuity Witnesses

Formalizes the four representative vertex and fractional spectral filter families from
Section III-C of *Spectral Graph Uncertainty Principles via the Graph Fractional Fourier
Transform* (`arXiv:2607.06574v1`):

1. **Example 1** (`distanceFilter`, `softBandlimitedFilter`, `distanceVertexLocMeasure_eq`):
   distance-based vertex decay $f_i = 1 - (d(u_0, v_i) / d_{\max})^a$ and softened bandlimited
   spectral filters.
2. **Example 2** (`paramLaplacianFilter`, `paramLaplacianFilter_isNormalized`):
   parameterized vertex-spectral localization filters $1 - \frac{1}{2}\xi_i^\alpha$ derived
   from normalized Laplacian eigenvalues $\xi_i \in [0, 2]$ for $\alpha \in (0, 1]$.
3. **Example 3** (`spreadSpecLocOp_eq`, `spreadSpecLocMeasure_eq`):
   spread-based localization operators $\mathbf{B}^\alpha_g = \mathbf{I} - \frac{1}{2}
   \bm{\mathcal{L}}^\alpha$ and fractional spectral spread quadratic forms.
4. **Example 4** (`indicatorFilter`, `vertexLocOp_indicator_idemp`, `specLocOp_indicator_idemp`,
   `sandwichedJointOp_indicator_eq`, `vertexLocMeasure_indicator_eq`,
   `specLocMeasure_indicator_eq`): energy-concentration indicator filters $\mathbf{1}_{\mathcal{S}}$
   and $\mathbf{1}_{\mathcal{F}}$, idempotence, and energy ratios.

Also provides a concrete intended-domain instantiation on the $2$-vertex weighted path graph
$P_2$ at fractional order $\alpha = 1 / 2$ verifying that all hypotheses of Theorems 1–4
(including $\sigma_1 < 1$) are jointly satisfied on a genuine non-diagonal complex GFRFT
instance, and illustrating the complementary-filter indexing note in Theorem 3
(`README.md#formalization-notes`).

## Main declarations

- `distanceFilter`, `distanceFilter_isNormalized`, `distanceVertexLocMeasure_eq`,
  `softBandlimitedFilter`, `softBandlimitedFilter_isNormalized`: Example 1.
- `paramLaplacianFilter`, `paramLaplacianFilter_isNormalized`: Example 2.
- `spreadSpecLocOp_eq`, `spreadSpecLocMeasure_eq`: Example 3.
- `indicatorFilter`, `indicatorFilter_isNormalized`, `vertexLocOp_indicator_idemp`,
  `specLocOp_indicator_idemp`, `sandwichedJointOp_indicator_eq`,
  `vertexLocMeasure_indicator_eq`, `specLocMeasure_indicator_eq`: Example 4.
- `pathTwoAdj`, `pathTwo_isWeightedGraph`, `pathTwoGfrft`, `pathTwoGfrft_mem_unitaryGroup`,
  `pathTwo_sandwichedMaxEig_lt_one`, `pathTwo_complementary_corner_witness`:
  concrete $P_2$ intended-domain witness and Theorem 3 complementary-corner verification.

## Source correspondence

- `one-column.tex:436-472` (Example 1): `distanceFilter`, `distanceFilter_isNormalized`,
  `distanceVertexLocMeasure_eq`, `softBandlimitedFilter`, `softBandlimitedFilter_isNormalized`.
- `one-column.tex:474-487` (Example 2): `paramLaplacianFilter`,
  `paramLaplacianFilter_isNormalized`.
- `one-column.tex:489-526` (Example 3): `spreadSpecLocOp_eq`,
  `spreadSpecLocMeasure_eq`.
- `one-column.tex:528-560` (Example 4): `indicatorFilter`,
  `indicatorFilter_isNormalized`, `vertexLocOp_indicator_idemp`, `specLocOp_indicator_idemp`,
  `sandwichedJointOp_indicator_eq`, `vertexLocMeasure_indicator_eq`,
  `specLocMeasure_indicator_eq`.

## Formalization Notes

- In `one-column.tex:519` (Example 3), the unnormalized spread formula for $f_i = d(u_0, v_i)^2$
  is written $\mathbf{x}^{\mathrm{H}} \mathbf{P}_{u_0} \mathbf{x} / \|\mathbf{x}\|_2^2$ where
  $\mathbf{P}_{u_0} = \mathrm{diag}(d(u_0, v_i))$ (`one-column.tex:231`), so the squared diagonal
  matrix is $\mathbf{P}_{u_0}^2 = \mathrm{diag}(d(u_0, v_i)^2)$.
- See `README.md#formalization-notes` for the Theorem 3 (`one-column.tex:659-664`)
  complementary-filter notation note
  witnessed by `pathTwo_complementary_corner_witness`.
-/

public section

noncomputable section

open Matrix Finset Complex
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

namespace Papers.arxiv_2607_06574

/-! ### Example 1: Distance-Based Localization (`one-column.tex:436-472`) -/

section ExampleOne

variable {n : Type*}

/-- Distance-based vertex localization filter
$f_i = 1 - (d(u_0, v_i) / d_{\max})^a$ (`Eq. 22`, `one-column.tex:441-445`). -/
def distanceFilter (d : n → ℝ) (d_max a : ℝ) (i : n) : ℝ :=
  1 - Real.rpow (d i / d_max) a

/-- Definitional expansion of `distanceFilter`. -/
theorem distanceFilter_def (d : n → ℝ) (d_max a : ℝ) (i : n) :
    distanceFilter d d_max a i = 1 - Real.rpow (d i / d_max) a := by rfl

/-- When `0 < d_max`, `0 < a`, `0 ≤ d i ≤ d_max`, and `d u₀ = 0` at a reference vertex `u₀`,
`distanceFilter d d_max a` is a normalized filter. -/
theorem distanceFilter_isNormalized {d : n → ℝ} {d_max a : ℝ}
    (hd_pos : 0 < d_max) (ha : 0 < a)
    (hd0 : ∀ i, 0 ≤ d i) (hd_le : ∀ i, d i ≤ d_max)
    (hu₀ : ∃ u₀ : n, d u₀ = 0) :
    IsNormalizedFilter (distanceFilter d d_max a) where
  nonneg i := by
    have hq_nonneg : 0 ≤ d i / d_max := div_nonneg (hd0 i) hd_pos.le
    have hq_le : d i / d_max ≤ 1 := (div_le_one hd_pos).mpr (hd_le i)
    have hrpow_le : Real.rpow (d i / d_max) a ≤ 1 :=
      Real.rpow_le_one hq_nonneg hq_le ha.le
    rw [distanceFilter_def]
    linarith
  le_one i := by
    have hq_nonneg : 0 ≤ d i / d_max := div_nonneg (hd0 i) hd_pos.le
    have hrpow_nonneg : 0 ≤ Real.rpow (d i / d_max) a := Real.rpow_nonneg hq_nonneg a
    rw [distanceFilter_def]
    linarith
  exists_eq_one := by
    obtain ⟨u₀, hu₀⟩ := hu₀
    refine ⟨u₀, ?_⟩
    simp [distanceFilter_def, hu₀, Real.zero_rpow ha.ne']

/-- Vertex localization measure formula (`Eq. 24`, `one-column.tex:461-469`):
$\zeta_f(\mathbf{x}) = 1 - \frac{\mathbf{x}^{\mathrm{H}} \mathrm{diag}(d(u_0, v_i)^a) \mathbf{x}}
{d_{\max}^a \|\mathbf{x}\|_2^2}$ for `‖x‖ ≠ 0`. -/
theorem distanceVertexLocMeasure_eq [Fintype n] [DecidableEq n]
    {d : n → ℝ} {d_max a : ℝ} (hd_pos : 0 < d_max) (hd0 : ∀ i, 0 ≤ d i)
    {x : EuclideanSpace ℂ n} (hx : ‖x‖ ≠ 0) :
    vertexLocMeasure (distanceFilter d d_max a) x =
      1 - (∑ i : n, Real.rpow (d i) a * ‖x.ofLp i‖ ^ 2) / (Real.rpow d_max a * ‖x‖ ^ 2) := by
  have hnorm_sq : ‖x‖ ^ 2 = ∑ i : n, ‖x.ofLp i‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  have hdmax_rpow : Real.rpow d_max a ≠ 0 := (Real.rpow_pos_of_pos hd_pos a).ne'
  rw [vertexLocMeasure_eq_sum]
  simp only [distanceFilter_def, sub_mul, Finset.sum_sub_distrib, one_mul, ← hnorm_sq, sub_div,
    div_self (pow_ne_zero 2 hx)]
  congr 1
  have hsum :
      ∑ i : n, Real.rpow (d i / d_max) a * ‖x.ofLp i‖ ^ 2 =
        (∑ i : n, Real.rpow (d i) a * ‖x.ofLp i‖ ^ 2) / Real.rpow d_max a := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((d i / d_max) ^ a) * ‖x.ofLp i‖ ^ 2 =
      ((d i) ^ a) * ‖x.ofLp i‖ ^ 2 / (d_max ^ a)
    rw [Real.div_rpow (hd0 i) hd_pos.le, div_mul_eq_mul_div]
  rw [hsum, div_div]

/-- Softened bandlimited spectral filter supported on a spectral subset `S : Finset n`
(`Eq. 23`, `one-column.tex:450-455`). -/
def softBandlimitedFilter [DecidableEq n] (S : Finset n) (w : n → ℝ) (i : n) : ℝ :=
  if i ∈ S then w i else 0

/-- Definitional expansion of `softBandlimitedFilter`. -/
theorem softBandlimitedFilter_def [DecidableEq n] (S : Finset n) (w : n → ℝ) (i : n) :
    softBandlimitedFilter S w i = if i ∈ S then w i else 0 := by rfl

/-- When `0 ≤ w i ≤ 1` on `S` and `w i₀ = 1` for some `i₀ ∈ S`,
`softBandlimitedFilter S w` is a normalized filter. -/
theorem softBandlimitedFilter_isNormalized [DecidableEq n] {S : Finset n} {w : n → ℝ}
    (hw0 : ∀ i ∈ S, 0 ≤ w i) (hw1 : ∀ i ∈ S, w i ≤ 1) (hw_max : ∃ i₀ ∈ S, w i₀ = 1) :
    IsNormalizedFilter (softBandlimitedFilter S w) where
  nonneg i := by
    dsimp [softBandlimitedFilter]
    split_ifs with hi
    · exact hw0 i hi
    · exact le_rfl
  le_one i := by
    dsimp [softBandlimitedFilter]
    split_ifs with hi
    · exact hw1 i hi
    · exact zero_le_one
  exists_eq_one := by
    obtain ⟨i₀, hi₀, hw⟩ := hw_max
    exact ⟨i₀, by simp [softBandlimitedFilter, hi₀, hw]⟩

end ExampleOne

/-! ### Example 2 & Example 3: Parameterized and Spread-Based Localization -/

section ExampleTwoAndThree

variable {n : Type*}

/-- Parameterized spectral localization filter
$\hat{f}_i = 1 - \frac{1}{2} \xi_i^\alpha$ (`Eq. 25`, `one-column.tex:483-485`). -/
def paramLaplacianFilter (ξ : n → ℝ) (α : ℝ) (i : n) : ℝ :=
  1 - (1 / 2 : ℝ) * Real.rpow (ξ i) α

/-- Definitional expansion of `paramLaplacianFilter`. -/
theorem paramLaplacianFilter_def (ξ : n → ℝ) (α : ℝ) (i : n) :
    paramLaplacianFilter ξ α i = 1 - (1 / 2 : ℝ) * Real.rpow (ξ i) α := by rfl

/-- When normalized Laplacian eigenvalues satisfy `0 ≤ ξ i ≤ 2` with `ξ i₀ = 0` and
`0 < α ≤ 1`, `paramLaplacianFilter ξ α` is a normalized filter (`one-column.tex:481-486`). -/
theorem paramLaplacianFilter_isNormalized {ξ : n → ℝ} {α : ℝ}
    (hξ0 : ∀ i, 0 ≤ ξ i) (hξ2 : ∀ i, ξ i ≤ 2) (hξ_zero : ∃ i₀ : n, ξ i₀ = 0)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsNormalizedFilter (paramLaplacianFilter ξ α) where
  nonneg i := by
    have hpow_le : Real.rpow (ξ i) α ≤ Real.rpow 2 α :=
      Real.rpow_le_rpow (hξ0 i) (hξ2 i) hα0.le
    have h2_le : Real.rpow 2 α ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1).trans (by norm_num)
    rw [paramLaplacianFilter_def]
    linarith
  le_one i := by
    have hpow_nonneg : 0 ≤ Real.rpow (ξ i) α := Real.rpow_nonneg (hξ0 i) α
    rw [paramLaplacianFilter_def]
    linarith
  exists_eq_one := by
    obtain ⟨i₀, hi₀⟩ := hξ_zero
    refine ⟨i₀, ?_⟩
    simp [paramLaplacianFilter_def, hi₀, Real.zero_rpow hα0.ne']

/-- **Example 3 (operator identity, `one-column.tex:492-495`)**: For unitary `F` and
$\hat{g}_j = 1 - \frac{1}{2}\xi_j^\alpha$, the fractional spectral localization operator satisfies
$\mathbf{B}^\alpha_g = \mathbf{I} - \frac{1}{2} \bm{\mathcal{L}}^\alpha$. -/
theorem spreadSpecLocOp_eq [Fintype n] [DecidableEq n]
    {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ) (ξ : n → ℝ) (α : ℝ) :
    specLocOp F (paramLaplacianFilter ξ α) =
      1 - ((1 / 2 : ℝ) : ℂ) • graphFractionalLaplacian F ξ α := by
  have hF2 : Fᴴ * F = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hF
  have hdiag :
      vertexLocOp (paramLaplacianFilter ξ α) =
        1 - ((1 / 2 : ℝ) : ℂ) • diagonal (fun i ↦ ((Real.rpow (ξ i) α : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [paramLaplacianFilter_def]
    · simp [hij]
  calc
    specLocOp F (paramLaplacianFilter ξ α)
        = Fᴴ * (1 - ((1 / 2 : ℝ) : ℂ) • diagonal (fun i ↦ ((Real.rpow (ξ i) α : ℝ) : ℂ))) * F := by
          rw [specLocOp_def, hdiag]
    _ = Fᴴ * F -
          ((1 / 2 : ℝ) : ℂ) • (Fᴴ * diagonal (fun i ↦ ((Real.rpow (ξ i) α : ℝ) : ℂ)) * F) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
    _ = 1 - ((1 / 2 : ℝ) : ℂ) • graphFractionalLaplacian F ξ α := by
          rw [hF2, graphFractionalLaplacian_def]

/-- **Example 3 (quadratic form identity, `one-column.tex:510-513`)**:
$\eta^\alpha_g(\mathbf{x}) = 1 - \frac{\mathbf{x}^{\mathrm{H}} \bm{\mathcal{L}}^\alpha
\mathbf{x}}{2 \|\mathbf{x}\|_2^2}$ for `‖x‖ ≠ 0`. -/
theorem spreadSpecLocMeasure_eq [Fintype n] [DecidableEq n]
    {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ) (ξ : n → ℝ) (α : ℝ)
    {x : EuclideanSpace ℂ n} (hx : ‖x‖ ≠ 0) :
    specLocMeasure F (paramLaplacianFilter ξ α) x =
      1 - (⟪x, (graphFractionalLaplacian F ξ α).toEuclideanLin x⟫_ℂ).re / (2 * ‖x‖ ^ 2) := by
  have hxx : (⟪x, (1 : Matrix n n ℂ).toEuclideanLin x⟫_ℂ).re = ‖x‖ ^ 2 := by
    rw [toEuclideanLin, toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq_to_K]
    exact_mod_cast rfl
  rw [specLocMeasure_def, spreadSpecLocOp_eq hF ξ α, map_sub, LinearMap.sub_apply,
    inner_sub_right, Complex.sub_re, hxx, sub_div, div_self (pow_ne_zero 2 hx)]
  congr 1
  have hsmul :
      (((1 / 2 : ℝ) : ℂ) • graphFractionalLaplacian F ξ α).toEuclideanLin x =
        ((1 / 2 : ℝ) : ℂ) • (graphFractionalLaplacian F ξ α).toEuclideanLin x := by
    ext i
    simp [toLpLin_apply]
  rw [hsmul, inner_smul_right, Complex.re_ofReal_mul]
  ring

end ExampleTwoAndThree

/-! ### Example 4: Energy Concentration-Based Localization (`one-column.tex:528-560`) -/

section ExampleFour

variable {n : Type*} [DecidableEq n]

/-- Subset indicator filter $f(v_i) = \mathbf{1}_{v_i \in S}$ (`one-column.tex:533-544`). -/
def indicatorFilter (S : Finset n) (i : n) : ℝ :=
  if i ∈ S then 1 else 0

/-- Definitional expansion of `indicatorFilter`. -/
theorem indicatorFilter_def (S : Finset n) (i : n) :
    indicatorFilter S i = if i ∈ S then 1 else 0 := by rfl

/-- For any nonempty subset `S : Finset n`, `indicatorFilter S` is a normalized filter. -/
theorem indicatorFilter_isNormalized {S : Finset n} (hS : S.Nonempty) :
    IsNormalizedFilter (indicatorFilter S) where
  nonneg i := by
    dsimp [indicatorFilter]
    split_ifs <;> norm_num
  le_one i := by
    dsimp [indicatorFilter]
    split_ifs <;> norm_num
  exists_eq_one := by
    obtain ⟨i₀, hi₀⟩ := hS
    exact ⟨i₀, by simp [indicatorFilter, hi₀]⟩

/-- For an indicator filter,
`vertexLocSqrt (indicatorFilter S) = vertexLocOp (indicatorFilter S)`. -/
theorem vertexLocSqrt_indicator_eq (S : Finset n) :
    vertexLocSqrt (indicatorFilter S) = vertexLocOp (indicatorFilter S) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [vertexLocSqrt_def, vertexLocOp_def, diagonal_apply_eq, indicatorFilter_def]
    split_ifs <;> simp
  · simp [vertexLocSqrt_def, hij]

/-- **Example 4 (`one-column.tex:547`)**: For an indicator filter `1_S`, $\mathbf{D}_f$ is
idempotent: $\mathbf{D}_f^2 = \mathbf{D}_f$. -/
theorem vertexLocOp_indicator_idemp [Fintype n] (S : Finset n) :
    vertexLocOp (indicatorFilter S) * vertexLocOp (indicatorFilter S) =
      vertexLocOp (indicatorFilter S) := by
  rw [← vertexLocSqrt_indicator_eq S,
    vertexLocSqrt_mul_self (f := indicatorFilter S)
      (fun i ↦ by rw [indicatorFilter_def]; split_ifs <;> norm_num),
    vertexLocSqrt_indicator_eq S]

/-- For unitary `F` and indicator spectral filter `1_F`,
$(\mathbf{B}^\alpha_g)^{1/2} = \mathbf{B}^\alpha_g$. -/
theorem specLocSqrt_indicator_eq [Fintype n] (F : Matrix n n ℂ) (Fset : Finset n) :
    specLocSqrt F (indicatorFilter Fset) = specLocOp F (indicatorFilter Fset) := by
  rw [specLocSqrt_def, vertexLocSqrt_indicator_eq, specLocOp_def]

/-- **Example 4 (`one-column.tex:549`)**: For unitary `F` and indicator spectral filter `1_F`,
$\mathbf{B}^\alpha_g$ is idempotent: $(\mathbf{B}^\alpha_g)^2 = \mathbf{B}^\alpha_g$. -/
theorem specLocOp_indicator_idemp [Fintype n] {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    (Fset : Finset n) :
    specLocOp F (indicatorFilter Fset) * specLocOp F (indicatorFilter Fset) =
      specLocOp F (indicatorFilter Fset) := by
  rw [← specLocSqrt_indicator_eq F Fset,
    specLocSqrt_mul_self hF (gHat := indicatorFilter Fset)
      (fun i ↦ by rw [indicatorFilter_def]; split_ifs <;> norm_num),
    specLocSqrt_indicator_eq F Fset]

/-- **Example 4 (`one-column.tex:553-556`)**: For indicator filters `1_S` and `1_F`, the
sandwiched joint operator simplifies to $\mathbf{S}^\alpha_{f,g} =
\mathbf{B}^\alpha_g \mathbf{D}_f \mathbf{B}^\alpha_g$. -/
theorem sandwichedJointOp_indicator_eq [Fintype n] (S : Finset n) (F : Matrix n n ℂ)
    (Fset : Finset n) :
    sandwichedJointOp (indicatorFilter S) F (indicatorFilter Fset) =
      specLocOp F (indicatorFilter Fset) * vertexLocOp (indicatorFilter S) *
        specLocOp F (indicatorFilter Fset) := by
  rw [sandwichedJointOp_def, specLocSqrt_indicator_eq]

/-- **Example 4 (vertex energy ratio, `Eq. 11`, `one-column.tex:247`)**:
$\zeta_{\mathbf{1}_S}(\mathbf{x}) = \frac{\sum_{i \in S} |x_i|^2}{\|\mathbf{x}\|_2^2}$. -/
theorem vertexLocMeasure_indicator_eq [Fintype n] (S : Finset n) (x : EuclideanSpace ℂ n) :
    vertexLocMeasure (indicatorFilter S) x =
      (∑ i ∈ S, ‖x.ofLp i‖ ^ 2) / ‖x‖ ^ 2 := by
  rw [vertexLocMeasure_eq_sum]
  congr 1
  have hterm :
      (∑ i : n, indicatorFilter S i * ‖x.ofLp i‖ ^ 2) =
        ∑ i ∈ Finset.univ.filter (· ∈ S), ‖x.ofLp i‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [indicatorFilter]
    split_ifs <;> simp
  rw [hterm]
  congr 1
  ext i
  simp

/-- **Example 4 (fractional spectral energy ratio, `Eq. 11`, `one-column.tex:251`)**:
$\eta^\alpha_{\mathbf{1}_F}(\mathbf{x}) =
\frac{\sum_{j \in F} |\hat{x}_j|^2}{\|\mathbf{x}\|_2^2}$. -/
theorem specLocMeasure_indicator_eq [Fintype n] {F : Matrix n n ℂ} (hF : F ∈ unitaryGroup n ℂ)
    (Fset : Finset n) (x : EuclideanSpace ℂ n) :
    specLocMeasure F (indicatorFilter Fset) x =
      (∑ j ∈ Fset, ‖(gfrft F x).ofLp j‖ ^ 2) / ‖x‖ ^ 2 := by
  rw [specLocMeasure_eq_vertexLocMeasure_gfrft hF, vertexLocMeasure_indicator_eq, norm_gfrft hF]

end ExampleFour

/-! ### Concrete Intended-Domain Non-Vacuity Witness (`P₂` at `α = 1 / 2`) -/

section ConcreteWitness

/-- Adjacency matrix of the undirected 2-vertex path graph $P_2$. -/
def pathTwoAdj : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- `pathTwoAdj` defines a weighted undirected graph. -/
theorem pathTwo_isWeightedGraph : IsWeightedGraph pathTwoAdj where
  symm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pathTwoAdj]
  nonneg i j := by
    fin_cases i <;> fin_cases j <;> simp [pathTwoAdj]

/-- The 2-point normalized Hadamard/DFT eigenbasis matrix $\mathbf{Q} = \frac{1}{\sqrt{2}}
\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ of $P_2$. -/
def pathTwoHadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (-1 : ℂ) else 1

/-- `pathTwoHadamard` is unitary (`pathTwoHadamard ∈ unitaryGroup (Fin 2) ℂ`). -/
theorem pathTwoHadamard_mem_unitaryGroup :
    pathTwoHadamard ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  fin_cases i <;> fin_cases j <;>
    simp [pathTwoHadamard, Matrix.mul_apply, Fin.sum_univ_two, hsq]
  norm_num

/-- The GFRFT matrix $\mathbf{F}^\alpha$ on $P_2$ with eigenphases $\theta = (0, \pi)$. -/
def pathTwoGfrft (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  gfrftMatrix pathTwoHadamard (fun i : Fin 2 ↦ if i = 0 then 0 else Real.pi) α

/-- For every $\alpha \in \mathbb{R}$, `pathTwoGfrft α` is unitary. -/
theorem pathTwoGfrft_mem_unitaryGroup (α : ℝ) :
    pathTwoGfrft α ∈ unitaryGroup (Fin 2) ℂ :=
  gfrftMatrix_mem_unitaryGroup pathTwoHadamard_mem_unitaryGroup _ α

/-- Explicit entries of `pathTwoGfrft (1 / 2)`:
$\mathbf{F}^{1/2} = \frac{1}{2} \begin{pmatrix} 1 + \mathrm{i} & 1 - \mathrm{i} \\
1 - \mathrm{i} & 1 + \mathrm{i} \end{pmatrix}$. -/
theorem pathTwoGfrft_half_apply (i j : Fin 2) :
    pathTwoGfrft (1 / 2) i j =
      if i = j then (1 + Complex.I) / 2 else (1 - Complex.I) / 2 := by
  have hexp1 : Complex.exp (Complex.I * (2 : ℂ)⁻¹ * (Real.pi : ℝ)) = Complex.I := by
    have harg :
        Complex.I * (2 : ℂ)⁻¹ * (Real.pi : ℝ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (1 / 2 : ℂ) := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  suffices h :
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (2 : ℂ)⁻¹ * (Real.pi : ℝ)) *
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if i = j then (1 : ℂ) else -1) =
        if i = j then (1 + Complex.I) / 2 else (1 - Complex.I) / 2 by
    fin_cases i <;> fin_cases j <;>
      simpa [pathTwoGfrft, gfrftMatrix_def, pathTwoHadamard, Matrix.mul_apply,
        Fin.sum_univ_two] using h
  fin_cases i <;> fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte]
      rw [hexp1]
      ring_nf
      rw [hsq]
      ring

/-- On $P_2$ at $\alpha = 1/2$ with vertex set $S = \{0\}$ and spectral set $\mathcal{F} = \{0\}$,
the sandwiched joint operator equals $\mathbf{S}^{1/2}_{f,g} = \frac{1}{2} \mathbf{B}^{1/2}_g$,
so its spectral norm satisfies $\sigma_1 = 1 / 2 < 1$ (verifying the non-degeneracy hypothesis
$\sigma_1 < 1$ of Lemma 1 and Theorem 3 on a genuine complex non-diagonal GFRFT). -/
theorem pathTwo_sandwichedMaxEig_lt_one :
    sandwichedMaxEig (indicatorFilter ({0} : Finset (Fin 2)))
      (pathTwoGfrft (1 / 2)) (indicatorFilter ({0} : Finset (Fin 2))) < 1 := by
  let f := indicatorFilter ({0} : Finset (Fin 2))
  let F := pathTwoGfrft (1 / 2)
  have hF : F ∈ unitaryGroup (Fin 2) ℂ := pathTwoGfrft_mem_unitaryGroup (1 / 2)
  have hS :
      sandwichedJointOp f F f = ((1 / 2 : ℝ) : ℂ) • specLocOp F f := by
    dsimp [f, F]
    rw [sandwichedJointOp_indicator_eq]
    ext i j
    have hstarI : star Complex.I = -Complex.I := by simp
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc
        Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -Complex.I := by rw [Complex.I_sq]; ring
    have hI4 : Complex.I ^ 4 = 1 := by
      calc
        Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = 1 := by rw [Complex.I_sq]; norm_num
    fin_cases i <;> fin_cases j <;>
      · rw [specLocOp_def, vertexLocOp_def]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, conjTranspose_apply,
          Matrix.smul_apply, indicatorFilter_def, Fin.zero_eta, Fin.isValue, Fin.mk_one,
          zero_ne_one, one_ne_zero, ↓reduceIte, Finset.mem_singleton]
        repeat rw [pathTwoGfrft_half_apply]
        simp only [Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, star_div₀, star_add,
          star_sub, star_one, hstarI, star_ofNat, Complex.ofReal_one, Complex.ofReal_zero,
          Complex.ofReal_div, Complex.ofReal_ofNat, Complex.real_smul]
        ring_nf
        simp only [Complex.I_sq, hI3, hI4]
        ring
  have hnorm : ‖sandwichedJointOp f F f‖ = 1 / 2 := by
    rw [hS, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      specLocOp_l2_opNorm hF (indicatorFilter_isNormalized ⟨0, by simp⟩), mul_one]
  rw [sandwichedMaxEig_eq_l2_opNorm (indicatorFilter_isNormalized ⟨0, by simp⟩).nonneg, hnorm]
  norm_num

/-- **Theorem 3 complementary-corner witness (`README.md#formalization-notes`)**: On $P_2$ at
$\alpha = 1/2$ with
$S = \{0\}$ and $\mathcal{F} = \{0\}$, the unit signal $\mathbf{x} = \mathbf{F}^{-1/2} e_1$
has $\zeta_f(\mathbf{x}) = 1 / 2$, $\eta^{1/2}_g(\mathbf{x}) = 0$, and
$\eta^{1/2}_{\bar{g}}(\mathbf{x}) = 1 - \eta^{1/2}_g(\mathbf{x}) = 1$, satisfying the true
complementary bound $\eta^{1/2}_{\bar{g}}(\mathbf{x}) \le \gamma_{f,\bar{g}}(\zeta_f(\mathbf{x}))$.
By contrast, the literal double-complement quantity $1 - \eta^{1/2}_{\bar{g}}(\mathbf{x}) = 0$
vanishes at the bottom-right corner and does not activate the corner guard
$\zeta_f(\mathbf{x})(1 - \eta^{1/2}_{\bar{g}}(\mathbf{x})) \ge
\sigma_1(\mathbf{S}^{1/2}_{f,\bar{g}})$. -/
theorem pathTwo_complementary_corner_witness :
    let f := indicatorFilter ({0} : Finset (Fin 2))
    let F := pathTwoGfrft (1 / 2)
    let x := invGfrft F (EuclideanSpace.single 1 1)
    ‖x‖ = 1 ∧
      vertexLocMeasure f x = 1 / 2 ∧
      specLocMeasure F f x = 0 ∧
      specLocMeasure F (compFilter f) x = 1 ∧
      1 - specLocMeasure F (compFilter f) x = 0 := by
  intro f F x
  have hF : F ∈ unitaryGroup (Fin 2) ℂ := pathTwoGfrft_mem_unitaryGroup (1 / 2)
  have hgx : gfrft F x = EuclideanSpace.single 1 1 := by
    have hF1 : F * Fᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hF
    dsimp [x]
    rw [gfrft_def, invGfrft_def, ← LinearMap.comp_apply, toEuclideanLin, ← toLpLin_mul, hF1,
      toLpLin_one, LinearMap.id_apply]
  have hx : ‖x‖ = 1 := by
    rw [← norm_gfrft hF x, hgx]
    simp
  have hx0 : x.ofLp 0 = (1 + Complex.I) / 2 := by
    dsimp [F, x]
    rw [invGfrft_def, toLpLin_apply]
    simp only [mulVec, dotProduct, Fin.sum_univ_two, conjTranspose_apply]
    repeat rw [pathTwoGfrft_half_apply]
    simp
  have hzeta : vertexLocMeasure f x = 1 / 2 := by
    rw [vertexLocMeasure_eq_sum, hx, one_pow, div_one]
    dsimp [f]
    simp only [indicatorFilter_def, Fin.sum_univ_two, Finset.mem_singleton, ↓reduceIte,
      one_ne_zero, one_mul, zero_mul, add_zero]
    have hnorm1I : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
      norm_num
    rw [hx0, norm_div, RCLike.norm_ofNat, div_pow, hnorm1I]
    norm_num
  have heta : specLocMeasure F f x = 0 := by
    rw [specLocMeasure_eq_vertexLocMeasure_gfrft hF, hgx, vertexLocMeasure_eq_sum]
    dsimp [f]
    simp [indicatorFilter_def]
  have heta_comp : specLocMeasure F (compFilter f) x = 1 := by
    rw [specLocMeasure_compFilter hF f hx, heta, sub_zero]
  refine ⟨hx, hzeta, heta, heta_comp, by rw [heta_comp, sub_self]⟩

end ConcreteWitness

end Papers.arxiv_2607_06574
