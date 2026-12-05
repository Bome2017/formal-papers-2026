module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, "Concavity of Tsallis Entropy
   and Tsallis Entropy Power along Heat Flow", arXiv:2601.12944 (v3),
   https://arxiv.org/abs/2601.12944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12944.HeatFlowSharpBounds

/-!
# Heat-Flow Functional Inequalities and Dirichlet Energy Monotonicity

Non-positivity of the Dirichlet energy derivative $\frac{d}{dt}\frac{1}{2}\int_E \|\nabla u_t\|^2$
and Fisher information derivative $\frac{d}{dt} I(\phi_t)$ along the heat flow from Section 4 of
Lukang Sun, *Concavity of Tsallis Entropy and Tsallis Entropy Power along Heat
Flow* (`arXiv:2601.12944v3`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), building on the sharp dimension-free bounds $A \le 3D$ (Proposition 3) and $B \le
9D$ (Lemma 5, `\eqref{eq:grad-four-upper-nine-D}`) from
`HeatFlowSharpBounds`:
- Non-positivity of $\frac{d}{dt}\frac{1}{2}\int_E \|\nabla u_t\|^2\,dx$:
  - in $d = 1$ for all $\delta \ge -1/3$ ($q \in (0, 3]$) under $\delta \le 1$ or
    $u_{2t}^2 \in L^1(E)$ (`deriv_half_integral_norm_grad_sq_nonpos_oneDim`), together with
    $\delta \le 1$ (`_of_le_one`), polynomial-moment (`_of_moment`, $k > (\delta - 1)/2$), and
    finite-second-moment (`_of_hasFiniteSecondMoment`, $\delta < 5$) specializations;
  - in arbitrary dimension for $\delta \in [-1/3, 1]$ ($q \in [1, 3]$) via Proposition 2
    ($0 \le D + A$) and Proposition 3 ($A \le 3D$)
    (`deriv_half_integral_norm_grad_sq_nonpos_multiDim`);
- Fisher information monotonicity $\frac{d}{dt} I(\phi_t) \le 0$
  (`deriv_densityFisherInfo_heatFlow_nonpos`).

## Main declarations

- `deriv_half_integral_norm_grad_sq_nonpos_oneDim`,
  `deriv_half_integral_norm_grad_sq_nonpos_oneDim_of_le_one`,
  `deriv_half_integral_norm_grad_sq_nonpos_oneDim_of_moment`,
  `deriv_half_integral_norm_grad_sq_nonpos_oneDim_of_hasFiniteSecondMoment`.
- `deriv_half_integral_norm_grad_sq_nonpos_multiDim`.
- `deriv_densityFisherInfo_heatFlow_nonpos`.

## Source correspondence

- `mm.tex`, Section 4:
  - Proof of Theorem 1 (`\label{thm:ieee1}`, lines 1385–1403):
    `deriv_half_integral_norm_grad_sq_nonpos_oneDim` ($\delta \in [-1/3, \infty)$) and
    `deriv_half_integral_norm_grad_sq_nonpos_multiDim` ($\delta \in [-1/3, 1]$).
  - Monotonicity of Fisher information (Section 2 `\label{sec:1}` & Section 4 `\label{sec:3}`):
    `deriv_densityFisherInfo_heatFlow_nonpos`.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section DirichletMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- **Non-positivity of $\frac{d}{dt}\frac{1}{2}\int_E \|\nabla u_t\|^2\,dx$ in $d = 1$
($L^2$ transfer version)**: for `finrank ℝ E = 1`, $\delta \ge -1/3$ ($q \in (0, 3]$), $t > 0$,
and $\delta \le 1$ or $u_{2t}^2 \in L^1(E)$,
$$\frac{d}{dt}\frac{1}{2}\int_E \|\nabla u_t(x)\|^2\,dx \le 0.$$ -/
theorem deriv_half_integral_norm_grad_sq_nonpos_oneDim
    (hd : finrank ℝ E = 1) {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ_lo : -(1 / 3 : ℝ) ≤ δ)
    {t : ℝ} (ht : 0 < t)
    (h2t : δ ≤ 1 ∨ Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume) :
    deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2) t ≤ 0 := by
  have hδ0 : -1 < δ := by linarith
  rw [(hasDerivAt_half_integral_norm_grad_sq_transformedDensity_of_integrable
    hφ hδ0 ht h2t).deriv]
  have _hD_nn : 0 ≤ ∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2 :=
    integral_nonneg fun x ↦ sq_nonneg _
  have h3AB := three_mul_integral_laplacian_mul_norm_grad_sq_div_finrank_one_of_integrable
    hd hφ hδ0 h2t ht
  have hB_nn : 0 ≤ ∫ x : E, ‖∇ (transformedDensity δ φ₀ t) x‖ ^ 4 /
      (transformedDensity δ φ₀ t x) ^ 2 :=
    integral_nonneg fun x ↦ div_nonneg (pow_nonneg (norm_nonneg _) 4) (sq_nonneg _)
  have hA_le := integral_laplacian_mul_norm_grad_sq_div_le_of_integrable hφ hδ0 h2t ht
  rcases le_or_gt 0 δ with _hδ_nn | _hδ_neg
  · nlinarith
  · nlinarith

/-- **Non-positivity of $\frac{d}{dt}\frac{1}{2}\int_E \|\nabla u_t\|^2\,dx$ in $d = 1$ for
$\delta \in [-1/3, 1]$ ($q \in [1, 3]$)**: specialization of
`deriv_half_integral_norm_grad_sq_nonpos_oneDim` to $\delta \le 1$. -/
theorem deriv_half_integral_norm_grad_sq_nonpos_oneDim_of_le_one
    (hd : finrank ℝ E = 1) {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ_lo : -(1 / 3 : ℝ) ≤ δ)
    (hδ_hi : δ ≤ 1) {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2) t ≤ 0 :=
  deriv_half_integral_norm_grad_sq_nonpos_oneDim hd hφ hδ_lo ht (Or.inl hδ_hi)

/-- **Non-positivity of $\frac{d}{dt}\frac{1}{2}\int_E \|\nabla u_t\|^2\,dx$ in $d = 1$ for
$\delta > 1$ ($q \in (0, 1)$) under a polynomial moment**: if
$\int_{\mathbb{R}} (1 + \|x\|)^k \phi_0(x)\,dx < \infty$ with $k > (\delta - 1) / 2$, then
$\frac{d}{dt}\frac{1}{2}\int_E \|\nabla u_t(x)\|^2\,dx \le 0$ for every $t > 0$. -/
theorem deriv_half_integral_norm_grad_sq_nonpos_oneDim_of_moment
    (hd : finrank ℝ E = 1) {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ} (hδ : 1 < δ)
    {k : ℝ} (hk : (δ - 1) / 2 < k)
    (hmom : Integrable (fun x : E ↦ (1 + ‖x‖) ^ k * φ₀ x) volume)
    {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2) t ≤ 0 := by
  set q : ℝ := 2 / (1 + δ)
  have h1d_pos : 0 < 1 + δ := by linarith
  have hq0 : 0 < q := by dsimp only [q]; positivity
  have hq1 : q < 1 := by dsimp only [q]; rw [div_lt_one h1d_pos]; linarith
  have hk' : ((finrank ℝ E : ℝ) * (1 - q)) / q < k := by
    rw [hd, Nat.cast_one, one_mul]
    have hident : (1 - q) / q = (δ - 1) / 2 := by
      dsimp only [q]; field_simp [h1d_pos.ne']; ring
    rwa [hident]
  have h2t_pos : 0 < 2 * t := by positivity
  have hint_hf := integrable_heatFlow_rpow_of_moment hφ hq0 hq1 hk' hmom h2t_pos
  have hint_sq : Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume := by
    refine hint_hf.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [q]
    rw [transformedDensity_apply, ← Real.rpow_natCast,
      ← Real.rpow_mul (heatFlow_nonneg hφ h2t_pos x), Nat.cast_ofNat]
    congr 1; ring
  exact deriv_half_integral_norm_grad_sq_nonpos_oneDim hd hφ (by linarith) ht (Or.inr hint_sq)

/-- **Non-positivity of $\frac{d}{dt}\frac{1}{2}\int_E \|\nabla u_t\|^2\,dx$ in $d = 1$ under
finite second moment**: if `finrank ℝ E = 1` and $\phi_0$ has finite second moment, then
$\frac{d}{dt}\frac{1}{2}\int_E \|\nabla u_t(x)\|^2\,dx \le 0$ for all $\delta \in [-1/3, 5)$ and
$t > 0$. -/
theorem deriv_half_integral_norm_grad_sq_nonpos_oneDim_of_hasFiniteSecondMoment
    (hd : finrank ℝ E = 1) {φ₀ : E → ℝ}
    (hφ : InformationTheory.HasFiniteSecondMoment φ₀) {δ : ℝ} (hδ_lo : -(1 / 3 : ℝ) ≤ δ)
    (hδ_hi : δ < 5) {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2) t ≤ 0 := by
  rcases le_or_gt δ 1 with hδ1 | hδ_gt
  · exact deriv_half_integral_norm_grad_sq_nonpos_oneDim hd hφ.1 hδ_lo ht (Or.inl hδ1)
  · set q : ℝ := 2 / (1 + δ)
    have h1d_pos : 0 < 1 + δ := by linarith
    have hq_lo : 1 / 3 < q := by dsimp only [q]; rw [lt_div_iff₀ h1d_pos]; linarith
    have hq_hi : q < 1 := by dsimp only [q]; rw [div_lt_one h1d_pos]; linarith
    have h2t_pos : 0 < 2 * t := by positivity
    have hint_hf := integrable_heatFlow_rpow_of_hasFiniteSecondMoment_oneDim
      hd hφ hq_lo hq_hi h2t_pos
    have hint_sq : Integrable (fun x : E ↦ (transformedDensity δ φ₀ (2 * t) x) ^ 2) volume := by
      refine hint_hf.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only [q]
      rw [transformedDensity_apply, ← Real.rpow_natCast,
        ← Real.rpow_mul (heatFlow_nonneg hφ.1 h2t_pos x), Nat.cast_ofNat]
      congr 1; ring
    exact deriv_half_integral_norm_grad_sq_nonpos_oneDim hd hφ.1 hδ_lo ht (Or.inr hint_sq)

/-- **Sharp multidimensional non-positivity of $\frac{d}{dt}\frac{1}{2}\int_E \|\nabla u_t\|^2$**:
for $\delta \in [-1/3, 1]$ ($q \in [1, 3]$) in any finite-dimensional inner product space $E$ and
$t > 0$,
$$\frac{d}{dt}\frac{1}{2}\int_E \|\nabla u_t(x)\|^2\,dx \le 0.$$ -/
theorem deriv_half_integral_norm_grad_sq_nonpos_multiDim {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {δ : ℝ}
    (hδ_lo : -(1 / 3 : ℝ) ≤ δ) (hδ_hi : δ ≤ 1) {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity δ φ₀ s) x‖ ^ 2) t ≤ 0 := by
  have hδ0 : -1 < δ := by linarith
  rw [(hasDerivAt_half_integral_norm_grad_sq_transformedDensity hφ hδ0 hδ_hi ht).deriv]
  have hD_nn : 0 ≤ ∫ x : E, (Δ (transformedDensity δ φ₀ t) x) ^ 2 :=
    integral_nonneg fun x ↦ sq_nonneg _
  rcases le_or_gt δ 0 with hδ_le0 | hδ_gt0
  · have hA_le := integral_laplacian_mul_norm_grad_sq_div_le hφ hδ0 hδ_hi ht
    nlinarith
  · have hDA := (integral_hessian_sub_gradOuter_eq hφ hδ0 hδ_hi ht).2.2
    nlinarith

/-- **Monotonicity of Fisher information along the heat flow**: for any probability density
$\phi_0$ and $t > 0$,
$$\frac{d}{dt} I(\phi_t) \le 0.$$ -/
theorem deriv_densityFisherInfo_heatFlow_nonpos {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ InformationTheory.densityFisherInfo (heatFlow φ₀ s)) t ≤ 0 := by
  have heq : (fun s : ℝ ↦ InformationTheory.densityFisherInfo (heatFlow φ₀ s)) =ᶠ[𝓝 t]
      fun s : ℝ ↦ 8 * ((1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity 1 φ₀ s) x‖ ^ 2) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [densityFisherInfo_heatFlow_eq hφ hs]; ring
  have hd_diff : DifferentiableAt ℝ
      (fun s : ℝ ↦ (1 / 2 : ℝ) * ∫ x : E, ‖∇ (transformedDensity 1 φ₀ s) x‖ ^ 2) t :=
    (hasDerivAt_half_integral_norm_grad_sq_transformedDensity hφ (by norm_num : (-1 : ℝ) < 1)
      le_rfl ht).differentiableAt
  rw [heq.deriv_eq, deriv_const_mul _ hd_diff]
  have hd_le := deriv_half_integral_norm_grad_sq_nonpos_multiDim hφ (δ := 1)
    (by norm_num) le_rfl ht
  linarith

end DirichletMonotonicity

end Papers.arxiv_2601_12944
