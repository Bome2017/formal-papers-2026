module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Dent, Jared Tanner, "How Controlling
   the Variance can Improve Training Stability of Sparsely Activated DNNs and CNNs",
   arXiv:2602.05779 (v2), https://arxiv.org/abs/2602.05779. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05779.Activations

/-!
# Edge-of-Chaos Variance Propagation, Susceptibility $\chi_1$, and Initialization

This module formalizes the infinite-width variance propagation map, local fixed-point stability,
susceptibility $\chi_1$, large-width training stability (Definition 2.1), Edge-of-Chaos parameter
formulas, and backpropagated error scaling from Section 2 and Appendix A of Emily Dent and Jared
Tanner, *"How Controlling the Variance can Improve Training Stability of Sparsely Activated DNNs and
CNNs"* (`arXiv:2602.05779v2`) under standard Lean axioms:

1. **Variance propagation map and local fixed-point stability (Section 2)**:
   - The single-layer infinite-width variance map `varianceMap` ($V(q)$) and its expectation
     representation under `ProbabilityTheory.gaussianReal 0 1`.
   - Local fixed-point convergence `exists_pos_tendsto_of_abs_deriv_lt_one`: when $V(q^*) = q^*$,
     $V$ is differentiable at $q^*$, and $|V'(q^*)| < 1$, there exists $\delta > 0$ such that
     every orbit $q^{(\ell+1)} = V(q^{(\ell)})$ with $|q^{(0)} - q^*| < \delta$ satisfies
     $q^{(\ell)} \to q^*$ and $V(q^{(\ell)}) \to q^*$ as $\ell \to \infty$.
2. **Susceptibility $\chi_1$, training stability (Definition 2.1), and Edge-of-Chaos formulas**:
   - Susceptibility `chiOne` ($\chi_1(q)$), cumulative susceptibility product `cumChiOne`
     ($\prod_{\ell=1}^L \chi_{1,\phi}(q^{(\ell)})$), and Definition 2.1
     (, `main.tex:275–277`, Section 2): `IsTrainingStable`
     requiring uniform positive lower and upper bounds independent of depth $L$, together with
     Edge-of-Chaos stability `isTrainingStable_eoc`, exponential instability outside $\chi_1 = 1$
     (`not_isTrainingStable_of_lower_bound`, `not_isTrainingStable_of_upper_bound`), and the
     constant-variance characterization `isTrainingStable_const_iff_eq_one`.
   - Diagonal Jacobian moments `diagJacobianMoment` ($\mu_k$) and Edge-of-Chaos parameter formulas
     `eocWeightVar` and `eocBiasVar` achieving $\chi_1(q^*) = 1$ and $V(q^*) = q^*$.
   - Variable-width and constant-width backpropagated error second-moment recursions from
     Appendix A (, `main.tex:674–678`):
     `errorSecondMoment_telescoping`, `errorSecondMoment_product`,
     `errorSecondMoment_forward_product`, `errorSecondMoment_constWidth`,
     `errorSecondMoment_constWidth_tail`, `errorSecondMoment_forward_constWidth`, and the
     backward-vs-forward counterexample `errorSecondMoment_backward_ne_forward_pow`.

## Main declarations

* `Papers.arxiv_2602_05779.varianceMap`,
  `Papers.arxiv_2602_05779.exists_pos_tendsto_of_abs_deriv_lt_one`
* `Papers.arxiv_2602_05779.chiOne`, `Papers.arxiv_2602_05779.diagJacobianMoment`,
  `Papers.arxiv_2602_05779.eocWeightVar`, `Papers.arxiv_2602_05779.eocBiasVar`,
  `Papers.arxiv_2602_05779.chiOne_eocWeightVar`,
  `Papers.arxiv_2602_05779.varianceMap_eocWeightVar_eocBiasVar`
* `Papers.arxiv_2602_05779.cumChiOne`, `Papers.arxiv_2602_05779.cumChiOne_def`,
  `Papers.arxiv_2602_05779.cumChiOne_zero`, `Papers.arxiv_2602_05779.cumChiOne_succ`,
  `Papers.arxiv_2602_05779.cumChiOne_const`, `Papers.arxiv_2602_05779.IsTrainingStable`,
  `Papers.arxiv_2602_05779.isTrainingStable_def`,
  `Papers.arxiv_2602_05779.isTrainingStable_of_const_eq_one`,
  `Papers.arxiv_2602_05779.isTrainingStable_eoc`,
  `Papers.arxiv_2602_05779.not_isTrainingStable_of_lower_bound`,
  `Papers.arxiv_2602_05779.not_isTrainingStable_of_upper_bound`,
  `Papers.arxiv_2602_05779.isTrainingStable_const_iff_eq_one`
* `Papers.arxiv_2602_05779.errorSecondMoment_telescoping`,
  `Papers.arxiv_2602_05779.errorSecondMoment_product`,
  `Papers.arxiv_2602_05779.errorSecondMoment_forward_product`,
  `Papers.arxiv_2602_05779.errorSecondMoment_constWidth`,
  `Papers.arxiv_2602_05779.errorSecondMoment_constWidth_tail`,
  `Papers.arxiv_2602_05779.errorSecondMoment_forward_constWidth`,
  `Papers.arxiv_2602_05779.errorSecondMoment_backward_ne_forward_pow`

## Source correspondence

* Section 2 (`eq:vmap_general`, `chi_general_eq`, Definition 2.1 ,
  `main.tex:275–277`): `varianceMap`, `exists_pos_tendsto_of_abs_deriv_lt_one`, `chiOne`,
  `eocWeightVar`, `eocBiasVar`, `chiOne_eocWeightVar`, `varianceMap_eocWeightVar_eocBiasVar`,
  `cumChiOne`, `cumChiOne_def`, `cumChiOne_zero`, `cumChiOne_succ`, `cumChiOne_const`,
  `IsTrainingStable`, `isTrainingStable_def`, `isTrainingStable_of_const_eq_one`,
  `isTrainingStable_eoc`, `not_isTrainingStable_of_lower_bound`,
  `not_isTrainingStable_of_upper_bound`, `isTrainingStable_const_iff_eq_one` (see
  `CorrelationMap.lean` for `correlationMap` and $R'_\phi(1^-) = \chi_1(q^*)$).
* Appendix A (`app_further_on_chi`, `main.tex:674–678`; `eq:moments_of_diag_jacobian_general`,
  `main.tex:682`): `errorSecondMoment_telescoping`, `errorSecondMoment_product`,
  `errorSecondMoment_forward_product`, `errorSecondMoment_constWidth`,
  `errorSecondMoment_constWidth_tail`, `errorSecondMoment_forward_constWidth`,
  `errorSecondMoment_backward_ne_forward_pow`, `diagJacobianMoment`,
  `chiOne_eq_mul_diagJacobianMoment_one` (see `JacobianSpectrum.lean` for the multi-layer chain
  rule and $J J^T$ trace/spectral analysis).

## Formalization notes

* Appendix A (, `main.tex:674–678` of `arXiv:2602.05779v2`) writes the
  backward backpropagation recurrence
  $\tilde{v}^{(\ell)} = \tilde{v}^{(\ell+1)} (N_{\ell+1}/N_\ell)\chi_1$ and then writes the
  forward-indexed constant-width power law $\tilde{v}^{(\ell)} = \tilde{v}^{(0)} \chi_1^\ell$. For
  constant nonzero width $N_\ell = N_0$ and $\chi_1 = \mathrm{chiOne}\;\mathrm{id}\;2\;1 = 2$ (and
  on $\mathrm{crelu}\;1\;1$ in `StabilitySynthesis.lean`), $\tilde{v}^{(\ell)} = (1/2)^\ell$
  satisfies the backward recurrence while
  $\tilde{v}^{(1)} = 1/2 \ne 2 = \tilde{v}^{(0)} \chi_1^1$
  (`errorSecondMoment_backward_ne_forward_pow`); the exact constant-width consequences are
  `errorSecondMoment_constWidth` ($\tilde{v}^{(0)} = \tilde{v}^{(L)} \chi_1^L$),
  `errorSecondMoment_constWidth_tail` ($\tilde{v}^{(\ell)} = \tilde{v}^{(L)} \chi_1^{L-\ell}$),
  and `errorSecondMoment_forward_constWidth` (forward indexing).
-/

public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Topology NNReal

namespace Papers.arxiv_2602_05779

/-- The single-layer infinite-width variance propagation map
$V(q) = \sigma_w^2 \int_{\mathbb{R}} [\phi(\sqrt{q}\,z)]^2 \gamma(dz) + \sigma_b^2$. -/
def varianceMap (φ : ℝ → ℝ) (σwSq σbSq q : ℝ) : ℝ :=
  σwSq * (∫ z : ℝ, (φ (√q * z)) ^ 2 * gaussianPDFReal 0 1 z) + σbSq

/-- Unapplied defining equation for `varianceMap`. -/
theorem varianceMap_def (φ : ℝ → ℝ) (σwSq σbSq : ℝ) :
    varianceMap φ σwSq σbSq =
      fun q ↦ σwSq * (∫ z : ℝ, (φ (√q * z)) ^ 2 * gaussianPDFReal 0 1 z) + σbSq := by
  rfl

/-- Pointwise evaluation formula for `varianceMap`. -/
theorem varianceMap_apply (φ : ℝ → ℝ) (σwSq σbSq q : ℝ) :
    varianceMap φ σwSq σbSq q =
      σwSq * (∫ z : ℝ, (φ (√q * z)) ^ 2 * gaussianPDFReal 0 1 z) + σbSq := by
  rfl

/-- Representation of `varianceMap` as an expectation under the canonical standard Gaussian
measure `ProbabilityTheory.gaussianReal 0 1`. -/
theorem varianceMap_eq_integral_gaussianReal (φ : ℝ → ℝ) (σwSq σbSq q : ℝ) :
    varianceMap φ σwSq σbSq q =
      σwSq * (∫ z : ℝ, (φ (√q * z)) ^ 2 ∂gaussianReal 0 1) + σbSq := by
  rw [varianceMap_apply, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp [smul_eq_mul, mul_comm]

/-- If $q^*$ is a fixed point of $V$ ($V(q^*) = q^*$) at which $V$ is differentiable with
$|V'(q^*)| < 1$, then there exists $\delta > 0$ such that every orbit $q^{(\ell+1)} = V(q^{(\ell)})$
starting within $|q^{(0)} - q^*| < \delta$ satisfies $q^{(\ell)} \to q^*$ and
$V(q^{(\ell)}) \to q^*$ as $\ell \to \infty$. -/
theorem exists_pos_tendsto_of_abs_deriv_lt_one {V : ℝ → ℝ} {qStar : ℝ}
    (hfp : V qStar = qStar) (hdiff : DifferentiableAt ℝ V qStar)
    (hderiv : |deriv V qStar| < 1) :
    ∃ δ > 0, ∀ q : ℕ → ℝ, (∀ ℓ, q (ℓ + 1) = V (q ℓ)) → |q 0 - qStar| < δ →
      Tendsto q atTop (𝓝 qStar) ∧ Tendsto (fun ℓ ↦ V (q ℓ)) atTop (𝓝 qStar) := by
  set Λ := (|deriv V qStar| + 1) / 2
  set ε := (1 - |deriv V qStar|) / 2
  have hε_pos : 0 < ε := by simp only [ε]; linarith
  have hΛ_nonneg : 0 ≤ Λ := by positivity
  have hΛ_lt : Λ < 1 := by simp only [Λ]; linarith
  rcases Metric.eventually_nhds_iff.mp (hdiff.hasDerivAt.isLittleO.bound hε_pos) with
    ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun q hrec hq0 ↦ ?_⟩
  have hstep : ∀ x, |x - qStar| < δ → |V x - qStar| ≤ Λ * |x - qStar| ∧ |V x - qStar| < δ := by
    intro x hx
    have hlin := hδ (by rwa [Real.dist_eq] : dist x qStar < δ)
    simp only [Real.norm_eq_abs, smul_eq_mul, hfp] at hlin
    have htri : |V x - qStar| ≤
        |V x - qStar - (x - qStar) * deriv V qStar| + |(x - qStar) * deriv V qStar| := by
      simpa using abs_add_le (V x - qStar - (x - qStar) * deriv V qStar)
        ((x - qStar) * deriv V qStar)
    rw [abs_mul] at htri
    have hsum : ε * |x - qStar| + |x - qStar| * |deriv V qStar| = Λ * |x - qStar| := by
      simp only [Λ, ε]; ring
    have hle : |V x - qStar| ≤ Λ * |x - qStar| := by linarith
    exact ⟨hle, by linarith [mul_le_mul_of_nonneg_right hΛ_lt.le (abs_nonneg (x - qStar))]⟩
  have horbit : ∀ ℓ, |q ℓ - qStar| < δ ∧ |q ℓ - qStar| ≤ Λ ^ ℓ * |q 0 - qStar| := by
    intro ℓ
    induction ℓ with
    | zero => exact ⟨hq0, by simp⟩
    | succ k ih =>
      rw [hrec k, pow_succ', mul_assoc]
      exact ⟨(hstep (q k) ih.1).2,
        (hstep (q k) ih.1).1.trans (mul_le_mul_of_nonneg_left ih.2 hΛ_nonneg)⟩
  have hq_lim : Tendsto q atTop (𝓝 qStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpow : Tendsto (fun ℓ : ℕ ↦ Λ ^ ℓ * |q 0 - qStar|) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hΛ_nonneg hΛ_lt).mul_const |q 0 - qStar|
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun ℓ ↦ Real.norm_eq_abs _ ▸ (horbit ℓ).2) hpow
  exact ⟨hq_lim, ((tendsto_add_atTop_iff_nat 1).mpr hq_lim).congr hrec⟩

/-- The Edge-of-Chaos susceptibility
$\chi_1(q) = \sigma_w^2 \int_{\mathbb{R}} [\phi'(\sqrt{q}\,z)]^2 \gamma(dz)$. -/
def chiOne (φ : ℝ → ℝ) (σwSq q : ℝ) : ℝ :=
  σwSq * (∫ z : ℝ, (deriv φ (√q * z)) ^ 2 * gaussianPDFReal 0 1 z)

/-- Unapplied defining equation for `chiOne`. -/
theorem chiOne_def (φ : ℝ → ℝ) (σwSq : ℝ) :
    chiOne φ σwSq = fun q ↦ σwSq * (∫ z : ℝ, (deriv φ (√q * z)) ^ 2 * gaussianPDFReal 0 1 z) := by
  rfl

/-- Pointwise evaluation formula for `chiOne`. -/
theorem chiOne_apply (φ : ℝ → ℝ) (σwSq q : ℝ) :
    chiOne φ σwSq q = σwSq * (∫ z : ℝ, (deriv φ (√q * z)) ^ 2 * gaussianPDFReal 0 1 z) := by
  rfl

/-- Representation of `chiOne` as an expectation under `gaussianReal 0 1`. -/
theorem chiOne_eq_integral_gaussianReal (φ : ℝ → ℝ) (σwSq q : ℝ) :
    chiOne φ σwSq q = σwSq * (∫ z : ℝ, (deriv φ (√q * z)) ^ 2 ∂gaussianReal 0 1) := by
  rw [chiOne_apply, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp [smul_eq_mul, mul_comm]

/-- For positive layer widths $N_\ell \ne 0$, the backward error second-moment recursion
$\tilde{v}^{(\ell)} = \tilde{v}^{(\ell+1)} (N_{\ell+1} / N_\ell) \chi_1(q^{(\ell+1)})$ telescopes
across depth $L$ to
$\tilde{v}^{(0)} = \tilde{v}^{(L)} (N_L / N_0) \prod_{\ell=0}^{L-1} \chi_1(q^{(\ell+1)})$. -/
theorem errorSecondMoment_telescoping {v q : ℕ → ℝ} {N : ℕ → ℕ} {φ : ℝ → ℝ} {σwSq : ℝ}
    (hN : ∀ ℓ, N ℓ ≠ 0)
    (hrec : ∀ ℓ, v ℓ = v (ℓ + 1) * ((N (ℓ + 1) : ℝ) / (N ℓ : ℝ)) * chiOne φ σwSq (q (ℓ + 1)))
    (L : ℕ) :
    v 0 = v L * ((N L : ℝ) / (N 0 : ℝ)) * ∏ ℓ ∈ Finset.range L, chiOne φ σwSq (q (ℓ + 1)) := by
  induction L with
  | zero =>
    have h0 : (N 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN 0)
    simp [div_self h0]
  | succ k ih =>
    have hk : (N k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN k)
    have h0 : (N 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN 0)
    rw [ih, hrec k, Finset.prod_range_succ]
    field_simp [hk, h0]

/-- For a constant-width network $N_\ell = N_0 \ne 0$ with layerwise variances $q^{(\ell)}$, the
backward error second-moment recursion
$\tilde{v}^{(\ell)} = \tilde{v}^{(\ell+1)} (N_{\ell+1} / N_\ell) \chi_1(q^{(\ell+1)})$ yields
$\tilde{v}^{(0)} = \tilde{v}^{(L)} \prod_{\ell=0}^{L-1} \chi_1(q^{(\ell+1)})$. -/
theorem errorSecondMoment_product {v q : ℕ → ℝ} {N : ℕ → ℕ} {N₀ : ℕ} {φ : ℝ → ℝ} {σwSq : ℝ}
    (hN₀ : N₀ ≠ 0) (hconst : ∀ ℓ, N ℓ = N₀)
    (hrec : ∀ ℓ, v ℓ = v (ℓ + 1) * ((N (ℓ + 1) : ℝ) / (N ℓ : ℝ)) * chiOne φ σwSq (q (ℓ + 1)))
    (L : ℕ) :
    v 0 = v L * ∏ ℓ ∈ Finset.range L, chiOne φ σwSq (q (ℓ + 1)) := by
  have hN : ∀ ℓ, N ℓ ≠ 0 := fun ℓ ↦ by rw [hconst ℓ]; exact hN₀
  have hNR : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₀
  rw [errorSecondMoment_telescoping hN hrec L, hconst L, hconst 0, div_self hNR, mul_one]

/-- Under forward depth indexing across a constant-width network $N_\ell = N_0 \ne 0$ with
layerwise variances $q^{(\ell)}$, the forward recursion
$\tilde{v}^{(\ell+1)} = \tilde{v}^{(\ell)} (N_{\ell+1} / N_\ell) \chi_1(q^{(\ell+1)})$ yields
$\tilde{v}^{(L)} = \tilde{v}^{(0)} \prod_{\ell=0}^{L-1} \chi_1(q^{(\ell+1)})$. -/
theorem errorSecondMoment_forward_product {v q : ℕ → ℝ} {N : ℕ → ℕ} {N₀ : ℕ} {φ : ℝ → ℝ}
    {σwSq : ℝ} (hN₀ : N₀ ≠ 0) (hconst : ∀ ℓ, N ℓ = N₀)
    (hrec : ∀ ℓ, v (ℓ + 1) = v ℓ * ((N (ℓ + 1) : ℝ) / (N ℓ : ℝ)) * chiOne φ σwSq (q (ℓ + 1)))
    (L : ℕ) :
    v L = v 0 * ∏ ℓ ∈ Finset.range L, chiOne φ σwSq (q (ℓ + 1)) := by
  have hNR : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₀
  induction L with
  | zero => simp
  | succ k ih =>
    rw [hrec k, ih, hconst (k + 1), hconst k, div_self hNR, Finset.prod_range_succ]
    ring

/-- For a constant-width network $N_\ell = N_0 \ne 0$ at constant susceptibility $\chi_1$, the
backward error second-moment recursion
$\tilde{v}^{(\ell)} = \tilde{v}^{(\ell+1)} (N_{\ell+1} / N_\ell) \chi_1$ yields
$\tilde{v}^{(0)} = \tilde{v}^{(L)} \chi_1^L$. -/
theorem errorSecondMoment_constWidth {v : ℕ → ℝ} {N : ℕ → ℕ} {N₀ : ℕ} {χ1 : ℝ}
    (hN₀ : N₀ ≠ 0) (hconst : ∀ ℓ, N ℓ = N₀)
    (hrec : ∀ ℓ, v ℓ = v (ℓ + 1) * ((N (ℓ + 1) : ℝ) / (N ℓ : ℝ)) * χ1) (L : ℕ) :
    v 0 = v L * χ1 ^ L := by
  have hNR : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₀
  induction L with
  | zero => simp
  | succ k ih =>
    rw [ih, hrec k, hconst (k + 1), hconst k, div_self hNR, pow_succ]
    ring

/-- General tail form of `errorSecondMoment_constWidth`: under the backward recursion at constant
nonzero width $N_k = N_0 \ne 0$, for every $\ell \le L$,
$\tilde{v}^{(\ell)} = \tilde{v}^{(L)} \chi_1^{L - \ell}$. -/
theorem errorSecondMoment_constWidth_tail {v : ℕ → ℝ} {N : ℕ → ℕ} {N₀ : ℕ} {χ1 : ℝ}
    (hN₀ : N₀ ≠ 0) (hconst : ∀ k, N k = N₀)
    (hrec : ∀ k, v k = v (k + 1) * ((N (k + 1) : ℝ) / (N k : ℝ)) * χ1)
    {ℓ L : ℕ} (hℓL : ℓ ≤ L) :
    v ℓ = v L * χ1 ^ (L - ℓ) := by
  have hNR : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₀
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hℓL
  rw [Nat.add_sub_cancel_left]
  clear hℓL
  induction d with
  | zero => simp
  | succ k ih =>
    have hstep : v (ℓ + k) = v (ℓ + k + 1) * χ1 := by
      simpa [hconst (ℓ + k + 1), hconst (ℓ + k), div_self hNR] using hrec (ℓ + k)
    rw [ih, show ℓ + (k + 1) = ℓ + k + 1 by omega, hstep, pow_succ]
    ring

/-- Under forward depth indexing from output layer $0$ across a constant-width network
$N_\ell = N_0 \ne 0$, the recursion
$\tilde{v}^{(\ell+1)} = \tilde{v}^{(\ell)} (N_{\ell+1} / N_\ell) \chi_1$ yields exponential scaling
$\tilde{v}^{(\ell)} = \tilde{v}^{(0)} \chi_1^\ell$. -/
theorem errorSecondMoment_forward_constWidth {v : ℕ → ℝ} {N : ℕ → ℕ} {N₀ : ℕ} {χ1 : ℝ}
    (hN₀ : N₀ ≠ 0) (hconst : ∀ ℓ, N ℓ = N₀)
    (hrec : ∀ ℓ, v (ℓ + 1) = v ℓ * ((N (ℓ + 1) : ℝ) / (N ℓ : ℝ)) * χ1) (ℓ : ℕ) :
    v ℓ = v 0 * χ1 ^ ℓ := by
  have hNR : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₀
  induction ℓ with
  | zero => simp
  | succ k ih =>
    rw [hrec k, ih, hconst (k + 1), hconst k, div_self hNR, pow_succ]
    ring

/-- Counterexample showing that Appendix A's backward recurrence
(`main.tex:674–678` of `arXiv:2602.05779v2`)
$\tilde{v}^{(\ell)} = \tilde{v}^{(\ell+1)} (N_{\ell+1}/N_\ell)\chi_1$ at constant nonzero width
$N_\ell = N_0 \ne 0$ and genuine susceptibility $\chi_1 = \mathrm{chiOne}\;\mathrm{id}\;2\;1 = 2$
does not yield forward growth $\tilde{v}^{(\ell)} = \tilde{v}^{(0)} \chi_1^\ell$
(`v 1 = 1/2 ≠ 2 = v 0 * χ1 ^ 1`). -/
theorem errorSecondMoment_backward_ne_forward_pow :
    let v : ℕ → ℝ := fun ℓ ↦ (1 / 2 : ℝ) ^ ℓ
    let N : ℕ → ℕ := fun _ ↦ 1
    let N₀ : ℕ := 1
    let χ1 : ℝ := chiOne id 2 1
    χ1 = 2 ∧ N₀ ≠ 0 ∧ (∀ ℓ, N ℓ = N₀) ∧
      (∀ ℓ, v ℓ = v (ℓ + 1) * ((N (ℓ + 1) : ℝ) / (N ℓ : ℝ)) * χ1) ∧
      v 0 ≠ 0 ∧ χ1 ≠ 0 ∧ v 1 ≠ v 0 * χ1 ^ 1 := by
  dsimp only
  have hχ1 : chiOne id 2 1 = 2 := by
    rw [chiOne_apply]
    have hd : ∀ z : ℝ, deriv id (√1 * z) = 1 := fun z ↦ (hasDerivAt_id _).deriv
    simp_rw [hd, one_pow, one_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero]
    norm_num
  refine ⟨hχ1, one_ne_zero, fun _ ↦ rfl, fun ℓ ↦ ?_, by norm_num, by rw [hχ1]; norm_num,
    by rw [hχ1]; norm_num⟩
  rw [hχ1]
  simp only [Nat.cast_one, div_one, pow_succ]
  ring

/-- The $2k$-th moment $\mu_k = \int_{\mathbb{R}} (\phi'(\sqrt{q^*}\,z))^{2k} \gamma(dz)$ of the
diagonal post-activation derivative matrix $D^{(\ell)}$ at variance $q^*$. -/
def diagJacobianMoment (φ : ℝ → ℝ) (qStar : ℝ) (k : ℕ) : ℝ :=
  ∫ z : ℝ, (deriv φ (√qStar * z)) ^ (2 * k) * gaussianPDFReal 0 1 z

/-- Defining formula for `diagJacobianMoment`. -/
theorem diagJacobianMoment_def (φ : ℝ → ℝ) (qStar : ℝ) (k : ℕ) :
    diagJacobianMoment φ qStar k =
      ∫ z : ℝ, (deriv φ (√qStar * z)) ^ (2 * k) * gaussianPDFReal 0 1 z := by
  rfl

/-- The susceptibility $\chi_1(q^*)$ equals $\sigma_w^2 \mu_1$, where $\mu_1$ is the first even
moment `diagJacobianMoment φ qStar 1` of the diagonal Jacobian. -/
theorem chiOne_eq_mul_diagJacobianMoment_one (φ : ℝ → ℝ) (σwSq qStar : ℝ) :
    chiOne φ σwSq qStar = σwSq * diagJacobianMoment φ qStar 1 := by
  rw [chiOne_apply, diagJacobianMoment_def, mul_one]

/-- Edge-of-Chaos weight variance parameter $\sigma_w^2 = \mu_1^{-1}$ chosen so that
$\chi_1(q^*) = 1$. -/
def eocWeightVar (φ : ℝ → ℝ) (qStar : ℝ) : ℝ :=
  (diagJacobianMoment φ qStar 1)⁻¹

/-- Defining formula for `eocWeightVar`. -/
theorem eocWeightVar_def (φ : ℝ → ℝ) (qStar : ℝ) :
    eocWeightVar φ qStar = (diagJacobianMoment φ qStar 1)⁻¹ := by
  rfl

/-- Edge-of-Chaos bias variance parameter
$\sigma_b^2 = q^* - \sigma_w^2 \int_{\mathbb{R}} [\phi(\sqrt{q^*}\,z)]^2 \gamma(dz)$ chosen so
that $V(q^*) = q^*$. -/
def eocBiasVar (φ : ℝ → ℝ) (qStar : ℝ) : ℝ :=
  qStar - eocWeightVar φ qStar * (∫ z : ℝ, (φ (√qStar * z)) ^ 2 * gaussianPDFReal 0 1 z)

/-- Defining formula for `eocBiasVar`. -/
theorem eocBiasVar_def (φ : ℝ → ℝ) (qStar : ℝ) :
    eocBiasVar φ qStar =
      qStar - eocWeightVar φ qStar * (∫ z : ℝ, (φ (√qStar * z)) ^ 2 * gaussianPDFReal 0 1 z) := by
  rfl

/-- Whenever $\mu_1 = \mathrm{diagJacobianMoment}\;\phi\;q^*\;1 \ne 0$, setting
$\sigma_w^2 = \mathrm{eocWeightVar}\;\phi\;q^*$ achieves $\chi_1(q^*) = 1$. -/
theorem chiOne_eocWeightVar {φ : ℝ → ℝ} {qStar : ℝ} (hμ1 : diagJacobianMoment φ qStar 1 ≠ 0) :
    chiOne φ (eocWeightVar φ qStar) qStar = 1 := by
  rw [chiOne_eq_mul_diagJacobianMoment_one, eocWeightVar_def, inv_mul_cancel₀ hμ1]

/-- Setting $\sigma_w^2 = \mathrm{eocWeightVar}\;\phi\;q^*$ and
$\sigma_b^2 = \mathrm{eocBiasVar}\;\phi\;q^*$ makes $q^*$ a fixed point of `varianceMap`. -/
@[simp]
theorem varianceMap_eocWeightVar_eocBiasVar (φ : ℝ → ℝ) (qStar : ℝ) :
    varianceMap φ (eocWeightVar φ qStar) (eocBiasVar φ qStar) qStar = qStar := by
  rw [varianceMap_apply, eocBiasVar_def]
  ring

/-- Cumulative susceptibility product $\prod_{\ell=1}^L \chi_{1,\phi}(q^{(\ell)})$ across depth
$L$, representing the first-order multiplicative expected squared singular value of the
input-output Jacobian through $L$ layers. -/
def cumChiOne (φ : ℝ → ℝ) (σwSq : ℝ) (q : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∏ ℓ ∈ Finset.Icc 1 L, chiOne φ σwSq (q ℓ)

/-- Defining formula for `cumChiOne`. -/
theorem cumChiOne_def (φ : ℝ → ℝ) (σwSq : ℝ) (q : ℕ → ℝ) (L : ℕ) :
    cumChiOne φ σwSq q L = ∏ ℓ ∈ Finset.Icc 1 L, chiOne φ σwSq (q ℓ) := by
  rfl

/-- At depth $L = 0$, the empty cumulative susceptibility product `cumChiOne` equals $1$. -/
@[simp]
theorem cumChiOne_zero (φ : ℝ → ℝ) (σwSq : ℝ) (q : ℕ → ℝ) :
    cumChiOne φ σwSq q 0 = 1 := by
  simp [cumChiOne_def]

/-- Inductive step for `cumChiOne`: appending layer $L + 1$ multiplies by
$\chi_1(q^{(L+1)})$. -/
@[simp]
theorem cumChiOne_succ (φ : ℝ → ℝ) (σwSq : ℝ) (q : ℕ → ℝ) (L : ℕ) :
    cumChiOne φ σwSq q (L + 1) = cumChiOne φ σwSq q L * chiOne φ σwSq (q (L + 1)) := by
  simpa [cumChiOne_def] using
    Finset.prod_Icc_succ_top (Nat.succ_pos L) (fun ℓ ↦ chiOne φ σwSq (q ℓ))

/-- At constant layerwise variance $q^{(\ell)} = q^*$ for all $\ell \ge 1$, the cumulative
susceptibility product simplifies to $\chi_1(q^*)^L$. -/
theorem cumChiOne_const {φ : ℝ → ℝ} {σwSq : ℝ} {q : ℕ → ℝ} {qStar : ℝ}
    (hq : ∀ ℓ ≥ 1, q ℓ = qStar) (L : ℕ) :
    cumChiOne φ σwSq q L = (chiOne φ σwSq qStar) ^ L := by
  induction L with
  | zero => simp
  | succ k ih => rw [cumChiOne_succ, ih, hq (k + 1) (by omega), pow_succ]

/-- Large-width training stability: there exist depth-independent constants $0 < c \le C$ such
that $c \le \prod_{\ell=1}^L \chi_{1,\phi}(q^{(\ell)}) \le C$ for every depth $L \in \mathbb{N}$. -/
def IsTrainingStable (φ : ℝ → ℝ) (σwSq : ℝ) (q : ℕ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ L : ℕ, c ≤ cumChiOne φ σwSq q L ∧ cumChiOne φ σwSq q L ≤ C

/-- Definitional characterization of `IsTrainingStable`. -/
theorem isTrainingStable_def (φ : ℝ → ℝ) (σwSq : ℝ) (q : ℕ → ℝ) :
    IsTrainingStable φ σwSq q ↔
      ∃ c C : ℝ, 0 < c ∧ ∀ L : ℕ, c ≤ cumChiOne φ σwSq q L ∧ cumChiOne φ σwSq q L ≤ C :=
  Iff.rfl

/-- A network with constant layerwise variance $q^{(\ell)} = q^*$ ($\ell \ge 1$) and unit
susceptibility $\chi_1(q^*) = 1$ satisfies `IsTrainingStable`. -/
theorem isTrainingStable_of_const_eq_one {φ : ℝ → ℝ} {σwSq : ℝ} {q : ℕ → ℝ} {qStar : ℝ}
    (hq : ∀ ℓ ≥ 1, q ℓ = qStar) (hχ : chiOne φ σwSq qStar = 1) :
    IsTrainingStable φ σwSq q := by
  refine ⟨1, 1, one_pos, fun L ↦ ?_⟩
  rw [cumChiOne_const hq L, hχ, one_pow]
  exact ⟨le_rfl, le_rfl⟩

/-- At Edge-of-Chaos weight variance $\sigma_w^2 = \mathrm{eocWeightVar}\;\phi\;q^*$ with
$\mu_1 \ne 0$, any constant-variance orbit $q^{(\ell)} = q^*$ ($\ell \ge 1$) satisfies
`IsTrainingStable`. -/
theorem isTrainingStable_eoc {φ : ℝ → ℝ} {q : ℕ → ℝ} {qStar : ℝ}
    (hμ1 : diagJacobianMoment φ qStar 1 ≠ 0) (hq : ∀ ℓ ≥ 1, q ℓ = qStar) :
    IsTrainingStable φ (eocWeightVar φ qStar) q :=
  isTrainingStable_of_const_eq_one hq (chiOne_eocWeightVar hμ1)

/-- If $\chi_1(q^{(\ell)}) \ge r > 1$ for every $\ell \ge 1$, the cumulative susceptibility
product grows exponentially in depth $L$ and therefore fails `IsTrainingStable`. -/
theorem not_isTrainingStable_of_lower_bound {φ : ℝ → ℝ} {σwSq : ℝ} {q : ℕ → ℝ} {r : ℝ}
    (hr : 1 < r) (hχ : ∀ ℓ ≥ 1, r ≤ chiOne φ σwSq (q ℓ)) :
    ¬ IsTrainingStable φ σwSq q := by
  have hr0 : 0 ≤ r := by linarith
  have hpow : ∀ L : ℕ, r ^ L ≤ cumChiOne φ σwSq q L := by
    intro L
    induction L with
    | zero => simp
    | succ k ih =>
      rw [cumChiOne_succ, pow_succ]
      exact mul_le_mul ih (hχ (k + 1) (by omega)) hr0 ((pow_nonneg hr0 k).trans ih)
  rintro ⟨c, C, _, hC⟩
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt C hr
  exact not_lt_of_ge ((hpow L).trans (hC L).2) hL

/-- If $0 \le \chi_1(q^{(\ell)}) \le r < 1$ with $0 \le r$ for every $\ell \ge 1$, the cumulative
susceptibility product decays exponentially to $0$ as $L \to \infty$ and therefore fails
`IsTrainingStable`. -/
theorem not_isTrainingStable_of_upper_bound {φ : ℝ → ℝ} {σwSq : ℝ} {q : ℕ → ℝ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hχ : ∀ ℓ ≥ 1, 0 ≤ chiOne φ σwSq (q ℓ) ∧ chiOne φ σwSq (q ℓ) ≤ r) :
    ¬ IsTrainingStable φ σwSq q := by
  have hpow : ∀ L : ℕ, cumChiOne φ σwSq q L ≤ r ^ L := by
    intro L
    induction L with
    | zero => simp
    | succ k ih =>
      have hnonneg : 0 ≤ cumChiOne φ σwSq q k := by
        rw [cumChiOne_def]
        exact Finset.prod_nonneg fun ℓ hℓ ↦ (hχ ℓ (Finset.mem_Icc.mp hℓ).1).1
      rw [cumChiOne_succ, pow_succ]
      exact mul_le_mul ih (hχ (k + 1) (by omega)).2 (hχ (k + 1) (by omega)).1 (pow_nonneg hr0 k)
  rintro ⟨c, C, hc, hC⟩
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hc hr1
  exact not_lt_of_ge ((hC L).1.trans (hpow L)) hL

/-- At constant layerwise variance $q^{(\ell)} = q^*$ ($\ell \ge 1$) with nonnegative
susceptibility $\chi_1(q^*) \ge 0$, `IsTrainingStable` holds if and only if $\chi_1(q^*) = 1$. -/
theorem isTrainingStable_const_iff_eq_one {φ : ℝ → ℝ} {σwSq : ℝ} {q : ℕ → ℝ} {qStar : ℝ}
    (hq : ∀ ℓ ≥ 1, q ℓ = qStar) (hχ0 : 0 ≤ chiOne φ σwSq qStar) :
    IsTrainingStable φ σwSq q ↔ chiOne φ σwSq qStar = 1 := by
  constructor
  · intro hstab
    rcases lt_trichotomy (chiOne φ σwSq qStar) 1 with hlt | heq | hgt
    · exact absurd hstab
        (not_isTrainingStable_of_upper_bound hχ0 hlt
          (fun ℓ hℓ ↦ by rw [hq ℓ hℓ]; exact ⟨hχ0, le_rfl⟩))
    · exact heq
    · exact absurd hstab
        (not_isTrainingStable_of_lower_bound hgt (fun ℓ hℓ ↦ by rw [hq ℓ hℓ]))
  · exact isTrainingStable_of_const_eq_one hq

end Papers.arxiv_2602_05779

end

end
