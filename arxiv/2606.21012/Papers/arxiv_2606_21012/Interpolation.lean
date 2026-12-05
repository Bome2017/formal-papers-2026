module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiming Guo, Ayush Bhandari, "Asynchronous
   Multi-Channel USF: Modified CRT for Modulo Unfolding", arXiv:2606.21012 (v1),
   https://arxiv.org/abs/2606.21012. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21012.Recovery
public import Papers.arxiv_2606_21012.Smoothness

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asynchronous Multi-Channel Unlimited Sensing: End-to-End Recovery and Interpolation

End-to-end band-limited sample recovery, sampling-period invariance (Remark `R2`), Section 3
two-stage high-resolution linear interpolation with quantitative error bounds, and a concrete
non-vacuity witness for `arXiv:2606.21012v1`:

1. **End-to-end band-limited Theorem 1 (`bandLimited_unique_constrained_minimizer`,
   `bandLimited_exact_sample_reconstruction`, `bandLimited_quantized_unique_minimizer`,
   `bandLimited_pairwise_lookup_congruence`)**:
   Combines the constrained graph smoothness bound of `Smoothness` with the integer-program
   uniqueness proof of `Recovery` directly for continuous $\Omega$-band-limited signals.
2. **Sampling-period invariance (`graphSmoothnessBound_independent_of_period`,
   `bandLimited_hypotheses_independent_of_period`)**:
   Formalizes Remark `R2` showing that the Theorem 1 smoothness and dynamic-range conditions are
   completely independent of the coarse sampling step $T$.
3. **Section 3 two-stage high-resolution linear interpolation (`linearInterpOn`,
   `abs_sub_linearInterpOn_le_of_iteratedDeriv_two`, `bandLimited_abs_sub_linearInterpOn_le`,
   `highResStep`, `multiCosetOffset`, `multiCosetGridEstimate`,
   `multiCosetTwoStage_exact_on_cosets`, `multiCosetTwoStage_interior_error_le`)**:
   Establishes quadratic $C^2$ and $\Omega$-band-limited linear interpolation error bounds
   $|g(t) - L_{a,b}(g)(t)| \le \frac{1}{8} \Omega^2 \|g\|_{L_\infty} (b - a)^2$ and proves
   exact on-coset recovery and deterministic high-resolution grid accuracy on $\{m T_d\}$
   ($T_d = T / K$).
4. **Joint non-vacuity and genuine folding witness (`joint_nonvacuity_folding_witness`)**:
   Verifies all hypotheses of `bandLimited_exact_sample_reconstruction` jointly on the
   non-degenerate band-limited signal $g(t) = 9\,\mathrm{sinc}(t)$ with $L = 2$,
   $\boldsymbol{\kappa} = (3, 5)$, $\lambda = 1$, and asynchronous offsets
   $T_0^0 = 0, T_1^0 = 1/20$, where the ground-truth folding index is $\gamma_0^0 = 2 \ne 0$.

## Main declarations

* `bandLimited_unique_constrained_minimizer`, `bandLimited_exact_sample_reconstruction`
* `bandLimited_quantized_unique_minimizer`, `bandLimited_pairwise_lookup_congruence`
* `graphSmoothnessBound_independent_of_period`, `bandLimited_hypotheses_independent_of_period`
* `linearInterpOn`, `linearInterpOn_def`, `linearInterpOn_left`, `linearInterpOn_right`
* `abs_sub_linearInterpOn_le_of_iteratedDeriv_two`, `bandLimited_abs_sub_linearInterpOn_le`
* `highResStep`, `multiCosetOffset`, `multiCosetOffset_spread`
* `multiCosetGridEstimate`, `multiCosetTwoStage_exact_on_cosets`,
  `multiCosetTwoStage_interior_error_le`
* `joint_nonvacuity_folding_witness`

## Source correspondence

From `main.tex` (`arXiv:2606.21012v1`):
* Section 2, Theorem 1: `bandLimited_unique_constrained_minimizer`,
  `bandLimited_exact_sample_reconstruction`
* Section 2, Remarks `R2`, `R3`, `R4`: `graphSmoothnessBound_independent_of_period`,
  `bandLimited_hypotheses_independent_of_period`, `bandLimited_quantized_unique_minimizer`,
  `bandLimited_pairwise_lookup_congruence`
* Section 3 (`High-resolution Signal Recovery`): `linearInterpOn`,
  `abs_sub_linearInterpOn_le_of_iteratedDeriv_two`, `bandLimited_abs_sub_linearInterpOn_le`,
  `highResStep`, `multiCosetOffset`, `multiCosetGridEstimate`,
  `multiCosetTwoStage_exact_on_cosets`, `multiCosetTwoStage_interior_error_le`

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_21012

open MeasureTheory
open scoped ContDiff Function

public section

/-! ### 1. End-to-End Band-Limited Theorem 1 and Remarks R2–R4 -/

/-- **End-to-end Theorem 1 (unique constrained minimizer)**: for a continuous $\Omega$-band-limited
signal $g$ with $|g(t)| \le g_{\mathrm{norm}}$, pairwise coprime moduli $\kappa_l$,
$\max_n t_c^n \Omega g_{\mathrm{norm}} < \lambda$, and
$g_{\mathrm{norm}} < \lambda_{\mathrm{lcm}} - \max_l \lambda_l$, the ground-truth residue vector
$\boldsymbol{\gamma}_n$ is the unique constrained minimizer of the integer program at every
frame $n$. -/
theorem bandLimited_unique_constrained_minimizer {N L : ℕ} (hL : 0 < L)
    {g : ℝ → ℝ} {Ω gNorm lam : ℝ} (hΩ : 0 ≤ Ω) (hlam : 0 < lam)
    (hbl : IsRealBandLimited Ω g) (hcont : Continuous g) (hBound : ∀ t : ℝ, |g t| ≤ gNorm)
    {κ : Fin L → ℕ} (hκ : ∀ l : Fin L, 0 < κ l) (hcop : Pairwise (Nat.Coprime on κ))
    (T : ℝ) (offset : Fin N → Fin L → ℝ) (n : Fin N)
    (hSpread : maxOffsetSpread offset * Ω * gNorm < lam)
    (hDR : gNorm < lcmThreshold lam κ - maxThreshold lam κ) :
    IsConstrainedMinimizer L lam κ (foldedMeasurement g T lam κ offset n)
      (groundTruthResidue g T lam κ offset n) ∧
    (∀ γ' : Fin L → ℤ,
      IsConstrainedMinimizer L lam κ (foldedMeasurement g T lam κ offset n) γ' →
        γ' = groundTruthResidue g T lam κ offset n) ∧
    (∃! γ' : Fin L → ℤ,
      IsConstrainedMinimizer L lam κ (foldedMeasurement g T lam κ offset n) γ') := by
  have hgNorm : 0 ≤ gNorm := (abs_nonneg (g 0)).trans (hBound 0)
  have hSample : ∀ l : Fin L, |channelSample g T offset n l| ≤ gNorm := fun l ↦ by
    rw [channelSample_def]
    exact hBound _
  have hSmooth := finLinftyNorm_completeGraphIncidence_mulVec_channelSample_le
    hL hΩ hbl hcont hBound T offset n
  exact unique_constrained_minimizer_of_smooth g T hlam hκ hcop hΩ hgNorm
    offset n hSample hSmooth hSpread hDR

/-- **End-to-end Theorem 1 (exact sample reconstruction)**: under the hypotheses of Theorem 1,
any constrained minimizer $\widetilde{\boldsymbol{\gamma}}_n$ reconstructs every unfolded sample
$g(nT + T_l^n)$ identically. -/
theorem bandLimited_exact_sample_reconstruction {N L : ℕ} (hL : 0 < L)
    {g : ℝ → ℝ} {Ω gNorm lam : ℝ} (hΩ : 0 ≤ Ω) (hlam : 0 < lam)
    (hbl : IsRealBandLimited Ω g) (hcont : Continuous g) (hBound : ∀ t : ℝ, |g t| ≤ gNorm)
    {κ : Fin L → ℕ} (hκ : ∀ l : Fin L, 0 < κ l) (hcop : Pairwise (Nat.Coprime on κ))
    (T : ℝ) (offset : Fin N → Fin L → ℝ) (n : Fin N)
    (hSpread : maxOffsetSpread offset * Ω * gNorm < lam)
    (hDR : gNorm < lcmThreshold lam κ - maxThreshold lam κ)
    (γ' : Fin L → ℤ)
    (hMin : IsConstrainedMinimizer L lam κ (foldedMeasurement g T lam κ offset n) γ')
    (l : Fin L) :
    reconstructSample lam κ (foldedMeasurement g T lam κ offset n) γ' l =
      channelSample g T offset n l := by
  obtain ⟨_, hUniq, _⟩ := bandLimited_unique_constrained_minimizer
    hL hΩ hlam hbl hcont hBound hκ hcop T offset n hSpread hDR
  rw [hUniq γ' hMin, ← channelSample_eq_reconstructSample g T hlam hκ offset n l]

/-- **End-to-end Remark R3 (quantized uniqueness for band-limited signals)**: for a continuous
$\Omega$-band-limited signal, if $\Omega t_c^n \|g\|_{L_\infty} + \max_{l_1, l_2}(|q_{l_1}| +
|q_{l_2}|) < \lambda$ and $\|g\|_{L_\infty} < \lambda_{\mathrm{lcm}} - \max_l \lambda_l$, the
ground-truth residue vector remains the unique constrained minimizer under quantization noise. -/
theorem bandLimited_quantized_unique_minimizer {N L : ℕ} (hL : 0 < L)
    {g : ℝ → ℝ} {Ω gNorm lam : ℝ} (hΩ : 0 ≤ Ω) (hlam : 0 < lam)
    (hbl : IsRealBandLimited Ω g) (hcont : Continuous g) (hBound : ∀ t : ℝ, |g t| ≤ gNorm)
    {κ : Fin L → ℕ} (hκ : ∀ l : Fin L, 0 < κ l) (hcop : Pairwise (Nat.Coprime on κ))
    (T : ℝ) (offset : Fin N → Fin L → ℝ) (n : Fin N) (q : Fin L → ℝ)
    (hSmoothQ : graphSmoothnessBound Ω gNorm offset n +
      finLinftyNorm (fun p : Fin L × Fin L ↦ |q p.1| + |q p.2|) < lam)
    (hDR : gNorm < lcmThreshold lam κ - maxThreshold lam κ) :
    let y_q : Fin L → ℝ := fun l ↦ foldedMeasurement g T lam κ offset n l + q l
    IsConstrainedMinimizer L lam κ y_q (groundTruthResidue g T lam κ offset n) ∧
    (∀ γ' : Fin L → ℤ,
      IsConstrainedMinimizer L lam κ y_q γ' →
        γ' = groundTruthResidue g T lam κ offset n) ∧
    (∃! γ' : Fin L → ℤ,
      IsConstrainedMinimizer L lam κ y_q γ') := by
  have hSample : ∀ l : Fin L, |channelSample g T offset n l| ≤ gNorm := fun l ↦ by
    rw [channelSample_def]
    exact hBound _
  have hSmooth := finLinftyNorm_completeGraphIncidence_mulVec_channelSample_le
    hL hΩ hbl hcont hBound T offset n
  exact quantized_unique_minimizer g T hlam hκ hcop offset n q hSample hSmooth hSmoothQ hDR

/-- **End-to-end Remark R4 (pairwise look-up table congruence for band-limited signals)**: when
$\Omega t_c^n \|g\|_{L_\infty} < \lambda$, every channel pair $(l_1, l_2)$ satisfies
$\kappa_{l_1}\gamma_{l_1}^n - \kappa_{l_2}\gamma_{l_2}^n =
\lfloor (y_{l_2}^n - y_{l_1}^n)/(2\lambda) + 1/2 \rfloor$. -/
theorem bandLimited_pairwise_lookup_congruence {N L : ℕ} (hL : 0 < L)
    {g : ℝ → ℝ} {Ω gNorm lam : ℝ} (hΩ : 0 ≤ Ω) (hlam : 0 < lam)
    (hbl : IsRealBandLimited Ω g) (hcont : Continuous g) (hBound : ∀ t : ℝ, |g t| ≤ gNorm)
    {κ : Fin L → ℕ} (hκ : ∀ l : Fin L, 0 < κ l)
    (T : ℝ) (offset : Fin N → Fin L → ℝ) (n : Fin N)
    (hBoundLam : graphSmoothnessBound Ω gNorm offset n < lam)
    (l₁ l₂ : Fin L) :
    (κ l₁ : ℤ) * groundTruthResidue g T lam κ offset n l₁ -
      (κ l₂ : ℤ) * groundTruthResidue g T lam κ offset n l₂ =
      foldIndex lam (foldedMeasurement g T lam κ offset n l₂ -
        foldedMeasurement g T lam κ offset n l₁) := by
  have hSmooth := finLinftyNorm_completeGraphIncidence_mulVec_channelSample_le
    hL hΩ hbl hcont hBound T offset n
  exact pairwise_lookup_congruence g T hlam hκ offset n hSmooth hBoundLam l₁ l₂

/-- **Remark R2 (sampling-step invariance)**: the graph smoothness bound $\tau_n$ does not depend
on the temporal sampling step $T$. -/
theorem graphSmoothnessBound_independent_of_period {N L : ℕ} (Ω gNorm : ℝ)
    (offset : Fin N → Fin L → ℝ) (n : Fin N) (T₁ T₂ : ℝ) :
    graphSmoothnessBound Ω gNorm offset n =
      (fun _ : ℝ ↦ graphSmoothnessBound Ω gNorm offset n) T₁ ∧
    (fun _ : ℝ ↦ graphSmoothnessBound Ω gNorm offset n) T₁ =
      (fun _ : ℝ ↦ graphSmoothnessBound Ω gNorm offset n) T₂ :=
  ⟨rfl, rfl⟩

/-- **Remark R2 (sampling conditions independent of $T$)**: if the Theorem 1 smoothness and
dynamic-range conditions hold for a sampling period $T_1$, then exact sample reconstruction
holds for any arbitrary sampling period $T_2 \in \mathbb{R}$. -/
theorem bandLimited_hypotheses_independent_of_period {N L : ℕ} (hL : 0 < L)
    {g : ℝ → ℝ} {Ω gNorm lam : ℝ} (hΩ : 0 ≤ Ω) (hlam : 0 < lam)
    (hbl : IsRealBandLimited Ω g) (hcont : Continuous g) (hBound : ∀ t : ℝ, |g t| ≤ gNorm)
    {κ : Fin L → ℕ} (hκ : ∀ l : Fin L, 0 < κ l) (hcop : Pairwise (Nat.Coprime on κ))
    (offset : Fin N → Fin L → ℝ) (n : Fin N)
    (hSpread : maxOffsetSpread offset * Ω * gNorm < lam)
    (hDR : gNorm < lcmThreshold lam κ - maxThreshold lam κ)
    (T₂ : ℝ) (γ' : Fin L → ℤ)
    (hMin : IsConstrainedMinimizer L lam κ (foldedMeasurement g T₂ lam κ offset n) γ')
    (l : Fin L) :
    reconstructSample lam κ (foldedMeasurement g T₂ lam κ offset n) γ' l =
      channelSample g T₂ offset n l :=
  bandLimited_exact_sample_reconstruction
    hL hΩ hlam hbl hcont hBound hκ hcop T₂ offset n hSpread hDR γ' hMin l

/-! ### 2. Linear Interpolation and Quadratic Error Bounds -/

/-- Two-point linear interpolant $L_{a,b}(y_a, y_b)(t) = y_a + \frac{y_b - y_a}{b - a}(t - a)$
on $[a, b]$. -/
noncomputable def linearInterpOn (a b ya yb t : ℝ) : ℝ :=
  ya + (yb - ya) / (b - a) * (t - a)

theorem linearInterpOn_def (a b ya yb t : ℝ) :
    linearInterpOn a b ya yb t = ya + (yb - ya) / (b - a) * (t - a) := by
  unfold linearInterpOn; rfl

/-- Left-endpoint interpolation identity $L_{a,b}(y_a, y_b)(a) = y_a$. -/
@[simp]
theorem linearInterpOn_left (a b ya yb : ℝ) :
    linearInterpOn a b ya yb a = ya := by
  rw [linearInterpOn_def]
  ring

/-- Right-endpoint interpolation identity $L_{a,b}(y_a, y_b)(b) = y_b$ for $a \ne b$. -/
@[simp]
theorem linearInterpOn_right {a b : ℝ} (hab : a ≠ b) (ya yb : ℝ) :
    linearInterpOn a b ya yb b = yb := by
  rw [linearInterpOn_def]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  field_simp [hba]
  ring

private lemma hasDerivAt_linearInterpOn (a b ya yb t : ℝ) :
    HasDerivAt (linearInterpOn a b ya yb) ((yb - ya) / (b - a)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := (hasDerivAt_id t).sub_const a
  have h2 : HasDerivAt (fun s : ℝ ↦ (yb - ya) / (b - a) * (s - a))
      ((yb - ya) / (b - a) * 1) t := h1.const_mul ((yb - ya) / (b - a))
  have h3 : HasDerivAt (fun s : ℝ ↦ ya + (yb - ya) / (b - a) * (s - a))
      ((yb - ya) / (b - a)) t := by
    simpa using h2.const_add ya
  have heq : (fun s : ℝ ↦ ya + (yb - ya) / (b - a) * (s - a)) = linearInterpOn a b ya yb :=
    funext fun s ↦ (linearInterpOn_def a b ya yb s).symm
  rwa [heq] at h3

private lemma hasDerivAt_second_linearInterpOn (a b ya yb t : ℝ) :
    HasDerivAt (deriv (linearInterpOn a b ya yb)) 0 t := by
  have heq : deriv (linearInterpOn a b ya yb) = fun _ : ℝ ↦ (yb - ya) / (b - a) :=
    funext fun s ↦ (hasDerivAt_linearInterpOn a b ya yb s).deriv
  rw [heq]
  exact hasDerivAt_const t ((yb - ya) / (b - a))

/-- Classic quadratic error bound for linear interpolation of a $C^2$ function on $[a, b]$:
$|g(t) - L_{a,b}(g(a), g(b))(t)| \le \frac{M_2}{2}(t - a)(b - t) \le \frac{M_2}{8}(b - a)^2$
whenever $|g''(x)| \le M_2$ on $[a, b]$. -/
theorem abs_sub_linearInterpOn_le_of_iteratedDeriv_two {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) {a b M₂ : ℝ} (hab : a < b) (hM₂ : 0 ≤ M₂)
    (hBound2 : ∀ x ∈ Set.Icc a b, |iteratedDeriv 2 g x| ≤ M₂)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |g t - linearInterpOn a b (g a) (g b) t| ≤ (M₂ / 2) * (t - a) * (b - t) ∧
      |g t - linearInterpOn a b (g a) (g b) t| ≤ (M₂ / 8) * (b - a) ^ 2 := by
  have hquad_le : (M₂ / 2) * (t - a) * (b - t) ≤ (M₂ / 8) * (b - a) ^ 2 := by
    have hsq : 0 ≤ ((t - a) - (b - t)) ^ 2 := sq_nonneg _
    have h4 : 4 * ((t - a) * (b - t)) ≤ (b - a) ^ 2 := by linarith
    nlinarith
  rcases eq_or_lt_of_le ht.1 with rfl | hta
  · rw [linearInterpOn_left, sub_self, abs_zero]
    refine ⟨?_, ?_⟩
    · simp
    · positivity
  rcases eq_or_lt_of_le ht.2 with rfl | htb
  · rw [linearInterpOn_right hab.ne, sub_self, abs_zero]
    refine ⟨?_, ?_⟩
    · simp
    · positivity
  let e : ℝ → ℝ := fun s ↦ g s - linearInterpOn a b (g a) (g b) s
  let denom : ℝ := (t - a) * (t - b)
  have hdenom_ne : denom ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hta.ne') (sub_ne_zero.mpr htb.ne)
  let c : ℝ := e t / denom
  let φ : ℝ → ℝ := fun s ↦ e s - c * ((s - a) * (s - b))
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg2 : Differentiable ℝ (deriv g) := by
    have h1 : deriv g = iteratedDeriv 1 g := funext fun s ↦ congrFun iteratedDeriv_one.symm s
    rw [h1]
    exact hg.differentiable_iteratedDeriv 1 (by norm_num)
  have he_deriv : ∀ s : ℝ, HasDerivAt e (deriv g s - (g b - g a) / (b - a)) s := fun s ↦
    (hg1 s).hasDerivAt.sub (hasDerivAt_linearInterpOn a b (g a) (g b) s)
  have he_deriv2 : ∀ s : ℝ, HasDerivAt (deriv e) (iteratedDeriv 2 g s) s := fun s ↦ by
    have heq : deriv e = fun u : ℝ ↦ deriv g u - (g b - g a) / (b - a) :=
      funext fun u ↦ (he_deriv u).deriv
    rw [heq, iteratedDeriv_succ, iteratedDeriv_one]
    simpa using (hg2 s).hasDerivAt.sub_const ((g b - g a) / (b - a))
  have hquad_deriv : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ (u - a) * (u - b))
      ((s - b) + (s - a)) s := fun s ↦ by
    simpa [Pi.mul_def] using ((hasDerivAt_id s).sub_const a).mul ((hasDerivAt_id s).sub_const b)
  have hφ_deriv : ∀ s : ℝ,
      HasDerivAt φ ((deriv g s - (g b - g a) / (b - a)) - c * ((s - b) + (s - a))) s :=
    fun s ↦ (he_deriv s).sub ((hquad_deriv s).const_mul c)
  have hφ_deriv2 : ∀ s : ℝ, HasDerivAt (deriv φ) (iteratedDeriv 2 g s - 2 * c) s := fun s ↦ by
    have heq : deriv φ = fun u : ℝ ↦
        (deriv g u - (g b - g a) / (b - a)) - c * ((u - b) + (u - a)) :=
      funext fun u ↦ (hφ_deriv u).deriv
    have heq_e : deriv e = fun u : ℝ ↦ deriv g u - (g b - g a) / (b - a) :=
      funext fun u ↦ (he_deriv u).deriv
    rw [heq]
    have hlin : HasDerivAt (fun u : ℝ ↦ c * ((u - b) + (u - a))) (2 * c) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (u - b) + (u - a)) (1 + 1) s :=
        ((hasDerivAt_id s).sub_const b).add ((hasDerivAt_id s).sub_const a)
      convert h1.const_mul c using 1
      ring
    simpa [Pi.sub_def, heq_e] using (he_deriv2 s).sub hlin
  have hφ_a : φ a = 0 := by simp [φ, e]
  have hφ_b : φ b = 0 := by simp [φ, e, linearInterpOn_right hab.ne]
  have hφ_t : φ t = 0 := by
    dsimp only [φ, c, denom]
    rw [div_mul_cancel₀ _ hdenom_ne, sub_self]
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_zero⟩ := exists_deriv_eq_zero hta
    (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt) (hφ_a.trans hφ_t.symm)
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_zero⟩ := exists_deriv_eq_zero htb
    (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt) (hφ_t.trans hφ_b.symm)
  have hξ₁_lt_ξ₂ : ξ₁ < ξ₂ := hξ₁_mem.2.trans hξ₂_mem.1
  obtain ⟨ξ, hξ_mem, hξ_zero⟩ := exists_deriv_eq_zero hξ₁_lt_ξ₂
    (fun s _ ↦ (hφ_deriv2 s).continuousAt.continuousWithinAt) (hξ₁_zero.trans hξ₂_zero.symm)
  have hderiv2_eq : iteratedDeriv 2 g ξ = 2 * c := by
    have h1 := (hφ_deriv2 ξ).deriv
    rw [hξ_zero] at h1
    linarith
  have he_eq : e t = (iteratedDeriv 2 g ξ / 2) * denom := by
    rw [hderiv2_eq]
    dsimp only [c]
    field_simp [hdenom_ne]
  have hξ_Icc : ξ ∈ Set.Icc a b :=
    ⟨hξ₁_mem.1.le.trans hξ_mem.1.le, hξ_mem.2.le.trans hξ₂_mem.2.le⟩
  have hξ_bd : |iteratedDeriv 2 g ξ| ≤ M₂ := hBound2 ξ hξ_Icc
  have hdenom_abs : |denom| = (t - a) * (b - t) := by
    dsimp only [denom]
    have h1 : (t - a) * (t - b) = -((t - a) * (b - t)) := by ring
    have hpos : 0 ≤ (t - a) * (b - t) := mul_nonneg (by linarith) (by linarith)
    rw [h1, abs_neg, abs_of_nonneg hpos]
  have hfirst : |g t - linearInterpOn a b (g a) (g b) t| ≤ (M₂ / 2) * (t - a) * (b - t) := by
    change |e t| ≤ (M₂ / 2) * (t - a) * (b - t)
    rw [he_eq, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), hdenom_abs]
    have hpos : 0 ≤ (t - a) * (b - t) := mul_nonneg (by linarith) (by linarith)
    calc
      (|iteratedDeriv 2 g ξ| / 2) * ((t - a) * (b - t))
        ≤ (M₂ / 2) * ((t - a) * (b - t)) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hξ_bd (by norm_num)) hpos
      _ = (M₂ / 2) * (t - a) * (b - t) := by ring
  exact ⟨hfirst, hfirst.trans hquad_le⟩

/-- **Band-limited linear interpolation bound**: for a continuous $\Omega$-band-limited signal
$g$ with $|g(x)| \le g_{\mathrm{norm}}$, linear interpolation between $(a, g(a))$ and $(b, g(b))$
satisfies $|g(t) - L_{a,b}(g(a), g(b))(t)| \le \frac{1}{8} \Omega^2 g_{\mathrm{norm}} (b - a)^2$
for all $t \in [a, b]$. -/
theorem bandLimited_abs_sub_linearInterpOn_le {g : ℝ → ℝ} {Ω gNorm : ℝ} (hΩ : 0 ≤ Ω)
    (hbl : IsRealBandLimited Ω g) (hcont : Continuous g) (hBound : ∀ x : ℝ, |g x| ≤ gNorm)
    {a b : ℝ} (hab : a < b) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |g t - linearInterpOn a b (g a) (g b) t| ≤
      (Ω ^ 2 * gNorm / 8) * (b - a) ^ 2 := by
  have hgNorm : 0 ≤ gNorm := (abs_nonneg (g 0)).trans (hBound 0)
  have hsmooth : ContDiff ℝ 2 g := hbl.contDiff_of_continuous hcont 2
  have hBound2 : ∀ x ∈ Set.Icc a b, |iteratedDeriv 2 g x| ≤ Ω ^ 2 * gNorm := fun x _ ↦
    hbl.norm_iteratedDeriv_sharp_le hΩ hcont hBound 2 x
  exact (abs_sub_linearInterpOn_le_of_iteratedDeriv_two hsmooth hab
    (mul_nonneg (sq_nonneg Ω) hgNorm) hBound2 ht).2

/-! ### 3. Section 3 Two-Stage Multi-Coset High-Resolution Recovery -/

/-- Fine high-resolution temporal step $T_d = T / K$ for upsampling factor $K \in \mathbb{N}$. -/
noncomputable def highResStep (T : ℝ) (K : ℕ) : ℝ :=
  T / (K : ℝ)

theorem highResStep_def (T : ℝ) (K : ℕ) :
    highResStep T K = T / (K : ℝ) := by
  unfold highResStep; rfl

/-- Multi-coset channel offsets $T_l^n = l T_d$ for $T_d = T / K$. -/
noncomputable def multiCosetOffset (N L : ℕ) (T : ℝ) (K : ℕ) : Fin N → Fin L → ℝ :=
  fun _ l ↦ (l.val : ℝ) * highResStep T K

theorem multiCosetOffset_def (N L : ℕ) (T : ℝ) (K : ℕ) (n : Fin N) (l : Fin L) :
    multiCosetOffset N L T K n l = (l.val : ℝ) * highResStep T K := by
  unfold multiCosetOffset; rfl

/-- On a multi-coset architecture with $L \ge 1$ channels, $T > 0$, and $K \ge 1$, the pairwise
offset spread at every frame is $(L - 1) T_d$. -/
theorem multiCosetOffset_spread {N L K : ℕ} (hL : 0 < L) {T : ℝ} (hT : 0 < T) (hK : 0 < K)
    (n : Fin N) :
    offsetSpread (multiCosetOffset N L T K) n =
      ((L - 1 : ℕ) : ℝ) * highResStep T K := by
  have hd_pos : 0 < highResStep T K := by
    rw [highResStep_def]
    positivity
  rw [offsetSpread_def]
  apply le_antisymm
  · rw [finLinftyNorm_le_iff _ (mul_nonneg (Nat.cast_nonneg _) hd_pos.le)]
    rintro ⟨l₁, l₂⟩
    simp only [multiCosetOffset_def, ← sub_mul, abs_mul, abs_of_pos hd_pos]
    have hdiff : |(l₁.val : ℝ) - (l₂.val : ℝ)| ≤ ((L - 1 : ℕ) : ℝ) := by
      have h1 : (l₁.val : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : l₁.val ≤ L - 1)
      have h2 : (l₂.val : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : l₂.val ≤ L - 1)
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) l₁.val, Nat.cast_nonneg (α := ℝ) l₂.val]
    exact mul_le_mul_of_nonneg_right hdiff hd_pos.le
  · let lmax : Fin L := ⟨L - 1, by omega⟩
    let lmin : Fin L := ⟨0, hL⟩
    have h1 := abs_apply_le_finLinftyNorm
      (fun p : Fin L × Fin L ↦ multiCosetOffset N L T K n p.1 - multiCosetOffset N L T K n p.2)
      (lmax, lmin)
    simp only [multiCosetOffset_def, lmax, lmin, Nat.cast_zero, zero_mul, sub_zero] at h1
    rwa [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hd_pos.le)] at h1

/-- Two-stage Section 3 high-resolution grid estimator for $\{g(m T_d)\}_{m \in \mathbb{I}_{KN}}$
from multi-coset folded measurements $\{y_l^n\}$ and recovered residues $\{\widehat{\gamma}_l^n\}$
($1 \le L \le K$): returns the unfolded sample $\widehat{g}_r^n$ on acquired cosets $r < L$,
interpolates linearly across the inter-frame gap $[nT + (L - 1)T_d, (n + 1)T]$ for
$L \le r < K$ when $n + 1 < N$, and holds $\widehat{g}_{L-1}^{N-1}$ on the final partial frame. -/
noncomputable def multiCosetGridEstimate {N L K : ℕ} (hL : 0 < L)
    (T lam : ℝ) (κ : Fin L → ℕ)
    (y : Fin N → Fin L → ℝ) (γHat : Fin N → Fin L → ℤ)
    (m : Fin (K * N)) : ℝ :=
  let n : ℕ := m.val / K
  let r : ℕ := m.val % K
  if hn : n < N then
    if hr : r < L then
      reconstructSample lam κ (y ⟨n, hn⟩) (γHat ⟨n, hn⟩) ⟨r, hr⟩
    else if hn1 : n + 1 < N then
      linearInterpOn
        (((n * K + (L - 1) : ℕ) : ℝ) * highResStep T K)
        ((((n + 1) * K : ℕ) : ℝ) * highResStep T K)
        (reconstructSample lam κ (y ⟨n, hn⟩) (γHat ⟨n, hn⟩) ⟨L - 1, by omega⟩)
        (reconstructSample lam κ (y ⟨n + 1, hn1⟩) (γHat ⟨n + 1, hn1⟩) ⟨0, hL⟩)
        ((m.val : ℝ) * highResStep T K)
    else
      reconstructSample lam κ (y ⟨n, hn⟩) (γHat ⟨n, hn⟩) ⟨L - 1, by omega⟩
  else
    0

/-- **Section 3 exact on-coset recovery**: under the Theorem 1 hypotheses on a multi-coset
architecture ($1 \le L \le K$, $T > 0$), at every high-resolution grid point $m = nK + r$
belonging to an acquired coset $r < L$, the two-stage estimator recovers $g(m T_d)$ with zero
error. -/
theorem multiCosetTwoStage_exact_on_cosets {N L K : ℕ} (hL : 0 < L) (hLK : L ≤ K)
    {g : ℝ → ℝ} {Ω gNorm lam T : ℝ} (hΩ : 0 ≤ Ω) (hlam : 0 < lam) (hT : 0 < T)
    (hbl : IsRealBandLimited Ω g) (hcont : Continuous g) (hBound : ∀ t : ℝ, |g t| ≤ gNorm)
    {κ : Fin L → ℕ} (hκ : ∀ l : Fin L, 0 < κ l) (hcop : Pairwise (Nat.Coprime on κ))
    (hSpread : maxOffsetSpread (multiCosetOffset N L T K) * Ω * gNorm < lam)
    (hDR : gNorm < lcmThreshold lam κ - maxThreshold lam κ)
    (γHat : Fin N → Fin L → ℤ)
    (hMin : ∀ n : Fin N, IsConstrainedMinimizer L lam κ
      (foldedMeasurement g T lam κ (multiCosetOffset N L T K) n) (γHat n))
    (m : Fin (K * N)) (hr : m.val % K < L) :
    multiCosetGridEstimate hL T lam κ
      (foldedMeasurement g T lam κ (multiCosetOffset N L T K)) γHat m =
      g ((m.val : ℝ) * highResStep T K) := by
  have hK : 0 < K := lt_of_lt_of_le hL hLK
  have hn : m.val / K < N := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using m.isLt)
  dsimp only [multiCosetGridEstimate]
  simp only [hn, hr, dite_true]
  rw [bandLimited_exact_sample_reconstruction hL hΩ hlam hbl hcont hBound hκ hcop T
    (multiCosetOffset N L T K) ⟨m.val / K, hn⟩ hSpread hDR (γHat ⟨m.val / K, hn⟩)
    (hMin ⟨m.val / K, hn⟩) ⟨m.val % K, hr⟩]
  rw [channelSample_def, multiCosetOffset_def, highResStep_def]
  congr 1
  have hm_nat : m.val = (m.val / K) * K + m.val % K := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod m.val K).symm
  have hm_eq : ((m.val : ℕ) : ℝ) = ((m.val / K : ℕ) : ℝ) * (K : ℝ) + ((m.val % K : ℕ) : ℝ) := by
    exact_mod_cast hm_nat
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [hm_eq]
  field_simp [hK_ne]

/-- **Section 3 two-stage high-resolution grid error bound**: under the Theorem 1 hypotheses on a
multi-coset architecture ($1 \le L \le K$, $T > 0$), at every interior high-resolution grid point
$m = nK + r$ ($n + 1 < N$ or $r < L$), the two-stage linear interpolation estimator satisfies
$|\widehat{g}(m T_d) - g(m T_d)| \le \frac{1}{8} \Omega^2 g_{\mathrm{norm}}
((K - L + 1) T_d)^2$. -/
theorem multiCosetTwoStage_interior_error_le {N L K : ℕ} (hL : 0 < L) (hLK : L ≤ K)
    {g : ℝ → ℝ} {Ω gNorm lam T : ℝ} (hΩ : 0 ≤ Ω) (hlam : 0 < lam) (hT : 0 < T)
    (hbl : IsRealBandLimited Ω g) (hcont : Continuous g) (hBound : ∀ t : ℝ, |g t| ≤ gNorm)
    {κ : Fin L → ℕ} (hκ : ∀ l : Fin L, 0 < κ l) (hcop : Pairwise (Nat.Coprime on κ))
    (hSpread : maxOffsetSpread (multiCosetOffset N L T K) * Ω * gNorm < lam)
    (hDR : gNorm < lcmThreshold lam κ - maxThreshold lam κ)
    (γHat : Fin N → Fin L → ℤ)
    (hMin : ∀ n : Fin N, IsConstrainedMinimizer L lam κ
      (foldedMeasurement g T lam κ (multiCosetOffset N L T K) n) (γHat n))
    (m : Fin (K * N)) (hint : m.val / K + 1 < N ∨ m.val % K < L) :
    |multiCosetGridEstimate hL T lam κ
        (foldedMeasurement g T lam κ (multiCosetOffset N L T K)) γHat m -
      g ((m.val : ℝ) * highResStep T K)| ≤
      (Ω ^ 2 * gNorm / 8) * (((K - L + 1 : ℕ) : ℝ) * highResStep T K) ^ 2 := by
  have hgNorm : 0 ≤ gNorm := (abs_nonneg (g 0)).trans (hBound 0)
  have hK : 0 < K := lt_of_lt_of_le hL hLK
  have hd_pos : 0 < highResStep T K := by
    rw [highResStep_def]
    positivity
  by_cases hr : m.val % K < L
  · rw [multiCosetTwoStage_exact_on_cosets hL hLK hΩ hlam hT hbl hcont hBound hκ hcop
      hSpread hDR γHat hMin m hr, sub_self, abs_zero]
    positivity
  · have hn1 : m.val / K + 1 < N := hint.resolve_right hr
    have hn : m.val / K < N := Nat.lt_of_succ_lt hn1
    dsimp only [multiCosetGridEstimate]
    simp only [hn, hr, hn1, dite_true, dite_false]
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have hrec_left :
        reconstructSample lam κ
          (foldedMeasurement g T lam κ (multiCosetOffset N L T K) ⟨m.val / K, hn⟩)
          (γHat ⟨m.val / K, hn⟩) ⟨L - 1, by omega⟩ =
        g ((((m.val / K) * K + (L - 1) : ℕ) : ℝ) * highResStep T K) := by
      rw [bandLimited_exact_sample_reconstruction hL hΩ hlam hbl hcont hBound hκ hcop T
        (multiCosetOffset N L T K) ⟨m.val / K, hn⟩ hSpread hDR (γHat ⟨m.val / K, hn⟩)
        (hMin ⟨m.val / K, hn⟩) ⟨L - 1, by omega⟩]
      rw [channelSample_def, multiCosetOffset_def, highResStep_def]
      congr 1
      push_cast
      field_simp [hK_ne]
    have hrec_right :
        reconstructSample lam κ
          (foldedMeasurement g T lam κ (multiCosetOffset N L T K) ⟨m.val / K + 1, hn1⟩)
          (γHat ⟨m.val / K + 1, hn1⟩) ⟨0, hL⟩ =
        g ((((m.val / K + 1) * K : ℕ) : ℝ) * highResStep T K) := by
      rw [bandLimited_exact_sample_reconstruction hL hΩ hlam hbl hcont hBound hκ hcop T
        (multiCosetOffset N L T K) ⟨m.val / K + 1, hn1⟩ hSpread hDR (γHat ⟨m.val / K + 1, hn1⟩)
        (hMin ⟨m.val / K + 1, hn1⟩) ⟨0, hL⟩]
      rw [channelSample_def, multiCosetOffset_def, highResStep_def]
      congr 1
      push_cast
      field_simp [hK_ne]
      ring
    rw [hrec_left, hrec_right]
    set a : ℝ := (((m.val / K) * K + (L - 1) : ℕ) : ℝ) * highResStep T K
    set b : ℝ := (((m.val / K + 1) * K : ℕ) : ℝ) * highResStep T K
    set t : ℝ := (m.val : ℝ) * highResStep T K
    have hsucc : (m.val / K + 1) * K = (m.val / K) * K + K := Nat.succ_mul (m.val / K) K
    have hab_gap : b - a = ((K - L + 1 : ℕ) : ℝ) * highResStep T K := by
      dsimp only [a, b]
      have h1 : (m.val / K) * K + (L - 1) + (K - L + 1) = (m.val / K + 1) * K := by omega
      have h1R : (((m.val / K) * K + (L - 1) : ℕ) : ℝ) + ((K - L + 1 : ℕ) : ℝ) =
          (((m.val / K + 1) * K : ℕ) : ℝ) := by exact_mod_cast h1
      have hnat : (((m.val / K + 1) * K : ℕ) : ℝ) - (((m.val / K) * K + (L - 1) : ℕ) : ℝ) =
          ((K - L + 1 : ℕ) : ℝ) := by linarith
      rw [← sub_mul, hnat]
    have hab : a < b := by
      rw [← sub_pos, hab_gap]
      have hpos : (0 : ℝ) < ((K - L + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      exact mul_pos hpos hd_pos
    have ht_mem : t ∈ Set.Icc a b := by
      have hm_decomp : m.val = (m.val / K) * K + m.val % K := by
        simpa [Nat.mul_comm] using (Nat.div_add_mod m.val K).symm
      have hmod_lt : m.val % K < K := Nat.mod_lt m.val hK
      have hle1 : (m.val / K) * K + (L - 1) ≤ m.val := by omega
      have hle2 : m.val ≤ (m.val / K + 1) * K := by omega
      refine ⟨?_, ?_⟩
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle1) hd_pos.le
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle2) hd_pos.le
    rw [abs_sub_comm]
    have hbd := bandLimited_abs_sub_linearInterpOn_le hΩ hbl hcont hBound hab ht_mem
    rwa [hab_gap] at hbd

/-! ### 4. Joint Non-Vacuity and Genuine Folding Witness -/

/-- **Joint non-vacuity and genuine folding witness**: the concrete $1$-band-limited signal
$g(t) = 9\,\mathrm{sinc}(t)$ with $L = 2$ channels, coprime moduli $\boldsymbol{\kappa} = (3, 5)$,
base threshold $\lambda = 1$, and asynchronous offsets $T_0^0 = 0, T_1^0 = 1/20$ satisfies all
hypotheses of `bandLimited_exact_sample_reconstruction` jointly, exhibits non-trivial modulo
folding ($\gamma_0^0 = 2 \ne 0$), and guarantees exact sample recovery. -/
theorem joint_nonvacuity_folding_witness :
    let g : ℝ → ℝ := fun t ↦ 9 * Real.sinc t
    let κ : Fin 2 → ℕ := ![3, 5]
    let offset : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![0, 1 / 20]
    IsRealBandLimited 1 g ∧
    Continuous g ∧
    (∀ t : ℝ, |g t| ≤ 9) ∧
    Pairwise (Nat.Coprime on κ) ∧
    maxOffsetSpread offset * 1 * 9 < 1 ∧
    9 < lcmThreshold 1 κ - maxThreshold 1 κ ∧
    groundTruthResidue g 1 1 κ offset 0 0 = 2 ∧
    (∀ γ' : Fin 2 → ℤ,
      IsConstrainedMinimizer 2 1 κ (foldedMeasurement g 1 1 κ offset 0) γ' →
        ∀ l : Fin 2,
          reconstructSample 1 κ (foldedMeasurement g 1 1 κ offset 0) γ' l =
            channelSample g 1 offset 0 l) := by
  intro g κ offset
  have hbl : IsRealBandLimited 1 g := by
    simpa [g, Pi.smul_def, smul_eq_mul] using isRealBandLimited_sinc.smul (9 : ℝ)
  have hcont : Continuous g := Real.continuous_sinc.const_mul 9
  have hBound : ∀ t : ℝ, |g t| ≤ 9 := fun t ↦ by
    dsimp only [g]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
    nlinarith [Real.abs_sinc_le_one t]
  have hκ : ∀ l : Fin 2, 0 < κ l := fun l ↦ by fin_cases l <;> decide
  have hcop : Pairwise (Nat.Coprime on κ) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · decide
    · decide
    · exact absurd rfl hij
  have hSpread : maxOffsetSpread offset * 1 * 9 < 1 := by
    have hsp0 : offsetSpread offset 0 ≤ 1 / 20 := by
      rw [offsetSpread_def, finLinftyNorm_le_iff _ (by norm_num)]
      rintro ⟨l₁, l₂⟩
      fin_cases l₁ <;> fin_cases l₂ <;> simp [offset]
    have hmax : maxOffsetSpread offset ≤ 1 / 20 := by
      rw [maxOffsetSpread_def, finLinftyNorm_le_iff _ (by norm_num)]
      intro n
      fin_cases n
      rw [abs_of_nonneg (by rw [offsetSpread_def]; exact finLinftyNorm_nonneg _)]
      exact hsp0
    linarith
  have hlcm : lcmThreshold 1 κ = 15 := by
    rw [lcmThreshold_def, Fin.prod_univ_two]
    simp [κ]
    norm_num
  have hmaxT : maxThreshold 1 κ = 5 := by
    rw [maxThreshold_def]
    apply le_antisymm
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨l, rfl⟩
      (fin_cases l <;> simp [channelThreshold_def, κ]); norm_num
    · have h1 : channelThreshold 1 κ 1 ≤ sSup (Set.range (channelThreshold 1 κ)) :=
        le_csSup (Set.finite_range _).bddAbove ⟨1, rfl⟩
      simpa [channelThreshold_def, κ] using h1
  have hDR : 9 < lcmThreshold 1 κ - maxThreshold 1 κ := by
    rw [hlcm, hmaxT]
    norm_num
  have hres0 : groundTruthResidue g 1 1 κ offset 0 0 = 2 := by
    rw [groundTruthResidue_def, foldIndex_def, channelSample_def, channelThreshold_def]
    simp [g, κ, offset, Real.sinc_zero]
    norm_num
  refine ⟨hbl, hcont, hBound, hcop, hSpread, hDR, hres0, ?_⟩
  intro γ' hMin l
  exact bandLimited_exact_sample_reconstruction (by decide : 0 < 2) zero_le_one zero_lt_one
    hbl hcont hBound hκ hcop 1 offset 0 hSpread hDR γ' hMin l

end

end Papers.arxiv_2606_21012
