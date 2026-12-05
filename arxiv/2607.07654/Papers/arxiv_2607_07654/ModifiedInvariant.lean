module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander M. Balk, "Extra Invariant in
   Magnetohydrodynamics of Planets and Stars", arXiv:2607.07654 (v1),
   https://arxiv.org/abs/2607.07654v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07654.PadeRescaling

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Enstrophy, Modified Extra Invariant, Symmetries, and Positivity

This module formalizes the first part of Section 3 of Alexander M. Balk,
*Extra Invariant in Magnetohydrodynamics of Planets and Stars* (`arXiv:2607.07654v1`):

- Conservation of the enstrophy linear combination $F = P - (\beta \mathsf{m}^2 / A^2) E$.
- Construction of the modified extra invariant $\tilde\varphi$ and its spectral energy
  representation
  $\tilde I = \int (\tilde\varphi / \omega)\,\varepsilon_{\mathbf{k}}\, d\mathbf{k}$.
- Evenness of $\tilde\varphi / \omega$ in both $p$ and $q$, and strict positivity
  $\tilde\varphi(p, q) / \omega_{\mathrm{Pade}}(p, q) > 0$ for all $p \neq 0$, justifying the
  logarithmic scale $\ln(\tilde\varphi / \omega)$ in
  Figure 1.

## Source correspondence

- `adiabatic3.tex`:
  - `\label{enstrophy}` (Section 3)
  - `\label{tildePhi}`, `\label{tildeI}` (Section 3)
  - `\label{fig:ContourPlot}` (Section 3)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_07654

open scoped Topology
open Filter MeasureTheory

/-! ### Enstrophy invariant -/

/-- Enstrophy spectral kernel $p / (1 + \mathsf{m}^2 (q^2 + \alpha p^2))$. -/
noncomputable def enstrophyKernel (f β A c p q : ℝ) : ℝ :=
  p / (1 + magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2))

@[simp]
theorem enstrophyKernel_apply (f β A c p q : ℝ) :
    enstrophyKernel f β A c p q =
      p / (1 + magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2)) :=
  rfl

/-- Enstrophy spectral integral
$F = \int \frac{p}{1 + \mathsf{m}^2 (q^2 + \alpha p^2)} N_{\mathbf{k}}\, d\mathbf{k}$. -/
noncomputable def waveEnstrophy (f β A c : ℝ) (N : ℝ × ℝ → ℝ) : ℝ :=
  extraInvariantIntegral (fun k ↦ enstrophyKernel f β A c k.1 k.2) N

theorem waveEnstrophy_def (f β A c : ℝ) (N : ℝ × ℝ → ℝ) :
    waveEnstrophy f β A c N =
      extraInvariantIntegral (fun k ↦ enstrophyKernel f β A c k.1 k.2) N :=
  rfl

private lemma anisotropyRatio_nonneg (A c : ℝ) : 0 ≤ anisotropyRatio A c := by
  rw [anisotropyRatio_apply]
  positivity

/-- Kernel identity $p - \frac{\beta \mathsf{m}^2}{A^2} \omega_{\mathrm{Pade}}(p, q) =
\frac{p}{1 + \mathsf{m}^2 (q^2 + \alpha p^2)}$. -/
theorem enstrophyKernel_eq_linear_comb {f β A c : ℝ} (hβ : β ≠ 0) (hA : A ≠ 0) (p q : ℝ) :
    p - (β * magRossbyRadius f β A c ^ 2 / A ^ 2) * padeSlowFreq f β A c p q =
      enstrophyKernel f β A c p q := by
  have hα : 0 ≤ anisotropyRatio A c := anisotropyRatio_nonneg A c
  have hden : 1 + magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2) ≠ 0 := by
    positivity
  rw [padeSlowFreq_apply, leadingSlowFreq_apply, enstrophyKernel_apply]
  field_simp [hβ, hA, hden]
  ring

/-- `enstrophyKernel` is conserved on three-wave resonances of `padeSlowFreq`. -/
theorem enstrophyKernel_threeWave {f β A c : ℝ} (hβ : β ≠ 0) (hA : A ≠ 0) :
    isThreeWaveInvariant (fun k ↦ padeSlowFreq f β A c k.1 k.2)
      (fun k ↦ enstrophyKernel f β A c k.1 k.2) := by
  have hlin := isThreeWaveInvariant_linear_comb 1
    (-(β * magRossbyRadius f β A c ^ 2 / A ^ 2))
    (fst_isThreeWaveInvariant (fun k ↦ padeSlowFreq f β A c k.1 k.2))
    (freq_isThreeWaveInvariant (fun k ↦ padeSlowFreq f β A c k.1 k.2))
  intro k₁ k₂ k₃ hk₁ hk₂ hk₃ hres
  have h1 := hlin k₁ k₂ k₃ hk₁ hk₂ hk₃ hres
  dsimp only at h1 ⊢
  rw [← enstrophyKernel_eq_linear_comb hβ hA k₁.1 k₁.2,
    ← enstrophyKernel_eq_linear_comb hβ hA k₂.1 k₂.2,
    ← enstrophyKernel_eq_linear_comb hβ hA k₃.1 k₃.2]
  linarith

/-- Enstrophy integral relation $P - \frac{\beta \mathsf{m}^2}{A^2} E = F$. -/
theorem waveEnstrophy_eq_momentum_sub_energy {f β A c : ℝ} (hβ : β ≠ 0) (hA : A ≠ 0)
    {N : ℝ × ℝ → ℝ}
    (hP : Integrable (fun k : ℝ × ℝ ↦ k.1 * N k))
    (hE : Integrable (fun k : ℝ × ℝ ↦ padeSlowFreq f β A c k.1 k.2 * N k)) :
    zonalMomentum N -
        (β * magRossbyRadius f β A c ^ 2 / A ^ 2) *
          waveEnergy (fun k ↦ padeSlowFreq f β A c k.1 k.2) N =
      waveEnstrophy f β A c N := by
  simp only [zonalMomentum_def, waveEnergy_def, waveEnstrophy_def, extraInvariantIntegral_def]
  rw [← integral_const_mul, ← integral_sub hP (hE.const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only
  linear_combination (enstrophyKernel_eq_linear_comb hβ hA k.1 k.2) * N k

/-! ### Modified extra invariant $\tilde\varphi$ and ratio $\tilde\varphi / \omega$ -/

/-- Modified extra-invariant kernel
$\tilde\varphi(p, q) = \varphi(p, q) - 2\mathsf{m}\sqrt{3\alpha}\, p +
2\mathsf{m}^3 \sqrt{3\alpha} (\beta / A^2) \omega_{\mathrm{Pade}}(p, q)$. -/
noncomputable def modifiedExtraKernel (f β A c p q : ℝ) : ℝ :=
  mhdExtraKernel f β A c p q -
    2 * magRossbyRadius f β A c * Real.sqrt (3 * anisotropyRatio A c) * p +
    2 * magRossbyRadius f β A c ^ 3 * Real.sqrt (3 * anisotropyRatio A c) * (β / A ^ 2) *
      padeSlowFreq f β A c p q

@[simp]
theorem modifiedExtraKernel_apply (f β A c p q : ℝ) :
    modifiedExtraKernel f β A c p q =
      mhdExtraKernel f β A c p q -
        2 * magRossbyRadius f β A c * Real.sqrt (3 * anisotropyRatio A c) * p +
        2 * magRossbyRadius f β A c ^ 3 * Real.sqrt (3 * anisotropyRatio A c) * (β / A ^ 2) *
          padeSlowFreq f β A c p q :=
  rfl

/-- Modified extra-invariant spectral integral
$\tilde I = \int \tilde\varphi(\mathbf{k})\, N_{\mathbf{k}}\, d\mathbf{k}$. -/
noncomputable def modifiedExtraInvariant (f β A c : ℝ) (N : ℝ × ℝ → ℝ) : ℝ :=
  extraInvariantIntegral (fun k ↦ modifiedExtraKernel f β A c k.1 k.2) N

theorem modifiedExtraInvariant_def (f β A c : ℝ) (N : ℝ × ℝ → ℝ) :
    modifiedExtraInvariant f β A c N =
      extraInvariantIntegral (fun k ↦ modifiedExtraKernel f β A c k.1 k.2) N :=
  rfl

/-- Ratio $\tilde\varphi(p, q) / \omega_{\mathrm{Pade}}(p, q)$ measuring extra invariant carried
per unit energy parcel. -/
noncomputable def extraPerEnergyRatio (f β A c p q : ℝ) : ℝ :=
  modifiedExtraKernel f β A c p q / padeSlowFreq f β A c p q

@[simp]
theorem extraPerEnergyRatio_apply (f β A c p q : ℝ) :
    extraPerEnergyRatio f β A c p q =
      modifiedExtraKernel f β A c p q / padeSlowFreq f β A c p q :=
  rfl

/-- Spectral energy representation
$\tilde I = \int (\tilde\varphi/\omega)\,\varepsilon_{\mathbf{k}}\, d\mathbf{k}$ when
$N_{\mathbf{k}} = \varepsilon_{\mathbf{k}} / \omega(\mathbf{k})$. -/
theorem modifiedExtraInvariant_eq_energy_integral (f β A c : ℝ) (ε : ℝ × ℝ → ℝ)
    (hω : ∀ k : ℝ × ℝ, padeSlowFreq f β A c k.1 k.2 = 0 → ε k = 0) :
    modifiedExtraInvariant f β A c
        (waveAction (fun k ↦ padeSlowFreq f β A c k.1 k.2) ε) =
      ∫ k : ℝ × ℝ, extraPerEnergyRatio f β A c k.1 k.2 * ε k := by
  simp only [modifiedExtraInvariant_def, extraInvariantIntegral_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [waveAction_apply, extraPerEnergyRatio_apply]
  by_cases hk : padeSlowFreq f β A c k.1 k.2 = 0
  · simp [hω k hk]
  · field_simp [hk]

/-- Dimensionless modified extra-invariant kernel
$\tilde\Phi(P, Q) = \Phi(P, Q) - 2\sqrt{3}\, P / (1 + P^2 + Q^2)$. -/
noncomputable def rossbyModifiedKernel (P Q : ℝ) : ℝ :=
  rossbyExtraKernel P Q - 2 * Real.sqrt 3 * P / (1 + P ^ 2 + Q ^ 2)

@[simp]
theorem rossbyModifiedKernel_apply (P Q : ℝ) :
    rossbyModifiedKernel P Q =
      rossbyExtraKernel P Q - 2 * Real.sqrt 3 * P / (1 + P ^ 2 + Q ^ 2) :=
  rfl

/-- Exact algebraic reduction $\tilde\varphi(p, q) = \varphi(p, q) -
\frac{2\mathsf{m}\sqrt{3\alpha}\, p}{1 + \mathsf{m}^2 (q^2 + \alpha p^2)}$. -/
theorem modifiedExtraKernel_eq_sub_enstrophy {f β A c : ℝ} (hβ : β ≠ 0) (hA : A ≠ 0) (p q : ℝ) :
    modifiedExtraKernel f β A c p q =
      mhdExtraKernel f β A c p q -
        2 * magRossbyRadius f β A c * Real.sqrt (3 * anisotropyRatio A c) *
          enstrophyKernel f β A c p q := by
  rw [modifiedExtraKernel_apply, ← enstrophyKernel_eq_linear_comb hβ hA p q]
  ring

/-- Rescaling identity
$\tilde\varphi(p, q) = \tilde\Phi(\mathsf{m}\sqrt{\alpha}\, p, \mathsf{m}\, q)$ connecting
`modifiedExtraKernel` to `rossbyModifiedKernel`. -/
theorem modifiedExtraKernel_eq_rossbyModifiedKernel {f β A c : ℝ}
    (hf : f ≠ 0) (hβ : β ≠ 0) (hA : A ≠ 0) (hc : c ≠ 0) (p q : ℝ) :
    modifiedExtraKernel f β A c p q =
      rossbyModifiedKernel (magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c) * p)
        (magRossbyRadius f β A c * q) := by
  have hm_ne : magRossbyRadius f β A c ≠ 0 := magRossbyRadius_ne_zero hf hβ hA hc
  have hα_pos : 0 < anisotropyRatio A c := anisotropyRatio_pos hc
  have hsqrt_sq : Real.sqrt (anisotropyRatio A c) ^ 2 = anisotropyRatio A c :=
    Real.sq_sqrt (le_of_lt hα_pos)
  have hsqrt3 : Real.sqrt 3 * Real.sqrt (anisotropyRatio A c) =
      Real.sqrt (3 * anisotropyRatio A c) :=
    (Real.sqrt_mul (by norm_num) (anisotropyRatio A c)).symm
  rw [modifiedExtraKernel_eq_sub_enstrophy hβ hA p q,
    mhdExtraKernel_eq_rossbyExtraKernel hf hβ hA hc p q,
    rossbyModifiedKernel_apply, enstrophyKernel_apply]
  congr 1
  have hden : (magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c) * p) ^ 2 +
      (magRossbyRadius f β A c * q) ^ 2 =
      magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2) := by
    calc
      (magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c) * p) ^ 2 +
          (magRossbyRadius f β A c * q) ^ 2
        = magRossbyRadius f β A c ^ 2 *
            (q ^ 2 + Real.sqrt (anisotropyRatio A c) ^ 2 * p ^ 2) := by ring
      _ = magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2) := by
          rw [hsqrt_sq]
  have hden1 : 1 + (magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c) * p) ^ 2 +
      (magRossbyRadius f β A c * q) ^ 2 =
      1 + magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2) := by
    linarith
  rw [hden1]
  calc
    2 * magRossbyRadius f β A c * Real.sqrt (3 * anisotropyRatio A c) *
        (p / (1 + magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2)))
      = 2 * (Real.sqrt 3 * Real.sqrt (anisotropyRatio A c)) *
          magRossbyRadius f β A c * p /
          (1 + magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2)) := by
        rw [hsqrt3]; ring
    _ = 2 * Real.sqrt 3 * (magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c) * p) /
          (1 + magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2)) := by
        ring

/-! ### Symmetry and strict positivity of $\tilde\varphi / \omega$ -/

/-- `rossbyExtraKernel` is odd in $P$ and even in $Q$. -/
theorem rossbyExtraKernel_neg_fst (P Q : ℝ) :
    rossbyExtraKernel (-P) Q = -rossbyExtraKernel P Q := by
  rw [rossbyExtraKernel_apply, rossbyExtraKernel_apply]
  have h1 : (Q + Real.sqrt 3 * -P) / ((-P) ^ 2 + Q ^ 2) =
      (Q - Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2) := by ring
  have h2 : (Q - Real.sqrt 3 * -P) / ((-P) ^ 2 + Q ^ 2) =
      (Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2) := by ring
  rw [h1, h2]
  ring

theorem rossbyExtraKernel_neg_snd (P Q : ℝ) :
    rossbyExtraKernel P (-Q) = rossbyExtraKernel P Q := by
  rw [rossbyExtraKernel_apply, rossbyExtraKernel_apply]
  have h1 : (-Q + Real.sqrt 3 * P) / (P ^ 2 + (-Q) ^ 2) =
      -((Q - Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) := by ring
  have h2 : (-Q - Real.sqrt 3 * P) / (P ^ 2 + (-Q) ^ 2) =
      -((Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) := by ring
  rw [h1, h2, Real.arctan_neg, Real.arctan_neg]
  ring

/-- `rossbyModifiedKernel` is odd in $P$ and even in $Q$. -/
theorem rossbyModifiedKernel_neg_fst (P Q : ℝ) :
    rossbyModifiedKernel (-P) Q = -rossbyModifiedKernel P Q := by
  rw [rossbyModifiedKernel_apply, rossbyModifiedKernel_apply, rossbyExtraKernel_neg_fst]
  have h1 : 2 * Real.sqrt 3 * -P / (1 + (-P) ^ 2 + Q ^ 2) =
      -(2 * Real.sqrt 3 * P / (1 + P ^ 2 + Q ^ 2)) := by ring
  rw [h1]
  ring

theorem rossbyModifiedKernel_neg_snd (P Q : ℝ) :
    rossbyModifiedKernel P (-Q) = rossbyModifiedKernel P Q := by
  rw [rossbyModifiedKernel_apply, rossbyModifiedKernel_apply, rossbyExtraKernel_neg_snd]
  have h1 : 1 + P ^ 2 + (-Q) ^ 2 = 1 + P ^ 2 + Q ^ 2 := by ring
  rw [h1]

private lemma rossbyFreq_neg_fst (P Q : ℝ) : rossbyFreq (-P) Q = -rossbyFreq P Q := by
  rw [rossbyFreq_apply, rossbyFreq_apply]
  have hnum : -P * ((-P) ^ 2 + Q ^ 2) = -(P * (P ^ 2 + Q ^ 2)) := by ring
  have hden : 1 + (-P) ^ 2 + Q ^ 2 = 1 + P ^ 2 + Q ^ 2 := by ring
  rw [hnum, hden, neg_div]

private lemma rossbyFreq_neg_snd (P Q : ℝ) : rossbyFreq P (-Q) = rossbyFreq P Q := by
  rw [rossbyFreq_apply, rossbyFreq_apply]
  have hsq : (-Q) ^ 2 = Q ^ 2 := by ring
  rw [hsq]

/-- The ratio $\tilde\varphi(p, q) / \omega_{\mathrm{Pade}}(p, q)$ is even in both $p$ and $q$. -/
theorem extraPerEnergyRatio_even_fst {f β A c : ℝ}
    (hf : f ≠ 0) (hβ : β ≠ 0) (hA : A ≠ 0) (hc : c ≠ 0) (p q : ℝ) :
    extraPerEnergyRatio f β A c (-p) q = extraPerEnergyRatio f β A c p q := by
  rw [extraPerEnergyRatio_apply, extraPerEnergyRatio_apply,
    modifiedExtraKernel_eq_rossbyModifiedKernel hf hβ hA hc,
    modifiedExtraKernel_eq_rossbyModifiedKernel hf hβ hA hc,
    padeSlowFreq_rescale hf hβ hA hc, padeSlowFreq_rescale hf hβ hA hc]
  have hP : magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c) * -p =
      -(magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c) * p) := by ring
  rw [hP, rossbyModifiedKernel_neg_fst, rossbyFreq_neg_fst]
  ring

theorem extraPerEnergyRatio_even_snd {f β A c : ℝ}
    (hf : f ≠ 0) (hβ : β ≠ 0) (hA : A ≠ 0) (hc : c ≠ 0) (p q : ℝ) :
    extraPerEnergyRatio f β A c p (-q) = extraPerEnergyRatio f β A c p q := by
  rw [extraPerEnergyRatio_apply, extraPerEnergyRatio_apply,
    modifiedExtraKernel_eq_rossbyModifiedKernel hf hβ hA hc,
    modifiedExtraKernel_eq_rossbyModifiedKernel hf hβ hA hc,
    padeSlowFreq_rescale hf hβ hA hc, padeSlowFreq_rescale hf hβ hA hc]
  have hQ : magRossbyRadius f β A c * -q = -(magRossbyRadius f β A c * q) := by ring
  rw [hQ, rossbyModifiedKernel_neg_snd, rossbyFreq_neg_snd]

private lemma arctan_gt_three_div {t : ℝ} (ht : 0 < t) :
    3 * t / (3 + t ^ 2) < Real.arctan t := by
  let g : ℝ → ℝ := fun x ↦ Real.arctan x - 3 * x / (3 + x ^ 2)
  let g' : ℝ → ℝ := fun x ↦ 4 * x ^ 4 / ((1 + x ^ 2) * (3 + x ^ 2) ^ 2)
  have hcont : Continuous g := by
    refine Real.continuous_arctan.sub (Continuous.div (continuous_const.mul continuous_id)
      (continuous_const.add (continuous_id.pow 2)) fun x ↦ by positivity)
  have hderiv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.arctan x) (1 / (1 + x ^ 2) * 1) x :=
      (hasDerivAt_id x).arctan
    have hd2 : HasDerivAt (fun x : ℝ ↦ 3 * x / (3 + x ^ 2))
        ((3 * 1 * (3 + x ^ 2) - 3 * x * (0 + 2 * x ^ (2 - 1) * 1)) / (3 + x ^ 2) ^ 2) x :=
      ((hasDerivAt_id x).const_mul 3).div
        ((hasDerivAt_const x 3).add ((hasDerivAt_id x).pow 2)) (by positivity)
    refine (hd1.sub hd2).congr_deriv ?_
    dsimp only [g']
    have h1 : 1 + x ^ 2 ≠ 0 := by positivity
    have h2 : 3 + x ^ 2 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    exists_hasDerivAt_eq_slope g g' ht hcont.continuousOn (fun x _ ↦ hderiv x)
  have hg0 : g 0 = 0 := by simp [g]
  have hc_pos : 0 < c := hc_mem.1
  have hgp : 0 < g' c := by
    dsimp only [g']
    positivity
  rw [hc_eq, hg0, sub_zero, sub_zero, div_pos_iff_of_pos_right ht] at hgp
  dsimp only [g] at hgp
  linarith

private lemma arctan_ge_three_div {t : ℝ} (ht : 0 ≤ t) :
    3 * t / (3 + t ^ 2) ≤ Real.arctan t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · exact le_of_lt (arctan_gt_three_div hpos)

private lemma rossbyModified_rational_case1 {P Q : ℝ} (hP : 0 < P) (hQ : Q ^ 2 ≤ 3 * P ^ 2) :
    2 * Real.sqrt 3 * P / (1 + P ^ 2 + Q ^ 2) ≤
      3 * ((Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) /
          (3 + ((Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) ^ 2) +
        3 * ((-Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) /
          (3 + ((-Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) ^ 2) := by
  have hK_pos : 0 < P ^ 2 + Q ^ 2 := by positivity
  have hK_ne : P ^ 2 + Q ^ 2 ≠ 0 := hK_pos.ne'
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd1 : 3 + ((Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) ^ 2 =
      (3 * (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 + 3 * P ^ 2 + 2 * Real.sqrt 3 * P * Q) /
        (P ^ 2 + Q ^ 2) ^ 2 := by
    field_simp [hK_ne]
    linear_combination P ^ 2 * hs3_sq
  have hd2 : 3 + ((-Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) ^ 2 =
      (3 * (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 + 3 * P ^ 2 - 2 * Real.sqrt 3 * P * Q) /
        (P ^ 2 + Q ^ 2) ^ 2 := by
    field_simp [hK_ne]
    linear_combination P ^ 2 * hs3_sq
  have hprod : (3 * (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 + 3 * P ^ 2 + 2 * Real.sqrt 3 * P * Q) *
      (3 * (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 + 3 * P ^ 2 - 2 * Real.sqrt 3 * P * Q) =
      (3 * (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2) ^ 2 + 36 * P ^ 2 * (P ^ 2 + Q ^ 2) ^ 2 := by
    calc
      (3 * (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 + 3 * P ^ 2 + 2 * Real.sqrt 3 * P * Q) *
          (3 * (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 + 3 * P ^ 2 - 2 * Real.sqrt 3 * P * Q)
        = (3 * (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 + 3 * P ^ 2) ^ 2 -
            4 * Real.sqrt 3 ^ 2 * P ^ 2 * Q ^ 2 := by ring
      _ = (3 * (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 + 3 * P ^ 2) ^ 2 - 12 * P ^ 2 * Q ^ 2 := by
          rw [hs3_sq]; ring
      _ = (3 * (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2) ^ 2 +
            36 * P ^ 2 * (P ^ 2 + Q ^ 2) ^ 2 := by ring
  have hprod_pos : 0 < (3 * (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2) ^ 2 +
      36 * P ^ 2 * (P ^ 2 + Q ^ 2) ^ 2 := by
    positivity
  have hsum : 3 * ((Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) /
        (3 + ((Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) ^ 2) +
      3 * ((-Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) /
        (3 + ((-Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) ^ 2) =
      6 * Real.sqrt 3 * P * (P ^ 2 + Q ^ 2) *
        (3 * (P ^ 2 + Q ^ 2) ^ 2 + 3 * P ^ 2 - Q ^ 2) /
        ((3 * (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2) ^ 2 +
          36 * P ^ 2 * (P ^ 2 + Q ^ 2) ^ 2) := by
    rw [hd1, hd2]
    have h1 : 3 * ((Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) /
        ((3 * (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 + 3 * P ^ 2 + 2 * Real.sqrt 3 * P * Q) /
          (P ^ 2 + Q ^ 2) ^ 2) =
        3 * (Q + Real.sqrt 3 * P) * (P ^ 2 + Q ^ 2) /
          (3 * (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 + 3 * P ^ 2 + 2 * Real.sqrt 3 * P * Q) := by
      field_simp [hK_ne]
    have h2 : 3 * ((-Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) /
        ((3 * (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 + 3 * P ^ 2 - 2 * Real.sqrt 3 * P * Q) /
          (P ^ 2 + Q ^ 2) ^ 2) =
        3 * (-Q + Real.sqrt 3 * P) * (P ^ 2 + Q ^ 2) /
          (3 * (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 + 3 * P ^ 2 - 2 * Real.sqrt 3 * P * Q) := by
      field_simp [hK_ne]
    rw [h1, h2]
    have hf1 : 3 * (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 + 3 * P ^ 2 + 2 * Real.sqrt 3 * P * Q ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hprod; linarith
    have hf2 : 3 * (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 + 3 * P ^ 2 - 2 * Real.sqrt 3 * P * Q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hprod; linarith
    rw [div_add_div _ _ hf1 hf2, hprod]
    congr 1
    ring
  rw [hsum, div_le_div_iff₀ (by positivity) hprod_pos]
  have hid : 6 * Real.sqrt 3 * P * (P ^ 2 + Q ^ 2) *
        (3 * (P ^ 2 + Q ^ 2) ^ 2 + 3 * P ^ 2 - Q ^ 2) * (1 + P ^ 2 + Q ^ 2) -
      2 * Real.sqrt 3 * P *
        ((3 * (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2) ^ 2 +
          36 * P ^ 2 * (P ^ 2 + Q ^ 2) ^ 2) =
      8 * Real.sqrt 3 * P * Q ^ 2 * (3 * P ^ 2 - Q ^ 2) := by ring
  have hnonneg : 0 ≤ 8 * Real.sqrt 3 * P * Q ^ 2 * (3 * P ^ 2 - Q ^ 2) := by
    have : 0 ≤ 3 * P ^ 2 - Q ^ 2 := by linarith
    positivity
  linarith

private lemma rossbyModified_rational_case2_diff {P Q : ℝ} (hP : 0 < P) (hQ : 3 * P ^ 2 < Q ^ 2) :
    let u := 2 * Real.sqrt 3 * P * (P ^ 2 + Q ^ 2) /
      ((P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2)
    3 * u / (3 + u ^ 2) - 2 * Real.sqrt 3 * P / (1 + P ^ 2 + Q ^ 2) =
      8 * Real.sqrt 3 * P ^ 3 * (Q ^ 2 - 3 * P ^ 2) /
        ((((P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2) ^ 2 + 4 * P ^ 2 * (P ^ 2 + Q ^ 2) ^ 2) *
          (1 + P ^ 2 + Q ^ 2)) := by
  dsimp only
  have hK_pos : 0 < P ^ 2 + Q ^ 2 := by positivity
  have hD_pos : 0 < (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2 := by
    have h1 : 0 < (P ^ 2 + Q ^ 2) ^ 2 := by positivity
    linarith
  have hD_ne : (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2 ≠ 0 := hD_pos.ne'
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hden4 : ((P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2) ^ 2 +
      4 * P ^ 2 * (P ^ 2 + Q ^ 2) ^ 2 ≠ 0 := by positivity
  have hden5 : 1 + P ^ 2 + Q ^ 2 ≠ 0 := by positivity
  have h3u : 3 * (2 * Real.sqrt 3 * P * (P ^ 2 + Q ^ 2) /
        ((P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2)) /
      (3 + (2 * Real.sqrt 3 * P * (P ^ 2 + Q ^ 2) /
        ((P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2)) ^ 2) =
      2 * Real.sqrt 3 * P * (P ^ 2 + Q ^ 2) *
        ((P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2) /
        (((P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2) ^ 2 + 4 * P ^ 2 * (P ^ 2 + Q ^ 2) ^ 2) := by
    have hden3 : 3 + (2 * Real.sqrt 3 * P * (P ^ 2 + Q ^ 2) /
        ((P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2)) ^ 2 ≠ 0 := by positivity
    rw [div_eq_div_iff hden3 hden4]
    field_simp [hD_ne]
    rw [hs3_sq]
    ring
  rw [h3u, div_sub_div _ _ hden4 hden5]
  congr 1
  ring

private lemma rossbyModified_rational_case2 {P Q : ℝ} (hP : 0 < P) (hQ : 3 * P ^ 2 < Q ^ 2) :
    let u := 2 * Real.sqrt 3 * P * (P ^ 2 + Q ^ 2) /
      ((P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2)
    2 * Real.sqrt 3 * P / (1 + P ^ 2 + Q ^ 2) < 3 * u / (3 + u ^ 2) := by
  dsimp only
  have hdiff := rossbyModified_rational_case2_diff hP hQ
  dsimp only at hdiff
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hpos : 0 < 8 * Real.sqrt 3 * P ^ 3 * (Q ^ 2 - 3 * P ^ 2) /
      ((((P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2) ^ 2 + 4 * P ^ 2 * (P ^ 2 + Q ^ 2) ^ 2) *
        (1 + P ^ 2 + Q ^ 2)) := by
    have : 0 < Q ^ 2 - 3 * P ^ 2 := by linarith
    positivity
  linarith

/-- Single-arctangent reduction of `rossbyExtraKernel` in the outer cone $3 P^2 < Q^2$ ($P > 0$). -/
theorem rossbyExtraKernel_eq_arctan {P Q : ℝ} (hP : 0 < P) (hQ : 3 * P ^ 2 < Q ^ 2) :
    rossbyExtraKernel P Q =
      Real.arctan (2 * Real.sqrt 3 * P * (P ^ 2 + Q ^ 2) /
        ((P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2)) := by
  rw [rossbyExtraKernel_apply]
  have hK_pos : 0 < P ^ 2 + Q ^ 2 := by positivity
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrew : Real.arctan ((Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) -
      Real.arctan ((Q - Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) =
      Real.arctan ((Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) +
        Real.arctan ((-Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) := by
    have h1 : (-Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2) =
        -((Q - Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) := by ring
    rw [h1, Real.arctan_neg, sub_eq_add_neg]
  have hxy_lt : ((Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) *
      ((-Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) < 1 := by
    have h1 : ((Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) *
        ((-Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) =
        (3 * P ^ 2 - Q ^ 2) / (P ^ 2 + Q ^ 2) ^ 2 := by
      field_simp [hK_pos.ne']
      linear_combination P ^ 2 * hs3_sq
    rw [h1, div_lt_one (by positivity)]
    nlinarith [sq_nonneg (P ^ 2 + Q ^ 2)]
  have hD_pos : 0 < (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2 := by
    have h1 : 0 < (P ^ 2 + Q ^ 2) ^ 2 := by positivity
    linarith
  have hden1 : 1 - (Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2) *
      ((-Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) ≠ 0 := by linarith
  rw [hrew, Real.arctan_add hxy_lt]
  congr 1
  rw [div_eq_div_iff hden1 hD_pos.ne']
  field_simp [hK_pos.ne']
  linear_combination 2 * Real.sqrt 3 * P ^ 3 * hs3_sq

/-- Strict positivity $\tilde\Phi(P, Q) > 0$ for all $P > 0$ and $Q \in \mathbb{R}$. -/
theorem rossbyModifiedKernel_pos_of_pos {P Q : ℝ} (hP : 0 < P) :
    0 < rossbyModifiedKernel P Q := by
  rw [rossbyModifiedKernel_apply, sub_pos]
  by_cases hQ : Q ^ 2 ≤ 3 * P ^ 2
  · rw [rossbyExtraKernel_apply]
    have hK_pos : 0 < P ^ 2 + Q ^ 2 := by positivity
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hrew : Real.arctan ((Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) -
        Real.arctan ((Q - Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) =
        Real.arctan ((Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) +
          Real.arctan ((-Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) := by
      have h1 : (-Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2) =
          -((Q - Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) := by ring
      rw [h1, Real.arctan_neg, sub_eq_add_neg]
    rw [hrew]
    have hQ_abs : |Q| ≤ Real.sqrt 3 * P := by
      have h1 : |Q| ^ 2 ≤ (Real.sqrt 3 * P) ^ 2 := by
        rw [sq_abs, mul_pow, hs3_sq]; exact hQ
      nlinarith [abs_nonneg Q, mul_nonneg hs3_pos.le hP.le]
    have hQ_bounds := abs_le.1 hQ_abs
    have hx_nn : 0 ≤ (Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2) :=
      div_nonneg (by linarith) (le_of_lt hK_pos)
    have hy_nn : 0 ≤ (-Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2) :=
      div_nonneg (by linarith) (le_of_lt hK_pos)
    have hxy_pos : 0 < (Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2) +
        (-Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2) := by
      have hsum : (Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2) +
          (-Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2) =
          2 * Real.sqrt 3 * P / (P ^ 2 + Q ^ 2) := by ring
      rw [hsum]; positivity
    have hstrict : 3 * ((Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) /
          (3 + ((Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) ^ 2) +
        3 * ((-Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) /
          (3 + ((-Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) ^ 2) <
        Real.arctan ((Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) +
          Real.arctan ((-Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) := by
      rcases eq_or_lt_of_le hx_nn with hx0 | hxpos
      · have hypos : 0 < (-Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2) := by linarith
        linarith [arctan_ge_three_div hx_nn, arctan_gt_three_div hypos]
      · linarith [arctan_gt_three_div hxpos, arctan_ge_three_div hy_nn]
    exact lt_of_le_of_lt (rossbyModified_rational_case1 hP hQ) hstrict
  · push Not at hQ
    rw [rossbyExtraKernel_eq_arctan hP hQ]
    have hD_pos : 0 < (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2 := by
      have : 0 < (P ^ 2 + Q ^ 2) ^ 2 := by positivity
      linarith
    have hu_pos : 0 < 2 * Real.sqrt 3 * P * (P ^ 2 + Q ^ 2) /
        ((P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2) := by positivity
    exact lt_trans (rossbyModified_rational_case2 hP hQ) (arctan_gt_three_div hu_pos)

/-- Strict positivity $\tilde\varphi(p, q) / \omega_{\mathrm{Pade}}(p, q) > 0$ for all $p \neq 0$
and $q \in \mathbb{R}$ (justifying the logarithmic contour scale $\ln(\tilde\varphi/\omega)$ in
Figure 1 of the paper). -/
theorem extraPerEnergyRatio_pos {f β A c : ℝ}
    (hf : 0 < f) (hβ : 0 < β) (hA : 0 < A) (hc : 0 < c) {p : ℝ} (hp : p ≠ 0) (q : ℝ) :
    0 < extraPerEnergyRatio f β A c p q := by
  wlog hp_pos : 0 < p generalizing p
  · have hp_neg : p < 0 := lt_of_le_of_ne (not_lt.1 hp_pos) hp
    rw [← extraPerEnergyRatio_even_fst hf.ne' hβ.ne' hA.ne' hc.ne']
    exact this (neg_ne_zero.2 hp) (neg_pos.2 hp_neg)
  rw [extraPerEnergyRatio_apply,
    modifiedExtraKernel_eq_rossbyModifiedKernel hf.ne' hβ.ne' hA.ne' hc.ne' p q,
    padeSlowFreq_rescale hf.ne' hβ.ne' hA.ne' hc.ne' p q]
  have hm_pos : 0 < magRossbyRadius f β A c := magRossbyRadius_pos hf hβ hA hc
  have hs_pos : 0 < Real.sqrt (anisotropyRatio A c) :=
    Real.sqrt_pos.2 (anisotropyRatio_pos hc.ne')
  have hnum_pos : 0 < rossbyModifiedKernel
      (magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c) * p)
      (magRossbyRadius f β A c * q) :=
    rossbyModifiedKernel_pos_of_pos (by positivity)
  have hden_pos : 0 < (A ^ 2 / (β * magRossbyRadius f β A c ^ 3 *
      Real.sqrt (anisotropyRatio A c))) *
      rossbyFreq (magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c) * p)
        (magRossbyRadius f β A c * q) := by
    rw [rossbyFreq_apply]; positivity
  exact div_pos hnum_pos hden_pos

end Papers.arxiv_2607_07654
