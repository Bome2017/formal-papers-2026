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

public import Papers.arxiv_2607_07654.Dispersion
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Large-Wavenumber Padé Growth, Singular Invariant, and Rescaling Kernels

This module formalizes the large-wavenumber asymptotics contrasting `padeSlowFreq` and
`betaSmhdDispersionPoly` with `secondOrderSlowFreq`, the singular long-wave extra invariant
`\label{0extra}`, and the rescaling identities connecting `mhdExtraKernel` and `padeSlowFreq`
to `rossbyExtraKernel` and `rossbyFreq` in Section 2 of Alexander M. Balk,
*Extra Invariant in Magnetohydrodynamics of Planets and Stars* (`arXiv:2607.07654v1`).

## Main declarations

- `padeSlowFreq_large_wavenumber_linear_bound`: global $O(|p|)$ bound on `padeSlowFreq`.
- `betaSmhdDispersionPoly_large_wavenumber_root_linear_bound`: global $O(\|(p, q)\| + 1)$
  bound on every real root of `betaSmhdDispersionPoly`.
- `secondOrderSlowFreq_large_wavenumber_quintic_lower_bound`, `secondOrderSlowFreq_sign_reversal`:
  quintic $O(p^5)$ blowup and sign reversal of `secondOrderSlowFreq` at large wavenumbers.
- `singularExtraKernel`, `singularExtraKernel_threeWave`, `singularExtraKernel_not_integrableOn`,
  `singularExtraKernel_not_sign_definite`: leading-order singular extra invariant
  $\varphi_0(p, q) = p^3 / (q^2 - 3 \alpha p^2)$, its non-integrable
  singularity, and its indefiniteness.
- `rossbyExtraKernel`, `mhdExtraKernel`, `padeSlowFreq_rescale`,
  `mhdExtraKernel_eq_rossbyExtraKernel`: regular arctangent extra-invariant kernels and exact
  coordinate rescaling.

## Source correspondence

- `adiabatic3.tex`:
  - `\label{ArcTan}` (Section 1)
  - `\label{0extra}`, `\label{Pade}` (Section 2)
  - `\label{Rossby}`, `\label{RossbyExtra}` (Section 2)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_07654

/-! ### Large-wavenumber comparison: Padé and quartic roots vs Taylor expansion -/

/-- At large wavenumbers ($p \to \infty$), `padeSlowFreq` grows only linearly in $p$ (matching the
$O(k)$ scaling of `betaSmhdDispersionPoly`), whereas `secondOrderSlowFreq` grows quintically. -/
theorem padeSlowFreq_large_wavenumber_linear_bound {f β A c : ℝ}
    (hf : f ≠ 0) (hβ : β ≠ 0) (hA : A ≠ 0) (hc : c ≠ 0) (p q : ℝ) :
    |padeSlowFreq f β A c p q| ≤ (c ^ 2 * |β| / f ^ 2) * |p| := by
  rw [padeSlowFreq_apply, leadingSlowFreq_apply]
  have hS_nonneg : 0 ≤ q ^ 2 + anisotropyRatio A c * p ^ 2 := by
    have := anisotropyRatio_pos (A := A) hc
    positivity
  have hm_ne : magRossbyRadius f β A c ≠ 0 := magRossbyRadius_ne_zero hf hβ hA hc
  have hden_pos : 0 < 1 + magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2) := by
    positivity
  rw [abs_div, abs_mul, abs_mul, abs_div, abs_sq, abs_of_nonneg hS_nonneg, abs_of_pos hden_pos]
  have h1 : (A ^ 2 / |β|) * |p| * (q ^ 2 + anisotropyRatio A c * p ^ 2) ≤
      (A ^ 2 / |β|) * |p| *
        ((1 + magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2)) /
          magRossbyRadius f β A c ^ 2) := by
    have hS_le : q ^ 2 + anisotropyRatio A c * p ^ 2 ≤
        (1 + magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2)) /
          magRossbyRadius f β A c ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_ne_zero hm_ne)]
      linarith
    gcongr
  have h2 : (A ^ 2 / |β|) * |p| *
      ((1 + magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2)) /
        magRossbyRadius f β A c ^ 2) /
      (1 + magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2)) =
      (c ^ 2 * |β| / f ^ 2) * |p| := by
    have hm_sq : magRossbyRadius f β A c ^ 2 = f ^ 2 * A ^ 2 / (|β| ^ 2 * c ^ 2) := by
      rw [magRossbyRadius_apply]
      calc
        (f * A / (β * c)) ^ 2 = f ^ 2 * A ^ 2 / (β ^ 2 * c ^ 2) := by ring
        _ = f ^ 2 * A ^ 2 / (|β| ^ 2 * c ^ 2) := by rw [← sq_abs β]
    rw [hm_sq]
    field_simp
  linarith [div_le_div_of_nonneg_right h1 (le_of_lt hden_pos)]

/-- Global $O(k)$ large-wavenumber bound on all real roots of the $\beta$-plane SMHD dispersion
polynomial `betaSmhdDispersionPoly`: every root satisfies
$|\omega| \le C (\|(p, q)\| + 1)$. -/
theorem betaSmhdDispersionPoly_large_wavenumber_root_linear_bound (f β A c : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q ω : ℝ,
      betaSmhdDispersionPoly f β A c p q ω = 0 →
        |ω| ≤ C * (‖(p, q)‖ + 1) := by
  let C₁ : ℝ := f ^ 2 + 2 * c ^ 2 + 2 * A ^ 2
  let C₂ : ℝ := c ^ 2 * |β|
  let C₃ : ℝ := A ^ 2 * (2 * c ^ 2 + A ^ 2)
  let C : ℝ := 1 + C₁ + C₂ + C₃
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp only [C₃]; positivity
  have hC_ge : 1 ≤ C := by dsimp only [C]; linarith
  refine ⟨C, by linarith, fun p q ω hω ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  let K : ℝ := ‖(p, q)‖ + 1
  have hK_ge : 1 ≤ K := by dsimp only [K]; linarith [norm_nonneg (p, q)]
  have hK_pos : 0 < K := by linarith
  have hp_le : |p| ≤ K := le_trans (norm_fst_le (p, q)) (by dsimp only [K]; linarith)
  have hq_le : |q| ≤ K := le_trans (norm_snd_le (p, q)) (by dsimp only [K]; linarith)
  have hp2 : p ^ 2 ≤ K ^ 2 := by
    calc
      p ^ 2 = |p| ^ 2 := (sq_abs p).symm
      _ ≤ K ^ 2 := pow_le_pow_left₀ (abs_nonneg p) hp_le 2
  have hq2 : q ^ 2 ≤ K ^ 2 := by
    calc
      q ^ 2 = |q| ^ 2 := (sq_abs q).symm
      _ ≤ K ^ 2 := pow_le_pow_left₀ (abs_nonneg q) hq_le 2
  have hK2_ge : 1 ≤ K ^ 2 := by nlinarith
  have hx_pos : 0 < |ω| := lt_trans (mul_pos (by linarith) hK_pos) hlt
  have hKx : K < |ω| := by nlinarith
  let B : ℝ := f ^ 2 + c ^ 2 * (p ^ 2 + q ^ 2) + 2 * A ^ 2 * p ^ 2
  let L : ℝ := c ^ 2 * β * p
  let D : ℝ := A ^ 2 * p ^ 2 * (c ^ 2 * (p ^ 2 + q ^ 2) + A ^ 2 * p ^ 2)
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hD_nn : 0 ≤ D := by dsimp only [D]; positivity
  have hB : B ≤ C₁ * K ^ 2 := by
    dsimp only [B, C₁]
    nlinarith [sq_nonneg f, sq_nonneg c, sq_nonneg A]
  have hL : |L| ≤ C₂ * K ^ 3 := by
    dsimp only [L, C₂]
    rw [abs_mul, abs_mul, abs_sq]
    calc
      c ^ 2 * |β| * |p| ≤ c ^ 2 * |β| * K := by gcongr
      _ = c ^ 2 * |β| * K * 1 := (mul_one _).symm
      _ ≤ c ^ 2 * |β| * K * K ^ 2 := by gcongr
      _ = c ^ 2 * |β| * K ^ 3 := by ring
  have hD : D ≤ C₃ * K ^ 4 := by
    dsimp only [D, C₃]
    have h1 : c ^ 2 * (p ^ 2 + q ^ 2) + A ^ 2 * p ^ 2 ≤ (2 * c ^ 2 + A ^ 2) * K ^ 2 := by
      nlinarith [sq_nonneg c, sq_nonneg A]
    have h2 : A ^ 2 * p ^ 2 ≤ A ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_left hp2 (sq_nonneg A)
    calc
      A ^ 2 * p ^ 2 * (c ^ 2 * (p ^ 2 + q ^ 2) + A ^ 2 * p ^ 2)
        ≤ (A ^ 2 * K ^ 2) * ((2 * c ^ 2 + A ^ 2) * K ^ 2) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = A ^ 2 * (2 * c ^ 2 + A ^ 2) * K ^ 4 := by ring
  rw [betaSmhdDispersionPoly_def] at hω
  have hω4 : ω ^ 4 = ω ^ 2 * B + ω * L - D := by dsimp only [B, L, D]; linarith
  have htri : |ω| ^ 4 ≤ B * |ω| ^ 2 + |L| * |ω| + D := by
    calc
      |ω| ^ 4 = |ω ^ 4| := (abs_pow ω 4).symm
      _ = |ω ^ 2 * B + ω * L - D| := by rw [hω4]
      _ ≤ |ω ^ 2 * B + ω * L| + |D| := abs_sub _ _
      _ ≤ |ω ^ 2 * B| + |ω * L| + |D| := by linarith [abs_add_le (ω ^ 2 * B) (ω * L)]
      _ = B * |ω| ^ 2 + |L| * |ω| + D := by
          rw [abs_mul, abs_mul, abs_pow ω 2, abs_of_nonneg hB_nn, abs_of_nonneg hD_nn]
          ring
  have ht1 : C₁ * K ^ 2 * |ω| ^ 2 ≤ C₁ * K * |ω| ^ 3 := by
    have hK_le : K ^ 2 ≤ K * |ω| := by nlinarith
    calc
      C₁ * K ^ 2 * |ω| ^ 2 = C₁ * (K ^ 2 * |ω| ^ 2) := by ring
      _ ≤ C₁ * ((K * |ω|) * |ω| ^ 2) := by gcongr
      _ = C₁ * K * |ω| ^ 3 := by ring
  have ht2 : C₂ * K ^ 3 * |ω| ≤ C₂ * K * |ω| ^ 3 := by
    have hK_le : K ^ 2 ≤ |ω| ^ 2 := pow_le_pow_left₀ hK_pos.le hKx.le 2
    calc
      C₂ * K ^ 3 * |ω| = C₂ * K * (K ^ 2 * |ω|) := by ring
      _ ≤ C₂ * K * (|ω| ^ 2 * |ω|) := by gcongr
      _ = C₂ * K * |ω| ^ 3 := by ring
  have ht3 : C₃ * K ^ 4 ≤ C₃ * K * |ω| ^ 3 := by
    have hK_le : K ^ 3 ≤ |ω| ^ 3 := pow_le_pow_left₀ hK_pos.le hKx.le 3
    calc
      C₃ * K ^ 4 = C₃ * K * K ^ 3 := by ring
      _ ≤ C₃ * K * |ω| ^ 3 := by gcongr
  have hbound : |ω| ^ 4 ≤ (C₁ + C₂ + C₃) * K * |ω| ^ 3 := by
    have h1 : B * |ω| ^ 2 ≤ C₁ * K ^ 2 * |ω| ^ 2 := by gcongr
    have h2 : |L| * |ω| ≤ C₂ * K ^ 3 * |ω| := by gcongr
    linarith
  have hstrict : (C₁ + C₂ + C₃) * K * |ω| ^ 3 < |ω| ^ 4 := by
    have hCK : (C₁ + C₂ + C₃) * K < |ω| := by
      have hle : (C₁ + C₂ + C₃) * K ≤ C * K := by
        refine mul_le_mul_of_nonneg_right ?_ hK_pos.le
        dsimp only [C]; linarith
      exact lt_of_le_of_lt hle hlt
    calc
      (C₁ + C₂ + C₃) * K * |ω| ^ 3 < |ω| * |ω| ^ 3 :=
        mul_lt_mul_of_pos_right hCK (pow_pos hx_pos 3)
      _ = |ω| ^ 4 := by ring
  exact lt_irrefl _ (lt_of_le_of_lt hbound hstrict)

/-- Along the diagonal $p = q$, the second-order Taylor expansion `secondOrderSlowFreq` grows
quintically ($\sim p^5$) as $p \to \infty$, in contrast to the $O(k)$ growth of both
`padeSlowFreq` and exact roots of `betaSmhdDispersionPoly`. -/
theorem secondOrderSlowFreq_large_wavenumber_quintic_lower_bound {f β A c : ℝ}
    (hf : f ≠ 0) (hβ : β ≠ 0) (hA : A ≠ 0) (hc : c ≠ 0) :
    ∃ C K₀ : ℝ, 0 < C ∧ 0 < K₀ ∧ ∀ p : ℝ, K₀ ≤ p →
      C * p ^ 5 ≤ |secondOrderSlowFreq f β A c p p| := by
  obtain ⟨m, hm_eq⟩ : ∃ m : ℝ, m = magRossbyRadius f β A c := ⟨_, rfl⟩
  obtain ⟨α, hα_eq⟩ : ∃ α : ℝ, α = anisotropyRatio A c := ⟨_, rfl⟩
  have hm_ne : m ≠ 0 := by rw [hm_eq]; exact magRossbyRadius_ne_zero hf hβ hA hc
  have hm2_pos : 0 < m ^ 2 := sq_pos_of_ne_zero hm_ne
  have hα_pos : 0 < α := by rw [hα_eq]; exact anisotropyRatio_pos hc
  have h1α_pos : 0 < 1 + α := by positivity
  let C : ℝ := (A ^ 2 / |β|) * m ^ 2 * (1 + α) ^ 2 / 2
  let K₀ : ℝ := Real.sqrt (2 / (m ^ 2 * (1 + α))) + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hK₀_pos : 0 < K₀ := by dsimp only [K₀]; positivity
  refine ⟨C, K₀, hC_pos, hK₀_pos, fun p hp ↦ ?_⟩
  have hp_pos : 0 < p := lt_of_lt_of_le hK₀_pos hp
  have hsqrt_le : Real.sqrt (2 / (m ^ 2 * (1 + α))) ≤ p := by
    dsimp only [K₀] at hp; linarith
  have hp2_ge : 2 / (m ^ 2 * (1 + α)) ≤ p ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hm_ge : 2 ≤ m ^ 2 * (1 + α) * p ^ 2 := by
    have h1 := (div_le_iff₀ (by positivity : 0 < m ^ 2 * (1 + α))).1 hp2_ge
    linarith
  have hsub_ge : m ^ 2 * ((1 + α) * p ^ 2) / 2 ≤ |1 - m ^ 2 * ((1 + α) * p ^ 2)| := by
    have hneg : 1 - m ^ 2 * ((1 + α) * p ^ 2) ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    linarith
  rw [secondOrderSlowFreq_apply, leadingSlowFreq_apply, ← hm_eq, ← hα_eq]
  have hdiag : p ^ 2 + α * p ^ 2 = (1 + α) * p ^ 2 := by ring
  rw [hdiag, abs_mul, abs_mul, abs_mul, abs_div, abs_sq,
    abs_of_pos hp_pos, abs_of_pos (by positivity : 0 < (1 + α) * p ^ 2)]
  calc
    C * p ^ 5 = ((A ^ 2 / |β|) * p * ((1 + α) * p ^ 2)) * (m ^ 2 * ((1 + α) * p ^ 2) / 2) := by
      dsimp only [C]; ring
    _ ≤ ((A ^ 2 / |β|) * p * ((1 + α) * p ^ 2)) * |1 - m ^ 2 * ((1 + α) * p ^ 2)| := by
      gcongr

/-- Sign reversal of `secondOrderSlowFreq` (`adiabatic3.tex:248`): once
$\mathsf{m}^2 (q^2 + \alpha p^2) > 1$ (with $p \neq 0$), `secondOrderSlowFreq` has the sign
strictly opposite to both `leadingSlowFreq` and `padeSlowFreq`. -/
theorem secondOrderSlowFreq_sign_reversal {f β A c p q : ℝ}
    (hβ : β ≠ 0) (hA : A ≠ 0) (hc : c ≠ 0) (hp : p ≠ 0)
    (hlarge : 1 < magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2)) :
    secondOrderSlowFreq f β A c p q * padeSlowFreq f β A c p q < 0 := by
  have hα_pos : 0 < anisotropyRatio A c := anisotropyRatio_pos hc
  have hS_pos : 0 < q ^ 2 + anisotropyRatio A c * p ^ 2 := by positivity
  have hlead_ne : leadingSlowFreq β A c p q ≠ 0 := by
    rw [leadingSlowFreq_apply]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero 2 hA) hβ) hp) hS_pos.ne'
  have hlead_sq_pos : 0 < leadingSlowFreq β A c p q ^ 2 := sq_pos_of_ne_zero hlead_ne
  have hden_pos : 0 < 1 + magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2) := by
    positivity
  have hneg : 1 - magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2) < 0 := by
    linarith
  rw [secondOrderSlowFreq_apply, padeSlowFreq_apply]
  have hid : (leadingSlowFreq β A c p q *
        (1 - magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2))) *
      (leadingSlowFreq β A c p q /
        (1 + magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2))) =
      leadingSlowFreq β A c p q ^ 2 *
        ((1 - magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2)) /
          (1 + magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2))) := by
    ring
  rw [hid]
  exact mul_neg_of_pos_of_neg hlead_sq_pos (div_neg_of_neg_of_pos hneg hden_pos)

/-! ### Singular leading-order invariant and rescaled regular invariant kernels -/

/-- Singular leading-order extra invariant kernel
$\varphi_0(p, q) = p^3 / (q^2 - 3 \alpha p^2)$ associated with the $O(k^3)$ dispersion relation. -/
noncomputable def singularExtraKernel (A c p q : ℝ) : ℝ :=
  p ^ 3 / (q ^ 2 - 3 * anisotropyRatio A c * p ^ 2)

@[simp]
theorem singularExtraKernel_apply (A c p q : ℝ) :
    singularExtraKernel A c p q = p ^ 3 / (q ^ 2 - 3 * anisotropyRatio A c * p ^ 2) :=
  rfl

/-- `singularExtraKernel` is conserved on three-wave resonances of `leadingSlowFreq` away from
its singular lines $q^2 = 3 \alpha p^2$. -/
theorem singularExtraKernel_threeWave {β A c : ℝ} (hβ : β ≠ 0) (hA : A ≠ 0)
    {k₁ k₂ k₃ : ℝ × ℝ}
    (hres : isThreeWaveResonant (fun k ↦ leadingSlowFreq β A c k.1 k.2) k₁ k₂ k₃)
    (hd₁ : k₁.2 ^ 2 - 3 * anisotropyRatio A c * k₁.1 ^ 2 ≠ 0)
    (hd₂ : k₂.2 ^ 2 - 3 * anisotropyRatio A c * k₂.1 ^ 2 ≠ 0)
    (hd₃ : k₃.2 ^ 2 - 3 * anisotropyRatio A c * k₃.1 ^ 2 ≠ 0) :
    singularExtraKernel A c k₁.1 k₁.2 =
      singularExtraKernel A c k₂.1 k₂.2 + singularExtraKernel A c k₃.1 k₃.2 := by
  rcases hres with ⟨hk, hω⟩
  have hp1 : k₁.1 = k₂.1 + k₃.1 := congrArg Prod.fst hk
  have hq1 : k₁.2 = k₂.2 + k₃.2 := congrArg Prod.snd hk
  have hω_poly : (k₂.1 + k₃.1) *
      ((k₂.2 + k₃.2) ^ 2 + anisotropyRatio A c * (k₂.1 + k₃.1) ^ 2) -
      k₂.1 * (k₂.2 ^ 2 + anisotropyRatio A c * k₂.1 ^ 2) -
      k₃.1 * (k₃.2 ^ 2 + anisotropyRatio A c * k₃.1 ^ 2) = 0 := by
    dsimp only at hω
    rw [leadingSlowFreq_apply, leadingSlowFreq_apply, leadingSlowFreq_apply, hp1, hq1] at hω
    have hA2β : A ^ 2 / β ≠ 0 := div_ne_zero (pow_ne_zero 2 hA) hβ
    apply mul_left_cancel₀ hA2β
    linarith
  rw [singularExtraKernel_apply, singularExtraKernel_apply, singularExtraKernel_apply, hp1, hq1]
  rw [hp1, hq1] at hd₁
  rw [div_add_div _ _ hd₂ hd₃, div_eq_div_iff hd₁ (mul_ne_zero hd₂ hd₃)]
  have hid : (k₂.1 + k₃.1) ^ 3 *
      ((k₂.2 ^ 2 - 3 * anisotropyRatio A c * k₂.1 ^ 2) *
        (k₃.2 ^ 2 - 3 * anisotropyRatio A c * k₃.1 ^ 2)) -
      (k₂.1 ^ 3 * (k₃.2 ^ 2 - 3 * anisotropyRatio A c * k₃.1 ^ 2) +
        k₃.1 ^ 3 * (k₂.2 ^ 2 - 3 * anisotropyRatio A c * k₂.1 ^ 2)) *
        ((k₂.2 + k₃.2) ^ 2 - 3 * anisotropyRatio A c * (k₂.1 + k₃.1) ^ 2) =
      -(k₂.1 * k₃.2 - k₃.1 * k₂.2) ^ 2 *
        ((k₂.1 + k₃.1) * ((k₂.2 + k₃.2) ^ 2 + anisotropyRatio A c * (k₂.1 + k₃.1) ^ 2) -
          k₂.1 * (k₂.2 ^ 2 + anisotropyRatio A c * k₂.1 ^ 2) -
          k₃.1 * (k₃.2 ^ 2 + anisotropyRatio A c * k₃.1 ^ 2)) := by
    ring
  linear_combination hid - (k₂.1 * k₃.2 - k₃.1 * k₂.2) ^ 2 * hω_poly

/-- The leading-order invariant `singularExtraKernel` is not sign-definite: it takes both
positive and negative values. -/
theorem singularExtraKernel_not_sign_definite {A c : ℝ} (hc : c ≠ 0) :
    ∃ (kPos kNeg : ℝ × ℝ),
      0 < singularExtraKernel A c kPos.1 kPos.2 ∧ singularExtraKernel A c kNeg.1 kNeg.2 < 0 := by
  have hα_pos : 0 < anisotropyRatio A c := anisotropyRatio_pos hc
  refine ⟨(1, 2 * Real.sqrt (anisotropyRatio A c)), (1, Real.sqrt (anisotropyRatio A c)), ?_, ?_⟩
  · rw [singularExtraKernel_apply]
    have hsq : (2 * Real.sqrt (anisotropyRatio A c)) ^ 2 = 4 * anisotropyRatio A c := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hα_pos)]; ring
    rw [one_pow, one_pow, mul_one, hsq]
    exact div_pos zero_lt_one (by linarith)
  · rw [singularExtraKernel_apply]
    have hsq : Real.sqrt (anisotropyRatio A c) ^ 2 = anisotropyRatio A c :=
      Real.sq_sqrt (le_of_lt hα_pos)
    rw [one_pow, one_pow, mul_one, hsq]
    exact div_neg_of_pos_of_neg zero_lt_one (by linarith)

/-- Non-integrability of `singularExtraKernel` (`\label{0extra}`, item 1): on a bounded
rectangle intersecting the singular ray $q = \sqrt{3\alpha}\, p$ ($p \in [1, 2]$,
$q \in [0, 2\sqrt{3\alpha} + 1]$), `singularExtraKernel` is not Lebesgue integrable. -/
theorem singularExtraKernel_not_integrableOn {A c : ℝ} (hc : c ≠ 0) :
    ¬ MeasureTheory.IntegrableOn (fun k : ℝ × ℝ ↦ singularExtraKernel A c k.1 k.2)
      (Set.Icc 1 2 ×ˢ Set.Icc 0 (2 * Real.sqrt (3 * anisotropyRatio A c) + 1)) := by
  intro hint
  let s : ℝ := Real.sqrt (3 * anisotropyRatio A c)
  have hα_pos : 0 < anisotropyRatio A c := anisotropyRatio_pos hc
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs_sq : s ^ 2 = 3 * anisotropyRatio A c := Real.sq_sqrt (by positivity)
  have hint_prod : MeasureTheory.Integrable (fun k : ℝ × ℝ ↦ singularExtraKernel A c k.1 k.2)
      ((MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2)).prod
        (MeasureTheory.volume.restrict (Set.Icc 0 (2 * s + 1)))) := by
    rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
    exact hint
  have hae := hint_prod.prod_right_ae
  have hex : ∃ p ∈ Set.Icc (1 : ℝ) 2, MeasureTheory.IntegrableOn
      (fun q : ℝ ↦ singularExtraKernel A c p q) (Set.Icc 0 (2 * s + 1)) := by
    by_contra hnone
    push Not at hnone
    have hnull : (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2))
        {p : ℝ | ¬ MeasureTheory.IntegrableOn (fun q : ℝ ↦ singularExtraKernel A c p q)
          (Set.Icc 0 (2 * s + 1))} = 0 :=
      MeasureTheory.ae_iff.1 hae
    rw [MeasureTheory.Measure.restrict_apply' measurableSet_Icc] at hnull
    have hinter : {p : ℝ | ¬ MeasureTheory.IntegrableOn (fun q : ℝ ↦ singularExtraKernel A c p q)
        (Set.Icc 0 (2 * s + 1))} ∩ Set.Icc (1 : ℝ) 2 = Set.Icc (1 : ℝ) 2 :=
      Set.inter_eq_right.2 (fun p hp ↦ hnone p hp)
    rw [hinter, Real.volume_Icc] at hnull
    norm_num at hnull
  obtain ⟨p, hp_mem, hp_int⟩ := hex
  have hp1 : 1 ≤ p := hp_mem.1
  have hp2 : p ≤ 2 := hp_mem.2
  have hsub : Set.Ioc (s * p) (s * p + 1) ⊆ Set.Icc 0 (2 * s + 1) := by
    intro q hq
    exact ⟨by nlinarith [hq.1], by nlinarith [hq.2]⟩
  have h_iv : IntervalIntegrable (fun q ↦ singularExtraKernel A c p q)
      MeasureTheory.volume (s * p) (s * p + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2 (hp_int.mono_set hsub)
  have h_shift : IntervalIntegrable (fun t ↦ singularExtraKernel A c p (t + s * p))
      MeasureTheory.volume 0 1 := by
    have h0 := h_iv.comp_add_right (s * p)
    rwa [sub_self, add_sub_cancel_left] at h0
  have h_ioc : MeasureTheory.IntegrableOn (fun t ↦ singularExtraKernel A c p (t + s * p))
      (Set.Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h_shift
  have h_dom : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (1 / (1 + 4 * s)) * t⁻¹)
      (Set.Ioc 0 1) := by
    refine h_ioc.mono' ((measurable_inv.const_mul (1 / (1 + 4 * s))).aestronglyMeasurable) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hden_eq : (t + s * p) ^ 2 - 3 * anisotropyRatio A c * p ^ 2 = t * (t + 2 * s * p) := by
      calc
        (t + s * p) ^ 2 - 3 * anisotropyRatio A c * p ^ 2
          = (t + s * p) ^ 2 - s ^ 2 * p ^ 2 := by rw [hs_sq]
        _ = t * (t + 2 * s * p) := by ring
    have hden_pos : 0 < t * (t + 2 * s * p) := by positivity
    have hden_le : t * (t + 2 * s * p) ≤ t * (1 + 4 * s) := by
      have : t + 2 * s * p ≤ 1 + 4 * s := by nlinarith
      exact mul_le_mul_of_nonneg_left this ht0.le
    have hp3 : (1 : ℝ) ≤ p ^ 3 := by nlinarith
    have hval_ge : (1 / (1 + 4 * s)) * t⁻¹ ≤ singularExtraKernel A c p (t + s * p) := by
      rw [singularExtraKernel_apply, hden_eq]
      calc
        (1 / (1 + 4 * s)) * t⁻¹ = 1 / (t * (1 + 4 * s)) := by
          rw [one_div, one_div, mul_inv, mul_comm]
        _ ≤ p ^ 3 / (t * (t + 2 * s * p)) :=
            div_le_div₀ (by positivity) hp3 hden_pos hden_le
    have h_lhs_nn : 0 ≤ (1 / (1 + 4 * s)) * t⁻¹ := by positivity
    rw [Real.norm_of_nonneg h_lhs_nn]
    exact hval_ge
  have h_inv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine MeasureTheory.IntegrableOn.congr_fun (h_dom.const_mul (1 + 4 * s))
      (fun t _ ↦ ?_) measurableSet_Ioc
    have hne : 1 + 4 * s ≠ 0 := by positivity
    field_simp [hne]
  rw [intervalIntegrable_inv_iff] at h_inv
  rcases h_inv with h01 | h0mem
  · norm_num at h01
  · exact h0mem ⟨by norm_num, by norm_num⟩

/-- Dimensionless Rossby extra-invariant kernel
$\Phi(P, Q) = \arctan\frac{Q + \sqrt{3}\, P}{P^2 + Q^2} -
\arctan\frac{Q - \sqrt{3}\, P}{P^2 + Q^2}$. -/
noncomputable def rossbyExtraKernel (P Q : ℝ) : ℝ :=
  Real.arctan ((Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) -
    Real.arctan ((Q - Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2))

@[simp]
theorem rossbyExtraKernel_apply (P Q : ℝ) :
    rossbyExtraKernel P Q =
      Real.arctan ((Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) -
        Real.arctan ((Q - Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) :=
  rfl

/-- Extra invariant kernel for shallow-water / hydrostatic 3D MHD on the $\beta$-plane:
$\varphi(p, q) = \arctan\frac{q + \sqrt{3\alpha}\, p}{\mathsf{m}(q^2 + \alpha p^2)} -
\arctan\frac{q - \sqrt{3\alpha}\, p}{\mathsf{m}(q^2 + \alpha p^2)}$. -/
noncomputable def mhdExtraKernel (f β A c p q : ℝ) : ℝ :=
  Real.arctan ((q + Real.sqrt (3 * anisotropyRatio A c) * p) /
      (magRossbyRadius f β A c * (q ^ 2 + anisotropyRatio A c * p ^ 2))) -
    Real.arctan ((q - Real.sqrt (3 * anisotropyRatio A c) * p) /
      (magRossbyRadius f β A c * (q ^ 2 + anisotropyRatio A c * p ^ 2)))

@[simp]
theorem mhdExtraKernel_apply (f β A c p q : ℝ) :
    mhdExtraKernel f β A c p q =
      Real.arctan ((q + Real.sqrt (3 * anisotropyRatio A c) * p) /
          (magRossbyRadius f β A c * (q ^ 2 + anisotropyRatio A c * p ^ 2))) -
        Real.arctan ((q - Real.sqrt (3 * anisotropyRatio A c) * p) /
          (magRossbyRadius f β A c * (q ^ 2 + anisotropyRatio A c * p ^ 2))) :=
  rfl

/-- Rescaling relation between `padeSlowFreq` and `rossbyFreq` under
$P = \mathsf{m}\sqrt{\alpha}\, p$ and $Q = \mathsf{m}\, q$. -/
theorem padeSlowFreq_rescale {f β A c : ℝ} (hf : f ≠ 0) (hβ : β ≠ 0)
    (hA : A ≠ 0) (hc : c ≠ 0) (p q : ℝ) :
    let m := magRossbyRadius f β A c
    let α := anisotropyRatio A c
    let P := m * Real.sqrt α * p
    let Q := m * q
    padeSlowFreq f β A c p q = (A ^ 2 / (β * m ^ 3 * Real.sqrt α)) * rossbyFreq P Q := by
  dsimp only
  have hm_ne : magRossbyRadius f β A c ≠ 0 := magRossbyRadius_ne_zero hf hβ hA hc
  have hα_pos : 0 < anisotropyRatio A c := anisotropyRatio_pos hc
  have hsqrt_ne : Real.sqrt (anisotropyRatio A c) ≠ 0 := (Real.sqrt_pos.2 hα_pos).ne'
  have hsqrt_sq : Real.sqrt (anisotropyRatio A c) ^ 2 = anisotropyRatio A c :=
    Real.sq_sqrt (le_of_lt hα_pos)
  rw [padeSlowFreq_apply, leadingSlowFreq_apply, rossbyFreq_apply]
  have hPQ : (magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c) * p) ^ 2 +
      (magRossbyRadius f β A c * q) ^ 2 =
      magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2) := by
    calc
      (magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c) * p) ^ 2 +
          (magRossbyRadius f β A c * q) ^ 2
        = magRossbyRadius f β A c ^ 2 *
            (q ^ 2 + Real.sqrt (anisotropyRatio A c) ^ 2 * p ^ 2) := by ring
      _ = magRossbyRadius f β A c ^ 2 * (q ^ 2 + anisotropyRatio A c * p ^ 2) := by
          rw [hsqrt_sq]
  rw [hPQ]
  field_simp
  rw [hsqrt_sq]
  ring

/-- Rescaling identity $\varphi(p, q) = \Phi(\mathsf{m}\sqrt{\alpha}\, p, \mathsf{m}\, q)$
connecting `mhdExtraKernel` to `rossbyExtraKernel`. -/
theorem mhdExtraKernel_eq_rossbyExtraKernel {f β A c : ℝ} (hf : f ≠ 0) (hβ : β ≠ 0)
    (hA : A ≠ 0) (hc : c ≠ 0) (p q : ℝ) :
    mhdExtraKernel f β A c p q =
      rossbyExtraKernel (magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c) * p)
        (magRossbyRadius f β A c * q) := by
  have hm_ne : magRossbyRadius f β A c ≠ 0 := magRossbyRadius_ne_zero hf hβ hA hc
  have hα_pos : 0 < anisotropyRatio A c := anisotropyRatio_pos hc
  have hsqrt_sq : Real.sqrt (anisotropyRatio A c) ^ 2 = anisotropyRatio A c :=
    Real.sq_sqrt (le_of_lt hα_pos)
  have hsqrt3 : Real.sqrt 3 * Real.sqrt (anisotropyRatio A c) =
      Real.sqrt (3 * anisotropyRatio A c) :=
    (Real.sqrt_mul (by norm_num) (anisotropyRatio A c)).symm
  rw [mhdExtraKernel_apply, rossbyExtraKernel_apply]
  have hden : (magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c) * p) ^ 2 +
      (magRossbyRadius f β A c * q) ^ 2 =
      magRossbyRadius f β A c *
        (magRossbyRadius f β A c * (q ^ 2 + anisotropyRatio A c * p ^ 2)) := by
    calc
      (magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c) * p) ^ 2 +
          (magRossbyRadius f β A c * q) ^ 2
        = magRossbyRadius f β A c *
            (magRossbyRadius f β A c *
              (q ^ 2 + Real.sqrt (anisotropyRatio A c) ^ 2 * p ^ 2)) := by ring
      _ = magRossbyRadius f β A c *
            (magRossbyRadius f β A c * (q ^ 2 + anisotropyRatio A c * p ^ 2)) := by
          rw [hsqrt_sq]
  have hnum_plus : magRossbyRadius f β A c * q +
      Real.sqrt 3 * (magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c) * p) =
      magRossbyRadius f β A c * (q + Real.sqrt (3 * anisotropyRatio A c) * p) := by
    calc
      magRossbyRadius f β A c * q +
          Real.sqrt 3 * (magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c) * p)
        = magRossbyRadius f β A c *
            (q + (Real.sqrt 3 * Real.sqrt (anisotropyRatio A c)) * p) := by ring
      _ = magRossbyRadius f β A c * (q + Real.sqrt (3 * anisotropyRatio A c) * p) := by
          rw [hsqrt3]
  have hnum_minus : magRossbyRadius f β A c * q -
      Real.sqrt 3 * (magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c) * p) =
      magRossbyRadius f β A c * (q - Real.sqrt (3 * anisotropyRatio A c) * p) := by
    calc
      magRossbyRadius f β A c * q -
          Real.sqrt 3 * (magRossbyRadius f β A c * Real.sqrt (anisotropyRatio A c) * p)
        = magRossbyRadius f β A c *
            (q - (Real.sqrt 3 * Real.sqrt (anisotropyRatio A c)) * p) := by ring
      _ = magRossbyRadius f β A c * (q - Real.sqrt (3 * anisotropyRatio A c) * p) := by
          rw [hsqrt3]
  rw [hden, hnum_plus, hnum_minus, mul_div_mul_left _ _ hm_ne, mul_div_mul_left _ _ hm_ne]

end Papers.arxiv_2607_07654
