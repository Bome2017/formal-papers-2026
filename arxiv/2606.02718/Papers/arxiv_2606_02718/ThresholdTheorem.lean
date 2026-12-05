module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul C. W. Davies, Damien A. Easson,
   "Resonant delay in a stationary quantum clock: Lifting the threshold mask", arXiv:2606.02718
   (v1), https://arxiv.org/abs/2606.02718v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02718.LowEnergyAsymptotics
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# General Low-Energy Threshold Theorem, Remarks, and Transfer-Matrix Concatenation

Model-independent threshold theory for compactly supported 1D Schrödinger potentials on `[0, L]`
(`arXiv:2606.02718v1`, Section `\ref{sec:general-threshold}`, Eq. `\eqref{eq:tauW-tauP}`,
Appendix `\ref{app:low-energy}`): Wigner--Peres relation, generic (`C₀ ≠ 0`) and exceptional
(`C₀ = 0`) threshold laws, Corollary 1, Section 3 remarks, and transfer-matrix concatenation.

## Main declarations

* `Papers.arxiv_2606_02718.wignerDelay_eq_peresClock_sub`: Wigner--Peres relation
  `τ_W(E) = τ_P(E) - L / (2 √E)` (`eq:tauW-tauP`).
* `Papers.arxiv_2606_02718.peresClock_generic_asymptotics`,
  `Papers.arxiv_2606_02718.peresClock_exceptional_asymptotics`,
  `Papers.arxiv_2606_02718.subPeresClock_generic_isBigO_sqrt`,
  `Papers.arxiv_2606_02718.tendsto_subPeresClock_generic`: Theorem 1 and Corollary 1.
* `Papers.arxiv_2606_02718.exists_compactPotential_thrLength_eq_zero`,
  `Papers.arxiv_2606_02718.peresClock_squareBarrier_asymptotics`: vanishing-`ℓ_thr` and
  square-barrier tunneling threshold asymptotics (remarks in `\ref{sec:general-threshold}`).
* `Papers.arxiv_2606_02718.isCompactPotential_concat`,
  `Papers.arxiv_2606_02718.transferMatrix_concat`: piecewise potential concatenation.

## Source correspondence

* `main.tex` (`arXiv:2606.02718v1`):
  Section `\ref{sec:general-threshold}` (including remarks at `main.tex:276–326`) and
  Appendix `\ref{app:low-energy}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_02718

open Asymptotics Complex Filter MeasureTheory Set Topology

public section

/-! ### 1. General Wigner--Peres Relation (`eq:tauW-tauP`) -/

private lemma transFactor_sqrt_ne_zero {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V)
    {E : ℝ} (hE : 0 < E) : transFactor L V (Real.sqrt E) ≠ 0 := by
  rw [transFactor_apply]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
    (ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hE)))
    (scattDenom_ne_zero hV (Real.sqrt_ne_zero'.mpr hE))

/-- General Wigner--Peres identity `τ_W(E) = τ_P(E) - L / (2 √E)` for any compactly supported
potential on `[0, L]` and `E > 0` (`eq:tauW-tauP`). -/
theorem wignerDelay_eq_peresClock_sub {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V)
    {E : ℝ} (hE : 0 < E) :
    wignerDelay L V E = peresClock L V E - L / (2 * Real.sqrt E) := by
  obtain ⟨w₁', hw₁, _⟩ := hasDerivAt_transFactor_sqrt hV hE
  have hsqrt := (Real.hasDerivAt_sqrt hE.ne').ofReal_comp
  have hprod := (hw₁.mul ((hsqrt.const_mul (-I)).mul_const (L : ℂ)).cexp).congr_of_eventuallyEq
    (Eventually.of_forall fun e ↦ transAmp_apply L V _)
  have hdiv : (w₁' * exp (-I * (Real.sqrt E : ℂ) * (L : ℂ)) +
      transFactor L V (Real.sqrt E) * (exp (-I * (Real.sqrt E : ℂ) * (L : ℂ)) *
        (-I * ((1 / (2 * Real.sqrt E) : ℝ) : ℂ) * (L : ℂ)))) /
      (transFactor L V (Real.sqrt E) * exp (-I * (Real.sqrt E : ℂ) * (L : ℂ))) =
      w₁' / transFactor L V (Real.sqrt E) - I * ((L / (2 * Real.sqrt E) : ℝ) : ℂ) := by
    rw [add_div, mul_div_mul_right _ _ (Complex.exp_ne_zero _),
      mul_div_mul_left _ _ (transFactor_sqrt_ne_zero hV hE),
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    push_cast; ring
  rw [wignerDelay_apply, phaseDeriv_apply, peresClock_apply, phaseDeriv_apply, hprod.deriv,
    hw₁.deriv, transAmp_apply, hdiv, sub_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]
  ring

/-! ### 2. Shared Asymptotic, Phase-Branch, and Clock-Derivative Helpers -/

private lemma ae_ne (b : ℝ) : ∀ᵐ t ∂volume, t ≠ b := mem_ae_iff.mpr (by simp)

private lemma isBigO_pow_le_nhds {m n : ℕ} (hmn : m ≤ n) :
    (fun k : ℝ ↦ k ^ n) =O[𝓝 (0 : ℝ)] (fun k : ℝ ↦ k ^ m) :=
  IsBigO.of_bound 1 (Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) fun k hk ↦ by
    simpa [abs_pow] using pow_le_pow_of_le_one (abs_nonneg k)
      (by simpa [dist_zero_right, Real.norm_eq_abs] using hk.le) hmn)

private lemma isBigO_ofReal_pow (l : Filter ℝ) (n : ℕ) :
    (fun k : ℝ ↦ (k : ℂ) ^ n) =O[l] (fun k : ℝ ↦ k ^ n) :=
  IsBigO.of_bound 1 (Eventually.of_forall fun _ ↦ by simp [norm_pow, Complex.norm_real])

private lemma rpow_isBigO_nhdsGT {p q : ℝ} (hpq : q ≤ p) :
    (fun E : ℝ ↦ E ^ p) =O[𝓝[>] (0 : ℝ)] (fun E : ℝ ↦ E ^ q) :=
  IsBigO.of_bound 1 (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun E hE ↦ by
    simpa [abs_of_nonneg (Real.rpow_nonneg hE.1.le _)] using
      Real.rpow_le_rpow_of_exponent_ge hE.1 hE.2.le hpq)

private lemma scattDenom_expansion {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) :
    ∃ S₂ R₄ : ℝ, (fun k : ℝ ↦ scattDenom L V k - (-(transferC L V 0 : ℂ) +
      I * ((transferA L V 0 + transferD L V 0 : ℝ) : ℂ) * (k : ℂ) +
      ((transferB L V 0 - transferC2 L V : ℝ) : ℂ) * (k : ℂ) ^ 2 +
      I * (S₂ : ℂ) * (k : ℂ) ^ 3 + (R₄ : ℂ) * (k : ℂ) ^ 4)) =O[𝓝 (0 : ℝ)] (fun k : ℝ ↦ k ^ 5) := by
  obtain ⟨A₂, A₄, hA⟩ := transferA_even_expansion hV
  obtain ⟨B₂, B₄, hB⟩ := transferB_even_expansion hV
  obtain ⟨C₄, hC⟩ := transferC_even_expansion hV; obtain ⟨D₂, D₄, hD⟩ := transferD_even_expansion hV
  refine ⟨A₂ + D₂, B₂ - C₄, ?_⟩
  have hterm {n m : ℕ} (hmn : 5 ≤ n + m) {f : ℝ → ℝ} (hf : f =O[𝓝 (0 : ℝ)] (fun k ↦ k ^ n)) :
      (fun k : ℝ ↦ (k : ℂ) ^ m * (f k : ℂ)) =O[𝓝 (0 : ℝ)] (fun k ↦ k ^ 5) :=
    ((isBigO_ofReal_pow (𝓝 0) m).mul ((Complex.ofRealCLM.isBigO_comp f (𝓝 0)).trans hf)).trans
      ((isBigO_pow_le_nhds hmn).congr_left fun k ↦ by rw [pow_add, mul_comm])
  have h1 := (hterm (m := 1) (by omega) (hA.add hD)).const_mul_left I
  have h2 := hterm (m := 2) (by omega) hB
  have h3 := (hterm (m := 0) (by omega) hC).congr_left fun _ ↦ by rw [pow_zero, one_mul]
  have h4 := (isBigO_ofReal_pow (𝓝 0) 5).const_mul_left (I * ((A₄ + D₄ : ℝ) : ℂ))
  have h5 := ((isBigO_ofReal_pow (𝓝 0) 6).const_mul_left (B₄ : ℂ)).trans
    (isBigO_pow_le_nhds (m := 5) (n := 6) (by omega))
  exact ((((h1.add h2).sub h3).add h4).add h5).congr_left fun _ ↦ by
    rw [scattDenom_apply]; push_cast; ring

private lemma inv_cubic_expansion {l : Filter ℝ} (hl : l ≤ 𝓝 (0 : ℝ)) {g : ℝ → ℂ} (a b c : ℝ)
    (hg_err : (fun k : ℝ ↦ g k - (1 - I * (a : ℂ) * (k : ℂ) - (b : ℂ) * (k : ℂ) ^ 2 -
      I * (c : ℂ) * (k : ℂ) ^ 3)) =O[l] (fun k : ℝ ↦ k ^ 4)) :
    (fun k : ℝ ↦ (g k)⁻¹ - (1 + I * (a : ℂ) * (k : ℂ) + ((b - a ^ 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 +
      I * ((c + 2 * a * b - a ^ 3 : ℝ) : ℂ) * (k : ℂ) ^ 3)) =O[l] (fun k : ℝ ↦ k ^ 4) := by
  let β := b - a ^ 2; let γ := c + 2 * a * b - a ^ 3
  let p : ℝ → ℂ := fun k ↦
    1 - I * (a : ℂ) * (k : ℂ) - (b : ℂ) * (k : ℂ) ^ 2 - I * (c : ℂ) * (k : ℂ) ^ 3
  let q : ℝ → ℂ := fun k ↦
    1 + I * (a : ℂ) * (k : ℂ) + (β : ℂ) * (k : ℂ) ^ 2 + I * (γ : ℂ) * (k : ℂ) ^ 3
  have hq_O : q =O[l] (fun _ : ℝ ↦ (1 : ℝ)) :=
    ((show Continuous q by fun_prop).continuousAt.tendsto.mono_left hl).isBigO_one ℝ
  have hg_t : Tendsto g l (𝓝 1) := by
    simpa only [zero_add] using ((hg_err.trans_tendsto (((continuous_pow 4).tendsto' 0 0
      (by norm_num)).mono_left hl)).add (((show Continuous p by fun_prop).tendsto' 0 1
      (by simp [p])).mono_left hl)).congr fun _ ↦ sub_add_cancel _ _
  have hpq : (fun k : ℝ ↦ 1 - p k * q k) =O[l] (fun k : ℝ ↦ k ^ 4) :=
    ((isBigO_ofReal_pow l 4).mul (((show Continuous (fun k : ℝ ↦
      ((b * β - a * γ - c * a : ℝ) : ℂ) + I * ((b * γ + c * β : ℝ) : ℂ) * (k : ℂ) -
        ((c * γ : ℝ) : ℂ) * (k : ℂ) ^ 2) by fun_prop).continuousAt.tendsto.mono_left hl).isBigO_one
      ℝ)).congr' (Eventually.of_forall fun _ ↦ by
        dsimp only [p, q, β, γ]; push_cast; ring_nf; rw [Complex.I_sq]; ring)
      (Eventually.of_forall fun _ ↦ mul_one _)
  have hnum : (fun k : ℝ ↦ 1 - g k * q k) =O[l] (fun k : ℝ ↦ k ^ 4) :=
    (hpq.sub (by simpa only [mul_one] using hg_err.mul hq_O)).congr_left fun _ ↦ by ring
  refine (((hg_t.inv₀ one_ne_zero).isBigO_one ℝ).mul hnum).congr'
    (Eventually.mono (hg_t.eventually_ne one_ne_zero) fun k hgk ↦ by
      dsimp only [q, β, γ]; field_simp [hgk]) (Eventually.of_forall fun _ ↦ one_mul _)

private lemma abs_arctan_sub_le_abs_cube (x : ℝ) : |Real.arctan x - x| ≤ |x| ^ 3 := by
  wlog hx : 0 ≤ x generalizing x
  · have h := this (-x) (by linarith)
    rwa [Real.arctan_neg, show -Real.arctan x - -x = -(Real.arctan x - x) by ring,
      abs_neg, abs_neg] at h
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t ↦ Real.arctan t - t)
    (C := x ^ 2) (fun t _ ↦ ((Real.hasDerivAt_arctan t).sub (hasDerivAt_id t)).hasDerivWithinAt)
    (fun t ht ↦ by
      have hpos : 0 < 1 + t ^ 2 := by positivity
      rw [show 1 / (1 + t ^ 2) - 1 = -(t ^ 2 / (1 + t ^ 2)) by field_simp [hpos.ne']; ring,
        Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      exact (div_le_self (sq_nonneg t) (by linarith [sq_nonneg t])).trans
        (pow_le_pow_left₀ ht.1 ht.2.le 2)) x ⟨hx, le_rfl⟩
  rw [abs_of_nonneg hx]; simpa [pow_succ] using hmvt

private lemma tendsto_sqrt_nhdsGT_zero : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
  (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left nhdsWithin_le_nhds

private lemma sqrt_rpow_three_halves {E : ℝ} (hE : 0 ≤ E) :
    Real.sqrt E ^ 3 = E ^ (3 / 2 : ℝ) ∧ E * Real.sqrt E = E ^ (3 / 2 : ℝ) := by
  have h1 : Real.sqrt E ^ 3 = E ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hE]; norm_num
  exact ⟨h1, by rw [← h1, pow_succ, Real.sq_sqrt hE]⟩

private lemma isBigO_id_mul_one {f g : ℝ → ℝ} (c : ℝ)
    (hf : f =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℝ))) (hg : g =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℝ))) :
    (fun e : ℝ ↦ c * (e * f e * g e)) =O[𝓝 (0 : ℝ)] (fun e ↦ e) :=
  ((((isBigO_refl (fun e : ℝ ↦ e) _).mul hf).mul hg).const_mul_left c).congr_right fun _ ↦ by
    simp only [mul_one]

private lemma isBigO_id_mul_id {f g : ℝ → ℝ} (c : ℝ)
    (hf : f =O[𝓝 (0 : ℝ)] id) (hg : g =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℝ))) :
    (fun e : ℝ ↦ c * (e * f e * g e)) =O[𝓝 (0 : ℝ)] (fun e ↦ e ^ 2) :=
  ((((isBigO_refl (fun e : ℝ ↦ e) _).mul hf).mul hg).const_mul_left c).congr_right fun _ ↦ by
    simp only [id_eq, mul_one, sq]

private lemma phaseBranch_of_transFactor_expansion {L : ℝ} {V : ℝ → ℝ}
    (hV : IsCompactPotential L V) {δ : ℝ → ℝ}
    (hbr : IsPhaseBranch (fun e : ℝ ↦ transFactor L V (Real.sqrt e)) δ (Ioi 0))
    {p : ℕ} {z₀ : ℂ} (hz₀ : z₀ ≠ 0) {ℓ β γ : ℝ}
    (hO : (fun k : ℝ ↦ transFactor L V k - z₀ * (k : ℂ) ^ p *
      (1 - 2 * I * (ℓ : ℂ) * (k : ℂ) + (β : ℂ) * (k : ℂ) ^ 2 +
        I * (γ : ℂ) * (k : ℂ) ^ 3)) =O[𝓝[≠] (0 : ℝ)] (fun k : ℝ ↦ k ^ (4 + p))) :
    ∃ m : ℤ, let δ₀ : ℝ := Complex.arg z₀ + (m : ℝ) * (2 * Real.pi)
      exp (I * (δ₀ : ℂ)) = z₀ / (‖z₀‖ : ℂ) ∧
      (fun E : ℝ ↦ δ E - (δ₀ - 2 * ℓ * Real.sqrt E)) =O[𝓝[>] (0 : ℝ)]
        (fun E ↦ E ^ (3 / 2 : ℝ)) := by
  let u : ℝ → ℂ := fun E ↦ transFactor L V (Real.sqrt E) / (z₀ * (Real.sqrt E : ℂ) ^ p)
  have hp_ne {E : ℝ} (hE : 0 < E) : (Real.sqrt E : ℂ) ^ p ≠ 0 :=
    pow_ne_zero p (ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hE))
  have hu_ne : ∀ E ∈ Ioi (0 : ℝ), u E ≠ 0 := fun _ hE ↦
    div_ne_zero (transFactor_sqrt_ne_zero hV hE) (mul_ne_zero hz₀ (hp_ne hE))
  have hu_cont : ContinuousOn u (Ioi 0) := ContinuousOn.div
    (fun _ hE ↦ (hasDerivAt_transFactor_sqrt hV hE).choose_spec.1.continuousAt.continuousWithinAt)
    (continuous_const.mul
      ((Complex.continuous_ofReal.comp Real.continuous_sqrt).pow p)).continuousOn
    fun _ hE ↦ mul_ne_zero hz₀ (hp_ne hE)
  obtain ⟨hbr_c, hbr_e⟩ := isPhaseBranch_iff.mp hbr
  have hbr_u : IsPhaseBranch (fun E : ℝ ↦ z₀ * u E) δ (Ioi 0) := isPhaseBranch_iff.mpr
    ⟨hbr_c, fun E (hE : 0 < E) ↦ by
      have hr : 0 < Real.sqrt E ^ p := pow_pos (Real.sqrt_pos.mpr hE) p
      have hzu : z₀ * u E = (((Real.sqrt E ^ p)⁻¹ : ℝ) : ℂ) * transFactor L V (Real.sqrt E) := by
        dsimp only [u]; push_cast; field_simp [hz₀, hp_ne hE]
      rw [hzu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        ofReal_mul, mul_div_mul_left _ _ (ofReal_ne_zero.mpr (inv_ne_zero hr.ne')), hbr_e E hE]⟩
  have hu_O : (fun E : ℝ ↦ u E - (1 - 2 * I * (ℓ : ℂ) * (Real.sqrt E : ℂ) +
      (β : ℂ) * (E : ℂ) + I * (γ : ℂ) * (E : ℂ) * (Real.sqrt E : ℂ)))
      =O[𝓝[>] (0 : ℝ)] (fun E : ℝ ↦ E ^ 2) :=
    ((IsBigO.of_bound ‖z₀‖⁻¹ (Eventually.of_forall fun _ ↦ by simp [mul_comm]) :
      (fun E : ℝ ↦ (z₀ * (Real.sqrt E : ℂ) ^ p)⁻¹) =O[𝓝[>] (0 : ℝ)]
        (fun E : ℝ ↦ (Real.sqrt E ^ p)⁻¹)).mul
      (hO.comp_tendsto (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_sqrt_nhdsGT_zero (eventually_nhdsWithin_of_forall fun _ hE ↦
          (Real.sqrt_pos.mpr hE).ne')))).congr'
      (Eventually.mono self_mem_nhdsWithin fun E (hE : 0 < E) ↦ by
        have hsq : (Real.sqrt E : ℂ) ^ 2 = (E : ℂ) := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt hE.le]
        dsimp only [u, Function.comp_def]
        rw [show (Real.sqrt E : ℂ) ^ 3 = (E : ℂ) * (Real.sqrt E : ℂ) by rw [pow_succ', hsq]; ring,
          hsq]; field_simp [hz₀, hp_ne hE])
      (Eventually.mono self_mem_nhdsWithin fun E (hE : 0 < E) ↦ by
        dsimp only [Function.comp_def]; rw [add_comm 4 p, pow_add, ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero p (Real.sqrt_ne_zero'.mpr hE)), one_mul,
          show Real.sqrt E ^ 4 = (Real.sqrt E ^ 2) ^ 2 by ring, Real.sq_sqrt hE.le])
  have hu_t : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [zero_add] using ((hu_O.trans_tendsto (((continuous_pow 2).tendsto' 0 0
      (by norm_num)).mono_left nhdsWithin_le_nhds)).add (((show Continuous (fun E : ℝ ↦ (1 : ℂ) -
        2 * I * (ℓ : ℂ) * (Real.sqrt E : ℂ) + (β : ℂ) * (E : ℂ) +
        I * (γ : ℂ) * (E : ℂ) * (Real.sqrt E : ℂ)) by fun_prop).tendsto' 0 1
      (by simp)).mono_left nhdsWithin_le_nhds)).congr fun _ ↦ sub_add_cancel _ _
  have hre_t := (Complex.continuous_re.continuousAt (x := (1 : ℂ))).tendsto.comp hu_t
  obtain ⟨E₁, hE₁_pos, hE₁_sub⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hre_t (isOpen_Ioi.mem_nhds zero_lt_one))
  have hE₁_re : ∀ E ∈ Ioo 0 E₁, 0 < (u E).re :=
    fun E hE ↦ hE₁_sub ⟨by simpa [abs_of_pos hE.1] using hE.2, hE.1⟩
  let r : ℝ → ℝ := fun E ↦ (u E).im / (u E).re
  let δ₁ : ℝ → ℝ := fun E ↦ Complex.arg z₀ + Real.arctan (r E)
  have hc₀ : exp (I * (Complex.arg z₀ : ℂ)) = z₀ / (‖z₀‖ : ℂ) := by
    rw [mul_comm I]; exact Complex.exp_arg_mul_I hz₀
  have hbr_loc : IsPhaseBranch (fun E : ℝ ↦ z₀ * u E) δ (Ioo 0 E₁) :=
    isPhaseBranch_iff.mpr
      ⟨hbr_c.mono fun _ h ↦ h.1, fun E hE ↦ (isPhaseBranch_iff.mp hbr_u).2 E hE.1⟩
  have hbr_δ₁ : IsPhaseBranch (fun E : ℝ ↦ z₀ * u E) δ₁ (Ioo 0 E₁) := isPhaseBranch_const_mul
    (isPhaseBranch_arctan_of_re_pos (hu_cont.mono fun _ h ↦ h.1) hE₁_re) hc₀
  have hE₀ : E₁ / 2 ∈ Ioo 0 E₁ := ⟨half_pos hE₁_pos, half_lt_self hE₁_pos⟩
  have hw_ne := mul_ne_zero hz₀ (hu_ne (E₁ / 2) hE₀.1)
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp <| show
      exp (((δ (E₁ / 2) - δ₁ (E₁ / 2) : ℝ) : ℂ) * I) = 1 by
    rw [show ((δ (E₁ / 2) - δ₁ (E₁ / 2) : ℝ) : ℂ) * I =
        I * (δ (E₁ / 2) : ℂ) - I * (δ₁ (E₁ / 2) : ℂ) by push_cast; ring, Complex.exp_sub,
      (isPhaseBranch_iff.mp hbr_loc).2 _ hE₀, (isPhaseBranch_iff.mp hbr_δ₁).2 _ hE₀,
      div_self (div_ne_zero hw_ne (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw_ne)))]
  have hm_real : δ (E₁ / 2) - δ₁ (E₁ / 2) = (m : ℝ) * (2 * Real.pi) := by
    simpa [mul_im] using congrArg Complex.im hm
  refine ⟨m, ?_, ?_⟩
  · rw [show I * ((Complex.arg z₀ + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
      I * (Complex.arg z₀ : ℂ) + (m : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hc₀]
  have hre_err : (fun E : ℝ ↦ (u E).re - 1) =O[𝓝[>] (0 : ℝ)] (fun E : ℝ ↦ E) :=
    ((((Complex.reCLM.isBigO_comp _ _).trans hu_O).trans (((isBigO_pow_le_nhds (m := 1) (n := 2)
      (by omega)).mono nhdsWithin_le_nhds).congr_right fun _ ↦ pow_one _)).add
      ((isBigO_refl (fun E : ℝ ↦ E) (𝓝[>] 0)).const_mul_left β)).congr_left fun _ ↦ by
        simp [Complex.reCLM_apply]; ring
  have him_err : (fun E : ℝ ↦ (u E).im + 2 * ℓ * Real.sqrt E) =O[𝓝[>] (0 : ℝ)]
      (fun E : ℝ ↦ E ^ (3 / 2 : ℝ)) :=
    ((((Complex.imCLM.isBigO_comp _ _).trans hu_O).trans ((rpow_isBigO_nhdsGT
      (by norm_num : (3 / 2 : ℝ) ≤ 2)).congr_left fun _ ↦ Real.rpow_two _)).add
      ((isBigO_refl (fun E : ℝ ↦ E ^ (3 / 2 : ℝ)) (𝓝[>] 0)).const_mul_left γ)).congr'
      (Eventually.mono self_mem_nhdsWithin fun E (hE : 0 < E) ↦ by
        simp only [Complex.imCLM_apply, sub_im, add_im, one_im, mul_im, mul_re, re_ofNat,
          I_re, mul_zero, im_ofNat, I_im, mul_one, sub_self, ofReal_re, zero_mul, add_zero,
          ofReal_im, zero_add, zero_sub, one_mul]
        rw [← (sqrt_rpow_three_halves hE.le).2]; ring) EventuallyEq.rfl
  have hinv_re := (hre_t.inv₀ one_ne_zero).isBigO_one ℝ
  have hsqrt_O := (isBigO_refl Real.sqrt (𝓝[>] 0)).const_mul_left (2 * ℓ)
  have ht1 : (fun E : ℝ ↦ ((u E).im + 2 * ℓ * Real.sqrt E) * ((u E).re)⁻¹)
      =O[𝓝[>] (0 : ℝ)] (fun E : ℝ ↦ E ^ (3 / 2 : ℝ)) := by simpa [mul_one] using him_err.mul hinv_re
  have ht2 : (fun E : ℝ ↦ 2 * ℓ * Real.sqrt E * ((u E).re - 1) * ((u E).re)⁻¹)
      =O[𝓝[>] (0 : ℝ)] (fun E : ℝ ↦ E ^ (3 / 2 : ℝ)) :=
    ((hsqrt_O.mul hre_err).mul hinv_re).congr' EventuallyEq.rfl
      (Eventually.mono self_mem_nhdsWithin fun _ hE ↦ by
        dsimp only; rw [mul_one, mul_comm, (sqrt_rpow_three_halves hE.le).2])
  have hfrac_err : (fun E : ℝ ↦ r E + 2 * ℓ * Real.sqrt E)
      =O[𝓝[>] (0 : ℝ)] (fun E : ℝ ↦ E ^ (3 / 2 : ℝ)) :=
    (ht1.add ht2).congr' (Eventually.mono (Ioo_mem_nhdsGT hE₁_pos) fun E hE ↦ by
      dsimp only [r]; field_simp [(hE₁_re E hE).ne']; ring) EventuallyEq.rfl
  have hr_O : r =O[𝓝[>] (0 : ℝ)] Real.sqrt :=
    ((hfrac_err.trans ((rpow_isBigO_nhdsGT (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)).congr_right
      fun E ↦ (Real.sqrt_eq_rpow E).symm)).sub hsqrt_O).congr_left fun _ ↦ by ring
  have harctan_O : (fun E : ℝ ↦ Real.arctan (r E) - r E)
      =O[𝓝[>] (0 : ℝ)] (fun E : ℝ ↦ E ^ (3 / 2 : ℝ)) :=
    (IsBigO.of_bound 1 (Eventually.of_forall fun E ↦ by
      simpa [Real.norm_eq_abs, abs_pow] using abs_arctan_sub_le_abs_cube (r E))).trans
      ((hr_O.pow 3).congr' EventuallyEq.rfl
        (Eventually.mono self_mem_nhdsWithin fun _ hE ↦ (sqrt_rpow_three_halves hE.le).1))
  refine (harctan_O.add hfrac_err).congr' (Eventually.mono (Ioo_mem_nhdsGT hE₁_pos)
    fun E hE ↦ ?_) EventuallyEq.rfl
  have hsub := hbr_loc.sub_eq_const_of_isPreconnected hbr_δ₁ (convex_Ioo 0 E₁).isPreconnected
    (fun t ht ↦ mul_ne_zero hz₀ (hu_ne t ht.1)) hE₀ hE
  rw [hm_real] at hsub; dsimp only [δ₁] at hsub; linarith

private lemma realPart_entire_hasDerivAt {F : ℂ → ℂ} (hF : Differentiable ℂ F) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (F (t : ℂ)).re) ((deriv F (r : ℂ)).re) r ∧
      Differentiable ℝ (fun t : ℝ ↦ (deriv F (t : ℂ)).re) :=
  ⟨by simpa [Function.comp_def] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r ((hF (r : ℂ)).hasDerivAt.comp_ofReal),
   fun t ↦ (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (by
     simpa using ((hF.analyticAt (t : ℂ)).deriv).differentiableAt.hasDerivAt.comp_ofReal)
     ).differentiableAt⟩

private lemma realPart_entire_bounds {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hreal : ∀ r : ℝ, (F (r : ℂ)).im = 0) {f : ℝ → ℝ} (hf : f = fun t : ℝ ↦ (F (t : ℂ)).re) :
    f =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) ∧ (fun t ↦ f t - f 0) =O[𝓝 (0 : ℝ)] id ∧
    deriv f =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) ∧
    (fun t ↦ deriv f t - (deriv F 0).re) =O[𝓝 (0 : ℝ)] id ∧
    (fun t ↦ f t - (f 0 + (deriv F 0).re * t)) =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 2) ∧
    ContinuousAt f 0 := by
  subst hf
  have hd (r : ℝ) := (realPart_entire_hasDerivAt hF r).1
  have hdeq : deriv (fun t : ℝ ↦ (F (t : ℂ)).re) = fun r : ℝ ↦ (deriv F (r : ℂ)).re :=
    funext fun r ↦ (hd r).deriv
  obtain ⟨_, _, a₂, hO⟩ := entire_real_taylor_cubic hF hreal
  have hquad : (fun t : ℝ ↦ (F (t : ℂ)).re - ((F (0 : ℝ)).re + (deriv F 0).re * t))
      =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 2) :=
    (((((Complex.reCLM.isBigO_comp _ _).trans (hO.comp_tendsto
      (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero))).trans
      (isBigO_ofReal_pow (𝓝 0) 3)).trans (isBigO_pow_le_nhds (m := 2) (n := 3) (by omega))).add
      ((isBigO_refl (fun t : ℝ ↦ t ^ 2) (𝓝 0)).const_mul_left a₂)).congr_left fun _ ↦ by
        dsimp only [Function.comp_def]; simp [Complex.reCLM_apply, ← Complex.ofReal_pow]; ring
  exact ⟨(hd 0).continuousAt.isBigO_one ℝ, (hd 0).isBigO_sub.congr_right fun _ ↦ sub_zero _,
    hdeq ▸ ((realPart_entire_hasDerivAt hF 0).2 0).continuousAt.isBigO_one ℝ,
    hdeq ▸ ((realPart_entire_hasDerivAt hF 0).2 0).isBigO_sub.congr_right fun _ ↦ sub_zero _,
    hquad, (hd 0).continuousAt⟩

private noncomputable def transferF_X (L : ℝ) (V : ℝ → ℝ) (lam : ℂ) : ℂ :=
  lam * transferEntryBC L V lam - transferEntryCC L V lam

private noncomputable def transferF_Y (L : ℝ) (V : ℝ → ℝ) (lam : ℂ) : ℂ :=
  transferEntryAC L V lam + transferEntryDC L V lam

private noncomputable def transferX (L : ℝ) (V : ℝ → ℝ) (t : ℝ) : ℝ := (transferF_X L V (t : ℂ)).re

private noncomputable def transferY (L : ℝ) (V : ℝ → ℝ) (t : ℝ) : ℝ := (transferF_Y L V (t : ℂ)).re

private lemma transferF_XY_diff {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) :
    Differentiable ℂ (transferF_X L V) ∧ Differentiable ℂ (transferF_Y L V) :=
  ⟨(differentiable_id.mul (differentiable_transferEntryBC hV)).sub
      (differentiable_transferEntryCC_pub hV),
    (differentiable_transferEntryAC hV).add (differentiable_transferEntryDC_pub hV)⟩

private lemma transferXY_bounds {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V) :
    transferX L V =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) ∧
    (fun t ↦ transferX L V t - (-transferC L V 0)) =O[𝓝 (0 : ℝ)] id ∧
    deriv (transferX L V) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) ∧
    (fun t ↦ deriv (transferX L V) t - (transferB L V 0 - transferC2 L V)) =O[𝓝 (0 : ℝ)] id ∧
    (fun t ↦ transferX L V t - (-transferC L V 0 + (transferB L V 0 - transferC2 L V) * t))
      =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 2) ∧ ContinuousAt (transferX L V) 0 ∧
    transferY L V =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) ∧
    (fun t ↦ transferY L V t - (transferA L V 0 + transferD L V 0)) =O[𝓝 (0 : ℝ)] id ∧
    deriv (transferY L V) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) ∧ ContinuousAt (transferY L V) 0 := by
  obtain ⟨hFX, hFY⟩ := transferF_XY_diff hV
  have hFX_im : ∀ r : ℝ, (transferF_X L V (r : ℂ)).im = 0 := fun r ↦ by
    simp only [transferF_X, sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
      (transferEntry_im_eq_zero hV r).2.1,
      (transferEntry_im_eq_zero hV r).2.2.1, mul_zero, sub_zero]
  have hFY_im : ∀ r : ℝ, (transferF_Y L V (r : ℂ)).im = 0 := fun r ↦ by
    simp only [transferF_Y, add_im, (transferEntry_im_eq_zero hV r).1,
      (transferEntry_im_eq_zero hV r).2.2.2, add_zero]
  have hdX0 : (deriv (transferF_X L V) 0).re = transferB L V 0 - transferC2 L V := by
    have hd : HasDerivAt (transferF_X L V) ((1 : ℂ) * transferEntryBC L V 0 +
        0 * deriv (transferEntryBC L V) 0 - deriv (transferEntryCC L V) 0) 0 :=
      ((hasDerivAt_id (0 : ℂ)).mul (differentiable_transferEntryBC hV 0).hasDerivAt).sub
        (differentiable_transferEntryCC_pub hV 0).hasDerivAt
    rw [hd.deriv]; simp [transferB_apply, transferC2_def]
  obtain ⟨hX_O, hX_sub, hdX_O, hdX_sub, hX_quad, hXc⟩ :=
    realPart_entire_bounds hFX hFX_im (f := transferX L V) rfl
  obtain ⟨hY_O, hY_sub, hdY_O, _, _, hYc⟩ :=
    realPart_entire_bounds hFY hFY_im (f := transferY L V) rfl
  have hX0 : transferX L V 0 = -transferC L V 0 := by simp [transferX, transferF_X, transferC_apply]
  have hY0 : transferY L V 0 = transferA L V 0 + transferD L V 0 := by
    simp [transferY, transferF_Y, transferA_apply, transferD_apply]
  rw [hX0] at hX_sub hX_quad; rw [hdX0] at hdX_sub hX_quad; rw [hY0] at hY_sub
  exact ⟨hX_O, hX_sub, hdX_O, hdX_sub, hX_quad, hXc, hY_O, hY_sub, hdY_O, hYc⟩

private lemma scattDenom_sqrt_eq {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V)
    {e : ℝ} (he : 0 ≤ e) :
    scattDenom L V (Real.sqrt e) =
      (transferX L V e : ℂ) + I * (Real.sqrt e : ℂ) * (transferY L V e : ℂ) := by
  have hIm := transferEntry_im_eq_zero hV e; obtain ⟨hA, hB, hC, hD⟩ := transfer_sqrt_coe_eq hV he
  have eqR : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun _ hz ↦ Complex.ext rfl (by simpa using hz)
  rw [scattDenom_apply, hA, hB, hC, hD,
    show ((Real.sqrt e : ℝ) : ℂ) ^ 2 = (e : ℂ) by rw [← Complex.ofReal_pow, Real.sq_sqrt he],
    eqR _ hIm.1, eqR _ hIm.2.1, eqR _ hIm.2.2.1, eqR _ hIm.2.2.2]
  simp [transferX, transferY, transferF_X, transferF_Y]; ring

private lemma transferX_sq_add_mul_transferY_sq_ne_zero {L : ℝ} {V : ℝ → ℝ}
    (hV : IsCompactPotential L V) {e : ℝ} (he : 0 < e) :
    transferX L V e ^ 2 + e * transferY L V e ^ 2 ≠ 0 := by
  intro h0
  have hX0 : transferX L V e = 0 := by
    nlinarith [sq_nonneg (transferX L V e), mul_nonneg he.le (sq_nonneg (transferY L V e))]
  have hY0 : transferY L V e = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (by nlinarith : e * transferY L V e ^ 2 = 0)).resolve_left he.ne')
  apply scattDenom_ne_zero hV (Real.sqrt_ne_zero'.mpr he)
  rw [scattDenom_sqrt_eq hV he.le, hX0, hY0]; simp

private lemma peresClock_eq_formula {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V)
    {e : ℝ} (he : 0 < e) :
    peresClock L V e =
      (2 * e * deriv (transferX L V) e * transferY L V e - transferX L V e * transferY L V e -
        2 * e * transferX L V e * deriv (transferY L V) e) /
        (2 * Real.sqrt e * (transferX L V e ^ 2 + e * transferY L V e ^ 2)) := by
  obtain ⟨hFX, hFY⟩ := transferF_XY_diff hV
  have hX_d := (realPart_entire_hasDerivAt hFX e).1
  have hY_d := (realPart_entire_hasDerivAt hFY e).1
  let d : ℝ → ℂ := fun t ↦ (transferX L V t : ℂ) + I * (Real.sqrt t : ℂ) * (transferY L V t : ℂ)
  have hsqrt_d := (Real.hasDerivAt_sqrt he.ne').ofReal_comp
  let d' : ℂ := ((deriv (transferX L V) e : ℝ) : ℂ) +
    (I * ((1 / (2 * Real.sqrt e) : ℝ) : ℂ) * (transferY L V e : ℂ) +
      I * (Real.sqrt e : ℂ) * ((deriv (transferY L V) e : ℝ) : ℂ))
  have hd_d : HasDerivAt d d' e := ((hX_d.congr_deriv hX_d.deriv.symm).ofReal_comp).add
    ((hsqrt_d.const_mul I).mul ((hY_d.congr_deriv hY_d.deriv.symm).ofReal_comp))
  have hd_eq : ∀ t ∈ Ioi (0 : ℝ),
      transFactor L V (Real.sqrt t) = (2 * I * (Real.sqrt t : ℂ)) / d t :=
    fun t (ht : 0 < t) ↦ by rw [transFactor_apply, scattDenom_sqrt_eq hV ht.le]
  have hd_ne : d e ≠ 0 := fun hd0 ↦
    transFactor_sqrt_ne_zero hV he (by rw [hd_eq e he, hd0, div_zero])
  have hw_d := ((hsqrt_d.const_mul (2 * I)).div hd_d hd_ne).congr_of_eventuallyEq
    (Eventually.mono (isOpen_Ioi.mem_nhds he) fun t ht ↦ hd_eq t ht)
  have hlog : ((2 * I * ((1 / (2 * Real.sqrt e) : ℝ) : ℂ) * d e -
      (2 * I * (Real.sqrt e : ℂ)) * d') / d e ^ 2) / ((2 * I * (Real.sqrt e : ℂ)) / d e) =
      ((1 / (2 * e) : ℝ) : ℂ) - d' / d e := by
    push_cast
    rw [show (e : ℂ) = (Real.sqrt e : ℂ) ^ 2 by
      rw [← Complex.ofReal_pow, Real.sq_sqrt he.le]]
    field_simp [hd_ne, ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr he)]
  have hnsq : Complex.normSq (d e) = transferX L V e ^ 2 + e * transferY L V e ^ 2 := by
    dsimp only [d]; rw [Complex.normSq_apply]; simp; nlinarith [Real.sq_sqrt he.le]
  rw [peresClock_apply, phaseDeriv_apply, hw_d.deriv, hd_eq e he, hlog, sub_im, ofReal_im,
    zero_sub, Complex.div_im, hnsq]; dsimp only [d, d']; simp
  field_simp [transferX_sq_add_mul_transferY_sq_ne_zero hV he, Real.sqrt_ne_zero'.mpr he]
  rw [Real.sq_sqrt he.le]; ring

private lemma peresClock_sub_isBigO_sqrt_aux {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V)
    {K₀ K₁ : ℝ} (hK₀ : K₀ ≠ 0) {p q : ℝ → ℝ}
    (hnum : (fun e : ℝ ↦ K₀ * (2 * e * deriv (transferX L V) e * transferY L V e -
        transferX L V e * transferY L V e - 2 * e * transferX L V e * deriv (transferY L V) e) -
        K₁ * (transferX L V e ^ 2 + e * transferY L V e ^ 2)) =O[𝓝[>] (0 : ℝ)] p)
    (hinv : (fun e : ℝ ↦ (2 * K₀ * (transferX L V e ^ 2 + e * transferY L V e ^ 2))⁻¹)
      =O[𝓝[>] (0 : ℝ)] q) (hpq : ∀ e : ℝ, 0 < e → p e * q e = e) :
    (fun E : ℝ ↦ peresClock L V E - (K₁ / (2 * K₀)) / Real.sqrt E) =O[𝓝[>] (0 : ℝ)] Real.sqrt := by
  have hsqrt : (fun e : ℝ ↦ p e * q e * (Real.sqrt e)⁻¹) =O[𝓝[>] (0 : ℝ)] Real.sqrt :=
    (isBigO_refl Real.sqrt _).congr' (Eventually.mono self_mem_nhdsWithin fun e (he : 0 < e) ↦ by
      dsimp only
      rw [hpq e he, eq_mul_inv_iff_mul_eq₀ (Real.sqrt_ne_zero'.mpr he), Real.mul_self_sqrt he.le])
      EventuallyEq.rfl
  refine (((hnum.mul hinv).mul (isBigO_refl (fun e ↦ (Real.sqrt e)⁻¹) _)).trans hsqrt).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
  rw [peresClock_eq_formula hV he]
  field_simp [hK₀, Real.sqrt_ne_zero'.mpr he, transferX_sq_add_mul_transferY_sq_ne_zero hV he]

/-! ### 3. Generic Sector (`C₀ ≠ 0`) and Corollary 1 -/

/-- Low-energy expansion of `t(k) exp(i k L)` in the generic sector `C₀ ≠ 0`
(`eq:t-generic-final-app`). -/
theorem transFactor_generic_expansion {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V)
    (hC0 : transferC L V 0 ≠ 0) :
    ∃ β γ : ℝ,
      (fun k : ℝ ↦ transFactor L V k -
        (I * ((-2 / transferC L V 0 : ℝ) : ℂ) * (k : ℂ) *
          (1 - 2 * I * (thrLength L V : ℂ) * (k : ℂ) + (β : ℂ) * (k : ℂ) ^ 2 +
            I * (γ : ℂ) * (k : ℂ) ^ 3))) =O[𝓝 (0 : ℝ)] (fun k : ℝ ↦ k ^ 5) := by
  obtain ⟨S₂, R₄, hΔ⟩ := scattDenom_expansion hV
  let C₀ := transferC L V 0; let S₀ := transferA L V 0 + transferD L V 0
  let R₂ := transferB L V 0 - transferC2 L V
  let a := S₀ / C₀; let b := R₂ / C₀; let c := S₂ / C₀
  have hC0' : (transferC L V 0 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hC0
  refine ⟨b - a ^ 2, c + 2 * a * b - a ^ 3, ?_⟩
  have hg_err : (fun k : ℝ ↦ scattDenom L V k / (-(C₀ : ℂ)) - (1 - I * (a : ℂ) * (k : ℂ) -
      (b : ℂ) * (k : ℂ) ^ 2 - I * (c : ℂ) * (k : ℂ) ^ 3)) =O[𝓝 (0 : ℝ)] (fun k : ℝ ↦ k ^ 4) :=
    ((((hΔ.trans (isBigO_pow_le_nhds (m := 4) (n := 5) (by omega))).add
      ((isBigO_ofReal_pow (𝓝 0) 4).const_mul_left (R₄ : ℂ))).const_mul_left (-(C₀ : ℂ))⁻¹
      ).congr_left fun _ ↦ by dsimp only [a, b, c, C₀, S₀, R₂]; push_cast; field_simp [hC0']; ring)
  have hk_O : (fun k : ℝ ↦ I * ((-2 / C₀ : ℝ) : ℂ) * (k : ℂ)) =O[𝓝 (0 : ℝ)] (fun k : ℝ ↦ k) :=
    IsBigO.of_bound ‖I * ((-2 / C₀ : ℝ) : ℂ)‖ (Eventually.of_forall fun _ ↦ by simp)
  refine (hk_O.mul (inv_cubic_expansion le_rfl a b c hg_err)).congr' ?_
    (Eventually.of_forall fun _ ↦ by ring)
  filter_upwards with k
  rw [show (thrLength L V : ℂ) = -(a : ℂ) / 2 by
    rw [thrLength_def]; dsimp only [a, S₀, C₀]; push_cast; ring, transFactor_apply]
  by_cases hkΔ : scattDenom L V k = 0
  · simp only [hkΔ, div_zero, zero_div, inv_zero, zero_sub]; ring
  · dsimp only [a, b, c, C₀, S₀, R₂]; push_cast; field_simp [hkΔ, hC0']; ring

/-- Phase-branch asymptotics in the generic sector `C₀ ≠ 0` (`eq:delta-generic-app`). -/
theorem phaseBranch_generic_asymptotics {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V)
    (hC0 : transferC L V 0 ≠ 0) {δ : ℝ → ℝ}
    (hbr : IsPhaseBranch (fun e : ℝ ↦ transFactor L V (Real.sqrt e)) δ (Ioi 0)) :
    ∃ δ_star : ℝ,
      exp (I * (δ_star : ℂ)) = I * ((-2 / transferC L V 0 : ℝ) : ℂ) /
          ‖((-2 / transferC L V 0 : ℝ) : ℂ)‖ ∧
      (fun E : ℝ ↦ δ E - (δ_star - 2 * thrLength L V * Real.sqrt E)) =O[𝓝[>] (0 : ℝ)]
        (fun E : ℝ ↦ E ^ (3 / 2 : ℝ)) := by
  obtain ⟨β, γ, hO⟩ := transFactor_generic_expansion hV hC0
  have hz₀ : I * ((-2 / transferC L V 0 : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (div_ne_zero (by norm_num) hC0))
  obtain ⟨m, hexp, hδ⟩ := phaseBranch_of_transFactor_expansion hV hbr hz₀ (p := 1)
    ((hO.mono nhdsWithin_le_nhds).congr_left fun _ ↦ by rw [pow_one])
  exact ⟨_, by simpa [norm_mul, Complex.norm_I, one_mul] using hexp, hδ⟩

/-- Generic-sector Peres clock threshold law `τ_P(E) = -ℓ_thr / √E + O(√E)` as `E → 0⁺`
(`eq:tauP-generic-body`, `eq:tau-generic-app`). -/
theorem peresClock_generic_asymptotics {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V)
    (hC0 : transferC L V 0 ≠ 0) :
    (fun E : ℝ ↦ peresClock L V E - (-thrLength L V / Real.sqrt E)) =O[𝓝[>] (0 : ℝ)]
      Real.sqrt := by
  obtain ⟨hX_O, hX_sub, hdX_O, _, _, hXc, hY_O, hY_sub, hdY_O, hYc⟩ := transferXY_bounds hV
  let X := transferX L V; let Y := transferY L V
  let C₀ := transferC L V 0; let S₀ := transferA L V 0 + transferD L V 0
  have hid : (fun e : ℝ ↦ e) =O[𝓝 (0 : ℝ)] (fun e : ℝ ↦ e) := isBigO_refl _ _
  have hnum : (fun e : ℝ ↦ C₀ * (2 * e * deriv X e * Y e - X e * Y e -
        2 * e * X e * deriv Y e) - S₀ * (X e ^ 2 + e * Y e ^ 2))
      =O[𝓝[>] (0 : ℝ)] (fun e ↦ e) := by
    have h1 : (fun e : ℝ ↦ 2 * C₀ * (e * deriv X e * Y e)) =O[𝓝 (0 : ℝ)] (fun e ↦ e) :=
      (((hid.mul hdX_O).mul hY_O).const_mul_left (2 * C₀)).congr_right fun _ ↦ by
        simp only [mul_one]
    have h2 : (fun e : ℝ ↦ 2 * C₀ * (e * X e * deriv Y e)) =O[𝓝 (0 : ℝ)] (fun e ↦ e) :=
      (((hid.mul hX_O).mul hdY_O).const_mul_left (2 * C₀)).congr_right fun _ ↦ by
        simp only [mul_one]
    have h3 : (fun e : ℝ ↦ S₀ * (e * Y e ^ 2)) =O[𝓝 (0 : ℝ)] (fun e ↦ e) :=
      ((hid.mul (hY_O.pow 2)).const_mul_left S₀).congr_right fun _ ↦ by
        simp only [one_pow, mul_one]
    have h4 : (fun e : ℝ ↦ X e * (C₀ * (Y e - S₀) + S₀ * (X e + C₀))) =O[𝓝 (0 : ℝ)]
        (fun e ↦ e) :=
      (hX_O.mul ((hY_sub.const_mul_left C₀).add (hX_sub.const_mul_left S₀))).congr
        (fun _ ↦ by dsimp only [X, Y, C₀, S₀]; simp only [sub_neg_eq_add])
        (fun _ ↦ by simp only [one_mul, id_eq])
    exact ((((h1.sub h2).sub h3).sub h4).mono nhdsWithin_le_nhds).congr_left fun _ ↦ by ring
  have hinv : (fun e : ℝ ↦ (2 * C₀ * (X e ^ 2 + e * Y e ^ 2))⁻¹) =O[𝓝[>] (0 : ℝ)]
      (fun _ ↦ (1 : ℝ)) := by
    have hX0 : transferX L V 0 = -C₀ := by simp [C₀, transferX, transferF_X, transferC_apply]
    have ht : Tendsto (fun e : ℝ ↦ 2 * C₀ * (X e ^ 2 + e * Y e ^ 2)) (𝓝[>] 0)
        (𝓝 (2 * C₀ * C₀ ^ 2)) := by
      simpa [hX0] using (((hXc.pow 2).add (continuousAt_id.mul (hYc.pow 2))).const_mul
        (2 * C₀)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact (ht.inv₀ (mul_ne_zero (mul_ne_zero two_ne_zero hC0) (pow_ne_zero 2 hC0))).isBigO_one ℝ
  simpa only [thrLength_def, neg_div, neg_neg] using
    peresClock_sub_isBigO_sqrt_aux hV hC0 hnum hinv fun _ _ ↦ mul_one _

/-- Generic threshold-subtracted Peres clock asymptotics (`cor:general-threshold-body`):
`τ_sub(E) = O(√E)` as `E → 0⁺`. -/
theorem subPeresClock_generic_isBigO_sqrt {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V)
    (hC0 : transferC L V 0 ≠ 0) :
    subPeresClock L V =O[𝓝[>] (0 : ℝ)] Real.sqrt :=
  (peresClock_generic_asymptotics hV hC0).congr_left fun _ ↦ by rw [subPeresClock_apply]; ring

/-- Generic threshold-subtracted Peres clock convergence (`cor:general-threshold-body`):
`τ_sub(E) → 0` as `E → 0⁺`. -/
theorem tendsto_subPeresClock_generic {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V)
    (hC0 : transferC L V 0 ≠ 0) :
    Tendsto (subPeresClock L V) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
  (subPeresClock_generic_isBigO_sqrt hV hC0).trans_tendsto tendsto_sqrt_nhdsGT_zero

/-! ### 4. Exceptional Sector (`C₀ = 0`) -/

/-- In the exceptional sector `C₀ = 0`, the Wronskian identity reduces to `A₀ D₀ = 1`
(`eq:AD-one`). -/
theorem transferA_mul_transferD_eq_one_of_transferC_eq_zero {L : ℝ} {V : ℝ → ℝ}
    (hV : IsCompactPotential L V) (hC0 : transferC L V 0 = 0) :
    transferA L V 0 * transferD L V 0 = 1 := by
  have h := transfer_det_eq_one hV 0; rwa [hC0, mul_zero, sub_zero] at h

/-- In the exceptional sector `C₀ = 0`, `A₀ + D₀ ≠ 0` (`eq:S0-nonzero`). -/
theorem transferA_add_transferD_ne_zero_of_transferC_eq_zero {L : ℝ} {V : ℝ → ℝ}
    (hV : IsCompactPotential L V) (hC0 : transferC L V 0 = 0) :
    transferA L V 0 + transferD L V 0 ≠ 0 := by
  have hAD := transferA_mul_transferD_eq_one_of_transferC_eq_zero hV hC0
  intro hsum; rw [eq_neg_of_add_eq_zero_right hsum] at hAD
  nlinarith [sq_nonneg (transferA L V 0)]

/-- In the exceptional sector `C₀ = 0`, `t₀ = 2 / (A₀ + D₀)` is nonzero. -/
theorem excZeroTrans_ne_zero_of_transferC_eq_zero {L : ℝ} {V : ℝ → ℝ}
    (hV : IsCompactPotential L V) (hC0 : transferC L V 0 = 0) :
    excZeroTrans L V ≠ 0 := by
  rw [excZeroTrans_def]
  exact div_ne_zero two_ne_zero (transferA_add_transferD_ne_zero_of_transferC_eq_zero hV hC0)

/-- Punctured-neighborhood low-energy expansion of `t(k) exp(i k L)` in the exceptional sector
`C₀ = 0` (`eq:t-exc-final-app`). -/
theorem transFactor_exceptional_expansion {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V)
    (hC0 : transferC L V 0 = 0) :
    ∃ βt γt : ℝ,
      (fun k : ℝ ↦ transFactor L V k -
        ((excZeroTrans L V : ℂ) * (1 - 2 * I * (excThrLength L V : ℂ) * (k : ℂ) +
          (βt : ℂ) * (k : ℂ) ^ 2 + I * (γt : ℂ) * (k : ℂ) ^ 3)))
        =O[𝓝[≠] (0 : ℝ)] (fun k : ℝ ↦ k ^ 4) := by
  obtain ⟨S₂, R₄, hΔ⟩ := scattDenom_expansion hV
  let S₀ := transferA L V 0 + transferD L V 0; let R₂ := transferB L V 0 - transferC2 L V
  have hS0_c : (S₀ : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (transferA_add_transferD_ne_zero_of_transferC_eq_zero hV hC0)
  have hS0' : (transferA L V 0 : ℂ) + (transferD L V 0 : ℂ) ≠ 0 := by
    dsimp only [S₀] at hS0_c; push_cast at hS0_c; exact hS0_c
  let a := R₂ / S₀; let b := -(S₂ / S₀); let c := R₄ / S₀
  refine ⟨b - a ^ 2, c + 2 * a * b - a ^ 3, ?_⟩
  let g : ℝ → ℂ := fun k ↦ scattDenom L V k / (I * (S₀ : ℂ) * (k : ℂ))
  have hg_err : (fun k : ℝ ↦ g k - (1 - I * (a : ℂ) * (k : ℂ) - (b : ℂ) * (k : ℂ) ^ 2 -
      I * (c : ℂ) * (k : ℂ) ^ 3)) =O[𝓝[≠] (0 : ℝ)] (fun k : ℝ ↦ k ^ 4) := by
    have hΔ_err := (hΔ.mono (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))).congr_left fun k ↦ show
        scattDenom L V k - (-(transferC L V 0 : ℂ) + I * (S₀ : ℂ) * (k : ℂ) +
          (R₂ : ℂ) * (k : ℂ) ^ 2 + I * (S₂ : ℂ) * (k : ℂ) ^ 3 + (R₄ : ℂ) * (k : ℂ) ^ 4) =
        scattDenom L V k - I * (S₀ : ℂ) * (k : ℂ) * (1 - I * (a : ℂ) * (k : ℂ) -
          (b : ℂ) * (k : ℂ) ^ 2 - I * (c : ℂ) * (k : ℂ) ^ 3) by
      dsimp only [a, b, c, S₀, R₂]; rw [hC0]; push_cast; field_simp [hS0']; ring_nf
      rw [Complex.I_sq]; ring
    have hinv_k : (fun k : ℝ ↦ (I * (S₀ : ℂ) * (k : ℂ))⁻¹) =O[𝓝[≠] (0 : ℝ)] (fun k ↦ k⁻¹) :=
      IsBigO.of_bound ‖S₀‖⁻¹ (Eventually.of_forall fun k ↦ by
        simp [norm_inv, Complex.norm_real, mul_comm])
    refine (hinv_k.mul hΔ_err).congr'
      (Eventually.mono self_mem_nhdsWithin fun k (hk : k ≠ 0) ↦ by
        dsimp only [g]; field_simp [hS0_c, ofReal_ne_zero.mpr hk])
      (Eventually.mono self_mem_nhdsWithin fun k (hk : k ≠ 0) ↦ by
        dsimp only; rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hk, one_mul])
  refine ((inv_cubic_expansion nhdsWithin_le_nhds a b c hg_err).const_mul_left
    (excZeroTrans L V : ℂ)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with k (hk : k ≠ 0)
  have ht0 : (excZeroTrans L V : ℂ) = 2 / (S₀ : ℂ) := by
    rw [excZeroTrans_def, Complex.ofReal_div, Complex.ofReal_ofNat]
  have hlt : (excThrLength L V : ℂ) = -(a : ℂ) / 2 := by
    rw [excThrLength_def]; dsimp only [a, R₂, S₀]; push_cast; field_simp [hS0']
  rw [transFactor_apply, ht0, hlt]
  dsimp only [g]; field_simp [hS0_c, ofReal_ne_zero.mpr hk, scattDenom_ne_zero hV hk]; ring

/-- Phase-branch asymptotics in the exceptional sector `C₀ = 0` (`eq:delta-exc-app`). -/
theorem phaseBranch_exceptional_asymptotics {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V)
    (hC0 : transferC L V 0 = 0) {δ : ℝ → ℝ}
    (hbr : IsPhaseBranch (fun e : ℝ ↦ transFactor L V (Real.sqrt e)) δ (Ioi 0)) :
    ∃ m : ℤ,
      let δ₀ : ℝ := Complex.arg (excZeroTrans L V : ℂ) + (m : ℝ) * (2 * Real.pi)
      exp (I * (δ₀ : ℂ)) = (excZeroTrans L V : ℂ) / ‖(excZeroTrans L V : ℂ)‖ ∧
      (fun E : ℝ ↦ δ E - (δ₀ - 2 * excThrLength L V * Real.sqrt E)) =O[𝓝[>] (0 : ℝ)]
        (fun E : ℝ ↦ E ^ (3 / 2 : ℝ)) := by
  obtain ⟨βt, γt, hO⟩ := transFactor_exceptional_expansion hV hC0
  have hz₀ : (excZeroTrans L V : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (excZeroTrans_ne_zero_of_transferC_eq_zero hV hC0)
  exact phaseBranch_of_transFactor_expansion hV hbr hz₀ (p := 0)
    (hO.congr_left fun _ ↦ by rw [pow_zero, mul_one])

/-- Exceptional-sector Peres clock threshold law `τ_P(E) = -ℓ̃_thr / √E + O(√E)` as `E → 0⁺`
(`eq:tauP-exceptional-body`, `eq:tau-exc-app`). -/
theorem peresClock_exceptional_asymptotics {L : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential L V)
    (hC0 : transferC L V 0 = 0) :
    (fun E : ℝ ↦ peresClock L V E - (-excThrLength L V / Real.sqrt E)) =O[𝓝[>] (0 : ℝ)]
      Real.sqrt := by
  obtain ⟨_, hX_sub, _, hdX_sub, hX_quad, _, hY_O, hY_sub, hdY_O, hYc⟩ := transferXY_bounds hV
  let X := transferX L V; let Y := transferY L V
  let S₀ := transferA L V 0 + transferD L V 0; let R₂ := transferB L V 0 - transferC2 L V
  have hS0 : S₀ ≠ 0 := transferA_add_transferD_ne_zero_of_transferC_eq_zero hV hC0
  have hY0 : Y 0 = S₀ := by simp [Y, S₀, transferY, transferF_Y, transferA_apply, transferD_apply]
  have hX_O1 : X =O[𝓝 (0 : ℝ)] id := by simpa only [hC0, neg_zero, sub_zero] using hX_sub
  have hX_q : (fun e : ℝ ↦ X e - R₂ * e) =O[𝓝 (0 : ℝ)] (fun e ↦ e ^ 2) := by
    simpa only [hC0, neg_zero, zero_add] using hX_quad
  have hid : (fun e : ℝ ↦ e) =O[𝓝 (0 : ℝ)] (fun e : ℝ ↦ e) := isBigO_refl _ _
  have hnum : (fun e : ℝ ↦ S₀ * (2 * e * deriv X e * Y e - X e * Y e -
        2 * e * X e * deriv Y e) - R₂ * (X e ^ 2 + e * Y e ^ 2))
      =O[𝓝[>] (0 : ℝ)] (fun e ↦ e ^ 2) := by
    have t1 : (fun e : ℝ ↦ 2 * S₀ * (e * (deriv X e - R₂) * Y e)) =O[𝓝 (0 : ℝ)]
        (fun e ↦ e ^ 2) :=
      (((hid.mul hdX_sub).mul hY_O).const_mul_left (2 * S₀)).congr_right fun _ ↦ by
        simp only [id_eq, mul_one, sq]
    have t2 : (fun e : ℝ ↦ S₀ * (X e - R₂ * e) * Y e) =O[𝓝 (0 : ℝ)] (fun e ↦ e ^ 2) :=
      ((hX_q.const_mul_left S₀).mul hY_O).congr_right fun _ ↦ mul_one _
    have t3 : (fun e : ℝ ↦ 2 * S₀ * (e * X e * deriv Y e)) =O[𝓝 (0 : ℝ)] (fun e ↦ e ^ 2) :=
      (((hid.mul hX_O1).mul hdY_O).const_mul_left (2 * S₀)).congr_right fun _ ↦ by
        simp only [id_eq, mul_one, sq]
    have t4 := (hX_O1.pow 2).const_mul_left R₂
    have t5 : (fun e : ℝ ↦ R₂ * (e * Y e * (Y e - S₀))) =O[𝓝 (0 : ℝ)] (fun e ↦ e ^ 2) :=
      (((hid.mul hY_O).mul hY_sub).const_mul_left R₂).congr_right fun _ ↦ by
        simp only [id_eq, mul_one, sq]
    exact (((((t1.sub t2).sub t3).sub t4).sub t5).mono nhdsWithin_le_nhds).congr_left
      fun _ ↦ by ring
  have hY_ne : ∀ᶠ e in 𝓝[>] (0 : ℝ), Y e ≠ 0 :=
    (hYc.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne (show Y 0 ≠ 0 from hY0 ▸ hS0)
  have hY2_inv : (fun e : ℝ ↦ (2 * S₀ * Y e ^ 2)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    have ht : Tendsto (fun e : ℝ ↦ 2 * S₀ * Y e ^ 2) (𝓝[>] 0) (𝓝 (2 * S₀ * S₀ ^ 2)) := by
      simpa [show transferY L V 0 = S₀ from hY0] using
        ((hYc.pow 2).const_mul (2 * S₀)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact (ht.inv₀ (mul_ne_zero (mul_ne_zero two_ne_zero hS0) (pow_ne_zero 2 hS0))).isBigO_one ℝ
  have hinv : (fun e : ℝ ↦ (2 * S₀ * (X e ^ 2 + e * Y e ^ 2))⁻¹)
      =O[𝓝[>] (0 : ℝ)] (fun e ↦ e⁻¹) := by
    have hle : (fun e : ℝ ↦ (2 * S₀ * (X e ^ 2 + e * Y e ^ 2))⁻¹)
        =O[𝓝[>] (0 : ℝ)] (fun e ↦ (2 * S₀ * (e * Y e ^ 2))⁻¹) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [self_mem_nhdsWithin, hY_ne] with e (he : 0 < e) hYe
      have hpos : 0 < e * Y e ^ 2 := mul_pos he (sq_pos_of_ne_zero hYe)
      simp only [one_mul, Real.norm_eq_abs, abs_inv, abs_mul (2 * S₀),
        abs_of_pos hpos, abs_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) hpos)]
      exact inv_anti₀ (mul_pos (abs_pos.mpr (mul_ne_zero two_ne_zero hS0)) hpos)
        (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (X e)]) (abs_nonneg _))
    exact hle.trans ((hY2_inv.mul (isBigO_refl (fun e : ℝ ↦ e⁻¹) _)).congr'
      (Eventually.of_forall fun e ↦ by simp only [mul_inv]; ring)
      (Eventually.of_forall fun _ ↦ one_mul _))
  simpa only [excThrLength_def, neg_div, neg_neg] using
    peresClock_sub_isBigO_sqrt_aux hV hS0 hnum hinv fun _ he ↦ by field_simp [he.ne']

/-! ### 5. Remarks in Section 3: Zero-Threshold-Length Locus and Square Barrier -/

private lemma isCompactPotential_constBox (c : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    IsCompactPotential a (fun x : ℝ ↦ if x ∈ Ioo 0 a then c else 0) := by
  refine isCompactPotential_iff.mpr ⟨ha, ?_, fun x hx ↦
    ite_eq_right_iff.mpr fun hmem ↦ (hx (Ioo_subset_Icc_self hmem)).elim⟩
  refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := c)).congr_fun_ae ?_
  have hae (b : ℝ) : ∀ᵐ x ∂volume, x ≠ b := mem_ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_of_ae ((hae 0).and (hae a)), ae_restrict_mem measurableSet_Icc]
    with x hxne hx
  split_ifs with h
  · rfl
  · exact (h ⟨lt_of_le_of_ne hx.1 hxne.1.symm, lt_of_le_of_ne hx.2 hxne.2⟩).elim

private lemma transfer_entries_of_constBox {a c k : ℝ} {V : ℝ → ℝ} (hV : IsCompactPotential a V)
    (hVc : ∀ x ∈ Ioo 0 a, V x = c) {ω : ℂ} (hω0 : ω ≠ 0) (hω2 : ω ^ 2 = ((k ^ 2 - c : ℝ) : ℂ)) :
    transferA a V k = (Complex.cos (ω * (a : ℂ))).re ∧
    transferB a V k = (Complex.sin (ω * (a : ℂ)) / ω).re ∧
    transferC a V k = (-ω * Complex.sin (ω * (a : ℂ))).re ∧
    transferD a V k = (Complex.cos (ω * (a : ℂ))).re := by
  have sol (c₀ c₁ : ℂ) :
      let ψ : ℝ → ℂ :=
        fun x ↦ c₀ * Complex.cos (ω * (x : ℂ)) + (c₁ / ω) * Complex.sin (ω * (x : ℂ))
      let ψ' : ℝ → ℂ :=
        fun x ↦ -c₀ * ω * Complex.sin (ω * (x : ℂ)) + c₁ * Complex.cos (ω * (x : ℂ))
      TitchmarshWeyl.IsSchrodingerSolOn V ((k : ℂ) ^ 2) ψ ψ' (Icc 0 a) := by
    intro ψ ψ'
    have harg (x : ℝ) : HasDerivAt (fun t : ℝ ↦ ω * (t : ℂ)) ω x := by
      simpa using (hasDerivAt_id x).ofReal_comp.const_mul ω
    have hcos (x : ℝ) := (Complex.hasDerivAt_cos (ω * (x : ℂ))).comp x (harg x)
    have hsin (x : ℝ) := (Complex.hasDerivAt_sin (ω * (x : ℂ))).comp x (harg x)
    have hψ_d (x : ℝ) : HasDerivAt ψ (ψ' x) x :=
      (((hcos x).const_mul c₀).add ((hsin x).const_mul (c₁ / ω))).congr_deriv
        (by dsimp [ψ']; field_simp [hω0])
    have hψ'_d (x : ℝ) : HasDerivAt ψ' (-(ω ^ 2) * ψ x) x :=
      (((hsin x).const_mul (-c₀ * ω)).add ((hcos x).const_mul c₁)).congr_deriv
        (by dsimp [ψ]; field_simp [hω0]; ring)
    have huniv : TitchmarshWeyl.IsSchrodingerSolOn (fun _ : ℝ ↦ c) ((k : ℂ) ^ 2)
        ψ ψ' Set.univ :=
      TitchmarshWeyl.IsSchrodingerSolOn.of_hasDerivAt continuous_const hψ_d fun x ↦ by
        convert hψ'_d x using 2; rw [hω2]; push_cast; ring
    refine isSchrodingerSolOn_congr_ae Set.ordConnected_Icc (huniv.mono (subset_univ _)) ?_
    have hae0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := mem_ae_iff.mpr (by simp)
    have haea : ∀ᵐ t ∂volume, t ≠ a := mem_ae_iff.mpr (by simp)
    filter_upwards [hae0, haea] with t ht0 hta ht
    exact hVc t ⟨lt_of_le_of_ne ht.1 ht0.symm, lt_of_le_of_ne ht.2 hta⟩
  have h10 := transferMatrix_endpoint_eq hV (sol 1 0)
  have h01 := transferMatrix_endpoint_eq hV (sol 0 1)
  simp only [ofReal_zero, mul_zero, Complex.cos_zero, Complex.sin_zero, zero_div, add_zero,
    mul_one, zero_mul, one_mul, zero_add, neg_zero] at h10 h01
  exact ⟨(congrArg Complex.re h10.1).symm,
    by simpa [one_div, div_eq_inv_mul, mul_comm] using (congrArg Complex.re h01.1).symm,
    by simpa using (congrArg Complex.re h10.2).symm, (congrArg Complex.re h01.2).symm⟩

/-- Within the generic sector `C₀ ≠ 0`, `ℓ_thr = 0` iff `A₀ + D₀ = 0`. -/
theorem thrLength_eq_zero_iff {L : ℝ} {V : ℝ → ℝ} (hC0 : transferC L V 0 ≠ 0) :
    thrLength L V = 0 ↔ transferA L V 0 + transferD L V 0 = 0 := by
  rw [thrLength_def, neg_div, neg_eq_zero, div_eq_zero_iff]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, hC0, or_false]

/-- When `C₀ ≠ 0` and `ℓ_thr = 0`, the `1 / √E` term vanishes so `τ_P(E) = O(√E)` as `E → 0⁺`. -/
theorem peresClock_isBigO_sqrt_of_thrLength_eq_zero {L : ℝ} {V : ℝ → ℝ}
    (hV : IsCompactPotential L V) (hC0 : transferC L V 0 ≠ 0) (hℓ : thrLength L V = 0) :
    peresClock L V =O[𝓝[>] (0 : ℝ)] Real.sqrt := by
  simpa only [hℓ, zero_div, neg_zero, sub_zero] using peresClock_generic_asymptotics hV hC0

private lemma squareWell_pi_div_two_props :
    let V := squareWellPotential ((Real.pi / 2) ^ 2) 1
    IsCompactPotential 1 V ∧ transferC 1 V 0 ≠ 0 ∧ thrLength 1 V = 0 := by
  intro V
  have hV : IsCompactPotential 1 V := by
    dsimp only [V]; rw [squareWellPotential_def]; exact isCompactPotential_constBox _ zero_le_one
  have hω0 : (((Real.pi / 2 : ℝ) : ℂ)) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hω2 : (((Real.pi / 2 : ℝ) : ℂ)) ^ 2 = ((0 ^ 2 - (-((Real.pi / 2) ^ 2)) : ℝ) : ℂ) := by
    push_cast; ring
  obtain ⟨hA, _, hC, hD⟩ := transfer_entries_of_constBox hV
    (fun x hx ↦ by simp [V, squareWellPotential_apply, hx]) hω0 hω2
  rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.ofReal_re, mul_one,
    Real.cos_pi_div_two] at hA hD
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    Complex.ofReal_re, mul_one, Real.sin_pi_div_two, mul_one] at hC
  refine ⟨hV, ?_, ?_⟩
  · rw [hC]; exact neg_ne_zero.mpr (by positivity)
  · rw [thrLength_def, hA, hD]; simp

/-- Concrete witness for the special subset `ℓ_thr = 0` inside `C₀ ≠ 0`: the square well of
width `a = 1` and depth `V₀ = (π / 2)²` (`κ a = π / 2`). -/
theorem thrLength_squareWell_pi_div_two_eq_zero :
    thrLength 1 (squareWellPotential ((Real.pi / 2) ^ 2) 1) = 0 :=
  squareWell_pi_div_two_props.2.2

/-- Existence of a generic (`C₀ ≠ 0`) compactly supported potential with `ℓ_thr = 0`, hence
`τ_P(E) = O(√E)` as `E → 0⁺`. -/
theorem exists_compactPotential_thrLength_eq_zero :
    ∃ (L : ℝ) (V : ℝ → ℝ),
      IsCompactPotential L V ∧ transferC L V 0 ≠ 0 ∧ thrLength L V = 0 ∧
        peresClock L V =O[𝓝[>] (0 : ℝ)] Real.sqrt := by
  obtain ⟨hV, hC0, hℓ⟩ := squareWell_pi_div_two_props
  exact ⟨1, _, hV, hC0, hℓ, peresClock_isBigO_sqrt_of_thrLength_eq_zero hV hC0 hℓ⟩

/-- The positive square-barrier potential `squareBarrierPotential U a` is compactly supported on
`[0, a]` for `0 ≤ a`. -/
theorem isCompactPotential_squareBarrier (U : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    IsCompactPotential a (squareBarrierPotential U a) := by
  rw [squareBarrierPotential_def]; exact isCompactPotential_constBox U ha

/-- Explicit under-barrier Cauchy-data transfer matrix `T(k)` for `squareBarrierPotential U a`
when `k² < U` and `0 ≤ a`. -/
theorem transferMatrix_squareBarrier {U a k : ℝ} (ha : 0 ≤ a) (hk : k ^ 2 < U) :
    transferMatrix a (squareBarrierPotential U a) k =
      bwbBarrierZeroMat (bwbKappaB U (k ^ 2)) a := by
  let μ := bwbKappaB U (k ^ 2)
  have hμ_def : μ = Real.sqrt (U - k ^ 2) := bwbKappaB_apply U (k ^ 2)
  have hμ_pos : 0 < μ := hμ_def ▸ Real.sqrt_pos.mpr (sub_pos.mpr hk)
  have hμ_sq : μ ^ 2 = U - k ^ 2 := by rw [hμ_def, Real.sq_sqrt (sub_nonneg.mpr hk.le)]
  have hω0 : I * (μ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hμ_pos.ne')
  have hω2 : (I * (μ : ℂ)) ^ 2 = ((k ^ 2 - U : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hμ_sq]; push_cast; ring
  obtain ⟨hA, hB, hC, hD⟩ := transfer_entries_of_constBox (isCompactPotential_squareBarrier U ha)
    (fun x hx ↦ by simp [squareBarrierPotential_apply, hx]) hω0 hω2
  have harg : I * (μ : ℂ) * (a : ℂ) = ((μ * a : ℝ) : ℂ) * I := by push_cast; ring
  have hcos : Complex.cos (I * (μ : ℂ) * (a : ℂ)) = (Real.cosh (μ * a) : ℂ) := by
    rw [harg, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  have hsin : Complex.sin (I * (μ : ℂ) * (a : ℂ)) = (Real.sinh (μ * a) : ℂ) * I := by
    rw [harg, Complex.sin_mul_I, ← Complex.ofReal_sinh]
  rw [hcos, Complex.ofReal_re] at hA hD
  rw [hsin, show (Real.sinh (μ * a) : ℂ) * I / (I * (μ : ℂ)) =
    ((μ⁻¹ * Real.sinh (μ * a) : ℝ) : ℂ) by
    push_cast; field_simp [I_ne_zero, ofReal_ne_zero.mpr hμ_pos.ne'], Complex.ofReal_re] at hB
  rw [hsin, show -(I * (μ : ℂ)) * ((Real.sinh (μ * a) : ℂ) * I) =
    ((μ * Real.sinh (μ * a) : ℝ) : ℂ) by
    rw [show -(I * (μ : ℂ)) * ((Real.sinh (μ * a) : ℂ) * I) =
      -(I ^ 2) * ((μ * Real.sinh (μ * a) : ℝ) : ℂ) by push_cast; ring, Complex.I_sq]; ring,
    Complex.ofReal_re] at hC
  dsimp only [μ] at hA hB hC hD
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [transferMatrix_apply, bwbBarrierZeroMat_apply, hA, hB, hC, hD]

/-- Zero-energy transfer matrix `T(0)` for `squareBarrierPotential U a` (`U > 0`, `a ≥ 0`). -/
theorem transferMatrix_squareBarrier_zero {U a : ℝ} (hU : 0 < U) (ha : 0 ≤ a) :
    transferMatrix a (squareBarrierPotential U a) 0 = bwbBarrierZeroMat (Real.sqrt U) a := by
  have h := transferMatrix_squareBarrier (k := 0) ha (by simpa using hU)
  rwa [bwbKappaB_apply, zero_pow two_ne_zero, sub_zero] at h

/-- For a nontrivial square barrier (`U > 0`, `a > 0`), `C₀ = √U sinh(√U a) ≠ 0`, placing it in
the generic sector. -/
theorem transferC_squareBarrier_zero_ne_zero {U a : ℝ} (hU : 0 < U) (ha : 0 < a) :
    transferC a (squareBarrierPotential U a) 0 ≠ 0 := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0)
    (transferMatrix_squareBarrier_zero hU ha.le)
  simp only [transferMatrix_apply, bwbBarrierZeroMat_apply] at h; rw [h]
  exact mul_ne_zero (Real.sqrt_pos.mpr hU).ne'
    (Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr hU) ha)).ne'

/-- Barrier threshold length `ℓ_thr = -coth(√U a) / √U` (`U > 0`, `a > 0`). -/
theorem thrLength_squareBarrier {U a : ℝ} (hU : 0 < U) (ha : 0 < a) :
    thrLength a (squareBarrierPotential U a) = -Real.coth (Real.sqrt U * a) / Real.sqrt U := by
  have entry (i j : Fin 2) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j) (transferMatrix_squareBarrier_zero hU ha.le)
  have hA := entry 0 0; have hC := entry 1 0; have hD := entry 1 1
  simp only [transferMatrix_apply, bwbBarrierZeroMat_apply] at hA hC hD
  rw [thrLength_def, hA, hC, hD, Real.coth_def]; ring

/-- Under-barrier Peres clock threshold law `τ_P(E) = coth(√U a) / (√U √E) + O(√E)` as `E → 0⁺`
(`U > 0`, `a > 0`). -/
theorem peresClock_squareBarrier_asymptotics {U a : ℝ} (hU : 0 < U) (ha : 0 < a) :
    (fun E : ℝ ↦ peresClock a (squareBarrierPotential U a) E -
      Real.coth (Real.sqrt U * a) / (Real.sqrt U * Real.sqrt E)) =O[𝓝[>] (0 : ℝ)] Real.sqrt :=
  (peresClock_generic_asymptotics (isCompactPotential_squareBarrier U ha.le)
    (transferC_squareBarrier_zero_ne_zero hU ha)).congr_left fun E ↦ by
      rw [thrLength_squareBarrier hU ha]; ring

/-! ### 6. Transfer-Matrix Concatenation for Adjoining Compactly Supported Potentials -/

/-- A potential supported outside `[0, L₁ + L₂]` agreeing a.e. with `V₁` on `(0, L₁)` and with
`V₂ (· - L₁)` on `(L₁, L₁ + L₂)` is compactly supported on `[0, L₁ + L₂]`. -/
theorem isCompactPotential_concat {L₁ L₂ : ℝ} {V₁ V₂ V : ℝ → ℝ}
    (hV₁ : IsCompactPotential L₁ V₁) (hV₂ : IsCompactPotential L₂ V₂)
    (h1 : ∀ᵐ x ∂volume, x ∈ Ioo 0 L₁ → V x = V₁ x)
    (h2 : ∀ᵐ x ∂volume, x ∈ Ioo L₁ (L₁ + L₂) → V x = V₂ (x - L₁))
    (hout : ∀ x, x ∉ Icc 0 (L₁ + L₂) → V x = 0) :
    IsCompactPotential (L₁ + L₂) V := by
  refine isCompactPotential_iff.mpr ⟨add_nonneg hV₁.nonneg hV₂.nonneg, ?_, hout⟩
  have hg : Integrable ((Iio L₁).piecewise V₁ (fun x ↦ V₂ (x - L₁))) volume :=
    Integrable.piecewise measurableSet_Iio.nullMeasurableSet
      hV₁.integrable.integrableOn (hV₂.integrable.comp_sub_right L₁).integrableOn
  refine hg.integrableOn.congr_fun_ae ?_
  have hae (b : ℝ) : ∀ᵐ x ∂volume, x ≠ b := mem_ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_of_ae (h1.and (h2.and ((hae 0).and ((hae L₁).and (hae (L₁ + L₂)))))),
    ae_restrict_mem measurableSet_Icc] with x ⟨hx1, hx2, hne0, hne1, hne2⟩ hxI
  by_cases hlt : x < L₁
  · rw [Set.piecewise_eq_of_mem _ _ _ hlt, hx1 ⟨lt_of_le_of_ne hxI.1 hne0.symm, hlt⟩]
  · rw [Set.piecewise_eq_of_notMem _ _ _ hlt,
      hx2 ⟨lt_of_le_of_ne (not_lt.mp hlt) hne1.symm, lt_of_le_of_ne hxI.2 hne2⟩]

/-- Multiplicative concatenation `T(L₁ + L₂, V, k) = T(L₂, V₂, k) * T(L₁, V₁, k)` for compactly
supported potentials joined at `x = L₁`. -/
theorem transferMatrix_concat {L₁ L₂ : ℝ} {V₁ V₂ V : ℝ → ℝ}
    (hV₁ : IsCompactPotential L₁ V₁) (hV₂ : IsCompactPotential L₂ V₂)
    (hV : IsCompactPotential (L₁ + L₂) V)
    (h1 : ∀ᵐ x ∂volume, x ∈ Ioo 0 L₁ → V x = V₁ x)
    (h2 : ∀ᵐ x ∂volume, x ∈ Ioo L₁ (L₁ + L₂) → V x = V₂ (x - L₁))
    (k : ℝ) :
    transferMatrix (L₁ + L₂) V k = transferMatrix L₂ V₂ k * transferMatrix L₁ V₁ k := by
  have step (c₀ c₁ : ℂ) :
      ((transferA (L₁ + L₂) V k : ℂ) * c₀ + (transferB (L₁ + L₂) V k : ℂ) * c₁ =
        (transferA L₂ V₂ k : ℂ) * ((transferA L₁ V₁ k : ℂ) * c₀ + (transferB L₁ V₁ k : ℂ) * c₁) +
        (transferB L₂ V₂ k : ℂ) * ((transferC L₁ V₁ k : ℂ) * c₀ + (transferD L₁ V₁ k : ℂ) * c₁)) ∧
      ((transferC (L₁ + L₂) V k : ℂ) * c₀ + (transferD (L₁ + L₂) V k : ℂ) * c₁ =
        (transferC L₂ V₂ k : ℂ) *
          ((transferA L₁ V₁ k : ℂ) * c₀ + (transferB L₁ V₁ k : ℂ) * c₁) +
        (transferD L₂ V₂ k : ℂ) *
          ((transferC L₁ V₁ k : ℂ) * c₀ + (transferD L₁ V₁ k : ℂ) * c₁)) := by
    obtain ⟨ψ, ψ', hsol, hψ0, hψ'0, _⟩ := existsUnique_isSchrodingerSol hV (k : ℂ) c₀ c₁
    have hψ_cont : Continuous ψ := hsol.continuous
    have hψ'_cont : Continuous ψ' := hsol.continuous_deriv
    have hae (b : ℝ) : ∀ᵐ t ∂volume, t ≠ b := mem_ae_iff.mpr (by simp)
    have hSol1 : TitchmarshWeyl.IsSchrodingerSolOn V₁ ((k : ℂ) ^ 2) ψ ψ' (Icc 0 L₁) := by
      refine isSchrodingerSolOn_congr_ae Set.ordConnected_Icc
        (hsol.mono (subset_univ _)) ?_
      filter_upwards [h1, hae 0, hae L₁] with t ht1 ht0 htL1 ht
      exact (ht1 ⟨lt_of_le_of_ne ht.1 ht0.symm, lt_of_le_of_ne ht.2 htL1⟩).symm
    let φ : ℝ → ℂ := fun s ↦ ψ (L₁ + s); let φ' : ℝ → ℂ := fun s ↦ ψ' (L₁ + s)
    have hSol2 : TitchmarshWeyl.IsSchrodingerSolOn V₂ ((k : ℂ) ^ 2) φ φ' (Icc 0 L₂) := by
      rw [TitchmarshWeyl.isSchrodingerSolOn_iff]
      refine ⟨(hψ'_cont.comp (continuous_const.add continuous_id)).continuousOn,
        fun s _ ↦ (((hsol.hasDerivAt (L₁ + s)).scomp s
          (by simpa using (hasDerivAt_id s).const_add L₁)).congr_deriv
            (one_smul _ _)).hasDerivWithinAt,
        fun a ha b hb hab ↦ ?_⟩
      have hV₂_c : IntervalIntegrable (fun r : ℝ ↦ (V₂ r : ℂ)) volume a b :=
        ⟨Complex.ofRealCLM.integrable_comp (hV₂.intervalIntegrable a b).1,
          Complex.ofRealCLM.integrable_comp (hV₂.intervalIntegrable a b).2⟩
      have hφ_c : Continuous φ := hψ_cont.comp (continuous_const.add continuous_id)
      refine ⟨(hV₂_c.sub intervalIntegrable_const).mul_continuousOn hφ_c.continuousOn, ?_⟩
      have hsub := hsol.deriv_sub_eq_integral_of_le (Set.mem_univ (L₁ + a))
        (Set.mem_univ (L₁ + b)) (by linarith)
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun t : ℝ ↦ ((V t : ℂ) - (k : ℂ) ^ 2) * ψ t) L₁ (a := a) (b := b)
      have hcongr : ∫ r in a..b, ((V (L₁ + r) : ℂ) - (k : ℂ) ^ 2) * ψ (L₁ + r) =
          ∫ r in a..b, ((V₂ r : ℂ) - (k : ℂ) ^ 2) * φ r := by
        refine intervalIntegral.integral_congr_ae ?_
        have h2s := (measurePreserving_add_left volume L₁).quasiMeasurePreserving.ae h2
        filter_upwards [h2s, hae L₂] with r hr2 hrL2 hr
        rw [uIoc_of_le hab] at hr
        have hr_oo : r ∈ Ioo 0 L₂ :=
          ⟨lt_of_le_of_lt ha.1 hr.1, lt_of_le_of_ne (hr.2.trans hb.2) hrL2⟩
        rw [hr2 ⟨by linarith [hr_oo.1], by linarith [hr_oo.2]⟩, add_sub_cancel_left]
      dsimp only [φ, φ'] at hsub ⊢
      rw [← hcomp, hcongr] at hsub
      exact hsub
    have hEnd := transferMatrix_endpoint_eq hV (hsol.mono (subset_univ _))
    have hEnd1 := transferMatrix_endpoint_eq hV₁ hSol1
    have hEnd2 := transferMatrix_endpoint_eq hV₂ hSol2
    dsimp only [φ, φ'] at hEnd2; rw [add_zero] at hEnd2
    rw [← hψ0, ← hψ'0, ← hEnd.1, ← hEnd.2, hEnd2.1, hEnd2.2, hEnd1.1, hEnd1.2]; exact ⟨rfl, rfl⟩
  have h10 := step 1 0; have h01 := step 0 1
  simp only [mul_one, mul_zero, add_zero, zero_add] at h10 h01
  ext i j; fin_cases i <;> fin_cases j <;>
    exact Complex.ofReal_injective (by
      simp only [transferMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta,
        Fin.isValue, Fin.mk_one, Complex.ofReal_add, Complex.ofReal_mul]
      first | exact h10.1 | exact h01.1 | exact h10.2 | exact h01.2)

end

end Papers.arxiv_2606_02718
