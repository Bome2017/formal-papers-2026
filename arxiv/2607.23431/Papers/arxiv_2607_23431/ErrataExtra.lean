module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Ho Lau, Taige Wang, "Periodic solution
   and its stability of a damped BBM equation posed on $\mathbb{T}$", arXiv:2607.23431,
   https://arxiv.org/abs/2607.23431. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23431.Errata
public import Papers.arxiv_2607_23431.GlobalAbsorbing

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Additional Counterexamples to Manuscript Statement Discrepancies (Errata 8–10)

Three additional real-carrier counterexamples on `HPerZero` documenting statement discrepancies in
Remark 3.4, Lemma 5.3 eq. (5.4), and Lemma 5.4, proved under standard Lean axioms:

* `erratum8_remark3_4_counterexample`: refutes both intermediate displayed constants in Remark 3.4
  (`BBM_new_T-2.tex:607, 612`) via a phase-locked real-valued $k = \pm 1$ forcing.
* `erratum9_lemma5_3_const2_counterexample`: refutes the explicit constant $2$ in Lemma 5.3
  eq. (5.4) (`BBM_new_T-2.tex:1188`) on a genuine small real-valued remainder mild solution.
* `erratum10_lemma5_4_counterexample`: refutes literal Lemma 5.4 (`BBM_new_T-2.tex:1192-1198`),
  which assumes only $\|I_N v\|_{Y^1_{0, T}} \le \delta'$, via a forcing vanishing on $[0, 1]$ and
  supported on $[1, \infty)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23431

open Complex Filter MeasureTheory Real Set Topology

/-! ### Shared real-valued Fourier mode helpers -/

section Helpers

private def eCosMode (ℓ : ℝ) (n : ℤ) (hn : n ≠ 0) : HPerZero ℓ :=
  HPerZero.single n hn (1 / 2 : ℂ) + HPerZero.single (-n) (neg_ne_zero.2 hn) (1 / 2 : ℂ)

private def eSinMode (ℓ : ℝ) (n : ℤ) (hn : n ≠ 0) : HPerZero ℓ :=
  HPerZero.single n hn (-Complex.I / 2) +
    HPerZero.single (-n) (neg_ne_zero.2 hn) (Complex.I / 2)

private theorem coeff_eCosMode (ℓ : ℝ) (n : ℤ) (hn : n ≠ 0) (k : ℤ) :
    (eCosMode ℓ n hn).1.coeff k = if k = n ∨ k = -n then (1 / 2 : ℂ) else 0 := by
  simp only [eCosMode, Submodule.coe_add, PeriodicSobolev.coeff_add, Pi.add_apply,
    HPerZero.coe_single, PeriodicSobolev.coeff_single, Pi.single_apply]
  split_ifs <;> first | omega | norm_num

private theorem coeff_eSinMode (ℓ : ℝ) (n : ℤ) (hn : n ≠ 0) (k : ℤ) :
    (eSinMode ℓ n hn).1.coeff k =
      if k = n then -Complex.I / 2 else if k = -n then Complex.I / 2 else 0 := by
  simp only [eSinMode, Submodule.coe_add, PeriodicSobolev.coeff_add, Pi.add_apply,
    HPerZero.coe_single, PeriodicSobolev.coeff_single, Pi.single_apply]
  split_ifs <;> first | omega | simp

private theorem eCosMode_isReal (ℓ : ℝ) (n : ℤ) (hn : n ≠ 0) : (eCosMode ℓ n hn).IsReal := by
  rw [HPerZero.isReal_iff]; intro k; rw [coeff_eCosMode, coeff_eCosMode]
  split_ifs <;> first | omega | norm_num

private theorem eSinMode_isReal (ℓ : ℝ) (n : ℤ) (hn : n ≠ 0) : (eSinMode ℓ n hn).IsReal := by
  rw [HPerZero.isReal_iff]; intro k; rw [coeff_eSinMode, coeff_eSinMode]
  split_ifs <;> first | omega | simp [Complex.conj_I]

private theorem norm_sq_eCosMode_one (ℓ : ℝ) :
    ‖eCosMode ℓ 1 one_ne_zero‖ ^ 2 = besselWeight 1 ^ ℓ / 2 := by
  rw [HPerZero.norm_eq, hPer_norm_sq_eq_tsum,
    tsum_eq_sum (s := {(1 : ℤ), -1}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [coeff_eCosMode]; simp [hk.1, hk.2],
    Finset.sum_pair (by decide : (1 : ℤ) ≠ -1)]
  simp only [coeff_eCosMode, true_or, or_true, ↓reduceIte, ← besselWeight_apply, besselWeight_neg]
  norm_num; ring

private theorem coeff_duhamelInt_eq {β γ ℓ τ t : ℝ} (g : ℝ → HPerZero ℓ)
    (hg : ContinuousOn g (Set.Icc τ t)) (hτt : τ ≤ t) (k : ℤ) :
    (duhamelInt β γ ℓ τ g t).1.coeff k =
      ∫ s in τ..t, Complex.exp (((t - s : ℝ) : ℂ) * bbmSymbol β γ k) * (g s).1.coeff k := by
  let evalk : HPerZero ℓ →L[ℂ] ℂ := (HPer.coeffCLM (ℓ := ℓ) k).comp (hPerZeroSubmodule ℓ).subtypeL
  have hevalk (x : HPerZero ℓ) : evalk x = x.1.coeff k := by simp [evalk]
  have hint : IntervalIntegrable (fun s ↦ bbmSemigroupOp β γ ℓ (t - s) (g s)) volume τ t :=
    ((((continuous_bbmSemigroupOp β γ ℓ).comp
      (continuous_const.sub continuous_id)).continuousOn).clm_apply
        hg).intervalIntegrable_of_Icc hτt
  have hmap := evalk.intervalIntegral_comp_comm hint
  rw [← hevalk, duhamelInt_def, ← hmap]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [hevalk]
  exact coeff_bbmSemigroupOp β γ ℓ (t - s) (g s) k

private theorem bbmDecayRate_zero {γ : ℝ} (hγ : 0 ≤ γ) :
    bbmDecayRate 0 γ = (4 * Real.pi ^ 2 * γ) / (1 + 4 * Real.pi ^ 2) := by
  rw [bbmDecayRate_def, zero_add]
  refine min_eq_right ?_
  rw [div_le_iff₀ (by positivity : 0 < 1 + 4 * Real.pi ^ 2)]
  nlinarith

end Helpers

/-! ### Erratum 8 (Remark 3.4 intermediate constants at `BBM_new_T-2.tex:607, 612`) -/

section Remark34Erratum

/-- Erratum 8 (Remark 3.4, `BBM_new_T-2.tex:607, 612`): both intermediate displayed bounds
$\|v(\tau)\|_{H^\ell} \le e^{-\omega \tau}\|\phi\|_{H^\ell} + \frac{1}{\sqrt{2\omega}}
\left(\int_0^\tau e^{-2\omega(\tau-s)} \|f(s)\|_{H^{\ell-2}}^2\,ds\right)^{1/2}$
and $\|v(\tau)\|_{H^\ell} \le e^{-\omega\tau}\|\phi\|_{H^\ell} + \frac{1}{\sqrt{\omega}}
\sup_{s \in [0, \tau]} \|f(s)\|_{H^{\ell-2}}$ fail at $\beta = 0, \gamma = 1/16, \phi = 0$
for the phase-locked real-valued forcing
$f(s) = \cos(\alpha s)\cos(2\pi x) + \sin(\alpha s)\sin(2\pi x)$ with
$\alpha = \frac{2\pi}{1 + 4\pi^2}$ and $\tau = 1/\omega$. -/
theorem erratum8_remark3_4_counterexample (ℓ : ℝ) :
    let β : ℝ := 0
    let γ : ℝ := 1 / 16
    let ω : ℝ := bbmDecayRate β γ
    max 0 (-β / (4 * Real.pi ^ 2)) < γ ∧ 0 < ω ∧
    ∃ (τ : ℝ) (f : ℝ → HPerZero (ℓ - 2)),
      0 < τ ∧ Continuous f ∧ (∀ s : ℝ, (f s).IsReal) ∧
      (∃ M_f > 0, (∀ s : ℝ, ‖f s‖ = M_f) ∧
        let v := linearMildSol β γ ℓ 0 f
        (1 / Real.sqrt (2 * ω)) *
            Real.sqrt (∫ s in (0 : ℝ)..τ, Real.exp (-2 * ω * (τ - s)) * ‖f s‖ ^ 2) < ‖v τ‖ ∧
        (1 / Real.sqrt ω) * M_f < ‖v τ‖) := by
  have hγ : max (0 : ℝ) (-(0 : ℝ) / (4 * Real.pi ^ 2)) < 1 / 16 := by norm_num
  set ω : ℝ := bbmDecayRate 0 (1 / 16)
  have hω_pos : 0 < ω := bbmDecayRate_pos hγ
  have hω_eq : ω = (4 * Real.pi ^ 2 * (1 / 16)) / (1 + 4 * Real.pi ^ 2) :=
    bbmDecayRate_zero (by norm_num)
  have hω_lt : ω < 1 / 16 := by
    rw [hω_eq, div_lt_iff₀ (by positivity : 0 < 1 + 4 * Real.pi ^ 2)]
    nlinarith [sq_nonneg Real.pi]
  set α : ℝ := 2 * Real.pi / (1 + 4 * Real.pi ^ 2)
  set τ : ℝ := 1 / ω
  have hτ_pos : 0 < τ := one_div_pos.2 hω_pos
  let f : ℝ → HPerZero (ℓ - 2) := fun s ↦
    Real.cos (α * s) • eCosMode (ℓ - 2) 1 one_ne_zero +
      Real.sin (α * s) • eSinMode (ℓ - 2) 1 one_ne_zero
  have hf_cont : Continuous f := by fun_prop
  have hf_real : ∀ s : ℝ, (f s).IsReal := fun s ↦
    ((eCosMode_isReal (ℓ - 2) 1 one_ne_zero).smul_real _).add
      ((eSinMode_isReal (ℓ - 2) 1 one_ne_zero).smul_real _)
  have hf_coeff : ∀ (s : ℝ) (k : ℤ), (f s).1.coeff k =
      if k = 1 then (1 / 2 : ℂ) * Complex.exp (-Complex.I * ((α * s : ℝ) : ℂ))
      else if k = -1 then (1 / 2 : ℂ) * Complex.exp (Complex.I * ((α * s : ℝ) : ℂ))
      else 0 := fun s k ↦ by
    have hsmul (r : ℝ) (u : HPerZero (ℓ - 2)) : (r • u).1.coeff k = (r : ℂ) * u.1.coeff k := rfl
    change (Real.cos (α * s) • eCosMode (ℓ - 2) 1 one_ne_zero).1.coeff k +
      (Real.sin (α * s) • eSinMode (ℓ - 2) 1 one_ne_zero).1.coeff k = _
    rw [hsmul, hsmul, coeff_eCosMode, coeff_eSinMode]
    by_cases h1 : k = 1
    · subst h1
      simp only [true_or, ↓reduceIte]
      have hexp : Complex.exp (-Complex.I * ((α * s : ℝ) : ℂ)) =
          (Real.cos (α * s) : ℂ) - (Real.sin (α * s) : ℂ) * Complex.I := by
        rw [show -Complex.I * ((α * s : ℝ) : ℂ) = ((-(α * s) : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [hexp]; ring
    · by_cases h2 : k = -1
      · subst h2
        simp only [h1, or_true, ↓reduceIte]
        have hexp : Complex.exp (Complex.I * ((α * s : ℝ) : ℂ)) =
            (Real.cos (α * s) : ℂ) + (Real.sin (α * s) : ℂ) * Complex.I := by
          rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        rw [hexp]; ring
      · simp [h1, h2]
  set M_f : ℝ := Real.sqrt (besselWeight 1 ^ (ℓ - 2) / 2)
  have hMf_pos : 0 < M_f := Real.sqrt_pos.2 (div_pos (besselWeight_rpow_pos 1 (ℓ - 2)) two_pos)
  have hf_norm : ∀ s : ℝ, ‖f s‖ = M_f := fun s ↦ by
    refine (pow_left_inj₀ (norm_nonneg _) hMf_pos.le two_ne_zero).1 ?_
    rw [Real.sq_sqrt (div_nonneg (besselWeight_rpow_nonneg 1 (ℓ - 2)) two_pos.le),
      HPerZero.norm_eq, hPer_norm_sq_eq_tsum,
      tsum_eq_sum (s := {(1 : ℤ), -1}) fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hf_coeff s k, hk.1, hk.2],
      Finset.sum_pair (by decide : (1 : ℤ) ≠ -1)]
    simp only [hf_coeff, ↓reduceIte, show (-1 : ℤ) ≠ 1 by decide, ← besselWeight_apply,
      besselWeight_neg, norm_mul]
    have hnorm1 : ‖Complex.exp (-Complex.I * ((α * s : ℝ) : ℂ))‖ = 1 := by
      rw [show -Complex.I * ((α * s : ℝ) : ℂ) = ((-(α * s) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hnorm2 : ‖Complex.exp (Complex.I * ((α * s : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    rw [hnorm1, hnorm2]; norm_num; ring
  have hsym1 : bbmSymbol 0 (1 / 16) 1 = -(ω : ℂ) - Complex.I * (α : ℂ) := by
    apply Complex.ext
    · rw [bbmSymbol_re, hω_eq, besselWeight_apply]
      simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im]
      push_cast; ring
    · rw [bbmSymbol_im, besselWeight_apply]
      simp only [α, Complex.sub_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re]
      push_cast; ring
  have hv1 : ((linearMildSol 0 (1 / 16) ℓ 0 f τ).1.coeff 1) =
      ((besselWeight 1 : ℂ)⁻¹ * (1 / 2 : ℂ) * Complex.exp (-Complex.I * ((α * τ : ℝ) : ℂ))) *
        ((((1 - Real.exp (-1)) / ω : ℝ) : ℂ)) := by
    rw [linearMildSol_def]; dsimp only
    rw [map_zero, zero_add,
      coeff_duhamelInt_eq (fun s ↦ invHelmholtzSubTwo ℓ (f s))
        ((invHelmholtzSubTwo ℓ).continuous.comp hf_cont).continuousOn hτ_pos.le 1]
    have hintegrand : (fun s : ℝ ↦
        Complex.exp (((τ - s : ℝ) : ℂ) * bbmSymbol 0 (1 / 16) 1) *
          (invHelmholtzSubTwo ℓ (f s)).1.coeff 1) =
        fun s : ℝ ↦
          ((besselWeight 1 : ℂ)⁻¹ * (1 / 2 : ℂ) * Complex.exp (-Complex.I * ((α * τ : ℝ) : ℂ))) *
            ((Real.exp (-ω * τ) * Real.exp (ω * s) : ℝ) : ℂ) := by
      funext s
      rw [coeff_invHelmholtzSubTwo, hf_coeff s 1, ite_eq_left_iff.2 (fun h ↦ (h rfl).elim), hsym1]
      have hexp : Complex.exp (((τ - s : ℝ) : ℂ) * (-(ω : ℂ) - Complex.I * (α : ℂ))) *
          Complex.exp (-Complex.I * ((α * s : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * ((α * τ : ℝ) : ℂ)) *
            ((Real.exp (-ω * τ) * Real.exp (ω * s) : ℝ) : ℂ) := by
        rw [← Complex.exp_add, Complex.ofReal_mul (Real.exp _) (Real.exp _),
          Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      linear_combination (besselWeight 1 : ℂ)⁻¹ * (1 / 2 : ℂ) * hexp
    rw [hintegrand, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      TauCeti.integral_exp_mul hω_pos.ne']
    congr 1
    have hcalc : Real.exp (-ω * τ) * ((Real.exp (ω * τ) - Real.exp (ω * 0)) / ω) =
        (1 - Real.exp (-1)) / ω := by
      rw [mul_zero, Real.exp_zero, mul_div_assoc', mul_sub, ← Real.exp_add,
        show -ω * τ + ω * τ = 0 by ring, Real.exp_zero, mul_one,
        show -ω * τ = -1 by dsimp only [τ]; field_simp [hω_pos.ne']]
    rw [hcalc]
  have hv_norm_ge : ((1 - Real.exp (-1)) / ω) * M_f ≤ ‖linearMildSol 0 (1 / 16) ℓ 0 f τ‖ := by
    have hv_real : (linearMildSol 0 (1 / 16) ℓ 0 f τ).IsReal :=
      linearMildSol_isReal hτ_pos.le HPerZero.isReal_zero hf_cont.continuousOn fun s _ ↦ hf_real s
    have hsq_ge : besselWeight 1 ^ ℓ * ‖(linearMildSol 0 (1 / 16) ℓ 0 f τ).1.coeff 1‖ ^ 2 +
        besselWeight (-1) ^ ℓ * ‖(linearMildSol 0 (1 / 16) ℓ 0 f τ).1.coeff (-1)‖ ^ 2 ≤
        ‖linearMildSol 0 (1 / 16) ℓ 0 f τ‖ ^ 2 := by
      rw [HPerZero.norm_eq]
      have hsum := sum_le_hasSum ({(1 : ℤ), -1} : Finset ℤ)
        (fun _ _ ↦ mul_nonneg (besselWeight_rpow_nonneg _ _) (sq_nonneg _))
        (hPer_hasSum_norm_sq_bessel (linearMildSol 0 (1 / 16) ℓ 0 f τ).1)
      rwa [Finset.sum_pair (by decide : (1 : ℤ) ≠ -1)] at hsum
    have hconj : ‖(linearMildSol 0 (1 / 16) ℓ 0 f τ).1.coeff (-1)‖ =
        ‖(linearMildSol 0 (1 / 16) ℓ 0 f τ).1.coeff 1‖ := by
      rw [(HPerZero.isReal_iff _).1 hv_real 1, norm_star]
    have hexp_pos : 0 < 1 - Real.exp (-1) := by
      linarith [Real.exp_lt_one_iff.2 (by norm_num : (-1 : ℝ) < 0)]
    have hnorm1 : ‖(linearMildSol 0 (1 / 16) ℓ 0 f τ).1.coeff 1‖ =
        (besselWeight 1)⁻¹ * (1 / 2) * ((1 - Real.exp (-1)) / ω) := by
      rw [hv1, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (besselWeight_nonneg 1), Real.norm_of_nonneg (by positivity),
        show -Complex.I * ((α * τ : ℝ) : ℂ) = ((-(α * τ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
      norm_num
    rw [besselWeight_neg, hconj, hnorm1] at hsq_ge
    refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt (div_nonneg (besselWeight_rpow_nonneg 1 (ℓ - 2)) two_pos.le)]
    have hbpow : besselWeight 1 ^ ℓ * ((besselWeight 1)⁻¹) ^ 2 = besselWeight 1 ^ (ℓ - 2) := by
      rw [inv_pow, ← Real.rpow_natCast (besselWeight 1) 2, Nat.cast_ofNat, ← div_eq_mul_inv,
        ← Real.rpow_sub (besselWeight_pos 1)]
    calc (((1 - Real.exp (-1)) / ω) ^ 2 * (besselWeight 1 ^ (ℓ - 2) / 2))
        = besselWeight 1 ^ ℓ *
            ((besselWeight 1)⁻¹ * (1 / 2) * ((1 - Real.exp (-1)) / ω)) ^ 2 +
          besselWeight 1 ^ ℓ *
            ((besselWeight 1)⁻¹ * (1 / 2) * ((1 - Real.exp (-1)) / ω)) ^ 2 := by
          rw [← hbpow]; ring
      _ ≤ _ := hsq_ge
  have hexp_lt_half : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  refine ⟨hγ, hω_pos, τ, f, hτ_pos, hf_cont, hf_real, M_f, hMf_pos, hf_norm, ?_, ?_⟩
  · have hint_eq : ∫ s in (0 : ℝ)..τ, Real.exp (-2 * ω * (τ - s)) * ‖f s‖ ^ 2 =
        ((1 - Real.exp (-2)) / (2 * ω)) * M_f ^ 2 := by
      have hrew : (fun s : ℝ ↦ Real.exp (-2 * ω * (τ - s)) * ‖f s‖ ^ 2) =
          fun s : ℝ ↦ (Real.exp (-2 * ω * τ) * Real.exp ((2 * ω) * s)) * M_f ^ 2 := by
        funext s; rw [hf_norm s, ← Real.exp_add]; congr 2; ring
      rw [hrew, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
        TauCeti.integral_exp_mul (by positivity : 2 * ω ≠ 0), mul_zero, Real.exp_zero,
        mul_div_assoc', mul_sub, ← Real.exp_add, show -2 * ω * τ + 2 * ω * τ = 0 by ring,
        Real.exp_zero, mul_one, show -2 * ω * τ = -2 by dsimp only [τ]; field_simp [hω_pos.ne']]
    rw [hint_eq]
    have h12 : 0 ≤ 1 - Real.exp (-2) := by
      linarith [Real.exp_le_one_iff.2 (by norm_num : (-2 : ℝ) ≤ 0)]
    have hsq_inner : Real.sqrt (((1 - Real.exp (-2)) / (2 * ω)) * M_f ^ 2) =
        (Real.sqrt (1 - Real.exp (-2)) / Real.sqrt (2 * ω)) * M_f := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div h12, Real.sqrt_sq hMf_pos.le]
    have hrhs_eq : (1 / Real.sqrt (2 * ω)) * Real.sqrt (((1 - Real.exp (-2)) / (2 * ω)) * M_f ^ 2) =
        (Real.sqrt (1 - Real.exp (-2)) / (2 * ω)) * M_f := by
      rw [hsq_inner]
      have hsq : Real.sqrt (2 * ω) * Real.sqrt (2 * ω) = 2 * ω := Real.mul_self_sqrt (by positivity)
      field_simp [hω_pos.ne', (Real.sqrt_pos.2 (mul_pos two_pos hω_pos)).ne']
      rw [sq, hsq]
    rw [hrhs_eq]
    have hstrict : Real.sqrt (1 - Real.exp (-2)) < 2 * (1 - Real.exp (-1)) := by
      have hpos1 : 0 < 1 - Real.exp (-1) := by linarith
      refine (Real.sqrt_lt' (by linarith)).2 ?_
      have he2 : Real.exp (-2) = Real.exp (-1) ^ 2 := by
        rw [sq, ← Real.exp_add]; norm_num
      rw [he2]; nlinarith [Real.exp_pos (-1)]
    have hlt_frac : (Real.sqrt (1 - Real.exp (-2)) / (2 * ω)) * M_f <
        ((1 - Real.exp (-1)) / ω) * M_f := by
      refine mul_lt_mul_of_pos_right ?_ hMf_pos
      rw [div_lt_div_iff₀ (by positivity) hω_pos]; nlinarith
    exact hlt_frac.trans_le hv_norm_ge
  · have hsqrt_lt : Real.sqrt ω < 1 - Real.exp (-1) := by
      have h1 : Real.sqrt ω < 1 / 4 :=
        (Real.sqrt_lt_sqrt hω_pos.le hω_lt).trans_eq (by
          rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
      linarith
    have hlt : (1 / Real.sqrt ω) * M_f < ((1 - Real.exp (-1)) / ω) * M_f := by
      refine mul_lt_mul_of_pos_right ?_ hMf_pos
      rw [div_lt_div_iff₀ (Real.sqrt_pos.2 hω_pos) hω_pos, one_mul]
      have hsq : Real.sqrt ω * Real.sqrt ω = ω := Real.mul_self_sqrt hω_pos.le
      nlinarith [Real.sqrt_pos.2 hω_pos]
    exact hlt.trans_le hv_norm_ge

end Remark34Erratum

/-! ### Erratum 9 (Lemma 5.3 eq. (5.4) explicit constant `2` at `BBM_new_T-2.tex:1188`) -/

section Lemma53Erratum

/-- Erratum 9 (Lemma 5.3 eq. (5.4), `BBM_new_T-2.tex:1188`): the explicit constant $2$ in
$\|I_N z\|_{Y^1_{\tau, T}} \le 2 \|I_N z(\tau)\|_{H^1} + 2 \|I_N v\|_{Y^1_{\tau, T}}$ fails for
small damping and long intervals. At $\beta = 0, \gamma = 1/100, \tau = 1, T = 4$, and $v \equiv 0$,
for every $0 \le \ell \le 1$, $N \ge 1$, admissible $I$-multiplier $m_N$, and $\delta > 0$, there
exist a nonzero real-valued datum $z_0 \in H^\ell_{\mathrm{per},0}$ with
$\|I_N z_0\|_{H^1} \le \delta$ and a genuine real-valued remainder mild solution $z$ on $[1, 5]$
such that $2 \|I_N z_0\|_{H^1} + 2 \|I_N v\|_{Y^1_{1, 4}} < \|I_N z\|_{Y^1_{1, 4}}$. -/
theorem erratum9_lemma5_3_const2_counterexample {ℓ N : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hN : 1 ≤ N) {m : ℤ → ℝ} (hm : IsPaperIMultiplier ℓ N m) :
    let β : ℝ := 0
    let γ : ℝ := 1 / 100
    let τ : ℝ := 1
    let T : ℝ := 4
    let I_N := paperIOpZero hℓ0 hℓ1 hN hm
    max 0 (-β / (4 * Real.pi ^ 2)) < γ ∧
    ∀ δ > 0, ∃ (z₀ : HPerZero ℓ) (z : ℝ → HPerZero ℓ),
      z₀ ≠ 0 ∧ z₀.IsReal ∧ ‖I_N z₀‖ ≤ δ ∧
      IsRemainderMildSolOn hℓ0 β γ τ T z₀ 0 z ∧
      (∀ t ∈ Set.Icc τ (τ + T), (z t).IsReal) ∧
      2 * ‖I_N z₀‖ + 2 * yNorm τ T (fun _ ↦ I_N 0) < yNorm τ T (fun t ↦ I_N (z t)) := by
  have hγ : max (0 : ℝ) (-(0 : ℝ) / (4 * Real.pi ^ 2)) < 1 / 100 := by norm_num
  have hm_low := ((isPaperIMultiplier_iff ..).1 hm).1
  set ω : ℝ := bbmDecayRate 0 (1 / 100)
  have hω_eq : ω = (4 * Real.pi ^ 2 * (1 / 100)) / (1 + 4 * Real.pi ^ 2) :=
    bbmDecayRate_zero (by norm_num)
  have hω_le : ω ≤ 1 / 100 := by
    rw [hω_eq, div_le_iff₀ (by positivity : 0 < 1 + 4 * Real.pi ^ 2)]
    nlinarith [sq_nonneg Real.pi]
  set I_N := paperIOpZero hℓ0 hℓ1 hN hm
  refine ⟨hγ, fun δ hδ ↦ ?_⟩
  obtain ⟨K, hK_gt, η_loc, hη_pos, hloc⟩ :=
    exists_genBBMMildSolOn_of_small 2 le_rfl (kimKwakExp_two_le hℓ0) hγ
  set C_N : ℝ := bbmDuhamelNonlinConst 2 le_rfl (kimKwakExp_two_le hℓ0) 0 (1 / 100)
  have hCN_pos : 0 < C_N := bbmDuhamelNonlinConst_pos 2 le_rfl (kimKwakExp_two_le hℓ0) hγ
  let u₀ : HPerZero ℓ := eCosMode ℓ 1 one_ne_zero
  have hu₀_pos : 0 < ‖u₀‖ := by
    have hsq : 0 < ‖u₀‖ ^ 2 := by
      rw [norm_sq_eCosMode_one]; exact div_pos (besselWeight_rpow_pos 1 ℓ) two_pos
    nlinarith [norm_nonneg u₀]
  have hIu₀_ge : ‖u₀‖ ≤ ‖I_N u₀‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_eCosMode_one, HPerZero.norm_eq, hPer_norm_sq_eq_tsum,
      tsum_eq_sum (s := {(1 : ℤ), -1}) fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        dsimp only [I_N]; rw [coeff_paperIOpZero, coeff_eCosMode]; simp [hk.1, hk.2],
      Finset.sum_pair (by decide : (1 : ℤ) ≠ -1)]
    have hm1 : m 1 = 1 := hm_low 1 (by simpa using hN)
    have hmn1 : m (-1) = 1 := hm_low (-1) (by simpa using hN)
    have hc1 : (I_N u₀).1.coeff 1 = (1 / 2 : ℂ) := by
      dsimp only [I_N]; rw [coeff_paperIOpZero, hm1, coeff_eCosMode]; simp
    have hcn1 : (I_N u₀).1.coeff (-1) = (1 / 2 : ℂ) := by
      dsimp only [I_N]; rw [coeff_paperIOpZero, hmn1, coeff_eCosMode]; simp
    simp only [Real.rpow_one, ← besselWeight_apply, besselWeight_neg, hc1, hcn1]
    have hbw : besselWeight 1 ^ ℓ ≤ besselWeight 1 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (one_le_besselWeight 1) hℓ1
    norm_num; linarith
  have hIu₀_pos : 0 < ‖I_N u₀‖ := hu₀_pos.trans_le hIu₀_ge
  set C_err : ℝ := (‖I_N‖ + 1) * C_N * K ^ 2
  have hCerr_pos : 0 < C_err := by dsimp only [C_err]; positivity
  set r_tar : ℝ := min (δ / ‖I_N u₀‖) (min (η_loc / ‖u₀‖) (1 / (2 * C_err * ‖u₀‖)))
  have hr_pos : 0 < r_tar := by dsimp only [r_tar]; positivity
  let z₀ : HPerZero ℓ := r_tar • u₀
  have hz₀_real : z₀.IsReal := (eCosMode_isReal ℓ 1 one_ne_zero).smul_real r_tar
  have hz₀_norm : ‖z₀‖ = r_tar * ‖u₀‖ := by
    dsimp only [z₀]; rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
  have hIz₀_norm : ‖I_N z₀‖ = r_tar * ‖I_N u₀‖ := by
    have hsmul : I_N z₀ = (r_tar : ℂ) • I_N u₀ := map_smul I_N (r_tar : ℂ) u₀
    rw [hsmul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0; have : ‖z₀‖ = 0 := by rw [h0, norm_zero]
    rw [hz₀_norm] at this; nlinarith [mul_pos hr_pos hu₀_pos]
  have hIz₀_le_δ : ‖I_N z₀‖ ≤ δ := by
    rw [hIz₀_norm]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hIu₀_pos.le).trans_eq
      (div_mul_cancel₀ δ hIu₀_pos.ne')
  have hz₀_le_η : ‖z₀‖ + l2NormIcc 1 4 (0 : ℝ → HPerZero (ℓ - 2)) ≤ η_loc := by
    rw [l2NormIcc_zero, add_zero, hz₀_norm]
    exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      hu₀_pos.le).trans_eq (div_mul_cancel₀ η_loc hu₀_pos.ne')
  obtain ⟨z, hz_sol, _, hz_y, hz_real⟩ :=
    hloc 1 4 (by norm_num) z₀ 0 continuousOn_const hz₀_le_η
  rw [l2NormIcc_zero, add_zero] at hz_y
  have hz_rem : IsRemainderMildSolOn hℓ0 0 (1 / 100) 1 4 z₀ 0 z := by
    obtain ⟨hz_c, hz_eq⟩ := (isGenBBMMildSolOn_iff ..).1 hz_sol
    refine (isRemainderMildSolOn_iff ..).2 ⟨hz_c, fun t ht ↦ ?_⟩
    rw [hz_eq t ht]
    simp only [Pi.zero_apply, map_zero, zero_add, duhamelInt_neg, sub_eq_add_neg]
  have hz_c : ContinuousOn z (Set.Icc 1 (1 + 4)) := ((isGenBBMMildSolOn_iff ..).1 hz_sol).1
  let lin : ℝ → HPerZero ℓ := fun t ↦ bbmSemigroupOp 0 (1 / 100) ℓ (t - 1) z₀
  let nl : ℝ → HPerZero ℓ :=
    fun t ↦ duhamelInt 0 (1 / 100) ℓ 1 (fun s ↦ bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) (z s)) t
  have hlin_c : ContinuousOn lin (Set.Icc 1 (1 + 4)) :=
    ((continuous_bbmSemigroupOp 0 (1 / 100) ℓ).comp (continuous_id.sub continuous_const)
      |>.clm_apply continuous_const).continuousOn
  have hnl_c : ContinuousOn nl (Set.Icc 1 (1 + 4)) :=
    duhamelInt_continuousOn (by norm_num)
      (continuousOn_bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) hz_c)
  have hlin_norm : ∀ t ∈ Set.Icc (1 : ℝ) (1 + 4),
      Real.exp (-ω * (t - 1)) * ‖I_N z₀‖ = ‖I_N (lin t)‖ := fun t _ ↦ by
    refine (pow_left_inj₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
    rw [mul_pow, HPerZero.norm_eq, HPerZero.norm_eq]
    have hre1 (k : ℤ) (hk : k = 1 ∨ k = -1) : (bbmSymbol 0 (1 / 100) k).re = -ω := by
      rcases hk with rfl | rfl <;> (rw [bbmSymbol_re, hω_eq, besselWeight_apply]; push_cast; ring)
    refine ((hPer_hasSum_norm_sq_bessel (I_N z₀).1).mul_left
      (Real.exp (-ω * (t - 1)) ^ 2)).unique ?_
    convert hPer_hasSum_norm_sq_bessel (I_N (lin t)).1 using 2 with k
    dsimp only [I_N, lin]
    rw [coeff_paperIOpZero, coeff_paperIOpZero, coeff_bbmSemigroupOp]
    by_cases hk : k = 1 ∨ k = -1
    · rw [show (m k : ℂ) * (Complex.exp (((t - 1 : ℝ) : ℂ) * bbmSymbol 0 (1 / 100) k) *
          z₀.1.coeff k) = Complex.exp (((t - 1 : ℝ) : ℂ) * bbmSymbol 0 (1 / 100) k) *
          ((m k : ℂ) * z₀.1.coeff k) by ring]
      conv_rhs =>
        rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul, hre1 k hk, mul_pow]
      rw [show (t - 1) * (-ω) = -ω * (t - 1) by ring]
      ring
    · have hc0 : z₀.1.coeff k = 0 := by
        change (r_tar : ℂ) * u₀.1.coeff k = 0
        rw [coeff_eCosMode, ite_eq_right_iff.2 (fun h ↦ (hk h).elim), mul_zero]
      simp [hc0]
  have hsup_lin : ‖I_N z₀‖ ≤ supNormIcc 1 4 (fun t ↦ I_N (lin t)) := by
    have h1 := norm_le_supNormIcc (u := fun t ↦ I_N (lin t))
      (I_N.continuous.comp_continuousOn hlin_c)
      (⟨le_rfl, by norm_num⟩ : (1 : ℝ) ∈ Set.Icc 1 (1 + 4))
    simpa only [lin, sub_self, bbmSemigroupOp_zero_apply] using h1
  have hl2_lin : (48 / 25 : ℝ) * ‖I_N z₀‖ ≤ l2NormIcc 1 4 (fun t ↦ I_N (lin t)) := by
    have hcont_I : ContinuousOn (fun t ↦ I_N (lin t)) (Set.Icc 1 (1 + 4)) :=
      I_N.continuous.comp_continuousOn hlin_c
    rw [l2NormIcc_eq_intervalIntegral (by norm_num)]
    have hmono : ∫ _ in (1 : ℝ)..(1 + 4), ((24 / 25 : ℝ) * ‖I_N z₀‖) ^ 2 ≤
        ∫ t in (1 : ℝ)..(1 + 4), ‖I_N (lin t)‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        ((hcont_I.norm.pow 2).intervalIntegrable_of_Icc (by norm_num)) fun t ht ↦ ?_
      rw [← hlin_norm t ht]
      refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) 2
      have harg : (-4 / 100 : ℝ) ≤ -ω * (t - 1) := by nlinarith [ht.1, ht.2, hω_le]
      exact (show (24 / 25 : ℝ) ≤ (-4 / 100 : ℝ) + 1 by norm_num).trans
        ((Real.add_one_le_exp (-4 / 100)).trans (Real.exp_le_exp.2 harg))
    rw [intervalIntegral.integral_const, show (1 + 4 : ℝ) - 1 = 4 by norm_num, smul_eq_mul] at hmono
    have hsq := Real.sqrt_le_sqrt hmono
    refine le_trans ?_ hsq
    rw [show (4 : ℝ) * ((24 / 25 : ℝ) * ‖I_N z₀‖) ^ 2 = ((48 / 25 : ℝ) * ‖I_N z₀‖) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hy_lin : (73 / 25 : ℝ) * ‖I_N z₀‖ ≤ yNorm 1 4 (fun t ↦ I_N (lin t)) := by
    rw [yNorm_def]; linarith
  have hy_nl : yNorm 1 4 (fun t ↦ I_N (nl t)) ≤ (1 / 2 : ℝ) * ‖I_N z₀‖ := by
    have hnl_y : yNorm 1 4 nl ≤ C_N * (K * ‖z₀‖) ^ 2 :=
      (yNorm_duhamelInt_bbmNonlin_le le_rfl (kimKwakExp_two_le hℓ0) hγ (by norm_num) hz_c).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (yNorm_nonneg _ _ _) hz_y 2) hCN_pos.le)
    have hclm : yNorm 1 4 (fun t ↦ I_N (nl t)) ≤ ‖I_N‖ * yNorm 1 4 nl := by
      rw [yNorm_def, yNorm_def, mul_add]
      refine add_le_add ?_ ?_
      · exact supNormIcc_le (mul_nonneg (norm_nonneg I_N) (supNormIcc_nonneg _ _ _)) fun s hs ↦
          (I_N.le_opNorm (nl s)).trans
            (mul_le_mul_of_nonneg_left (norm_le_supNormIcc hnl_c hs) (norm_nonneg I_N))
      · rw [l2NormIcc_eq_intervalIntegral (by norm_num),
          l2NormIcc_eq_intervalIntegral (by norm_num)]
        have hint : ∫ s in (1 : ℝ)..(1 + 4), ‖I_N (nl s)‖ ^ 2 ≤
            ‖I_N‖ ^ 2 * ∫ s in (1 : ℝ)..(1 + 4), ‖nl s‖ ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on (by norm_num)
            (((I_N.continuous.comp_continuousOn hnl_c).norm.pow 2).intervalIntegrable_of_Icc
              (by norm_num))
            (((hnl_c.norm.pow 2).const_mul _).intervalIntegrable_of_Icc (by norm_num)) fun s _ ↦ by
              simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (I_N.le_opNorm (nl s)) 2
        exact (Real.sqrt_le_sqrt hint).trans_eq <| by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg I_N)]
    have hz₀_le_Iz₀ : ‖z₀‖ ≤ ‖I_N z₀‖ := by
      rw [hz₀_norm, hIz₀_norm]; exact mul_le_mul_of_nonneg_left hIu₀_ge hr_pos.le
    have hCerr_z₀ : C_err * ‖z₀‖ ≤ 1 / 2 := by
      rw [hz₀_norm]
      have h1 : r_tar ≤ 1 / (2 * C_err * ‖u₀‖) := (min_le_right _ _).trans (min_le_right _ _)
      calc C_err * (r_tar * ‖u₀‖) = (C_err * ‖u₀‖) * r_tar := by ring
        _ ≤ (C_err * ‖u₀‖) * (1 / (2 * C_err * ‖u₀‖)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 / 2 := by field_simp [hCerr_pos.ne', hu₀_pos.ne']
    calc yNorm 1 4 (fun t ↦ I_N (nl t))
        ≤ ‖I_N‖ * (C_N * (K * ‖z₀‖) ^ 2) :=
          hclm.trans (mul_le_mul_of_nonneg_left hnl_y (norm_nonneg I_N))
      _ ≤ (‖I_N‖ + 1) * (C_N * (K * ‖z₀‖) ^ 2) := by nlinarith [hCN_pos, sq_nonneg (K * ‖z₀‖)]
      _ = (C_err * ‖z₀‖) * ‖z₀‖ := by dsimp only [C_err]; ring
      _ ≤ (1 / 2) * ‖I_N z₀‖ := mul_le_mul hCerr_z₀ hz₀_le_Iz₀ (norm_nonneg _) (by norm_num)
  have htri : yNorm 1 4 (fun t ↦ I_N (lin t)) ≤
      yNorm 1 4 (fun t ↦ I_N (z t)) + yNorm 1 4 (fun t ↦ I_N (nl t)) := by
    have hcongr : ∀ t ∈ Set.Icc (1 : ℝ) (1 + 4), I_N (lin t) = I_N (z t) + I_N (nl t) :=
      fun t ht ↦ by
        have heq := ((isRemainderMildSolOn_iff ..).1 hz_rem).2 t ht
        simp only [Pi.zero_apply, zero_add] at heq
        have hsum : lin t = z t + nl t := by dsimp only [lin, nl]; rw [heq]; abel
        rw [hsum, map_add]
    exact (yNorm_congr hcongr).le.trans
      (yNorm_add_le (I_N.continuous.comp_continuousOn hz_c)
        (I_N.continuous.comp_continuousOn hnl_c))
  have hzero_v : yNorm 1 4 (fun _ ↦ I_N 0) = 0 := by
    simp only [map_zero]; exact yNorm_zero 1 4
  refine ⟨z₀, z, hz₀_ne, hz₀_real, hIz₀_le_δ, hz_rem,
    hz_real hz₀_real (fun _ _ ↦ HPerZero.isReal_zero), ?_⟩
  rw [hzero_v, mul_zero, add_zero]
  have hIz₀_pos : 0 < ‖I_N z₀‖ := by rw [hIz₀_norm]; exact mul_pos hr_pos hIu₀_pos
  linarith

end Lemma53Erratum

/-! ### Erratum 10 (Lemma 5.4 at `BBM_new_T-2.tex:1192-1198`) -/

section Lemma54Erratum

private theorem exp_bbmSymbol_zero_one_quadrant {k : ℤ} (hk : k = 1 ∨ k = 2) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (9 / 10 : ℝ) * Real.exp (-1) ≤ (Complex.exp ((u : ℂ) * bbmSymbol 0 1 k)).re ∧
    |(Complex.exp ((u : ℂ) * bbmSymbol 0 1 k)).im| ≤
      (1 / 4 : ℝ) * (Complex.exp ((u : ℂ) * bbmSymbol 0 1 k)).re := by
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hre_ge : (-1 : ℝ) ≤ (bbmSymbol 0 1 k).re := by
    rw [bbmSymbol_re, zero_add, one_mul, neg_div, neg_le_neg_iff,
      div_le_one (besselWeight_pos k), besselWeight_apply]
    linarith
  have hre_le : (bbmSymbol 0 1 k).re ≤ 0 := by
    rw [bbmSymbol_re, zero_add, one_mul, neg_div, neg_nonpos]
    exact div_nonneg (sq_nonneg _) (besselWeight_pos k).le
  set θ : ℝ := -((bbmSymbol 0 1 k).im) * u
  have hθ_nn : 0 ≤ θ := by
    dsimp only [θ]; rw [bbmSymbol_im, neg_div, neg_neg]
    rcases hk with rfl | rfl <;>
      exact mul_nonneg (div_nonneg (by positivity) (besselWeight_pos _).le) hu0
  have hθ_le : θ ≤ 1 / 5 := by
    dsimp only [θ]; rw [bbmSymbol_im, neg_div, neg_neg]
    have him : 2 * Real.pi * (k : ℝ) / besselWeight k ≤ 1 / 5 := by
      rw [div_le_iff₀ (besselWeight_pos k), besselWeight_apply]
      rcases hk with rfl | rfl
      · push_cast; nlinarith
      · push_cast; nlinarith
    exact (mul_le_mul_of_nonneg_right him hu0).trans (by linarith)
  have hcos_ge : (9 / 10 : ℝ) ≤ Real.cos θ := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
    nlinarith
  have hsin_abs : |Real.sin θ| ≤ 1 / 5 := by
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn (by linarith))]
    exact (Real.sin_le hθ_nn).trans hθ_le
  have hre_eq : (Complex.exp ((u : ℂ) * bbmSymbol 0 1 k)).re =
      Real.exp (u * (bbmSymbol 0 1 k).re) * Real.cos θ := by
    rw [Complex.exp_re, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    congr 1; rw [show u * (bbmSymbol 0 1 k).im = -θ by dsimp only [θ]; ring, Real.cos_neg]
  have him_eq : (Complex.exp ((u : ℂ) * bbmSymbol 0 1 k)).im =
      -Real.exp (u * (bbmSymbol 0 1 k).re) * Real.sin θ := by
    rw [Complex.exp_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    rw [show u * (bbmSymbol 0 1 k).im = -θ by dsimp only [θ]; ring, Real.sin_neg]; ring
  have hexp_ge : Real.exp (-1) ≤ Real.exp (u * (bbmSymbol 0 1 k).re) :=
    Real.exp_le_exp.2 (by nlinarith)
  rw [hre_eq, him_eq]
  refine ⟨?_, ?_⟩
  · calc (9 / 10 : ℝ) * Real.exp (-1) = Real.exp (-1) * (9 / 10) := by ring
      _ ≤ Real.exp (u * (bbmSymbol 0 1 k).re) * Real.cos θ :=
        mul_le_mul hexp_ge hcos_ge (by norm_num) (Real.exp_pos _).le
  · rw [neg_mul, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    nlinarith [Real.exp_pos (u * (bbmSymbol 0 1 k).re)]

private theorem exists_ramp_forcing_with_nonzero_duhamel {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    ∃ (f₁ : ℝ → HPerZero (ℓ - 2)) (M_g : ℝ),
      Continuous f₁ ∧ (∀ t : ℝ, (f₁ t).IsReal) ∧ 0 < M_g ∧ (∀ t : ℝ, ‖f₁ t‖ ≤ M_g) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, linearMildSol 0 1 ℓ 0 f₁ t = 0) ∧
      0 < ‖(duhamelInt 0 1 ℓ 0
        (fun s ↦ bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0)
          (linearMildSol 0 1 ℓ 0 f₁ s)) 2).1.coeff 1‖ := by
  let g₀ : HPerZero (ℓ - 2) :=
    eCosMode (ℓ - 2) 1 one_ne_zero + eCosMode (ℓ - 2) 2 (by decide)
  let ramp : ℝ → ℝ := fun t ↦ min 1 (max 0 (t - 1))
  let f₁ : ℝ → HPerZero (ℓ - 2) := fun t ↦ ramp t • g₀
  have hramp_cont : Continuous ramp := by fun_prop
  have hf₁_cont : Continuous f₁ := hramp_cont.smul continuous_const
  have hg₀_real : g₀.IsReal :=
    (eCosMode_isReal (ℓ - 2) 1 one_ne_zero).add (eCosMode_isReal (ℓ - 2) 2 (by decide))
  have hf₁_real : ∀ t : ℝ, (f₁ t).IsReal := fun t ↦ hg₀_real.smul_real _
  have hramp_zero : ∀ t ≤ (1 : ℝ), ramp t = 0 := fun t ht ↦ by
    dsimp only [ramp]; rw [max_eq_left (by linarith)]; norm_num
  have hramp_Icc : ∀ t ∈ Set.Icc (1 : ℝ) 2, ramp t = t - 1 := fun t ht ↦ by
    dsimp only [ramp]; rw [max_eq_right (by linarith [ht.1]), min_eq_right (by linarith [ht.2])]
  have hramp_le1 : ∀ t : ℝ, |ramp t| ≤ 1 := fun t ↦ by
    rw [abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]; exact min_le_left _ _
  let v₁ : ℝ → HPerZero ℓ := linearMildSol 0 1 ℓ 0 f₁
  have hv₁_c : ContinuousOn v₁ (Set.Ici 0) :=
    linearMildSol_continuousOn_Ici 0 hf₁_cont.continuousOn
  have hv₁_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, v₁ t = 0 := fun t ht ↦ by
    dsimp only [v₁]; rw [linearMildSol_def]; dsimp only; rw [map_zero, zero_add]
    have hcongr : duhamelInt 0 1 ℓ 0 (fun s ↦ invHelmholtzSubTwo ℓ (f₁ s)) t =
        duhamelInt 0 1 ℓ 0 (fun _ ↦ (0 : HPerZero ℓ)) t :=
      duhamelInt_congr ht.1 fun s hs ↦ by
        simp [f₁, hramp_zero s (hs.2.trans ht.2)]
    rw [hcongr]; simp [duhamelInt_def]
  have hv₁_coeff : ∀ (k : ℤ) (s : ℝ), s ∈ Set.Icc (1 : ℝ) 2 →
      (v₁ s).1.coeff k =
        if k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2 then
          ∫ r in (1 : ℝ)..s, Complex.exp (((s - r : ℝ) : ℂ) * bbmSymbol 0 1 k) *
            ((besselWeight k : ℂ)⁻¹ * (1 / 2 : ℂ) * ((r - 1 : ℝ) : ℂ))
        else 0 := fun k s hs ↦ by
    dsimp only [v₁]; rw [linearMildSol_def]; dsimp only; rw [map_zero, zero_add,
      coeff_duhamelInt_eq (fun r ↦ invHelmholtzSubTwo ℓ (f₁ r))
        ((invHelmholtzSubTwo ℓ).continuous.comp hf₁_cont).continuousOn (by linarith [hs.1]) k]
    have hint_c : Continuous (fun r : ℝ ↦
        Complex.exp (((s - r : ℝ) : ℂ) * bbmSymbol 0 1 k) *
          (invHelmholtzSubTwo ℓ (f₁ r)).1.coeff k) := by
      have h1 : Continuous (fun r : ℝ ↦ (invHelmholtzSubTwo ℓ (f₁ r)).1.coeff k) := by
        let ev : HPerZero (ℓ - 2) →L[ℂ] ℂ :=
          (HPer.coeffCLM (ℓ := ℓ) k).comp ((hPerZeroSubmodule ℓ).subtypeL.comp
            (invHelmholtzSubTwo ℓ))
        exact (ev.continuous.comp hf₁_cont).congr fun r ↦ by simp [ev]
      fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_c.intervalIntegrable 0 1) (hint_c.intervalIntegrable 1 s)]
    have h01 : ∫ r in (0 : ℝ)..1,
        Complex.exp (((s - r : ℝ) : ℂ) * bbmSymbol 0 1 k) *
          (invHelmholtzSubTwo ℓ (f₁ r)).1.coeff k = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) fun r hr ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hr
        simp [f₁, hramp_zero r hr.2], intervalIntegral.integral_zero]
    rw [h01, zero_add]
    by_cases hk : k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2
    · rw [ite_eq_left_iff.2 (fun h ↦ (h hk).elim)]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hs.1] at hr
      rw [coeff_invHelmholtzSubTwo]
      have hg0k : g₀.1.coeff k = (1 / 2 : ℂ) := by
        change (eCosMode (ℓ - 2) 1 one_ne_zero).1.coeff k +
          (eCosMode (ℓ - 2) 2 (by decide)).1.coeff k = 1 / 2
        rw [coeff_eCosMode, coeff_eCosMode]
        rcases hk with rfl | rfl | rfl | rfl <;> norm_num
      have hf1k : (f₁ r).1.coeff k = ((r - 1 : ℝ) : ℂ) * (1 / 2 : ℂ) := by
        change ((ramp r : ℝ) : ℂ) * g₀.1.coeff k = _
        rw [hramp_Icc r ⟨hr.1, hr.2.trans hs.2⟩, hg0k]
      rw [hf1k]; ring
    · rw [ite_eq_right_iff.2 (fun h ↦ (hk h).elim)]
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) fun r _ ↦ ?_,
        intervalIntegral.integral_zero]
      rw [coeff_invHelmholtzSubTwo]
      have hg0k : g₀.1.coeff k = 0 := by
        change (eCosMode (ℓ - 2) 1 one_ne_zero).1.coeff k +
          (eCosMode (ℓ - 2) 2 (by decide)).1.coeff k = 0
        rw [coeff_eCosMode, coeff_eCosMode]
        push Not at hk
        simp [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]
      have hf1k : (f₁ r).1.coeff k = 0 := by
        change ((ramp r : ℝ) : ℂ) * g₀.1.coeff k = 0; rw [hg0k, mul_zero]
      rw [hf1k, mul_zero, mul_zero]
  have hv₁_quad : ∀ (k : ℤ), (k = 1 ∨ k = 2) → ∀ s ∈ Set.Icc (1 : ℝ) 2,
      (9 / 40 : ℝ) * Real.exp (-1) / besselWeight k * (s - 1) ^ 2 ≤ ((v₁ s).1.coeff k).re ∧
      |((v₁ s).1.coeff k).im| ≤ (1 / 4 : ℝ) * ((v₁ s).1.coeff k).re := fun k hk s hs ↦ by
    have hcoeff := hv₁_coeff k s hs
    have hmem : k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2 := by rcases hk with rfl | rfl <;> simp
    simp only [hmem, ↓reduceIte] at hcoeff
    let F : ℝ → ℂ := fun r ↦ Complex.exp (((s - r : ℝ) : ℂ) * bbmSymbol 0 1 k) *
      ((besselWeight k : ℂ)⁻¹ * (1 / 2 : ℂ) * ((r - 1 : ℝ) : ℂ))
    have hF_cont : Continuous F := by dsimp only [F]; fun_prop
    have hre_eq : ((v₁ s).1.coeff k).re = ∫ r in (1 : ℝ)..s, (F r).re := by
      rw [hcoeff]
      exact (Complex.reCLM.intervalIntegral_comp_comm (hF_cont.intervalIntegrable 1 s)).symm
    have him_eq : ((v₁ s).1.coeff k).im = ∫ r in (1 : ℝ)..s, (F r).im := by
      rw [hcoeff]
      exact (Complex.imCLM.intervalIntegral_comp_comm (hF_cont.intervalIntegrable 1 s)).symm
    have hFre : ∀ r ∈ Set.Icc (1 : ℝ) s,
        (9 / 20 : ℝ) * Real.exp (-1) / besselWeight k * (r - 1) ≤ (F r).re ∧
        |(F r).im| ≤ (1 / 4 : ℝ) * (F r).re := fun r hr ↦ by
      have hq := exp_bbmSymbol_zero_one_quadrant hk (u := s - r) (by linarith [hr.2])
        (by linarith [hr.1, hs.2])
      have hscale_nn : 0 ≤ (besselWeight k)⁻¹ * (1 / 2) * (r - 1) := by
        have := (besselWeight_pos k).le; have := hr.1; positivity
      have hFr : (F r).re = (Complex.exp (((s - r : ℝ) : ℂ) * bbmSymbol 0 1 k)).re *
          ((besselWeight k)⁻¹ * (1 / 2) * (r - 1)) := by
        dsimp only [F]
        rw [show ((besselWeight k : ℂ)⁻¹ * (1 / 2 : ℂ) * ((r - 1 : ℝ) : ℂ)) =
          (((besselWeight k)⁻¹ * (1 / 2) * (r - 1) : ℝ) : ℂ) by push_cast; ring,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have hFi : (F r).im = (Complex.exp (((s - r : ℝ) : ℂ) * bbmSymbol 0 1 k)).im *
          ((besselWeight k)⁻¹ * (1 / 2) * (r - 1)) := by
        dsimp only [F]
        rw [show ((besselWeight k : ℂ)⁻¹ * (1 / 2 : ℂ) * ((r - 1 : ℝ) : ℂ)) =
          (((besselWeight k)⁻¹ * (1 / 2) * (r - 1) : ℝ) : ℂ) by push_cast; ring,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      rw [hFr, hFi]
      refine ⟨?_, ?_⟩
      · calc (9 / 20 : ℝ) * Real.exp (-1) / besselWeight k * (r - 1)
            = ((9 / 10 : ℝ) * Real.exp (-1)) * ((besselWeight k)⁻¹ * (1 / 2) * (r - 1)) := by
              rw [div_eq_mul_inv]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hq.1 hscale_nn
      · rw [abs_mul, abs_of_nonneg hscale_nn]
        calc _ ≤ ((1 / 4 : ℝ) * (Complex.exp (((s - r : ℝ) : ℂ) * bbmSymbol 0 1 k)).re) *
              ((besselWeight k)⁻¹ * (1 / 2) * (r - 1)) :=
                mul_le_mul_of_nonneg_right hq.2 hscale_nn
          _ = _ := by ring
    have hre_cont : Continuous (fun r ↦ (F r).re) := Complex.continuous_re.comp hF_cont
    have him_cont : Continuous (fun r ↦ (F r).im) := Complex.continuous_im.comp hF_cont
    constructor
    · rw [hre_eq]
      have hlin : ∫ r in (1 : ℝ)..s, (9 / 20 : ℝ) * Real.exp (-1) / besselWeight k * (r - 1) =
          (9 / 40 : ℝ) * Real.exp (-1) / besselWeight k * (s - 1) ^ 2 := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x) (1 : ℝ),
          sub_self, integral_id]
        ring
      rw [← hlin]
      refine intervalIntegral.integral_mono_on hs.1
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable 1 s)
        (hre_cont.intervalIntegrable 1 s) fun r hr ↦ (hFre r hr).1
    · rw [hre_eq, him_eq]
      calc |∫ r in (1 : ℝ)..s, (F r).im|
          ≤ ∫ r in (1 : ℝ)..s, |(F r).im| :=
            intervalIntegral.abs_integral_le_integral_abs hs.1
        _ ≤ ∫ r in (1 : ℝ)..s, (1 / 4 : ℝ) * (F r).re :=
            intervalIntegral.integral_mono_on hs.1 (him_cont.abs.intervalIntegrable 1 s)
              ((continuous_const.mul hre_cont).intervalIntegrable 1 s) fun r hr ↦ (hFre r hr).2
        _ = (1 / 4 : ℝ) * ∫ r in (1 : ℝ)..s, (F r).re := intervalIntegral.integral_const_mul _ _
  have hv₁_nonlin1 : ∀ s ∈ Set.Icc (1 : ℝ) 2,
      (bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) (v₁ s)).1.coeff 1 =
        (Complex.I * ((2 * Real.pi / besselWeight 1 : ℝ) : ℂ)) *
          (star ((v₁ s).1.coeff 1) * (v₁ s).1.coeff 2) := fun s hs ↦ by
    have hv₁_real : (v₁ s).IsReal :=
      linearMildSol_isReal (by linarith [hs.1]) HPerZero.isReal_zero hf₁_cont.continuousOn
        fun r _ ↦ hf₁_real r
    have hcoeff_neg1 : (v₁ s).1.coeff (-1) = star ((v₁ s).1.coeff 1) :=
      (HPerZero.isReal_iff _).1 hv₁_real 1
    have hi_eq := congrArg (fun u : HPerZero 1 ↦ u.1.coeff 1)
      (iOpZero_bbmNonlin_two 1 le_rfl hℓ0 hℓ1 (v₁ s))
    rw [iOpZero_coeff, iMultiplier_of_le (by norm_num : |((1 : ℤ) : ℝ)| ≤ 1),
      Complex.ofReal_one, one_mul] at hi_eq
    have hsmul_c : (((2 : ℂ)⁻¹ • iOpBilin 1 le_rfl ℓ hℓ0 hℓ1 (v₁ s).1 (v₁ s).1).1.coeff 1) =
        (2 : ℂ)⁻¹ * (iOpBilin 1 le_rfl ℓ hℓ0 hℓ1 (v₁ s).1 (v₁ s).1).1.coeff 1 := rfl
    rw [hi_eq, hsmul_c, iOpBilin_coeff,
      iMultiplier_of_le (by norm_num : |((1 : ℤ) : ℝ)| ≤ 1), Complex.ofReal_one, mul_one]
    have hconv : (∑' j : ℤ, (v₁ s).1.coeff j * (v₁ s).1.coeff (1 - j)) =
        2 * (star ((v₁ s).1.coeff 1) * (v₁ s).1.coeff 2) := by
      rw [tsum_eq_sum (s := {(1 : ℤ), -1, 2, -2}) fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [hv₁_coeff j s hs,
          ite_eq_right_iff.2 (fun h ↦ by push Not at hj; tauto), zero_mul]]
      simp only [Finset.sum_insert (by decide : (1 : ℤ) ∉ ({-1, 2, -2} : Finset ℤ)),
        Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({2, -2} : Finset ℤ)),
        Finset.sum_insert (by decide : (2 : ℤ) ∉ ({-2} : Finset ℤ)),
        Finset.sum_singleton]
      have hc0 : (v₁ s).1.coeff 0 = 0 := (v₁ s).coeff_zero_mode
      have hc3 : (v₁ s).1.coeff 3 = 0 := by rw [hv₁_coeff 3 s hs]; simp
      have hsub1 : (1 : ℤ) - 1 = 0 := by decide
      have hsub2 : (1 : ℤ) - (-1) = 2 := by decide
      have hsub3 : (1 : ℤ) - 2 = -1 := by decide
      have hsub4 : (1 : ℤ) - (-2) = 3 := by decide
      rw [hsub1, hsub2, hsub3, hsub4, hc0, hc3, hcoeff_neg1]; ring
    rw [hconv]
    push_cast; ring
  let L₁ : HPerZero ℓ :=
    duhamelInt 0 1 ℓ 0 (fun s ↦ bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) (v₁ s)) 2
  have hL₁_pos : 0 < ((L₁.1.coeff 1).im) := by
    have hnl_c : ContinuousOn (fun s ↦ bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) (v₁ s))
        (Set.Icc 0 2) :=
      continuousOn_bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0)
        (hv₁_c.mono fun _ (hs : _ ∈ Set.Icc (0 : ℝ) 2) ↦ hs.1)
    rw [coeff_duhamelInt_eq _ hnl_c (by norm_num) 1]
    let G : ℝ → ℂ := fun s ↦ Complex.exp (((2 - s : ℝ) : ℂ) * bbmSymbol 0 1 1) *
      (bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) (v₁ s)).1.coeff 1
    have hcoeff_nl_c : ContinuousOn
        (fun s ↦ (bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) (v₁ s)).1.coeff 1) (Set.Icc 0 2) := by
      let ev : HPerZero ℓ →L[ℂ] ℂ :=
        (HPer.coeffCLM (ℓ := ℓ) 1).comp (hPerZeroSubmodule ℓ).subtypeL
      exact (ev.continuous.comp_continuousOn hnl_c).congr fun s _ ↦ by simp [ev]
    have hG_c : ContinuousOn G (Set.Icc 0 2) :=
      ((Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
        (continuous_const.sub continuous_id)).mul continuous_const))).continuousOn).mul hcoeff_nl_c
    have hGim_eq : (∫ s in (0 : ℝ)..2, G s).im = ∫ s in (0 : ℝ)..2, (G s).im :=
      (Complex.imCLM.intervalIntegral_comp_comm
        (hG_c.intervalIntegrable_of_Icc (by norm_num))).symm
    change (∫ s in (0 : ℝ)..2, G s).im > 0
    rw [hGim_eq]
    have hnonlin0 : bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) 0 = 0 := by
      rw [bbmNonlin_two_eq_half_bbmBilin hℓ0]
      have h0 : bbmBilin hℓ0 (0 : HPerZero ℓ) (0 : HPerZero ℓ) = 0 := by
        conv_lhs => rw [← zero_smul ℂ (0 : HPerZero ℓ)]
        rw [bbmBilin_smul_left, zero_smul]
      rw [h0, smul_zero]
    have hG01 : ∫ s in (0 : ℝ)..1, (G s).im = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hs
        have h0 : v₁ s = 0 := hv₁_zero s hs
        simp [G, h0, hnonlin0], intervalIntegral.integral_zero]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((Complex.continuous_im.comp_continuousOn
        (hG_c.mono (Set.Icc_subset_Icc_right (by norm_num))))
        |>.intervalIntegrable_of_Icc zero_le_one)
      ((Complex.continuous_im.comp_continuousOn (hG_c.mono (Set.Icc_subset_Icc_left zero_le_one)))
        |>.intervalIntegrable_of_Icc (by norm_num))
    dsimp only [Function.comp_def] at hsplit
    rw [← hsplit, hG01, zero_add]
    have hGim_ge : ∀ s ∈ Set.Icc (1 : ℝ) 2,
        ((13 / 15 : ℝ) * (9 / 10 * Real.exp (-1)) * (2 * Real.pi / besselWeight 1) * (15 / 16) *
          ((9 / 40 * Real.exp (-1) / besselWeight 1) * (9 / 40 * Real.exp (-1) / besselWeight 2))) *
          (s - 1) ^ 4 ≤ (G s).im := fun s hs ↦ by
      dsimp only [G]
      rw [hv₁_nonlin1 s hs]
      set e : ℂ := Complex.exp (((2 - s : ℝ) : ℂ) * bbmSymbol 0 1 1)
      set c₁ : ℂ := (v₁ s).1.coeff 1
      set c₂ : ℂ := (v₁ s).1.coeff 2
      set sc : ℝ := 2 * Real.pi / besselWeight 1
      have hsc_pos : 0 < sc := div_pos (by positivity) (besselWeight_pos 1)
      have he := exp_bbmSymbol_zero_one_quadrant (Or.inl rfl) (u := 2 - s) (by linarith [hs.2])
        (by linarith [hs.1])
      have h1 := hv₁_quad 1 (Or.inl rfl) s hs
      have h2 := hv₁_quad 2 (Or.inr rfl) s hs
      have hc1_nn : 0 ≤ c₁.re := le_trans (by have := (besselWeight_pos 1).le; positivity) h1.1
      have hc2_nn : 0 ≤ c₂.re := le_trans (by have := (besselWeight_pos 2).le; positivity) h2.1
      have he_nn : 0 ≤ e.re := le_trans (by positivity) he.1
      set w : ℂ := star c₁ * c₂
      have hw_re : (15 / 16 : ℝ) * (c₁.re * c₂.re) ≤ w.re := by
        have hwre_eq : w.re = c₁.re * c₂.re + c₁.im * c₂.im := by simp [w, Complex.mul_re]
        have habs : |c₁.im * c₂.im| ≤ (1 / 16 : ℝ) * (c₁.re * c₂.re) := by
          rw [abs_mul]
          calc |c₁.im| * |c₂.im| ≤ ((1 / 4) * c₁.re) * ((1 / 4) * c₂.re) :=
                mul_le_mul h1.2 h2.2 (abs_nonneg _) (by positivity)
            _ = (1 / 16) * (c₁.re * c₂.re) := by ring
        have := neg_abs_le (c₁.im * c₂.im); linarith
      have hw_im : |w.im| ≤ (8 / 15 : ℝ) * w.re := by
        have hwim_eq : w.im = c₁.re * c₂.im - c₁.im * c₂.re := by
          simp [w, Complex.mul_im]; ring
        have htri : |w.im| ≤ |c₁.re * c₂.im| + |c₁.im * c₂.re| := by
          rw [hwim_eq]; exact abs_sub _ _
        have ha : |c₁.re * c₂.im| ≤ (1 / 4) * (c₁.re * c₂.re) := by
          rw [abs_mul, abs_of_nonneg hc1_nn]; nlinarith [h2.2]
        have hb : |c₁.im * c₂.re| ≤ (1 / 4) * (c₁.re * c₂.re) := by
          rw [abs_mul, abs_of_nonneg hc2_nn]; nlinarith [h1.2]
        linarith
      have hGim_expand : (e * (Complex.I * (sc : ℂ) * w)).im =
          sc * (e.re * w.re - e.im * w.im) := by
        simp [Complex.mul_im, Complex.mul_re]; ring
      rw [hGim_expand]
      have herr : |e.im * w.im| ≤ (2 / 15 : ℝ) * (e.re * w.re) := by
        rw [abs_mul]
        calc |e.im| * |w.im| ≤ ((1 / 4) * e.re) * ((8 / 15) * w.re) :=
              mul_le_mul he.2 hw_im (abs_nonneg _) (by positivity)
          _ = (2 / 15) * (e.re * w.re) := by ring
      have hmain : (13 / 15 : ℝ) * (e.re * w.re) ≤ e.re * w.re - e.im * w.im := by
        have := le_abs_self (e.im * w.im); linarith
      have hprod_c : ((9 / 40 * Real.exp (-1) / besselWeight 1) *
            (9 / 40 * Real.exp (-1) / besselWeight 2)) * (s - 1) ^ 4 ≤ c₁.re * c₂.re := by
        calc _ = ((9 / 40 : ℝ) * Real.exp (-1) / besselWeight 1 * (s - 1) ^ 2) *
              ((9 / 40 : ℝ) * Real.exp (-1) / besselWeight 2 * (s - 1) ^ 2) := by ring
          _ ≤ c₁.re * c₂.re := mul_le_mul h1.1 h2.1
              (by have := (besselWeight_pos 2).le; positivity) hc1_nn
      have hw_nn : 0 ≤ w.re := le_trans (by positivity) hw_re
      have hew : (9 / 10 * Real.exp (-1)) * ((15 / 16) *
            (((9 / 40 * Real.exp (-1) / besselWeight 1) *
              (9 / 40 * Real.exp (-1) / besselWeight 2)) * (s - 1) ^ 4)) ≤ e.re * w.re :=
        mul_le_mul he.1 ((mul_le_mul_of_nonneg_left hprod_c (by norm_num)).trans hw_re)
          (by have := (besselWeight_pos 1).le; have := (besselWeight_pos 2).le; positivity) he_nn
      have hstep := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hew (by norm_num : (0 : ℝ) ≤ 13 / 15)).trans hmain) hsc_pos.le
      linarith
    set K_low : ℝ := (13 / 15 : ℝ) * (9 / 10 * Real.exp (-1)) * (2 * Real.pi / besselWeight 1) *
      (15 / 16) * ((9 / 40 * Real.exp (-1) / besselWeight 1) *
        (9 / 40 * Real.exp (-1) / besselWeight 2))
    have hKlow_pos : 0 < K_low := by
      have := besselWeight_pos 1; have := besselWeight_pos 2; dsimp only [K_low]; positivity
    have hpoly_int : ∫ s in (1 : ℝ)..2, K_low * (s - 1) ^ 4 = K_low / 5 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ 4) (1 : ℝ),
        sub_self, show (2 : ℝ) - 1 = 1 by norm_num, integral_pow]
      norm_num; ring
    have hmono : ∫ s in (1 : ℝ)..2, K_low * (s - 1) ^ 4 ≤ ∫ s in (1 : ℝ)..2, (G s).im :=
      intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_const.mul ((continuous_id.sub continuous_const).pow 4)).intervalIntegrable 1 2)
        ((Complex.continuous_im.comp_continuousOn
          (hG_c.mono (Set.Icc_subset_Icc_left zero_le_one))).intervalIntegrable_of_Icc
          (by norm_num))
        fun s hs ↦ hGim_ge s hs
    linarith [hpoly_int, hmono, div_pos hKlow_pos (by norm_num : (0 : ℝ) < 5)]
  refine ⟨f₁, ‖g₀‖ + 1, hf₁_cont, hf₁_real, by positivity, fun t ↦ ?_, hv₁_zero,
    lt_of_lt_of_le hL₁_pos ((le_abs_self _).trans (Complex.abs_im_le_norm _))⟩
  dsimp only [f₁]
  rw [norm_smul, Real.norm_eq_abs]
  calc |ramp t| * ‖g₀‖ ≤ 1 * ‖g₀‖ := mul_le_mul_of_nonneg_right (hramp_le1 t) (norm_nonneg _)
    _ ≤ ‖g₀‖ + 1 := by linarith

/-- Erratum 10 (Lemma 5.4, `BBM_new_T-2.tex:1192-1198`): assuming only
$\|I_N v\|_{Y^1_{0, T}} \le \delta'$ (without controlling $I_N v$ on $[\tau, \tau + T]$) does
not yield $\|I_N z\|_{Y^1_{\tau, T}} \le C \|I_N v\|_{Y^1_{0, T}}$ for $\tau > 0$. At
$\beta = 0, \gamma = 1, \tau = 1, T = 1$, for every $0 \le \ell \le 1$, $N \ge 1$, admissible
$I$-multiplier $m_N$, $\delta' > 0$, and $C > 0$, a small continuous real-valued forcing $f$
vanishing on $[0, 1]$ and active on $[1, \infty)$ gives a genuine global real-valued remainder
mild solution $z$ (`IsRemainderMildSol`) with $\|I_N v\|_{Y^1_{0, 1}} = 0 \le \delta'$ yet
$C \|I_N v\|_{Y^1_{0, 1}} < \|I_N z\|_{Y^1_{1, 1}}$. -/
theorem erratum10_lemma5_4_counterexample {ℓ N : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hN : 1 ≤ N) {m : ℤ → ℝ} (hm : IsPaperIMultiplier ℓ N m) :
    let β : ℝ := 0
    let γ : ℝ := 1
    let τ : ℝ := 1
    let T : ℝ := 1
    let I_N := paperIOpZero hℓ0 hℓ1 hN hm
    max 0 (-β / (4 * Real.pi ^ 2)) < γ ∧
    ∀ (δ' C : ℝ), 0 < δ' → 0 < C →
      ∃ (f : ℝ → HPerZero (ℓ - 2)) (z : ℝ → HPerZero ℓ),
        Continuous f ∧ (∀ t : ℝ, (f t).IsReal) ∧
        (let v := linearMildSol β γ ℓ 0 f
        IsRemainderMildSol hℓ0 β γ v z ∧
        (∀ t : ℝ, 0 ≤ t → (z t).IsReal) ∧
        yNorm 0 T (fun t ↦ I_N (v t)) = 0 ∧
        yNorm 0 T (fun t ↦ I_N (v t)) ≤ δ' ∧
        C * yNorm 0 T (fun t ↦ I_N (v t)) < yNorm τ T (fun t ↦ I_N (z t))) := by
  have hγ : max (0 : ℝ) (-(0 : ℝ) / (4 * Real.pi ^ 2)) < 1 := by simp
  have hm_low := ((isPaperIMultiplier_iff ..).1 hm).1
  set I_N := paperIOpZero hℓ0 hℓ1 hN hm
  refine ⟨hγ, fun δ' C hδ' _ ↦ ?_⟩
  obtain ⟨f₁, M_g, hf₁_cont, hf₁_real, hMg_pos, hf₁_bd, hv₁_zero, hL₁_norm_pos⟩ :=
    exists_ramp_forcing_with_nonzero_duhamel hℓ0 hℓ1
  let v₁ : ℝ → HPerZero ℓ := linearMildSol 0 1 ℓ 0 f₁
  let L₁ : HPerZero ℓ :=
    duhamelInt 0 1 ℓ 0 (fun s ↦ bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) (v₁ s)) 2
  obtain ⟨C_lin, hClin_pos, hlin⟩ := remark3_4_linfty (β := 0) (γ := 1) (ℓ := ℓ) hγ zero_le_one
  obtain ⟨η, hη_pos, C_rem, hCrem_pos, h38⟩ :=
    prop3_8_global_w_est (β := 0) (γ := 1) hℓ0 hγ zero_lt_one
  set M_v1 : ℝ := C_lin * M_g
  have hMv1_pos : 0 < M_v1 := mul_pos hClin_pos hMg_pos
  have hv₁_ybd : ∀ t : ℝ, 0 ≤ t → yNorm t 1 v₁ ≤ M_v1 := fun t ht ↦ by
    have h := hlin t ht 0 f₁ M_g hMg_pos.le hf₁_cont.continuousOn fun s _ ↦ hf₁_bd s
    simpa only [norm_zero, zero_add] using h
  set C_err : ℝ := 2 * kimKwakConst 2 le_rfl (kimKwakExp_two_le hℓ0) *
    (M_v1 + C_rem * M_v1 ^ 2) * (C_rem * M_v1 ^ 2)
  have hCerr_pos : 0 < C_err := by
    have := kimKwakConst_pos 2 le_rfl (kimKwakExp_two_le hℓ0); dsimp only [C_err]; positivity
  set ε : ℝ := min 1 (min (η / M_v1) (‖L₁.1.coeff 1‖ / (2 * C_err)))
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  let f : ℝ → HPerZero (ℓ - 2) := fun t ↦ ε • f₁ t
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hf_real : ∀ t : ℝ, (f t).IsReal := fun t ↦ (hf₁_real t).smul_real ε
  let v : ℝ → HPerZero ℓ := linearMildSol 0 1 ℓ 0 f
  have hv_eq : ∀ t : ℝ, v t = ε • v₁ t := fun t ↦ by
    dsimp only [v, v₁, f]
    rw [linearMildSol_def, linearMildSol_def]; dsimp only
    rw [map_zero, zero_add, zero_add, duhamelInt_def, duhamelInt_def,
      ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hsmul1 : invHelmholtzSubTwo ℓ (ε • f₁ s) = ε • invHelmholtzSubTwo ℓ (f₁ s) := by
      change invHelmholtzSubTwo ℓ ((ε : ℂ) • f₁ s) = (ε : ℂ) • invHelmholtzSubTwo ℓ (f₁ s)
      exact map_smul _ _ _
    have hsmul2 : bbmSemigroupOp 0 1 ℓ (t - s) (ε • invHelmholtzSubTwo ℓ (f₁ s)) =
        ε • bbmSemigroupOp 0 1 ℓ (t - s) (invHelmholtzSubTwo ℓ (f₁ s)) := by
      change bbmSemigroupOp 0 1 ℓ (t - s) ((ε : ℂ) • invHelmholtzSubTwo ℓ (f₁ s)) =
        (ε : ℂ) • bbmSemigroupOp 0 1 ℓ (t - s) (invHelmholtzSubTwo ℓ (f₁ s))
      exact map_smul _ _ _
    rw [hsmul1, hsmul2]
  have hv_c : ContinuousOn v (Set.Ici 0) := linearMildSol_continuousOn_Ici 0 hf_cont.continuousOn
  have hv_ybd : ∀ t : ℝ, 0 ≤ t → yNorm t 1 v ≤ ε * M_v1 := fun t ht ↦ by
    have hcongr : yNorm t 1 v = yNorm t 1 (fun s ↦ ε • v₁ s) := yNorm_congr fun s _ ↦ hv_eq s
    rw [hcongr, yNorm_smul, Real.norm_of_nonneg hε_pos.le]
    exact mul_le_mul_of_nonneg_left (hv₁_ybd t ht) hε_pos.le
  have hεMv1_le_η : ε * M_v1 ≤ η :=
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hMv1_pos.le).trans_eq
      (div_mul_cancel₀ η hMv1_pos.ne')
  obtain ⟨z, hz_sol, _, hz_bd, hz_real⟩ :=
    h38 v (ε * M_v1) (by positivity) hεMv1_le_η hv_c hv_ybd
  have hv_real : ∀ t : ℝ, 0 ≤ t → (v t).IsReal := fun t ht ↦
    linearMildSol_isReal ht HPerZero.isReal_zero hf_cont.continuousOn fun s _ ↦ hf_real s
  have hv_Icc_zero : yNorm 0 1 (fun t ↦ I_N (v t)) = 0 := by
    have hcongr : ∀ t ∈ Set.Icc (0 : ℝ) (0 + 1), I_N (v t) = 0 := fun t ht ↦ by
      rw [zero_add] at ht
      rw [hv_eq t]; dsimp only [v₁]; rw [hv₁_zero t ht, smul_zero, map_zero]
    rw [yNorm_congr hcongr]
    exact yNorm_zero 0 1
  have hz_c : ContinuousOn z (Set.Ici 0) := ((isRemainderMildSol_iff ..).1 hz_sol).1
  have hz_ybd : ∀ t : ℝ, 0 ≤ t → yNorm t 1 z ≤ C_rem * (ε * M_v1) ^ 2 := fun t ht ↦
    (le_add_of_nonneg_right (yNorm_nonneg _ _ _)).trans (hz_bd t ht)
  have hpt_bd : ∀ s ∈ Set.Icc (0 : ℝ) 2, ‖v s‖ ≤ ε * M_v1 ∧ ‖z s‖ ≤ C_rem * (ε * M_v1) ^ 2 :=
    fun s hs ↦ by
      by_cases hs1 : s ≤ 1
      · exact ⟨(norm_le_yNorm (hv_c.mono fun _ (hr : _ ∈ Set.Icc (0 : ℝ) (0 + 1)) ↦ hr.1)
            ⟨hs.1, by linarith⟩).trans (hv_ybd 0 le_rfl),
          (norm_le_yNorm (hz_c.mono fun _ (hr : _ ∈ Set.Icc (0 : ℝ) (0 + 1)) ↦ hr.1)
            ⟨hs.1, by linarith⟩).trans (hz_ybd 0 le_rfl)⟩
      · exact ⟨(norm_le_yNorm (hv_c.mono fun _ (hr : _ ∈ Set.Icc (1 : ℝ) (1 + 1)) ↦
            zero_le_one.trans hr.1) ⟨by linarith, by linarith [hs.2]⟩).trans (hv_ybd 1 zero_le_one),
          (norm_le_yNorm (hz_c.mono fun _ (hr : _ ∈ Set.Icc (1 : ℝ) (1 + 1)) ↦
            zero_le_one.trans hr.1) ⟨by linarith, by linarith [hs.2]⟩).trans (hz_ybd 1 zero_le_one)⟩
  have hnonlin_scale : ∀ s : ℝ,
      bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) (v s) =
        (ε ^ 2) • bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) (v₁ s) := fun s ↦ by
    rw [hv_eq s, bbmNonlin_two_eq_half_bbmBilin hℓ0, bbmNonlin_two_eq_half_bbmBilin hℓ0]
    change ((2 : ℂ)⁻¹) • bbmBilin hℓ0 ((ε : ℂ) • v₁ s) ((ε : ℂ) • v₁ s) =
      ((ε ^ 2 : ℝ) : ℂ) • (((2 : ℂ)⁻¹) • bbmBilin hℓ0 (v₁ s) (v₁ s))
    rw [bbmBilin_smul_left, bbmBilin_smul_right, smul_smul, smul_smul, smul_smul]
    congr 1; push_cast; ring
  have hL_eq : duhamelInt 0 1 ℓ 0 (fun s ↦ bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) (v s)) 2 =
      (ε ^ 2) • L₁ := by
    dsimp only [L₁]
    rw [duhamelInt_def, duhamelInt_def, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hnonlin_scale s]
    change bbmSemigroupOp 0 1 ℓ (2 - s) (((ε ^ 2 : ℝ) : ℂ) • _) =
      (((ε ^ 2 : ℝ) : ℂ) • bbmSemigroupOp 0 1 ℓ (2 - s) _)
    exact map_smul _ _ _
  have hdiff_bd : ‖z 2 + (ε ^ 2) • L₁‖ ≤ C_err * ε ^ 3 := by
    have hz2 := ((isRemainderMildSol_iff ..).1 hz_sol).2 2 (by norm_num)
    have hvc2 : ContinuousOn v (Set.Icc 0 2) :=
      hv_c.mono fun _ (hs : _ ∈ Set.Icc (0 : ℝ) 2) ↦ hs.1
    have hzc2 : ContinuousOn z (Set.Icc 0 2) :=
      hz_c.mono fun _ (hs : _ ∈ Set.Icc (0 : ℝ) 2) ↦ hs.1
    have hg1 : ContinuousOn (fun s ↦ bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) (v s + z s))
        (Set.Icc 0 2) :=
      continuousOn_bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) (hvc2.add hzc2)
    have hg2 : ContinuousOn (fun s ↦ bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) (v s))
        (Set.Icc 0 2) :=
      continuousOn_bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) hvc2
    have hsum_eq : z 2 + (ε ^ 2) • L₁ =
        duhamelInt 0 1 ℓ 0 (fun s ↦
          bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) (v s) -
            bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) (v s + z s)) 2 := by
      rw [hz2, ← hL_eq, duhamelInt_sub (by norm_num) hg2 hg1]; abel
    rw [hsum_eq]
    have hdu := norm_duhamelInt_le_exp_integral (β := 0) (γ := 1) (by norm_num : (0 : ℝ) ≤ 2)
      (hg2.sub hg1)
    have hmono : ∫ s in (0 : ℝ)..2,
        Real.exp (-bbmDecayRate 0 1 * (2 - s)) *
          ‖bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) (v s) -
            bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) (v s + z s)‖ ≤
        ∫ _ in (0 : ℝ)..2, (C_err / 2) * ε ^ 3 := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((((Real.continuous_exp.comp
          ((continuous_const.sub continuous_id).const_mul _)).continuousOn).mul
            (hg2.sub hg1).norm).intervalIntegrable_of_Icc (by norm_num))
        intervalIntegrable_const fun s hs ↦ ?_
      have hexp1 : Real.exp (-bbmDecayRate 0 1 * (2 - s)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [bbmDecayRate_pos hγ, hs.2])
      have hlip := norm_bbmNonlin_sub_le 2 le_rfl (kimKwakExp_two_le hℓ0) (v s) (v s + z s)
      rw [show v s - (v s + z s) = -z s by abel, norm_neg, pow_one] at hlip
      have hbd := hpt_bd s hs
      have hmax : max ‖v s‖ ‖v s + z s‖ ≤ ε * (M_v1 + C_rem * M_v1 ^ 2) := by
        have htri : ‖v s + z s‖ ≤ ‖v s‖ + ‖z s‖ := norm_add_le _ _
        have hε2 : ε ^ 2 ≤ ε := by nlinarith
        have hCM_nn : 0 ≤ C_rem * M_v1 ^ 2 := mul_nonneg hCrem_pos.le (sq_nonneg M_v1)
        refine max_le (by nlinarith) ?_
        have h1 : C_rem * (ε * M_v1) ^ 2 ≤ ε * (C_rem * M_v1 ^ 2) := by
          calc C_rem * (ε * M_v1) ^ 2 = ε ^ 2 * (C_rem * M_v1 ^ 2) := by ring
            _ ≤ ε * (C_rem * M_v1 ^ 2) := mul_le_mul_of_nonneg_right hε2 hCM_nn
        linarith
      have h2 : kimKwakConst 2 le_rfl (kimKwakExp_two_le hℓ0) * max ‖v s‖ ‖v s + z s‖ * ‖z s‖ ≤
          (C_err / 2) * ε ^ 3 := by
        have hkk := (kimKwakConst_pos 2 le_rfl (kimKwakExp_two_le hℓ0)).le
        have hterm1 : kimKwakConst 2 le_rfl (kimKwakExp_two_le hℓ0) * max ‖v s‖ ‖v s + z s‖ ≤
            kimKwakConst 2 le_rfl (kimKwakExp_two_le hℓ0) * (ε * (M_v1 + C_rem * M_v1 ^ 2)) :=
          mul_le_mul_of_nonneg_left hmax hkk
        have hterm2 : 0 ≤ kimKwakConst 2 le_rfl (kimKwakExp_two_le hℓ0) *
            (ε * (M_v1 + C_rem * M_v1 ^ 2)) := by positivity
        calc _ ≤ kimKwakConst 2 le_rfl (kimKwakExp_two_le hℓ0) *
              (ε * (M_v1 + C_rem * M_v1 ^ 2)) * (C_rem * (ε * M_v1) ^ 2) :=
            mul_le_mul hterm1 hbd.2 (norm_nonneg _) hterm2
          _ = (C_err / 2) * ε ^ 3 := by dsimp only [C_err]; ring
      exact (mul_le_mul_of_nonneg_right hexp1 (norm_nonneg _)).trans
        ((one_mul _).le.trans (hlip.trans h2))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact hdu.trans (hmono.trans_eq (by ring))
  have hz2_coeff_pos : 0 < ‖(z 2).1.coeff 1‖ := by
    have hcoeff_err : ‖(z 2 + (ε ^ 2) • L₁).1.coeff 1‖ ≤ ‖z 2 + (ε ^ 2) • L₁‖ := by
      have h1 := le_hasSum (hPer_hasSum_norm_sq_bessel (z 2 + (ε ^ 2) • L₁).1) 1
        fun _ _ ↦ mul_nonneg (besselWeight_rpow_nonneg _ _) (sq_nonneg _)
      have hbw1 : (1 : ℝ) ≤ besselWeight 1 ^ ℓ :=
        Real.one_le_rpow (one_le_besselWeight 1) hℓ0
      have hsq : ‖(z 2 + (ε ^ 2) • L₁).1.coeff 1‖ ^ 2 ≤ ‖z 2 + (ε ^ 2) • L₁‖ ^ 2 := by
        rw [HPerZero.norm_eq]
        nlinarith [sq_nonneg ‖(z 2 + (ε ^ 2) • L₁).1.coeff 1‖]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
    have htri : ε ^ 2 * ‖L₁.1.coeff 1‖ ≤ ‖(z 2).1.coeff 1‖ + ‖(z 2 + (ε ^ 2) • L₁).1.coeff 1‖ := by
      have hsmul : ((ε ^ 2) • L₁).1.coeff 1 = ((ε ^ 2 : ℝ) : ℂ) * L₁.1.coeff 1 := rfl
      have hadd : (z 2 + (ε ^ 2) • L₁).1.coeff 1 =
          (z 2).1.coeff 1 + ((ε ^ 2) • L₁).1.coeff 1 := rfl
      have hnorm_s : ‖((ε ^ 2) • L₁).1.coeff 1‖ = ε ^ 2 * ‖L₁.1.coeff 1‖ := by
        rw [hsmul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      rw [← hnorm_s]
      have hrev : ((ε ^ 2) • L₁).1.coeff 1 =
          (z 2 + (ε ^ 2) • L₁).1.coeff 1 - (z 2).1.coeff 1 := by
        rw [hadd]; ring
      rw [hrev]; linarith [norm_sub_le ((z 2 + (ε ^ 2) • L₁).1.coeff 1) ((z 2).1.coeff 1)]
    have hε_small : C_err * ε ≤ ‖L₁.1.coeff 1‖ / 2 := by
      have h1 : ε ≤ ‖L₁.1.coeff 1‖ / (2 * C_err) := (min_le_right _ _).trans (min_le_right _ _)
      calc C_err * ε ≤ C_err * (‖L₁.1.coeff 1‖ / (2 * C_err)) :=
            mul_le_mul_of_nonneg_left h1 hCerr_pos.le
        _ = ‖L₁.1.coeff 1‖ / 2 := by field_simp [hCerr_pos.ne']
    have h3 : C_err * ε ^ 3 ≤ ε ^ 2 * (‖L₁.1.coeff 1‖ / 2) := by
      calc C_err * ε ^ 3 = ε ^ 2 * (C_err * ε) := by ring
        _ ≤ ε ^ 2 * (‖L₁.1.coeff 1‖ / 2) := mul_le_mul_of_nonneg_left hε_small (sq_nonneg _)
    nlinarith [mul_pos (sq_pos_of_pos hε_pos) hL₁_norm_pos]
  have hIz2_pos : 0 < ‖I_N (z 2)‖ := by
    have hm1 : m 1 = 1 := hm_low 1 (by simpa using hN)
    have hc_ne : (I_N (z 2)).1.coeff 1 ≠ 0 := by
      dsimp only [I_N]; rw [coeff_paperIOpZero, hm1, Complex.ofReal_one, one_mul]
      exact norm_pos_iff.1 hz2_coeff_pos
    have hsq : 0 < ‖(I_N (z 2)).1‖ ^ 2 :=
      (mul_pos (besselWeight_rpow_pos 1 1) (sq_pos_of_pos (norm_pos_iff.2 hc_ne))).trans_le
        (le_hasSum (hPer_hasSum_norm_sq_bessel (I_N (z 2)).1) 1 fun _ _ ↦
          mul_nonneg (besselWeight_rpow_nonneg _ _) (sq_nonneg _))
    rw [HPerZero.norm_eq]; nlinarith [norm_nonneg (I_N (z 2)).1]
  have hy_Iz_pos : 0 < yNorm 1 1 (fun t ↦ I_N (z t)) :=
    hIz2_pos.trans_le <| norm_le_yNorm
      (I_N.continuous.comp_continuousOn
        (hz_c.mono fun _ (hs : _ ∈ Set.Icc (1 : ℝ) (1 + 1)) ↦ zero_le_one.trans hs.1))
      ⟨by norm_num, by norm_num⟩
  refine ⟨f, z, hf_cont, hf_real, hz_sol, hz_real hv_real, hv_Icc_zero,
    by rw [hv_Icc_zero]; exact hδ'.le, by rw [hv_Icc_zero, mul_zero]; exact hy_Iz_pos⟩

end Lemma54Erratum

end Papers.arxiv_2607_23431

end
