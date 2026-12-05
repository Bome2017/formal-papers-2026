module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Dimitrić, Đorđe Vučković,
   Milica Žigić, "An interpolation problem for extended Gevrey regularity", arXiv:2609.06258,
   https://arxiv.org/abs/2609.06258. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Extended Gevrey Weight Sequences and Auxiliary Inequalities

Formalization of the defining extended Gevrey weight sequences $M_n^{\tau,\sigma}$
($M_0^{\tau,\sigma} = 1$, $M_n^{\tau,\sigma} = n^{\tau n^\sigma}$ for $n \ge 1$,
$\tau > 0$, $\sigma > 1$), their structural growth and regularity properties, failures of
classical ultradifferentiable comparison conditions, sharp optimization estimates, and
downstream factorial/shift absorption inequalities.

## Main declarations

- **Defining weight sequence**: `Papers.arxiv_2609_06258.ExtGevrey.extGevreyWeight`,
  `extGevreyWeight_def`, `extGevreyWeight_zero`, `extGevreyWeight_one`,
  `extGevreyWeight_of_ne_zero`, `one_le_extGevreyWeight`, `extGevreyWeight_pos`,
  `extGevreyWeight_ne_zero`, `extGevreyWeight_monotone`, `extGevreyWeight_mono_tau`,
  `extGevreyWeight_mono_sigma`, `extGevreyWeight_eq_exp`, `log_extGevreyWeight`,
  `extGevreyWeight_add_tau`.
- **Extended Gevrey weight properties**: `extGevreyWeight_logConvex` (`(M.1)`),
  `extGevreyWeight_tilde_M2` (`\widetilde{(M.2)}`),
  `extGevreyWeight_tilde_M2_prime` (`\widetilde{(M.2)'}`),
  `summable_extGevreyWeight_div_succ` (`(M.3)'`),
  `tsum_ofReal_extGevreyWeight_div_succ_lt_top`.
- **Condition failures**: `not_komatsu_M2_extGevreyWeight`, `not_conditionX_extGevreyWeight`,
  `unbounded_root_ratio_extGevreyWeight`, `not_bddAbove_root_ratio_extGevreyWeight`.
- **Supremum and parameter absorption**: `rpow_div_rpow_extGevrey_le`,
  `isGreatest_rpow_div_rpow_extGevrey`, `sSup_rpow_div_rpow_extGevrey`, `extGevreyAbsorbConst`,
  `extGevreyAbsorbConst_def`, `one_le_extGevreyAbsorbConst`, `extGevreyAbsorbConst_pos`,
  `rpow_mul_extGevreyWeight_half_le`, `exists_rpow_mul_extGevreyWeight_half_le`,
  `rpow_div_extGevreyWeight_le`, `rpow_mul_extGevreyWeight_le_of_lt`.
- **Optimization and power-log bounds**: `isMaxOn_div_rpow_self`, `isGreatest_div_rpow_self`,
  `div_rpow_self_lt_of_ne`, `mul_log_le_div_exp_mul_rpow`.
- **Downstream absorption and shift helpers**: `pow_le_extGevreyWeight_absorb`,
  `factorial_le_extGevreyWeight`, `extGevreyWeight_shift_le`, `extGevreyWeight_shift_le_all`,
  `extGevreyWeight_shift_absorb`, `not_extGevreyWeight_shift_le_zero`.

## Source correspondence

Reference: `novo.tex` (`arXiv:2609.06258`).

- `\eqref{eq:the-sequence}` (`lines 124–127`): `extGevreyWeight` and basic API.
- `\label{osobineM_p_s}` (`lines 131–149`): `(M.1)` (`extGevreyWeight_logConvex`),
  `\widetilde{(M.2)}` (`extGevreyWeight_tilde_M2`), `\widetilde{(M.2)'}`
  (`extGevreyWeight_tilde_M2_prime`), `(M.3)'` (`summable_extGevreyWeight_div_succ`,
  `tsum_ofReal_extGevreyWeight_div_succ_lt_top`).
- Komatsu `(M.2)` failure (`lines 88–91, 151–158`): `not_komatsu_M2_extGevreyWeight`.
- Albano–Mughetti `\eqref{condition X}` failure (`lines 173–209`):
  `not_conditionX_extGevreyWeight`.
- Rainer–Schindl `\eqref{condition bounded}` failure (`lines 212–230`):
  `unbounded_root_ratio_extGevreyWeight`, `not_bddAbove_root_ratio_extGevreyWeight`.
- `\label{lm1}` (`lines 290–296`): `isGreatest_rpow_div_rpow_extGevrey`,
  `sSup_rpow_div_rpow_extGevrey`, `rpow_div_rpow_extGevrey_le`.
- `\eqref{jede h}` (`lines 299–303`): `extGevreyAbsorbConst`, `rpow_mul_extGevreyWeight_half_le`,
  `exists_rpow_mul_extGevreyWeight_half_le`.
- `\label{max1}` (`lines 477–479, 904–924`): `isMaxOn_div_rpow_self`,
  `isGreatest_div_rpow_self`, `div_rpow_self_lt_of_ne`.
- `\label{max2}` (`lines 481–486, 928–947`): `mul_log_le_div_exp_mul_rpow`.
-/

@[expose] public section

open Filter Set

namespace Papers.arxiv_2609_06258.ExtGevrey

/-! ### Extended Gevrey weight sequence -/

/-- Extended Gevrey weight sequence `M_n^{τ,σ}`, equal to `1` at `n = 0` and
`(n : ℝ) ^ (τ * (n : ℝ) ^ σ)` for `n ≥ 1`. -/
noncomputable def extGevreyWeight (τ σ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else (n : ℝ) ^ (τ * (n : ℝ) ^ σ)

/-- Definitional unfolding of `extGevreyWeight`. -/
theorem extGevreyWeight_def (τ σ : ℝ) (n : ℕ) :
    extGevreyWeight τ σ n = if n = 0 then 1 else (n : ℝ) ^ (τ * (n : ℝ) ^ σ) :=
  rfl

@[simp, grind =]
theorem extGevreyWeight_zero (τ σ : ℝ) : extGevreyWeight τ σ 0 = 1 := by
  simp [extGevreyWeight]

@[simp, grind =]
theorem extGevreyWeight_one (τ σ : ℝ) : extGevreyWeight τ σ 1 = 1 := by
  simp [extGevreyWeight]

/-- Explicit formula for `extGevreyWeight` at nonzero indices `n ≠ 0`. -/
theorem extGevreyWeight_of_ne_zero (τ σ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    extGevreyWeight τ σ n = (n : ℝ) ^ (τ * (n : ℝ) ^ σ) :=
  ite_eq_right hn

/-- Exponential representation `extGevreyWeight τ σ n = exp (τ * n ^ σ * log n)`. -/
theorem extGevreyWeight_eq_exp (τ σ : ℝ) (n : ℕ) :
    extGevreyWeight τ σ n = Real.exp (τ * (n : ℝ) ^ σ * Real.log n) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [extGevreyWeight_of_ne_zero τ σ hn, Real.rpow_def_of_pos hn_pos, mul_comm (Real.log n)]

/-- Logarithm identity `log (extGevreyWeight τ σ n) = τ * n ^ σ * log n`. -/
theorem log_extGevreyWeight (τ σ : ℝ) (n : ℕ) :
    Real.log (extGevreyWeight τ σ n) = τ * (n : ℝ) ^ σ * Real.log n := by
  rw [extGevreyWeight_eq_exp, Real.log_exp]

/-- Additivity in the parameter `τ`: `M_n^{τ₁ + τ₂, σ} = M_n^{τ₁, σ} * M_n^{τ₂, σ}`. -/
theorem extGevreyWeight_add_tau (τ₁ τ₂ σ : ℝ) (n : ℕ) :
    extGevreyWeight (τ₁ + τ₂) σ n = extGevreyWeight τ₁ σ n * extGevreyWeight τ₂ σ n := by
  simp only [extGevreyWeight_eq_exp, ← Real.exp_add]
  congr 1; ring

/-- Every weight `extGevreyWeight τ σ n` is at least `1` when `0 ≤ τ`. -/
theorem one_le_extGevreyWeight {τ : ℝ} (hτ : 0 ≤ τ) (σ : ℝ) (n : ℕ) :
    1 ≤ extGevreyWeight τ σ n := by
  rw [extGevreyWeight_eq_exp, Real.one_le_exp_iff]
  exact mul_nonneg (mul_nonneg hτ (Real.rpow_nonneg n.cast_nonneg σ)) (Real.log_natCast_nonneg n)

/-- Every weight `extGevreyWeight τ σ n` is strictly positive. -/
theorem extGevreyWeight_pos (τ σ : ℝ) (n : ℕ) : 0 < extGevreyWeight τ σ n := by
  rw [extGevreyWeight_eq_exp]; exact Real.exp_pos _

/-- Every weight `extGevreyWeight τ σ n` is nonzero. -/
theorem extGevreyWeight_ne_zero (τ σ : ℝ) (n : ℕ) : extGevreyWeight τ σ n ≠ 0 :=
  (extGevreyWeight_pos τ σ n).ne'

/-- The extended Gevrey weight sequence is monotone in `n` whenever `0 ≤ τ` and `0 ≤ σ`. -/
theorem extGevreyWeight_monotone {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) :
    Monotone (extGevreyWeight τ σ) := by
  intro m n hmn
  rcases eq_or_ne m 0 with rfl | hm
  · rw [extGevreyWeight_zero]; exact one_le_extGevreyWeight hτ σ n
  · have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hmn_r : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    rw [extGevreyWeight_eq_exp, extGevreyWeight_eq_exp, Real.exp_le_exp]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm_pos.le hmn_r hσ) hτ)
      (Real.log_le_log hm_pos hmn_r) (Real.log_natCast_nonneg m)
      (mul_nonneg hτ (Real.rpow_nonneg n.cast_nonneg σ))

/-- Monotonicity of `extGevreyWeight` in the parameter `τ`. -/
theorem extGevreyWeight_mono_tau {τ₁ τ₂ σ : ℝ} (hτ : τ₁ ≤ τ₂) (n : ℕ) :
    extGevreyWeight τ₁ σ n ≤ extGevreyWeight τ₂ σ n := by
  rw [extGevreyWeight_eq_exp, extGevreyWeight_eq_exp, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hτ (Real.rpow_nonneg n.cast_nonneg σ))
    (Real.log_natCast_nonneg n)

/-- Monotonicity of `extGevreyWeight` in the parameter `σ` when `0 ≤ τ`. -/
theorem extGevreyWeight_mono_sigma {τ σ₁ σ₂ : ℝ} (hτ : 0 ≤ τ) (hσ : σ₁ ≤ σ₂) (n : ℕ) :
    extGevreyWeight τ σ₁ n ≤ extGevreyWeight τ σ₂ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    rw [extGevreyWeight_eq_exp, extGevreyWeight_eq_exp, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hσ) hτ)
      (Real.log_natCast_nonneg n)

/-! ### Growth and regularity properties of `extGevreyWeight` -/

private lemma convexOn_rpow_mul_log {σ : ℝ} (hσ : 1 < σ) :
    ConvexOn ℝ (Ici 1) (fun x : ℝ ↦ x ^ σ * Real.log x) := by
  let f : ℝ → ℝ := fun x ↦ x ^ σ * Real.log x
  let f' : ℝ → ℝ := fun x ↦ x ^ (σ - 1) * (σ * Real.log x + 1)
  let f'' : ℝ → ℝ := fun x ↦ x ^ (σ - 2) * (σ * (σ - 1) * Real.log x + (2 * σ - 1))
  have hf_cont : ContinuousOn f (Ici 1) :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (zero_le_one.trans hσ.le)).mul
      (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (zero_lt_one.trans_le hx))
  have hf_deriv : ∀ x ∈ interior (Ici (1 : ℝ)),
      HasDerivWithinAt f (f' x) (interior (Ici 1)) x := by
    intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    have hx_pos : 0 < x := zero_lt_one.trans hx
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ σ) (σ * x ^ (σ - 1)) x := by
      simpa using (hasDerivAt_id x).rpow_const (p := σ) (Or.inl hx_pos.ne')
    have hmul := h1.mul (Real.hasDerivAt_log hx_pos.ne')
    have hEq : σ * x ^ (σ - 1) * Real.log x + x ^ σ * x⁻¹ = f' x := by
      simp only [f', ← div_eq_mul_inv, ← Real.rpow_sub_one hx_pos.ne']; ring
    rw [hEq] at hmul
    exact hmul.hasDerivWithinAt
  have hf'_deriv : ∀ x ∈ interior (Ici (1 : ℝ)),
      HasDerivWithinAt f' (f'' x) (interior (Ici 1)) x := by
    intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    have hx_pos : 0 < x := zero_lt_one.trans hx
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ (σ - 1)) ((σ - 1) * x ^ (σ - 2)) x := by
      have h1' := (hasDerivAt_id x).rpow_const (p := σ - 1) (Or.inl hx_pos.ne')
      rw [show σ - 1 - 1 = σ - 2 by ring] at h1'; simpa using h1'
    have h2 : HasDerivAt (fun y : ℝ ↦ σ * Real.log y + 1) (σ * x⁻¹) x := by
      simpa using ((Real.hasDerivAt_log hx_pos.ne').const_mul σ).add_const 1
    convert (h1.mul h2).hasDerivWithinAt using 1
    have hpow : x ^ (σ - 1) * x⁻¹ = x ^ (σ - 2) := by
      rw [← div_eq_mul_inv, ← Real.rpow_sub_one hx_pos.ne']; ring_nf
    simp only [f'']; rw [← hpow]; ring
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 1) hf_cont hf_deriv hf'_deriv
    fun x hx ↦ ?_
  rw [interior_Ici, mem_Ioi] at hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx.le
  exact mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans hx).le _)
    (add_nonneg (by positivity) (by linarith))

/-- Logarithmic convexity `(M.1)` of the extended Gevrey weight sequence: for `τ > 0`, `σ > 1`,
and `1 ≤ n`, `(M_n^{τ,σ})^2 ≤ M_{n-1}^{τ,σ} * M_{n+1}^{τ,σ}`. -/
theorem extGevreyWeight_logConvex {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) {n : ℕ} (hn : 1 ≤ n) :
    extGevreyWeight τ σ n ^ 2 ≤
      extGevreyWeight τ σ (n - 1) * extGevreyWeight τ σ (n + 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [extGevreyWeight_one, one_pow, Nat.sub_self, extGevreyWeight_zero, one_mul]
    exact one_le_extGevreyWeight hτ.le σ 2
  · have hconv := convexOn_rpow_mul_log hσ
    have hm1_mem : ((n - 1 : ℕ) : ℝ) ∈ Ici (1 : ℝ) := by
      rw [mem_Ici]; exact_mod_cast (by omega : 1 ≤ n - 1)
    have hp1_mem : ((n + 1 : ℕ) : ℝ) ∈ Ici (1 : ℝ) := by
      rw [mem_Ici]; exact_mod_cast (by omega : 1 ≤ n + 1)
    have hmid : (1 / 2 : ℝ) • ((n - 1 : ℕ) : ℝ) + (1 / 2 : ℝ) • ((n + 1 : ℕ) : ℝ) = (n : ℝ) := by
      rw [smul_eq_mul, smul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_add, Nat.cast_one]
      ring
    have hineq : (n : ℝ) ^ σ * Real.log (n : ℝ) ≤
        (1 / 2 : ℝ) • (((n - 1 : ℕ) : ℝ) ^ σ * Real.log ((n - 1 : ℕ) : ℝ)) +
          (1 / 2 : ℝ) • (((n + 1 : ℕ) : ℝ) ^ σ * Real.log ((n + 1 : ℕ) : ℝ)) := by
      conv_lhs => rw [← hmid]
      exact hconv.2 hm1_mem hp1_mem (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hineq
    rw [extGevreyWeight_eq_exp, extGevreyWeight_eq_exp, extGevreyWeight_eq_exp,
      ← Real.exp_nat_mul, Nat.cast_ofNat, ← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hineq hτ.le]

/-- Ultradifferentiable generalized moderate growth `\widetilde{(M.2)}` for the extended
Gevrey weight sequence: there exists `C ≥ 1` such that for all `n, m : ℕ`,
`M_{n+m}^{τ,σ} ≤ C^{n^σ + m^σ} M_n^{τ 2^{σ-1}, σ} M_m^{τ 2^{σ-1}, σ}`. -/
theorem extGevreyWeight_tilde_M2 {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) :
    ∃ C ≥ (1 : ℝ), ∀ n m : ℕ,
      extGevreyWeight τ σ (n + m) ≤
        C ^ ((n : ℝ) ^ σ + (m : ℝ) ^ σ) *
          extGevreyWeight (τ * (2 : ℝ) ^ (σ - 1)) σ n *
          extGevreyWeight (τ * (2 : ℝ) ^ (σ - 1)) σ m := by
  let c : ℝ := τ * (2 : ℝ) ^ (σ - 1) * (Real.log 2 + 1 / σ)
  have hc_nonneg : 0 ≤ c := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  refine ⟨Real.exp c, Real.one_le_exp hc_nonneg, fun n m ↦ ?_⟩
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (σ - 1) :=
    Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hσ.le)
  have hτ_le : τ ≤ τ * (2 : ℝ) ^ (σ - 1) := le_mul_of_one_le_right hτ.le h2pow
  wlog hmn : m ≤ n generalizing n m
  · simpa [add_comm, mul_assoc, mul_left_comm, mul_comm] using this m n (Nat.le_of_not_ge hmn)
  rcases eq_or_ne m 0 with rfl | hm
  · have hC_ge : 1 ≤ Real.exp c ^ ((n : ℝ) ^ σ + ((0 : ℕ) : ℝ) ^ σ) :=
      Real.one_le_rpow (Real.one_le_exp hc_nonneg) (by positivity)
    simpa [extGevreyWeight_zero] using
      (extGevreyWeight_mono_tau hτ_le n).trans
        (le_mul_of_one_le_left (extGevreyWeight_pos _ _ _).le hC_ge)
  · have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le hm_pos (Nat.cast_le.mpr hmn)
    have hadd_rpow : ((n + m : ℕ) : ℝ) ^ σ ≤
        (2 : ℝ) ^ (σ - 1) * ((n : ℝ) ^ σ + (m : ℝ) ^ σ) := by
      exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow (n : NNReal) (m : NNReal) hσ.le
    have hlog_add : Real.log ((n + m : ℕ) : ℝ) ≤ Real.log 2 + Real.log n := by
      calc Real.log ((n + m : ℕ) : ℝ)
          ≤ Real.log (2 * (n : ℝ)) :=
            Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n + m ≤ 2 * n))
        _ = Real.log 2 + Real.log n := Real.log_mul two_ne_zero hn_pos.ne'
    have hlog_div : (m : ℝ) ^ σ * Real.log n ≤
        (m : ℝ) ^ σ * Real.log m + ((n : ℝ) ^ σ + (m : ℝ) ^ σ) / σ := by
      have hdiv_log : Real.log ((n : ℝ) / m) ≤ (n : ℝ) ^ σ / ((m : ℝ) ^ σ * σ) := by
        have h1 := Real.log_le_rpow_div (x := (n : ℝ) / m) (by positivity) hσ_pos
        rwa [Real.div_rpow hn_pos.le hm_pos.le, div_div] at h1
      have hlog_n : Real.log n = Real.log m + Real.log ((n : ℝ) / m) := by
        rw [← Real.log_mul hm_pos.ne' (div_ne_zero hn_pos.ne' hm_pos.ne'),
          mul_div_cancel₀ _ hm_pos.ne']
      have hmσ_pos : 0 < (m : ℝ) ^ σ := Real.rpow_pos_of_pos hm_pos σ
      have h2 : (m : ℝ) ^ σ * Real.log ((n : ℝ) / m) ≤ (n : ℝ) ^ σ / σ := by
        calc (m : ℝ) ^ σ * Real.log ((n : ℝ) / m)
            ≤ (m : ℝ) ^ σ * ((n : ℝ) ^ σ / ((m : ℝ) ^ σ * σ)) :=
              mul_le_mul_of_nonneg_left hdiv_log hmσ_pos.le
          _ = (n : ℝ) ^ σ / σ := by field_simp
      have hmσ_div : 0 ≤ (m : ℝ) ^ σ / σ := div_nonneg hmσ_pos.le hσ_pos.le
      rw [hlog_n, mul_add]; linarith [add_div ((n : ℝ) ^ σ) ((m : ℝ) ^ σ) σ]
    have hstep1 : τ * ((n + m : ℕ) : ℝ) ^ σ * Real.log ((n + m : ℕ) : ℝ) ≤
        τ * ((2 : ℝ) ^ (σ - 1) * ((n : ℝ) ^ σ + (m : ℝ) ^ σ)) * (Real.log 2 + Real.log n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hadd_rpow hτ.le) hlog_add
        (Real.log_natCast_nonneg (n + m)) (by positivity)
    have h2τ_nonneg : 0 ≤ τ * (2 : ℝ) ^ (σ - 1) := by positivity
    rw [extGevreyWeight_eq_exp, extGevreyWeight_eq_exp, extGevreyWeight_eq_exp, ← Real.exp_mul,
      ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    calc τ * ((n + m : ℕ) : ℝ) ^ σ * Real.log ((n + m : ℕ) : ℝ)
        ≤ τ * ((2 : ℝ) ^ (σ - 1) * ((n : ℝ) ^ σ + (m : ℝ) ^ σ)) *
            (Real.log 2 + Real.log n) := hstep1
      _ = τ * (2 : ℝ) ^ (σ - 1) * Real.log 2 * ((n : ℝ) ^ σ + (m : ℝ) ^ σ) +
            τ * (2 : ℝ) ^ (σ - 1) * (n : ℝ) ^ σ * Real.log n +
            τ * (2 : ℝ) ^ (σ - 1) * ((m : ℝ) ^ σ * Real.log n) := by ring
      _ ≤ τ * (2 : ℝ) ^ (σ - 1) * Real.log 2 * ((n : ℝ) ^ σ + (m : ℝ) ^ σ) +
            τ * (2 : ℝ) ^ (σ - 1) * (n : ℝ) ^ σ * Real.log n +
            τ * (2 : ℝ) ^ (σ - 1) *
              ((m : ℝ) ^ σ * Real.log m + ((n : ℝ) ^ σ + (m : ℝ) ^ σ) / σ) := by gcongr
      _ = c * ((n : ℝ) ^ σ + (m : ℝ) ^ σ) +
            τ * (2 : ℝ) ^ (σ - 1) * (n : ℝ) ^ σ * Real.log n +
            τ * (2 : ℝ) ^ (σ - 1) * (m : ℝ) ^ σ * Real.log m := by simp only [c]; ring

/-- Generalized differentiation stability `\widetilde{(M.2)'}` for the extended Gevrey weight
sequence: there exists `C ≥ 1` such that `M_{n+1}^{τ,σ} ≤ C^{n^σ} M_n^{τ,σ}` for all `n`. -/
theorem extGevreyWeight_tilde_M2_prime {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) :
    ∃ C ≥ (1 : ℝ), ∀ n : ℕ,
      extGevreyWeight τ σ (n + 1) ≤ C ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n := by
  let c : ℝ := τ * (σ * (2 : ℝ) ^ (σ - 1) + 1)
  have hc_nonneg : 0 ≤ c := by positivity
  refine ⟨Real.exp c, Real.one_le_exp hc_nonneg, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (zero_lt_one.trans hσ).ne']
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    have hdiff_rpow : ((n + 1 : ℕ) : ℝ) ^ σ - (n : ℝ) ^ σ ≤
        σ * (2 : ℝ) ^ (σ - 1) * (n : ℝ) ^ (σ - 1) := by
      have hmvt := (convex_Icc (n : ℝ) (n + 1)).image_sub_le_mul_sub_of_deriv_le
        (f := fun x : ℝ ↦ x ^ σ) (C := σ * (2 : ℝ) ^ (σ - 1) * (n : ℝ) ^ (σ - 1))
        (Real.differentiable_rpow_const hσ.le).continuous.continuousOn
        (Real.differentiable_rpow_const hσ.le).differentiableOn
        (fun x hx ↦ ?_) (n : ℝ) (left_mem_Icc.mpr (by linarith))
        (n + 1 : ℝ) (right_mem_Icc.mpr (by linarith)) (by linarith)
      · simpa [Nat.cast_add, Nat.cast_one] using hmvt
      · rw [interior_Icc] at hx
        rw [Real.deriv_rpow_const]
        have hx_pos : 0 ≤ x := by linarith [hx.1]
        have hx_le : x ≤ 2 * (n : ℝ) := by linarith [hx.2, hn1]
        calc σ * x ^ (σ - 1)
            ≤ σ * (2 * (n : ℝ)) ^ (σ - 1) := by gcongr
          _ = σ * (2 : ℝ) ^ (σ - 1) * (n : ℝ) ^ (σ - 1) := by
              rw [Real.mul_rpow two_pos.le hn_pos.le]; ring
    have hlog_succ : Real.log ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        Real.log_le_sub_one_of_pos (x := ((n + 1 : ℕ) : ℝ)) (by positivity)
    have hlog_diff : Real.log ((n + 1 : ℕ) : ℝ) - Real.log n ≤ 1 := by
      rw [← Real.log_div (by positivity) hn_pos.ne']
      have hdiv : ((n + 1 : ℕ) : ℝ) / n = 1 + 1 / (n : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, add_div, div_self hn_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (x := ((n + 1 : ℕ) : ℝ) / n) (by positivity)
      rw [hdiv] at h1 ⊢
      linarith [div_le_one_of_le₀ hn1 hn_pos.le]
    have hterm1 : (((n + 1 : ℕ) : ℝ) ^ σ - (n : ℝ) ^ σ) * Real.log ((n + 1 : ℕ) : ℝ) ≤
        σ * (2 : ℝ) ^ (σ - 1) * (n : ℝ) ^ σ := by
      calc (((n + 1 : ℕ) : ℝ) ^ σ - (n : ℝ) ^ σ) * Real.log ((n + 1 : ℕ) : ℝ)
          ≤ (σ * (2 : ℝ) ^ (σ - 1) * (n : ℝ) ^ (σ - 1)) * (n : ℝ) :=
            mul_le_mul hdiff_rpow hlog_succ (Real.log_natCast_nonneg (n + 1)) (by positivity)
        _ = σ * (2 : ℝ) ^ (σ - 1) * (n : ℝ) ^ σ := by
            rw [mul_assoc, ← Real.rpow_add_one hn_pos.ne', sub_add_cancel]
    have hterm2 : (n : ℝ) ^ σ * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n) ≤ (n : ℝ) ^ σ := by
      simpa using mul_le_mul_of_nonneg_left hlog_diff (Real.rpow_nonneg hn_pos.le σ)
    have hexp_bound : ((n + 1 : ℕ) : ℝ) ^ σ * Real.log ((n + 1 : ℕ) : ℝ) -
        (n : ℝ) ^ σ * Real.log n ≤ (σ * (2 : ℝ) ^ (σ - 1) + 1) * (n : ℝ) ^ σ := by linarith
    rw [extGevreyWeight_eq_exp, extGevreyWeight_eq_exp, ← Real.exp_mul, ← Real.exp_add,
      Real.exp_le_exp]
    have hmul := mul_le_mul_of_nonneg_left hexp_bound hτ.le
    simp only [c]; linarith

/-- Non-quasianalyticity `(M.3)'`: the series `∑' n, M_n^{τ,σ} / M_{n+1}^{τ,σ}` converges
whenever `τ > 0` and `σ > 1`. -/
theorem summable_extGevreyWeight_div_succ {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ extGevreyWeight τ σ n / extGevreyWeight τ σ (n + 1)) := by
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  have htend : Tendsto (fun n : ℕ ↦ τ * σ * (n : ℝ) ^ (σ - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hσ)).comp tendsto_natCast_atTop_atTop
      |>.const_mul_atTop (mul_pos hτ hσ_pos)
  obtain ⟨N, hN⟩ := (htend.eventually_ge_atTop 2).exists_forall_of_atTop
  have hbound : ∀ n : ℕ, 1 ≤ n → N ≤ n →
      extGevreyWeight τ σ n / extGevreyWeight τ σ (n + 1) ≤ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    intro n hn1 hnN
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hbern : (n : ℝ) ^ σ + σ * (n : ℝ) ^ (σ - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ σ := by
      have h1 := one_add_mul_self_le_rpow_one_add (s := (n : ℝ)⁻¹)
        (by linarith [inv_nonneg.mpr hn_pos.le]) hσ.le
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hn_pos σ).le
      have hl : (n : ℝ) ^ σ * (1 + σ * (n : ℝ)⁻¹) = (n : ℝ) ^ σ + σ * (n : ℝ) ^ (σ - 1) := by
        rw [mul_add, mul_one, mul_left_comm, ← div_eq_mul_inv, ← Real.rpow_sub_one hn_pos.ne']
      have hr : (n : ℝ) ^ σ * (1 + (n : ℝ)⁻¹) ^ σ = ((n + 1 : ℕ) : ℝ) ^ σ := by
        rw [← Real.mul_rpow hn_pos.le (by positivity), mul_add, mul_one,
          mul_inv_cancel₀ hn_pos.ne', Nat.cast_add, Nat.cast_one]
      rwa [hl, hr] at h2
    have hlog_le : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n)
    have hlog_n1 : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg (n + 1)
    have hdiff_log : 2 * Real.log ((n + 1 : ℕ) : ℝ) ≤
        τ * ((n + 1 : ℕ) : ℝ) ^ σ * Real.log ((n + 1 : ℕ) : ℝ) -
          τ * (n : ℝ) ^ σ * Real.log n := by
      calc 2 * Real.log ((n + 1 : ℕ) : ℝ)
          ≤ (τ * σ * (n : ℝ) ^ (σ - 1)) * Real.log ((n + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (hN n hnN) hlog_n1
        _ ≤ τ * (((n + 1 : ℕ) : ℝ) ^ σ - (n : ℝ) ^ σ) * Real.log ((n + 1 : ℕ) : ℝ) := by
            have hle : σ * (n : ℝ) ^ (σ - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ σ - (n : ℝ) ^ σ := by linarith
            simpa [mul_assoc] using
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hτ.le) hlog_n1
        _ = τ * ((n + 1 : ℕ) : ℝ) ^ σ * Real.log ((n + 1 : ℕ) : ℝ) -
              τ * (n : ℝ) ^ σ * Real.log ((n + 1 : ℕ) : ℝ) := by ring
        _ ≤ τ * ((n + 1 : ℕ) : ℝ) ^ σ * Real.log ((n + 1 : ℕ) : ℝ) -
              τ * (n : ℝ) ^ σ * Real.log n := by gcongr
    have hpow2 : (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ =
        Real.exp (-(2 * Real.log ((n + 1 : ℕ) : ℝ))) := by
      rw [Real.exp_neg, show (2 : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) =
          ((2 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) by norm_num,
        ← Real.log_pow, Real.exp_log (pow_pos (by positivity) 2)]
    rw [extGevreyWeight_eq_exp, extGevreyWeight_eq_exp, ← Real.exp_sub, hpow2, Real.exp_le_exp]
    linarith
  have hp2 : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.mpr one_lt_two)
  rw [← summable_nat_add_iff (N + 1)]
  exact Summable.of_nonneg_of_le
    (fun n ↦ div_nonneg (extGevreyWeight_pos _ _ _).le (extGevreyWeight_pos _ _ _).le)
    (fun n ↦ hbound (n + (N + 1)) (by omega) (by omega))
    ((summable_nat_add_iff (N + 1)).2 hp2)

/-- Extended-real finiteness formulation of `(M.3)'`: the extended nonnegative series
`∑' n, ENNReal.ofReal (M_n^{τ,σ} / M_{n+1}^{τ,σ})` is strictly less than `⊤`. -/
theorem tsum_ofReal_extGevreyWeight_div_succ_lt_top {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) :
    ∑' n : ℕ, ENNReal.ofReal (extGevreyWeight τ σ n / extGevreyWeight τ σ (n + 1)) < ⊤ := by
  let f : ℕ → NNReal := fun n ↦ ⟨extGevreyWeight τ σ n / extGevreyWeight τ σ (n + 1),
    div_nonneg (extGevreyWeight_pos _ _ _).le (extGevreyWeight_pos _ _ _).le⟩
  have hf : Summable f := NNReal.summable_coe.mp (summable_extGevreyWeight_div_succ hτ hσ)
  have hEq : (fun n : ℕ ↦ ENNReal.ofReal (extGevreyWeight τ σ n / extGevreyWeight τ σ (n + 1))) =
      fun n : ℕ ↦ (f n : ENNReal) := funext fun n ↦ ENNReal.ofReal_coe_nnreal (p := f n)
  rw [hEq]
  exact lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mpr hf)

/-! ### Failures of classical ultradifferentiable weight conditions -/

/-- The extended Gevrey weight sequence fails Komatsu's moderate growth condition `(M.2)` for all
`τ > 0` and `σ > 1`. -/
theorem not_komatsu_M2_extGevreyWeight {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) :
    ¬ ∃ C > (0 : ℝ), ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      extGevreyWeight τ σ (n + m) ≤
        C ^ (n + m + 1) * extGevreyWeight τ σ n * extGevreyWeight τ σ m := by
  rintro ⟨C, hC, hM2⟩
  have h2σ : (2 : ℝ) < (2 : ℝ) ^ σ := Real.self_lt_rpow_of_one_lt one_lt_two hσ
  have hc_pos : 0 < τ * ((2 : ℝ) ^ σ - 2) := mul_pos hτ (sub_pos.mpr h2σ)
  let K : ℝ := 3 * max (Real.log C) 1
  have htend : Tendsto (fun n : ℕ ↦ τ * ((2 : ℝ) ^ σ - 2) * (n : ℝ) ^ (σ - 1) * Real.log 2)
      atTop atTop :=
    (((tendsto_rpow_atTop (sub_pos.mpr hσ)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      hc_pos).atTop_mul_const (Real.log_pos one_lt_two)
  obtain ⟨n, hn2, hlarge⟩ := ((eventually_ge_atTop 2).and (htend.eventually_gt_atTop K)).exists
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hC_pos : 0 < C ^ (n + n + 1) := pow_pos hC _
  have hlog := Real.log_le_log (extGevreyWeight_pos τ σ (n + n)) (hM2 n n (by omega) (by omega))
  rw [Real.log_mul (mul_pos hC_pos (extGevreyWeight_pos τ σ n)).ne'
      (extGevreyWeight_pos τ σ n).ne',
    Real.log_mul hC_pos.ne' (extGevreyWeight_pos τ σ n).ne',
    Real.log_pow, log_extGevreyWeight, log_extGevreyWeight] at hlog
  have h2n_rpow : ((n + n : ℕ) : ℝ) ^ σ = (2 : ℝ) ^ σ * (n : ℝ) ^ σ := by
    rw [show ((n + n : ℕ) : ℝ) = 2 * (n : ℝ) by push_cast; ring,
      Real.mul_rpow two_pos.le hn_pos.le]
  have hC_bound : ((n + n + 1 : ℕ) : ℝ) * Real.log C ≤ K * (n : ℝ) := by
    have h1 : ((n + n + 1 : ℕ) : ℝ) * Real.log C ≤
        ((n + n + 1 : ℕ) : ℝ) * max (Real.log C) 1 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have h2 : ((n + n + 1 : ℕ) : ℝ) * max (Real.log C) 1 ≤
        (3 * (n : ℝ)) * max (Real.log C) 1 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n + n + 1 ≤ 3 * n)) (by positivity)
    linarith [h1, h2, show K * (n : ℝ) = (3 * (n : ℝ)) * max (Real.log C) 1 from by simp [K]; ring]
  have hlhs : τ * (2 ^ σ * (n : ℝ) ^ σ) * Real.log n ≤
      τ * ((n + n : ℕ) : ℝ) ^ σ * Real.log ((n + n : ℕ) : ℝ) := by
    rw [← h2n_rpow]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log hn_pos (by exact_mod_cast (by omega : n ≤ n + n))) (by positivity)
  rw [h2n_rpow] at hlhs hlog
  push_cast at hlhs hlog hC_bound
  have hdiff : τ * ((2 : ℝ) ^ σ - 2) * (n : ℝ) ^ σ * Real.log n ≤ K * (n : ℝ) := by linarith
  have hlow : τ * ((2 : ℝ) ^ σ - 2) * (n : ℝ) ^ (σ - 1) * Real.log 2 * (n : ℝ) ≤ K * (n : ℝ) := by
    have hrpow_eq : (n : ℝ) ^ (σ - 1) * (n : ℝ) = (n : ℝ) ^ σ := by
      rw [← Real.rpow_add_one hn_pos.ne', sub_add_cancel]
    calc τ * ((2 : ℝ) ^ σ - 2) * (n : ℝ) ^ (σ - 1) * Real.log 2 * (n : ℝ)
        = τ * ((2 : ℝ) ^ σ - 2) * (n : ℝ) ^ σ * Real.log 2 := by rw [← hrpow_eq]; ring
      _ ≤ τ * ((2 : ℝ) ^ σ - 2) * (n : ℝ) ^ σ * Real.log n :=
          mul_le_mul_of_nonneg_left (Real.log_le_log two_pos (by exact_mod_cast hn2))
            (by positivity)
      _ ≤ K * (n : ℝ) := hdiff
  exact absurd (le_of_mul_le_mul_right hlow hn_pos) (not_le_of_gt hlarge)

/-- The extended Gevrey weight sequence fails Albano–Mughetti's condition `(X)` for all
`τ > 0` and `σ > 1`. -/
theorem not_conditionX_extGevreyWeight {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) :
    ¬ ∃ m₀ : ℕ, ∀ i j k : ℕ, m₀ < i → m₀ < k → i < j → (j : ℝ) / i < k →
      extGevreyWeight τ σ j ≤
        extGevreyWeight τ σ k ^ ((j : ℝ) / k) * extGevreyWeight τ σ i ^ ((j : ℝ) / i) := by
  rintro ⟨m₀, hX⟩
  have htend : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (σ - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hσ)).comp tendsto_natCast_atTop_atTop
  obtain ⟨m, hm_ge, hlarge⟩ :=
    ((eventually_ge_atTop (max 2 (m₀ + 1))).and (htend.eventually_gt_atTop ((2 : ℝ) ^ σ))).exists
  have hm2 : 2 ≤ m := (le_max_left _ _).trans hm_ge
  have hm_gt : m₀ < m := Nat.lt_of_succ_le ((le_max_right _ _).trans hm_ge)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hjik : ((m ^ 2 : ℕ) : ℝ) / m < ((m + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, sq, mul_div_cancel_right₀ _ hm_pos.ne']
    exact_mod_cast Nat.lt_succ_self m
  have hineq := hX m (m ^ 2) (m + 1) hm_gt (hm_gt.trans (Nat.lt_succ_self m)) (by nlinarith) hjik
  have hlog := Real.log_le_log (extGevreyWeight_pos τ σ (m ^ 2)) hineq
  rw [Real.log_mul (Real.rpow_pos_of_pos (extGevreyWeight_pos _ _ _) _).ne'
      (Real.rpow_pos_of_pos (extGevreyWeight_pos _ _ _) _).ne',
    Real.log_rpow (extGevreyWeight_pos _ _ _), Real.log_rpow (extGevreyWeight_pos _ _ _),
    log_extGevreyWeight, log_extGevreyWeight, log_extGevreyWeight] at hlog
  have hdiv_rpow : ∀ a : ℕ, 1 ≤ a →
      ((m ^ 2 : ℕ) : ℝ) / a * (τ * (a : ℝ) ^ σ * Real.log a) =
        τ * ((m ^ 2 : ℕ) : ℝ) * ((a : ℝ) ^ (σ - 1) * Real.log a) := by
    intro a ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    rw [show (a : ℝ) ^ σ = (a : ℝ) ^ (σ - 1) * (a : ℝ) from
      by rw [← Real.rpow_add_one ha_pos.ne', sub_add_cancel]]
    field_simp
  have hj_eq : τ * ((m ^ 2 : ℕ) : ℝ) ^ σ * Real.log ((m ^ 2 : ℕ) : ℝ) =
      τ * ((m ^ 2 : ℕ) : ℝ) * (((m ^ 2 : ℕ) : ℝ) ^ (σ - 1) * Real.log ((m ^ 2 : ℕ) : ℝ)) := by
    have hm2_pos : (0 : ℝ) < ((m ^ 2 : ℕ) : ℝ) := by positivity
    rw [show ((m ^ 2 : ℕ) : ℝ) ^ σ = ((m ^ 2 : ℕ) : ℝ) * ((m ^ 2 : ℕ) : ℝ) ^ (σ - 1) from
      by rw [← Real.rpow_one_add' (y := σ - 1) hm2_pos.le (by linarith), add_sub_cancel]]
    ring
  rw [hj_eq, hdiv_rpow (m + 1) (by omega), hdiv_rpow m (by omega), ← mul_add] at hlog
  have hcoeff_pos : 0 < τ * ((m ^ 2 : ℕ) : ℝ) :=
    mul_pos hτ (by exact_mod_cast pow_pos (by omega : 0 < m) 2)
  have hreduced := le_of_mul_le_mul_left hlog hcoeff_pos
  have hlhs : ((m ^ 2 : ℕ) : ℝ) ^ (σ - 1) * Real.log ((m ^ 2 : ℕ) : ℝ) =
      2 * (m : ℝ) ^ (σ - 1) * (m : ℝ) ^ (σ - 1) * Real.log m := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, sq, Real.mul_rpow hm_pos.le hm_pos.le]; ring_nf
  have hm1_le_2m : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ 2 * m)
  have hpow_le : ((m + 1 : ℕ) : ℝ) ^ (σ - 1) ≤ (2 : ℝ) ^ (σ - 1) * (m : ℝ) ^ (σ - 1) := by
    rw [← Real.mul_rpow two_pos.le hm_pos.le]
    exact Real.rpow_le_rpow hm1_pos.le hm1_le_2m (sub_nonneg.mpr hσ.le)
  have hlog_le : Real.log ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.log m := by
    have hlog2m : Real.log 2 ≤ Real.log m := Real.log_le_log two_pos (by exact_mod_cast hm2)
    calc Real.log ((m + 1 : ℕ) : ℝ)
        ≤ Real.log (2 * (m : ℝ)) := Real.log_le_log hm1_pos hm1_le_2m
      _ = Real.log 2 + Real.log m := Real.log_mul two_ne_zero hm_pos.ne'
      _ ≤ 2 * Real.log m := by linarith
  have h2pow_split : (2 : ℝ) ^ σ = 2 * (2 : ℝ) ^ (σ - 1) := by
    rw [← Real.rpow_one_add' (y := σ - 1) two_pos.le (by linarith), add_sub_cancel]
  have hterm1 : ((m + 1 : ℕ) : ℝ) ^ (σ - 1) * Real.log ((m + 1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ σ * (m : ℝ) ^ (σ - 1) * Real.log m := by
    have h1 := mul_le_mul hpow_le hlog_le (Real.log_natCast_nonneg _) (by positivity)
    rw [h2pow_split]; linarith
  have hterm2 : (m : ℝ) ^ (σ - 1) * Real.log m ≤ (2 : ℝ) ^ σ * (m : ℝ) ^ (σ - 1) * Real.log m := by
    have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ σ := Real.one_le_rpow one_le_two (zero_le_one.trans hσ.le)
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right h2_ge
      (mul_nonneg (Real.rpow_nonneg hm_pos.le _) (Real.log_natCast_nonneg m))
  have hfactor_pos : 0 < 2 * (m : ℝ) ^ (σ - 1) * Real.log m := by
    have hlogm : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    positivity
  have hfinal' : (m : ℝ) ^ (σ - 1) * (2 * (m : ℝ) ^ (σ - 1) * Real.log m) ≤
      (2 : ℝ) ^ σ * (2 * (m : ℝ) ^ (σ - 1) * Real.log m) := by linarith
  exact absurd (le_of_mul_le_mul_right hfinal' hfactor_pos) (not_le_of_gt hlarge)

/-- Along any geometric sequence `d n = L ^ n * d₀` (`L > 1`, `d₀ ≥ 1`), the root-weight ratios
`(M_{d_{n+1}}^{τ,σ})^{1 / d_{n+1}} / (M_{d_n}^{τ,σ})^{1 / d_n}` diverge to `+∞`. -/
theorem unbounded_root_ratio_extGevreyWeight {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ)
    {L d₀ : ℕ} (hL : 1 < L) (hd₀ : 1 ≤ d₀) :
    let d : ℕ → ℕ := fun n ↦ L ^ n * d₀
    let m : ℕ → ℝ := fun n ↦ (extGevreyWeight τ σ n) ^ ((n : ℝ)⁻¹)
    Tendsto (fun n ↦ m (d (n + 1)) / m (d n)) atTop atTop := by
  intro d m
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hL_gt1 : (1 : ℝ) < (L : ℝ) := Nat.one_lt_cast.mpr hL
  have hL_rpow_gt1 : (1 : ℝ) < (L : ℝ) ^ (σ - 1) :=
    Real.one_lt_rpow hL_gt1 (sub_pos.mpr hσ)
  have hm_formula : ∀ k : ℕ, 1 ≤ k → m k = (k : ℝ) ^ (τ * (k : ℝ) ^ (σ - 1)) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    simp only [m, extGevreyWeight_of_ne_zero τ σ (Nat.pos_iff_ne_zero.mp hk)]
    rw [← Real.rpow_mul hk_pos.le, mul_assoc, ← div_eq_mul_inv, ← Real.rpow_sub_one hk_pos.ne']
  have hd_ge1 : ∀ n : ℕ, 1 ≤ d n := fun n ↦ Nat.mul_pos (pow_pos (by omega) n) hd₀
  have hratio_eq : ∀ n : ℕ, m (d (n + 1)) / m (d n) =
      (L : ℝ) ^ (τ * ((d (n + 1) : ℕ) : ℝ) ^ (σ - 1)) *
        ((d n : ℕ) : ℝ) ^ (τ * ((L : ℝ) ^ (σ - 1) - 1) * ((d n : ℕ) : ℝ) ^ (σ - 1)) := by
    intro n
    have hdn_pos : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.mpr (hd_ge1 n)
    have hd_succ : ((d (n + 1) : ℕ) : ℝ) = (L : ℝ) * (d n : ℝ) := by simp [d, pow_succ]; ring
    rw [hm_formula (d (n + 1)) (hd_ge1 (n + 1)), hm_formula (d n) (hd_ge1 n), hd_succ,
      Real.mul_rpow hL_pos.le hdn_pos.le, div_eq_mul_inv, mul_assoc,
      ← Real.rpow_neg hdn_pos.le, ← Real.rpow_add hdn_pos, Real.mul_rpow hL_pos.le hdn_pos.le]
    congr 2; ring
  have htend_d : Tendsto (fun n : ℕ ↦ (d (n + 1) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_)
      ((tendsto_pow_atTop_atTop_of_one_lt hL_gt1).comp (tendsto_add_atTop_nat 1))
    simp only [d, Function.comp_apply, Nat.cast_mul, Nat.cast_pow]
    exact le_mul_of_one_le_right (pow_nonneg hL_pos.le _) (Nat.one_le_cast.mpr hd₀)
  have htend_lead :
      Tendsto (fun n : ℕ ↦ (L : ℝ) ^ (τ * ((d (n + 1) : ℕ) : ℝ) ^ (σ - 1))) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one (L : ℝ) hL_gt1).comp
      (((tendsto_rpow_atTop (sub_pos.mpr hσ)).comp htend_d).const_mul_atTop hτ)
  refine tendsto_atTop_mono (fun n ↦ ?_) htend_lead
  rw [hratio_eq n]
  refine le_mul_of_one_le_right (Real.rpow_pos_of_pos hL_pos _).le ?_
  refine Real.one_le_rpow (Nat.one_le_cast.mpr (hd_ge1 n)) ?_
  exact mul_nonneg (mul_nonneg hτ.le (sub_nonneg.mpr hL_rpow_gt1.le))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Along any geometric sequence `d n = L ^ n * d₀` (`L > 1`, `d₀ ≥ 1`), the root-weight ratios
fail Rainer–Schindl's boundedness condition. -/
theorem not_bddAbove_root_ratio_extGevreyWeight {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ)
    {L d₀ : ℕ} (hL : 1 < L) (hd₀ : 1 ≤ d₀) :
    let d : ℕ → ℕ := fun n ↦ L ^ n * d₀
    let m : ℕ → ℝ := fun n ↦ (extGevreyWeight τ σ n) ^ ((n : ℝ)⁻¹)
    ¬ BddAbove (Set.range fun n ↦ m (d (n + 1)) / m (d n)) :=
  not_bddAbove_of_tendsto_atTop (unbounded_root_ratio_extGevreyWeight hτ hσ hL hd₀)

/-! ### Sharp supremum and parameter absorption inequalities -/

/-- Pointwise bound `h ^ (ρ ^ σ) / ρ ^ (τ * ρ ^ σ) ≤ exp (τ / (σ * e) * h ^ (σ / τ))`
for `h > 0`, `τ > 0`, `σ > 1`, and `ρ > 0`. -/
theorem rpow_div_rpow_extGevrey_le {h τ σ ρ : ℝ} (hh : 0 < h) (hτ : 0 < τ) (hσ : 1 < σ)
    (hρ : 0 < ρ) :
    h ^ (ρ ^ σ) / ρ ^ (τ * ρ ^ σ) ≤ Real.exp (τ / (σ * Real.exp 1) * h ^ (σ / τ)) := by
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  let s : ℝ := ρ ^ σ / h ^ (σ / τ)
  have hs_pos : 0 < s := by positivity
  have hs_mul_log : -(Real.exp 1)⁻¹ ≤ s * Real.log s := by
    have h1 := Real.one_sub_inv_le_log_of_pos (mul_pos (Real.exp_pos 1) hs_pos)
    rw [Real.log_mul (Real.exp_pos 1).ne' hs_pos.ne', Real.log_exp] at h1
    have h2 : -(Real.exp 1 * s)⁻¹ ≤ Real.log s := by linarith
    calc -(Real.exp 1)⁻¹
        = s * -(Real.exp 1 * s)⁻¹ := by
          rw [mul_neg, mul_inv, mul_comm (Real.exp 1)⁻¹, ← mul_assoc,
            mul_inv_cancel₀ hs_pos.ne', one_mul]
      _ ≤ s * Real.log s := mul_le_mul_of_nonneg_left h2 hs_pos.le
  have hlogs : Real.log s = (σ / τ) * (τ * Real.log ρ - Real.log h) := by
    simp only [s]
    rw [Real.log_div (Real.rpow_pos_of_pos hρ σ).ne' (Real.rpow_pos_of_pos hh _).ne',
      Real.log_rpow hρ, Real.log_rpow hh]
    field_simp
  have hρ_pow : ρ ^ σ = h ^ (σ / τ) * s := by
    simp only [s]; rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hh _).ne']
  have hlog_lhs : Real.log (h ^ (ρ ^ σ) / ρ ^ (τ * ρ ^ σ)) =
      -(τ / σ * h ^ (σ / τ)) * (s * Real.log s) := by
    rw [Real.log_div (Real.rpow_pos_of_pos hh _).ne' (Real.rpow_pos_of_pos hρ _).ne',
      Real.log_rpow hh, Real.log_rpow hρ, hlogs, hρ_pow]
    field_simp; ring
  rw [← Real.exp_log (div_pos (Real.rpow_pos_of_pos hh _) (Real.rpow_pos_of_pos hρ _)),
    Real.exp_le_exp, hlog_lhs]
  have hcoeff_nonneg : 0 ≤ τ / σ * h ^ (σ / τ) := by positivity
  calc -(τ / σ * h ^ (σ / τ)) * (s * Real.log s)
      ≤ -(τ / σ * h ^ (σ / τ)) * (-(Real.exp 1)⁻¹) := by
        simpa [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left hs_mul_log hcoeff_nonneg)
    _ = τ / (σ * Real.exp 1) * h ^ (σ / τ) := by
        rw [neg_mul, mul_neg, neg_neg, div_mul_eq_mul_div, div_mul_eq_div_div, div_eq_mul_inv]
        ring

/-- Maximum attainment on `(0, ∞)` of `ρ ↦ h ^ (ρ ^ σ) / ρ ^ (τ * ρ ^ σ)` at
`exp (τ / (σ * e) * h ^ (σ / τ))`. -/
theorem isGreatest_rpow_div_rpow_extGevrey {h τ σ : ℝ} (hh : 0 < h) (hτ : 0 < τ) (hσ : 1 < σ) :
    IsGreatest ((fun ρ : ℝ ↦ h ^ (ρ ^ σ) / ρ ^ (τ * ρ ^ σ)) '' Set.Ioi 0)
      (Real.exp (τ / (σ * Real.exp 1) * h ^ (σ / τ))) := by
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  refine ⟨?_, ?_⟩
  · let ρ₀ : ℝ := h ^ (1 / τ) * Real.exp (-(1 / σ))
    refine ⟨ρ₀, mem_Ioi.mpr (by positivity), ?_⟩
    have hρ₀_pos : 0 < ρ₀ := by positivity
    have hρ₀_pow : ρ₀ ^ σ = h ^ (σ / τ) / Real.exp 1 := by
      simp only [ρ₀]
      rw [Real.mul_rpow (Real.rpow_pos_of_pos hh _).le (Real.exp_pos _).le,
        ← Real.rpow_mul hh.le, ← Real.exp_mul, show 1 / τ * σ = σ / τ by ring,
        show -(1 / σ) * σ = -1 by field_simp, Real.exp_neg]
      ring
    have hlog_ρ₀ : Real.log ρ₀ = (1 / τ) * Real.log h - 1 / σ := by
      simp only [ρ₀]
      rw [Real.log_mul (Real.rpow_pos_of_pos hh _).ne' (Real.exp_pos _).ne',
        Real.log_rpow hh, Real.log_exp]
      ring
    dsimp only
    rw [← Real.exp_log (div_pos (Real.rpow_pos_of_pos hh _) (Real.rpow_pos_of_pos hρ₀_pos _))]
    congr 1
    rw [Real.log_div (Real.rpow_pos_of_pos hh _).ne' (Real.rpow_pos_of_pos hρ₀_pos _).ne',
      Real.log_rpow hh, Real.log_rpow hρ₀_pos, hρ₀_pow, hlog_ρ₀]
    field_simp; ring
  · rintro _ ⟨ρ, hρ, rfl⟩
    exact rpow_div_rpow_extGevrey_le hh hτ hσ hρ

/-- Exact supremum `sSup ((fun ρ ↦ h ^ (ρ ^ σ) / ρ ^ (τ * ρ ^ σ)) '' Set.Ioi 0) =
exp (τ / (σ * e) * h ^ (σ / τ))`. -/
theorem sSup_rpow_div_rpow_extGevrey {h τ σ : ℝ} (hh : 0 < h) (hτ : 0 < τ) (hσ : 1 < σ) :
    sSup ((fun ρ : ℝ ↦ h ^ (ρ ^ σ) / ρ ^ (τ * ρ ^ σ)) '' Set.Ioi 0) =
      Real.exp (τ / (σ * Real.exp 1) * h ^ (σ / τ)) :=
  (isGreatest_rpow_div_rpow_extGevrey hh hτ hσ).csSup_eq

/-- Explicit parameter-absorption constant `exp (τ / (2 * σ * e) * h ^ (2 * σ / τ))`. -/
noncomputable def extGevreyAbsorbConst (h τ σ : ℝ) : ℝ :=
  Real.exp (τ / (2 * σ * Real.exp 1) * h ^ (2 * σ / τ))

/-- Definitional unfolding of `extGevreyAbsorbConst`. -/
theorem extGevreyAbsorbConst_def (h τ σ : ℝ) :
    extGevreyAbsorbConst h τ σ = Real.exp (τ / (2 * σ * Real.exp 1) * h ^ (2 * σ / τ)) :=
  rfl

/-- `extGevreyAbsorbConst h τ σ ≥ 1` whenever `0 ≤ h`, `0 ≤ τ`, and `0 ≤ σ`. -/
theorem one_le_extGevreyAbsorbConst {h τ σ : ℝ} (hh : 0 ≤ h) (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) :
    1 ≤ extGevreyAbsorbConst h τ σ := by
  rw [extGevreyAbsorbConst_def, Real.one_le_exp_iff]; positivity

/-- `extGevreyAbsorbConst h τ σ` is strictly positive for all `h`, `τ`, `σ`. -/
theorem extGevreyAbsorbConst_pos (h τ σ : ℝ) : 0 < extGevreyAbsorbConst h τ σ := by
  rw [extGevreyAbsorbConst_def]; exact Real.exp_pos _

/-- Dividing `h ^ (n ^ σ)` by `M_n^{τ,σ}` is bounded uniformly in `n : ℕ` by
`exp (τ / (σ * e) * h ^ (σ / τ))`. -/
theorem rpow_div_extGevreyWeight_le {h τ σ : ℝ} (hh : 0 < h) (hτ : 0 < τ) (hσ : 1 < σ) (n : ℕ) :
    h ^ ((n : ℝ) ^ σ) / extGevreyWeight τ σ n ≤
      Real.exp (τ / (σ * Real.exp 1) * h ^ (σ / τ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, Real.zero_rpow (zero_lt_one.trans hσ).ne', Real.rpow_zero,
      extGevreyWeight_zero, div_one, Real.one_le_exp_iff]
    positivity
  · rw [extGevreyWeight_of_ne_zero τ σ hn]
    exact rpow_div_rpow_extGevrey_le hh hτ hσ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))

/-- Supergeometric factor absorption with explicit constant: for `h > 0`, `τ > 0`, `σ > 1`, and
`n : ℕ`, `h ^ (n ^ σ) * M_n^{τ/2, σ} ≤ extGevreyAbsorbConst h τ σ * M_n^{τ, σ}`. -/
theorem rpow_mul_extGevreyWeight_half_le {h τ σ : ℝ} (hh : 0 < h) (hτ : 0 < τ) (hσ : 1 < σ)
    (n : ℕ) :
    h ^ ((n : ℝ) ^ σ) * extGevreyWeight (τ / 2) σ n ≤
      extGevreyAbsorbConst h τ σ * extGevreyWeight τ σ n := by
  have hsplit : extGevreyWeight τ σ n =
      extGevreyWeight (τ / 2) σ n * extGevreyWeight (τ / 2) σ n := by
    rw [← extGevreyWeight_add_tau, add_halves]
  have hdiv := rpow_div_extGevreyWeight_le hh (half_pos hτ) hσ n
  have hconst : Real.exp ((τ / 2) / (σ * Real.exp 1) * h ^ (σ / (τ / 2))) =
      extGevreyAbsorbConst h τ σ := by
    rw [extGevreyAbsorbConst_def]; congr 1; ring_nf
  rw [hconst, div_le_iff₀ (extGevreyWeight_pos (τ / 2) σ n)] at hdiv
  calc h ^ ((n : ℝ) ^ σ) * extGevreyWeight (τ / 2) σ n
      ≤ (extGevreyAbsorbConst h τ σ * extGevreyWeight (τ / 2) σ n) *
          extGevreyWeight (τ / 2) σ n :=
        mul_le_mul_of_nonneg_right hdiv (extGevreyWeight_pos _ _ _).le
    _ = extGevreyAbsorbConst h τ σ * extGevreyWeight τ σ n := by rw [hsplit]; ring

/-- Existential form of supergeometric factor absorption: for `h > 0`, `τ > 0`, `σ > 1`, there
exists `A ≥ 1` such that `h ^ (n ^ σ) * M_n^{τ/2, σ} ≤ A * M_n^{τ, σ}` for all `n`. -/
theorem exists_rpow_mul_extGevreyWeight_half_le {h τ σ : ℝ} (hh : 0 < h) (hτ : 0 < τ)
    (hσ : 1 < σ) :
    ∃ A ≥ (1 : ℝ), ∀ n : ℕ,
      h ^ ((n : ℝ) ^ σ) * extGevreyWeight (τ / 2) σ n ≤ A * extGevreyWeight τ σ n :=
  ⟨extGevreyAbsorbConst h τ σ,
    one_le_extGevreyAbsorbConst hh.le hτ.le (zero_lt_one.trans hσ).le,
    fun n ↦ rpow_mul_extGevreyWeight_half_le hh hτ hσ n⟩

/-- General parameter-change absorption: for `h₁, h₂ > 0`, `0 < τ₁ < τ₂`, and `σ > 1`, there
exists `A ≥ 1` such that `h₁ ^ (n ^ σ) * M_n^{τ₁, σ} ≤ A * h₂ ^ (n ^ σ) * M_n^{τ₂, σ}` for all
`n : ℕ`. -/
theorem rpow_mul_extGevreyWeight_le_of_lt {h₁ h₂ τ₁ τ₂ σ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hτ : τ₁ < τ₂) (hσ : 1 < σ) :
    ∃ A ≥ (1 : ℝ), ∀ n : ℕ,
      h₁ ^ ((n : ℝ) ^ σ) * extGevreyWeight τ₁ σ n ≤
        A * h₂ ^ ((n : ℝ) ^ σ) * extGevreyWeight τ₂ σ n := by
  have hδ : 0 < τ₂ - τ₁ := sub_pos.mpr hτ
  let A : ℝ := Real.exp ((τ₂ - τ₁) / (σ * Real.exp 1) * (h₁ / h₂) ^ (σ / (τ₂ - τ₁)))
  refine ⟨A, Real.one_le_exp (by positivity), fun n ↦ ?_⟩
  have hdiv := rpow_div_extGevreyWeight_le (div_pos hh₁ hh₂) hδ hσ n
  rw [Real.div_rpow hh₁.le hh₂.le, div_div,
    div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hh₂ _) (extGevreyWeight_pos _ _ _))] at hdiv
  have hsplit : extGevreyWeight τ₂ σ n =
      extGevreyWeight (τ₂ - τ₁) σ n * extGevreyWeight τ₁ σ n := by
    rw [← extGevreyWeight_add_tau, sub_add_cancel]
  calc h₁ ^ ((n : ℝ) ^ σ) * extGevreyWeight τ₁ σ n
      ≤ (A * (h₂ ^ ((n : ℝ) ^ σ) * extGevreyWeight (τ₂ - τ₁) σ n)) * extGevreyWeight τ₁ σ n :=
        mul_le_mul_of_nonneg_right hdiv (extGevreyWeight_pos _ _ _).le
    _ = A * h₂ ^ ((n : ℝ) ^ σ) * extGevreyWeight τ₂ σ n := by rw [hsplit]; ring

/-! ### Appendix optimization and power-log inequalities -/

private lemma div_rpow_self_lt_of_pos_of_ne {D x : ℝ} (hD : 0 < D) (hx : 0 < x)
    (hne : x ≠ D / Real.exp 1) :
    (D / x) ^ x < (D / (D / Real.exp 1)) ^ (D / Real.exp 1) := by
  let u : ℝ := D / (Real.exp 1 * x)
  have hu_pos : 0 < u := div_pos hD (mul_pos (Real.exp_pos 1) hx)
  have hu_ne : u ≠ 1 := fun h ↦ hne <| by
    have h1 : D = Real.exp 1 * x := (div_eq_one_iff_eq (mul_pos (Real.exp_pos 1) hx).ne').mp h
    rw [h1, mul_div_cancel_left₀ _ (Real.exp_pos 1).ne']
  have hlog_eq : Real.log (D / x) = 1 + Real.log u := by
    have hmul : D / x = Real.exp 1 * u := by simp only [u]; field_simp
    rw [hmul, Real.log_mul (Real.exp_pos 1).ne' hu_pos.ne', Real.log_exp]
  have hexp_lt : x * Real.log (D / x) < D / Real.exp 1 := by
    have hxu : x * u = D / Real.exp 1 := by simp only [u]; field_simp
    rw [hlog_eq, ← hxu]
    nlinarith [Real.log_lt_sub_one_of_pos hu_pos hu_ne]
  have hopt_eq : (D / (D / Real.exp 1)) ^ (D / Real.exp 1) = Real.exp (D / Real.exp 1) := by
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hD.ne', Real.exp_one_rpow]
  rw [hopt_eq, Real.rpow_def_of_pos (div_pos hD hx), mul_comm (Real.log (D / x)) x,
    Real.exp_lt_exp]
  exact hexp_lt

/-- For `D > e`, the function `x ↦ (D / x) ^ x` attains its maximum on `[1, ∞)` at `x = D / e`. -/
theorem isMaxOn_div_rpow_self {D : ℝ} (hD : Real.exp 1 < D) :
    IsMaxOn (fun x : ℝ ↦ (D / x) ^ x) (Ici 1) (D / Real.exp 1) := by
  intro x hx
  rcases eq_or_ne x (D / Real.exp 1) with rfl | hne
  · exact le_rfl
  · exact (div_rpow_self_lt_of_pos_of_ne (lt_trans (Real.exp_pos 1) hD)
      (lt_of_lt_of_le zero_lt_one hx) hne).le

/-- For `D > e`, `(D / (D / e)) ^ (D / e)` is the greatest value of `x ↦ (D / x) ^ x` on
`[1, ∞)`. -/
theorem isGreatest_div_rpow_self {D : ℝ} (hD : Real.exp 1 < D) :
    IsGreatest ((fun x : ℝ ↦ (D / x) ^ x) '' Ici 1)
      ((D / (D / Real.exp 1)) ^ (D / Real.exp 1)) := by
  refine ⟨⟨D / Real.exp 1, ?_, rfl⟩, ?_⟩
  · rw [mem_Ici, one_le_div (Real.exp_pos 1)]; exact hD.le
  · rintro _ ⟨x, hx, rfl⟩; exact isMaxOn_div_rpow_self hD hx

/-- Strict uniqueness of the maximizer `D / e` for `x ↦ (D / x) ^ x` on `[1, ∞)` when
`D > e`. -/
theorem div_rpow_self_lt_of_ne {D x : ℝ} (hD : Real.exp 1 < D) (hx : 1 ≤ x)
    (hne : x ≠ D / Real.exp 1) :
    (D / x) ^ x < (D / (D / Real.exp 1)) ^ (D / Real.exp 1) :=
  div_rpow_self_lt_of_pos_of_ne (lt_trans (Real.exp_pos 1) hD) (lt_of_lt_of_le zero_lt_one hx) hne

/-- Power-log bound: for `σ > 1` and `x ≥ 1`,
`x * log x ≤ (1 / (e * (σ - 1))) * x ^ σ`. -/
theorem mul_log_le_div_exp_mul_rpow {σ x : ℝ} (hσ : 1 < σ) (hx : 1 ≤ x) :
    x * Real.log x ≤ (1 / (Real.exp 1 * (σ - 1))) * x ^ σ := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1 := Real.exp_one_mul_le_exp (x := (σ - 1) * Real.log x)
  rw [mul_comm (σ - 1), ← Real.rpow_def_of_pos hx_pos] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hx_pos.le
  have hl : x * (Real.exp 1 * (Real.log x * (σ - 1))) =
      (Real.exp 1 * (σ - 1)) * (x * Real.log x) := by ring
  have hr : x * x ^ (σ - 1) = x ^ σ := by
    rw [mul_comm, ← Real.rpow_add_one hx_pos.ne', sub_add_cancel]
  rw [hl, hr] at h2
  have hcoeff : 0 < Real.exp 1 * (σ - 1) := mul_pos (Real.exp_pos 1) (sub_pos.mpr hσ)
  calc x * Real.log x
      ≤ x ^ σ / (Real.exp 1 * (σ - 1)) := (le_div_iff₀' hcoeff).mpr h2
    _ = (1 / (Real.exp 1 * (σ - 1))) * x ^ σ := by rw [one_div_mul_eq_div]

/-! ### Downstream absorption and shift helpers -/

/-- Geometric factor absorption into `extGevreyWeight`: for any `c > 0`, `τ > 0`, `σ > 1`, there
exists `A ≥ 1` such that `c ^ n * M_n^{τ/2, σ} ≤ A * M_n^{τ, σ}` for all `n`. -/
theorem pow_le_extGevreyWeight_absorb {c τ σ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hσ : 1 < σ) :
    ∃ A ≥ (1 : ℝ), ∀ n : ℕ,
      c ^ n * extGevreyWeight (τ / 2) σ n ≤ A * extGevreyWeight τ σ n := by
  let h : ℝ := max c 1
  have hh1 : 1 ≤ h := le_max_right c 1
  have hh_pos : 0 < h := lt_of_lt_of_le zero_lt_one hh1
  refine ⟨extGevreyAbsorbConst h τ σ,
    one_le_extGevreyAbsorbConst hh_pos.le hτ.le (zero_lt_one.trans hσ).le, fun n ↦ ?_⟩
  have hpow_le : c ^ n ≤ h ^ ((n : ℝ) ^ σ) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (zero_lt_one.trans hσ).ne']
    · calc c ^ n
          ≤ h ^ n := pow_le_pow_left₀ hc.le (le_max_left c 1) n
        _ = h ^ (n : ℝ) := (Real.rpow_natCast h n).symm
        _ ≤ h ^ ((n : ℝ) ^ σ) :=
            Real.rpow_le_rpow_of_exponent_le hh1
              (Real.self_le_rpow_of_one_le (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)) hσ.le)
  exact (mul_le_mul_of_nonneg_right hpow_le (extGevreyWeight_pos _ _ _).le).trans
    (rpow_mul_extGevreyWeight_half_le hh_pos hτ hσ n)

private lemma factorial_le_pow_self (n : ℕ) : Nat.factorial n ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (k + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k))

/-- Factorial dominance: for any `c > 0`, `τ > 0`, `σ > 1`, there exists `A ≥ 1` such that
`c ^ n * (n! : ℝ) ≤ A * M_n^{τ, σ}` for all `n : ℕ`. -/
theorem factorial_le_extGevreyWeight {c τ σ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hσ : 1 < σ) :
    ∃ A ≥ (1 : ℝ), ∀ n : ℕ, c ^ n * (Nat.factorial n : ℝ) ≤ A * extGevreyWeight τ σ n := by
  let R : ℝ := 1 / (Real.exp 1 * (σ - 1))
  let h : ℝ := max c 1 * Real.exp R
  have hh_pos : 0 < h := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right c 1)) (Real.exp_pos R)
  refine ⟨extGevreyAbsorbConst h τ σ,
    one_le_extGevreyAbsorbConst hh_pos.le hτ.le (zero_lt_one.trans hσ).le, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, extGevreyWeight_zero]
    exact one_le_extGevreyAbsorbConst hh_pos.le hτ.le (zero_lt_one.trans hσ).le
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    have hc_bound : c ^ n ≤ (max c 1) ^ ((n : ℝ) ^ σ) := by
      calc c ^ n
          ≤ (max c 1) ^ n := pow_le_pow_left₀ hc.le (le_max_left c 1) n
        _ = (max c 1) ^ (n : ℝ) := (Real.rpow_natCast _ n).symm
        _ ≤ (max c 1) ^ ((n : ℝ) ^ σ) :=
            Real.rpow_le_rpow_of_exponent_le (le_max_right c 1)
              (Real.self_le_rpow_of_one_le hn1 hσ.le)
    have hfac_bound : (Nat.factorial n : ℝ) ≤ (Real.exp R) ^ ((n : ℝ) ^ σ) := by
      have h1 : (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast factorial_le_pow_self n
      have h2 : (n : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log n) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, mul_comm]
      calc (Nat.factorial n : ℝ)
          ≤ Real.exp ((n : ℝ) * Real.log n) := h2 ▸ h1
        _ ≤ Real.exp (R * (n : ℝ) ^ σ) := Real.exp_le_exp.mpr (mul_log_le_div_exp_mul_rpow hσ hn1)
        _ = (Real.exp R) ^ ((n : ℝ) ^ σ) := Real.exp_mul R ((n : ℝ) ^ σ)
    have hprod_le : c ^ n * (Nat.factorial n : ℝ) ≤
        h ^ ((n : ℝ) ^ σ) * extGevreyWeight (τ / 2) σ n := by
      calc c ^ n * (Nat.factorial n : ℝ)
          ≤ (max c 1) ^ ((n : ℝ) ^ σ) * (Real.exp R) ^ ((n : ℝ) ^ σ) :=
            mul_le_mul hc_bound hfac_bound (by positivity) (by positivity)
        _ = h ^ ((n : ℝ) ^ σ) := by
            rw [← Real.mul_rpow (le_trans zero_le_one (le_max_right c 1)) (Real.exp_pos R).le]
        _ ≤ h ^ ((n : ℝ) ^ σ) * extGevreyWeight (τ / 2) σ n :=
            le_mul_of_one_le_right (Real.rpow_nonneg hh_pos.le _)
              (one_le_extGevreyWeight (half_pos hτ).le σ n)
    exact hprod_le.trans (rpow_mul_extGevreyWeight_half_le hh_pos hτ hσ n)

/-- Index shift bound on positive indices `1 ≤ n`: for every `k : ℕ`, there exists `C ≥ 1` such
that `M_{n + k}^{τ, σ} ≤ C ^ (n ^ σ) * M_n^{τ, σ}` for all `n ≥ 1`. -/
theorem extGevreyWeight_shift_le {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) (k : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ n : ℕ, 1 ≤ n →
      extGevreyWeight τ σ (n + k) ≤ C ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n := by
  obtain ⟨C₁, hC₁, hstep⟩ := extGevreyWeight_tilde_M2_prime hτ hσ
  induction k with
  | zero => exact ⟨1, le_rfl, fun n _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨C_k, hC_k, hk⟩ := ih
    let C : ℝ := C₁ ^ (((k + 1 : ℕ) : ℝ) ^ σ) * C_k
    have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁
    refine ⟨C, one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow hC₁ (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hC_k, fun n hn ↦ ?_⟩
    have hnk_le : ((n + k : ℕ) : ℝ) ^ σ ≤ ((k + 1 : ℕ) : ℝ) ^ σ * (n : ℝ) ^ σ := by
      rw [← Real.mul_rpow (Nat.cast_nonneg _) n.cast_nonneg]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast (by nlinarith : n + k ≤ (k + 1) * n)) (zero_lt_one.trans hσ).le
    have hpow_le : C₁ ^ ((n + k : ℕ) : ℝ) ^ σ ≤
        (C₁ ^ ((k + 1 : ℕ) : ℝ) ^ σ) ^ ((n : ℝ) ^ σ) := by
      rw [← Real.rpow_mul hC₁_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hC₁ hnk_le
    calc extGevreyWeight τ σ (n + (k + 1))
        = extGevreyWeight τ σ ((n + k) + 1) := by ring_nf
      _ ≤ C₁ ^ ((n + k : ℕ) : ℝ) ^ σ * extGevreyWeight τ σ (n + k) := hstep (n + k)
      _ ≤ (C₁ ^ ((k + 1 : ℕ) : ℝ) ^ σ) ^ ((n : ℝ) ^ σ) *
            (C_k ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n) :=
          mul_le_mul hpow_le (hk n hn) (extGevreyWeight_pos _ _ _).le (by positivity)
      _ = C ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n := by
          rw [← mul_assoc, ← Real.mul_rpow (by positivity) (lt_of_lt_of_le zero_lt_one hC_k).le]

/-- Index shift bound valid for all `n : ℕ` (including `n = 0`): for every `k : ℕ`, there exist
`A ≥ 1` and `C ≥ 1` such that `M_{n + k}^{τ, σ} ≤ A * C ^ (n ^ σ) * M_n^{τ, σ}` for all `n`. -/
theorem extGevreyWeight_shift_le_all {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) (k : ℕ) :
    ∃ A ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ), ∀ n : ℕ,
      extGevreyWeight τ σ (n + k) ≤ A * C ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n := by
  obtain ⟨C, hC, hk⟩ := extGevreyWeight_shift_le hτ hσ k
  refine ⟨extGevreyWeight τ σ k, one_le_extGevreyWeight hτ.le σ k, C, hC, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (zero_lt_one.trans hσ).ne']
  · calc extGevreyWeight τ σ (n + k)
        ≤ C ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n := hk n (Nat.pos_of_ne_zero hn)
      _ ≤ extGevreyWeight τ σ k * (C ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n) :=
          le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hC) _)
            (extGevreyWeight_pos _ _ _).le) (one_le_extGevreyWeight hτ.le σ k)
      _ = extGevreyWeight τ σ k * C ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n := by ring

/-- Absorbed index shift bound valid for all `n : ℕ`: for every `k : ℕ`, there exists `A ≥ 1`
such that `M_{n + k}^{τ/2, σ} ≤ A * M_n^{τ, σ}` for all `n`. -/
theorem extGevreyWeight_shift_absorb {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) (k : ℕ) :
    ∃ A ≥ (1 : ℝ), ∀ n : ℕ, extGevreyWeight (τ / 2) σ (n + k) ≤ A * extGevreyWeight τ σ n := by
  obtain ⟨A₀, hA₀, C, hC, hshift⟩ := extGevreyWeight_shift_le_all (half_pos hτ) hσ k
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨A₀ * extGevreyAbsorbConst C τ σ, one_le_mul_of_one_le_of_one_le hA₀
      (one_le_extGevreyAbsorbConst hC_pos.le hτ.le (zero_lt_one.trans hσ).le), fun n ↦ ?_⟩
  calc extGevreyWeight (τ / 2) σ (n + k)
      ≤ A₀ * C ^ ((n : ℝ) ^ σ) * extGevreyWeight (τ / 2) σ n := hshift n
    _ = A₀ * (C ^ ((n : ℝ) ^ σ) * extGevreyWeight (τ / 2) σ n) := by ring
    _ ≤ A₀ * (extGevreyAbsorbConst C τ σ * extGevreyWeight τ σ n) :=
        mul_le_mul_of_nonneg_left (rpow_mul_extGevreyWeight_half_le hC_pos hτ hσ n)
          (zero_le_one.trans hA₀)
    _ = (A₀ * extGevreyAbsorbConst C τ σ) * extGevreyWeight τ σ n := by ring

/-- Sharpness at `n = 0` for `extGevreyWeight_shift_le`: when `k ≥ 2`, `M_{0 + k}^{τ, σ}`
cannot be bounded by `C ^ (0 ^ σ) * M_0^{τ, σ} = 1` for any `C ≥ 1`. -/
theorem not_extGevreyWeight_shift_le_zero {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) {k : ℕ}
    (hk : 2 ≤ k) :
    ¬ ∃ C ≥ (1 : ℝ), extGevreyWeight τ σ (0 + k) ≤ C ^ ((0 : ℝ) ^ σ) * extGevreyWeight τ σ 0 := by
  rintro ⟨C, _, h⟩
  simp only [zero_add, Real.zero_rpow (zero_lt_one.trans hσ).ne', Real.rpow_zero,
    extGevreyWeight_zero, mul_one] at h
  have hk_gt : (1 : ℝ) < extGevreyWeight τ σ k := by
    rw [extGevreyWeight_of_ne_zero τ σ (by omega)]
    exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < k))
      (mul_pos hτ (Real.rpow_pos_of_pos (by positivity) σ))
  linarith

end Papers.arxiv_2609_06258.ExtGevrey
