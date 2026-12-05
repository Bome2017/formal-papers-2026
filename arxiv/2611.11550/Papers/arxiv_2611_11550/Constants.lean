module

public import Papers.arxiv_2611_11550.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Central

/-!
# Generator Constants and Asymptotic Estimates

This module formalizes Section 9.1 (`sec:constants`) and the asymptotic part of `cor:growth`
of `arXiv:2611.11550v1` (*Linear bound for commuting matrix algebra II* by Caihua Luo, Xu Song,
and Yilin Zeng, CC0 1.0), proved under standard Lean axioms.

## Main Results

* Recurrence, closed forms, and exponential bounds for `gammaBoundConst` (`eq:recurrence`):
  `gammaBoundConst_add_two`, `gammaBoundConst_two`, `gammaBoundConst_three`,
  `gammaBoundConst_odd`, `gammaBoundConst_even`, `gammaBoundConst_pos`,
  `gammaBoundConst_lt_two_pow`, and `gammaBoundConst_lt_two_pow_sub_one`.
* Exact Table 1 evaluations (`tab:coefficients`) for $m = 4, 5, 6, 7, 8, 9, 10$.
* Duplication formula and asymptotic equivalence (`cor:growth`):
  `gammaBoundConst_eq_duplication`, `gammaBoundConst_isEquivalent`, and
  `tendsto_gammaBoundConst_div_binomLowerBound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_11550

open Filter Asymptotics
open scoped Topology Nat

/-! ### Recurrence, Exact Values, and Exponential Bounds -/

/-- The Gamma-quotient constant satisfies the two-step recurrence
$C_{m+2} = \frac{4m}{m+1} C_m$ for all $m \ge 1$. -/
theorem gammaBoundConst_add_two {m : ℕ} (hm : 1 ≤ m) :
    gammaBoundConst (m + 2) = (4 * (m : ℝ) / ((m : ℝ) + 1)) * gammaBoundConst m := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hhalf_pos : (0 : ℝ) < ((m : ℝ) + 1) / 2 := by positivity
  have hhalf_ne : ((m : ℝ) + 1) / 2 ≠ 0 := hhalf_pos.ne'
  have hGhalf : Real.Gamma (((m : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos hhalf_pos).ne'
  rw [gammaBoundConst_apply, gammaBoundConst_apply]
  have hden_arg : (((m + 2 : ℕ) : ℝ) + 1) / 2 = ((m : ℝ) + 1) / 2 + 1 := by
    push_cast
    ring
  have hnum_arg : ((m + 2 : ℕ) : ℝ) = ((m : ℝ) + 1) + 1 := by
    push_cast
    ring
  rw [hden_arg, Real.Gamma_add_one hhalf_ne]
  rw [hnum_arg, Real.Gamma_add_one hm1, Real.Gamma_add_one hm0]
  field_simp
  norm_num

/-- The exact value $C_2 = 4 / \pi$. -/
theorem gammaBoundConst_two : gammaBoundConst 2 = 4 / Real.pi := by
  rw [gammaBoundConst_apply]
  have h2 : Real.Gamma ((2 : ℕ) : ℝ) = 1 := by
    norm_num [Real.Gamma_two]
  have harg : (((2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
  rw [h2, harg, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
  norm_num [div_eq_mul_inv]
  ring

/-- The exact value $C_3 = 2$. -/
theorem gammaBoundConst_three : gammaBoundConst 3 = 2 := by
  rw [gammaBoundConst_apply]
  have h3 : Real.Gamma ((3 : ℕ) : ℝ) = 2 := by
    have hnat : ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [hnat, Real.Gamma_nat_eq_factorial]
    norm_num
  have h2 : Real.Gamma ((((3 : ℕ) : ℝ) + 1) / 2) = 1 := by
    have harg : (((3 : ℕ) : ℝ) + 1) / 2 = 2 := by norm_num
    rw [harg, Real.Gamma_two]
  rw [h3, h2]
  norm_num

/-- For odd indices, $C_{2r+1} = \binom{2r}{r}$. -/
theorem gammaBoundConst_odd (r : ℕ) :
    gammaBoundConst (2 * r + 1) = (Nat.choose (2 * r) r : ℝ) := by
  induction r with
  | zero =>
      rw [gammaBoundConst_apply]
      norm_num [Real.Gamma_one]
  | succ r ih =>
      have hidx : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by ring
      rw [hidx, gammaBoundConst_add_two (by omega), ih]
      have hbinom := Nat.succ_mul_centralBinom_succ r
      simp only [Nat.centralBinom_eq_two_mul_choose] at hbinom
      have hcast :
          ((r + 1 : ℕ) : ℝ) * ((2 * (r + 1)).choose (r + 1) : ℝ) =
            2 * (2 * (r : ℝ) + 1) * ((2 * r).choose r : ℝ) := by
        exact_mod_cast hbinom
      have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hr2 : ((2 * r + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      push_cast at hcast ⊢
      calc
        4 * (2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 1 + 1) * ((2 * r).choose r : ℝ)
            = (2 * (2 * (r : ℝ) + 1) * ((2 * r).choose r : ℝ)) / ((r : ℝ) + 1) := by
              field_simp
              ring
        _ = ((r : ℝ) + 1) * ((2 * (r + 1)).choose (r + 1) : ℝ) / ((r : ℝ) + 1) := by
              rw [← hcast]
        _ = ((2 * (r + 1)).choose (r + 1) : ℝ) := by
              field_simp

/-- For positive even indices,
$C_{2r} = 4^{2r} / (\pi \cdot (2r) \cdot \binom{2r}{r})$. -/
theorem gammaBoundConst_even {r : ℕ} (hr : 1 ≤ r) :
    gammaBoundConst (2 * r) =
      (4 : ℝ) ^ (2 * r) / (Real.pi * (2 * (r : ℝ)) * ((2 * r).choose r : ℝ)) := by
  induction r with
  | zero => omega
  | succ r ih =>
      rcases r with _ | r
      · simp only [Nat.zero_add, mul_one, Nat.cast_one]
        rw [gammaBoundConst_two]
        have hchoose : (2 : ℕ).choose 1 = 2 := by decide
        rw [hchoose]
        norm_num
        ring
      · have ih' := ih (by omega)
        have hidx : 2 * (r + 1 + 1) = 2 * (r + 1) + 2 := by ring
        rw [hidx, gammaBoundConst_add_two (by omega), ih']
        have hbinom := Nat.succ_mul_centralBinom_succ (r + 1)
        simp only [Nat.centralBinom_eq_two_mul_choose] at hbinom
        have hcast :
            ((r + 2 : ℕ) : ℝ) * ((2 * (r + 2)).choose (r + 2) : ℝ) =
              2 * (2 * ((r + 1 : ℕ) : ℝ) + 1) *
                ((2 * (r + 1)).choose (r + 1) : ℝ) := by
          exact_mod_cast hbinom
        have hc_pos : (0 : ℝ) < ((2 * (r + 1)).choose (r + 1) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hc2_pos : (0 : ℝ) < ((2 * (r + 2)).choose (r + 2) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hr2 : ((r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2r1 : (2 * ((r + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        push_cast at hcast ⊢
        have hrel :
            ((2 * (r + 1)).choose (r + 1) : ℝ) =
              ((r : ℝ) + 1 + 1) * ((2 * (r + 1) + 2).choose (r + 1 + 1) : ℝ) /
                (2 * (2 * ((r : ℝ) + 1) + 1)) := by
          rw [eq_div_iff (by positivity),
            show (r : ℝ) + 1 + 1 = (r : ℝ) + 2 by ring,
            show 2 * (r + 1) + 2 = 2 * (r + 2) by ring,
            show r + 1 + 1 = r + 2 by ring]
          linarith [hcast]
        rw [hrel]
        have hpow : (4 : ℝ) ^ (2 * (r + 1) + 2) = 16 * (4 : ℝ) ^ (2 * (r + 1)) := by
          rw [pow_add]
          ring
        rw [hpow]
        field_simp
        ring

/-- Positivity of the Gamma-quotient constant $C_m$ for $m \ge 1$. -/
theorem gammaBoundConst_pos {m : ℕ} (hm : 1 ≤ m) : 0 < gammaBoundConst m := by
  rw [gammaBoundConst_apply]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hhalf_pos : (0 : ℝ) < ((m : ℝ) + 1) / 2 := by positivity
  positivity

/-- The exponential upper bound $C_m < 2^{m-1}$ for all $m \ge 2$. -/
theorem gammaBoundConst_lt_two_pow {m : ℕ} (hm : 2 ≤ m) :
    gammaBoundConst m < (2 : ℝ) ^ (m - 1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      rcases lt_trichotomy m 3 with hm2 | rfl | hm3
      · have hm_eq : m = 2 := by omega
        subst hm_eq
        rw [gammaBoundConst_two]
        norm_num
        rw [div_lt_iff₀ Real.pi_pos]
        linarith [Real.pi_gt_three]
      · rw [gammaBoundConst_three]
        norm_num
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
        have hk2 : 2 ≤ k := by omega
        have hk_pos : 0 < gammaBoundConst k := gammaBoundConst_pos (by omega)
        have ih_k := ih k (by omega) hk2
        rw [gammaBoundConst_add_two (by omega)]
        have hratio : 4 * (k : ℝ) / ((k : ℝ) + 1) < 4 := by
          rw [div_lt_iff₀ (by positivity)]
          linarith
        calc
          (4 * (k : ℝ) / ((k : ℝ) + 1)) * gammaBoundConst k
              < 4 * gammaBoundConst k := mul_lt_mul_of_pos_right hratio hk_pos
          _ < 4 * (2 : ℝ) ^ (k - 1) := mul_lt_mul_of_pos_left ih_k (by norm_num)
          _ = (2 : ℝ) ^ (k + 2 - 1) := by
              rw [show k + 2 - 1 = (k - 1) + 2 by omega, pow_add]
              ring

/-- The strict comparison $C_m < 2^m - 1$ against the preceding bound for all $m \ge 2$. -/
theorem gammaBoundConst_lt_two_pow_sub_one {m : ℕ} (hm : 2 ≤ m) :
    gammaBoundConst m < (2 : ℝ) ^ m - 1 := by
  have h1 := gammaBoundConst_lt_two_pow hm
  have hpow : (2 : ℝ) ^ (m - 1) + 1 ≤ (2 : ℝ) ^ m := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
      have hpow_le : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (m - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using hpow_le
    have hmul : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    linarith
  linarith

/-! ### Exact Table 1 Evaluations -/

/-- The exact value $C_4 = 32 / (3\pi)$. -/
theorem gammaBoundConst_four : gammaBoundConst 4 = 32 / (3 * Real.pi) := by
  change gammaBoundConst (2 + 2) = 32 / (3 * Real.pi)
  rw [gammaBoundConst_add_two (by omega), gammaBoundConst_two]
  push_cast
  ring

/-- The exact value $C_5 = 6$. -/
theorem gammaBoundConst_five : gammaBoundConst 5 = 6 := by
  change gammaBoundConst (2 * 2 + 1) = 6
  rw [gammaBoundConst_odd]
  norm_num [show (4 : ℕ).choose 2 = 6 by decide]

/-- The exact value $C_6 = 512 / (15\pi)$. -/
theorem gammaBoundConst_six : gammaBoundConst 6 = 512 / (15 * Real.pi) := by
  change gammaBoundConst (4 + 2) = 512 / (15 * Real.pi)
  rw [gammaBoundConst_add_two (by omega), gammaBoundConst_four]
  push_cast
  ring

/-- The exact value $C_7 = 20$. -/
theorem gammaBoundConst_seven : gammaBoundConst 7 = 20 := by
  change gammaBoundConst (2 * 3 + 1) = 20
  rw [gammaBoundConst_odd]
  norm_num [show (6 : ℕ).choose 3 = 20 by decide]

/-- The exact value $C_8 = 4096 / (35\pi)$. -/
theorem gammaBoundConst_eight : gammaBoundConst 8 = 4096 / (35 * Real.pi) := by
  change gammaBoundConst (6 + 2) = 4096 / (35 * Real.pi)
  rw [gammaBoundConst_add_two (by omega), gammaBoundConst_six]
  push_cast
  ring

/-- The exact value $C_9 = 70$. -/
theorem gammaBoundConst_nine : gammaBoundConst 9 = 70 := by
  change gammaBoundConst (2 * 4 + 1) = 70
  rw [gammaBoundConst_odd]
  norm_num [show (8 : ℕ).choose 4 = 70 by decide]

/-- The exact value $C_{10} = 131072 / (315\pi)$. -/
theorem gammaBoundConst_ten : gammaBoundConst 10 = 131072 / (315 * Real.pi) := by
  change gammaBoundConst (8 + 2) = 131072 / (315 * Real.pi)
  rw [gammaBoundConst_add_two (by omega), gammaBoundConst_eight]
  push_cast
  ring

/-! ### Duplication Formula and Asymptotics -/

/-- Legendre duplication expression
$C_m = \frac{2^{m-1}}{\sqrt{\pi}} \frac{\Gamma(m/2)}{\Gamma((m+1)/2)}$ for $m \ge 1$. -/
theorem gammaBoundConst_eq_duplication {m : ℕ} (hm : 1 ≤ m) :
    gammaBoundConst m =
      (2 : ℝ) ^ (m - 1) / Real.sqrt Real.pi *
        (Real.Gamma ((m : ℝ) / 2) / Real.Gamma (((m : ℝ) + 1) / 2)) := by
  have hdup := Real.Gamma_mul_Gamma_add_half ((m : ℝ) / 2)
  have harg1 : 2 * ((m : ℝ) / 2) = (m : ℝ) := by ring
  have harg2 : (m : ℝ) / 2 + 1 / 2 = ((m : ℝ) + 1) / 2 := by ring
  rw [harg1, harg2] at hdup
  have hexp : 1 - (m : ℝ) = -(((m - 1 : ℕ) : ℝ)) := by
    rw [Nat.cast_sub hm, Nat.cast_one]
    ring
  rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast] at hdup
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hden : Real.Gamma (((m : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hgamma_m :
      Real.Gamma (m : ℝ) =
        (2 : ℝ) ^ (m - 1) / Real.sqrt Real.pi *
          (Real.Gamma ((m : ℝ) / 2) * Real.Gamma (((m : ℝ) + 1) / 2)) := by
    have hpow : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    field_simp at hdup ⊢
    linarith [hdup]
  rw [gammaBoundConst_apply, hgamma_m]
  field_simp

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem tendsto_even_odd_atTop {α : Type*} {f : ℕ → α} {l : Filter α}
    (heven : Tendsto (fun r : ℕ ↦ f (2 * r)) atTop l)
    (hodd : Tendsto (fun r : ℕ ↦ f (2 * r + 1)) atTop l) :
    Tendsto f atTop l := by
  rw [tendsto_def] at heven hodd ⊢
  intro s hs
  obtain ⟨N0, hN0⟩ := mem_atTop_sets.mp (heven s hs)
  obtain ⟨N1, hN1⟩ := mem_atTop_sets.mp (hodd s hs)
  refine mem_atTop_sets.mpr ⟨2 * max N0 N1, fun m hm ↦ ?_⟩
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hm_eq : m = 2 * r := by omega
    rw [hm_eq]
    exact hN0 r (by omega)
  · rw [hr]
    exact hN1 r (by omega)

private theorem isEquivalent_even_odd {f g : ℕ → ℝ}
    (hg : ∀ᶠ m : ℕ in atTop, g m ≠ 0)
    (heven : (fun r : ℕ ↦ f (2 * r)) ~[atTop] fun r : ℕ ↦ g (2 * r))
    (hodd : (fun r : ℕ ↦ f (2 * r + 1)) ~[atTop] fun r : ℕ ↦ g (2 * r + 1)) :
    f ~[atTop] g := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hge : ∀ᶠ r : ℕ in atTop, g (2 * r) ≠ 0 :=
    (tendsto_id.const_mul_atTop' zero_lt_two).eventually hg
  have hgo : ∀ᶠ r : ℕ in atTop, g (2 * r + 1) ≠ 0 := by
    have h21 : Tendsto (fun r : ℕ ↦ 2 * r + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp (tendsto_id.const_mul_atTop' zero_lt_two)
    exact h21.eventually hg
  have he : Tendsto (fun r : ℕ ↦ f (2 * r) / g (2 * r)) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hge).mp heven
  have ho : Tendsto (fun r : ℕ ↦ f (2 * r + 1) / g (2 * r + 1)) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hgo).mp hodd
  exact tendsto_even_odd_atTop he ho

private theorem centralBinom_isEquivalent :
    (fun r : ℕ ↦ (Nat.centralBinom r : ℝ)) ~[atTop]
      fun r : ℕ ↦ (4 : ℝ) ^ r / Real.sqrt (Real.pi * r) := by
  have hfact := Stirling.factorial_isEquivalent_stirling
  have h2mul : Tendsto (fun r : ℕ ↦ 2 * r) atTop atTop :=
    tendsto_id.const_mul_atTop' zero_lt_two
  have h2fact :
      (fun r : ℕ ↦ ((2 * r)! : ℝ)) ~[atTop]
        fun r : ℕ ↦
          Real.sqrt (2 * ((2 * r : ℕ) : ℝ) * Real.pi) *
            (((2 * r : ℕ) : ℝ) / Real.exp 1) ^ (2 * r) :=
    hfact.comp_tendsto h2mul
  have hsq :
      (fun r : ℕ ↦ ((r ! : ℝ) ^ 2)) ~[atTop]
        fun r : ℕ ↦ (Real.sqrt (2 * r * Real.pi) * (r / Real.exp 1) ^ r) ^ 2 :=
    hfact.pow 2
  have hquot := h2fact.div hsq
  have hbinom_eq :
      (fun r : ℕ ↦ (Nat.centralBinom r : ℝ)) =
        fun r : ℕ ↦ ((2 * r)! : ℝ) / ((r ! : ℝ) ^ 2) := by
    ext r
    rw [Nat.centralBinom_eq_two_mul_choose]
    have hmul := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left r zero_lt_two)
    rw [show 2 * r - r = r by omega] at hmul
    have hcast : ((2 * r).choose r : ℝ) * (r ! : ℝ) ^ 2 = ((2 * r)! : ℝ) := by
      exact_mod_cast (by simpa [sq, mul_assoc] using hmul)
    have hfac_ne : (r ! : ℝ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
    exact (eq_div_iff hfac_ne).mpr hcast
  rw [hbinom_eq]
  refine hquot.trans_eventuallyEq ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hexp_ne : ((r : ℝ) / Real.exp 1) ^ r ≠ 0 := by positivity
  have hsqrt_ne : Real.sqrt (Real.pi * r) ≠ 0 := by positivity
  have hsqrt1 :
      Real.sqrt (2 * ((2 * r : ℕ) : ℝ) * Real.pi) = 2 * Real.sqrt (Real.pi * r) := by
    push_cast
    rw [show 2 * (2 * (r : ℝ)) * Real.pi = 4 * (Real.pi * r) by ring]
    rw [Real.sqrt_mul (by norm_num), sqrt_four]
  have hsqrt2 : (Real.sqrt (2 * (r : ℝ) * Real.pi)) ^ 2 = 2 * (r : ℝ) * Real.pi :=
    Real.sq_sqrt (by positivity)
  have hpow :
      (((2 * r : ℕ) : ℝ) / Real.exp 1) ^ (2 * r) =
        (4 : ℝ) ^ r * ((r : ℝ) / Real.exp 1) ^ (2 * r) := by
    push_cast
    rw [show (2 * (r : ℝ)) / Real.exp 1 = 2 * ((r : ℝ) / Real.exp 1) by ring, mul_pow]
    rw [show (2 : ℝ) ^ (2 * r) = (4 : ℝ) ^ r by rw [pow_mul]; norm_num]
  dsimp only [Pi.div_apply]
  rw [hsqrt1, mul_pow, hsqrt2, hpow]
  have hpow2 : ((r : ℝ) / Real.exp 1) ^ (2 * r) = (((r : ℝ) / Real.exp 1) ^ r) ^ 2 := by
    rw [← pow_mul, mul_comm 2 r]
  rw [hpow2]
  have hsq_pi : Real.sqrt (Real.pi * r) * Real.sqrt (Real.pi * r) = Real.pi * r :=
    Real.mul_self_sqrt (by positivity)
  field_simp
  nlinarith [hsq_pi]

private theorem sqrt_pi_add_isEquivalent (c : ℝ) :
    (fun r : ℕ ↦ Real.sqrt (Real.pi * ((r : ℝ) + c))) ~[atTop]
      fun r : ℕ ↦ Real.sqrt (Real.pi * r) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlim : Tendsto (fun r : ℕ ↦ 1 + c / (r : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hlim
  have hsqrt_lim : Tendsto (fun r : ℕ ↦ Real.sqrt (1 + c / (r : ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hlim)
  refine hsqrt_lim.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt |c|
  filter_upwards [eventually_ge_atTop (max N 1)] with r hr
  have hr1 : 1 ≤ r := le_trans (le_max_right N 1) hr
  have hrN : N ≤ r := le_trans (le_max_left N 1) hr
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hrc_pos : (0 : ℝ) < (r : ℝ) + c := by
    have hlt : |c| < r := lt_of_lt_of_le hN (Nat.cast_le.mpr hrN)
    linarith [neg_le_abs c, abs_nonneg c]
  have hratio : Real.pi * ((r : ℝ) + c) / (Real.pi * r) = 1 + c / (r : ℝ) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  dsimp only [Pi.div_apply]
  rw [← Real.sqrt_div (by positivity), hratio]

/-- Asymptotic behavior $C_m \sim \frac{2^m}{\sqrt{2\pi m}}$ as $m \to \infty$. -/
theorem gammaBoundConst_isEquivalent :
    gammaBoundConst ~[atTop] fun m : ℕ ↦ (2 : ℝ) ^ m / Real.sqrt (2 * Real.pi * m) := by
  refine isEquivalent_even_odd ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    positivity
  · have heven_eq :
        (fun r : ℕ ↦ gammaBoundConst (2 * r)) =ᶠ[atTop]
          fun r : ℕ ↦
            (4 : ℝ) ^ (2 * r) / (Real.pi * (2 * (r : ℝ)) * (Nat.centralBinom r : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with r hr
      rw [gammaBoundConst_even hr, Nat.centralBinom_eq_two_mul_choose]
    have hbase :
        (fun r : ℕ ↦
          (4 : ℝ) ^ (2 * r) / (Real.pi * (2 * (r : ℝ)) * (Nat.centralBinom r : ℝ))) ~[atTop]
          fun r : ℕ ↦
            (4 : ℝ) ^ (2 * r) /
              (Real.pi * (2 * (r : ℝ)) * ((4 : ℝ) ^ r / Real.sqrt (Real.pi * r))) := by
      refine IsEquivalent.refl.div (IsEquivalent.refl.mul centralBinom_isEquivalent)
    refine heven_eq.trans_isEquivalent (hbase.trans_eventuallyEq ?_)
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h4pow : (4 : ℝ) ^ (2 * r) = (4 : ℝ) ^ r * (4 : ℝ) ^ r := by
      rw [two_mul, pow_add]
    have h2pow : (2 : ℝ) ^ (2 * r) = (4 : ℝ) ^ r := by
      rw [pow_mul]
      norm_num
    have hsqrt_even :
        Real.sqrt (2 * Real.pi * ((2 * r : ℕ) : ℝ)) = 2 * Real.sqrt (Real.pi * r) := by
      push_cast
      rw [show 2 * Real.pi * (2 * (r : ℝ)) = 4 * (Real.pi * r) by ring]
      rw [Real.sqrt_mul (by norm_num), sqrt_four]
    have hsq_pi : Real.sqrt (Real.pi * r) * Real.sqrt (Real.pi * r) = Real.pi * r :=
      Real.mul_self_sqrt (by positivity)
    rw [hsqrt_even, h2pow, h4pow]
    field_simp
    nlinarith [hsq_pi]
  · have hodd_eq :
        (fun r : ℕ ↦ gammaBoundConst (2 * r + 1)) =
          fun r : ℕ ↦ (Nat.centralBinom r : ℝ) := by
      ext r
      rw [gammaBoundConst_odd, Nat.centralBinom_eq_two_mul_choose]
    rw [hodd_eq]
    refine centralBinom_isEquivalent.trans ?_
    have hsqrt_eq :
        (fun r : ℕ ↦ (4 : ℝ) ^ r / Real.sqrt (Real.pi * ((r : ℝ) + 1 / 2))) =
          fun r : ℕ ↦ (2 : ℝ) ^ (2 * r + 1) / Real.sqrt (2 * Real.pi * ((2 * r + 1 : ℕ) : ℝ)) := by
      ext r
      have hpow : (2 : ℝ) ^ (2 * r + 1) = 2 * (4 : ℝ) ^ r := by
        rw [pow_succ', pow_mul]
        norm_num
      have hsqrt :
          Real.sqrt (2 * Real.pi * ((2 * r + 1 : ℕ) : ℝ)) =
            2 * Real.sqrt (Real.pi * ((r : ℝ) + 1 / 2)) := by
        push_cast
        rw [show 2 * Real.pi * (2 * (r : ℝ) + 1) = 4 * (Real.pi * ((r : ℝ) + 1 / 2)) by ring]
        rw [Real.sqrt_mul (by norm_num), sqrt_four]
      rw [hpow, hsqrt]
      ring
    rw [← hsqrt_eq]
    exact IsEquivalent.refl.div (sqrt_pi_add_isEquivalent (1 / 2)).symm

private theorem binomLowerBound_isEquivalent :
    (fun m : ℕ ↦ (binomLowerBound m : ℝ)) ~[atTop]
      fun m : ℕ ↦ (2 : ℝ) ^ (m - 1) / Real.sqrt (2 * Real.pi * m) := by
  have hshift :
      (fun k : ℕ ↦ (binomLowerBound (k + 2) : ℝ)) ~[atTop]
        fun k : ℕ ↦ (2 : ℝ) ^ (k + 2 - 1) / Real.sqrt (2 * Real.pi * ((k + 2 : ℕ) : ℝ)) := by
    refine isEquivalent_even_odd ?_ ?_ ?_
    · filter_upwards with k
      have hk_pos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      positivity
    · have heven_eq :
          (fun r : ℕ ↦ (binomLowerBound (2 * r + 2) : ℝ)) =
            fun r : ℕ ↦ (Nat.centralBinom r : ℝ) := by
        ext r
        rw [binomLowerBound_apply, show 2 * r + 2 - 2 = 2 * r by omega]
        rw [show 2 * r / 2 = r by omega, Nat.centralBinom_eq_two_mul_choose]
      rw [heven_eq]
      refine centralBinom_isEquivalent.trans ?_
      have htarget :
          (fun r : ℕ ↦ (4 : ℝ) ^ r / Real.sqrt (Real.pi * ((r : ℝ) + 1))) =
            fun r : ℕ ↦
              (2 : ℝ) ^ (2 * r + 2 - 1) /
                Real.sqrt (2 * Real.pi * ((2 * r + 2 : ℕ) : ℝ)) := by
        ext r
        have hpow : (2 : ℝ) ^ (2 * r + 2 - 1) = 2 * (4 : ℝ) ^ r := by
          rw [show 2 * r + 2 - 1 = 2 * r + 1 by omega, pow_succ', pow_mul]
          norm_num
        have hsqrt :
            Real.sqrt (2 * Real.pi * ((2 * r + 2 : ℕ) : ℝ)) =
              2 * Real.sqrt (Real.pi * ((r : ℝ) + 1)) := by
          push_cast
          rw [show 2 * Real.pi * (2 * (r : ℝ) + 2) = 4 * (Real.pi * ((r : ℝ) + 1)) by ring]
          rw [Real.sqrt_mul (by norm_num), sqrt_four]
        rw [hpow, hsqrt]
        ring
      rw [← htarget]
      exact IsEquivalent.refl.div (sqrt_pi_add_isEquivalent 1).symm
    · have hodd_eq :
          (fun r : ℕ ↦ (binomLowerBound (2 * r + 1 + 2) : ℝ)) =
            fun r : ℕ ↦ (Nat.centralBinom (r + 1) : ℝ) / 2 := by
        ext r
        rw [binomLowerBound_apply, show 2 * r + 1 + 2 - 2 = 2 * r + 1 by omega]
        rw [show (2 * r + 1) / 2 = r by omega]
        have hpascal : Nat.centralBinom (r + 1) = 2 * (2 * r + 1).choose r := by
          rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (r + 1) = (2 * r + 1) + 1 by omega]
          rw [Nat.choose_succ_succ']
          have hsymm : (2 * r + 1).choose (r + 1) = (2 * r + 1).choose r := by
            rw [← Nat.choose_symm (by omega), show 2 * r + 1 - (r + 1) = r by omega]
          rw [hsymm]
          ring
        have hcast : (Nat.centralBinom (r + 1) : ℝ) = 2 * ((2 * r + 1).choose r : ℝ) := by
          exact_mod_cast hpascal
        linarith
      rw [hodd_eq]
      have hcb1 :
          (fun r : ℕ ↦ (Nat.centralBinom (r + 1) : ℝ) / 2) ~[atTop]
            fun r : ℕ ↦ ((4 : ℝ) ^ (r + 1) / Real.sqrt (Real.pi * ((r + 1 : ℕ) : ℝ))) / 2 :=
        (centralBinom_isEquivalent.comp_tendsto (tendsto_add_atTop_nat 1)).div IsEquivalent.refl
      refine hcb1.trans ?_
      have hmid :
          (fun r : ℕ ↦ ((4 : ℝ) ^ (r + 1) / Real.sqrt (Real.pi * ((r + 1 : ℕ) : ℝ))) / 2) =
            fun r : ℕ ↦ (2 * (4 : ℝ) ^ r) / Real.sqrt (Real.pi * ((r : ℝ) + 1)) := by
        ext r
        push_cast
        rw [pow_succ']
        ring
      have htarget :
          (fun r : ℕ ↦ (2 * (4 : ℝ) ^ r) / Real.sqrt (Real.pi * ((r : ℝ) + 3 / 2))) =
            fun r : ℕ ↦
              (2 : ℝ) ^ (2 * r + 1 + 2 - 1) /
                Real.sqrt (2 * Real.pi * ((2 * r + 1 + 2 : ℕ) : ℝ)) := by
        ext r
        have hpow : (2 : ℝ) ^ (2 * r + 1 + 2 - 1) = 4 * (4 : ℝ) ^ r := by
          rw [show 2 * r + 1 + 2 - 1 = 2 * r + 2 by omega, pow_add, pow_mul]
          norm_num
          ring
        have hsqrt :
            Real.sqrt (2 * Real.pi * ((2 * r + 1 + 2 : ℕ) : ℝ)) =
              2 * Real.sqrt (Real.pi * ((r : ℝ) + 3 / 2)) := by
          push_cast
          rw [show 2 * Real.pi * (2 * (r : ℝ) + 1 + 2) =
            4 * (Real.pi * ((r : ℝ) + 3 / 2)) by ring]
          rw [Real.sqrt_mul (by norm_num), sqrt_four]
        rw [hpow, hsqrt]
        ring
      rw [hmid, ← htarget]
      exact IsEquivalent.refl.div
        ((sqrt_pi_add_isEquivalent 1).trans (sqrt_pi_add_isEquivalent (3 / 2)).symm)
  have hfg_pos :
      ∀ᶠ m : ℕ in atTop,
        (2 : ℝ) ^ (m - 1) / Real.sqrt (2 * Real.pi * m) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    positivity
  have hfg_shift :
      ∀ᶠ k : ℕ in atTop,
        (2 : ℝ) ^ (k + 2 - 1) / Real.sqrt (2 * Real.pi * ((k + 2 : ℕ) : ℝ)) ≠ 0 :=
    (tendsto_add_atTop_nat 2).eventually hfg_pos
  have ht1 :
      Tendsto
        (fun k : ℕ ↦
          (binomLowerBound (k + 2) : ℝ) /
            ((2 : ℝ) ^ (k + 2 - 1) / Real.sqrt (2 * Real.pi * ((k + 2 : ℕ) : ℝ))))
        atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hfg_shift).mp hshift
  refine Asymptotics.isEquivalent_of_tendsto_one ((tendsto_add_atTop_iff_nat 2).mp ?_)
  exact ht1.congr' (by filter_upwards with k; rfl)

/-- Ratio limit $C_m / L_m \to 2$ as $m \to \infty$ (`cor:growth`). -/
theorem tendsto_gammaBoundConst_div_binomLowerBound :
    Tendsto (fun m : ℕ ↦ gammaBoundConst m / (binomLowerBound m : ℝ)) atTop (𝓝 2) := by
  have hdiv := gammaBoundConst_isEquivalent.div binomLowerBound_isEquivalent
  have hratio :
      (fun m : ℕ ↦ gammaBoundConst m / (binomLowerBound m : ℝ)) ~[atTop] fun _ : ℕ ↦ (2 : ℝ) := by
    refine hdiv.trans_eventuallyEq ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hsqrt_ne : Real.sqrt (2 * Real.pi * m) ≠ 0 := by positivity
    have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    dsimp only [Pi.div_apply]
    rw [hpow]
    field_simp
  exact hratio.tendsto_nhds_iff.mpr tendsto_const_nhds

end Papers.arxiv_2611_11550
