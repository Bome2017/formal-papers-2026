module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mashkoor Ali, "Gelation and Positivity of
   Solutions to the Discrete Oort--Hulst--Safronov Coagulation Equation", arXiv:2607.26167,
   https://arxiv.org/abs/2607.26167. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26167.Basic
public import Papers.arxiv_2607_26167.Gelation

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Explicit Kernel Classes, Gelation-Time Bounds, and Initial-Data Monotonicity

This module applies Theorem 3.2 (`finite_time_gelation_and_bound`) to the concrete coagulation
kernel classes studied in Section 3 of `arXiv:2607.26167`, proves monotonicity of the gelation-time
bound with respect to initial data, and provides compiling counterexamples at $a_0 = 1$ for the
omitted $a = a_0$ boundary term in the source's integral-test comparisons.

## Main declarations

* `Papers.arxiv_2607_26167.sum_pnat_ge_le_add_integral`: sharp decreasing-function comparison
  $\sum_{a = a_0}^\infty f(a) \le f(a_0) + \int_{a_0}^\infty f(x)\,dx$ retaining the $a = a_0$
  boundary term.
* `Papers.arxiv_2607_26167.example_power_lower_gelation`,
  `Papers.arxiv_2607_26167.example_power_ratio_gelation`,
  `Papers.arxiv_2607_26167.example_truncated_ratio_gelation`,
  `Papers.arxiv_2607_26167.example_log_ratio_gelation`,
  `Papers.arxiv_2607_26167.example_mixed_poly_log_gelation`: Example 3.3 (1)–(5) with
  repaired explicit upper bounds on $T_{\mathrm{gel}}$, including the boundary case
  $\gamma = 1, \varepsilon > 2$.
* `Papers.arxiv_2607_26167.factorized_kernel_summable_iff`,
  `Papers.arxiv_2607_26167.factorized_kernel_gelation`,
  `Papers.arxiv_2607_26167.factorized_kernel_power_law_gelation`: Proposition 3.4 for factorized
  and perturbed factorized kernels $\Lambda_{i,j} = \theta_i \theta_j + \kappa_{i,j}$ and power-law
  specialization with explicit $T_{\mathrm{gel}}$ bound.
* `Papers.arxiv_2607_26167.polynomial_kernel_summable_iff`,
  `Papers.arxiv_2607_26167.polynomial_kernel_gelation`,
  `Papers.arxiv_2607_26167.multiplicative_kernel_gelation`: Proposition 3.5 for symmetric
  polynomial kernels $\Lambda_{i,j} = i^\alpha j^\beta + i^\beta j^\alpha$ ($\alpha + \beta > 1$)
  and the multiplicative kernel $\Lambda_{i,j} = ij$ at $a_0 = 1, r = 2$.
* `Papers.arxiv_2607_26167.gelationTime_bound_mono`: initial-data monotonicity of the Theorem 3.2
  upper bound with respect to $M_1^{\mathrm{in}} / \mu_0^2$.
* `Papers.arxiv_2607_26167.mult_kernel_ell_gt_sqrt_two`,
  `Papers.arxiv_2607_26167.power_kernel_ell_gt_one`: counterexamples at $a_0 = 1$ showing that
  omitting $f(a_0)$ underestimates $\ell = \sum_{a = a_0}^\infty [\Delta(a)]^{-1/2}$.

## Source correspondence

* `MA-DOHS-25JUL26.tex` (`arXiv:2607.26167`):
  * Example 3.3, items (1)–(5): `example_power_lower_gelation`,
    `example_power_ratio_gelation`, `example_truncated_ratio_gelation`,
    `example_log_ratio_gelation`, `example_mixed_poly_log_gelation`.
  * Proposition 3.4: `factorized_kernel_summable_iff`,
    `factorized_kernel_gelation`, `factorized_kernel_power_law_gelation`.
  * Proposition 3.5: `polynomial_kernel_summable_iff`, `polynomial_kernel_gelation`,
    `multiplicative_kernel_gelation`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2607_26167

/-! ### Decreasing-Function Integral Comparison with Boundary Term -/

/-- Sharp decreasing-function comparison over `ℕ+`: if $f : \mathbb{R} \to \mathbb{R}$ is
nonnegative and antitone on $[a_0, \infty)$ and satisfies $\int_{a_0}^N f(x)\,dx \le I$ for all
$N \ge a_0$, then $\sum_{a = a_0}^\infty f(a)$ converges and satisfies
$\sum_{a = a_0}^\infty f(a) \le f(a_0) + I$. -/
theorem sum_pnat_ge_le_add_integral {f : ℝ → ℝ} {a₀ : ℕ+} {I : ℝ}
    (hf_nonneg : ∀ x : ℝ, ((a₀ : ℕ) : ℝ) ≤ x → 0 ≤ f x)
    (hf_anti : ∀ x y : ℝ, ((a₀ : ℕ) : ℝ) ≤ x → x ≤ y → f y ≤ f x)
    (hf_int : ∀ N : ℕ, (a₀ : ℕ) ≤ N → ∫ x in ((a₀ : ℕ) : ℝ)..(N : ℝ), f x ≤ I) :
    Summable (fun a : ℕ+ ↦ if a₀ ≤ a then f (a : ℕ) else 0) ∧
      (∑' a : ℕ+, if a₀ ≤ a then f (a : ℕ) else 0) ≤ f (a₀ : ℕ) + I := by
  have hI0 : 0 ≤ I := by
    have h0 := hf_int (a₀ : ℕ) le_rfl
    simpa using h0
  refine summable_and_tsum_le_of_sum_Icc_le (fun a ↦ ?_) (fun M ↦ ?_)
  · split_ifs with ha
    · exact hf_nonneg _ (by exact_mod_cast ha)
    · exact le_rfl
  · by_cases hM : M < a₀
    · have hsum0 : ∑ a ∈ Finset.Icc (1 : ℕ+) M, (if a₀ ≤ a then f (a : ℕ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have haM : a ≤ M := (Finset.mem_Icc.mp ha).2
        have hnot : ¬(a₀ ≤ a) := not_le.mpr (lt_of_le_of_lt haM hM)
        simp [hnot]
      rw [hsum0]
      linarith [hf_nonneg (a₀ : ℕ) le_rfl]
    · push Not at hM
      have ha₀_mem : a₀ ∈ Finset.Icc (1 : ℕ+) M := Finset.mem_Icc.mpr ⟨one_le, hM⟩
      have hsplit : ∑ a ∈ Finset.Icc (1 : ℕ+) M, (if a₀ ≤ a then f (a : ℕ) else 0) =
          f (a₀ : ℕ) + ∑ a ∈ Finset.Ioc a₀ M, f (a : ℕ) := by
        rw [← Finset.sum_filter]
        have hflt : (Finset.Icc (1 : ℕ+) M).filter (fun a ↦ a₀ ≤ a) = Finset.Icc a₀ M := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1.2⟩, fun ⟨hx1, hx2⟩ ↦ ⟨⟨one_le, hx2⟩, hx1⟩⟩
        rw [hflt, ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩)]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext x
        simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ioc]
        exact ⟨fun ⟨hne, h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨ne_of_gt h1, le_of_lt h1, h2⟩⟩
      rw [hsplit]
      have htail_le : ∑ a ∈ Finset.Ioc a₀ M, f (a : ℕ) ≤
          ∫ x in ((a₀ : ℕ) : ℝ)..((M : ℕ) : ℝ), f x := by
        have hIoc_eq : ∑ a ∈ Finset.Ioc a₀ M, f (a : ℕ) =
            ∑ k ∈ Finset.Ico (a₀ : ℕ) (M : ℕ), f ((k + 1 : ℕ) : ℝ) := by
          refine Finset.sum_bij (fun a _ ↦ (a : ℕ) - 1) ?_ ?_ ?_ ?_
          · intro a ha
            rw [Finset.mem_Ioc] at ha
            rw [Finset.mem_Ico]
            have h1 : (a₀ : ℕ) < (a : ℕ) := ha.1
            have h2 : (a : ℕ) ≤ (M : ℕ) := ha.2
            omega
          · intro a₁ ha₁ a₂ ha₂ h
            rw [Finset.mem_Ioc] at ha₁ ha₂
            have h1 : (a₀ : ℕ) < (a₁ : ℕ) := ha₁.1
            have h2 : (a₀ : ℕ) < (a₂ : ℕ) := ha₂.1
            apply PNat.eq
            omega
          · intro k hk
            rw [Finset.mem_Ico] at hk
            refine ⟨⟨k + 1, Nat.succ_pos k⟩, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩
            · change (a₀ : ℕ) < k + 1
              omega
            · change k + 1 ≤ (M : ℕ)
              omega
            · simp
          · intro a ha
            rw [Finset.mem_Ioc] at ha
            have h1 : (a₀ : ℕ) < (a : ℕ) := ha.1
            congr 1
            exact_mod_cast (show (a : ℕ) - 1 + 1 = (a : ℕ) by omega).symm
        rw [hIoc_eq]
        have hint_sum : ∫ x in ((a₀ : ℕ) : ℝ)..((M : ℕ) : ℝ), f x =
            ∑ k ∈ Finset.Ico (a₀ : ℕ) (M : ℕ), ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x := by
          have haM : (a₀ : ℕ) ≤ (M : ℕ) := hM
          symm
          refine intervalIntegral.sum_integral_adjacent_intervals_Ico haM fun k hk ↦ ?_
          refine AntitoneOn.intervalIntegrable ?_
          intro x hx y hy hxy
          rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ k)] at hx hy
          exact hf_anti x y (le_trans (by exact_mod_cast hk.1) hx.1) hxy
        rw [hint_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_ico : k ∈ Finset.Ico (a₀ : ℕ) (M : ℕ) := hk
        rw [Finset.mem_Ico] at hk_ico
        have hle1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
        have hconst : ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), f ((k + 1 : ℕ) : ℝ) =
            f ((k + 1 : ℕ) : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          push_cast
          ring
        rw [← hconst]
        refine intervalIntegral.integral_mono_on hle1
          (intervalIntegrable_const) ?_ fun x hx ↦ ?_
        · refine AntitoneOn.intervalIntegrable ?_
          intro x hx y hy hxy
          rw [Set.uIcc_of_le hle1] at hx hy
          exact hf_anti x y (le_trans (by exact_mod_cast hk_ico.1) hx.1) hxy
        · exact hf_anti x ((k + 1 : ℕ) : ℝ) (le_trans (by exact_mod_cast hk_ico.1) hx.1) hx.2
      have hM_nat : (a₀ : ℕ) ≤ (M : ℕ) := hM
      linarith [hf_int (M : ℕ) hM_nat]

/-- Power-law series upper bound with boundary term: for $p > 1$ and $a_0 \in \mathbb{N}_+$,
$\sum_{a = a_0}^\infty a^{-p} \le a_0^{-p} + \frac{a_0^{1 - p}}{p - 1}$. -/
theorem tsum_pnat_rpow_inv_le {p : ℝ} (hp : 1 < p) (a₀ : ℕ+) :
    Summable (fun a : ℕ+ ↦ if a₀ ≤ a then ((a : ℕ) : ℝ) ^ (-p) else 0) ∧
      (∑' a : ℕ+, if a₀ ≤ a then ((a : ℕ) : ℝ) ^ (-p) else 0) ≤
        ((a₀ : ℕ) : ℝ) ^ (-p) + ((a₀ : ℕ) : ℝ) ^ (1 - p) / (p - 1) := by
  have ha₀_pos : (0 : ℝ) < (a₀ : ℕ) := by exact_mod_cast a₀.pos
  refine sum_pnat_ge_le_add_integral
    (fun x hx ↦ Real.rpow_nonneg (le_trans (le_of_lt ha₀_pos) hx) _)
    (fun x y hx hxy ↦ Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha₀_pos hx) hxy (by linarith))
    (fun N hN ↦ ?_)
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le ha₀_pos (by exact_mod_cast hN)
  have haN : ((a₀ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h0_not_mem : (0 : ℝ) ∉ Set.uIcc ((a₀ : ℕ) : ℝ) (N : ℝ) := by
    rw [Set.uIcc_of_le haN]
    intro hmem
    linarith [hmem.1]
  have hftc := integral_rpow (a := ((a₀ : ℕ) : ℝ)) (b := (N : ℝ)) (r := -p)
    (Or.inr ⟨by linarith, h0_not_mem⟩)
  rw [hftc, sub_div]
  have hN_nonneg : 0 ≤ (N : ℝ) ^ (-p + 1) := Real.rpow_nonneg (le_of_lt hN_pos) _
  have hden_neg : -p + 1 < 0 := by linarith
  have hN_term : (N : ℝ) ^ (-p + 1) / (-p + 1) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos hN_nonneg (le_of_lt hden_neg)
  have heq_a₀ : -(((a₀ : ℕ) : ℝ) ^ (-p + 1) / (-p + 1)) =
      ((a₀ : ℕ) : ℝ) ^ (1 - p) / (p - 1) := by
    have h1 : -p + 1 = 1 - p := by ring
    have h2 : 1 - p = -(p - 1) := by ring
    rw [h1, h2, div_neg, neg_neg]
  linarith

/-- Logarithmic series upper bound with boundary term: for $\varepsilon > 0$ and
$a_0 \in \mathbb{N}_+$, $\sum_{a = a_0}^\infty [a \log^{1 + \varepsilon/2}(e + a)]^{-1} \le
[a_0 \log^{1 + \varepsilon/2}(e + a_0)]^{-1} +
\frac{2(e + 1)}{\varepsilon \log^{\varepsilon/2}(e + a_0)}$. -/
theorem tsum_pnat_inv_mul_log_rpow_le {ε : ℝ} (hε : 0 < ε) (a₀ : ℕ+) :
    Summable (fun a : ℕ+ ↦
      if a₀ ≤ a then (((a : ℕ) : ℝ) * (Real.log (Real.exp 1 + (a : ℕ))) ^ (1 + ε / 2))⁻¹ else 0) ∧
      (∑' a : ℕ+,
        if a₀ ≤ a then (((a : ℕ) : ℝ) * (Real.log (Real.exp 1 + (a : ℕ))) ^ (1 + ε / 2))⁻¹ else 0) ≤
        (((a₀ : ℕ) : ℝ) * (Real.log (Real.exp 1 + (a₀ : ℕ))) ^ (1 + ε / 2))⁻¹ +
          2 * (Real.exp 1 + 1) / (ε * (Real.log (Real.exp 1 + (a₀ : ℕ))) ^ (ε / 2)) := by
  have ha₀_pos : (0 : ℝ) < (a₀ : ℕ) := by exact_mod_cast a₀.pos
  have ha₀_one : (1 : ℝ) ≤ (a₀ : ℕ) := by exact_mod_cast (show 1 ≤ (a₀ : ℕ) from a₀.pos)
  let f : ℝ → ℝ := fun x ↦ (x * (Real.log (Real.exp 1 + x)) ^ (1 + ε / 2))⁻¹
  refine sum_pnat_ge_le_add_integral (f := f) (fun x hx ↦ ?_) (fun x y hx hxy ↦ ?_) (fun N hN ↦ ?_)
  · dsimp only [f]
    have hx_pos : 0 < x := lt_of_lt_of_le ha₀_pos hx
    have hlog_pos : 0 < Real.log (Real.exp 1 + x) := Real.log_pos (by linarith [Real.exp_pos 1])
    positivity
  · dsimp only [f]
    have hx_pos : 0 < x := lt_of_lt_of_le ha₀_pos hx
    have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
    have hlog_x : 1 ≤ Real.log (Real.exp 1 + x) := calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 + x) := Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hlog_xy : Real.log (Real.exp 1 + x) ≤ Real.log (Real.exp 1 + y) :=
      Real.log_le_log (by linarith [Real.exp_pos 1]) (by linarith)
    refine inv_anti₀ (mul_pos hx_pos (Real.rpow_pos_of_pos (by linarith) _)) ?_
    exact mul_le_mul hxy (Real.rpow_le_rpow (by linarith) hlog_xy (by linarith))
      (Real.rpow_nonneg (by linarith) _) (le_of_lt hy_pos)
  · have haN : ((a₀ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    let g : ℝ → ℝ := fun x ↦
      (Real.exp 1 + 1) * ((Real.exp 1 + x) * (Real.log (Real.exp 1 + x)) ^ (1 + ε / 2))⁻¹
    let F : ℝ → ℝ := fun x ↦
      -(2 * (Real.exp 1 + 1) / ε) * (Real.log (Real.exp 1 + x)) ^ (-(ε / 2))
    have hF_deriv : ∀ x ∈ Set.uIcc ((a₀ : ℕ) : ℝ) (N : ℝ), HasDerivAt F (g x) x := by
      intro x hx
      rw [Set.uIcc_of_le haN] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le ha₀_pos hx.1
      have harg_pos : 0 < Real.exp 1 + x := by linarith [Real.exp_pos 1]
      have harg_gt1 : 1 < Real.exp 1 + x := by
        linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
      have hlog_pos : 0 < Real.log (Real.exp 1 + x) := Real.log_pos harg_gt1
      have hd_arg : HasDerivAt (fun t : ℝ ↦ Real.exp 1 + t) 1 x :=
        (hasDerivAt_id x).const_add (Real.exp 1)
      have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (Real.exp 1 + t))
          ((Real.exp 1 + x)⁻¹ * 1) x :=
        (Real.hasDerivAt_log (ne_of_gt harg_pos)).comp x hd_arg
      have hd_pow : HasDerivAt (fun t : ℝ ↦ (Real.log (Real.exp 1 + t)) ^ (-(ε / 2)))
          (((Real.exp 1 + x)⁻¹ * 1) * (-(ε / 2)) *
            (Real.log (Real.exp 1 + x)) ^ (-(ε / 2) - 1)) x :=
        hd_log.rpow_const (Or.inl (ne_of_gt hlog_pos))
      have hd_F := hd_pow.const_mul (-(2 * (Real.exp 1 + 1) / ε))
      convert hd_F using 1
      dsimp only [g]
      have hpow_eq : (Real.log (Real.exp 1 + x)) ^ (-(ε / 2) - 1) =
          ((Real.log (Real.exp 1 + x)) ^ (1 + ε / 2))⁻¹ := by
        rw [← Real.rpow_neg (le_of_lt hlog_pos)]
        congr 1
        ring
      rw [hpow_eq, mul_inv]
      field_simp [ne_of_gt hε, ne_of_gt harg_pos,
        ne_of_gt (Real.rpow_pos_of_pos hlog_pos (1 + ε / 2))]
    have hg_cont : ContinuousOn g (Set.uIcc ((a₀ : ℕ) : ℝ) (N : ℝ)) := by
      rw [Set.uIcc_of_le haN]
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le ha₀_pos hx.1
      have harg_pos : 0 < Real.exp 1 + x := by linarith [Real.exp_pos 1]
      have hlog_pos : 0 < Real.log (Real.exp 1 + x) :=
        Real.log_pos (by linarith [Real.one_lt_exp_iff.mpr zero_lt_one])
      refine ContinuousWithinAt.mul continuousWithinAt_const ?_
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.inv₀ ?_ (ne_of_gt (mul_pos harg_pos (Real.rpow_pos_of_pos hlog_pos _)))
      refine ContinuousAt.mul (continuousAt_const.add continuousAt_id) ?_
      exact ((Real.continuousAt_log (ne_of_gt harg_pos)).comp
        (continuousAt_const.add continuousAt_id)).rpow_const (Or.inl (ne_of_gt hlog_pos))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hg_cont.intervalIntegrable
    have hfg : ∫ x in ((a₀ : ℕ) : ℝ)..(N : ℝ), f x ≤ ∫ x in ((a₀ : ℕ) : ℝ)..(N : ℝ), g x := by
      refine intervalIntegral.integral_mono_on haN ?_ hg_cont.intervalIntegrable fun x hx ↦ ?_
      · refine AntitoneOn.intervalIntegrable ?_
        intro x hx y hy hxy
        rw [Set.uIcc_of_le haN] at hx hy
        have hx_pos : 0 < x := lt_of_lt_of_le ha₀_pos hx.1
        have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
        have hlog_x : 1 ≤ Real.log (Real.exp 1 + x) := calc
          (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (Real.exp 1 + x) := Real.log_le_log (Real.exp_pos 1) (by linarith)
        have hlog_xy : Real.log (Real.exp 1 + x) ≤ Real.log (Real.exp 1 + y) :=
          Real.log_le_log (by linarith [Real.exp_pos 1]) (by linarith)
        dsimp only [f]
        refine inv_anti₀ (mul_pos hx_pos (Real.rpow_pos_of_pos (by linarith) _)) ?_
        exact mul_le_mul hxy (Real.rpow_le_rpow (by linarith) hlog_xy (by linarith))
          (Real.rpow_nonneg (by linarith) _) (le_of_lt hy_pos)
      · dsimp only [f, g]
        have hx1 : 1 ≤ x := le_trans ha₀_one hx.1
        have hx_pos : 0 < x := lt_of_lt_of_le ha₀_pos hx.1
        have harg_pos : 0 < Real.exp 1 + x := by linarith [Real.exp_pos 1]
        have hlog_pos : 0 < Real.log (Real.exp 1 + x) :=
          Real.log_pos (by linarith [Real.one_lt_exp_iff.mpr zero_lt_one])
        have hpow_pos : 0 < (Real.log (Real.exp 1 + x)) ^ (1 + ε / 2) :=
          Real.rpow_pos_of_pos hlog_pos _
        have hex_le : Real.exp 1 + x ≤ (Real.exp 1 + 1) * x := by
          nlinarith [Real.exp_pos 1]
        have hrev : x⁻¹ ≤ (Real.exp 1 + 1) * (Real.exp 1 + x)⁻¹ := by
          rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, le_div_iff₀ harg_pos,
            div_mul_eq_mul_div, one_mul, div_le_iff₀ hx_pos]
          linarith
        calc (x * (Real.log (Real.exp 1 + x)) ^ (1 + ε / 2))⁻¹
            = x⁻¹ * ((Real.log (Real.exp 1 + x)) ^ (1 + ε / 2))⁻¹ := mul_inv _ _
          _ ≤ ((Real.exp 1 + 1) * (Real.exp 1 + x)⁻¹) *
                ((Real.log (Real.exp 1 + x)) ^ (1 + ε / 2))⁻¹ :=
              mul_le_mul_of_nonneg_right hrev (inv_nonneg.mpr (le_of_lt hpow_pos))
          _ = (Real.exp 1 + 1) * ((Real.exp 1 + x) *
                (Real.log (Real.exp 1 + x)) ^ (1 + ε / 2))⁻¹ := by
              rw [mul_inv, mul_assoc]
    rw [hftc] at hfg
    dsimp only [F] at hfg
    have hN_log : 0 ≤ Real.log (Real.exp 1 + (N : ℝ)) :=
      Real.log_nonneg (by linarith [Real.exp_pos 1])
    have hN_nonpos :
        -(2 * (Real.exp 1 + 1) / ε) * (Real.log (Real.exp 1 + (N : ℝ))) ^ (-(ε / 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (div_nonneg (by linarith [Real.exp_pos 1]) (le_of_lt hε)))
        (Real.rpow_nonneg hN_log _)
    have ha₀_log : 0 < Real.log (Real.exp 1 + ((a₀ : ℕ) : ℝ)) :=
      Real.log_pos (by linarith [Real.exp_pos 1])
    have ha₀_eq :
        -(-(2 * (Real.exp 1 + 1) / ε) *
            (Real.log (Real.exp 1 + ((a₀ : ℕ) : ℝ))) ^ (-(ε / 2))) =
          2 * (Real.exp 1 + 1) / (ε * (Real.log (Real.exp 1 + ((a₀ : ℕ) : ℝ))) ^ (ε / 2)) := by
      rw [neg_mul, neg_neg, Real.rpow_neg (le_of_lt ha₀_log)]
      ring
    linarith

/-! ### Helper: Lower Bound on `blockIntensity` from Cellwise Lower Bounds -/

private lemma blockIntensity_ge_of_cell_bound {Λ : ℕ+ → ℕ+ → ℝ}
    {r : ℝ} (hr : 1 < r) (a : ℕ+) {B : ℝ}
    (hB : ∀ i j : ℕ+, a ≤ i → (i : ℕ) ≤ Nat.floor (r * (a : ℕ)) →
      a ≤ j → (j : ℕ) ≤ Nat.floor (r * (a : ℕ)) → B ≤ Λ i j) :
    ((a : ℕ) : ℝ) * B ≤ blockIntensity Λ r a :=
  le_blockIntensity_of_forall hr hB

private lemma ratio_ge_inv_of_mem_block {r : ℝ} (hr : 0 < r) {a i j : ℕ+}
    (hai : a ≤ i) (hi : (i : ℕ) ≤ Nat.floor (r * (a : ℕ)))
    (haj : a ≤ j) (hj : (j : ℕ) ≤ Nat.floor (r * (a : ℕ))) :
    r⁻¹ ≤ (((min i j : ℕ+) : ℕ) : ℝ) / (((max i j : ℕ+) : ℕ) : ℝ) := by
  have hmin : (a : ℕ) ≤ (min i j : ℕ+) := le_min hai haj
  have hmax_le : (((max i j : ℕ+) : ℕ) : ℝ) ≤ r * ((a : ℕ) : ℝ) :=
    le_trans (by exact_mod_cast max_le hi hj) (Nat.floor_le (by positivity))
  have hmax_pos : (0 : ℝ) < ((max i j : ℕ+) : ℕ) := by exact_mod_cast (max i j).pos
  rw [inv_eq_one_div, div_le_div_iff₀ hr hmax_pos]
  calc 1 * (((max i j : ℕ+) : ℕ) : ℝ) ≤ r * ((a : ℕ) : ℝ) := by linarith
    _ ≤ r * (((min i j : ℕ+) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hmin) (le_of_lt hr)
    _ = (((min i j : ℕ+) : ℕ) : ℝ) * r := by ring

private lemma rpow_ratio_ge_of_mem_block {r θ : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ) {a i j : ℕ+}
    (hai : a ≤ i) (hi : (i : ℕ) ≤ Nat.floor (r * (a : ℕ)))
    (haj : a ≤ j) (hj : (j : ℕ) ≤ Nat.floor (r * (a : ℕ))) :
    r ^ (-θ) ≤ ((((min i j : ℕ+) : ℕ) : ℝ) / (((max i j : ℕ+) : ℕ) : ℝ)) ^ θ := by
  rw [Real.rpow_neg (le_of_lt hr), ← Real.inv_rpow (le_of_lt hr)]
  exact Real.rpow_le_rpow (by positivity) (ratio_ge_inv_of_mem_block hr hai hi haj hj) hθ

private theorem gelation_and_bound_of_ell_majorant
    {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (hM1In : FiniteMass ωIn)
    {a₀ : ℕ+} {r ellBound : ℝ} (hr : 1 < r)
    (hΔpos : ∀ a : ℕ+, a₀ ≤ a → 0 < blockIntensity Λ r a)
    {g : ℕ+ → ℝ} (hg : Summable g)
    (hdom : ∀ a : ℕ+, (if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) ≤ g a)
    (hg_le : ∑' a : ℕ+, g a ≤ ellBound)
    (hμ0 : 0 < ∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn i else 0) :
    GelationOccurs ωIn ω ∧
      gelationTime ωIn ω ≤ 2 * ellBound ^ 2 * (r / (r - 1)) ^ 2 * totalMass ωIn /
        (∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn i else 0) ^ 2 := by
  have hnn : ∀ a : ℕ+, 0 ≤ (if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) :=
    fun a ↦ by
      split_ifs
      · exact Real.rpow_nonneg (blockIntensity_nonneg hΛ r a) _
      · exact le_rfl
  have hH2 : Summable (fun a : ℕ+ ↦
      if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) :=
    Summable.of_nonneg_of_le hnn hdom hg
  obtain ⟨hgel, hbound⟩ := finite_time_gelation_and_bound hΛ hω hM1In a₀ hr hΔpos hH2 hμ0
  refine ⟨hgel, ?_⟩
  have hell_le : (∑' a : ℕ+,
      if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) ≤ ellBound :=
    le_trans (hH2.tsum_le_tsum hdom hg) hg_le
  have hsq := pow_le_pow_left₀ (tsum_nonneg hnn) hell_le 2
  have hmass_nonneg : 0 ≤ totalMass ωIn :=
    tsum_nonneg fun i ↦ mul_nonneg (Nat.cast_nonneg _) (hω.initial_nonneg i)
  refine le_trans hbound ?_
  gcongr

private theorem gelation_and_bound_of_block_power_lower
    {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (hM1In : FiniteMass ωIn)
    {C₀ γ r : ℝ} (hC₀ : 0 < C₀) (hγ : 1 < γ) (hr : 1 < r)
    (hΔ : ∀ a : ℕ+, C₀ * ((a : ℕ) : ℝ) ^ (1 + γ) ≤ blockIntensity Λ r a)
    (a₀ : ℕ+)
    (hμ0 : 0 < ∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn i else 0) :
    GelationOccurs ωIn ω ∧
      let ellBound := C₀ ^ (-(1 / 2 : ℝ)) * (((a₀ : ℕ) : ℝ) ^ (-((1 + γ) / 2)) +
        ((a₀ : ℕ) : ℝ) ^ ((1 - γ) / 2) / ((γ - 1) / 2))
      gelationTime ωIn ω ≤ 2 * ellBound ^ 2 * (r / (r - 1)) ^ 2 * totalMass ωIn /
        (∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn i else 0) ^ 2 := by
  have hΔpos : ∀ a : ℕ+, a₀ ≤ a → 0 < blockIntensity Λ r a := fun a _ ↦
    lt_of_lt_of_le (mul_pos hC₀ (Real.rpow_pos_of_pos (by exact_mod_cast a.pos) _)) (hΔ a)
  obtain ⟨hsum_p, hle_p⟩ := tsum_pnat_rpow_inv_le (p := (1 + γ) / 2) (by linarith) a₀
  refine gelation_and_bound_of_ell_majorant hΛ hω hM1In hr hΔpos
    (hsum_p.mul_left (C₀ ^ (-(1 / 2 : ℝ)))) (fun a ↦ ?_) ?_ hμ0
  · split_ifs with ha
    · have ha_pos : (0 : ℝ) < (a : ℕ) := by exact_mod_cast a.pos
      have hlow : 0 < C₀ * ((a : ℕ) : ℝ) ^ (1 + γ) :=
        mul_pos hC₀ (Real.rpow_pos_of_pos ha_pos _)
      calc (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ))
          ≤ (C₀ * ((a : ℕ) : ℝ) ^ (1 + γ)) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hlow (hΔ a) (by norm_num)
        _ = C₀ ^ (-(1 / 2 : ℝ)) * ((a : ℕ) : ℝ) ^ (-((1 + γ) / 2)) := by
            rw [Real.mul_rpow (le_of_lt hC₀) (Real.rpow_nonneg (le_of_lt ha_pos) _),
              ← Real.rpow_mul (le_of_lt ha_pos)]
            congr 2; ring
    · simp
  · rw [tsum_mul_left]
    have hpow_eq : (1 : ℝ) - (1 + γ) / 2 = (1 - γ) / 2 := by ring
    have hden_eq : (1 + γ) / 2 - 1 = (γ - 1) / 2 := by ring
    rw [hpow_eq, hden_eq] at hle_p
    exact mul_le_mul_of_nonneg_left hle_p (by positivity)

private theorem gelation_and_bound_of_block_log_lower
    {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (hM1In : FiniteMass ωIn)
    {C₀ ε r : ℝ} (hC₀ : 0 < C₀) (hε : 0 < ε) (hr : 1 < r)
    (hΔ : ∀ a : ℕ+, C₀ * ((a : ℕ) : ℝ) ^ (2 : ℝ) *
      (Real.log (Real.exp 1 + (a : ℕ))) ^ (2 + ε) ≤ blockIntensity Λ r a)
    (a₀ : ℕ+)
    (hμ0 : 0 < ∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn i else 0) :
    GelationOccurs ωIn ω ∧
      let ellBound := C₀ ^ (-(1 / 2 : ℝ)) *
        ((((a₀ : ℕ) : ℝ) * (Real.log (Real.exp 1 + (a₀ : ℕ))) ^ (1 + ε / 2))⁻¹ +
          2 * (Real.exp 1 + 1) / (ε * (Real.log (Real.exp 1 + (a₀ : ℕ))) ^ (ε / 2)))
      gelationTime ωIn ω ≤ 2 * ellBound ^ 2 * (r / (r - 1)) ^ 2 * totalMass ωIn /
        (∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn i else 0) ^ 2 := by
  have hΔpos : ∀ a : ℕ+, a₀ ≤ a → 0 < blockIntensity Λ r a := fun a _ ↦ by
    have ha_pos : (0 : ℝ) < (a : ℕ) := by exact_mod_cast a.pos
    have hlog_pos : 0 < Real.log (Real.exp 1 + (a : ℕ)) :=
      Real.log_pos (by linarith [Real.one_lt_exp_iff.mpr zero_lt_one])
    exact lt_of_lt_of_le (mul_pos (mul_pos hC₀ (Real.rpow_pos_of_pos ha_pos _))
      (Real.rpow_pos_of_pos hlog_pos _)) (hΔ a)
  obtain ⟨hsum_log, hle_log⟩ := tsum_pnat_inv_mul_log_rpow_le hε a₀
  refine gelation_and_bound_of_ell_majorant hΛ hω hM1In hr hΔpos
    (hsum_log.mul_left (C₀ ^ (-(1 / 2 : ℝ)))) (fun a ↦ ?_) ?_ hμ0
  · split_ifs with ha
    · have ha_pos : (0 : ℝ) < (a : ℕ) := by exact_mod_cast a.pos
      have hlog_pos : 0 < Real.log (Real.exp 1 + (a : ℕ)) :=
        Real.log_pos (by linarith [Real.one_lt_exp_iff.mpr zero_lt_one])
      have hlow_pos : 0 < C₀ * ((a : ℕ) : ℝ) ^ (2 : ℝ) *
          (Real.log (Real.exp 1 + (a : ℕ))) ^ (2 + ε) :=
        mul_pos (mul_pos hC₀ (Real.rpow_pos_of_pos ha_pos _)) (Real.rpow_pos_of_pos hlog_pos _)
      calc (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ))
          ≤ (C₀ * ((a : ℕ) : ℝ) ^ (2 : ℝ) *
              (Real.log (Real.exp 1 + (a : ℕ))) ^ (2 + ε)) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hlow_pos (hΔ a) (by norm_num)
        _ = C₀ ^ (-(1 / 2 : ℝ)) *
              (((a : ℕ) : ℝ) * (Real.log (Real.exp 1 + (a : ℕ))) ^ (1 + ε / 2))⁻¹ := by
            rw [Real.mul_rpow (mul_nonneg (le_of_lt hC₀) (Real.rpow_nonneg (le_of_lt ha_pos) _))
              (Real.rpow_nonneg (le_of_lt hlog_pos) _),
              Real.mul_rpow (le_of_lt hC₀) (Real.rpow_nonneg (le_of_lt ha_pos) _),
              ← Real.rpow_mul (le_of_lt ha_pos), ← Real.rpow_mul (le_of_lt hlog_pos),
              show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by ring,
              show (2 + ε) * -(1 / 2 : ℝ) = -(1 + ε / 2) by ring,
              Real.rpow_neg (le_of_lt ha_pos), Real.rpow_neg (le_of_lt hlog_pos),
              Real.rpow_one, mul_inv, mul_assoc]
    · simp
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hle_log (by positivity)

/-! ### Example 3.3: Five Concrete Kernel Families -/

/-- **Example 3.3 (1)**: Kernels satisfying $\Lambda_{i,j} \ge C_0 (i \wedge j)^\gamma$ with
$\gamma > 1$ and $C_0 > 0$ satisfy $\Delta(a) \ge C_0 a^{1 + \gamma}$ and gel in finite time
with repaired explicit gelation-time upper bound retaining the $a = a_0$ boundary term. -/
theorem example_power_lower_gelation {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (hM1In : FiniteMass ωIn)
    {C₀ γ r : ℝ} (hC₀ : 0 < C₀) (hγ : 1 < γ) (hr : 1 < r)
    (hker : ∀ i j : ℕ+, C₀ * (((min i j : ℕ+) : ℕ) : ℝ) ^ γ ≤ Λ i j)
    (a₀ : ℕ+)
    (hμ0 : 0 < ∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn i else 0) :
    GelationOccurs ωIn ω ∧
      let ellBound := C₀ ^ (-(1 / 2 : ℝ)) * (((a₀ : ℕ) : ℝ) ^ (-((1 + γ) / 2)) +
        ((a₀ : ℕ) : ℝ) ^ ((1 - γ) / 2) / ((γ - 1) / 2))
      gelationTime ωIn ω ≤ 2 * ellBound ^ 2 * (r / (r - 1)) ^ 2 * totalMass ωIn /
        (∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn i else 0) ^ 2 := by
  refine gelation_and_bound_of_block_power_lower hΛ hω hM1In hC₀ hγ hr (fun a ↦ ?_) a₀ hμ0
  have ha_pos : (0 : ℝ) < (a : ℕ) := by exact_mod_cast a.pos
  have hcell := blockIntensity_ge_of_cell_bound hr a (B := C₀ * ((a : ℕ) : ℝ) ^ γ)
    fun i j hai _ haj _ ↦ by
      have hmin : (a : ℕ) ≤ (min i j : ℕ+) := le_min hai haj
      calc C₀ * ((a : ℕ) : ℝ) ^ γ
          ≤ C₀ * (((min i j : ℕ+) : ℕ) : ℝ) ^ γ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_of_lt ha_pos)
              (by exact_mod_cast hmin) (by linarith)) (le_of_lt hC₀)
        _ ≤ Λ i j := hker i j
  calc C₀ * ((a : ℕ) : ℝ) ^ (1 + γ)
      = C₀ * (((a : ℕ) : ℝ) ^ (1 : ℝ) * ((a : ℕ) : ℝ) ^ γ) := by
          rw [Real.rpow_add ha_pos]
    _ = ((a : ℕ) : ℝ) * (C₀ * ((a : ℕ) : ℝ) ^ γ) := by rw [Real.rpow_one]; ring
    _ ≤ blockIntensity Λ r a := hcell

/-- **Example 3.3 (2)**: Power-law kernels with ratio factor
$\Lambda_{i,j} = \rho (i \wedge j)^\gamma ((i \wedge j)/(i \vee j))^\theta$ ($\gamma > 1$,
$\rho > 0$, $\theta \ge 0$) satisfy $\Lambda_{i,j} \ge \rho r^{-\theta} (i \wedge j)^\gamma$ on
each block $[a, \lfloor ra \rfloor]^2$ and gel in finite time with explicit upper bound. -/
theorem example_power_ratio_gelation {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (hM1In : FiniteMass ωIn)
    {ρ γ θ r : ℝ} (hρ : 0 < ρ) (hγ : 1 < γ) (hθ : 0 ≤ θ) (hr : 1 < r)
    (hker : ∀ i j : ℕ+,
      Λ i j = ρ * (((min i j : ℕ+) : ℕ) : ℝ) ^ γ *
        ((((min i j : ℕ+) : ℕ) : ℝ) / (((max i j : ℕ+) : ℕ) : ℝ)) ^ θ)
    (a₀ : ℕ+)
    (hμ0 : 0 < ∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn i else 0) :
    GelationOccurs ωIn ω ∧
      let ellBound := (ρ * r ^ (-θ)) ^ (-(1 / 2 : ℝ)) * (((a₀ : ℕ) : ℝ) ^ (-((1 + γ) / 2)) +
        ((a₀ : ℕ) : ℝ) ^ ((1 - γ) / 2) / ((γ - 1) / 2))
      gelationTime ωIn ω ≤ 2 * ellBound ^ 2 * (r / (r - 1)) ^ 2 * totalMass ωIn /
        (∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn i else 0) ^ 2 := by
  have hC₀ : 0 < ρ * r ^ (-θ) := mul_pos hρ (Real.rpow_pos_of_pos (by linarith) _)
  refine gelation_and_bound_of_block_power_lower hΛ hω hM1In hC₀ hγ hr (fun a ↦ ?_) a₀ hμ0
  have ha_pos : (0 : ℝ) < (a : ℕ) := by exact_mod_cast a.pos
  have hcell := blockIntensity_ge_of_cell_bound hr a
    (B := (ρ * r ^ (-θ)) * ((a : ℕ) : ℝ) ^ γ) fun i j hai hi haj hj ↦ by
      have hker_ij := hker i j
      have hmin : (a : ℕ) ≤ (min i j : ℕ+) := le_min hai haj
      have hpow_ratio := rpow_ratio_ge_of_mem_block (by linarith) hθ hai hi haj hj
      have hpow_min : ((a : ℕ) : ℝ) ^ γ ≤ (((min i j : ℕ+) : ℕ) : ℝ) ^ γ :=
        Real.rpow_le_rpow (le_of_lt ha_pos) (by exact_mod_cast hmin) (by linarith)
      calc (ρ * r ^ (-θ)) * ((a : ℕ) : ℝ) ^ γ
          = ρ * (((a : ℕ) : ℝ) ^ γ * r ^ (-θ)) := by ring
        _ ≤ ρ * ((((min i j : ℕ+) : ℕ) : ℝ) ^ γ *
              ((((min i j : ℕ+) : ℕ) : ℝ) / (((max i j : ℕ+) : ℕ) : ℝ)) ^ θ) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hρ)
            exact mul_le_mul hpow_min hpow_ratio (Real.rpow_nonneg (by linarith) _)
              (Real.rpow_nonneg (by positivity) _)
        _ = Λ i j := by rw [hker_ij]; ring
  calc (ρ * r ^ (-θ)) * ((a : ℕ) : ℝ) ^ (1 + γ)
      = (ρ * r ^ (-θ)) * (((a : ℕ) : ℝ) ^ (1 : ℝ) * ((a : ℕ) : ℝ) ^ γ) := by
          rw [Real.rpow_add ha_pos]
    _ = ((a : ℕ) : ℝ) * ((ρ * r ^ (-θ)) * ((a : ℕ) : ℝ) ^ γ) := by rw [Real.rpow_one]; ring
    _ ≤ blockIntensity Λ r a := hcell

/-- **Example 3.3 (4)**: One-homogeneous kernels with logarithmic correction
$\Lambda_{i,j} = (i \wedge j)((i \wedge j)/(i \vee j))^\theta
\log^{2 + \varepsilon}(e + i \wedge j)$ ($\varepsilon > 0, \theta \ge 0$) gel in finite time
for any $r > 1$ with explicit upper bound. -/
theorem example_log_ratio_gelation {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (hM1In : FiniteMass ωIn)
    {ε θ r : ℝ} (hε : 0 < ε) (hθ : 0 ≤ θ) (hr : 1 < r)
    (hker : ∀ i j : ℕ+,
      Λ i j = (((min i j : ℕ+) : ℕ) : ℝ) *
        ((((min i j : ℕ+) : ℕ) : ℝ) / (((max i j : ℕ+) : ℕ) : ℝ)) ^ θ *
        (Real.log (Real.exp 1 + (((min i j : ℕ+) : ℕ) : ℝ))) ^ (2 + ε))
    (a₀ : ℕ+)
    (hμ0 : 0 < ∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn i else 0) :
    GelationOccurs ωIn ω ∧
      let ellBound := (r ^ (-θ)) ^ (-(1 / 2 : ℝ)) *
        ((((a₀ : ℕ) : ℝ) * (Real.log (Real.exp 1 + (a₀ : ℕ))) ^ (1 + ε / 2))⁻¹ +
          2 * (Real.exp 1 + 1) / (ε * (Real.log (Real.exp 1 + (a₀ : ℕ))) ^ (ε / 2)))
      gelationTime ωIn ω ≤
        2 * ellBound ^ 2 * (r / (r - 1)) ^ 2 * totalMass ωIn /
          (∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn i else 0) ^ 2 := by
  have hc : 0 < r ^ (-θ) := Real.rpow_pos_of_pos (by linarith) _
  refine gelation_and_bound_of_block_log_lower hΛ hω hM1In hc hε hr (fun a ↦ ?_) a₀ hμ0
  have ha_pos : (0 : ℝ) < (a : ℕ) := by exact_mod_cast a.pos
  have hlog_a : 1 ≤ Real.log (Real.exp 1 + (a : ℕ)) := calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 + (a : ℕ)) := Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hcell := blockIntensity_ge_of_cell_bound hr a
    (B := r ^ (-θ) * ((a : ℕ) : ℝ) * (Real.log (Real.exp 1 + (a : ℕ))) ^ (2 + ε))
    fun i j hai hi haj hj ↦ by
      have hker_ij := hker i j
      have hmin : (a : ℕ) ≤ (min i j : ℕ+) := le_min hai haj
      have hpow_ratio := rpow_ratio_ge_of_mem_block (by linarith) hθ hai hi haj hj
      have hlog_min : (Real.log (Real.exp 1 + (a : ℕ))) ^ (2 + ε) ≤
          (Real.log (Real.exp 1 + (((min i j : ℕ+) : ℕ) : ℝ))) ^ (2 + ε) :=
        Real.rpow_le_rpow (by linarith)
          (Real.log_le_log (by linarith [Real.exp_pos 1])
            (add_le_add_right (by exact_mod_cast hmin) _))
          (by linarith)
      have h1 : r ^ (-θ) * ((a : ℕ) : ℝ) ≤
          (((min i j : ℕ+) : ℕ) : ℝ) *
            ((((min i j : ℕ+) : ℕ) : ℝ) / (((max i j : ℕ+) : ℕ) : ℝ)) ^ θ := by
        calc r ^ (-θ) * ((a : ℕ) : ℝ) = ((a : ℕ) : ℝ) * r ^ (-θ) := by ring
          _ ≤ (((min i j : ℕ+) : ℕ) : ℝ) *
                ((((min i j : ℕ+) : ℕ) : ℝ) / (((max i j : ℕ+) : ℕ) : ℝ)) ^ θ :=
              mul_le_mul (by exact_mod_cast hmin) hpow_ratio (by positivity)
                (Nat.cast_nonneg _)
      calc r ^ (-θ) * ((a : ℕ) : ℝ) * (Real.log (Real.exp 1 + (a : ℕ))) ^ (2 + ε)
          ≤ ((((min i j : ℕ+) : ℕ) : ℝ) *
              ((((min i j : ℕ+) : ℕ) : ℝ) / (((max i j : ℕ+) : ℕ) : ℝ)) ^ θ) *
            (Real.log (Real.exp 1 + (((min i j : ℕ+) : ℕ) : ℝ))) ^ (2 + ε) :=
            mul_le_mul h1 hlog_min (by positivity) (by positivity)
        _ = Λ i j := hker_ij.symm
  calc r ^ (-θ) * ((a : ℕ) : ℝ) ^ (2 : ℝ) * (Real.log (Real.exp 1 + (a : ℕ))) ^ (2 + ε)
      = ((a : ℕ) : ℝ) * (r ^ (-θ) * ((a : ℕ) : ℝ) *
          (Real.log (Real.exp 1 + (a : ℕ))) ^ (2 + ε)) := by
          rw [Real.rpow_two]; ring
    _ ≤ blockIntensity Λ r a := hcell

/-- **Example 3.3 (3)**: Truncated-ratio kernels
$\Lambda_{i,j} = (i \wedge j)\max(0, \frac{i \wedge j}{i \vee j} - \frac{1}{2})^\theta
\log^{2 + \varepsilon}(e + i \wedge j)$ ($\varepsilon > 0, \theta \ge 0$) gel in finite time
for any $r \in (1, 2)$ with explicit upper bound. -/
theorem example_truncated_ratio_gelation {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (hM1In : FiniteMass ωIn)
    {ε θ r : ℝ} (hε : 0 < ε) (hθ : 0 ≤ θ) (hr1 : 1 < r) (hr2 : r < 2)
    (hker : ∀ i j : ℕ+,
      Λ i j = (((min i j : ℕ+) : ℕ) : ℝ) *
        (max 0 ((((min i j : ℕ+) : ℕ) : ℝ) / (((max i j : ℕ+) : ℕ) : ℝ) - 1 / 2)) ^ θ *
        (Real.log (Real.exp 1 + (((min i j : ℕ+) : ℕ) : ℝ))) ^ (2 + ε))
    (a₀ : ℕ+)
    (hμ0 : 0 < ∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn i else 0) :
    GelationOccurs ωIn ω ∧
      let ellBound := ((1 / r - 1 / 2) ^ θ) ^ (-(1 / 2 : ℝ)) *
        ((((a₀ : ℕ) : ℝ) * (Real.log (Real.exp 1 + (a₀ : ℕ))) ^ (1 + ε / 2))⁻¹ +
          2 * (Real.exp 1 + 1) / (ε * (Real.log (Real.exp 1 + (a₀ : ℕ))) ^ (ε / 2)))
      gelationTime ωIn ω ≤
        2 * ellBound ^ 2 * (r / (r - 1)) ^ 2 * totalMass ωIn /
          (∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn i else 0) ^ 2 := by
  have hgap : 0 < 1 / r - 1 / 2 := by
    rw [sub_pos, one_div_lt_one_div (by norm_num) (by linarith)]
    exact hr2
  have hc : 0 < (1 / r - 1 / 2) ^ θ := Real.rpow_pos_of_pos hgap _
  refine gelation_and_bound_of_block_log_lower hΛ hω hM1In hc hε hr1 (fun a ↦ ?_) a₀ hμ0
  have ha_pos : (0 : ℝ) < (a : ℕ) := by exact_mod_cast a.pos
  have hcell := blockIntensity_ge_of_cell_bound hr1 a
    (B := (1 / r - 1 / 2) ^ θ * ((a : ℕ) : ℝ) *
      (Real.log (Real.exp 1 + (a : ℕ))) ^ (2 + ε))
    fun i j hai hi haj hj ↦ by
      have hker_ij := hker i j
      have hmin : (a : ℕ) ≤ (min i j : ℕ+) := le_min hai haj
      have hratio := ratio_ge_inv_of_mem_block (by linarith) hai hi haj hj
      have htrunc : 1 / r - 1 / 2 ≤
          max 0 ((((min i j : ℕ+) : ℕ) : ℝ) / (((max i j : ℕ+) : ℕ) : ℝ) - 1 / 2) := by
        refine le_trans ?_ (le_max_right _ _)
        rw [one_div]
        linarith
      have hpow_trunc : (1 / r - 1 / 2) ^ θ ≤
          (max 0 ((((min i j : ℕ+) : ℕ) : ℝ) / (((max i j : ℕ+) : ℕ) : ℝ) - 1 / 2)) ^ θ :=
        Real.rpow_le_rpow (le_of_lt hgap) htrunc hθ
      have hlog_min : (Real.log (Real.exp 1 + (a : ℕ))) ^ (2 + ε) ≤
          (Real.log (Real.exp 1 + (((min i j : ℕ+) : ℕ) : ℝ))) ^ (2 + ε) :=
        Real.rpow_le_rpow
          (le_of_lt (Real.log_pos (by linarith [Real.one_lt_exp_iff.mpr zero_lt_one])))
          (Real.log_le_log (by linarith [Real.exp_pos 1])
            (add_le_add_right (by exact_mod_cast hmin) _))
          (by linarith)
      have h1 : (1 / r - 1 / 2) ^ θ * ((a : ℕ) : ℝ) ≤
          (((min i j : ℕ+) : ℕ) : ℝ) *
            (max 0 ((((min i j : ℕ+) : ℕ) : ℝ) / (((max i j : ℕ+) : ℕ) : ℝ) - 1 / 2)) ^ θ := by
        calc (1 / r - 1 / 2) ^ θ * ((a : ℕ) : ℝ) = ((a : ℕ) : ℝ) * (1 / r - 1 / 2) ^ θ := by ring
          _ ≤ (((min i j : ℕ+) : ℕ) : ℝ) *
                (max 0 ((((min i j : ℕ+) : ℕ) : ℝ) / (((max i j : ℕ+) : ℕ) : ℝ) - 1 / 2)) ^ θ :=
              mul_le_mul (by exact_mod_cast hmin) hpow_trunc (by positivity)
                (Nat.cast_nonneg _)
      have hlog_pos_a : 0 ≤ (Real.log (Real.exp 1 + (a : ℕ))) ^ (2 + ε) :=
        Real.rpow_nonneg
          (le_of_lt (Real.log_pos (by linarith [Real.one_lt_exp_iff.mpr zero_lt_one]))) _
      calc (1 / r - 1 / 2) ^ θ * ((a : ℕ) : ℝ) * (Real.log (Real.exp 1 + (a : ℕ))) ^ (2 + ε)
          ≤ ((((min i j : ℕ+) : ℕ) : ℝ) *
              (max 0 ((((min i j : ℕ+) : ℕ) : ℝ) /
                (((max i j : ℕ+) : ℕ) : ℝ) - 1 / 2)) ^ θ) *
            (Real.log (Real.exp 1 + (((min i j : ℕ+) : ℕ) : ℝ))) ^ (2 + ε) :=
            mul_le_mul h1 hlog_min hlog_pos_a (by positivity)
        _ = Λ i j := hker_ij.symm
  calc (1 / r - 1 / 2) ^ θ * ((a : ℕ) : ℝ) ^ (2 : ℝ) *
        (Real.log (Real.exp 1 + (a : ℕ))) ^ (2 + ε)
      = ((a : ℕ) : ℝ) * ((1 / r - 1 / 2) ^ θ * ((a : ℕ) : ℝ) *
          (Real.log (Real.exp 1 + (a : ℕ))) ^ (2 + ε)) := by
          rw [Real.rpow_two]; ring
    _ ≤ blockIntensity Λ r a := hcell

/-- **Example 3.3 (5)**: Mixed polynomial-logarithmic kernels
$\Lambda_{i,j} \ge C_0 (i \wedge j)^\gamma ((i \wedge j)/(i \vee j))^\theta
\log^\varepsilon(e + i \wedge j)$ gel in finite time with explicit upper bound whenever
$\gamma > 1, \theta \ge 0, \varepsilon \ge 0$, and in the boundary case $\gamma = 1$ whenever
$\varepsilon > 2$. -/
theorem example_mixed_poly_log_gelation {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (hM1In : FiniteMass ωIn)
    {C₀ γ θ ε r : ℝ} (hC₀ : 0 < C₀) (hθ : 0 ≤ θ) (hr : 1 < r)
    (hreg : (1 < γ ∧ 0 ≤ ε) ∨ (γ = 1 ∧ 2 < ε))
    (hker : ∀ i j : ℕ+,
      C₀ * (((min i j : ℕ+) : ℕ) : ℝ) ^ γ *
        ((((min i j : ℕ+) : ℕ) : ℝ) / (((max i j : ℕ+) : ℕ) : ℝ)) ^ θ *
        (Real.log (Real.exp 1 + (((min i j : ℕ+) : ℕ) : ℝ))) ^ ε ≤ Λ i j)
    (a₀ : ℕ+)
    (hμ0 : 0 < ∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn i else 0) :
    GelationOccurs ωIn ω ∧
      let ellBound := if 1 < γ then
        (C₀ * r ^ (-θ)) ^ (-(1 / 2 : ℝ)) *
          (((a₀ : ℕ) : ℝ) ^ (-((1 + γ) / 2)) +
            ((a₀ : ℕ) : ℝ) ^ ((1 - γ) / 2) / ((γ - 1) / 2))
      else
        (C₀ * r ^ (-θ)) ^ (-(1 / 2 : ℝ)) *
          ((((a₀ : ℕ) : ℝ) * (Real.log (Real.exp 1 + (a₀ : ℕ))) ^ (1 + (ε - 2) / 2))⁻¹ +
            2 * (Real.exp 1 + 1) / ((ε - 2) * (Real.log (Real.exp 1 + (a₀ : ℕ))) ^ ((ε - 2) / 2)))
      gelationTime ωIn ω ≤
        2 * ellBound ^ 2 * (r / (r - 1)) ^ 2 * totalMass ωIn /
          (∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn i else 0) ^ 2 := by
  have hC₀' : 0 < C₀ * r ^ (-θ) := mul_pos hC₀ (Real.rpow_pos_of_pos (by linarith) _)
  rcases hreg with ⟨hγ, hε⟩ | ⟨rfl, hε⟩
  · simp only [hγ, ↓reduceIte]
    refine gelation_and_bound_of_block_power_lower hΛ hω hM1In hC₀' hγ hr (fun a ↦ ?_) a₀ hμ0
    have ha_pos : (0 : ℝ) < (a : ℕ) := by exact_mod_cast a.pos
    have hcell := blockIntensity_ge_of_cell_bound hr a
      (B := (C₀ * r ^ (-θ)) * ((a : ℕ) : ℝ) ^ γ) fun i j hai hi haj hj ↦ by
        have hmin : (a : ℕ) ≤ (min i j : ℕ+) := le_min hai haj
        have hpow_ratio := rpow_ratio_ge_of_mem_block (by linarith) hθ hai hi haj hj
        have hpow_min : ((a : ℕ) : ℝ) ^ γ ≤ (((min i j : ℕ+) : ℕ) : ℝ) ^ γ :=
          Real.rpow_le_rpow (le_of_lt ha_pos) (by exact_mod_cast hmin) (by linarith)
        have hlog1 : 1 ≤ Real.log (Real.exp 1 + (((min i j : ℕ+) : ℕ) : ℝ)) := calc
          (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (Real.exp 1 + (((min i j : ℕ+) : ℕ) : ℝ)) :=
            Real.log_le_log (Real.exp_pos 1) (by linarith)
        have hlog_pow : 1 ≤ (Real.log (Real.exp 1 + (((min i j : ℕ+) : ℕ) : ℝ))) ^ ε :=
          Real.one_le_rpow hlog1 hε
        have h1 : (C₀ * r ^ (-θ)) * ((a : ℕ) : ℝ) ^ γ ≤
            C₀ * (((min i j : ℕ+) : ℕ) : ℝ) ^ γ *
              ((((min i j : ℕ+) : ℕ) : ℝ) / (((max i j : ℕ+) : ℕ) : ℝ)) ^ θ := by
          calc (C₀ * r ^ (-θ)) * ((a : ℕ) : ℝ) ^ γ
              = C₀ * (((a : ℕ) : ℝ) ^ γ * r ^ (-θ)) := by ring
            _ ≤ C₀ * ((((min i j : ℕ+) : ℕ) : ℝ) ^ γ *
                  ((((min i j : ℕ+) : ℕ) : ℝ) / (((max i j : ℕ+) : ℕ) : ℝ)) ^ θ) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hpow_min hpow_ratio (by positivity) (by positivity))
                  (le_of_lt hC₀)
            _ = C₀ * (((min i j : ℕ+) : ℕ) : ℝ) ^ γ *
                  ((((min i j : ℕ+) : ℕ) : ℝ) / (((max i j : ℕ+) : ℕ) : ℝ)) ^ θ := by ring
        exact le_trans (le_mul_of_one_le_right (by positivity) hlog_pow)
          (le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) (hker i j))
    calc (C₀ * r ^ (-θ)) * ((a : ℕ) : ℝ) ^ (1 + γ)
        = (C₀ * r ^ (-θ)) * (((a : ℕ) : ℝ) ^ (1 : ℝ) * ((a : ℕ) : ℝ) ^ γ) := by
            rw [Real.rpow_add ha_pos]
      _ = ((a : ℕ) : ℝ) * ((C₀ * r ^ (-θ)) * ((a : ℕ) : ℝ) ^ γ) := by rw [Real.rpow_one]; ring
      _ ≤ blockIntensity Λ r a := hcell
  · simp only [lt_irrefl (1 : ℝ), ↓reduceIte]
    let δ : ℝ := ε - 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    refine gelation_and_bound_of_block_log_lower hΛ hω hM1In hC₀' hδ hr (fun a ↦ ?_) a₀ hμ0
    have ha_pos : (0 : ℝ) < (a : ℕ) := by exact_mod_cast a.pos
    have hcell := blockIntensity_ge_of_cell_bound hr a
      (B := (C₀ * r ^ (-θ)) * ((a : ℕ) : ℝ) * (Real.log (Real.exp 1 + (a : ℕ))) ^ (2 + δ))
      fun i j hai hi haj hj ↦ by
        have hmin : (a : ℕ) ≤ (min i j : ℕ+) := le_min hai haj
        have hpow_ratio := rpow_ratio_ge_of_mem_block (by linarith) hθ hai hi haj hj
        have hlog_min : (Real.log (Real.exp 1 + (a : ℕ))) ^ (2 + δ) ≤
            (Real.log (Real.exp 1 + (((min i j : ℕ+) : ℕ) : ℝ))) ^ ε := by
          have h2δ : 2 + δ = ε := by dsimp [δ]; ring
          rw [h2δ]
          exact Real.rpow_le_rpow
            (le_of_lt (Real.log_pos (by linarith [Real.one_lt_exp_iff.mpr zero_lt_one])))
            (Real.log_le_log (by linarith [Real.exp_pos 1])
              (add_le_add_right (by exact_mod_cast hmin) _))
            (by linarith)
        have h1 : (C₀ * r ^ (-θ)) * ((a : ℕ) : ℝ) ≤
            C₀ * (((min i j : ℕ+) : ℕ) : ℝ) ^ (1 : ℝ) *
              ((((min i j : ℕ+) : ℕ) : ℝ) / (((max i j : ℕ+) : ℕ) : ℝ)) ^ θ := by
          rw [Real.rpow_one]
          calc (C₀ * r ^ (-θ)) * ((a : ℕ) : ℝ) = C₀ * (((a : ℕ) : ℝ) * r ^ (-θ)) := by ring
            _ ≤ C₀ * ((((min i j : ℕ+) : ℕ) : ℝ) *
                  ((((min i j : ℕ+) : ℕ) : ℝ) / (((max i j : ℕ+) : ℕ) : ℝ)) ^ θ) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (by exact_mod_cast hmin) hpow_ratio (by positivity)
                    (Nat.cast_nonneg _))
                  (le_of_lt hC₀)
            _ = C₀ * (((min i j : ℕ+) : ℕ) : ℝ) *
                  ((((min i j : ℕ+) : ℕ) : ℝ) / (((max i j : ℕ+) : ℕ) : ℝ)) ^ θ := by ring
        have hlog_pos_a : 0 ≤ (Real.log (Real.exp 1 + (a : ℕ))) ^ (2 + δ) :=
          Real.rpow_nonneg
            (le_of_lt (Real.log_pos (by linarith [Real.one_lt_exp_iff.mpr zero_lt_one]))) _
        exact le_trans (mul_le_mul h1 hlog_min hlog_pos_a (by positivity)) (hker i j)
    calc (C₀ * r ^ (-θ)) * ((a : ℕ) : ℝ) ^ (2 : ℝ) *
          (Real.log (Real.exp 1 + (a : ℕ))) ^ (2 + δ)
        = ((a : ℕ) : ℝ) * ((C₀ * r ^ (-θ)) * ((a : ℕ) : ℝ) *
            (Real.log (Real.exp 1 + (a : ℕ))) ^ (2 + δ)) := by rw [Real.rpow_two]; ring
      _ ≤ blockIntensity Λ r a := hcell

/-! ### Proposition 3.4: Factorized and Perturbed Factorized Kernels -/

/-- **Proposition 3.4**: for a non-decreasing sequence
$\theta : \mathbb{N}_+ \to (0, \infty)$ and exact factorized kernel
$\Lambda_{i,j} = \theta_i \theta_j$, we have $\Delta(a) = a \theta_a^2$ for every $r > 1$, so
hypothesis (3.3) holds if and only if
$\sum_{a = a_0}^\infty (\sqrt{a}\,\theta_a)^{-1} < \infty$. -/
theorem factorized_kernel_summable_iff {Λ : ℕ+ → ℕ+ → ℝ} {θ : ℕ+ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hθ_pos : ∀ i : ℕ+, 0 < θ i) (hθ_mono : Monotone θ)
    (hker : ∀ i j : ℕ+, Λ i j = θ i * θ j)
    (a₀ : ℕ+) {r : ℝ} (hr : 1 < r) :
    Summable (fun a : ℕ+ ↦ if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) ↔
      Summable (fun a : ℕ+ ↦ if a₀ ≤ a then (((a : ℕ) : ℝ) ^ (1 / 2 : ℝ) * θ a)⁻¹ else 0) := by
  have hΔ_eq : ∀ a : ℕ+, blockIntensity Λ r a = ((a : ℕ) : ℝ) * (θ a) ^ 2 := by
    intro a
    have ha_pos : (0 : ℝ) < (a : ℕ) := by exact_mod_cast a.pos
    have ha_le : (a : ℕ) ≤ Nat.floor (r * (a : ℕ) : ℝ) := by
      rw [Nat.le_floor_iff (by positivity)]
      nlinarith
    have hupper := blockIntensity_mul_le hΛ (r := r) (a := a) (i := a) (j := a)
      le_rfl ha_le le_rfl ha_le
    rw [hker a a, ← sq] at hupper
    have hlower : ((a : ℕ) : ℝ) * (θ a) ^ 2 ≤ blockIntensity Λ r a := by
      refine blockIntensity_ge_of_cell_bound hr a fun i j hai _ haj _ ↦ ?_
      rw [hker i j, sq]
      exact mul_le_mul (hθ_mono hai) (hθ_mono haj) (le_of_lt (hθ_pos a)) (le_of_lt (hθ_pos i))
    exact le_antisymm hupper hlower
  have hcongr :
      (fun a : ℕ+ ↦ if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) =
        (fun a : ℕ+ ↦ if a₀ ≤ a then (((a : ℕ) : ℝ) ^ (1 / 2 : ℝ) * θ a)⁻¹ else 0) := by
    ext a
    split_ifs
    · have ha_pos : (0 : ℝ) < (a : ℕ) := by exact_mod_cast a.pos
      have hlow_pos : 0 < ((a : ℕ) : ℝ) * (θ a) ^ 2 := mul_pos ha_pos (sq_pos_of_pos (hθ_pos a))
      rw [hΔ_eq a, Real.rpow_neg (le_of_lt hlow_pos),
        Real.mul_rpow (le_of_lt ha_pos) (sq_nonneg (θ a)),
        ← Real.rpow_natCast (θ a) 2, ← Real.rpow_mul (le_of_lt (hθ_pos a))]
      norm_num
    · rfl
  rw [hcongr]

/-- **Proposition 3.4**: for a non-decreasing sequence
$\theta : \mathbb{N}_+ \to (0, \infty)$ and perturbed factorized kernel
$\Lambda_{i,j} = \theta_i \theta_j + \kappa_{i,j}$ with $\kappa_{i,j} \ge 0$, we have
$\Delta(a) \ge a \theta_a^2$ for every $a \in \mathbb{N}_+$ and $r > 1$, so Theorem 3.2 yields
finite-time gelation and an explicit $T_{\mathrm{gel}}$ bound whenever
$\sum_{a = a_0}^\infty (\sqrt{a}\,\theta_a)^{-1} < \infty$. -/
theorem factorized_kernel_gelation {Λ κ : ℕ+ → ℕ+ → ℝ} {θ : ℕ+ → ℝ}
    {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (hM1In : FiniteMass ωIn)
    (hθ_pos : ∀ i : ℕ+, 0 < θ i) (hθ_mono : Monotone θ)
    (hκ_nonneg : ∀ i j : ℕ+, 0 ≤ κ i j)
    (hker : ∀ i j : ℕ+, Λ i j = θ i * θ j + κ i j)
    {a₀ : ℕ+} {r : ℝ} (hr : 1 < r)
    (hsum : Summable (fun a : ℕ+ ↦
      if a₀ ≤ a then (((a : ℕ) : ℝ) ^ (1 / 2 : ℝ) * θ a)⁻¹ else 0))
    (hμ0 : 0 < ∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn i else 0) :
    GelationOccurs ωIn ω ∧
      let ellBound := ∑' a : ℕ+,
        if a₀ ≤ a then (((a : ℕ) : ℝ) ^ (1 / 2 : ℝ) * θ a)⁻¹ else 0
      gelationTime ωIn ω ≤
        2 * ellBound ^ 2 * (r / (r - 1)) ^ 2 * totalMass ωIn /
          (∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn i else 0) ^ 2 := by
  have hΔ : ∀ a : ℕ+, ((a : ℕ) : ℝ) * (θ a) ^ 2 ≤ blockIntensity Λ r a := by
    intro a
    refine blockIntensity_ge_of_cell_bound hr a fun i j hai _ haj _ ↦ ?_
    rw [hker i j, sq]
    have h3 : θ a * θ a ≤ θ i * θ j :=
      mul_le_mul (hθ_mono hai) (hθ_mono haj) (le_of_lt (hθ_pos a)) (le_of_lt (hθ_pos i))
    linarith [hκ_nonneg i j]
  have hΔpos : ∀ a : ℕ+, a₀ ≤ a → 0 < blockIntensity Λ r a := fun a _ ↦
    lt_of_lt_of_le (mul_pos (by exact_mod_cast a.pos) (sq_pos_of_pos (hθ_pos a))) (hΔ a)
  refine gelation_and_bound_of_ell_majorant hΛ hω hM1In hr hΔpos hsum (fun a ↦ ?_) le_rfl hμ0
  split_ifs with ha
  · have ha_pos : (0 : ℝ) < (a : ℕ) := by exact_mod_cast a.pos
    have hlow_pos : 0 < ((a : ℕ) : ℝ) * (θ a) ^ 2 := mul_pos ha_pos (sq_pos_of_pos (hθ_pos a))
    calc (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ))
        ≤ (((a : ℕ) : ℝ) * (θ a) ^ 2) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hlow_pos (hΔ a) (by norm_num)
      _ = (((a : ℕ) : ℝ) ^ (1 / 2 : ℝ) * θ a)⁻¹ := by
          rw [Real.rpow_neg (le_of_lt hlow_pos),
            Real.mul_rpow (le_of_lt ha_pos) (sq_nonneg (θ a)),
            ← Real.rpow_natCast (θ a) 2, ← Real.rpow_mul (le_of_lt (hθ_pos a))]
          norm_num
  · simp

/-- **Proposition 3.4**: power-law specialization
$\theta_i = C^{1/2} i^{\gamma/2}$ ($C > 0$, $\gamma > 1$) for perturbed factorized kernels
$\Lambda_{i,j} = \theta_i \theta_j + \kappa_{i,j}$ ($\kappa_{i,j} \ge 0$), giving finite-time
gelation and the repaired explicit upper bound on $T_{\mathrm{gel}}$. -/
theorem factorized_kernel_power_law_gelation {Λ κ : ℕ+ → ℕ+ → ℝ} {θ : ℕ+ → ℝ}
    {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (hM1In : FiniteMass ωIn)
    {C γ r : ℝ} (hC : 0 < C) (hγ : 1 < γ) (hr : 1 < r)
    (hθ : ∀ i : ℕ+, θ i = C ^ (1 / 2 : ℝ) * ((i : ℕ) : ℝ) ^ (γ / 2))
    (hκ_nonneg : ∀ i j : ℕ+, 0 ≤ κ i j)
    (hker : ∀ i j : ℕ+, Λ i j = θ i * θ j + κ i j)
    (a₀ : ℕ+)
    (hμ0 : 0 < ∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn i else 0) :
    GelationOccurs ωIn ω ∧
      let ellBound := C ^ (-(1 / 2 : ℝ)) *
        (((a₀ : ℕ) : ℝ) ^ (-((1 + γ) / 2)) +
          ((a₀ : ℕ) : ℝ) ^ ((1 - γ) / 2) / ((γ - 1) / 2))
      gelationTime ωIn ω ≤
        2 * ellBound ^ 2 * (r / (r - 1)) ^ 2 * totalMass ωIn /
          (∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn i else 0) ^ 2 := by
  refine gelation_and_bound_of_block_power_lower hΛ hω hM1In hC hγ hr (fun a ↦ ?_) a₀ hμ0
  have ha_pos : (0 : ℝ) < (a : ℕ) := by exact_mod_cast a.pos
  have hθ_pos : ∀ i : ℕ+, 0 < θ i := fun i ↦ by
    rw [hθ i]
    exact mul_pos (Real.rpow_pos_of_pos hC _)
      (Real.rpow_pos_of_pos (by exact_mod_cast i.pos) _)
  have hθ_mono : Monotone θ := fun i j hij ↦ by
    rw [hθ i, hθ j]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hij) (by linarith))
      (Real.rpow_nonneg (le_of_lt hC) _)
  have hcell : ((a : ℕ) : ℝ) * (θ a) ^ 2 ≤ blockIntensity Λ r a := by
    refine blockIntensity_ge_of_cell_bound hr a fun i j hai _ haj _ ↦ ?_
    rw [hker i j, sq]
    have h3 := mul_le_mul (hθ_mono hai) (hθ_mono haj) (le_of_lt (hθ_pos a)) (le_of_lt (hθ_pos i))
    linarith [hκ_nonneg i j]
  have hθa_sq : ((a : ℕ) : ℝ) * (θ a) ^ 2 = C * ((a : ℕ) : ℝ) ^ (1 + γ) := by
    rw [hθ a, mul_pow, ← Real.rpow_natCast (C ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_natCast (((a : ℕ) : ℝ) ^ (γ / 2)) 2,
      ← Real.rpow_mul (le_of_lt hC), ← Real.rpow_mul (le_of_lt ha_pos),
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num,
      show (γ / 2) * (2 : ℕ) = γ by ring, Real.rpow_one, Real.rpow_add ha_pos, Real.rpow_one]
    ring
  linarith

/-! ### Proposition 3.5: Symmetric Polynomial Kernels and Multiplicative Kernel -/

private lemma polynomial_blockIntensity_eq {Λ : ℕ+ → ℕ+ → ℝ} {α β r : ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hα : 0 < α) (hβ : 0 < β) (hr : 1 < r)
    (hker : ∀ i j : ℕ+,
      Λ i j = ((i : ℕ) : ℝ) ^ α * ((j : ℕ) : ℝ) ^ β +
        ((i : ℕ) : ℝ) ^ β * ((j : ℕ) : ℝ) ^ α)
    (a : ℕ+) :
    blockIntensity Λ r a = 2 * ((a : ℕ) : ℝ) ^ (1 + α + β) := by
  have ha_pos : (0 : ℝ) < (a : ℕ) := by exact_mod_cast a.pos
  have ha_le : (a : ℕ) ≤ Nat.floor (r * (a : ℕ) : ℝ) := by
    rw [Nat.le_floor_iff (by positivity)]
    nlinarith
  have hupper := blockIntensity_mul_le hΛ (r := r) (a := a) (i := a) (j := a)
    le_rfl ha_le le_rfl ha_le
  have hdiag : ((a : ℕ) : ℝ) * Λ a a = 2 * ((a : ℕ) : ℝ) ^ (1 + α + β) := by
    rw [hker a a, show (1 + α + β : ℝ) = 1 + (α + β) by ring,
      Real.rpow_add ha_pos, Real.rpow_add ha_pos, Real.rpow_one]
    ring
  rw [hdiag] at hupper
  have hlower : 2 * ((a : ℕ) : ℝ) ^ (1 + α + β) ≤ blockIntensity Λ r a := by
    have hcell : ((a : ℕ) : ℝ) * (2 * ((a : ℕ) : ℝ) ^ (α + β)) ≤ blockIntensity Λ r a :=
      blockIntensity_ge_of_cell_bound hr a fun i j hai _ haj _ ↦ by
        rw [hker i j]
        have h1 : ((a : ℕ) : ℝ) ^ (α + β) ≤ ((i : ℕ) : ℝ) ^ α * ((j : ℕ) : ℝ) ^ β := by
          rw [Real.rpow_add ha_pos]
          exact mul_le_mul
            (Real.rpow_le_rpow (le_of_lt ha_pos) (by exact_mod_cast hai) (le_of_lt hα))
            (Real.rpow_le_rpow (le_of_lt ha_pos) (by exact_mod_cast haj) (le_of_lt hβ))
            (Real.rpow_nonneg (le_of_lt ha_pos) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have h2 : ((a : ℕ) : ℝ) ^ (α + β) ≤ ((i : ℕ) : ℝ) ^ β * ((j : ℕ) : ℝ) ^ α := by
          rw [add_comm, Real.rpow_add ha_pos]
          exact mul_le_mul
            (Real.rpow_le_rpow (le_of_lt ha_pos) (by exact_mod_cast hai) (le_of_lt hβ))
            (Real.rpow_le_rpow (le_of_lt ha_pos) (by exact_mod_cast haj) (le_of_lt hα))
            (Real.rpow_nonneg (le_of_lt ha_pos) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        linarith
    calc 2 * ((a : ℕ) : ℝ) ^ (1 + α + β)
        = 2 * ((a : ℕ) : ℝ) ^ (1 + (α + β)) := by congr 2; ring
      _ = ((a : ℕ) : ℝ) * (2 * ((a : ℕ) : ℝ) ^ (α + β)) := by
          rw [Real.rpow_add ha_pos, Real.rpow_one]; ring
      _ ≤ blockIntensity Λ r a := hcell
  exact le_antisymm hupper hlower

/-- **Proposition 3.5 (`\label{prop:polynomial}`, threshold equivalence)**: for symmetric
polynomial kernels $\Lambda_{i,j} = i^\alpha j^\beta + i^\beta j^\alpha$ ($\alpha, \beta > 0$),
$\Delta(a) = 2 a^{1 + \alpha + \beta}$ for every $r > 1$, so hypothesis (3.3) holds if and only if
$\alpha + \beta > 1$. -/
theorem polynomial_kernel_summable_iff {Λ : ℕ+ → ℕ+ → ℝ} {α β r : ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hα : 0 < α) (hβ : 0 < β) (hr : 1 < r)
    (hker : ∀ i j : ℕ+,
      Λ i j = ((i : ℕ) : ℝ) ^ α * ((j : ℕ) : ℝ) ^ β +
        ((i : ℕ) : ℝ) ^ β * ((j : ℕ) : ℝ) ^ α)
    (a₀ : ℕ+) :
    Summable (fun a : ℕ+ ↦ if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) ↔
      1 < α + β := by
  have hterm : ∀ a : ℕ+,
      (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) =
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((a : ℕ) : ℝ) ^ (-((1 + α + β) / 2)) := by
    intro a
    have ha_pos : (0 : ℝ) < (a : ℕ) := by exact_mod_cast a.pos
    rw [polynomial_blockIntensity_eq hΛ hα hβ hr hker a,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg (le_of_lt ha_pos) _),
      ← Real.rpow_mul (le_of_lt ha_pos)]
    congr 2
    ring
  constructor
  · intro hsum
    by_contra hle
    push Not at hle
    have hdom : ∀ a : ℕ+,
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (if a₀ ≤ a then ((a : ℕ) : ℝ)⁻¹ else 0) ≤
          (if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) := by
      intro a
      split_ifs with ha
      · rw [hterm a]
        have ha1 : (1 : ℝ) ≤ (a : ℕ) := by exact_mod_cast (show 1 ≤ (a : ℕ) from a.pos)
        have hexp : (-1 : ℝ) ≤ -((1 + α + β) / 2) := by linarith
        have hpow : ((a : ℕ) : ℝ)⁻¹ ≤ ((a : ℕ) : ℝ) ^ (-((1 + α + β) / 2)) := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le ha1 hexp
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
      · simp
    have hinv_pnat : Summable (fun a : ℕ+ ↦ if a₀ ≤ a then ((a : ℕ) : ℝ)⁻¹ else 0) := by
      have hscaled : Summable (fun a : ℕ+ ↦
          (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (if a₀ ≤ a then ((a : ℕ) : ℝ)⁻¹ else 0)) :=
        Summable.of_nonneg_of_le (fun a ↦ by split_ifs <;> positivity) hdom hsum
      have h0 : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ≠ 0 := by positivity
      simpa [h0] using hscaled.mul_left (((2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹)
    let sh : ℕ → ℕ+ := fun k ↦ ⟨k + (a₀ : ℕ), Nat.add_pos_right k a₀.pos⟩
    have hinj : Function.Injective sh := by
      intro k₁ k₂ h
      have := congrArg PNat.val h
      dsimp [sh] at this
      omega
    have hshift : Summable (fun k : ℕ ↦ (((k + (a₀ : ℕ) : ℕ) : ℝ))⁻¹) := by
      refine (hinv_pnat.comp_injective hinj).congr fun k ↦ ?_
      have hge : a₀ ≤ sh k := by
        change (a₀ : ℕ) ≤ k + (a₀ : ℕ)
        omega
      change (if a₀ ≤ sh k then (((sh k : ℕ) : ℝ))⁻¹ else 0) = (((k + (a₀ : ℕ) : ℕ) : ℝ))⁻¹
      split_ifs
      rfl
    rw [summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) (a₀ : ℕ)] at hshift
    exact Real.not_summable_natCast_inv hshift
  · intro hαβ
    obtain ⟨hsum_p, _⟩ := tsum_pnat_rpow_inv_le (p := (1 + α + β) / 2) (by linarith) a₀
    refine (hsum_p.mul_left ((2 : ℝ) ^ (-(1 / 2 : ℝ)))).congr fun a ↦ ?_
    split_ifs with ha
    · rw [hterm a]
    · rw [mul_zero]

/-- **Proposition 3.5**: for symmetric
polynomial kernels $\Lambda_{i,j} = i^\alpha j^\beta + i^\beta j^\alpha$ ($\alpha, \beta > 0$,
$\alpha + \beta > 1$), $\Delta(a) \ge 2 a^{1 + \alpha + \beta}$ and every solution with
$M_1^{\mathrm{in}} < \infty$ and $\mu_0 > 0$ gels in finite time with repaired explicit upper
bound on $T_{\mathrm{gel}}$. -/
theorem polynomial_kernel_gelation {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (hM1In : FiniteMass ωIn)
    {α β r : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : 1 < α + β) (hr : 1 < r)
    (hker : ∀ i j : ℕ+,
      Λ i j = ((i : ℕ) : ℝ) ^ α * ((j : ℕ) : ℝ) ^ β +
        ((i : ℕ) : ℝ) ^ β * ((j : ℕ) : ℝ) ^ α)
    (a₀ : ℕ+)
    (hμ0 : 0 < ∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn i else 0) :
    GelationOccurs ωIn ω ∧
      let ellBound := (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
        (((a₀ : ℕ) : ℝ) ^ (-((1 + α + β) / 2)) +
          ((a₀ : ℕ) : ℝ) ^ ((1 - α - β) / 2) / ((α + β - 1) / 2))
      gelationTime ωIn ω ≤
        2 * ellBound ^ 2 * (r / (r - 1)) ^ 2 * totalMass ωIn /
          (∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn i else 0) ^ 2 := by
  have hres := gelation_and_bound_of_block_power_lower hΛ hω hM1In (C₀ := 2) (γ := α + β)
    two_pos hαβ hr (fun a ↦ by
      rw [polynomial_blockIntensity_eq hΛ hα hβ hr hker a,
        show (1 + (α + β) : ℝ) = 1 + α + β by ring]) a₀ hμ0
  refine ⟨hres.1, ?_⟩
  have h0 : (1 + (α + β)) / 2 = (1 + α + β) / 2 := by ring
  have h1 : (1 - (α + β)) / 2 = (1 - α - β) / 2 := by ring
  simpa only [h0, h1] using hres.2

/-- **Proposition 3.5 (`\label{eq:Tgel-mult}`, repaired bound)**: for the multiplicative kernel
$\Lambda_{i,j} = ij$ at $a_0 = 1$ and $r = 2$, $\Delta(a) = a^3$ and
$\ell = \sum_{a=1}^\infty a^{-3/2} \le 1 + 2 = 3$, yielding
$T_{\mathrm{gel}} \le 72 \, M_1^{\mathrm{in}} / \mu_0^2$. -/
theorem multiplicative_kernel_gelation {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (hM1In : FiniteMass ωIn)
    (hker : ∀ i j : ℕ+, Λ i j = ((i : ℕ) : ℝ) * ((j : ℕ) : ℝ))
    (hμ0 : 0 < ∑' i : ℕ+, if (1 : ℕ+) < i then (((i : ℕ) : ℝ) - 1) * ωIn i else 0) :
    GelationOccurs ωIn ω ∧
      gelationTime ωIn ω ≤
        72 * totalMass ωIn /
          (∑' i : ℕ+, if (1 : ℕ+) < i then (((i : ℕ) : ℝ) - 1) * ωIn i else 0) ^ 2 := by
  have hμ0' : 0 < ∑' i : ℕ+,
      if (1 : ℕ+) < i then (((i : ℕ) : ℝ) - ((1 : ℕ+) : ℕ)) * ωIn i else 0 := by
    simpa using hμ0
  have hres := gelation_and_bound_of_block_power_lower hΛ hω hM1In (C₀ := 1) (γ := 2)
    one_pos (by norm_num) one_lt_two (fun a ↦ by
      have ha_pos : (0 : ℝ) < (a : ℕ) := by exact_mod_cast a.pos
      have hcell : ((a : ℕ) : ℝ) * ((a : ℕ) : ℝ) ^ 2 ≤ blockIntensity Λ 2 a :=
        blockIntensity_ge_of_cell_bound one_lt_two a fun i j hai _ haj _ ↦ by
          rw [hker i j, sq]
          exact mul_le_mul (by exact_mod_cast hai) (by exact_mod_cast haj)
            (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      calc (1 : ℝ) * ((a : ℕ) : ℝ) ^ (1 + (2 : ℝ))
          = ((a : ℕ) : ℝ) * ((a : ℕ) : ℝ) ^ (2 : ℝ) := by
              rw [Real.rpow_add ha_pos, Real.rpow_one, one_mul]
        _ = ((a : ℕ) : ℝ) * ((a : ℕ) : ℝ) ^ 2 := by rw [Real.rpow_two]
        _ ≤ blockIntensity Λ 2 a := hcell) 1 hμ0'
  refine ⟨hres.1, ?_⟩
  have hnum : (1 : ℝ) ^ (-(1 / 2 : ℝ)) *
      ((((1 : ℕ+) : ℕ) : ℝ) ^ (-((1 + (2 : ℝ)) / 2)) +
        (((1 : ℕ+) : ℕ) : ℝ) ^ ((1 - (2 : ℝ)) / 2) / (((2 : ℝ) - 1) / 2)) = 3 := by
    norm_num
  have hr : ((2 : ℝ) / (2 - 1)) ^ 2 = 4 := by norm_num
  have hbound := hres.2
  dsimp only at hbound
  rw [hnum, hr] at hbound
  convert hbound using 2
  · ring
  · simp

/-! ### Initial-Data Monotonicity of the Gelation-Time Upper Bound -/

/-- Monotonicity of the explicit gelation-time upper bound in Theorem 3.2 with respect to the
concentration ratio $M_1^{\mathrm{in}} / \mu_0^2$ of two initial data distributions
$\omega^{(1),\mathrm{in}}$ and $\omega^{(2),\mathrm{in}}$. -/
theorem gelationTime_bound_mono {Λ : ℕ+ → ℕ+ → ℝ} {a₀ : ℕ+} {r : ℝ}
    {ωIn₁ ωIn₂ : ℕ+ → ℝ}
    (hratio :
      totalMass ωIn₁ /
          (∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn₁ i else 0) ^ 2 ≤
        totalMass ωIn₂ /
          (∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn₂ i else 0) ^ 2) :
    let ell := ∑' a : ℕ+, if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0
    let mu0₁ := ∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn₁ i else 0
    let mu0₂ := ∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn₂ i else 0
    2 * ell ^ 2 * (r / (r - 1)) ^ 2 * totalMass ωIn₁ / mu0₁ ^ 2 ≤
      2 * ell ^ 2 * (r / (r - 1)) ^ 2 * totalMass ωIn₂ / mu0₂ ^ 2 := by
  dsimp only
  have hc : 0 ≤ 2 * (∑' a : ℕ+,
      if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) ^ 2 * (r / (r - 1)) ^ 2 := by
    positivity
  calc 2 * (∑' a : ℕ+, if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) ^ 2 *
        (r / (r - 1)) ^ 2 * totalMass ωIn₁ /
        (∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn₁ i else 0) ^ 2
      = (2 * (∑' a : ℕ+, if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) ^ 2 *
          (r / (r - 1)) ^ 2) *
          (totalMass ωIn₁ /
            (∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn₁ i else 0) ^ 2) := by
          ring
    _ ≤ (2 * (∑' a : ℕ+, if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) ^ 2 *
          (r / (r - 1)) ^ 2) *
          (totalMass ωIn₂ /
            (∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn₂ i else 0) ^ 2) :=
          mul_le_mul_of_nonneg_left hratio hc
    _ = 2 * (∑' a : ℕ+, if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) ^ 2 *
          (r / (r - 1)) ^ 2 * totalMass ωIn₂ /
          (∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn₂ i else 0) ^ 2 := by
          ring

/-! ### Counterexamples at $a_0 = 1$ for the Omitted Boundary Term -/

/-- Counterexample to `\label{eq:Tgel-mult}` at $a_0 = 1, r = 2$: for the multiplicative kernel
$\Lambda_{i,j} = ij$, $\Delta(a) = a^3$ and $\ell = \sum_{a=1}^\infty a^{-3/2} = \zeta(3/2) >
\sqrt{2}$ (already exceeding $\sqrt{2}$ on the first three terms $a \in \{1, 2, 3\}$). -/
theorem mult_kernel_ell_gt_sqrt_two :
    let Λ : ℕ+ → ℕ+ → ℝ := fun i j ↦ ((i : ℕ) : ℝ) * ((j : ℕ) : ℝ)
    Real.sqrt 2 < ∑' a : ℕ+, (blockIntensity Λ 2 a) ^ (-(1 / 2 : ℝ)) := by
  intro Λ
  have hΛ : IsSymmetricNonnegKernel Λ :=
    ⟨fun i j ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
     fun i j ↦ by dsimp [Λ]; ring⟩
  have hΔ_eq : ∀ a : ℕ+, blockIntensity Λ 2 a = ((a : ℕ) : ℝ) ^ 3 := by
    intro a
    have ha_le : (a : ℕ) ≤ Nat.floor (2 * (a : ℕ) : ℝ) := by
      rw [Nat.le_floor_iff (by positivity)]
      have : (0 : ℝ) < (a : ℕ) := by exact_mod_cast a.pos
      linarith
    have hupper := blockIntensity_mul_le hΛ (r := 2) (a := a) (i := a) (j := a)
      le_rfl ha_le le_rfl ha_le
    have hlower : ((a : ℕ) : ℝ) * (((a : ℕ) : ℝ) * ((a : ℕ) : ℝ)) ≤ blockIntensity Λ 2 a :=
      blockIntensity_ge_of_cell_bound one_lt_two a fun i j hai _ haj _ ↦
        mul_le_mul (by exact_mod_cast hai) (by exact_mod_cast haj)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hpow3 : ((a : ℕ) : ℝ) * Λ a a = ((a : ℕ) : ℝ) ^ 3 := by dsimp [Λ]; ring
    have hlow3 : ((a : ℕ) : ℝ) * (((a : ℕ) : ℝ) * ((a : ℕ) : ℝ)) = ((a : ℕ) : ℝ) ^ 3 := by ring
    linarith
  have hterm : ∀ a : ℕ+,
      (blockIntensity Λ 2 a) ^ (-(1 / 2 : ℝ)) = ((a : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := fun a ↦ by
    have ha_nn : (0 : ℝ) ≤ (a : ℕ) := Nat.cast_nonneg _
    rw [hΔ_eq a, ← Real.rpow_natCast ((a : ℕ) : ℝ) 3, ← Real.rpow_mul ha_nn]
    norm_num
  simp_rw [hterm]
  obtain ⟨hsum_ite, _⟩ := tsum_pnat_rpow_inv_le (p := 3 / 2) (by norm_num) 1
  have hsum : Summable (fun a : ℕ+ ↦ ((a : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    hsum_ite.congr fun a ↦ by simp [one_le]
  let S : Finset ℕ+ := {1, 2, 3}
  have hfin_le : ∑ a ∈ S, ((a : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      ∑' a : ℕ+, ((a : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
    hsum.sum_le_tsum S fun a _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h12 : (1 : ℕ+) ≠ 2 := by decide
  have h13 : (1 : ℕ+) ≠ 3 := by decide
  have h23 : (2 : ℕ+) ≠ 3 := by decide
  have hS_sum : ∑ a ∈ S, ((a : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
      1 + (2 : ℝ) ^ (-(3 / 2 : ℝ)) + (3 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    dsimp [S]
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    norm_num
    ring
  have h2_ge : (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hpow : ((2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 = (1 / 8 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(3 / 2 : ℝ))]
  have h3_ge : (1 / 6 : ℝ) ≤ (3 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hpow : ((3 : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 = (1 / 27 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-(3 / 2 : ℝ))]
  have hsqrt : Real.sqrt 2 < (3 / 2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  linarith

/-- Counterexample to Example 3.3 (1) at $a_0 = 1, \gamma = 3, C_0 = 1, r = 2$: for
$\Lambda_{i,j} = (i \wedge j)^3$, $\Delta(a) = a^4$ and $\ell = \sum_{a=1}^\infty a^{-2} =
\pi^2 / 6 > 1 = \frac{2 C_0^{-1/2} a_0^{(1-\gamma)/2}}{\gamma - 1}$. -/
theorem power_kernel_ell_gt_one :
    let Λ : ℕ+ → ℕ+ → ℝ := fun i j ↦ (((min i j : ℕ+) : ℕ) : ℝ) ^ (3 : ℝ)
    (1 : ℝ) < ∑' a : ℕ+, (blockIntensity Λ 2 a) ^ (-(1 / 2 : ℝ)) := by
  intro Λ
  have hΛ : IsSymmetricNonnegKernel Λ :=
    ⟨fun i j ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _,
     fun i j ↦ by dsimp [Λ]; rw [min_comm]⟩
  have hΔ_eq : ∀ a : ℕ+, blockIntensity Λ 2 a = ((a : ℕ) : ℝ) ^ 4 := by
    intro a
    have ha_le : (a : ℕ) ≤ Nat.floor (2 * (a : ℕ) : ℝ) := by
      rw [Nat.le_floor_iff (by positivity)]
      have : (0 : ℝ) < (a : ℕ) := by exact_mod_cast a.pos
      linarith
    have hupper := blockIntensity_mul_le hΛ (r := 2) (a := a) (i := a) (j := a)
      le_rfl ha_le le_rfl ha_le
    have hlower : ((a : ℕ) : ℝ) * (((a : ℕ) : ℝ) ^ (3 : ℝ)) ≤ blockIntensity Λ 2 a :=
      blockIntensity_ge_of_cell_bound one_lt_two a fun i j hai _ haj _ ↦
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast le_min hai haj) (by norm_num)
    have hpow4 : ((a : ℕ) : ℝ) * Λ a a = ((a : ℕ) : ℝ) ^ 4 := by
      dsimp [Λ]
      rw [min_self, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    have hlow4 : ((a : ℕ) : ℝ) * (((a : ℕ) : ℝ) ^ (3 : ℝ)) = ((a : ℕ) : ℝ) ^ 4 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [hpow4] at hupper
    rw [hlow4] at hlower
    exact le_antisymm hupper hlower
  have hterm : ∀ a : ℕ+,
      (blockIntensity Λ 2 a) ^ (-(1 / 2 : ℝ)) = ((a : ℕ) : ℝ) ^ (-(2 : ℝ)) := fun a ↦ by
    have ha_nn : (0 : ℝ) ≤ (a : ℕ) := Nat.cast_nonneg _
    rw [hΔ_eq a, ← Real.rpow_natCast ((a : ℕ) : ℝ) 4, ← Real.rpow_mul ha_nn]
    norm_num
  simp_rw [hterm]
  obtain ⟨hsum_ite, _⟩ := tsum_pnat_rpow_inv_le (p := 2) (by norm_num) 1
  have hsum : Summable (fun a : ℕ+ ↦ ((a : ℕ) : ℝ) ^ (-(2 : ℝ))) :=
    hsum_ite.congr fun a ↦ by simp [one_le]
  let S : Finset ℕ+ := {1, 2}
  have hfin_le : ∑ a ∈ S, ((a : ℕ) : ℝ) ^ (-(2 : ℝ)) ≤
      ∑' a : ℕ+, ((a : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
    hsum.sum_le_tsum S fun a _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h12 : (1 : ℕ+) ≠ 2 := by decide
  have hS_sum : ∑ a ∈ S, ((a : ℕ) : ℝ) ^ (-(2 : ℝ)) = (5 / 4 : ℝ) := by
    dsimp [S]
    rw [Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    norm_num
  linarith

end Papers.arxiv_2607_26167
