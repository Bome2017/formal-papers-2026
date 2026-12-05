module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Amit, "Explicit upper bounds on the
   threshold of one-dimensional long-range percolation", arXiv:2610.11872,
   https://arxiv.org/abs/2610.11872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GeneralizedSibuya.Basic
public import PaperLib.Probability.Distributions.GeneralizedSibuya.Moments
public import Mathlib.Data.PNat.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.PNat.Equiv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Sibuya Step Distribution, Renewal Sequence, and Tail Bounds

Formalizes the Sibuya step distribution `sibuyaStep`, its renewal sequence `renewalSeq` and
specialization `sibuyaRenewalSeq`, Gauss hypergeometric evaluations of the overlap and square-step
sums, and the polynomial-tail truncation estimates used in the explicit percolation threshold bound.

## Main declarations

- **Sibuya step distribution and `(S1)`**: `sibuyaStep`, `sibuyaStep_def`, `sibuyaStep_one`,
  `sibuyaStep_eq_pochhammer`, `sibuyaStep_eq_choose`, `sibuyaStep_eq_prod`, `sibuyaStep_pos`,
  `sibuyaStep_nonneg`, `hasSum_sibuyaStep`, `summable_sibuyaStep`, `tsum_sibuyaStep`,
  `summable_sibuyaStep_mul_pow`, `hasSum_sibuyaStep_mul_pow`, `sibuyaStep_pgf`.
- **`(S2)` and §6.1 truncation bounds**: `sibuyaStep_le_rpow_of_le`,
  `sibuyaStep_le_alpha_mul_rpow`, `summable_sibuyaTail`, `sibuyaTail_tsum_le`.
- **Renewal sequence and `(S3)`**: `stepExtend`, `isProperDiscreteRenewalKernel_stepExtend`,
  `renewalSeq`, `renewalSeq_eq_sum_discreteRenewalConv`,
  `renewalSeq_eq_tsum_discreteRenewalConv`, `renewalSeq_nonneg`, `renewalSeq_le_one`,
  `sibuyaRenewalSeq`, `sibuyaRenewalSeq_eq_ascPochhammer`, `sibuyaRenewalSeq_eq_gamma`,
  `sibuyaRenewalSeq_pos`, `isEquivalent_sibuyaRenewalSeq`.
- **`(S4)` overlap sums and zeta tail bound**: `sibuyaRenewalSeq_sq_eq_hypergeometricCoeff`,
  `stepExtend_sibuyaStep_sq_eq_hypergeometricCoeff`, `summable_sibuyaRenewalSeq_sq`,
  `hasSum_sibuyaRenewalSeq_sq`, `tsum_sibuyaRenewalSeq_sq`, `not_summable_sibuyaRenewalSeq_sq`,
  `summable_sibuyaStep_sq`, `hasSum_sibuyaStep_sq`, `tsum_sibuyaStep_sq`,
  `summable_sibuyaStep_sq_mul_rpow`, `tsum_sibuyaStep_sq_mul_rpow_le`.

## Source correspondence

In `lr_upper_bound_arxiv.tex`:

- `\label{eq:gf}`: `hasSum_sibuyaStep_mul_pow`, `sibuyaStep_pgf`.
- `\label{lem:sibuya}`:
  - `(S1)`: `sibuyaStep_eq_prod`, `sibuyaStep_pos`, `sibuyaStep_nonneg`, `hasSum_sibuyaStep`,
    `tsum_sibuyaStep`.
  - `(S2)`: `sibuyaStep_le_alpha_mul_rpow`.
  - `(S3)`: `renewalSeq`, `sibuyaRenewalSeq`, `sibuyaRenewalSeq_eq_ascPochhammer`,
    `sibuyaRenewalSeq_eq_gamma`, `isEquivalent_sibuyaRenewalSeq`.
  - `(S4)` and `\label{eq:Wsib}`: `summable_sibuyaRenewalSeq_sq`,
    `hasSum_sibuyaRenewalSeq_sq`, `tsum_sibuyaRenewalSeq_sq`,
    `not_summable_sibuyaRenewalSeq_sq`, `summable_sibuyaStep_sq`, `hasSum_sibuyaStep_sq`,
    `tsum_sibuyaStep_sq`.
- Section 6.1 numerical truncation bound: `sibuyaStep_le_rpow_of_le`, `summable_sibuyaTail`,
  `sibuyaTail_tsum_le`, `summable_sibuyaStep_sq_mul_rpow`, `tsum_sibuyaStep_sq_mul_rpow_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Polynomial
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2610_11872

/-! ### Private helpers -/

private lemma ascPochhammer_eval_neg_div_fac_eq_choose_real (a : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval (-a) / (n ! : ℝ) = (-1 : ℝ) ^ n * Ring.choose a n := by
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [Ring.choose_eq_smul, smul_eq_mul, ← mul_assoc, div_eq_iff hfac,
    ← ascPochhammer_smeval_eq_eval, ascPochhammer_smeval_neg_eq_descPochhammer,
    Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow_natCast]
  push_cast
  field_simp [hfac]

private lemma tsum_pnat_eq_tsum_nat_add_one {f : ℕ → ℝ} (hf0 : f 0 = 0) :
    (∑' r : ℕ+, f (r : ℕ)) = ∑' t : ℕ, f t := by
  have h1 : (∑' r : ℕ+, f (r : ℕ)) = ∑' n : ℕ, f (n + 1) := by
    rw [← Equiv.pnatEquivNat.symm.tsum_eq (fun r : ℕ+ ↦ f (r : ℕ))]
    rfl
  by_cases hsum : Summable f
  · rw [h1, ← zero_add (∑' n : ℕ, f (n + 1)), ← hf0, ← hsum.tsum_eq_zero_add]
  · have hsum' : ¬ Summable (fun n : ℕ ↦ f (n + 1)) := by
      rwa [summable_nat_add_iff 1]
    have hsum_pnat : ¬ Summable (fun r : ℕ+ ↦ f (r : ℕ)) := by
      intro hs
      exact hsum' ((Equiv.pnatEquivNat.symm.summable_iff).mpr hs)
    rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hsum_pnat]

private lemma not_summable_of_isEquivalent_mul_rpow_p {f : ℕ → ℝ} {C p : ℝ} (hC : 0 < C)
    (hp : -1 ≤ p) (heq : f ~[atTop] fun n : ℕ ↦ C * (n : ℝ) ^ p) : ¬ Summable f := by
  intro hsum
  have hne : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ p ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_ne_zero hC.ne' (Real.rpow_pos_of_pos (by positivity) _).ne'
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
      show ∀ᶠ n : ℕ in atTop, (C / 2) * (n : ℝ) ^ p ≤ f n by
    filter_upwards [(isEquivalent_iff_tendsto_one hne).mp heq |>.eventually
      (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)), eventually_ge_atTop 1] with n hgt hn
    linarith [(lt_div_iff₀ (mul_pos hC (Real.rpow_pos_of_pos (by positivity) p))).mp hgt]
  have hsub : Summable (fun n : ℕ ↦ ((n + N : ℕ) : ℝ) ^ p) :=
    ((Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ hN (n + N) (Nat.le_add_left N n))
      ((summable_nat_add_iff N).mpr hsum)).mul_left (2 / C)).congr fun n ↦ by
        field_simp [hC.ne']
  have hrp := (summable_nat_add_iff N (f := fun n : ℕ ↦ (n : ℝ) ^ p)).mp hsub
  rw [Real.summable_nat_rpow] at hrp
  linarith

/-! ### Section 1: Sibuya step distribution and generating function -/

/-- Sibuya step distribution $\pi_\alpha(r)$ on $\mathbb{N}_+$, defined as the order-$1$
generalized Sibuya PMF $\psi_{1,\alpha}(r)$. -/
noncomputable def sibuyaStep (α : ℝ) (r : ℕ+) : ℝ :=
  ProbabilityTheory.genSibuyaPMF 1 α (r : ℕ)

/-- Unfolding formula for `sibuyaStep`. -/
lemma sibuyaStep_def (α : ℝ) (r : ℕ+) :
    sibuyaStep α r = ProbabilityTheory.genSibuyaPMF 1 α (r : ℕ) := (rfl)

/-- Value of `sibuyaStep` at $r = 1$: $\pi_\alpha(1) = \alpha$. -/
@[simp, grind =] theorem sibuyaStep_one (α : ℝ) : sibuyaStep α 1 = α := by
  simp [sibuyaStep_def]

/-- Ascending Pochhammer representation:
$\pi_\alpha(r) = \alpha (1 - \alpha)_{r - 1} / r!$. -/
theorem sibuyaStep_eq_pochhammer (α : ℝ) (r : ℕ+) :
    sibuyaStep α r = α * (ascPochhammer ℝ ((r : ℕ) - 1)).eval (1 - α) / ((r : ℕ)! : ℝ) := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_one.mpr r.pos
  rw [sibuyaStep_def, ht, Nat.add_sub_cancel, ProbabilityTheory.genSibuyaPMF_one_left]

/-- Alternating binomial representation:
$\pi_\alpha(r) = (-1)^{r - 1} \binom{\alpha}{r}$. -/
theorem sibuyaStep_eq_choose (α : ℝ) (r : ℕ+) :
    sibuyaStep α r = (-1 : ℝ) ^ ((r : ℕ) - 1) * Ring.choose α (r : ℕ) := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_one.mpr r.pos
  rw [sibuyaStep_def, ht, Nat.add_sub_cancel, ProbabilityTheory.genSibuyaPMF_one_left_eq_choose]

/-- Product factorization of the Sibuya step distribution: for $r \in \mathbb{N}_+$,
$\pi_\alpha(r) = \frac{\alpha}{r} \prod_{k=1}^{r-1} \left(1 - \frac{\alpha}{k}\right)$. -/
theorem sibuyaStep_eq_prod (α : ℝ) (r : ℕ+) :
    sibuyaStep α r = (α / (r : ℝ)) * ∏ k ∈ Finset.Ico 1 (r : ℕ), (1 - α / (k : ℝ)) := by
  rw [sibuyaStep_def, ProbabilityTheory.genSibuyaPMF_eq_prod le_rfl r.pos α,
    Finset.prod_Ico_eq_prod_range]
  simp only [Nat.cast_one, add_sub_cancel_left]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun k _ ↦ ?_)
  push_cast
  ring

/-- Strict positivity of `sibuyaStep α r` for $0 < \alpha < 1$ and every $r \in \mathbb{N}_+$. -/
theorem sibuyaStep_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r : ℕ+) :
    0 < sibuyaStep α r :=
  ProbabilityTheory.genSibuyaPMF_pos le_rfl hα0 (by simpa using hα1) r.pos

/-- Nonnegativity of `sibuyaStep α r` for $0 \le \alpha \le 1$ and every $r \in \mathbb{N}_+$. -/
theorem sibuyaStep_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (r : ℕ+) :
    0 ≤ sibuyaStep α r :=
  ProbabilityTheory.genSibuyaPMF_nonneg le_rfl hα0 (by simpa using hα1) (r : ℕ)

/-- Total mass unity (`HasSum` form): for $0 < \alpha \le 1$, $\sum_{r \ge 1} \pi_\alpha(r) = 1$. -/
theorem hasSum_sibuyaStep {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    HasSum (sibuyaStep α) 1 := by
  have h := (hasSum_nat_add_iff' 1).mpr
    (ProbabilityTheory.hasSum_genSibuyaPMF le_rfl hα0 (by simpa using hα1))
  simp only [Finset.sum_range_one, ProbabilityTheory.genSibuyaPMF_zero, sub_zero] at h
  rw [← Equiv.pnatEquivNat.symm.hasSum_iff]
  exact h.congr_fun fun _ ↦ rfl

/-- Summability of `sibuyaStep α` for $0 < \alpha \le 1$. -/
theorem summable_sibuyaStep {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Summable (sibuyaStep α) :=
  (hasSum_sibuyaStep hα0 hα1).summable

/-- Total mass unity (`tsum` form): for $0 < \alpha \le 1$, $\sum_{r \ge 1} \pi_\alpha(r) = 1$. -/
theorem tsum_sibuyaStep {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∑' r : ℕ+, sibuyaStep α r = 1 :=
  (hasSum_sibuyaStep hα0 hα1).tsum_eq

/-- Summability of the Sibuya generating-function series on $|z| \le 1$ for $0 < \alpha \le 1$. -/
theorem summable_sibuyaStep_mul_pow {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {z : ℝ} (hz : |z| ≤ 1) :
    Summable (fun r : ℕ+ ↦ sibuyaStep α r * z ^ (r : ℕ)) := by
  have h := ProbabilityTheory.summable_genSibuyaPMF_mul_pow le_rfl hα0 (by simpa using hα1) hz
  exact h.comp_injective PNat.coe_injective

/-- Generating function (`HasSum` form): for $0 < \alpha \le 1$ and $|z| \le 1$,
$\sum_{r \ge 1} \pi_\alpha(r) z^r = 1 - (1 - z)^\alpha$. -/
theorem hasSum_sibuyaStep_mul_pow {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {z : ℝ} (hz : |z| ≤ 1) :
    HasSum (fun r : ℕ+ ↦ sibuyaStep α r * z ^ (r : ℕ)) (1 - (1 - z) ^ α) := by
  have hsum := summable_sibuyaStep_mul_pow hα0 hα1 hz
  have heq : ∑' r : ℕ+, sibuyaStep α r * z ^ (r : ℕ) = 1 - (1 - z) ^ α := by
    have h0 : ProbabilityTheory.genSibuyaPMF 1 α 0 * z ^ 0 = 0 := by simp
    have ht := tsum_pnat_eq_tsum_nat_add_one
      (f := fun t : ℕ ↦ ProbabilityTheory.genSibuyaPMF 1 α t * z ^ t) h0
    simp_rw [sibuyaStep_def]
    rw [ht, ← ProbabilityTheory.pgf_id_genSibuyaMeasure_eq le_rfl hα0 (by simpa using hα1) hz,
      ProbabilityTheory.pgf_id_genSibuyaMeasure_one_left hα0 hα1 hz]
  exact heq ▸ hsum.hasSum

/-- Generating function (`tsum` form): for $0 < \alpha \le 1$ and $|z| \le 1$,
$\sum_{r \ge 1} \pi_\alpha(r) z^r = 1 - (1 - z)^\alpha$. -/
theorem sibuyaStep_pgf {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {z : ℝ} (hz : |z| ≤ 1) :
    ∑' r : ℕ+, sibuyaStep α r * z ^ (r : ℕ) = 1 - (1 - z) ^ α :=
  (hasSum_sibuyaStep_mul_pow hα0 hα1 hz).tsum_eq

/-! ### Section 2: Power-law upper bound and truncation tail bound -/

/-- Monotonicity-decay truncation bound: for $0 \le \alpha \le 1$ and $R \le r$ in $\mathbb{N}_+$,
$\pi_\alpha(r) \le \pi_\alpha(R) (R / r)^{1 + \alpha}$. -/
theorem sibuyaStep_le_rpow_of_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {R r : ℕ+}
    (hRr : R ≤ r) :
    sibuyaStep α r ≤ sibuyaStep α R * ((R : ℝ) / (r : ℝ)) ^ (1 + α) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast R.pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast r.pos
  have hR_le_r_nat : (R : ℕ) ≤ (r : ℕ) := hRr
  have h1_le_R : 1 ≤ (R : ℕ) := R.pos
  have hsplit : ∏ k ∈ Finset.Ico 1 (r : ℕ), (1 - α / (k : ℝ)) =
      (∏ k ∈ Finset.Ico 1 (R : ℕ), (1 - α / (k : ℝ))) *
        ∏ k ∈ Finset.Ico (R : ℕ) (r : ℕ), (1 - α / (k : ℝ)) :=
    (Finset.prod_Ico_consecutive (fun k ↦ (1 - α / (k : ℝ))) h1_le_R hR_le_r_nat).symm
  have hfac : sibuyaStep α r =
      sibuyaStep α R * ((R : ℝ) / (r : ℝ)) *
        ∏ k ∈ Finset.Ico (R : ℕ) (r : ℕ), (1 - α / (k : ℝ)) := by
    rw [sibuyaStep_eq_prod, sibuyaStep_eq_prod, hsplit]
    field_simp [hR_pos.ne', hr_pos.ne']
  have hprod_le_exp : ∏ k ∈ Finset.Ico (R : ℕ) (r : ℕ), (1 - α / (k : ℝ)) ≤
      Real.exp (-α * ∑ k ∈ Finset.Ico (R : ℕ) (r : ℕ), (k : ℝ)⁻¹) := by
    calc
      ∏ k ∈ Finset.Ico (R : ℕ) (r : ℕ), (1 - α / (k : ℝ))
        ≤ ∏ k ∈ Finset.Ico (R : ℕ) (r : ℕ), Real.exp (-(α / (k : ℝ))) := by
          refine Finset.prod_le_prod₀ (fun k hk ↦ ?_) (fun k _ ↦ ?_)
          · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
              exact_mod_cast le_trans h1_le_R (Finset.mem_Ico.mp hk).1
            have hdiv : α / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (hα1.trans hk1) (by linarith)
            linarith
          · have h := Real.add_one_le_exp (-(α / (k : ℝ)))
            linarith
      _ = Real.exp (∑ k ∈ Finset.Ico (R : ℕ) (r : ℕ), -(α / (k : ℝ))) :=
          (Real.exp_sum _ _).symm
      _ = Real.exp (-α * ∑ k ∈ Finset.Ico (R : ℕ) (r : ℕ), (k : ℝ)⁻¹) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hlog_le_sum : Real.log (r : ℝ) - Real.log (R : ℝ) ≤
      ∑ k ∈ Finset.Ico (R : ℕ) (r : ℕ), (k : ℝ)⁻¹ := by
    have hint_anti : AntitoneOn (fun x : ℝ ↦ x⁻¹) (Set.Icc ((R : ℕ) : ℝ) ((r : ℕ) : ℝ)) := by
      intro x hx y hy hxy
      exact inv_anti₀ (lt_of_lt_of_le hR_pos hx.1) hxy
    have hcomp := hint_anti.integral_le_sum_Ico hR_le_r_nat
    rwa [integral_inv_of_pos hR_pos hr_pos, Real.log_div hr_pos.ne' hR_pos.ne'] at hcomp
  have hexp_le_rpow :
      Real.exp (-α * ∑ k ∈ Finset.Ico (R : ℕ) (r : ℕ), (k : ℝ)⁻¹) ≤
        ((R : ℝ) / (r : ℝ)) ^ α := by
    have hratio_pos : 0 < (R : ℝ) / (r : ℝ) := div_pos hR_pos hr_pos
    rw [Real.rpow_def_of_pos hratio_pos, Real.log_div hR_pos.ne' hr_pos.ne']
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hlog_le_sum hα0
    linarith
  have hpre_nonneg : 0 ≤ sibuyaStep α R * ((R : ℝ) / (r : ℝ)) :=
    mul_nonneg (sibuyaStep_nonneg hα0 hα1 R) (div_pos hR_pos hr_pos).le
  calc
    sibuyaStep α r
      = sibuyaStep α R * ((R : ℝ) / (r : ℝ)) *
          ∏ k ∈ Finset.Ico (R : ℕ) (r : ℕ), (1 - α / (k : ℝ)) := hfac
    _ ≤ sibuyaStep α R * ((R : ℝ) / (r : ℝ)) * ((R : ℝ) / (r : ℝ)) ^ α :=
        mul_le_mul_of_nonneg_left (hprod_le_exp.trans hexp_le_rpow) hpre_nonneg
    _ = sibuyaStep α R * ((R : ℝ) / (r : ℝ)) ^ (1 + α) := by
        rw [mul_assoc, Real.rpow_add (div_pos hR_pos hr_pos), Real.rpow_one]

/-- Power-law upper bound for the Sibuya step distribution: for $0 \le \alpha \le 1$ and
$r \in \mathbb{N}_+$, $\pi_\alpha(r) \le \alpha r^{-1 - \alpha}$. -/
theorem sibuyaStep_le_alpha_mul_rpow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (r : ℕ+) :
    sibuyaStep α r ≤ α * (r : ℝ) ^ (-1 - α) := by
  have h := sibuyaStep_le_rpow_of_le hα0 hα1 (one_le (a := r))
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast r.pos
  rw [sibuyaStep_one, PNat.one_coe, Nat.cast_one, one_div, Real.inv_rpow hr_pos.le,
    ← Real.rpow_neg hr_pos.le, show -(1 + α) = -1 - α by ring] at h
  exact h

private def shiftR (R : ℕ+) (n : ℕ) : ℕ+ :=
  ⟨n + (R : ℕ) + 1, Nat.succ_pos _⟩

private lemma shiftR_inj (R : ℕ+) : Function.Injective (shiftR R) := by
  intro m n h
  have hval := congrArg (fun p : ℕ+ ↦ (p : ℕ)) h
  change m + (R : ℕ) + 1 = n + (R : ℕ) + 1 at hval
  omega

private lemma sibuyaTail_support (R : ℕ+) (g : ℕ+ → ℝ) :
    ∀ r : ℕ+, r ∉ Set.range (shiftR R) → (if R < r then g r else 0) = 0 := by
  intro r hr
  refine ite_eq_right fun hlt ↦ False.elim <| hr ?_
  have hlt_nat : (R : ℕ) < (r : ℕ) := hlt
  refine ⟨(r : ℕ) - (R : ℕ) - 1, PNat.eq ?_⟩
  change (r : ℕ) - (R : ℕ) - 1 + (R : ℕ) + 1 = (r : ℕ)
  omega

/-- Summability of the truncated weighted square-step tail for $\sigma > 0$ and
$\sigma / 2 < \alpha < 1$ (in particular for $0 < \sigma < 1$ and $\sigma / 2 < \alpha < 1$). -/
theorem summable_sibuyaTail {σ α : ℝ} (hσ0 : 0 < σ)
    (hα0 : σ / 2 < α) (hα1 : α < 1) (R : ℕ+) :
    Summable (fun r : ℕ+ ↦ if R < r then sibuyaStep α r ^ 2 * (r : ℝ) ^ (1 + σ) else 0) := by
  have hα_pos : 0 < α := by linarith
  have hp : -(1 + 2 * α - σ) < -1 := by linarith
  have hR_pos : (0 : ℝ) < ((R : ℕ) : ℝ) := by exact_mod_cast R.pos
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-(1 + 2 * α - σ))) (Set.Ici ((R : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    have hx_pos : 0 < x := lt_of_lt_of_le hR_pos hx
    dsimp only
    rw [Real.rpow_neg hx_pos.le, Real.rpow_neg (hx_pos.trans_le hxy).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos _)
      (Real.rpow_le_rpow hx_pos.le hxy (by linarith))
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 + 2 * α - σ))) (Set.Ioi ((R : ℕ) : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt hp hR_pos
  have hsum_nat : Summable (fun n : ℕ ↦ ((n + (R : ℕ) + 1 : ℕ) : ℝ) ^ (-(1 + 2 * α - σ))) := by
    have hs := hanti.summable_of_integrableOn_Ioi hint (fun _ ht ↦
      Real.rpow_nonneg (lt_of_lt_of_le hR_pos (Set.mem_Ioi.mp ht).le).le _)
    exact (summable_nat_add_iff ((R : ℕ) + 1)).mpr hs |>.congr fun n ↦ by
      simp only [add_assoc]
  have hsum_maj := hsum_nat.mul_left (sibuyaStep α R ^ 2 * (R : ℝ) ^ (2 + 2 * α))
  rw [← (shiftR_inj R).summable_iff (sibuyaTail_support R _)]
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hsum_maj
  · simp only [Function.comp_apply]
    split_ifs
    · positivity
    · exact le_rfl
  · simp only [Function.comp_apply]
    set r : ℕ+ := shiftR R n
    have hRr : R < r := by
      change (R : ℕ) < n + (R : ℕ) + 1
      omega
    rw [ite_eq_left hRr]
    have hstep := sibuyaStep_le_rpow_of_le hα_pos.le hα1.le hRr.le
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast r.pos
    have hsq : sibuyaStep α r ^ 2 ≤
        sibuyaStep α R ^ 2 * ((R : ℝ) / (r : ℝ)) ^ (2 + 2 * α) := by
      have h1 := pow_le_pow_left₀ (sibuyaStep_nonneg hα_pos.le hα1.le r) hstep 2
      rwa [mul_pow, ← Real.rpow_natCast (((R : ℝ) / (r : ℝ)) ^ (1 + α)) 2,
        ← Real.rpow_mul (div_pos hR_pos hr_pos).le,
        show (1 + α) * (2 : ℕ) = 2 + 2 * α by push_cast; ring] at h1
    calc
      sibuyaStep α r ^ 2 * (r : ℝ) ^ (1 + σ)
        ≤ sibuyaStep α R ^ 2 * ((R : ℝ) / (r : ℝ)) ^ (2 + 2 * α) * (r : ℝ) ^ (1 + σ) :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hr_pos.le _)
      _ = sibuyaStep α R ^ 2 * (R : ℝ) ^ (2 + 2 * α) *
            ((n + (R : ℕ) + 1 : ℕ) : ℝ) ^ (-(1 + 2 * α - σ)) := by
          rw [Real.div_rpow hR_pos.le hr_pos.le, div_eq_mul_inv,
            ← Real.rpow_neg hr_pos.le, mul_assoc, mul_assoc,
            ← Real.rpow_add hr_pos, show -(2 + 2 * α) + (1 + σ) = -(1 + 2 * α - σ) by ring]
          rw [← mul_assoc]
          rfl

/-- Truncated tail bound for the weighted square-step sum: for $\sigma > 0$,
$\sigma / 2 < \alpha < 1$ (in particular $0 < \sigma < 1$), and $R \in \mathbb{N}_+$,
$\sum_{r > R} \pi_\alpha(r)^2 r^{1 + \sigma} \le
\frac{\pi_\alpha(R)^2 R^{2 + \sigma}}{2\alpha - \sigma}$. -/
theorem sibuyaTail_tsum_le {σ α : ℝ} (hσ0 : 0 < σ)
    (hα0 : σ / 2 < α) (hα1 : α < 1) (R : ℕ+) :
    (∑' r : ℕ+, if R < r then sibuyaStep α r ^ 2 * (r : ℝ) ^ (1 + σ) else 0) ≤
      sibuyaStep α R ^ 2 * (R : ℝ) ^ (2 + σ) / (2 * α - σ) := by
  have hα_pos : 0 < α := by linarith
  have hp : -(1 + 2 * α - σ) < -1 := by linarith
  have hR_pos : (0 : ℝ) < ((R : ℕ) : ℝ) := by exact_mod_cast R.pos
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-(1 + 2 * α - σ))) (Set.Ici ((R : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    have hx_pos : 0 < x := lt_of_lt_of_le hR_pos hx
    dsimp only
    rw [Real.rpow_neg hx_pos.le, Real.rpow_neg (hx_pos.trans_le hxy).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos _)
      (Real.rpow_le_rpow hx_pos.le hxy (by linarith))
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 + 2 * α - σ))) (Set.Ioi ((R : ℕ) : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt hp hR_pos
  have hint_le := hanti.tsum_comp_add_le_integral (R : ℕ) hint fun _ ht ↦
    Real.rpow_nonneg (lt_of_lt_of_le hR_pos (Set.mem_Ioi.mp ht).le).le _
  rw [integral_Ioi_rpow_of_lt hp hR_pos,
    show -(1 + 2 * α - σ) + 1 = -(2 * α - σ) by ring] at hint_le
  have hsum_nat : Summable (fun n : ℕ ↦ ((n + (R : ℕ) + 1 : ℕ) : ℝ) ^ (-(1 + 2 * α - σ))) := by
    have hs := hanti.summable_of_integrableOn_Ioi hint (fun _ ht ↦
      Real.rpow_nonneg (lt_of_lt_of_le hR_pos (Set.mem_Ioi.mp ht).le).le _)
    exact (summable_nat_add_iff ((R : ℕ) + 1)).mpr hs |>.congr fun n ↦ by
      simp only [add_assoc]
  have hsum_tail :
      Summable ((fun r : ℕ+ ↦ if R < r then sibuyaStep α r ^ 2 * (r : ℝ) ^ (1 + σ) else 0) ∘
        shiftR R) := by
    rw [(shiftR_inj R).summable_iff (sibuyaTail_support R _)]
    exact summable_sibuyaTail hσ0 hα0 hα1 R
  have hshift_eq :
      (∑' r : ℕ+, if R < r then sibuyaStep α r ^ 2 * (r : ℝ) ^ (1 + σ) else 0) =
        ∑' n : ℕ,
          (fun r : ℕ+ ↦ if R < r then sibuyaStep α r ^ 2 * (r : ℝ) ^ (1 + σ) else 0)
            (shiftR R n) := by
    refine ((shiftR_inj R).tsum_eq fun r hr ↦ ?_).symm
    by_contra hnot
    exact hr (sibuyaTail_support R
      (fun r ↦ sibuyaStep α r ^ 2 * (r : ℝ) ^ (1 + σ)) r hnot)
  have hpt : ∀ n : ℕ,
      (fun r : ℕ+ ↦ if R < r then sibuyaStep α r ^ 2 * (r : ℝ) ^ (1 + σ) else 0)
          (shiftR R n) ≤
        sibuyaStep α R ^ 2 * (R : ℝ) ^ (2 + 2 * α) *
          ((n + (R : ℕ) + 1 : ℕ) : ℝ) ^ (-(1 + 2 * α - σ)) := by
    intro n
    set r : ℕ+ := shiftR R n
    have hRr : R < r := by
      change (R : ℕ) < n + (R : ℕ) + 1
      omega
    dsimp only
    rw [ite_eq_left hRr]
    have hstep := sibuyaStep_le_rpow_of_le hα_pos.le hα1.le hRr.le
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast r.pos
    have hsq : sibuyaStep α r ^ 2 ≤
        sibuyaStep α R ^ 2 * ((R : ℝ) / (r : ℝ)) ^ (2 + 2 * α) := by
      have h1 := pow_le_pow_left₀ (sibuyaStep_nonneg hα_pos.le hα1.le r) hstep 2
      rwa [mul_pow, ← Real.rpow_natCast (((R : ℝ) / (r : ℝ)) ^ (1 + α)) 2,
        ← Real.rpow_mul (div_pos hR_pos hr_pos).le,
        show (1 + α) * (2 : ℕ) = 2 + 2 * α by push_cast; ring] at h1
    calc
      sibuyaStep α r ^ 2 * (r : ℝ) ^ (1 + σ)
        ≤ sibuyaStep α R ^ 2 * ((R : ℝ) / (r : ℝ)) ^ (2 + 2 * α) * (r : ℝ) ^ (1 + σ) :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hr_pos.le _)
      _ = sibuyaStep α R ^ 2 * (R : ℝ) ^ (2 + 2 * α) *
            ((n + (R : ℕ) + 1 : ℕ) : ℝ) ^ (-(1 + 2 * α - σ)) := by
          rw [Real.div_rpow hR_pos.le hr_pos.le, div_eq_mul_inv,
            ← Real.rpow_neg hr_pos.le, mul_assoc, mul_assoc,
            ← Real.rpow_add hr_pos, show -(2 + 2 * α) + (1 + σ) = -(1 + 2 * α - σ) by ring]
          rw [← mul_assoc]
          rfl
  have htsum_le := hsum_tail.tsum_le_tsum hpt (hsum_nat.mul_left _)
  rw [tsum_mul_left] at htsum_le
  have hC_nn : 0 ≤ sibuyaStep α R ^ 2 * (R : ℝ) ^ (2 + 2 * α) := by positivity
  calc
    (∑' r : ℕ+, if R < r then sibuyaStep α r ^ 2 * (r : ℝ) ^ (1 + σ) else 0)
      ≤ sibuyaStep α R ^ 2 * (R : ℝ) ^ (2 + 2 * α) *
          ∑' n : ℕ, ((n + (R : ℕ) + 1 : ℕ) : ℝ) ^ (-(1 + 2 * α - σ)) :=
        hshift_eq ▸ htsum_le
    _ ≤ sibuyaStep α R ^ 2 * (R : ℝ) ^ (2 + 2 * α) *
          (-((R : ℝ) ^ (-(2 * α - σ))) / (-(2 * α - σ))) :=
        mul_le_mul_of_nonneg_left hint_le hC_nn
    _ = sibuyaStep α R ^ 2 * (R : ℝ) ^ (2 + σ) / (2 * α - σ) := by
        rw [neg_div_neg_eq, ← mul_div_assoc, mul_assoc (sibuyaStep α R ^ 2),
          ← Real.rpow_add hR_pos, show (2 + 2 * α) + -(2 * α - σ) = 2 + σ by ring]

/-! ### Section 3: General renewal sequence and closed form for Sibuya steps -/

/-- Zero-extended discrete renewal kernel on $\mathbb{N}$ associated to a positive-step
distribution $\pi : \mathbb{N}_+ \to \mathbb{R}$. -/
def stepExtend (π : ℕ+ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => π ⟨n + 1, Nat.succ_pos n⟩

/-- Evaluation of `stepExtend` at $0$. -/
@[simp, grind =] lemma stepExtend_zero (π : ℕ+ → ℝ) : stepExtend π 0 = 0 := (rfl)

/-- Evaluation of `stepExtend` at $n + 1$. -/
@[simp, grind =] lemma stepExtend_succ (π : ℕ+ → ℝ) (n : ℕ) :
    stepExtend π (n + 1) = π ⟨n + 1, Nat.succ_pos n⟩ := (rfl)

/-- Evaluation of `stepExtend` on a positive integer coerced from $\mathbb{N}_+$. -/
@[simp, grind =] lemma stepExtend_pnat (π : ℕ+ → ℝ) (r : ℕ+) :
    stepExtend π (r : ℕ) = π r := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.mpr r.pos
  rw [hn, stepExtend_succ]
  congr 1
  exact PNat.eq hn.symm

/-- Agreement of `stepExtend (sibuyaStep α)` with `ProbabilityTheory.genSibuyaPMF 1 α`. -/
lemma stepExtend_sibuyaStep (α : ℝ) (n : ℕ) :
    stepExtend (sibuyaStep α) n = ProbabilityTheory.genSibuyaPMF 1 α n := by
  cases n with
  | zero => rw [stepExtend_zero, ProbabilityTheory.genSibuyaPMF_zero]
  | succ k => rfl

/-- If $\pi : \mathbb{N}_+ \to \mathbb{R}$ is nonnegative and sums to $1$, then `stepExtend π` is a
proper discrete renewal kernel on $\mathbb{N}$. -/
theorem isProperDiscreteRenewalKernel_stepExtend {π : ℕ+ → ℝ} (hnn : ∀ r, 0 ≤ π r)
    (hsum : HasSum π 1) :
    ProbabilityTheory.IsProperDiscreteRenewalKernel (stepExtend π) := by
  have hhas : HasSum (fun n : ℕ ↦ stepExtend π (n + 1)) 1 := by
    rw [← Equiv.pnatEquivNat.symm.hasSum_iff] at hsum
    exact hsum.congr_fun fun _ ↦ rfl
  have hker := ProbabilityTheory.isDiscreteRenewalKernel_iff_succ.mpr
    ⟨stepExtend_zero π, fun n ↦ hnn _, hhas.summable, hhas.tsum_eq.le⟩
  refine ProbabilityTheory.isProperDiscreteRenewalKernel_iff.mpr ⟨hker, ?_⟩
  rw [hker.summable.tsum_eq_zero_add, stepExtend_zero, zero_add, hhas.tsum_eq]

/-- Renewal sequence $u(x)$ associated to a step distribution $\pi : \mathbb{N}_+ \to \mathbb{R}$,
defined by $u(0) = 1$ and $u(x + 1) = \sum_{r = 1}^{x + 1} \pi(r) u(x + 1 - r)$. -/
def renewalSeq (π : ℕ+ → ℝ) : ℕ → ℝ
  | 0 => 1
  | x + 1 => ∑ r ∈ Finset.range (x + 1),
      π ⟨r + 1, Nat.succ_pos r⟩ * renewalSeq π (x - r)

/-- Base value $u(0) = 1$ of `renewalSeq`. -/
@[simp, grind =] lemma renewalSeq_zero (π : ℕ+ → ℝ) : renewalSeq π 0 = 1 := by rw [renewalSeq]

/-- `Finset.range` form of the step recursion of `renewalSeq`. -/
lemma renewalSeq_succ_eq_sum_range (π : ℕ+ → ℝ) (x : ℕ) :
    renewalSeq π (x + 1) =
      ∑ r ∈ Finset.range (x + 1), π ⟨r + 1, Nat.succ_pos r⟩ * renewalSeq π (x - r) := by
  rw [renewalSeq]

/-- Step recursion of `renewalSeq` at $x + 1$. -/
lemma renewalSeq_succ (π : ℕ+ → ℝ) (x : ℕ) :
    renewalSeq π (x + 1) =
      ∑ r ∈ Finset.Icc 1 (x + 1), stepExtend π r * renewalSeq π (x + 1 - r) := by
  have hset : Finset.Icc 1 (x + 1) = Finset.Ico 1 (x + 2) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [renewalSeq_succ_eq_sum_range, hset, Finset.sum_Ico_eq_sum_range,
    show x + 2 - 1 = x + 1 by omega]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [add_comm 1 r, stepExtend_succ, show x + 1 - (r + 1) = x - r by omega]

/-- Renewal equation at any positive site $x \ge 1$. -/
theorem renewalSeq_eq_sum_Icc (π : ℕ+ → ℝ) {x : ℕ} (hx : 1 ≤ x) :
    renewalSeq π x = ∑ r ∈ Finset.Icc 1 x, stepExtend π r * renewalSeq π (x - r) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hx
  exact renewalSeq_succ π k

private lemma discreteRenewalConv_eq_zero_of_lt (p : ℕ → ℝ) {k x : ℕ} (hk : x < k) :
    ProbabilityTheory.discreteRenewalConv p k x = 0 := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    rw [ProbabilityTheory.discreteRenewalConv_succ]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn2 : n ≤ x := (Finset.mem_Icc.mp hn).2
    rw [ih (by omega), mul_zero]

/-- Convolution-sum characterization: for every step sequence $\pi$ and site $x \in \mathbb{N}$,
$u(x) = \sum_{k=0}^x \pi^{*k}(x)$. -/
theorem renewalSeq_eq_sum_discreteRenewalConv (π : ℕ+ → ℝ) (x : ℕ) :
    renewalSeq π x =
      ∑ k ∈ Finset.range (x + 1),
        ProbabilityTheory.discreteRenewalConv (stepExtend π) k x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    cases x with
    | zero => simp [renewalSeq_zero]
    | succ m =>
      rw [renewalSeq_succ, Finset.sum_range_succ',
        ProbabilityTheory.discreteRenewalConv_zero, ite_eq_right (Nat.succ_ne_zero m), add_zero]
      simp_rw [ProbabilityTheory.discreteRenewalConv_succ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrm : m + 1 - r ≤ m := by omega
      rw [← Finset.mul_sum, ih (m + 1 - r) (Nat.lt_succ_of_le hrm)]
      congr 1
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
      have hlt : m + 1 - r < k := by
        simp only [Finset.mem_range, not_lt] at hk hnot
        omega
      exact discreteRenewalConv_eq_zero_of_lt _ hlt

/-- Infinite-sum convolution characterization:
$u(x) = \sum_{k=0}^\infty \pi^{*k}(x)$. -/
theorem renewalSeq_eq_tsum_discreteRenewalConv (π : ℕ+ → ℝ) (x : ℕ) :
    renewalSeq π x =
      ∑' k : ℕ, ProbabilityTheory.discreteRenewalConv (stepExtend π) k x := by
  rw [renewalSeq_eq_sum_discreteRenewalConv, tsum_eq_sum]
  intro k hk
  rw [Finset.mem_range, not_lt] at hk
  exact discreteRenewalConv_eq_zero_of_lt _ (Nat.lt_of_succ_le hk)

/-- Nonnegativity of `renewalSeq π` when $\pi \ge 0$. -/
theorem renewalSeq_nonneg {π : ℕ+ → ℝ} (hπ : ∀ r, 0 ≤ π r) (x : ℕ) :
    0 ≤ renewalSeq π x := by
  rw [renewalSeq_eq_sum_discreteRenewalConv]
  refine Finset.sum_nonneg fun k _ ↦ ProbabilityTheory.discreteRenewalConv_nonneg (fun n ↦ ?_) k x
  cases n with
  | zero => exact le_rfl
  | succ m => exact hπ _

/-- Upper bound $u(x) \le 1$ when $\pi \ge 0$ and $\sum_{r \ge 1} \pi(r) = 1$. -/
theorem renewalSeq_le_one {π : ℕ+ → ℝ} (hnn : ∀ r, 0 ≤ π r) (hsum : HasSum π 1) (x : ℕ) :
    renewalSeq π x ≤ 1 := by
  have hker := isProperDiscreteRenewalKernel_stepExtend hnn hsum
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    cases x with
    | zero => simp
    | succ m =>
      rw [renewalSeq_succ]
      calc
        ∑ r ∈ Finset.Icc 1 (m + 1), stepExtend π r * renewalSeq π (m + 1 - r)
          ≤ ∑ r ∈ Finset.Icc 1 (m + 1), stepExtend π r := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
            exact mul_le_of_le_one_right (hker.nonneg r) (ih (m + 1 - r) (by omega))
        _ ≤ ∑ r ∈ Finset.range (m + 2), stepExtend π r := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ ?_)
              (fun r _ _ ↦ hker.nonneg r)
            simp only [Finset.mem_Icc] at hr
            exact Finset.mem_range.mpr (by omega)
        _ ≤ 1 := by
            simpa [hker.tsum_eq_one] using
              hker.summable.sum_le_tsum (Finset.range (m + 2)) (fun r _ ↦ hker.nonneg r)

/-- Renewal sequence $u(x)$ of the Sibuya step distribution $\pi_\alpha$. -/
noncomputable def sibuyaRenewalSeq (α : ℝ) (x : ℕ) : ℝ :=
  renewalSeq (sibuyaStep α) x

/-- Unfolding formula for `sibuyaRenewalSeq`. -/
lemma sibuyaRenewalSeq_def (α : ℝ) (x : ℕ) :
    sibuyaRenewalSeq α x = renewalSeq (sibuyaStep α) x := (rfl)

/-- Base value $u(0) = 1$ of `sibuyaRenewalSeq`. -/
@[simp, grind =] lemma sibuyaRenewalSeq_zero (α : ℝ) : sibuyaRenewalSeq α 0 = 1 :=
  renewalSeq_zero _

/-- Closed-form ascending Pochhammer representation of the Sibuya renewal sequence:
$u(x) = (\alpha)_x / x!$ for all $\alpha \in \mathbb{R}$ and $x \in \mathbb{N}$. -/
theorem sibuyaRenewalSeq_eq_ascPochhammer (α : ℝ) (x : ℕ) :
    sibuyaRenewalSeq α x = (ascPochhammer ℝ x).eval α / (x ! : ℝ) := by
  let f : ℕ → ℝ := fun n ↦ (ascPochhammer ℝ n).eval α / (n ! : ℝ)
  have hf_rec : ∀ n : ℕ,
      f (n + 1) = ∑ r ∈ Finset.Icc 1 (n + 1), stepExtend (sibuyaStep α) r * f (n + 1 - r) := by
    intro n
    have hchu := Ring.add_choose_eq (r := -α) (s := α) (n + 1) (Commute.all (-α) α)
    rw [neg_add_cancel, Ring.choose_zero_succ] at hchu
    have hpow : ∀ k : ℕ, (-1 : ℝ) ^ k * Ring.choose (-α) k = f k := fun k ↦ by
      have hc := ascPochhammer_eval_neg_div_fac_eq_choose_real (-α) k
      simpa [f, neg_neg] using hc.symm
    have hsum0 :
        ∑ ij ∈ Finset.antidiagonal (n + 1),
          f ij.1 * ((-1 : ℝ) ^ ij.2 * Ring.choose α ij.2) = 0 := by
      have hmul : (0 : ℝ) = (-1 : ℝ) ^ (n + 1) *
          ∑ ij ∈ Finset.antidiagonal (n + 1), Ring.choose (-α) ij.1 * Ring.choose α ij.2 := by
        rw [← hchu, mul_zero]
      rw [Finset.mul_sum] at hmul
      symm
      rw [hmul]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hij_eq : ij.1 + ij.2 = n + 1 := Finset.mem_antidiagonal.mp hij
      rw [← hpow ij.1, ← hij_eq, pow_add]
      ring
    rw [← Finset.Nat.sum_antidiagonal_swap] at hsum0
    simp only [Prod.fst_swap, Prod.snd_swap] at hsum0
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun b a ↦ f a * ((-1 : ℝ) ^ b * Ring.choose α b)),
      Finset.sum_range_succ'] at hsum0
    simp only [Nat.sub_zero, pow_zero, Ring.choose_zero_right, mul_one] at hsum0
    have hIcc :
        ∑ k ∈ Finset.range (n + 1),
          f (n + 1 - (k + 1)) * ((-1 : ℝ) ^ (k + 1) * Ring.choose α (k + 1)) =
        -(∑ r ∈ Finset.Icc 1 (n + 1), stepExtend (sibuyaStep α) r * f (n + 1 - r)) := by
      have hset : Finset.Icc 1 (n + 1) = Finset.Ico 1 (n + 2) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hset, Finset.sum_Ico_eq_sum_range, show n + 2 - 1 = n + 1 by omega,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [add_comm 1 k, stepExtend_sibuyaStep,
        ProbabilityTheory.genSibuyaPMF_one_left_eq_choose, pow_succ]
      ring
    rw [hIcc] at hsum0
    linarith
  change renewalSeq (sibuyaStep α) x = f x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    cases x with
    | zero => simp [f]
    | succ m =>
      rw [renewalSeq_succ, hf_rec m]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      rw [ih (m + 1 - r) (by omega)]

/-- Gamma-ratio representation of the Sibuya renewal sequence for $\alpha > 0$:
$u(x) = \frac{\Gamma(x + \alpha)}{\Gamma(\alpha)\,x!}$. -/
theorem sibuyaRenewalSeq_eq_gamma {α : ℝ} (hα : 0 < α) (x : ℕ) :
    sibuyaRenewalSeq α x = Real.Gamma ((x : ℝ) + α) / (Real.Gamma α * (x ! : ℝ)) := by
  have hne : ∀ k : ℕ, α ≠ -(k : ℝ) := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [sibuyaRenewalSeq_eq_ascPochhammer, ← Real.Gamma_add_nat_div_Gamma_eq α hne,
    add_comm α (x : ℝ), div_div]

/-- Strict positivity of `sibuyaRenewalSeq α x` for every $\alpha > 0$ and $x \in \mathbb{N}$. -/
theorem sibuyaRenewalSeq_pos {α : ℝ} (hα : 0 < α) (x : ℕ) : 0 < sibuyaRenewalSeq α x := by
  rw [sibuyaRenewalSeq_eq_gamma hα x]
  exact div_pos (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos (Real.Gamma_pos_of_pos hα) (by positivity))

/-- Large-$x$ asymptotic equivalence for the Sibuya renewal sequence for $\alpha > 0$:
$u(x) \sim \frac{1}{\Gamma(\alpha)} x^{\alpha - 1}$. -/
theorem isEquivalent_sibuyaRenewalSeq {α : ℝ} (hα : 0 < α) :
    (fun x : ℕ ↦ sibuyaRenewalSeq α x) ~[atTop]
      fun x : ℕ ↦ (Real.Gamma α)⁻¹ * (x : ℝ) ^ (α - 1) := by
  have hG := (Real.isEquivalent_Gamma_natCast_add_one_add (α - 1)).div
    (IsEquivalent.refl (u := fun x : ℕ ↦ Real.Gamma α * (x ! : ℝ)))
  refine (hG.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun x ↦ ?_
    simp only [Pi.div_apply]
    rw [sibuyaRenewalSeq_eq_gamma hα x, show (x : ℝ) + 1 + (α - 1) = (x : ℝ) + α by ring]
  · refine Eventually.of_forall fun x ↦ ?_
    have hfac : (x ! : ℝ) ≠ 0 := by positivity
    simp only [Pi.div_apply]
    field_simp [hfac]

/-! ### Section 4: Overlap sum, step $L^2$ sum, and zeta tail bound -/

/-- Identification of $u(x)^2$ with the ordinary hypergeometric coefficient
${}_2F_1(\alpha, \alpha; 1; x)$. -/
theorem sibuyaRenewalSeq_sq_eq_hypergeometricCoeff (α : ℝ) (x : ℕ) :
    sibuyaRenewalSeq α x ^ 2 = ordinaryHypergeometricCoefficient α α 1 x := by
  rw [sibuyaRenewalSeq_eq_ascPochhammer, ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
  have hfac : (x ! : ℝ) ≠ 0 := by positivity
  field_simp [hfac]

/-- Identification of the extended square-step coefficients with the ordinary hypergeometric
coefficient ${}_2F_1(-\alpha, -\alpha; 1; r)$. -/
theorem stepExtend_sibuyaStep_sq_eq_hypergeometricCoeff (α : ℝ) (r : ℕ) :
    (if r = 0 then (1 : ℝ) else stepExtend (sibuyaStep α) r ^ 2) =
      ordinaryHypergeometricCoefficient (-α) (-α) 1 r := by
  rw [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
  cases r with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [stepExtend_sibuyaStep, ProbabilityTheory.genSibuyaPMF_one_left,
      ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
      show -α + 1 = 1 - α by ring]
    have hfac : ((k + 1)! : ℝ) ≠ 0 := by positivity
    field_simp [hfac]

/-- Summability of $x \mapsto u(x)^2$ for $\alpha < 1 / 2$ (in particular $0 < \alpha < 1 / 2$). -/
theorem summable_sibuyaRenewalSeq_sq {α : ℝ} (hα : α < 1 / 2) :
    Summable (fun x : ℕ ↦ sibuyaRenewalSeq α x ^ 2) := by
  have hs := (Real.summable_ordinaryHypergeometricCoefficient (a := α) (b := α) (c := 1)
    (fun _ ↦ by positivity) (by linarith)).of_abs
  exact hs.congr fun x ↦ (sibuyaRenewalSeq_sq_eq_hypergeometricCoeff α x).symm

/-- Closed-form overlap sum (`HasSum` form): for $\alpha < 1 / 2$ (in particular
$0 < \alpha < 1 / 2$),
$\sum_{x=0}^\infty u(x)^2 = \frac{\Gamma(1 - 2\alpha)}{\Gamma(1 - \alpha)^2}$. -/
theorem hasSum_sibuyaRenewalSeq_sq {α : ℝ} (hα : α < 1 / 2) :
    HasSum (fun x : ℕ ↦ sibuyaRenewalSeq α x ^ 2)
      (Real.Gamma (1 - 2 * α) / Real.Gamma (1 - α) ^ 2) := by
  have hG := Real.hasSum_ordinaryHypergeometricCoefficient (a := α) (b := α) (c := 1)
    (fun _ ↦ by positivity) (by linarith)
  rw [Real.Gamma_one, one_mul, show (1 : ℝ) - α - α = 1 - 2 * α by ring, ← sq] at hG
  exact hG.congr_fun fun x ↦ sibuyaRenewalSeq_sq_eq_hypergeometricCoeff α x

/-- Closed-form overlap sum (`tsum` form): for $\alpha < 1 / 2$ (in particular
$0 < \alpha < 1 / 2$),
$W(\alpha) = \sum_{x=0}^\infty u(x)^2 = \frac{\Gamma(1 - 2\alpha)}{\Gamma(1 - \alpha)^2}$. -/
theorem tsum_sibuyaRenewalSeq_sq {α : ℝ} (hα : α < 1 / 2) :
    ∑' x : ℕ, sibuyaRenewalSeq α x ^ 2 =
      Real.Gamma (1 - 2 * α) / Real.Gamma (1 - α) ^ 2 :=
  (hasSum_sibuyaRenewalSeq_sq hα).tsum_eq

/-- Divergence of the overlap sum $W(\alpha)$ for $\alpha \ge 1 / 2$. -/
theorem not_summable_sibuyaRenewalSeq_sq {α : ℝ} (hα : 1 / 2 ≤ α) :
    ¬ Summable (fun x : ℕ ↦ sibuyaRenewalSeq α x ^ 2) := by
  have hα_pos : 0 < α := by linarith
  have heq := (isEquivalent_sibuyaRenewalSeq hα_pos).mul (isEquivalent_sibuyaRenewalSeq hα_pos)
  have heq_sq : (fun x : ℕ ↦ sibuyaRenewalSeq α x ^ 2) ~[atTop]
      fun x : ℕ ↦ (Real.Gamma α)⁻¹ ^ 2 * (x : ℝ) ^ (2 * (α - 1)) := by
    refine (heq.congr_left (Eventually.of_forall fun x ↦ by simp [sq])).congr_right ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
    simp only [Pi.mul_apply, sq]
    rw [mul_mul_mul_comm, ← Real.rpow_add hx_pos, show α - 1 + (α - 1) = 2 * (α - 1) by ring]
  have hC : 0 < (Real.Gamma α)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hα_pos))
  exact not_summable_of_isEquivalent_mul_rpow_p hC (by linarith) heq_sq

/-- Summability of $\sum_{r \ge 1} \pi_\alpha(r)^2$ for $\alpha > 0$. -/
theorem summable_sibuyaStep_sq {α : ℝ} (hα : 0 < α) :
    Summable (fun r : ℕ+ ↦ sibuyaStep α r ^ 2) := by
  have hs := (Real.summable_ordinaryHypergeometricCoefficient (a := -α) (b := -α) (c := 1)
    (fun _ ↦ by positivity) (by linarith)).of_abs
  have hs1 : Summable (fun n : ℕ ↦ ordinaryHypergeometricCoefficient (-α) (-α) 1 (n + 1)) :=
    (summable_nat_add_iff 1).mpr hs
  rw [← Equiv.pnatEquivNat.symm.summable_iff]
  refine hs1.congr fun n ↦ ?_
  have heq := stepExtend_sibuyaStep_sq_eq_hypergeometricCoeff α (n + 1)
  rw [ite_eq_right (Nat.succ_ne_zero n)] at heq
  exact heq.symm

/-- Closed-form square-step sum (`HasSum` form): for $\alpha > 0$,
$\sum_{r \ge 1} \pi_\alpha(r)^2 = \frac{\Gamma(1 + 2\alpha)}{\Gamma(1 + \alpha)^2} - 1$. -/
theorem hasSum_sibuyaStep_sq {α : ℝ} (hα : 0 < α) :
    HasSum (fun r : ℕ+ ↦ sibuyaStep α r ^ 2)
      (Real.Gamma (1 + 2 * α) / Real.Gamma (1 + α) ^ 2 - 1) := by
  have hG := Real.hasSum_ordinaryHypergeometricCoefficient (a := -α) (b := -α) (c := 1)
    (fun _ ↦ by positivity) (by linarith)
  rw [Real.Gamma_one, one_mul, show (1 : ℝ) - (-α) - (-α) = 1 + 2 * α by ring,
    show (1 : ℝ) - (-α) = 1 + α by ring, ← sq] at hG
  have hshift := (hasSum_nat_add_iff' 1).mpr hG
  simp only [Finset.sum_range_one, ordinaryHypergeometricCoefficient, ascPochhammer_zero,
    eval_one, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one] at hshift
  rw [← Equiv.pnatEquivNat.symm.hasSum_iff]
  refine hshift.congr_fun fun n ↦ ?_
  have heq := stepExtend_sibuyaStep_sq_eq_hypergeometricCoeff α (n + 1)
  rw [ite_eq_right (Nat.succ_ne_zero n)] at heq
  exact heq

/-- Closed-form square-step sum (`tsum` form): for $\alpha > 0$,
$\sum_{r \ge 1} \pi_\alpha(r)^2 = \frac{\Gamma(1 + 2\alpha)}{\Gamma(1 + \alpha)^2} - 1$. -/
theorem tsum_sibuyaStep_sq {α : ℝ} (hα : 0 < α) :
    ∑' r : ℕ+, sibuyaStep α r ^ 2 =
      Real.Gamma (1 + 2 * α) / Real.Gamma (1 + α) ^ 2 - 1 :=
  (hasSum_sibuyaStep_sq hα).tsum_eq

private lemma riemannZeta_re_eq_tsum_pnat {p : ℝ} (hp : 1 < p) :
    Summable (fun r : ℕ+ ↦ (r : ℝ) ^ (-p)) ∧
      (riemannZeta (p : ℂ)).re = ∑' r : ℕ+, (r : ℝ) ^ (-p) := by
  have hsum_nat : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-p)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
  have hsum_pnat : Summable (fun r : ℕ+ ↦ (r : ℝ) ^ (-p)) := by
    rw [← Equiv.pnatEquivNat.symm.summable_iff]
    exact hsum_nat
  refine ⟨hsum_pnat, ?_⟩
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow (s := (p : ℂ)) (by simpa using hp)
  have hterm : (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ (p : ℂ)) =
      fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) ^ (-p) : ℝ) : ℂ) := by
    ext n
    have hpos : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
    rw [show (n : ℂ) + 1 = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hpos p, ← Complex.ofReal_one, ← Complex.ofReal_div,
      one_div, ← Real.rpow_neg hpos]
  rw [hzeta, hterm, ← Complex.ofReal_tsum, Complex.ofReal_re,
    ← Equiv.pnatEquivNat.symm.tsum_eq (fun r : ℕ+ ↦ (r : ℝ) ^ (-p))]
  rfl

/-- Summability of the weighted square-step series $\sum_{r \ge 1} \pi_\alpha(r)^2 r^{1 + \sigma}$
for $\sigma > 0$ and $\sigma / 2 < \alpha < 1$ (in particular $0 < \sigma < 1$). -/
theorem summable_sibuyaStep_sq_mul_rpow {σ α : ℝ} (hσ0 : 0 < σ)
    (hα0 : σ / 2 < α) (hα1 : α < 1) :
    Summable (fun r : ℕ+ ↦ sibuyaStep α r ^ 2 * (r : ℝ) ^ (1 + σ)) := by
  have hα_pos : 0 < α := by linarith
  have hp : 1 < 1 + 2 * α - σ := by linarith
  have hzeta := (riemannZeta_re_eq_tsum_pnat hp).1
  refine Summable.of_nonneg_of_le (fun r ↦ by positivity) (fun r ↦ ?_) (hzeta.mul_left (α ^ 2))
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast r.pos
  have hstep := sibuyaStep_le_alpha_mul_rpow hα_pos.le hα1.le r
  have hsq : sibuyaStep α r ^ 2 ≤ α ^ 2 * (r : ℝ) ^ (-2 - 2 * α) := by
    have h1 := pow_le_pow_left₀ (sibuyaStep_nonneg hα_pos.le hα1.le r) hstep 2
    rwa [mul_pow, ← Real.rpow_natCast ((r : ℝ) ^ (-1 - α)) 2,
      ← Real.rpow_mul hr_pos.le, show (-1 - α) * (2 : ℕ) = -2 - 2 * α by push_cast; ring] at h1
  calc
    sibuyaStep α r ^ 2 * (r : ℝ) ^ (1 + σ)
      ≤ α ^ 2 * (r : ℝ) ^ (-2 - 2 * α) * (r : ℝ) ^ (1 + σ) :=
        mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hr_pos.le _)
    _ = α ^ 2 * (r : ℝ) ^ (-(1 + 2 * α - σ)) := by
        rw [mul_assoc, ← Real.rpow_add hr_pos,
          show (-2 - 2 * α) + (1 + σ) = -(1 + 2 * α - σ) by ring]

/-- Upper bound for the weighted square-step series in terms of the Riemann zeta function:
for $\sigma > 0$ and $\sigma / 2 < \alpha < 1$ (in particular $0 < \sigma < 1$),
$\sum_{r \ge 1} \pi_\alpha(r)^2 r^{1 + \sigma} \le \alpha^2 \zeta(1 + 2\alpha - \sigma)$. -/
theorem tsum_sibuyaStep_sq_mul_rpow_le {σ α : ℝ} (hσ0 : 0 < σ)
    (hα0 : σ / 2 < α) (hα1 : α < 1) :
    ∑' r : ℕ+, sibuyaStep α r ^ 2 * (r : ℝ) ^ (1 + σ) ≤
      α ^ 2 * (riemannZeta (1 + 2 * α - σ : ℂ)).re := by
  have hα_pos : 0 < α := by linarith
  have hp : 1 < 1 + 2 * α - σ := by linarith
  obtain ⟨hsum_pnat, hzeta⟩ := riemannZeta_re_eq_tsum_pnat hp
  have hsum_lhs := summable_sibuyaStep_sq_mul_rpow hσ0 hα0 hα1
  have hpt : ∀ r : ℕ+,
      sibuyaStep α r ^ 2 * (r : ℝ) ^ (1 + σ) ≤ α ^ 2 * (r : ℝ) ^ (-(1 + 2 * α - σ)) := by
    intro r
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast r.pos
    have hstep := sibuyaStep_le_alpha_mul_rpow hα_pos.le hα1.le r
    have hsq : sibuyaStep α r ^ 2 ≤ α ^ 2 * (r : ℝ) ^ (-2 - 2 * α) := by
      have h1 := pow_le_pow_left₀ (sibuyaStep_nonneg hα_pos.le hα1.le r) hstep 2
      rwa [mul_pow, ← Real.rpow_natCast ((r : ℝ) ^ (-1 - α)) 2,
        ← Real.rpow_mul hr_pos.le, show (-1 - α) * (2 : ℕ) = -2 - 2 * α by push_cast; ring] at h1
    calc
      sibuyaStep α r ^ 2 * (r : ℝ) ^ (1 + σ)
        ≤ α ^ 2 * (r : ℝ) ^ (-2 - 2 * α) * (r : ℝ) ^ (1 + σ) :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hr_pos.le _)
      _ = α ^ 2 * (r : ℝ) ^ (-(1 + 2 * α - σ)) := by
          rw [mul_assoc, ← Real.rpow_add hr_pos,
            show (-2 - 2 * α) + (1 + σ) = -(1 + 2 * α - σ) by ring]
  have hle := hsum_lhs.tsum_le_tsum hpt (hsum_pnat.mul_left (α ^ 2))
  rw [tsum_mul_left, ← hzeta] at hle
  simpa [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one,
    Complex.ofReal_ofNat] using hle

/-! ### Section 5: Concrete sanity-check evaluations -/

/-- Concrete evaluation at $\alpha = 1 / 2$ and $r = 1$: $\pi_{1/2}(1) = 1 / 2$. -/
theorem sibuyaStep_one_half_one : sibuyaStep (1 / 2) 1 = 1 / 2 := by simp

/-- Concrete evaluation at $\alpha = 1 / 2$ and $r = 2$: $\pi_{1/2}(2) = 1 / 8$. -/
theorem sibuyaStep_one_half_two : sibuyaStep (1 / 2) 2 = 1 / 8 := by
  rw [sibuyaStep_eq_prod]
  norm_num [Finset.prod_Ico_succ_top]

/-- Concrete renewal value at $\alpha = 1 / 2$ and $x = 2$: $u(2) = 3 / 8$. -/
theorem sibuyaRenewalSeq_one_half_two : sibuyaRenewalSeq (1 / 2) 2 = 3 / 8 := by
  rw [sibuyaRenewalSeq_eq_ascPochhammer, ascPochhammer_succ_right, ascPochhammer_one]
  norm_num

/-- Deterministic boundary evaluation at $\alpha = 1$: $\pi_1(1) = 1$ and $\pi_1(2) = 0$. -/
theorem sibuyaStep_one_boundary : sibuyaStep 1 1 = 1 ∧ sibuyaStep 1 2 = 0 := by
  refine ⟨by simp, ?_⟩
  rw [sibuyaStep_eq_prod]
  norm_num [Finset.prod_Ico_succ_top]

end Papers.arxiv_2610_11872
