module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, "Bohr phenomenon for analytic and harmonic mappings on shifted disks",
   arXiv:2603.16834 (arXiv:2603.16834v1), https://arxiv.org/abs/2603.16834. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2603_16834.AreaExtremal

import PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Conformal.Area

/-!
# Higher-Order Schwarz–Pick, Subordination Bijections, and Coefficient Inequalities

Foundational analytic and harmonic coefficient inequalities and conformal subordination transfers
under standard Lean axioms for Vasudevarao Allu, Raju Biswas, and Rajib Mandal, *Bohr phenomenon
for analytic and harmonic mappings on shifted disks* (`arXiv:2603.16834v1` / `arXiv:2603.16834`):

1. **Ruscheweyh higher-order Schwarz–Pick inequality**: sharp derivative bounds for bounded
   analytic functions on the open unit disk `Metric.ball (0 : ℂ) 1`.
2. **Fournier–Ruscheweyh origin coefficient bound and origin-centered conformal subordination**:
   Maclaurin coefficient bound $|f^{(n)}(0)| / n! \le (1 - |f(0)|^2) / (1 + \gamma)$ for
   $f \in \mathcal{B}(\Omega_\gamma)$, mutually inverse origin-preserving Möbius bijections
   `toShiftedDiskFromOrigin γ` and `fromShiftedDiskAtOrigin γ` between `Metric.ball (0 : ℂ) 1` and
   `shiftedDisk γ`, subdisk-area transfer to radius $1 / 3$, and majorant subordination
   $M_f(\rho) \le M_{f \circ \Theta_\gamma}(\rho / (1 + \gamma - \gamma \rho))$.
3. **Subordinated derivative quadratic coefficient inequalities**: area-weighted and unweighted
   radial $L^2$ Taylor coefficient comparisons under $|g'(z)| \le k |h'(z)|$ on both
   `Metric.ball (0 : ℂ) 1` and `shiftedDisk γ`, in general `DifferentiableOn` form and explicit
   `HasSum` power-series form.
4. **Shifted-disk Wiener coefficient inequality**: $|a_n| \le (1 - \gamma)^n (1 - |a_0|^2)$ for
   $f \in \mathcal{B}(\Omega_\gamma)$ and $n \ge 1$.
5. **Harmonic tail majorant bounds on `shiftedDisk γ`**: infinite-series Cauchy–Schwarz inequality,
   Wiener Cauchy–Schwarz tail bound, and sharp Kayumov–Ponnusamy tail bound in the
   $\rho \le |h(c_\gamma)|$ regime.

## Main declarations

* `Papers.arxiv_2603_16834.IsBoundedAnalyticOn.norm_iteratedDeriv_div_factorial_le`,
  `Papers.arxiv_2603_16834.norm_iteratedDeriv_div_factorial_le_of_isBoundedByOneOnDisc`.
* `Papers.arxiv_2603_16834.IsBoundedAnalyticOn.norm_taylorCoeffAtZero_le_shiftedDisk`,
  `Papers.arxiv_2603_16834.norm_coeff_le_of_isBoundedAnalyticOn_shiftedDisk_hasSum`,
  `Papers.arxiv_2603_16834.toShiftedDiskFromOrigin`,
  `Papers.arxiv_2603_16834.fromShiftedDiskAtOrigin`,
  `Papers.arxiv_2603_16834.discSubdiskArea_mul_one_sub_le_comp_toShiftedDiskFromOrigin_one_third`,
  `Papers.arxiv_2603_16834.bohrMajorant_le_bohrMajorant_comp_toShiftedDiskFromOrigin`.
* `Papers.arxiv_2603_16834.tsum_succ_mul_norm_taylorCoeffAtZero_sq_le`,
  `Papers.arxiv_2603_16834.tsum_mul_norm_taylorCoeffAtZero_sq_le`,
  `Papers.arxiv_2603_16834.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le_of_norm_deriv_le`,
  `Papers.arxiv_2603_16834.lemma_2_2_unitDisk_hasSum`,
  `Papers.arxiv_2603_16834.tsum_succ_mul_norm_shiftedTaylorCoeff_sq_le`,
  `Papers.arxiv_2603_16834.tsum_norm_shiftedTaylorCoeff_succ_sq_mul_pow_le`,
  `Papers.arxiv_2603_16834.lemma_2_3_shiftedDisk_hasSum`.
* `Papers.arxiv_2603_16834.IsBoundedAnalyticOn.norm_shiftedTaylorCoeff_le`,
  `Papers.arxiv_2603_16834.lemma_2_4_shiftedDisk_hasSum`.
* `Papers.arxiv_2603_16834.tsum_mul_le_sqrt_tsum_sq_mul_sqrt_tsum_sq`,
  `Papers.arxiv_2603_16834.tsum_norm_shiftedTaylorCoeff_succ_le_wiener`,
  `Papers.arxiv_2603_16834.tsum_norm_shiftedTaylorCoeff_succ_le_of_le_norm_center`,
  `Papers.arxiv_2603_16834.tsum_norm_shiftedTaylorCoeff_holomorphic_succ_le_of_le_norm_center`.

## Source correspondence

In `P1_Allu_Biswas_Mandal.tex`:

* `\label{le1}` (lines 173–174):
  `IsBoundedAnalyticOn.norm_iteratedDeriv_div_factorial_le`,
  `norm_iteratedDeriv_div_factorial_le_of_isBoundedByOneOnDisc`.
* Section 1 surveyed results & subordination bridges (lines 116–162):
  `IsBoundedAnalyticOn.norm_taylorCoeffAtZero_le_shiftedDisk`,
  `norm_coeff_le_of_isBoundedAnalyticOn_shiftedDisk_hasSum`,
  `toShiftedDiskFromOrigin`, `fromShiftedDiskAtOrigin`,
  `discSubdiskArea_mul_one_sub_le_comp_toShiftedDiskFromOrigin_one_third`,
  `bohrMajorant_le_bohrMajorant_comp_toShiftedDiskFromOrigin`,
  `bohrMajorant_le_comp_toShiftedDiskFromOrigin_one_third`.
* `\label{le3}` (lines 175–177):
  `tsum_succ_mul_norm_taylorCoeffAtZero_sq_le`, `tsum_mul_norm_taylorCoeffAtZero_sq_le`,
  `tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le_of_norm_deriv_le`,
  `lemma_2_2_unitDisk_hasSum`.
* `\label{le4}` (lines 178–192):
  `tsum_succ_mul_norm_shiftedTaylorCoeff_sq_le`, `tsum_mul_norm_shiftedTaylorCoeff_sq_le`,
  `tsum_norm_shiftedTaylorCoeff_succ_sq_mul_pow_le`, `lemma_2_3_shiftedDisk_hasSum`.
* `\label{le2}` (lines 193–202):
  `IsBoundedAnalyticOn.norm_shiftedTaylorCoeff_le`, `lemma_2_4_shiftedDisk_hasSum`.
* Section 3 harmonic tail majorant estimates (lines 280–288):
  `shiftedMajorant_eq_norm_center_add_tsum`,
  `tsum_norm_shiftedTaylorCoeff_succ_le_wiener`,
  `tsum_norm_shiftedTaylorCoeff_holomorphic_succ_le_wiener`,
  `tsum_norm_shiftedTaylorCoeff_succ_le_of_le_norm_center`,
  `tsum_norm_shiftedTaylorCoeff_holomorphic_succ_le_of_le_norm_center`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_16834

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

/-! ### 1. Ruscheweyh Higher-Order Schwarz–Pick Inequality -/

section RuscheweyhSchwarzPick

/-- Ruscheweyh higher-order Schwarz–Pick inequality for `IsBoundedAnalyticOn` on the open unit
disk: for $f \in \mathcal{B}(\mathbb{D})$, $n \ge 1$, and $\alpha \in \mathbb{D}$,
$|f^{(n)}(\alpha)| / n! \le (1 - |f(\alpha)|^2) / ((1 - |\alpha|)^{n - 1} (1 - |\alpha|^2))$. -/
theorem IsBoundedAnalyticOn.norm_iteratedDeriv_div_factorial_le {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (Metric.ball (0 : ℂ) 1) f) {n : ℕ} (hn : 1 ≤ n) {α : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    ‖iteratedDeriv n f α‖ / (n.factorial : ℝ) ≤
      (1 - ‖f α‖ ^ 2) / ((1 - ‖α‖) ^ (n - 1) * (1 - ‖α‖ ^ 2)) :=
  (isBoundedAnalyticOn_unitDisk_iff_isDiskSchur.mp hf).norm_iteratedDeriv_div_factorial_le hn hα

/-- Companion form of the Ruscheweyh higher-order Schwarz–Pick inequality for
`Complex.IsBoundedByOneOnDisc`. -/
theorem norm_iteratedDeriv_div_factorial_le_of_isBoundedByOneOnDisc {f : ℂ → ℂ}
    (hf : Complex.IsBoundedByOneOnDisc f) {n : ℕ} (hn : 1 ≤ n) {α : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    ‖iteratedDeriv n f α‖ / (n.factorial : ℝ) ≤
      (1 - ‖f α‖ ^ 2) / ((1 - ‖α‖) ^ (n - 1) * (1 - ‖α‖ ^ 2)) :=
  (isBoundedAnalyticOn_unitDisk_iff_isBoundedByOneOnDisc.mpr
    hf).norm_iteratedDeriv_div_factorial_le hn hα

end RuscheweyhSchwarzPick

/-! ### 2. Fournier–Ruscheweyh Origin Coefficient Bound & Subordination Map on `shiftedDisk γ` -/

section OriginCoefficientAndSubordination

private lemma one_sub_ofReal_ne_zero {γ : ℝ} (hγ : γ ≠ 1) : (1 : ℂ) - (γ : ℂ) ≠ 0 := by
  have hsub : (1 : ℝ) - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  exact_mod_cast hsub

private lemma analyticOnNhd_iteratedDeriv_unitDisk {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) (n : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv n g) (Metric.ball (0 : ℂ) 1) := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; exact hg.analyticOnNhd isOpen_ball
  | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv

private lemma iteratedDeriv_comp_toUnitDisk {γ : ℝ} (hγ : γ < 1) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) (n : ℕ) {z : ℂ}
    (hz : z ∈ shiftedDisk γ) :
    iteratedDeriv n (fun w : ℂ ↦ g (toUnitDisk γ w)) z =
      (1 - (γ : ℂ)) ^ n * iteratedDeriv n g (toUnitDisk γ z) := by
  induction n generalizing z with
  | zero => simp
  | succ m ih =>
    have hev : iteratedDeriv m (fun w : ℂ ↦ g (toUnitDisk γ w)) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (1 - (γ : ℂ)) ^ m * iteratedDeriv m g (toUnitDisk γ w) := by
      filter_upwards [(isOpen_shiftedDisk γ).mem_nhds hz] with w hw using ih hw
    have hm_at : DifferentiableAt ℂ (iteratedDeriv m g) (toUnitDisk γ z) :=
      (analyticOnNhd_iteratedDeriv_unitDisk hg m _
        (mapsTo_toUnitDisk_unitDisk hγ hz)).differentiableAt
    rw [iteratedDeriv_succ, hev.deriv_eq, deriv_const_mul_field]
    change (1 - (γ : ℂ)) ^ m * deriv (iteratedDeriv m g ∘ toUnitDisk γ) z = _
    rw [deriv_comp z hm_at (differentiable_toUnitDisk γ z), ← iteratedDeriv_succ,
      deriv_toUnitDisk, pow_succ]
    ring

/-- Fournier–Ruscheweyh origin Maclaurin coefficient bound on `shiftedDisk γ`: for
$\gamma \in [0, 1)$, $f \in \mathcal{B}(\Omega_\gamma)$, and $n \ge 1$,
$|f^{(n)}(0) / n!| \le (1 - |f(0)|^2) / (1 + \gamma)$. -/
theorem IsBoundedAnalyticOn.norm_taylorCoeffAtZero_le_shiftedDisk {γ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖Complex.taylorCoeffAtZero f n‖ ≤ (1 - ‖f 0‖ ^ 2) / (1 + γ) := by
  let g : ℂ → ℂ := f ∘ fromUnitDisk γ
  have hg : IsBoundedAnalyticOn (Metric.ball (0 : ℂ) 1) g :=
    isBoundedAnalyticOn_unitDisk_iff_isBoundedByOneOnDisc.mpr
      ((isBoundedByOneOnDisc_comp_fromUnitDisk_iff hγ.2).mpr hf)
  have hfeq : f = fun w : ℂ ↦ g (toUnitDisk γ w) := funext fun w ↦ by
    change f w = f (fromUnitDisk γ (toUnitDisk γ w)); rw [fromUnitDisk_toUnitDisk hγ.2.ne]
  have hγ_mem : (γ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hγ.1]; exact hγ.2
  have hg_gamma : g (γ : ℂ) = f 0 := by
    change f (fromUnitDisk γ (γ : ℂ)) = f 0; rw [fromUnitDisk_self]
  have hiter : iteratedDeriv n f 0 = (1 - (γ : ℂ)) ^ n * iteratedDeriv n g (γ : ℂ) := by
    conv_lhs => rw [hfeq]
    rw [iteratedDeriv_comp_toUnitDisk hγ.2 hg.differentiableOn n (zero_mem_shiftedDisk hγ),
      toUnitDisk_zero_right]
  have h1mg_pos : 0 < 1 - γ := sub_pos.mpr hγ.2
  have h1pg_pos : 0 < 1 + γ := by linarith [hγ.1]
  have hnorm_tc : ‖Complex.taylorCoeffAtZero f n‖ =
      (1 - γ) ^ n * (‖iteratedDeriv n g (γ : ℂ)‖ / (n.factorial : ℝ)) := by
    rw [Complex.taylorCoeffAtZero_def, hiter, norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
      norm_pow, show (1 : ℂ) - (γ : ℂ) = ((1 - γ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg h1mg_pos.le]
    ring
  have hsp := hg.norm_iteratedDeriv_div_factorial_le hn hγ_mem
  rw [hg_gamma, Complex.norm_of_nonneg hγ.1] at hsp
  rw [hnorm_tc]
  refine (mul_le_mul_of_nonneg_left hsp (pow_nonneg h1mg_pos.le n)).trans_eq ?_
  have hpow_split : (1 - γ) ^ (n - 1) * (1 - γ ^ 2) = (1 - γ) ^ n * (1 + γ) := by
    calc (1 - γ) ^ (n - 1) * (1 - γ ^ 2)
        = (1 - γ) ^ (n - 1) * (1 - γ) * (1 + γ) := by ring
      _ = (1 - γ) ^ (n - 1 + 1) * (1 + γ) := by rw [pow_succ]
      _ = (1 - γ) ^ n * (1 + γ) := by rw [Nat.sub_add_cancel hn]
  rw [hpow_split]
  field_simp [pow_ne_zero n h1mg_pos.ne', h1pg_pos.ne']

/-- Explicit `HasSum` Maclaurin form of the Fournier–Ruscheweyh origin coefficient bound: for
$\gamma \in [0, 1)$, $f \in \mathcal{B}(\Omega_\gamma)$ with $f(z) = \sum_{n=0}^\infty \alpha_n z^n$
on $\mathbb{D}$, and $n \ge 1$, $|\alpha_n| \le (1 - |\alpha_0|^2) / (1 + \gamma)$. -/
theorem norm_coeff_le_of_isBoundedAnalyticOn_shiftedDisk_hasSum {γ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} {α : ℕ → ℂ}
    (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ α n * z ^ n) (f z))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖α n‖ ≤ (1 - ‖α 0‖ ^ 2) / (1 + γ) := by
  have htc := (differentiableOn_and_taylorCoeffAtZero_eq_of_hasSum_unitDisk hsum).2
  rw [← htc n, ← htc 0, Complex.taylorCoeffAtZero_zero]
  exact hf.norm_taylorCoeffAtZero_le_shiftedDisk hγ hn

/-- Origin-preserving conformal Möbius map
$\Theta_\gamma(\zeta) = (1 + \gamma)\zeta / (1 + \gamma \zeta)$ sending $\mathbb{D}$ onto
$\Omega_\gamma$. -/
noncomputable def toShiftedDiskFromOrigin (γ : ℝ) (ζ : ℂ) : ℂ :=
  ((1 + γ : ℝ) : ℂ) * ζ / (1 + (γ : ℂ) * ζ)

/-- Function-level formula for `toShiftedDiskFromOrigin`. -/
theorem toShiftedDiskFromOrigin_def (γ : ℝ) :
    toShiftedDiskFromOrigin γ =
      fun ζ : ℂ ↦ ((1 + γ : ℝ) : ℂ) * ζ / (1 + (γ : ℂ) * ζ) := rfl

/-- Pointwise evaluation of `toShiftedDiskFromOrigin`. -/
@[simp, grind =]
theorem toShiftedDiskFromOrigin_apply (γ : ℝ) (ζ : ℂ) :
    toShiftedDiskFromOrigin γ ζ = ((1 + γ : ℝ) : ℂ) * ζ / (1 + (γ : ℂ) * ζ) := rfl

/-- Inverse origin-preserving conformal Möbius map
$\Theta_\gamma^{-1}(z) = z / ((1 + \gamma) - \gamma z)$ sending $\Omega_\gamma$ onto
$\mathbb{D}$. -/
noncomputable def fromShiftedDiskAtOrigin (γ : ℝ) (z : ℂ) : ℂ :=
  z / (((1 + γ : ℝ) : ℂ) - (γ : ℂ) * z)

/-- Function-level formula for `fromShiftedDiskAtOrigin`. -/
theorem fromShiftedDiskAtOrigin_def (γ : ℝ) :
    fromShiftedDiskAtOrigin γ =
      fun z : ℂ ↦ z / (((1 + γ : ℝ) : ℂ) - (γ : ℂ) * z) := rfl

/-- Pointwise evaluation of `fromShiftedDiskAtOrigin`. -/
@[simp, grind =]
theorem fromShiftedDiskAtOrigin_apply (γ : ℝ) (z : ℂ) :
    fromShiftedDiskAtOrigin γ z = z / (((1 + γ : ℝ) : ℂ) - (γ : ℂ) * z) := rfl

private lemma one_add_ofReal_mul_ne_zero_unitDisk {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {ζ : ℂ}
    (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) : 1 + (γ : ℂ) * ζ ≠ 0 := by
  intro h0
  have hlt : ‖-((γ : ℂ) * ζ)‖ < 1 := by
    rw [norm_neg, norm_mul, Complex.norm_of_nonneg hγ.1]
    exact (mul_le_of_le_one_left (norm_nonneg ζ) hγ.2.le).trans_lt (mem_ball_zero_iff.mp hζ)
  rw [← eq_neg_of_add_eq_zero_left h0, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma one_add_sub_mul_ne_zero_shiftedDisk {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ shiftedDisk γ) : ((1 + γ : ℝ) : ℂ) - (γ : ℂ) * z ≠ 0 := by
  intro h0
  have hξ : toUnitDisk γ z ∈ Metric.ball (0 : ℂ) 1 := mapsTo_toUnitDisk_unitDisk hγ.2 hz
  have hlt : ‖(γ : ℂ) * toUnitDisk γ z‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg hγ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hγ.2.le).trans_lt (mem_ball_zero_iff.mp hξ)
  have hprod : (1 : ℂ) - (γ : ℂ) * toUnitDisk γ z =
      (1 - (γ : ℂ)) * (((1 + γ : ℝ) : ℂ) - (γ : ℂ) * z) := by
    rw [toUnitDisk_apply]; push_cast; ring
  rw [h0, mul_zero] at hprod
  rw [← sub_eq_zero.mp hprod, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Algebraic factorization `toUnitDisk γ (toShiftedDiskFromOrigin γ ζ) =
Complex.diskMoebiusAdd γ ζ` whenever $1 + \gamma \zeta \ne 0$. -/
theorem toUnitDisk_toShiftedDiskFromOrigin_of_ne_zero {γ : ℝ} {ζ : ℂ}
    (hden : 1 + (γ : ℂ) * ζ ≠ 0) :
    toUnitDisk γ (toShiftedDiskFromOrigin γ ζ) = Complex.diskMoebiusAdd γ ζ := by
  rw [toUnitDisk_apply, toShiftedDiskFromOrigin_apply, Complex.diskMoebiusAdd_apply]
  push_cast; field_simp [hden]; ring

/-- Factorization `toUnitDisk γ (toShiftedDiskFromOrigin γ ζ) = Complex.diskMoebiusAdd γ ζ` on
`Metric.ball (0 : ℂ) 1` for $\gamma \in [0, 1)$. -/
theorem toUnitDisk_toShiftedDiskFromOrigin {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {ζ : ℂ}
    (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    toUnitDisk γ (toShiftedDiskFromOrigin γ ζ) = Complex.diskMoebiusAdd γ ζ :=
  toUnitDisk_toShiftedDiskFromOrigin_of_ne_zero (one_add_ofReal_mul_ne_zero_unitDisk hγ hζ)

private lemma fromShiftedDiskAtOrigin_eq_diskMoebiusAdd_comp_toUnitDisk {γ : ℝ} (hγ : γ ≠ 1)
    (z : ℂ) :
    fromShiftedDiskAtOrigin γ z = Complex.diskMoebiusAdd (-γ) (toUnitDisk γ z) := by
  have h1 : (1 : ℂ) - (γ : ℂ) ≠ 0 := one_sub_ofReal_ne_zero hγ
  rw [Complex.diskMoebiusAdd_apply, toUnitDisk_apply, fromShiftedDiskAtOrigin_apply,
    show ((-γ : ℝ) : ℂ) + ((γ : ℂ) + (1 - (γ : ℂ)) * z) = (1 - (γ : ℂ)) * z by push_cast; ring,
    show 1 + ((-γ : ℝ) : ℂ) * ((γ : ℂ) + (1 - (γ : ℂ)) * z) =
      (1 - (γ : ℂ)) * (((1 + γ : ℝ) : ℂ) - (γ : ℂ) * z) by push_cast; ring,
    mul_div_mul_left _ _ h1]

/-- For $\gamma \in [0, 1)$, `toShiftedDiskFromOrigin γ` maps `Metric.ball (0 : ℂ) 1` into
`shiftedDisk γ`. -/
theorem mapsTo_toShiftedDiskFromOrigin {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    Set.MapsTo (toShiftedDiskFromOrigin γ) (Metric.ball (0 : ℂ) 1) (shiftedDisk γ) := fun ζ hζ ↦ by
  rw [mem_shiftedDisk_iff_mem_unitDisk hγ.2, toUnitDisk_toShiftedDiskFromOrigin hγ hζ]
  exact Complex.mapsTo_ball_diskMoebiusAdd ⟨by linarith [hγ.1], hγ.2⟩ hζ

/-- For $\gamma \in [0, 1)$, `toShiftedDiskFromOrigin γ` is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_toShiftedDiskFromOrigin {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    DifferentiableOn ℂ (toShiftedDiskFromOrigin γ) (Metric.ball (0 : ℂ) 1) := by
  rw [toShiftedDiskFromOrigin_def]
  exact (differentiableOn_id.const_mul ((1 + γ : ℝ) : ℂ)).div
    ((differentiableOn_const (1 : ℂ)).add (differentiableOn_id.const_mul (γ : ℂ)))
    fun _ hζ ↦ one_add_ofReal_mul_ne_zero_unitDisk hγ hζ

/-- For $\gamma \in [0, 1)$, `fromShiftedDiskAtOrigin γ` maps `shiftedDisk γ` into
`Metric.ball (0 : ℂ) 1`. -/
theorem mapsTo_fromShiftedDiskAtOrigin {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    Set.MapsTo (fromShiftedDiskAtOrigin γ) (shiftedDisk γ) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
  rw [fromShiftedDiskAtOrigin_eq_diskMoebiusAdd_comp_toUnitDisk hγ.2.ne]
  exact Complex.mapsTo_ball_diskMoebiusAdd ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
    (mapsTo_toUnitDisk_unitDisk hγ.2 hz)

/-- For $\gamma \in [0, 1)$, `fromShiftedDiskAtOrigin γ` is complex differentiable on
`shiftedDisk γ`. -/
theorem differentiableOn_fromShiftedDiskAtOrigin {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    DifferentiableOn ℂ (fromShiftedDiskAtOrigin γ) (shiftedDisk γ) := by
  rw [fromShiftedDiskAtOrigin_def]
  exact differentiableOn_id.div
    ((differentiableOn_const ((1 + γ : ℝ) : ℂ)).sub (differentiableOn_id.const_mul (γ : ℂ)))
    fun _ hz ↦ one_add_sub_mul_ne_zero_shiftedDisk hγ hz

/-- Left-inverse identity `fromShiftedDiskAtOrigin γ (toShiftedDiskFromOrigin γ ζ) = ζ` on
`Metric.ball (0 : ℂ) 1` for $\gamma \in [0, 1)$. -/
theorem leftInvOn_fromShiftedDiskAtOrigin {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    Set.LeftInvOn (fromShiftedDiskAtOrigin γ) (toShiftedDiskFromOrigin γ)
      (Metric.ball (0 : ℂ) 1) := fun ζ hζ ↦ by
  have hden : 1 + (γ : ℂ) * ζ ≠ 0 := one_add_ofReal_mul_ne_zero_unitDisk hγ hζ
  have h1pg : ((1 + γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hγ.1])
  have hden2 : ((1 + γ : ℝ) : ℂ) - (γ : ℂ) * (((1 + γ : ℝ) : ℂ) * ζ / (1 + (γ : ℂ) * ζ)) =
      ((1 + γ : ℝ) : ℂ) / (1 + (γ : ℂ) * ζ) := by field_simp [hden]; ring
  rw [fromShiftedDiskAtOrigin_apply, toShiftedDiskFromOrigin_apply, hden2,
    div_div_div_cancel_right₀ hden, mul_div_cancel_left₀ ζ h1pg]

/-- Right-inverse identity `toShiftedDiskFromOrigin γ (fromShiftedDiskAtOrigin γ z) = z` on
`shiftedDisk γ` for $\gamma \in [0, 1)$. -/
theorem rightInvOn_fromShiftedDiskAtOrigin {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    Set.RightInvOn (fromShiftedDiskAtOrigin γ) (toShiftedDiskFromOrigin γ) (shiftedDisk γ) :=
  fun z hz ↦ by
    have hden : ((1 + γ : ℝ) : ℂ) - (γ : ℂ) * z ≠ 0 := one_add_sub_mul_ne_zero_shiftedDisk hγ hz
    have h1pg : ((1 + γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hγ.1])
    have hden2 : 1 + (γ : ℂ) * (z / (((1 + γ : ℝ) : ℂ) - (γ : ℂ) * z)) =
        ((1 + γ : ℝ) : ℂ) / (((1 + γ : ℝ) : ℂ) - (γ : ℂ) * z) := by field_simp [hden]; ring
    rw [toShiftedDiskFromOrigin_apply, fromShiftedDiskAtOrigin_apply, hden2, mul_div_assoc',
      div_div_div_cancel_right₀ hden, mul_div_cancel_left₀ z h1pg]

/-- Injectivity of `fromShiftedDiskAtOrigin γ` on `shiftedDisk γ` for $\gamma \in [0, 1)$. -/
theorem injOn_fromShiftedDiskAtOrigin {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    Set.InjOn (fromShiftedDiskAtOrigin γ) (shiftedDisk γ) :=
  Set.LeftInvOn.injOn (rightInvOn_fromShiftedDiskAtOrigin hγ)

/-- Pullback of `IsBoundedAnalyticOn (shiftedDisk γ) f` along `toShiftedDiskFromOrigin γ` to
`Complex.IsBoundedByOneOnDisc` ($\gamma \in [0, 1)$). -/
theorem isBoundedByOneOnDisc_comp_toShiftedDiskFromOrigin {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisk γ) f) :
    Complex.IsBoundedByOneOnDisc (f ∘ toShiftedDiskFromOrigin γ) :=
  isBoundedAnalyticOn_unitDisk_iff_isBoundedByOneOnDisc.mp
    ⟨hf.differentiableOn.comp (differentiableOn_toShiftedDiskFromOrigin hγ)
      (mapsTo_toShiftedDiskFromOrigin hγ),
      fun _ hζ ↦ hf.norm_le_one (mapsTo_toShiftedDiskFromOrigin hγ hζ)⟩

/-- Exact evaluation $\rho_\gamma / (1 + \gamma - \gamma \rho_\gamma) = 1 / 3$ at the
Fournier–Ruscheweyh radius $\rho_\gamma = (1 + \gamma) / (3 + \gamma)$ ($\gamma \in [0, 1)$). -/
theorem shiftedDiskUnitBohrRadius_div_one_add_sub_mul {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    shiftedDiskUnitBohrRadius γ / (1 + γ - γ * shiftedDiskUnitBohrRadius γ) = 1 / 3 := by
  have h1pg : 1 + γ ≠ 0 := by linarith [hγ.1]
  have h3pg : 3 + γ ≠ 0 := by linarith [hγ.1]
  rw [shiftedDiskUnitBohrRadius_def]; field_simp [h1pg, h3pg]; ring

/-- For $\gamma \in [0, 1)$ and $\rho \le \rho_\gamma = (1 + \gamma) / (3 + \gamma)$, the
subordinated radius satisfies $\rho / (1 + \gamma - \gamma \rho) \le 1 / 3$. -/
theorem div_one_add_sub_mul_le_one_third {γ ρ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (hρ : ρ ≤ shiftedDiskUnitBohrRadius γ) :
    ρ / (1 + γ - γ * ρ) ≤ 1 / 3 := by
  have h3pg : 0 < 3 + γ := by linarith [hγ.1]
  have hρ_lt : ρ < 1 / 2 := hρ.trans_lt (shiftedDiskUnitBohrRadius_lt_half hγ)
  have hden : 0 < 1 + γ - γ * ρ := by nlinarith [hγ.1, hγ.2, hρ_lt]
  rw [shiftedDiskUnitBohrRadius_def, le_div_iff₀ h3pg] at hρ
  rw [div_le_div_iff₀ hden (by positivity)]; linarith

private lemma mapsTo_fromShiftedDiskAtOrigin_ball {γ r : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (hr1 : r < 1) :
    Set.MapsTo (fromShiftedDiskAtOrigin γ) (Metric.ball (0 : ℂ) r)
      (Metric.ball (0 : ℂ) (r / (1 + γ - γ * r))) := fun z hz ↦ by
  have hz_lt : ‖z‖ < r := mem_ball_zero_iff.mp hz
  have hr_pos : 0 < r := (norm_nonneg z).trans_lt hz_lt
  have hden_r : 0 < 1 + γ - γ * r := by nlinarith [hγ.1, hγ.2, hr1]
  have hden_z : 1 + γ - γ * r ≤ ‖((1 + γ : ℝ) : ℂ) - (γ : ℂ) * z‖ := by
    have htri := norm_sub_norm_le ((1 + γ : ℝ) : ℂ) ((γ : ℂ) * z)
    rw [Complex.norm_of_nonneg (by linarith [hγ.1]), norm_mul, Complex.norm_of_nonneg hγ.1] at htri
    nlinarith [hγ.1, hz_lt]
  rw [mem_ball_zero_iff, fromShiftedDiskAtOrigin_apply, norm_div]
  exact (div_lt_div_of_pos_right hz_lt (hden_r.trans_le hden_z)).trans_le
    (div_le_div_of_nonneg_left hr_pos.le hden_r hden_z)

/-- For $\gamma \in [0, 1)$ and $0 \le \rho \le \rho_\gamma$, `fromShiftedDiskAtOrigin γ` maps
`Metric.ball (0 : ℂ) (ρ * (1 - γ))` into `Metric.ball (0 : ℂ) (1 / 3)`. -/
theorem mapsTo_fromShiftedDiskAtOrigin_subdisk_one_third {γ ρ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ shiftedDiskUnitBohrRadius γ) :
    Set.MapsTo (fromShiftedDiskAtOrigin γ) (Metric.ball (0 : ℂ) (ρ * (1 - γ)))
      (Metric.ball (0 : ℂ) (1 / 3)) := by
  have hr_le_ρ : ρ * (1 - γ) ≤ ρ := mul_le_of_le_one_right hρ0 (by linarith [hγ.1])
  have hr1 : ρ * (1 - γ) < 1 := by linarith [hρ.trans_lt (shiftedDiskUnitBohrRadius_lt_half hγ)]
  exact (mapsTo_fromShiftedDiskAtOrigin_ball hγ hr1).mono_right
    (Metric.ball_subset_ball (div_one_add_sub_mul_le_one_third hγ (hr_le_ρ.trans hρ)))

/-- Subdisk area transfer up to the Fournier–Ruscheweyh radius: for $\gamma \in [0, 1)$,
$f \in \mathcal{B}(\Omega_\gamma)$, and $0 \le \rho \le \rho_\gamma = (1 + \gamma) / (3 + \gamma)$,
`Complex.discSubdiskArea f (ρ * (1 - γ)) ≤ Complex.discSubdiskArea
(f ∘ toShiftedDiskFromOrigin γ) (1 / 3)`. -/
theorem discSubdiskArea_mul_one_sub_le_comp_toShiftedDiskFromOrigin_one_third {γ ρ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ shiftedDiskUnitBohrRadius γ) :
    Complex.discSubdiskArea f (ρ * (1 - γ)) ≤
      Complex.discSubdiskArea (f ∘ toShiftedDiskFromOrigin γ) (1 / 3) := by
  set r : ℝ := ρ * (1 - γ)
  let F : ℂ → ℂ := f ∘ toShiftedDiskFromOrigin γ
  let ψ : ℂ → ℂ := fromShiftedDiskAtOrigin γ
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) :=
    (isBoundedByOneOnDisc_comp_toShiftedDiskFromOrigin hγ hf).differentiableOn
  have hr1 : r < 1 := by
    have hr_le_ρ : r ≤ ρ := mul_le_of_le_one_right hρ0 (by linarith [hγ.1])
    linarith [hρ.trans_lt (shiftedDiskUnitBohrRadius_lt_half hγ)]
  have hs_sub : Metric.ball (0 : ℂ) r ⊆ shiftedDisk γ :=
    (Metric.ball_subset_ball hr1.le).trans (unitDisk_subset_shiftedDisk hγ)
  have hψ_at : ∀ z ∈ Metric.ball (0 : ℂ) r, DifferentiableAt ℂ ψ z := fun z hz ↦
    (differentiableOn_fromShiftedDiskAtOrigin hγ).differentiableAt
      ((isOpen_shiftedDisk γ).mem_nhds (hs_sub hz))
  have heq_on : Set.EqOn f (F ∘ ψ) (shiftedDisk γ) := fun w hw ↦ by
    change f w = f (toShiftedDiskFromOrigin γ (fromShiftedDiskAtOrigin γ w))
    rw [rightInvOn_fromShiftedDiskAtOrigin hγ hw]
  have hcov : Complex.discSubdiskArea f r = ∫ ζ in ψ '' Metric.ball (0 : ℂ) r, ‖deriv F ζ‖ ^ 2 := by
    rw [Complex.discSubdiskArea_def,
      TauCeti.integral_image_eq_integral_norm_deriv_sq_smul hψ_at isOpen_ball.measurableSet
        ((injOn_fromShiftedDiskAtOrigin hγ).mono hs_sub) (fun ζ ↦ ‖deriv F ζ‖ ^ 2)]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
    have hz_sh : z ∈ shiftedDisk γ := hs_sub hz
    have hderiv_eq : deriv f z = deriv (F ∘ ψ) z :=
      (eventuallyEq_of_mem ((isOpen_shiftedDisk γ).mem_nhds hz_sh) heq_on).deriv_eq
    have hF_at : DifferentiableAt ℂ F (ψ z) :=
      hF_diff.differentiableAt (isOpen_ball.mem_nhds (mapsTo_fromShiftedDiskAtOrigin hγ hz_sh))
    rw [hderiv_eq, deriv_comp z hF_at (hψ_at z hz), smul_eq_mul, norm_mul, mul_pow, mul_comm]
  rw [hcov, Complex.discSubdiskArea_def]
  exact setIntegral_mono_set (Complex.integrableOn_norm_deriv_sq_ball hF_diff (by norm_num))
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall (mapsTo_fromShiftedDiskAtOrigin_subdisk_one_third hγ hρ0 hρ).image_subset)

private noncomputable def subordinationPowerCoeff (γ : ℝ) : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | j + 1, n =>
    if n < j + 1 then 0
    else (1 / (1 + γ)) ^ (j + 1) * ((n - 1).choose j : ℝ) * (γ / (1 + γ)) ^ (n - (j + 1))

private lemma subordinationPowerCoeff_nonneg {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (m n : ℕ) :
    0 ≤ subordinationPowerCoeff γ m n := by
  have h1pg : 0 < 1 + γ := by linarith [hγ.1]
  have hq0 : 0 ≤ γ / (1 + γ) := div_nonneg hγ.1 h1pg.le
  rcases m with _ | j <;> dsimp only [subordinationPowerCoeff] <;> split_ifs <;> positivity

private lemma subordinationPowerCoeff_eq_zero_of_lt (γ : ℝ) {m n : ℕ} (hnm : n < m) :
    subordinationPowerCoeff γ m n = 0 := by
  rcases m with _ | j
  · exact absurd hnm (Nat.not_lt_zero n)
  · simp [subordinationPowerCoeff, hnm]

private lemma hasSum_subordinationPowerCoeff_complex {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (m : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (subordinationPowerCoeff γ m n : ℂ) * z ^ n)
      (fromShiftedDiskAtOrigin γ z ^ m) := by
  have h1pg : 0 < 1 + γ := by linarith [hγ.1]
  have h1pg_c : (1 : ℂ) + (γ : ℂ) ≠ 0 := by
    have hr : (1 : ℝ) + γ ≠ 0 := h1pg.ne'
    exact_mod_cast hr
  set q : ℝ := γ / (1 + γ) with hq
  have hq0 : 0 ≤ q := div_nonneg hγ.1 h1pg.le
  have hq1 : q < 1 := (div_lt_one h1pg).mpr (by linarith)
  rcases m with _ | j
  · simp only [subordinationPowerCoeff, pow_zero]
    exact (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n ↦ by rcases n with _ | n <;> simp
  · have hqz : ‖(q : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_of_nonneg hq0]
      exact (mul_le_of_le_one_right hq0 (mem_ball_zero_iff.mp hz).le).trans_lt hq1
    have hden_q : 1 - (q : ℂ) * z ≠ 0 := fun h0 ↦ by simp [← sub_eq_zero.mp h0] at hqz
    have hψ_eq : fromShiftedDiskAtOrigin γ z =
        (((1 / (1 + γ) : ℝ) : ℂ) * z) * (1 / (1 - (q : ℂ) * z)) := by
      have hden_z : ((1 + γ : ℝ) : ℂ) - (γ : ℂ) * z =
          ((1 + γ : ℝ) : ℂ) * (1 - (q : ℂ) * z) := by
        rw [hq]; push_cast; field_simp [h1pg_c]
      rw [fromShiftedDiskAtOrigin_apply, hden_z]; push_cast; field_simp [h1pg_c, hden_q]
    have hgeom := (hasSum_choose_mul_geometric_of_norm_lt_one j hqz).mul_left
      ((((1 / (1 + γ) : ℝ) : ℂ) * z) ^ (j + 1))
    rw [show (((1 / (1 + γ) : ℝ) : ℂ) * z) ^ (j + 1) * (1 / (1 - (q : ℂ) * z) ^ (j + 1)) =
      fromShiftedDiskAtOrigin γ z ^ (j + 1) by rw [hψ_eq, mul_pow (_ * z), one_div_pow]] at hgeom
    have hshift : HasSum
        (fun d : ℕ ↦
          (subordinationPowerCoeff γ (j + 1) (d + (j + 1)) : ℂ) * z ^ (d + (j + 1)))
        (fromShiftedDiskAtOrigin γ z ^ (j + 1)) := by
      refine hgeom.congr_fun fun d ↦ ?_
      have hnot_lt : ¬ (d + (j + 1) < j + 1) := by omega
      dsimp only [subordinationPowerCoeff]
      rw [ite_eq_right (fun h ↦ absurd h hnot_lt), show d + (j + 1) - 1 = d + j by omega,
        show d + (j + 1) - (j + 1) = d by omega, ← hq]
      push_cast; rw [mul_pow, mul_pow, pow_add]; ring
    have hinit : ∑ i ∈ Finset.range (j + 1),
        (subordinationPowerCoeff γ (j + 1) i : ℂ) * z ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [subordinationPowerCoeff_eq_zero_of_lt γ (Finset.mem_range.mp hi)]; simp
    rw [← hasSum_nat_add_iff' (j + 1), hinit, sub_zero]
    exact hshift

private lemma hasSum_subordinationPowerCoeff_real {γ ρ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (m : ℕ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun n : ℕ ↦ subordinationPowerCoeff γ m n * ρ ^ n)
      ((ρ / (1 + γ - γ * ρ)) ^ m) := by
  have hρ_mem : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hρ0]; exact hρ1
  have hc := hasSum_subordinationPowerCoeff_complex hγ m hρ_mem
  rw [show fromShiftedDiskAtOrigin γ (ρ : ℂ) ^ m = (((ρ / (1 + γ - γ * ρ)) ^ m : ℝ) : ℂ) by
    rw [fromShiftedDiskAtOrigin_apply]; push_cast; rfl] at hc
  simpa only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.reCLM_apply,
    Complex.ofReal_re] using Complex.reCLM.hasSum hc

/-- Subordination inequality for origin-centered Bohr majorants on `shiftedDisk γ`: for
$\gamma \in [0, 1)$, $f$ complex differentiable on `shiftedDisk γ`, and $0 \le \rho < 1$,
`Complex.bohrMajorant f ρ ≤ Complex.bohrMajorant (f ∘ toShiftedDiskFromOrigin γ)
(ρ / (1 + γ - γ * ρ))`. -/
theorem bohrMajorant_le_bohrMajorant_comp_toShiftedDiskFromOrigin {γ ρ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (shiftedDisk γ))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Complex.bohrMajorant f ρ ≤
      Complex.bohrMajorant (f ∘ toShiftedDiskFromOrigin γ) (ρ / (1 + γ - γ * ρ)) := by
  let F : ℂ → ℂ := f ∘ toShiftedDiskFromOrigin γ
  let ψ : ℂ → ℂ := fromShiftedDiskAtOrigin γ
  let c : ℕ → ℂ := Complex.taylorCoeffAtZero F
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) :=
    hf.comp (differentiableOn_toShiftedDiskFromOrigin hγ) (mapsTo_toShiftedDiskFromOrigin hγ)
  have hf_unit : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
    hf.mono (unitDisk_subset_shiftedDisk hγ)
  have hcoeff_eq : ∀ n : ℕ, Complex.taylorCoeffAtZero f n =
      ∑ m ∈ Finset.range (n + 1), c m * (subordinationPowerCoeff γ m n : ℂ) := fun n ↦ by
    let R : ℂ → ℂ := fun ζ ↦ ∑' k : ℕ, c (k + (n + 1)) * ζ ^ k
    have hR_sum : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun k : ℕ ↦ c (k + (n + 1)) * ζ ^ k) (R ζ) := fun ζ hζ ↦ by
      have htail : Summable fun k : ℕ ↦ c (k + (n + 1)) * ζ ^ (k + (n + 1)) :=
        (summable_nat_add_iff (n + 1)).mpr
          (Complex.hasSum_taylorCoeffAtZero_mul_pow hF_diff hζ).summable
      by_cases hζ0 : ζ = 0
      · subst hζ0
        exact ((hasSum_ite_eq 0 (c (n + 1))).summable.congr fun k ↦ by cases k <;> simp).hasSum
      · exact ((htail.mul_right (ζ ^ (n + 1))⁻¹).congr fun k ↦ by
          rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero (n + 1) hζ0),
            mul_one]).hasSum
    have hR_diff : DifferentiableOn ℂ R (Metric.ball (0 : ℂ) 1) :=
      (differentiableOn_and_taylorCoeffAtZero_eq_of_hasSum_unitDisk hR_sum).1
    have hF_decomp : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        F ζ = (∑ m ∈ Finset.range (n + 1), c m * ζ ^ m) + ζ ^ (n + 1) * R ζ := fun ζ hζ ↦ by
      have h1 := (hasSum_nat_add_iff' (n + 1)).mpr
        (Complex.hasSum_taylorCoeffAtZero_mul_pow hF_diff hζ)
      have h2 : HasSum (fun k : ℕ ↦ c (k + (n + 1)) * ζ ^ (k + (n + 1))) (ζ ^ (n + 1) * R ζ) :=
        ((hR_sum ζ hζ).mul_left (ζ ^ (n + 1))).congr_fun fun k ↦ by rw [pow_add]; ring
      exact eq_add_of_sub_eq' (h1.unique h2)
    let H : ℂ → ℂ := fun z ↦ (((1 + γ : ℝ) : ℂ) - (γ : ℂ) * z)⁻¹
    have hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1) :=
      ((differentiableOn_const ((1 + γ : ℝ) : ℂ)).sub
        (differentiableOn_id.const_mul (γ : ℂ))).inv fun _ hz ↦
          one_add_sub_mul_ne_zero_shiftedDisk hγ (unitDisk_subset_shiftedDisk hγ hz)
    let G : ℂ → ℂ := fun z ↦ H z ^ (n + 1) * R (ψ z)
    have hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) :=
      (hH_diff.pow (n + 1)).mul <| hR_diff.comp
        ((differentiableOn_fromShiftedDiskAtOrigin hγ).mono (unitDisk_subset_shiftedDisk hγ))
        ((mapsTo_fromShiftedDiskAtOrigin hγ).mono_left (unitDisk_subset_shiftedDisk hγ))
    have hf_hasSum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum
          (fun j : ℕ ↦
            ((∑ m ∈ Finset.range (n + 1), c m * (subordinationPowerCoeff γ m j : ℂ)) +
              if j < n + 1 then 0 else Complex.taylorCoeffAtZero G (j - (n + 1))) * z ^ j)
          (f z) := fun z hz ↦ by
      have hz_sh : z ∈ shiftedDisk γ := unitDisk_subset_shiftedDisk hγ hz
      have hψz : ψ z ∈ Metric.ball (0 : ℂ) 1 := mapsTo_fromShiftedDiskAtOrigin hγ hz_sh
      have hpoly : HasSum
          (fun j : ℕ ↦
            (∑ m ∈ Finset.range (n + 1), c m * (subordinationPowerCoeff γ m j : ℂ)) * z ^ j)
          (∑ m ∈ Finset.range (n + 1), c m * ψ z ^ m) :=
        (hasSum_sum fun m _ ↦ ((hasSum_subordinationPowerCoeff_complex hγ m hz).mul_left
          (c m))).congr_fun fun j ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hrem : HasSum
          (fun j : ℕ ↦
            (if j < n + 1 then 0 else Complex.taylorCoeffAtZero G (j - (n + 1))) * z ^ j)
          (z ^ (n + 1) * G z) := by
        have hG_mul : HasSum
            (fun k : ℕ ↦
              (if k + (n + 1) < n + 1 then 0
                else Complex.taylorCoeffAtZero G (k + (n + 1) - (n + 1))) * z ^ (k + (n + 1)))
            (z ^ (n + 1) * G z) :=
          ((Complex.hasSum_taylorCoeffAtZero_mul_pow hG_diff hz).mul_left
            (z ^ (n + 1))).congr_fun fun k ↦ by
              have hnot : ¬ (k + (n + 1) < n + 1) := by omega
              rw [ite_eq_right (fun h ↦ absurd h hnot), Nat.add_sub_cancel, pow_add]; ring
        have hinit : ∑ i ∈ Finset.range (n + 1),
            (if i < n + 1 then (0 : ℂ) else Complex.taylorCoeffAtZero G (i - (n + 1))) * z ^ i =
            0 := Finset.sum_eq_zero fun i hi ↦ by simp [Finset.mem_range.mp hi]
        rw [← hasSum_nat_add_iff' (n + 1), hinit, sub_zero]
        exact hG_mul
      have hf_eq : f z = (∑ m ∈ Finset.range (n + 1), c m * ψ z ^ m) + z ^ (n + 1) * G z := by
        have h1 : f z = F (ψ z) := by
          change f z = f (toShiftedDiskFromOrigin γ (fromShiftedDiskAtOrigin γ z))
          rw [rightInvOn_fromShiftedDiskAtOrigin hγ hz_sh]
        have h2 : ψ z ^ (n + 1) * R (ψ z) = z ^ (n + 1) * G z := by
          change (z / (((1 + γ : ℝ) : ℂ) - (γ : ℂ) * z)) ^ (n + 1) * R (ψ z) =
            z ^ (n + 1) * ((((1 + γ : ℝ) : ℂ) - (γ : ℂ) * z)⁻¹ ^ (n + 1) * R (ψ z))
          rw [div_eq_mul_inv, mul_pow]; ring
        rw [h1, hF_decomp (ψ z) hψz, h2]
      rw [hf_eq]
      exact (hpoly.add hrem).congr_fun fun j ↦ by ring
    simpa using (differentiableOn_and_taylorCoeffAtZero_eq_of_hasSum_unitDisk hf_hasSum).2 n
  have hnorm_le : ∀ n : ℕ, ‖Complex.taylorCoeffAtZero f n‖ ≤
      ∑ m ∈ Finset.range (n + 1), ‖c m‖ * subordinationPowerCoeff γ m n := fun n ↦ by
    rw [hcoeff_eq n]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [norm_mul, Complex.norm_of_nonneg (subordinationPowerCoeff_nonneg hγ m n)]
  set r' : ℝ := ρ / (1 + γ - γ * ρ)
  have hden_ρ : 0 < 1 + γ - γ * ρ := by nlinarith [hγ.1, hγ.2, hρ1]
  have hr'0 : 0 ≤ r' := div_nonneg hρ0 hden_ρ.le
  have hr'1 : r' < 1 := (div_lt_one hden_ρ).mpr (by nlinarith [hγ.1, hρ1])
  have hsum_F : Summable fun m : ℕ ↦ ‖c m‖ * r' ^ m :=
    Complex.summable_norm_taylorCoeffAtZero_mul_pow hF_diff (by rwa [abs_of_nonneg hr'0])
  have hsum_f : Summable fun n : ℕ ↦ ‖Complex.taylorCoeffAtZero f n‖ * ρ ^ n :=
    Complex.summable_norm_taylorCoeffAtZero_mul_pow hf_unit (by rwa [abs_of_nonneg hρ0])
  have hpartial : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖Complex.taylorCoeffAtZero f n‖ * ρ ^ n ≤
      Complex.bohrMajorant F r' := fun N ↦ by
    have hstep1 : ∑ n ∈ Finset.range N, ‖Complex.taylorCoeffAtZero f n‖ * ρ ^ n ≤
        ∑ n ∈ Finset.range N,
          (∑ m ∈ Finset.range N, ‖c m‖ * subordinationPowerCoeff γ m n) * ρ ^ n := by
      refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0 n)
      refine (hnorm_le n).trans_eq <| Finset.sum_subset (Finset.range_mono (Finset.mem_range.mp hn))
        fun m _ hm_not ↦ ?_
      rw [subordinationPowerCoeff_eq_zero_of_lt γ (by rw [Finset.mem_range] at hm_not; omega),
        mul_zero]
    have hswap : (∑ n ∈ Finset.range N,
          (∑ m ∈ Finset.range N, ‖c m‖ * subordinationPowerCoeff γ m n) * ρ ^ n) =
        ∑ m ∈ Finset.range N,
          ‖c m‖ * ∑ n ∈ Finset.range N, subordinationPowerCoeff γ m n * ρ ^ n := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
    have hstep2 : (∑ m ∈ Finset.range N,
          ‖c m‖ * ∑ n ∈ Finset.range N, subordinationPowerCoeff γ m n * ρ ^ n) ≤
        ∑ m ∈ Finset.range N, ‖c m‖ * r' ^ m := by
      refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hm_sum := hasSum_subordinationPowerCoeff_real hγ m hρ0 hρ1
      exact (hm_sum.summable.sum_le_tsum (Finset.range N) fun k _ ↦
        mul_nonneg (subordinationPowerCoeff_nonneg hγ m k) (pow_nonneg hρ0 k)).trans_eq
        hm_sum.tsum_eq
    exact (hstep1.trans_eq hswap).trans <| hstep2.trans <|
      (hsum_F.sum_le_tsum (Finset.range N) fun m _ ↦
        mul_nonneg (norm_nonneg _) (pow_nonneg hr'0 m)).trans_eq
        (Complex.bohrMajorant_def F r').symm
  rw [Complex.bohrMajorant_def]
  exact le_of_tendsto hsum_f.hasSum.tendsto_sum_nat (Eventually.of_forall hpartial)

/-- Majorant subordination up to the Fournier–Ruscheweyh radius $\rho_\gamma$: for
$\gamma \in [0, 1)$, $f$ complex differentiable on `shiftedDisk γ`, and
$0 \le \rho \le \rho_\gamma = (1 + \gamma) / (3 + \gamma)$,
`Complex.bohrMajorant f ρ ≤ Complex.bohrMajorant (f ∘ toShiftedDiskFromOrigin γ) (1 / 3)`. -/
theorem bohrMajorant_le_comp_toShiftedDiskFromOrigin_one_third {γ ρ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (shiftedDisk γ))
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ shiftedDiskUnitBohrRadius γ) :
    Complex.bohrMajorant f ρ ≤
      Complex.bohrMajorant (f ∘ toShiftedDiskFromOrigin γ) (1 / 3) := by
  have hρ1 : ρ < 1 := by linarith [hρ.trans_lt (shiftedDiskUnitBohrRadius_lt_half hγ)]
  have hden : 0 < 1 + γ - γ * ρ := by nlinarith [hγ.1, hγ.2, hρ1]
  have hF_diff : DifferentiableOn ℂ (f ∘ toShiftedDiskFromOrigin γ) (Metric.ball (0 : ℂ) 1) :=
    hf.comp (differentiableOn_toShiftedDiskFromOrigin hγ) (mapsTo_toShiftedDiskFromOrigin hγ)
  exact (bohrMajorant_le_bohrMajorant_comp_toShiftedDiskFromOrigin hγ hf hρ0 hρ1).trans
    (Complex.bohrMajorant_mono hF_diff (div_nonneg hρ0 hden.le)
      (div_one_add_sub_mul_le_one_third hγ hρ) (by norm_num))

end OriginCoefficientAndSubordination

/-! ### 3. Subordinated Derivative Quadratic Coefficient Inequalities -/

section SubordinatedDerivativeQuadratic

private lemma discSubdiskArea_le_mul_sq_of_norm_deriv_le {h g : ℂ → ℂ} {k ρ : ℝ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) (hk : 0 ≤ k)
    (hdil : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖deriv h z‖) (hρ1 : ρ < 1) :
    Complex.discSubdiskArea g ρ ≤ k ^ 2 * Complex.discSubdiskArea h ρ := by
  rw [Complex.discSubdiskArea_def, Complex.discSubdiskArea_def, ← integral_const_mul]
  refine setIntegral_mono_on (Complex.integrableOn_norm_deriv_sq_ball hg hρ1)
    ((Complex.integrableOn_norm_deriv_sq_ball hh hρ1).const_mul (k ^ 2))
    isOpen_ball.measurableSet fun z hz ↦ ?_
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hρ1.le hz
  calc
    ‖deriv g z‖ ^ 2 = ‖deriv g z‖ * ‖deriv g z‖ := sq _
    _ ≤ (k * ‖deriv h z‖) * (k * ‖deriv h z‖) :=
      mul_le_mul (hdil z hz1) (hdil z hz1) (norm_nonneg _) (mul_nonneg hk (norm_nonneg _))
    _ = k ^ 2 * ‖deriv h z‖ ^ 2 := by ring

/-- Area-weighted quadratic Maclaurin coefficient inequality (`n + 1` indexing) under
$|g'(z)| \le k |h'(z)|$ on `Metric.ball (0 : ℂ) 1` ($0 \le \rho < 1$). -/
theorem tsum_succ_mul_norm_taylorCoeffAtZero_sq_le {h g : ℂ → ℂ} {k ρ : ℝ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) (hk : 0 ≤ k)
    (hdil : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' n : ℕ, (n + 1 : ℝ) * ‖Complex.taylorCoeffAtZero g (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1)) ≤
      k ^ 2 * ∑' n : ℕ,
        (n + 1 : ℝ) * ‖Complex.taylorCoeffAtZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1)) := by
  rw [← Complex.discSubdiskArea_div_pi_eq_tsum_succ hg hρ0 hρ1,
    ← Complex.discSubdiskArea_div_pi_eq_tsum_succ hh hρ0 hρ1, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (discSubdiskArea_le_mul_sq_of_norm_deriv_le hh hg hk hdil hρ1) Real.pi_pos.le

/-- Area-weighted quadratic Maclaurin coefficient inequality (`n : ℕ` indexing starting at `0`)
under $|g'(z)| \le k |h'(z)|$ on `Metric.ball (0 : ℂ) 1` ($0 \le \rho < 1$). -/
theorem tsum_mul_norm_taylorCoeffAtZero_sq_le {h g : ℂ → ℂ} {k ρ : ℝ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) (hk : 0 ≤ k)
    (hdil : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' n : ℕ, (n : ℝ) * ‖Complex.taylorCoeffAtZero g n‖ ^ 2 * ρ ^ (2 * n) ≤
      k ^ 2 * ∑' n : ℕ, (n : ℝ) * ‖Complex.taylorCoeffAtZero h n‖ ^ 2 * ρ ^ (2 * n) := by
  rw [← Complex.discSubdiskArea_div_pi_eq_tsum hg hρ0 hρ1,
    ← Complex.discSubdiskArea_div_pi_eq_tsum hh hρ0 hρ1, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (discSubdiskArea_le_mul_sq_of_norm_deriv_le hh hg hk hdil hρ1) Real.pi_pos.le

private lemma setLIntegral_ofReal_const_mul_succ_pow_Ioo {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ)
    (n : ℕ) :
    ∫⁻ s in Set.Ioo (0 : ℝ) ρ, ENNReal.ofReal (C * ((n + 1 : ℝ) * s ^ n)) =
      ENNReal.ofReal (C * ρ ^ (n + 1)) := by
  have hcont : Continuous fun s : ℝ ↦ C * ((n + 1 : ℝ) * s ^ n) := by fun_prop
  have hint : IntegrableOn (fun s : ℝ ↦ C * ((n + 1 : ℝ) * s ^ n)) (Set.Ioo 0 ρ) :=
    (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hae : 0 ≤ᵐ[Measure.restrict volume (Set.Ioo 0 ρ)]
      fun s : ℝ ↦ C * ((n + 1 : ℝ) * s ^ n) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
      mul_nonneg hC (mul_nonneg (by positivity) (pow_nonneg hs.1.le n))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hρ.le]
  have hftc : ∫ s in (0 : ℝ)..ρ, C * ((n + 1 : ℝ) * s ^ n) =
      C * ρ ^ (n + 1) - C * (0 : ℝ) ^ (n + 1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ by simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (n + 1) x).const_mul C)
      (hcont.intervalIntegrable 0 ρ)
  rw [hftc, zero_pow (Nat.succ_ne_zero n), mul_zero, sub_zero]

/-- Unweighted radial $L^2$ Maclaurin coefficient inequality under $|g'(z)| \le k |h'(z)|$ on
`Metric.ball (0 : ℂ) 1` ($0 \le \rho < 1$):
$\sum_{n=1}^\infty |b_n|^2 \rho^n \le k^2 \sum_{n=1}^\infty |a_n|^2 \rho^n$. -/
theorem tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le_of_norm_deriv_le {h g : ℂ → ℂ} {k ρ : ℝ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) (hk : 0 ≤ k)
    (hdil : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' n : ℕ, ‖Complex.taylorCoeffAtZero g (n + 1)‖ ^ 2 * ρ ^ (n + 1) ≤
      k ^ 2 * ∑' n : ℕ, ‖Complex.taylorCoeffAtZero h (n + 1)‖ ^ 2 * ρ ^ (n + 1) := by
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · simp
  have hsqrt_abs : |Real.sqrt ρ| < 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg ρ)]
    exact (Real.sqrt_lt_sqrt hρ0 hρ1).trans_eq Real.sqrt_one
  have hsg : Summable fun n : ℕ ↦ ‖Complex.taylorCoeffAtZero g (n + 1)‖ ^ 2 * ρ ^ (n + 1) :=
    ((summable_nat_add_iff 1).mpr
      (Complex.summable_norm_taylorCoeffAtZero_sq_mul_pow hg hsqrt_abs)).congr fun n ↦ by
        rw [pow_mul, Real.sq_sqrt hρ0]
  have hsh : Summable fun n : ℕ ↦ ‖Complex.taylorCoeffAtZero h (n + 1)‖ ^ 2 * ρ ^ (n + 1) :=
    ((summable_nat_add_iff 1).mpr
      (Complex.summable_norm_taylorCoeffAtZero_sq_mul_pow hh hsqrt_abs)).congr fun n ↦ by
        rw [pow_mul, Real.sq_sqrt hρ0]
  have hpt : ∀ s ∈ Set.Ioo (0 : ℝ) ρ,
      (∑' n : ℕ, ENNReal.ofReal
        (‖Complex.taylorCoeffAtZero g (n + 1)‖ ^ 2 * ((n + 1 : ℝ) * s ^ n))) ≤
      ∑' n : ℕ, ENNReal.ofReal
        ((k ^ 2 * ‖Complex.taylorCoeffAtZero h (n + 1)‖ ^ 2) * ((n + 1 : ℝ) * s ^ n)) := by
    rintro s ⟨hs0, hsρ⟩
    have hs1 : s < 1 := hsρ.trans hρ1
    have hss_lt : Real.sqrt s < 1 := (Real.sqrt_lt_sqrt hs0.le hs1).trans_eq Real.sqrt_one
    have hss_abs : |Real.sqrt s| < 1 := by rwa [abs_of_nonneg (Real.sqrt_nonneg s)]
    have harea := tsum_succ_mul_norm_taylorCoeffAtZero_sq_le hh hg hk hdil
      (Real.sqrt_nonneg s) hss_lt
    have hrew_pow : ∀ n : ℕ, (Real.sqrt s) ^ (2 * (n + 1)) = s * s ^ n := fun n ↦ by
      rw [pow_mul, Real.sq_sqrt hs0.le, pow_succ']
    have hsg_s : Summable fun n : ℕ ↦
        ‖Complex.taylorCoeffAtZero g (n + 1)‖ ^ 2 * ((n + 1 : ℝ) * s ^ n) :=
      ((Complex.summable_mul_norm_taylorCoeffAtZero_succ_sq_mul_pow hg
        hss_abs).mul_left s⁻¹).congr fun n ↦ by rw [hrew_pow n]; field_simp [hs0.ne']
    have hsh_s : Summable fun n : ℕ ↦
        (k ^ 2 * ‖Complex.taylorCoeffAtZero h (n + 1)‖ ^ 2) * ((n + 1 : ℝ) * s ^ n) :=
      ((Complex.summable_mul_norm_taylorCoeffAtZero_succ_sq_mul_pow hh
        hss_abs).mul_left (k ^ 2 * s⁻¹)).congr fun n ↦ by rw [hrew_pow n]; field_simp [hs0.ne']
    have hlhs : (∑' n : ℕ,
        (n + 1 : ℝ) * ‖Complex.taylorCoeffAtZero g (n + 1)‖ ^ 2 *
          (Real.sqrt s) ^ (2 * (n + 1))) =
        s * ∑' n : ℕ, ‖Complex.taylorCoeffAtZero g (n + 1)‖ ^ 2 * ((n + 1 : ℝ) * s ^ n) := by
      rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by rw [hrew_pow n]; ring
    have hrhs : k ^ 2 * (∑' n : ℕ,
        (n + 1 : ℝ) * ‖Complex.taylorCoeffAtZero h (n + 1)‖ ^ 2 *
          (Real.sqrt s) ^ (2 * (n + 1))) =
        s * ∑' n : ℕ,
          (k ^ 2 * ‖Complex.taylorCoeffAtZero h (n + 1)‖ ^ 2) * ((n + 1 : ℝ) * s ^ n) := by
      rw [← tsum_mul_left, ← tsum_mul_left]; exact tsum_congr fun n ↦ by rw [hrew_pow n]; ring
    rw [hlhs, hrhs] at harea
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsg_s,
      ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsh_s]
    exact ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left harea hs0)
  have hlint : (∫⁻ s in Set.Ioo (0 : ℝ) ρ, ∑' n : ℕ, ENNReal.ofReal
      (‖Complex.taylorCoeffAtZero g (n + 1)‖ ^ 2 * ((n + 1 : ℝ) * s ^ n))) ≤
      ∫⁻ s in Set.Ioo (0 : ℝ) ρ, ∑' n : ℕ, ENNReal.ofReal
        ((k ^ 2 * ‖Complex.taylorCoeffAtZero h (n + 1)‖ ^ 2) * ((n + 1 : ℝ) * s ^ n)) :=
    lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hpt)
  rw [lintegral_tsum (fun n ↦ (Continuous.aemeasurable (by fun_prop)).ennreal_ofReal),
    lintegral_tsum (fun n ↦ (Continuous.aemeasurable (by fun_prop)).ennreal_ofReal)] at hlint
  simp_rw [setLIntegral_ofReal_const_mul_succ_pow_Ioo (sq_nonneg _) hρ_pos,
    setLIntegral_ofReal_const_mul_succ_pow_Ioo (mul_nonneg (sq_nonneg k) (sq_nonneg _)) hρ_pos,
    mul_assoc (k ^ 2)] at hlint
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsg,
    ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) (hsh.mul_left (k ^ 2)),
    tsum_mul_left] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (sq_nonneg k) (tsum_nonneg fun n ↦ by positivity))).mp hlint

/-- Explicit `HasSum` unit-disk quadratic coefficient comparison: if
$h(z) = \sum_{n=0}^\infty a_n z^n \in \mathcal{B}(\mathbb{D})$ and
$g(z) = \sum_{n=0}^\infty b_n z^n$ is complex differentiable on $\mathbb{D}$ with
$|g'(z)| \le k |h'(z)|$ for $k \in [0, 1)$, then both weighted and unweighted radial quadratic
series bounds hold on $0 \le \rho < 1$. -/
theorem lemma_2_2_unitDisk_hasSum {h g : ℂ → ℂ} {a b : ℕ → ℂ} {k ρ : ℝ}
    (hh : IsBoundedAnalyticOn (Metric.ball (0 : ℂ) 1) h)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hh_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (h z))
    (hg_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ b n * z ^ n) (g z))
    (hk : k ∈ Set.Ico (0 : ℝ) 1)
    (hdil : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' n : ℕ, (n + 1 : ℝ) * ‖b (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1)) ≤
      k ^ 2 * ∑' n : ℕ, (n + 1 : ℝ) * ‖a (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) ∧
    (∑' n : ℕ, ‖b (n + 1)‖ ^ 2 * ρ ^ (n + 1) ≤
      k ^ 2 * ∑' n : ℕ, ‖a (n + 1)‖ ^ 2 * ρ ^ (n + 1)) := by
  have ha := (differentiableOn_and_taylorCoeffAtZero_eq_of_hasSum_unitDisk hh_sum).2
  have hb := (differentiableOn_and_taylorCoeffAtZero_eq_of_hasSum_unitDisk hg_sum).2
  simp_rw [← ha, ← hb]
  exact ⟨tsum_succ_mul_norm_taylorCoeffAtZero_sq_le hh.differentiableOn hg hk.1 hdil hρ0 hρ1,
    tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le_of_norm_deriv_le hh.differentiableOn hg hk.1
      hdil hρ0 hρ1⟩

private lemma pullback_fromUnitDisk_deriv_and_sq {γ : ℝ} (hγ : γ < 1) {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (shiftedDisk γ)) (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    {k : ℝ} (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖) :
    DifferentiableOn ℂ (h ∘ fromUnitDisk γ) (Metric.ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ (g ∘ fromUnitDisk γ) (Metric.ball (0 : ℂ) 1) ∧
      (∀ ξ ∈ Metric.ball (0 : ℂ) 1,
        ‖deriv (g ∘ fromUnitDisk γ) ξ‖ ≤ k * ‖deriv (h ∘ fromUnitDisk γ) ξ‖) ∧
      (∀ m : ℕ, ‖Complex.taylorCoeffAtZero (h ∘ fromUnitDisk γ) m‖ ^ 2 =
        ‖shiftedTaylorCoeff γ h m‖ ^ 2 / (1 - γ) ^ (2 * m)) ∧
      (∀ m : ℕ, ‖Complex.taylorCoeffAtZero (g ∘ fromUnitDisk γ) m‖ ^ 2 =
        ‖shiftedTaylorCoeff γ g m‖ ^ 2 / (1 - γ) ^ (2 * m)) := by
  refine ⟨hh.comp (differentiable_fromUnitDisk γ).differentiableOn
      (mapsTo_fromUnitDisk_shiftedDisk hγ),
    hg.comp (differentiable_fromUnitDisk γ).differentiableOn (mapsTo_fromUnitDisk_shiftedDisk hγ),
    fun ξ hξ ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩
  · have hz : fromUnitDisk γ ξ ∈ shiftedDisk γ := mapsTo_fromUnitDisk_shiftedDisk hγ hξ
    rw [deriv_comp ξ (hg.differentiableAt ((isOpen_shiftedDisk γ).mem_nhds hz))
        (differentiable_fromUnitDisk γ ξ),
      deriv_comp ξ (hh.differentiableAt ((isOpen_shiftedDisk γ).mem_nhds hz))
        (differentiable_fromUnitDisk γ ξ), norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdil _ hz) (norm_nonneg _)
  · rw [norm_taylorCoeffAtZero_comp_fromUnitDisk hγ hh m, div_pow, ← pow_mul, mul_comm m 2]
  · rw [norm_taylorCoeffAtZero_comp_fromUnitDisk hγ hg m, div_pow, ← pow_mul, mul_comm m 2]

/-- Area-weighted quadratic shifted Taylor coefficient inequality (`n + 1` indexing) under
$|g'(z)| \le k |h'(z)|$ on `shiftedDisk γ` ($\gamma < 1$, $0 \le \rho < 1$). -/
theorem tsum_succ_mul_norm_shiftedTaylorCoeff_sq_le {γ : ℝ} (hγ : γ < 1) {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (shiftedDisk γ)) (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    {k ρ : ℝ} (hk : 0 ≤ k) (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' n : ℕ, (n + 1 : ℝ) *
        (‖shiftedTaylorCoeff γ g (n + 1)‖ ^ 2 / (1 - γ) ^ (2 * (n + 1))) *
        ρ ^ (2 * (n + 1)) ≤
      k ^ 2 * ∑' n : ℕ, (n + 1 : ℝ) *
        (‖shiftedTaylorCoeff γ h (n + 1)‖ ^ 2 / (1 - γ) ^ (2 * (n + 1))) *
        ρ ^ (2 * (n + 1)) := by
  obtain ⟨hh_c, hg_c, hdil_c, hsq_h, hsq_g⟩ := pullback_fromUnitDisk_deriv_and_sq hγ hh hg hdil
  simpa only [hsq_g, hsq_h] using
    tsum_succ_mul_norm_taylorCoeffAtZero_sq_le hh_c hg_c hk hdil_c hρ0 hρ1

/-- Area-weighted quadratic shifted Taylor coefficient inequality (`n : ℕ` indexing starting at
`0`) under $|g'(z)| \le k |h'(z)|$ on `shiftedDisk γ` ($\gamma < 1$, $0 \le \rho < 1$). -/
theorem tsum_mul_norm_shiftedTaylorCoeff_sq_le {γ : ℝ} (hγ : γ < 1) {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (shiftedDisk γ)) (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    {k ρ : ℝ} (hk : 0 ≤ k) (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' n : ℕ, (n : ℝ) * (‖shiftedTaylorCoeff γ g n‖ ^ 2 / (1 - γ) ^ (2 * n)) * ρ ^ (2 * n) ≤
      k ^ 2 * ∑' n : ℕ,
        (n : ℝ) * (‖shiftedTaylorCoeff γ h n‖ ^ 2 / (1 - γ) ^ (2 * n)) * ρ ^ (2 * n) := by
  obtain ⟨hh_c, hg_c, hdil_c, hsq_h, hsq_g⟩ := pullback_fromUnitDisk_deriv_and_sq hγ hh hg hdil
  simpa only [hsq_g, hsq_h] using
    tsum_mul_norm_taylorCoeffAtZero_sq_le hh_c hg_c hk hdil_c hρ0 hρ1

/-- Unweighted radial $L^2$ shifted Taylor coefficient inequality under $|g'(z)| \le k |h'(z)|$ on
`shiftedDisk γ` ($\gamma < 1$, $0 \le \rho < 1$). -/
theorem tsum_norm_shiftedTaylorCoeff_succ_sq_mul_pow_le {γ : ℝ} (hγ : γ < 1) {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (shiftedDisk γ)) (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    {k ρ : ℝ} (hk : 0 ≤ k) (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ ^ 2 / (1 - γ) ^ (2 * (n + 1))) * ρ ^ (n + 1) ≤
      k ^ 2 * ∑' n : ℕ,
        (‖shiftedTaylorCoeff γ h (n + 1)‖ ^ 2 / (1 - γ) ^ (2 * (n + 1))) * ρ ^ (n + 1) := by
  obtain ⟨hh_c, hg_c, hdil_c, hsq_h, hsq_g⟩ := pullback_fromUnitDisk_deriv_and_sq hγ hh hg hdil
  simpa only [hsq_g, hsq_h] using
    tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le_of_norm_deriv_le hh_c hg_c hk hdil_c hρ0 hρ1

/-- Explicit `HasSum` shifted-disk quadratic coefficient comparison: if $\gamma < 1$,
$h(z) = \sum_{n=0}^\infty a_n (z + \gamma / (1 - \gamma))^n \in \mathcal{B}(\Omega_\gamma)$, and
$g(z) = \sum_{n=0}^\infty b_n (z + \gamma / (1 - \gamma))^n$ is complex differentiable on
$\Omega_\gamma$ with $|g'(z)| \le k |h'(z)|$ for $k \in [0, 1)$, then both weighted and unweighted
radial quadratic series bounds hold on $0 \le \rho < 1$. -/
theorem lemma_2_3_shiftedDisk_hasSum {γ : ℝ} (hγ : γ < 1) {h g : ℂ → ℂ} {a b : ℕ → ℂ} {k ρ : ℝ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hh_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (h z))
    (hg_sum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ b n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (g z))
    (hk : k ∈ Set.Ico (0 : ℝ) 1)
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' n : ℕ,
        (n + 1 : ℝ) * (‖b (n + 1)‖ ^ 2 / (1 - γ) ^ (2 * (n + 1))) * ρ ^ (2 * (n + 1)) ≤
      k ^ 2 * ∑' n : ℕ,
        (n + 1 : ℝ) * (‖a (n + 1)‖ ^ 2 / (1 - γ) ^ (2 * (n + 1))) * ρ ^ (2 * (n + 1))) ∧
    (∑' n : ℕ, (‖b (n + 1)‖ ^ 2 / (1 - γ) ^ (2 * (n + 1))) * ρ ^ (n + 1) ≤
      k ^ 2 * ∑' n : ℕ, (‖a (n + 1)‖ ^ 2 / (1 - γ) ^ (2 * (n + 1))) * ρ ^ (n + 1)) := by
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hh_sum).2
  have hb := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hg_sum).2
  simp_rw [← ha, ← hb]
  exact ⟨tsum_succ_mul_norm_shiftedTaylorCoeff_sq_le hγ hh.differentiableOn hg hk.1 hdil hρ0 hρ1,
    tsum_norm_shiftedTaylorCoeff_succ_sq_mul_pow_le hγ hh.differentiableOn hg hk.1 hdil hρ0 hρ1⟩

end SubordinatedDerivativeQuadratic

/-! ### 4. Shifted-Disk Wiener Coefficient Inequality -/

section ShiftedWienerInequality

/-- Shifted-disk Wiener coefficient inequality: for $\gamma < 1$,
$f \in \mathcal{B}(\Omega_\gamma)$, and $n \ge 1$,
`‖shiftedTaylorCoeff γ f n‖ ≤ (1 - γ) ^ n * (1 - ‖shiftedTaylorCoeff γ f 0‖ ^ 2)`. -/
theorem IsBoundedAnalyticOn.norm_shiftedTaylorCoeff_le {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (shiftedDisk γ) f) {n : ℕ} (hn : 1 ≤ n) :
    ‖shiftedTaylorCoeff γ f n‖ ≤ (1 - γ) ^ n * (1 - ‖shiftedTaylorCoeff γ f 0‖ ^ 2) := by
  have hg : Complex.IsBoundedByOneOnDisc (f ∘ fromUnitDisk γ) :=
    (isBoundedByOneOnDisc_comp_fromUnitDisk_iff hγ).mpr hf
  have hw := hg.norm_taylorCoeffAtZero_le hn
  rwa [norm_taylorCoeffAtZero_comp_fromUnitDisk hγ hf.differentiableOn n, Function.comp_apply,
    fromUnitDisk_zero_right, ← shiftedTaylorCoeff_zero γ f,
    div_le_iff₀ (pow_pos (sub_pos.mpr hγ) n), mul_comm] at hw

/-- Explicit `HasSum` shifted-disk Wiener coefficient inequality: if $\gamma < 1$ and
$f(z) = \sum_{n=0}^\infty a_n (z + \gamma / (1 - \gamma))^n \in \mathcal{B}(\Omega_\gamma)$, then
$|a_n| \le (1 - \gamma)^n (1 - |a_0|^2)$ for every $n \ge 1$. -/
theorem lemma_2_4_shiftedDisk_hasSum {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hf : IsBoundedAnalyticOn (shiftedDisk γ) f)
    (hsum : ∀ z ∈ shiftedDisk γ,
      HasSum (fun n : ℕ ↦ a n * (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n) (f z))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖a n‖ ≤ (1 - γ) ^ n * (1 - ‖a 0‖ ^ 2) := by
  have ha := (differentiableOn_and_shiftedTaylorCoeff_eq_of_hasSum hγ hsum).2
  rw [← ha n, ← ha 0]
  exact hf.norm_shiftedTaylorCoeff_le hγ hn

end ShiftedWienerInequality

/-! ### 5. Harmonic Tail Majorant Bounds on `shiftedDisk γ` -/

section HarmonicTailMajorants

/-- Infinite-series Cauchy–Schwarz inequality for nonnegative real sequences: if $\sum a_n^2$ and
$\sum b_n^2$ converge, then $\sum a_n b_n \le \sqrt{\sum a_n^2} \sqrt{\sum b_n^2}$. -/
theorem tsum_mul_le_sqrt_tsum_sq_mul_sqrt_tsum_sq {a b : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hsa : Summable fun n ↦ a n ^ 2) (hsb : Summable fun n ↦ b n ^ 2) :
    ∑' n : ℕ, a n * b n ≤ Real.sqrt (∑' n : ℕ, a n ^ 2) * Real.sqrt (∑' n : ℕ, b n ^ 2) := by
  have hfin : ∀ s : Finset ℕ,
      ∑ n ∈ s, a n * b n ≤ Real.sqrt (∑' n : ℕ, a n ^ 2) * Real.sqrt (∑' n : ℕ, b n ^ 2) :=
    fun s ↦ (Real.le_sqrt_of_sq_le <| (Finset.sum_mul_sq_le_sq_mul_sq s a b).trans <|
      mul_le_mul (hsa.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
        (hsb.sum_le_tsum s fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (tsum_nonneg fun _ ↦ sq_nonneg _)).trans_eq
      (Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _) _)
  exact (summable_of_sum_le (fun n ↦ mul_nonneg (ha n) (hb n)) hfin).tsum_le_of_sum_le hfin

/-- Splitting off the zeroth term of `shiftedMajorant γ f ρ` for $\gamma < 1$, $0 \le \rho < 1$,
and $f$ complex differentiable on `shiftedDisk γ`. -/
theorem shiftedMajorant_eq_norm_center_add_tsum {γ ρ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ)) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    shiftedMajorant γ f ρ = ‖f (shiftedCenter γ)‖ +
      ∑' n : ℕ, (‖shiftedTaylorCoeff γ f (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1) := by
  rw [shiftedMajorant_def, (summable_shiftedMajorant hγ hf hρ0 hρ1).tsum_eq_zero_add]
  simp

/-- Wiener Cauchy–Schwarz harmonic tail majorant bound on `shiftedDisk γ`: for $\gamma < 1$,
$h \in \mathcal{B}(\Omega_\gamma)$, $g$ complex differentiable on `shiftedDisk γ` with
$|g'(z)| \le k |h'(z)|$ ($k \ge 0$), and $0 \le \rho < 1$,
$\sum_{n=1}^\infty (|b_n| / (1 - \gamma)^n) \rho^n \le k (1 - |h(c_\gamma)|^2) \rho / (1 - \rho)$.
-/
theorem tsum_norm_shiftedTaylorCoeff_succ_le_wiener {γ ρ k : ℝ} (hγ : γ < 1) {h g : ℂ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h) (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hk : 0 ≤ k) (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1) ≤
      k * (1 - ‖h (shiftedCenter γ)‖ ^ 2) * ρ / (1 - ρ) := by
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · simp
  obtain ⟨_, hψ, hdil_u, _, _⟩ := pullback_fromUnitDisk_deriv_and_sq hγ hh.differentiableOn hg hdil
  let φ : ℂ → ℂ := h ∘ fromUnitDisk γ
  let ψ : ℂ → ℂ := g ∘ fromUnitDisk γ
  have hφ : Complex.IsBoundedByOneOnDisc φ :=
    (isBoundedByOneOnDisc_comp_fromUnitDisk_iff hγ).mpr hh
  have hφ0 : φ 0 = h (shiftedCenter γ) := by
    change h (fromUnitDisk γ 0) = h (shiftedCenter γ); rw [fromUnitDisk_zero_right]
  have hsqrt_abs : |Real.sqrt ρ| < 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg ρ)]
    exact (Real.sqrt_lt_sqrt hρ0 hρ1).trans_eq Real.sqrt_one
  let u_seq : ℕ → ℝ := fun n ↦ ‖Complex.taylorCoeffAtZero ψ (n + 1)‖ * (Real.sqrt ρ) ^ (n + 1)
  let v_seq : ℕ → ℝ := fun n ↦ (Real.sqrt ρ) ^ (n + 1)
  have hsu : Summable fun n : ℕ ↦ u_seq n ^ 2 :=
    ((summable_nat_add_iff 1).mpr
      (Complex.summable_norm_taylorCoeffAtZero_sq_mul_pow hψ hsqrt_abs)).congr fun n ↦ by
        dsimp only [u_seq]; rw [mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul]
  have hsv_eq : (fun n : ℕ ↦ v_seq n ^ 2) = fun n : ℕ ↦ ρ * ρ ^ n := funext fun n ↦ by
    dsimp only [v_seq]; rw [← pow_mul, mul_comm (n + 1) 2, pow_mul, Real.sq_sqrt hρ0, pow_succ']
  have hsv : Summable fun n : ℕ ↦ v_seq n ^ 2 :=
    hsv_eq.symm ▸ (summable_geometric_of_lt_one hρ0 hρ1).mul_left ρ
  have hlhs : (∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) =
      ∑' n : ℕ, u_seq n * v_seq n := tsum_congr fun n ↦ by
    rw [← norm_taylorCoeffAtZero_comp_fromUnitDisk hγ hg (n + 1)]
    dsimp only [u_seq, v_seq, ψ]
    rw [mul_assoc, ← mul_pow, Real.mul_self_sqrt hρ0]
  have hu_tsum : ∑' n : ℕ, u_seq n ^ 2 ≤ k ^ 2 * (1 - ‖φ 0‖ ^ 2) ^ 2 * (ρ / (1 - ρ)) := by
    have h1 : (∑' n : ℕ, u_seq n ^ 2) =
        ∑' n : ℕ, ‖Complex.taylorCoeffAtZero ψ (n + 1)‖ ^ 2 * ρ ^ (n + 1) := tsum_congr fun n ↦ by
      dsimp only [u_seq]; rw [mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul, Real.sq_sqrt hρ0]
    have h2 := tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le_of_norm_deriv_le hφ.differentiableOn
      hψ hk hdil_u hρ0 hρ1
    have hφ_le : (∑' n : ℕ, ‖Complex.taylorCoeffAtZero φ (n + 1)‖ ^ 2 * ρ ^ (n + 1)) ≤
        (1 - ‖φ 0‖ ^ 2) ^ 2 * (ρ / (1 - ρ)) := by
      refine ((hφ.summable_norm_taylorCoeffAtZero_succ_sq_mul_pow hρ0 hρ1.le).tsum_le_tsum
        (fun n ↦ ?_) ((summable_geometric_of_lt_one hρ0 hρ1).mul_left
          ((1 - ‖φ 0‖ ^ 2) ^ 2 * ρ))).trans_eq
        (by rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]; ring)
      rw [pow_succ' ρ n, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hφ.norm_taylorCoeffAtZero_le (by omega)) 2) hρ0)
        (pow_nonneg hρ0 n)
    rw [h1]
    exact h2.trans ((mul_le_mul_of_nonneg_left hφ_le (sq_nonneg k)).trans_eq (by ring))
  rw [hlhs, ← hφ0]
  refine (tsum_mul_le_sqrt_tsum_sq_mul_sqrt_tsum_sq (fun n ↦ by dsimp only [u_seq]; positivity)
    (fun n ↦ by dsimp only [v_seq]; positivity) hsu hsv).trans ?_
  rw [← Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _), hsv_eq, tsum_mul_left,
    tsum_geometric_of_lt_one hρ0 hρ1, ← div_eq_mul_inv]
  have hden_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hrhs_nn : 0 ≤ k * (1 - ‖φ 0‖ ^ 2) * ρ / (1 - ρ) :=
    div_nonneg (mul_nonneg (mul_nonneg hk
      (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hφ.norm_apply_zero_le_one))) hρ0) hden_pos.le
  exact (Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right hu_tsum
    (div_nonneg hρ0 hden_pos.le)).trans_eq (by ring))).trans_eq (Real.sqrt_sq hrhs_nn)

/-- Wiener tail majorant bound for $h \in \mathcal{B}(\Omega_\gamma)$ ($\gamma < 1$,
$0 \le \rho < 1$). -/
theorem tsum_norm_shiftedTaylorCoeff_holomorphic_succ_le_wiener {γ ρ : ℝ} (hγ : γ < 1) {h : ℂ → ℂ}
    (hh : IsBoundedAnalyticOn (shiftedDisk γ) h) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' n : ℕ, (‖shiftedTaylorCoeff γ h (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1) ≤
      (1 - ‖h (shiftedCenter γ)‖ ^ 2) * ρ / (1 - ρ) := by
  simpa using tsum_norm_shiftedTaylorCoeff_succ_le_wiener hγ hh hh.differentiableOn zero_le_one
    (fun _ _ ↦ by simp) hρ0 hρ1

private lemma summable_and_tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le_of_norm_deriv_le
    {φ ψ : ℂ → ℂ} {k u : ℝ} (hφ : Complex.IsBoundedByOneOnDisc φ) (ha0 : ‖φ 0‖ < 1)
    (hψ : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1)) (hk : 0 ≤ k)
    (hdil : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, ‖deriv ψ ξ‖ ≤ k * ‖deriv φ ξ‖)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (Summable fun n : ℕ ↦ ‖Complex.taylorCoeffAtZero ψ (n + 1)‖ ^ 2 * u ^ (n + 1)) ∧
      (∑' n : ℕ, ‖Complex.taylorCoeffAtZero ψ (n + 1)‖ ^ 2 * u ^ (n + 1)) ≤
        k ^ 2 * (u * (1 - ‖φ 0‖ ^ 2) ^ 2 / (1 - ‖φ 0‖ ^ 2 * u)) := by
  rcases lt_or_eq_of_le hu1 with hu_lt | rfl
  · have hsqrt_abs : |Real.sqrt u| < 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg u)]
      exact (Real.sqrt_lt_sqrt hu0 hu_lt).trans_eq Real.sqrt_one
    refine ⟨((summable_nat_add_iff 1).mpr
        (Complex.summable_norm_taylorCoeffAtZero_sq_mul_pow hψ hsqrt_abs)).congr fun n ↦ by
          rw [pow_mul, Real.sq_sqrt hu0],
      (tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le_of_norm_deriv_le
        hφ.differentiableOn hψ hk hdil hu0 hu_lt).trans
        (mul_le_mul_of_nonneg_left
          (hφ.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le ha0 hu0 hu_lt.le) (sq_nonneg k))⟩
  · have hfin : ∀ s : Finset ℕ,
        ∑ n ∈ s, ‖Complex.taylorCoeffAtZero ψ (n + 1)‖ ^ 2 ≤ k ^ 2 * (1 - ‖φ 0‖ ^ 2) := fun s ↦ by
      have hev : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
          ∑ n ∈ s, ‖Complex.taylorCoeffAtZero ψ (n + 1)‖ ^ 2 * r ^ (n + 1) ≤
            k ^ 2 * (1 - ‖φ 0‖ ^ 2) := by
        rintro r ⟨hr0, hr1⟩
        have hsr_abs : |Real.sqrt r| < 1 := by
          rw [abs_of_nonneg (Real.sqrt_nonneg r)]
          exact (Real.sqrt_lt_sqrt hr0.le hr1).trans_eq Real.sqrt_one
        have hsr : Summable fun n : ℕ ↦ ‖Complex.taylorCoeffAtZero ψ (n + 1)‖ ^ 2 * r ^ (n + 1) :=
          ((summable_nat_add_iff 1).mpr
            (Complex.summable_norm_taylorCoeffAtZero_sq_mul_pow hψ hsr_abs)).congr fun n ↦ by
              rw [pow_mul, Real.sq_sqrt hr0.le]
        have h1 := hsr.sum_le_tsum s fun n _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr0.le _)
        have h2 := tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le_of_norm_deriv_le
          hφ.differentiableOn hψ hk hdil hr0.le hr1
        have h3 : (∑' n : ℕ, ‖Complex.taylorCoeffAtZero φ (n + 1)‖ ^ 2 * r ^ (n + 1)) ≤
            1 - ‖φ 0‖ ^ 2 :=
          ((hφ.summable_norm_taylorCoeffAtZero_succ_sq_mul_pow hr0.le hr1.le).tsum_le_tsum
            (fun n ↦ mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr0.le hr1.le))
            ((summable_nat_add_iff 1).mpr hφ.summable_norm_taylorCoeffAtZero_sq)).trans
            hφ.tsum_norm_taylorCoeffAtZero_succ_sq_le
        exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg k))
      have hcont : Continuous fun r : ℝ ↦
          ∑ n ∈ s, ‖Complex.taylorCoeffAtZero ψ (n + 1)‖ ^ 2 * r ^ (n + 1) := by fun_prop
      have hval : (∑ n ∈ s, ‖Complex.taylorCoeffAtZero ψ (n + 1)‖ ^ 2 * (1 : ℝ) ^ (n + 1)) =
          ∑ n ∈ s, ‖Complex.taylorCoeffAtZero ψ (n + 1)‖ ^ 2 := by simp
      have hneBot : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
      exact le_of_tendsto (hval ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hev)
    have hs1 : Summable fun n : ℕ ↦ ‖Complex.taylorCoeffAtZero ψ (n + 1)‖ ^ 2 :=
      summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
    have hpos : 0 < 1 - ‖φ 0‖ ^ 2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) ha0 two_ne_zero)
    exact ⟨by simpa using hs1,
      by simpa [sq, mul_div_cancel_left₀ _ hpos.ne'] using hs1.tsum_le_of_sum_le hfin⟩

private lemma tsum_norm_taylorCoeffAtZero_succ_le_of_norm_deriv_le_of_le_norm_zero
    {φ ψ : ℂ → ℂ} {k ρ : ℝ} (hφ : Complex.IsBoundedByOneOnDisc φ)
    (hψ : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1)) (hk : 0 ≤ k)
    (hdil : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, ‖deriv ψ ξ‖ ≤ k * ‖deriv φ ξ‖)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hρφ : ρ ≤ ‖φ 0‖) :
    ∑' n : ℕ, ‖Complex.taylorCoeffAtZero ψ (n + 1)‖ * ρ ^ (n + 1) ≤
      k * ρ * (1 - ‖φ 0‖ ^ 2) / (1 - ρ * ‖φ 0‖) := by
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · simp
  rcases eq_or_lt_of_le hφ.norm_apply_zero_le_one with hφ1 | ha0
  · have hconst : Set.EqOn φ (Function.const ℂ (φ 0)) (Metric.ball (0 : ℂ) 1) :=
      (hφ.isUnitDiscSelfMap_or_eqOn_const.resolve_left fun hs ↦
        hs.norm_apply_zero_lt_one.ne hφ1).2
    have hdψ : Set.EqOn (deriv ψ) (fun _ ↦ 0) (Metric.ball (0 : ℂ) 1) := fun ξ hξ ↦ by
      have hdφ : deriv φ ξ = 0 := by
        rw [(eventuallyEq_of_mem (isOpen_ball.mem_nhds hξ) hconst).deriv_eq]
        exact deriv_const ξ (φ 0)
      have hle := hdil ξ hξ
      rw [hdφ, norm_zero, mul_zero] at hle
      exact norm_le_zero_iff.mp hle
    have hψ_zero : ∀ n : ℕ, Complex.taylorCoeffAtZero ψ (n + 1) = 0 := fun n ↦ by
      have htc := Complex.taylorCoeffAtZero_deriv hψ n
      rw [Complex.taylorCoeffAtZero_congr hdψ n, Complex.taylorCoeffAtZero_const] at htc
      exact (mul_eq_zero.mp (by simpa using htc.symm)).resolve_left
        (by exact_mod_cast Nat.succ_ne_zero n)
    simp [hψ_zero, hφ1]
  have ha0_pos : 0 < ‖φ 0‖ := hρ_pos.trans_le hρφ
  set u : ℝ := ρ / ‖φ 0‖
  have hu0 : 0 ≤ u := div_nonneg hρ0 ha0_pos.le
  have hu1 : u ≤ 1 := (div_le_one ha0_pos).mpr hρφ
  set q : ℝ := ρ * ‖φ 0‖
  have hq0 : 0 ≤ q := mul_nonneg hρ0 ha0_pos.le
  have hq1 : q < 1 := (mul_le_of_le_one_right hρ0 ha0.le).trans_lt hρ1
  obtain ⟨hsu_raw, hu_bound⟩ :=
    summable_and_tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le_of_norm_deriv_le
      hφ ha0 hψ hk hdil hu0 hu1
  let a_seq : ℕ → ℝ := fun n ↦ ‖Complex.taylorCoeffAtZero ψ (n + 1)‖ * (Real.sqrt u) ^ (n + 1)
  let b_seq : ℕ → ℝ := fun n ↦ (Real.sqrt q) ^ (n + 1)
  have hab : (fun n : ℕ ↦ ‖Complex.taylorCoeffAtZero ψ (n + 1)‖ * ρ ^ (n + 1)) =
      fun n : ℕ ↦ a_seq n * b_seq n := funext fun n ↦ by
    have h_uq : u * q = ρ ^ 2 := by dsimp only [u, q]; field_simp [ha0_pos.ne']
    dsimp only [a_seq, b_seq]
    rw [mul_assoc, ← mul_pow, ← Real.sqrt_mul hu0, h_uq, Real.sqrt_sq hρ0]
  have hsa : Summable fun n : ℕ ↦ a_seq n ^ 2 :=
    hsu_raw.congr fun n ↦ by
      dsimp only [a_seq]; rw [mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul, Real.sq_sqrt hu0]
  have hsb_eq : (fun n : ℕ ↦ b_seq n ^ 2) = fun n : ℕ ↦ q * q ^ n := funext fun n ↦ by
    dsimp only [b_seq]; rw [← pow_mul, mul_comm (n + 1) 2, pow_mul, Real.sq_sqrt hq0, pow_succ']
  have hsb : Summable fun n : ℕ ↦ b_seq n ^ 2 :=
    hsb_eq.symm ▸ (summable_geometric_of_lt_one hq0 hq1).mul_left q
  rw [hab]
  refine (tsum_mul_le_sqrt_tsum_sq_mul_sqrt_tsum_sq
    (fun n ↦ by dsimp only [a_seq]; positivity)
    (fun n ↦ by dsimp only [b_seq]; positivity) hsa hsb).trans ?_
  rw [← Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]
  have ha_tsum : ∑' n : ℕ, a_seq n ^ 2 ≤ k ^ 2 * (u * (1 - ‖φ 0‖ ^ 2) ^ 2 / (1 - ‖φ 0‖ ^ 2 * u)) :=
    (le_of_eq (tsum_congr fun n ↦ by
      dsimp only [a_seq]
      rw [mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul, Real.sq_sqrt hu0])).trans hu_bound
  have hden_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hprod_le : (∑' n : ℕ, a_seq n ^ 2) * (∑' n : ℕ, b_seq n ^ 2) ≤
      (k * ρ * (1 - ‖φ 0‖ ^ 2) / (1 - q)) ^ 2 := by
    rw [hsb_eq, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    refine (mul_le_mul_of_nonneg_right ha_tsum (by positivity)).trans_eq ?_
    have hden_eq : 1 - ‖φ 0‖ ^ 2 * u = 1 - q := by
      dsimp only [u, q]; rw [sq, mul_assoc, mul_div_cancel₀ _ ha0_pos.ne', mul_comm]
    rw [hden_eq]
    dsimp only [u, q]
    field_simp [ha0_pos.ne', hden_pos.ne']
  have hrhs_nn : 0 ≤ k * ρ * (1 - ‖φ 0‖ ^ 2) / (1 - q) :=
    div_nonneg (mul_nonneg (mul_nonneg hk hρ0)
      (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) ha0.le))) hden_pos.le
  exact (Real.sqrt_le_sqrt hprod_le).trans_eq (Real.sqrt_sq hrhs_nn)

/-- Sharp Kayumov–Ponnusamy harmonic tail majorant bound on `shiftedDisk γ` in the
$\rho \le |h(c_\gamma)|$ regime: for $\gamma < 1$, $h \in \mathcal{B}(\Omega_\gamma)$, $g$ complex
differentiable on `shiftedDisk γ` with $|g'(z)| \le k |h'(z)|$ ($k \ge 0$), and
$0 \le \rho \le |h(c_\gamma)|$ with $\rho < 1$,
$\sum_{n=1}^\infty (|b_n| / (1 - \gamma)^n) \rho^n \le
k \rho (1 - |h(c_\gamma)|^2) / (1 - \rho |h(c_\gamma)|)$. -/
theorem tsum_norm_shiftedTaylorCoeff_succ_le_of_le_norm_center {γ ρ k : ℝ} (hγ : γ < 1)
    {h g : ℂ → ℂ} (hh : IsBoundedAnalyticOn (shiftedDisk γ) h)
    (hg : DifferentiableOn ℂ g (shiftedDisk γ)) (hk : 0 ≤ k)
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hρh : ρ ≤ ‖h (shiftedCenter γ)‖) :
    ∑' n : ℕ, (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1) ≤
      k * ρ * (1 - ‖h (shiftedCenter γ)‖ ^ 2) / (1 - ρ * ‖h (shiftedCenter γ)‖) := by
  obtain ⟨_, hψ, hdil_u, _, _⟩ := pullback_fromUnitDisk_deriv_and_sq hγ hh.differentiableOn hg hdil
  have hφ : Complex.IsBoundedByOneOnDisc (h ∘ fromUnitDisk γ) :=
    (isBoundedByOneOnDisc_comp_fromUnitDisk_iff hγ).mpr hh
  have hφ0 : (h ∘ fromUnitDisk γ) 0 = h (shiftedCenter γ) := by
    change h (fromUnitDisk γ 0) = h (shiftedCenter γ); rw [fromUnitDisk_zero_right]
  have hunit := tsum_norm_taylorCoeffAtZero_succ_le_of_norm_deriv_le_of_le_norm_zero
    hφ hψ hk hdil_u hρ0 hρ1 (hφ0.symm ▸ hρh)
  rw [hφ0] at hunit
  refine (le_of_eq (tsum_congr fun n ↦ ?_)).trans hunit
  rw [← norm_taylorCoeffAtZero_comp_fromUnitDisk hγ hg (n + 1)]

/-- Sharp Kayumov–Ponnusamy holomorphic tail majorant bound on `shiftedDisk γ` in the
$\rho \le |h(c_\gamma)|$ regime ($\gamma < 1$, $0 \le \rho < 1$). -/
theorem tsum_norm_shiftedTaylorCoeff_holomorphic_succ_le_of_le_norm_center {γ ρ : ℝ} (hγ : γ < 1)
    {h : ℂ → ℂ} (hh : IsBoundedAnalyticOn (shiftedDisk γ) h) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hρh : ρ ≤ ‖h (shiftedCenter γ)‖) :
    ∑' n : ℕ, (‖shiftedTaylorCoeff γ h (n + 1)‖ / (1 - γ) ^ (n + 1)) * ρ ^ (n + 1) ≤
      ρ * (1 - ‖h (shiftedCenter γ)‖ ^ 2) / (1 - ρ * ‖h (shiftedCenter γ)‖) := by
  have hφ : Complex.IsBoundedByOneOnDisc (h ∘ fromUnitDisk γ) :=
    (isBoundedByOneOnDisc_comp_fromUnitDisk_iff hγ).mpr hh
  have hφ0 : (h ∘ fromUnitDisk γ) 0 = h (shiftedCenter γ) := by
    change h (fromUnitDisk γ 0) = h (shiftedCenter γ); rw [fromUnitDisk_zero_right]
  have hunit := hφ.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_of_le_norm_zero
    hρ0 hρ1 (hφ0.symm ▸ hρh)
  rw [hφ0] at hunit
  refine (le_of_eq (tsum_congr fun n ↦ ?_)).trans hunit
  rw [← norm_taylorCoeffAtZero_comp_fromUnitDisk hγ hh.differentiableOn (n + 1)]

end HarmonicTailMajorants

end Papers.arxiv_2603_16834
