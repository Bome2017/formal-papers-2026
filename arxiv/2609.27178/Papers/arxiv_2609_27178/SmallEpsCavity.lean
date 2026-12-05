module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mulyanto, Afif Jalu Pradipta, Ardian Nata
   Atmaja, Bobby Eka Gunara, "Heun Spectrum, Threshold Hierarchy, and One-Loop Quantum Mass of
   the Christ--Lee Kink", arXiv:2609.27178 (v1), https://arxiv.org/abs/2609.27178v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ScatteringAsymptotics
public import PaperLib.Analysis.ODE.Sturm
public import PaperLib.Analysis.ODE.SturmLiouvilleNodal.Spectral
public import Papers.arxiv_2609_27178.BoundStates
public import Papers.arxiv_2609_27178.ZeroMode

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Order.IntermediateValue

/-!
# Small-ε Spectral Anatomy: Zero-Mode Tie-In, Plateaux, and Cavity Counting Law

Small-deformation (`ε → 0⁺`) potential plateaux, moving-interface limits, cavity wavenumbers,
and the rigorous Dirichlet cavity bound-state counting law `N_cav(ε) = (2√3/π) log(2/ε) + O(1)`
for the Christ–Lee one-kink fluctuation operator (`main.tex`,
`arXiv:2609.27178v1`, Sections 4.2 and 4.4, `\label{eq:zero-mode-momentum}` and
`\label{subsec:small-spectrum}`) under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27178

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Heun `σ = 1` Tie-In to the Translational Zero Mode -/

private lemma deriv_zeroMode_zero (lam v eps : ℝ) : deriv (zeroMode lam v eps) 0 = 0 := by
  have h1 := deriv_comp_mul_left (-1 : ℝ) (zeroMode lam v eps) 0
  rw [show (fun t ↦ zeroMode lam v eps ((-1 : ℝ) * t)) = zeroMode lam v eps from
    funext fun t ↦ by simp only [neg_one_mul, zeroMode_neg], mul_zero, neg_smul, one_smul] at h1
  linarith

/-- Identification `E_1(x) = g₀(x)` of the `σ = 1` even Heun bound mode with the translational
zero mode (`0 < lam, v, eps`). -/
theorem evenBoundMode_one_eq_zeroMode {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (x : ℝ) : evenBoundMode lam v eps 1 x = zeroMode lam v eps x := by
  have hcomb := eq_linear_comb_boundModes_of_ode hlam hv heps 1
    ((contDiff_zeroMode lam v eps).of_le (by simp)) (fun y ↦ by
      have h := fluctOp_zeroMode_eq_zero hlam.le hv.ne' eps y
      rw [fluctOp_apply, iteratedDeriv_two_shiftedPotential_shiftedKink hlam.le hv.ne'] at h
      rw [mul_one]; linarith) x
  rw [zeroMode_zero, deriv_zeroMode_zero, one_mul, zero_mul, add_zero] at hcomb
  exact hcomb.symm

/-- Vanishing of the growing Jost coefficient `A_e(1, ε) = 0` at `σ = 1` (`0 < lam, v, eps`). -/
theorem evenBoundGrowCoeff_one_eq_zero {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) : evenBoundGrowCoeff lam v eps 1 = 0 := by
  rw [← memLp_evenBoundMode_iff_eq_zero hlam hv heps one_pos,
    show evenBoundMode lam v eps 1 = zeroMode lam v eps from
      funext (evenBoundMode_one_eq_zeroMode hlam hv heps)]
  exact memLp_two_zeroMode hlam hv heps.ne'

/-! ### 2. Small-`ε` Potential Plateaux and Moving-Interface Limit -/

/-- Central false-vacuum Hessian plateau height `1 / 4` (`eq:cavity-plateaux`). -/
noncomputable def smallEpsCentralPlateau : ℝ := 1 / 4
theorem smallEpsCentralPlateau_def : smallEpsCentralPlateau = 1 / 4 := by rfl

/-- Outer true-vacuum Hessian plateau height `1` (`eq:cavity-plateaux`). -/
noncomputable def smallEpsOuterPlateau : ℝ := 1
theorem smallEpsOuterPlateau_def : smallEpsOuterPlateau = 1 := by rfl

/-- Limiting single-interface Hessian profile
`W_{0+}(Y) = 1 - (3 / 4) (1 - χ_{0+}(Y)²) (1 + 5 χ_{0+}(Y)²)` as `ε → 0⁺`. -/
noncomputable def interfaceHessianPotential (Y : ℝ) : ℝ :=
  1 - 3 * (1 - elemDimlessKink Y ^ 2) * (1 + 5 * elemDimlessKink Y ^ 2) / 4
theorem interfaceHessianPotential_def (Y : ℝ) : interfaceHessianPotential Y =
    1 - 3 * (1 - elemDimlessKink Y ^ 2) * (1 + 5 * elemDimlessKink Y ^ 2) / 4 := by rfl
@[simp] theorem interfaceHessianPotential_apply (Y : ℝ) : interfaceHessianPotential Y =
    1 - 3 * (1 - elemDimlessKink Y ^ 2) * (1 + 5 * elemDimlessKink Y ^ 2) / 4 := by rfl

private lemma exp_subkinkCenter_div_two {eps : ℝ} (heps : 0 < eps) :
    Real.exp (subkinkCenter eps / 2) = 2 / eps := by
  rw [subkinkCenter_def, show 2 * Real.log (2 / eps) / 2 = Real.log (2 / eps) by ring,
    Real.exp_log (by positivity)]

/-- Exponential of the negated subkink center `exp(-X₀(ε)) = ε² / 4` (`0 < eps`). -/
theorem exp_neg_subkinkCenter {eps : ℝ} (heps : 0 < eps) :
    Real.exp (-subkinkCenter eps) = eps ^ 2 / 4 := by
  rw [subkinkCenter_def, show -(2 * Real.log (2 / eps)) = -((2 : ℕ) * Real.log (2 / eps)) by
    push_cast; ring, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity)]
  field_simp [heps.ne']; ring

/-- Exponential of the negated half-separation `exp(-ℓ_X(ε)/2) = ε² / 4`
(`eq:relative-mode-overlap`). -/
theorem exp_neg_subkinkSep_div_two {eps : ℝ} (heps : 0 < eps) :
    Real.exp (-subkinkSep eps / 2) = eps ^ 2 / 4 := by
  rw [subkinkSep_def, show -(2 * subkinkCenter eps) / 2 = -subkinkCenter eps by ring,
    exp_neg_subkinkCenter heps]

/-- Nonnegativity of `subkinkCenter eps` for `0 < eps ≤ 2`. -/
theorem subkinkCenter_nonneg {eps : ℝ} (heps : 0 < eps) (heps2 : eps ≤ 2) :
    0 ≤ subkinkCenter eps := by
  rw [subkinkCenter_def]
  exact mul_nonneg zero_le_two (Real.log_nonneg ((one_le_div heps).mpr heps2))

private lemma tendsto_id_nhdsGT_zero : Tendsto (fun eps : ℝ ↦ eps) (𝓝[>] 0) (𝓝 0) :=
  continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds

/-- Quantitative central plateau bound (`eq:cavity-plateaux`): for `0 < eps` and
`|X| ≤ subkinkCenter eps - R`, `|W_ε(X) - 1/4| ≤ 14 * (ε² + e^{-R})`. -/
theorem abs_hessianPotential_sub_central_le {eps : ℝ} (heps : 0 < eps) {R X : ℝ}
    (hX : |X| ≤ subkinkCenter eps - R) :
    |hessianPotential eps X - smallEpsCentralPlateau| ≤ 14 * (eps ^ 2 + Real.exp (-R)) := by
  rw [hessianPotential_def, smallEpsCentralPlateau_def,
    show 1 - localizedWell eps X - 1 / 4 = -(localizedWell eps X - 3 / 4) by ring, abs_neg]
  have hden : 4 * (1 + eps ^ 2) ≠ 0 := by positivity
  have hwell : localizedWell eps X - 3 / 4 = 3 * (eps ^ 2 + 4 * dimlessKink eps X ^ 2 -
      2 * eps ^ 2 * dimlessKink eps X ^ 2 - 5 * dimlessKink eps X ^ 4) / (4 * (1 + eps ^ 2)) := by
    rw [localizedWell_def]; field_simp [hden]; ring
  have hcosh_le : eps * Real.cosh (X / 2) ≤ Real.exp (-R / 2) + eps / 2 := by
    have h1 := Real.exp_le_exp.mpr (by linarith : |X| / 2 ≤ subkinkCenter eps / 2 + (-R / 2))
    rw [Real.exp_add, exp_subkinkCenter_div_two heps] at h1
    have h2 : Real.exp (-(|X| / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg X])
    rw [show Real.cosh (X / 2) = Real.cosh (|X| / 2) by
      rw [← Real.cosh_abs, abs_div, Nat.abs_ofNat], Real.cosh_eq]
    have hc : eps / 2 * (2 / eps * Real.exp (-R / 2)) = Real.exp (-R / 2) := by
      field_simp [heps.ne']
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ eps / 2),
      mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ eps / 2)]
  have hexp_sq : Real.exp (-R / 2) ^ 2 = Real.exp (-R) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hcosh_sq : eps ^ 2 * Real.cosh (X / 2) ^ 2 ≤ 2 * Real.exp (-R) + eps ^ 2 / 2 := by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ eps * Real.cosh (X / 2)) hcosh_le 2
    nlinarith [sq_nonneg (Real.exp (-R / 2) - eps / 2), hexp_sq]
  have hchi_sq : dimlessKink eps X ^ 2 ≤ 2 * Real.exp (-R) + eps ^ 2 / 2 := by
    rw [dimlessKink_sq]
    exact (div_le_self (by positivity) (by linarith [sq_nonneg (eps * Real.cosh (X / 2))])).trans
      ((mul_le_mul_of_nonneg_left (by linarith [Real.cosh_sq_sub_sinh_sq (X / 2)])
        (sq_nonneg eps)).trans hcosh_sq)
  have hchi1 : dimlessKink eps X ^ 2 < 1 :=
    (sq_lt_one_iff_abs_lt_one (a := dimlessKink eps X)).mpr (abs_dimlessKink_lt_one eps X)
  have hnum_abs : |eps ^ 2 + 4 * dimlessKink eps X ^ 2 - 2 * eps ^ 2 * dimlessKink eps X ^ 2 -
      5 * dimlessKink eps X ^ 4| ≤ 3 * eps ^ 2 + 9 * dimlessKink eps X ^ 2 := by
    have h4 : dimlessKink eps X ^ 4 ≤ dimlessKink eps X ^ 2 := by nlinarith [hchi1]
    have h2e : 2 * eps ^ 2 * dimlessKink eps X ^ 2 ≤ 2 * eps ^ 2 :=
      mul_le_of_le_one_right (by positivity) hchi1.le
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg eps, sq_nonneg (dimlessKink eps X)]
  rw [hwell, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    abs_of_pos (by positivity : (0 : ℝ) < 4 * (1 + eps ^ 2))]
  have h1 := div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left hnum_abs (by norm_num : (0 : ℝ) ≤ 3)) (by norm_num)
    (by nlinarith [sq_nonneg eps] : (4 : ℝ) ≤ 4 * (1 + eps ^ 2))
  linarith [h1, hchi_sq, Real.exp_pos (-R), sq_nonneg eps]

/-- Quantitative outer vacuum plateau bound (`eq:cavity-plateaux`): for `0 < eps ≤ 1` and
`subkinkCenter eps + R ≤ |X|`, `|W_ε(X) - 1| = u_ε(X) ≤ 6 * e^{-R}`. -/
theorem abs_hessianPotential_sub_outer_le {eps : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1)
    {R X : ℝ} (hX : subkinkCenter eps + R ≤ |X|) :
    |hessianPotential eps X - smallEpsOuterPlateau| ≤ 6 * Real.exp (-R) := by
  rw [hessianPotential_def, smallEpsOuterPlateau_def, show 1 - localizedWell eps X - 1 =
    -localizedWell eps X by ring, abs_neg, abs_of_nonneg (localizedWell_nonneg eps X)]
  have hexp : Real.exp (-|X|) ≤ eps ^ 2 / 4 * Real.exp (-R) := by
    have h1 := Real.exp_le_exp.mpr (by linarith : -|X| ≤ -subkinkCenter eps + (-R))
    rwa [Real.exp_add, exp_neg_subkinkCenter heps] at h1
  have h1 := (localizedWell_le_exp heps X).trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  rw [show 6 * (3 + eps ^ 2) / eps ^ 2 * (eps ^ 2 / 4 * Real.exp (-R)) =
    3 * (3 + eps ^ 2) / 2 * Real.exp (-R) by field_simp [heps.ne']; ring] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg eps, heps1])
    (Real.exp_pos _).le)

/-- Pointwise convergence `W_ε(X) → 1 / 4` as `ε → 0⁺` for every fixed `X : ℝ`. -/
theorem tendsto_hessianPotential_nhdsGT_zero (X : ℝ) :
    Tendsto (fun eps ↦ hessianPotential eps X) (𝓝[>] 0) (𝓝 smallEpsCentralPlateau) := by
  let F : ℝ × ℝ → ℝ :=
    fun p ↦ 1 - 3 * (1 - p.2 ^ 2) * (1 + 2 * p.1 ^ 2 + 5 * p.2 ^ 2) / (4 * (1 + p.1 ^ 2))
  have hFc : ContinuousAt F (0, 0) := by dsimp only [F]; fun_prop (disch := norm_num)
  have hlim := hFc.tendsto.comp
    (tendsto_id_nhdsGT_zero.prodMk_nhds (tendsto_dimlessKink_nhdsGT_zero X))
  rw [show F (0, 0) = smallEpsCentralPlateau by
    dsimp [F]; rw [smallEpsCentralPlateau_def]; norm_num] at hlim
  exact hlim.congr fun eps ↦ by dsimp [F]; rw [hessianPotential_def, localizedWell_def]

/-- Uniform convergence `W_ε(t X_0(ε)) → 1 / 4` on `[-c, c]` (`c < 1`) as `ε → 0⁺`. -/
theorem tendstoUniformlyOn_hessianPotential_central_band {c : ℝ} (hc1 : c < 1) :
    TendstoUniformlyOn (fun eps t ↦ hessianPotential eps (t * subkinkCenter eps))
      (fun _ ↦ smallEpsCentralPlateau) (𝓝[>] 0) (Icc (-c) c) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro r hr
  have hlim : Tendsto (fun eps : ℝ ↦ 14 * (eps ^ 2 + Real.exp (-((1 - c) * subkinkCenter eps))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_id_nhdsGT_zero.pow 2).add (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_subkinkCenter_nhdsGT_zero.const_mul_atTop
        (sub_pos.mpr hc1))))).const_mul 14)
  filter_upwards [self_mem_nhdsWithin,
    tendsto_subkinkCenter_nhdsGT_zero.eventually (eventually_ge_atTop (0 : ℝ)),
    hlim.eventually (gt_mem_nhds hr)] with eps heps hX0 hbd t ht
  rw [Real.dist_eq, abs_sub_comm]
  exact (abs_hessianPotential_sub_central_le heps (R := (1 - c) * subkinkCenter eps)
    (by rw [abs_mul, abs_of_nonneg hX0]; nlinarith [abs_le.mpr ht, hX0])).trans_lt hbd

/-- Moving right-interface uniform convergence `W_ε(X_0 + Y) → W_{0+}(Y)` on any compact `K`. -/
theorem tendstoUniformlyOn_hessianPotential_interface {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun eps Y ↦ hessianPotential eps (subkinkCenter eps + Y))
      interfaceHessianPotential (𝓝[>] 0) K := by
  have hk := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_dimlessKink_right_subkink hK)
  rw [Metric.tendstoUniformlyOn_iff]; intro r hr
  have hlim : Tendsto (fun eps : ℝ ↦ 4 * eps ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id_nhdsGT_zero.pow 2).const_mul 4
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds (half_pos hr)),
    hk (r / 42) (by positivity)] with eps heps heps_bd hχ_bd Y hY
  set a := dimlessKink eps (subkinkCenter eps + Y); set b := elemDimlessKink Y
  have hb0 : 0 ≤ b := by dsimp [b]; rw [elemDimlessKink_def]; positivity
  have hb1 : b ≤ 1 := by
    dsimp [b]; rw [elemDimlessKink_def, one_div]
    exact inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by linarith [Real.exp_pos (-Y)]))
  have ha2 : a ^ 2 ≤ 1 :=
    ((sq_lt_one_iff_abs_lt_one (a := a)).mpr (abs_dimlessKink_lt_one _ _)).le
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  have hsplit : hessianPotential eps (subkinkCenter eps + Y) - interfaceHessianPotential Y =
      -(3 / 4) * ((1 - a ^ 2) * (1 - 5 * a ^ 2) * eps ^ 2 / (1 + eps ^ 2) +
        (a - b) * (a + b) * (4 - 5 * (a ^ 2 + b ^ 2))) := by
    rw [hessianPotential_def, interfaceHessianPotential_def, localizedWell_def]
    change 1 - 3 * (1 - a ^ 2) * (1 + 2 * eps ^ 2 + 5 * a ^ 2) / (4 * (1 + eps ^ 2)) -
      (1 - 3 * (1 - b ^ 2) * (1 + 5 * b ^ 2) / 4) = _
    have hden : 1 + eps ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  have ht1 : |(1 - a ^ 2) * (1 - 5 * a ^ 2) * eps ^ 2 / (1 + eps ^ 2)| ≤ 5 * eps ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + eps ^ 2), abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg eps)]
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    have h1 : |1 - a ^ 2| * |1 - 5 * a ^ 2| * eps ^ 2 ≤ 1 * 5 * eps ^ 2 := by
      gcongr <;> exact abs_le.mpr ⟨by linarith [sq_nonneg a], by linarith [sq_nonneg a]⟩
    nlinarith [sq_nonneg eps]
  have ht2 : |(a - b) * (a + b) * (4 - 5 * (a ^ 2 + b ^ 2))| ≤ 28 * |a - b| := by
    rw [abs_mul, abs_mul]; have ha_abs : |a| ≤ 1 := (abs_dimlessKink_lt_one _ _).le
    have hm : |a - b| * |a + b| * |4 - 5 * (a ^ 2 + b ^ 2)| ≤ |a - b| * 2 * 14 := by
      gcongr
      · exact (abs_add_le a b).trans (by rw [abs_of_nonneg hb0]; linarith)
      · exact abs_le.mpr ⟨by linarith, by linarith [sq_nonneg a, sq_nonneg b]⟩
    linarith
  have hχ_lt := hχ_bd Y hY; rw [Real.dist_eq, abs_sub_comm] at hχ_lt ⊢
  rw [hsplit, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
  linarith [(abs_add_le _ _).trans (add_le_add ht1 ht2), sq_nonneg eps]

/-- Moving left-interface uniform convergence `W_ε(-X_0 + Y) → W_{0+}(-Y)` on any compact `K`. -/
theorem tendstoUniformlyOn_hessianPotential_left_interface {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun eps Y ↦ hessianPotential eps (-subkinkCenter eps + Y))
      (fun Y ↦ interfaceHessianPotential (-Y)) (𝓝[>] 0) K := by
  have hright := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_hessianPotential_interface hK.neg)
  rw [Metric.tendstoUniformlyOn_iff]; intro r hr
  filter_upwards [hright r hr] with eps heps Y hY
  rw [show hessianPotential eps (-subkinkCenter eps + Y) =
    hessianPotential eps (subkinkCenter eps + -Y) by rw [← hessianPotential_neg]; congr 1; ring]
  exact heps (-Y) (neg_mem_neg.mpr hY)

/-! ### 3. Cavity Wavenumbers and Rigorous Dirichlet Counting Law -/

/-- Central cavity wavenumber `ρ(ϖ) = √(ϖ² - 1/4)` (`eq:cavity-q`). -/
noncomputable def cavityWavenumber (varpi : ℝ) : ℝ := Real.sqrt (varpi ^ 2 - 1 / 4)
theorem cavityWavenumber_def (varpi : ℝ) :
    cavityWavenumber varpi = Real.sqrt (varpi ^ 2 - 1 / 4) := by rfl
@[simp] theorem cavityWavenumber_apply (varpi : ℝ) :
    cavityWavenumber varpi = Real.sqrt (varpi ^ 2 - 1 / 4) := by rfl

/-- Outer true-vacuum decay exponent `κ_out(ϖ) = √(1 - ϖ²)`. -/
noncomputable def outerDecayExp (varpi : ℝ) : ℝ := Real.sqrt (1 - varpi ^ 2)
theorem outerDecayExp_def (varpi : ℝ) : outerDecayExp varpi = Real.sqrt (1 - varpi ^ 2) := by rfl
@[simp] theorem outerDecayExp_apply (varpi : ℝ) :
    outerDecayExp varpi = Real.sqrt (1 - varpi ^ 2) := by rfl

/-- Threshold central cavity wavenumber `ρ_* = √3 / 2`. -/
noncomputable def cavityMaxWavenumber : ℝ := Real.sqrt 3 / 2
theorem cavityMaxWavenumber_def : cavityMaxWavenumber = Real.sqrt 3 / 2 := by rfl

/-- Leading cavity bound-state counting formula `N_cav(ε) ≈ ρ_* ℓ_X / π` (`eq:cavity-count`). -/
noncomputable def cavityCountApprox (eps : ℝ) : ℝ :=
  cavityMaxWavenumber * subkinkSep eps / Real.pi
theorem cavityCountApprox_def (eps : ℝ) :
    cavityCountApprox eps = cavityMaxWavenumber * subkinkSep eps / Real.pi := by rfl
@[simp] theorem cavityCountApprox_apply (eps : ℝ) :
    cavityCountApprox eps = cavityMaxWavenumber * subkinkSep eps / Real.pi := by rfl

/-- Asymptotic geometric threshold ratio `exp(-π / (2 √3))` (`eq:threshold-geometric`). -/
noncomputable def thresholdRatioLimit : ℝ := Real.exp (-Real.pi / (2 * Real.sqrt 3))
theorem thresholdRatioLimit_def :
    thresholdRatioLimit = Real.exp (-Real.pi / (2 * Real.sqrt 3)) := by rfl

/-- At continuum threshold `ϖ = 1`, `ρ(1) = ρ_* = √3 / 2`. -/
theorem cavityWavenumber_one : cavityWavenumber 1 = cavityMaxWavenumber := by
  rw [cavityWavenumber_apply, cavityMaxWavenumber_def, one_pow,
    show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Logarithmic expansion `cavityCountApprox eps = (2 √3 / π) log(2 / ε)` (`eq:cavity-count`). -/
theorem cavityCountApprox_eq (eps : ℝ) :
    cavityCountApprox eps = (2 * Real.sqrt 3 / Real.pi) * Real.log (2 / eps) := by
  rw [cavityCountApprox_apply, cavityMaxWavenumber_def, subkinkSep_eq]; ring

/-- Conditional threshold geometric ratio (`eq:threshold-geometric`): if `ε_n > 0` satisfies
`ℓ_X(ε_{n+1}) - ℓ_X(ε_n) → π / ρ_*`, then `ε_{n+1} / ε_n → exp(-π / (2 √3))`. -/
theorem thresholdRatioLimit_eq_subkinkSep_step {ε : ℕ → ℝ} (hpos : ∀ n, 0 < ε n)
    (hstep : Tendsto (fun n ↦ subkinkSep (ε (n + 1)) - subkinkSep (ε n))
      atTop (𝓝 (Real.pi / cavityMaxWavenumber))) :
    Tendsto (fun n ↦ ε (n + 1) / ε n) atTop (𝓝 thresholdRatioLimit) := by
  have hlog : Tendsto (fun n ↦ Real.log (ε (n + 1) / ε n)) atTop
      (𝓝 (-Real.pi / (2 * Real.sqrt 3))) := by
    have hdiv := hstep.neg.div_const 4
    rw [show -(Real.pi / cavityMaxWavenumber) / 4 = -Real.pi / (2 * Real.sqrt 3) by
      rw [cavityMaxWavenumber_def]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]; ring] at hdiv
    refine hdiv.congr fun n ↦ ?_
    rw [subkinkSep_eq, subkinkSep_eq, Real.log_div (hpos _).ne' (hpos _).ne',
      Real.log_div two_ne_zero (hpos _).ne', Real.log_div two_ne_zero (hpos _).ne']; ring
  rw [thresholdRatioLimit_def]
  exact (Real.continuous_exp.continuousAt.tendsto.comp hlog).congr fun n ↦
    Real.exp_log (div_pos (hpos _) (hpos _))

/-- Exact Dirichlet bound-state count on `[-L, L]` below threshold `λ = 1`:
`# {m ≥ 1 | λ_m(W_ε; -L, L) < 1}`. -/
noncomputable def dirichletBoundCount (eps L : ℝ) : ℕ :=
  Nat.card {m : ℕ | 1 ≤ m ∧ ODE.slDirichletEigenvalue (hessianPotential eps) (-L) L m < 1}
theorem dirichletBoundCount_def (eps L : ℝ) : dirichletBoundCount eps L =
    Nat.card {m : ℕ | 1 ≤ m ∧ ODE.slDirichletEigenvalue (hessianPotential eps) (-L) L m < 1} :=
  by rfl

private noncomputable def slAngleDenom' (w s : ℝ) : ℝ := Real.cos s ^ 2 + w ^ 2 * Real.sin s ^ 2

private lemma slAngleDenom'_pos {w : ℝ} (hw : 0 < w) (s : ℝ) : 0 < slAngleDenom' w s := by
  dsimp only [slAngleDenom']
  nlinarith [Real.sin_sq_add_cos_sq s, sq_nonneg (Real.cos s),
    mul_nonneg (sq_nonneg w) (sq_nonneg (Real.sin s)),
    show 0 < Real.cos s ^ 2 + Real.sin s ^ 2 by rw [Real.cos_sq_add_sin_sq]; norm_num]

private noncomputable def rescaledAngle (w u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, w / slAngleDenom' w s

private lemma continuous_rescaledIntegrand {w : ℝ} (hw : 0 < w) :
    Continuous (fun s ↦ w / slAngleDenom' w s) :=
  continuous_const.div ((Real.continuous_cos.pow 2).add
    (continuous_const.mul (Real.continuous_sin.pow 2))) fun s ↦ (slAngleDenom'_pos hw s).ne'

private lemma hasDerivAt_rescaledAngle {w : ℝ} (hw : 0 < w) (u : ℝ) :
    HasDerivAt (rescaledAngle w) (w / slAngleDenom' w u) u :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_rescaledIntegrand hw).intervalIntegrable 0 u)
    ((continuous_rescaledIntegrand hw).stronglyMeasurableAtFilter volume (𝓝 u))
    (continuous_rescaledIntegrand hw).continuousAt

private lemma abs_rescaledAngle_sub_le_pi {w : ℝ} (hw : 0 < w) (u : ℝ) :
    |rescaledAngle w u - u| ≤ Real.pi := by
  let f : ℝ → ℝ := fun s ↦ w / slAngleDenom' w s; have hc := continuous_rescaledIntegrand hw
  have hpi2 : rescaledAngle w (Real.pi / 2) = Real.pi / 2 := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ Real.arctan (w * Real.tan s)) (a := 0) (b := Real.pi / 4) (fun s hs ↦ by
        rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 4)] at hs
        have hcs := (Real.cos_pos_of_mem_Ioo (x := s) ⟨by linarith [hs.1, Real.pi_pos],
          by linarith [hs.2, Real.pi_pos]⟩).ne'
        refine ((Real.hasDerivAt_arctan (w * Real.tan s)).comp s
          ((Real.hasDerivAt_tan hcs).const_mul w)).congr_deriv ?_
        simp only [Real.tan_eq_sin_div_cos, slAngleDenom']; field_simp [hcs])
      (hc.intervalIntegrable 0 (Real.pi / 4))
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ -Real.arctan (Real.cos s / (w * Real.sin s)))
      (a := Real.pi / 4) (b := Real.pi / 2) (fun s hs ↦ by
        rw [uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 4 ≤ Real.pi / 2)] at hs
        have hsn := (Real.sin_pos_of_mem_Ioo (x := s) ⟨by linarith [hs.1, Real.pi_pos],
          by linarith [hs.2, Real.pi_pos]⟩).ne'
        refine ((Real.hasDerivAt_arctan _).comp s ((Real.hasDerivAt_cos s).fun_div
          ((Real.hasDerivAt_sin s).const_mul w) (mul_ne_zero hw.ne' hsn))).fun_neg.congr_deriv ?_
        simp only [slAngleDenom']
        rw [show -Real.sin s * (w * Real.sin s) - Real.cos s * (w * Real.cos s) =
          -w * (Real.sin s ^ 2 + Real.cos s ^ 2) by ring, Real.sin_sq_add_cos_sq s, mul_one]
        field_simp [hw.ne', hsn]; ring) (hc.intervalIntegrable (Real.pi / 4) (Real.pi / 2))
    rw [Real.tan_pi_div_four, Real.tan_zero, mul_one, mul_zero, Real.arctan_zero, sub_zero] at h1
    rw [Real.cos_pi_div_two, zero_div, Real.arctan_zero, neg_zero, zero_sub, neg_neg,
      show Real.cos (Real.pi / 4) / (w * Real.sin (Real.pi / 4)) = w⁻¹ by
        rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
        field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]] at h2
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (hc.intervalIntegrable 0 (Real.pi / 4))
      (hc.intervalIntegrable (Real.pi / 4) (Real.pi / 2))
    change _ + _ = rescaledAngle w (Real.pi / 2) at hadj
    rw [← hadj, h1, h2, Real.arctan_inv_of_pos hw]; ring
  have hpi : rescaledAngle w Real.pi = Real.pi := by
    have hc1 := intervalIntegral.integral_comp_sub_left
      f Real.pi (a := Real.pi / 2) (b := Real.pi)
    rw [sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hc1
    have h2 : (∫ s in (Real.pi / 2)..Real.pi, f s) = rescaledAngle w (Real.pi / 2) := by
      change _ = ∫ s in (0 : ℝ)..(Real.pi / 2), f s; rw [← hc1]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        simp only [f, slAngleDenom', Real.cos_pi_sub, Real.sin_pi_sub, neg_sq]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (hc.intervalIntegrable 0 (Real.pi / 2))
      (hc.intervalIntegrable (Real.pi / 2) Real.pi)
    dsimp only [f] at h2
    change rescaledAngle w (Real.pi / 2) + _ = rescaledAngle w Real.pi at hadj; linarith
  have hadd : ∀ x, rescaledAngle w (x + Real.pi) = rescaledAngle w x + Real.pi := fun x ↦ by
    have hc1 := intervalIntegral.integral_comp_add_right f Real.pi (a := (0 : ℝ)) (b := x)
    rw [zero_add] at hc1
    have hs : (∫ s in Real.pi..(x + Real.pi), f s) = rescaledAngle w x := by
      change _ = ∫ s in (0 : ℝ)..x, f s; rw [← hc1]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        simp only [f, slAngleDenom', Real.cos_add_pi, Real.sin_add_pi, neg_sq]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (hc.intervalIntegrable 0 Real.pi)
      (hc.intervalIntegrable Real.pi (x + Real.pi))
    dsimp only [f] at hs
    change rescaledAngle w Real.pi + _ = rescaledAngle w (x + Real.pi) at hadj; linarith
  have hk_pi : ∀ k : ℤ, rescaledAngle w ((k : ℝ) * Real.pi) = (k : ℝ) * Real.pi := fun k ↦ by
    induction k using Int.induction_on with
    | zero => simp [rescaledAngle]
    | succ n ih => push_cast at ih ⊢; rw [add_one_mul, hadd, ih]
    | pred n ih =>
      have h := hadd (((-n - 1 : ℤ) : ℝ) * Real.pi)
      rw [show ((-n - 1 : ℤ) : ℝ) * Real.pi + Real.pi = ((-n : ℤ) : ℝ) * Real.pi by
        push_cast; ring, ih] at h; push_cast at h ⊢; linarith
  have hmono : StrictMono (rescaledAngle w) := strictMono_of_deriv_pos fun s ↦ by
    rw [(hasDerivAt_rescaledAngle hw s).deriv]; exact div_pos hw (slAngleDenom'_pos hw s)
  let m : ℤ := ⌊u / Real.pi⌋
  have hm_le : (m : ℝ) * Real.pi ≤ u := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le (u / Real.pi))
  have hu_le : u ≤ ((m : ℝ) + 1) * Real.pi :=
    ((div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (u / Real.pi))).le
  have hlo : (m : ℝ) * Real.pi ≤ rescaledAngle w u := by
    simpa only [hk_pi m] using hmono.monotone hm_le
  have hhi : rescaledAngle w u ≤ ((m : ℝ) + 1) * Real.pi := by
    rw [show ((m : ℝ) + 1) * Real.pi = ((m + 1 : ℤ) : ℝ) * Real.pi by push_cast; ring, ← hk_pi]
    exact hmono.monotone (by push_cast; exact hu_le)
  rw [abs_le]; constructor <;> linarith

/-- Uniform upper bound `u_ε(X) ≤ 9 / 2` on the dimensionless localized well. -/
theorem localizedWell_le_nine_halves (eps X : ℝ) : localizedWell eps X ≤ 9 / 2 := by
  rw [localizedWell_def]
  have hchi : dimlessKink eps X ^ 2 ≤ 1 :=
    ((sq_lt_one_iff_abs_lt_one (a := dimlessKink eps X)).mpr (abs_dimlessKink_lt_one _ _)).le
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (dimlessKink eps X)] :
    1 - dimlessKink eps X ^ 2 ≤ 1) (by norm_num : (0 : ℝ) ≤ 3))
    (by linarith [sq_nonneg eps] :
      1 + 2 * eps ^ 2 + 5 * dimlessKink eps X ^ 2 ≤ 6 * (1 + eps ^ 2))
    (by positivity) (by norm_num)
  linarith

/-- Local integrability of `hessianPotential eps` on every compact interval `[a, b]`. -/
theorem integrableOn_hessianPotential (eps a b : ℝ) :
    IntegrableOn (hessianPotential eps) (Icc a b) :=
  (contDiff_hessianPotential eps).continuous.continuousOn.integrableOn_Icc

private lemma localizedWell_tail_exp_bound {eps : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1)
    {R t : ℝ} (_ht : subkinkCenter eps + R ≤ |t|) :
    localizedWell eps t ≤ 6 * Real.exp (-R) * Real.exp (-(|t| - (subkinkCenter eps + R))) := by
  have h1 := abs_hessianPotential_sub_outer_le heps heps1 (R := |t| - subkinkCenter eps)
    (by linarith)
  rw [hessianPotential_def, smallEpsOuterPlateau_def, show 1 - localizedWell eps t - 1 =
    -localizedWell eps t by ring, abs_neg, abs_of_nonneg (localizedWell_nonneg eps t)] at h1
  refine h1.trans_eq ?_; rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Strict lower exponential bound `(2.7)^n < exp n` for `n ≠ 0`. -/
theorem exp_gt_two_seven_pow {n : ℕ} (hn : n ≠ 0) : (2.7 : ℝ) ^ n < Real.exp n := by
  calc (2.7 : ℝ) ^ n < Real.exp 1 ^ n :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) hn
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

private lemma six_exp_neg_three_lt_half : 6 * Real.exp (-3) < 1 / 2 := by
  have h3 : (12 : ℝ) < Real.exp ((3 : ℕ) : ℝ) :=
    lt_trans (by norm_num) (exp_gt_two_seven_pow (n := 3) (by decide))
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_num at h3; linarith

private lemma six_exp_neg_six_lt_one_eighth : 6 * Real.exp (-6) < 1 / 8 := by
  have h6 : (48 : ℝ) < Real.exp ((6 : ℕ) : ℝ) :=
    lt_trans (by norm_num) (exp_gt_two_seven_pow (n := 6) (by decide))
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_num at h6; linarith

private lemma isSturmLiouvilleSolOn_caratheodory {q y y' : ℝ → ℝ} {lam a b : ℝ}
    (hq : ContinuousOn q (Icc a b)) (hsol : ODE.IsCaratheodorySLSolOn q lam a b y y') :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun t ↦ lam - q t) y y' (Icc a b) :=
  ODE.isSturmLiouvilleSolOn_iff.mpr fun t ht ↦ ⟨zero_lt_one,
    by simpa only [div_one] using hsol.hasDerivWithinAt_left ht,
    (hsol.hasDerivWithinAt_right_of_continuousOn hq ht).congr_deriv (by ring)⟩

private lemma isSturmLiouvilleSolOn_tailBarrier {c s : ℝ} (hs : s ^ 2 = 1) :
    let w : ℝ → ℝ := fun t ↦ 1 - 1 / 2 * Real.exp (-(s * t - c))
    let qw : ℝ → ℝ := fun t ↦ 1 / 2 * Real.exp (-(s * t - c)) / w t
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) qw w
      (fun t ↦ s * (1 / 2 * Real.exp (-(s * t - c)))) {t | c ≤ s * t} ∧
      (∀ t ∈ {t | c ≤ s * t}, 1 / 2 ≤ w t ∧ 1 / 2 * Real.exp (-(s * t - c)) ≤ qw t) := by
  intro w qw
  have hpos : ∀ t ∈ {t | c ≤ s * t}, 1 / 2 ≤ w t := fun t ht ↦ by
    have : Real.exp (-(s * t - c)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [show c ≤ s * t from ht])
    dsimp [w]; linarith
  refine ⟨ODE.isSturmLiouvilleSolOn_iff.mpr fun t ht ↦ ?_,
    fun t ht ↦ ⟨hpos t ht, le_div_self (by positivity) (by linarith [hpos t ht])
      (by dsimp [w]; linarith [Real.exp_pos (-(s * t - c))])⟩⟩
  have hw_ne : w t ≠ 0 := (by linarith [hpos t ht] : 0 < w t).ne'
  have hd : HasDerivAt (fun x ↦ 1 / 2 * Real.exp (-(s * x - c)))
      (-s * (1 / 2 * Real.exp (-(s * t - c)))) t :=
    ((((((hasDerivAt_id' t).const_mul s).sub_const c).fun_neg.exp).const_mul
      (1 / 2 : ℝ)).congr_deriv (by ring))
  refine ⟨zero_lt_one, ?_, (hd.const_mul s).hasDerivWithinAt.congr_deriv
      (by dsimp [qw]; field_simp [hw_ne]; rw [hs])⟩
  rw [div_one]; exact (hd.const_sub 1).hasDerivWithinAt.congr_deriv (by ring)

private lemma slPruferPhase_sub_eq_intervalIntegral {q : ℝ → ℝ} {lam a b c d : ℝ}
    (hab : a ≤ b) (hq : IntegrableOn q (Icc a b)) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    ODE.slPruferPhase q lam a b d - ODE.slPruferPhase q lam a b c =
      ∫ t in c..d, (Real.cos (ODE.slPruferPhase q lam a b t) ^ 2 +
        (lam - q t) * Real.sin (ODE.slPruferPhase q lam a b t) ^ 2) := by
  let θ := ODE.slPruferPhase q lam a b; have hθ_c := ODE.continuousOn_slPruferPhase hab hq lam
  have hg : IntegrableOn (fun t ↦ Real.cos (θ t) ^ 2 + (lam - q t) * Real.sin (θ t) ^ 2)
      (Icc a b) := ((Real.continuous_cos.comp_continuousOn hθ_c).pow 2).integrableOn_Icc.add
    (((integrableOn_const (hs := measure_Icc_lt_top.ne)).sub hq).mul_continuousOn
      ((Real.continuous_sin.comp_continuousOn hθ_c).pow 2) isCompact_Icc)
  rw [ODE.slPruferPhase_eq_intervalIntegral hab hq ⟨hac.trans hcd, hdb⟩,
    ODE.slPruferPhase_eq_intervalIntegral hab hq ⟨hac, hcd.trans hdb⟩,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((hg.mono_set (by rw [uIcc_of_le hac]; exact Icc_subset_Icc_right (hcd.trans hdb)))
        |>.intervalIntegrable)
      ((hg.mono_set (by rw [uIcc_of_le hcd]; exact Icc_subset_Icc hac hdb)).intervalIntegrable)]
  ring

private lemma slPruferPhase_monotoneOn {eps a b : ℝ} (hab : a ≤ b) :
    MonotoneOn (ODE.slPruferPhase (hessianPotential eps) 1 a b) (Icc a b) := by
  intro c hc d hd hcd
  have h0 : 0 ≤ ODE.slPruferPhase (hessianPotential eps) 1 a b d -
      ODE.slPruferPhase (hessianPotential eps) 1 a b c := by
    rw [slPruferPhase_sub_eq_intervalIntegral hab (integrableOn_hessianPotential eps a b)
      hc.1 hcd hd.2]
    refine intervalIntegral.integral_nonneg hcd fun t _ ↦ ?_; rw [hessianPotential_def]
    nlinarith [sq_nonneg (Real.cos (ODE.slPruferPhase (hessianPotential eps) 1 a b t)),
      sq_nonneg (Real.sin (ODE.slPruferPhase (hessianPotential eps) 1 a b t)),
      localizedWell_nonneg eps t]
  linarith

private lemma pruferPhase_sub_lt_two_pi_of_barrier {eps a b c d : ℝ} {S_dom : Set ℝ}
    {w w' qw : ℝ → ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hsub_dom : Icc c d ⊆ S_dom) (hqw_cont : ContinuousOn qw (Icc c d))
    (hq_le : ∀ t ∈ Icc c d, localizedWell eps t ≤ qw t)
    (hw_sol : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) qw w w' S_dom)
    (hw_pos : ∀ t ∈ S_dom, 0 < w t) :
    ODE.slPruferPhase (hessianPotential eps) 1 a b d -
      ODE.slPruferPhase (hessianPotential eps) 1 a b c < 2 * Real.pi := by
  by_contra! hge
  have hab : a ≤ b := hac.trans (hcd.trans hdb); have hq := integrableOn_hessianPotential eps a b
  let θ := ODE.slPruferPhase (hessianPotential eps) 1 a b; let k : ℤ := ⌈θ c / Real.pi⌉
  have hk_ge : θ c ≤ (k : ℝ) * Real.pi := (div_le_iff₀ Real.pi_pos).mp (Int.le_ceil _)
  have hk_lt : (k : ℝ) * Real.pi < θ c + Real.pi := by
    have h1 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (θ c / Real.pi)) Real.pi_pos
    rwa [add_mul, div_mul_cancel₀ _ Real.pi_pos.ne', one_mul] at h1
  have hk1_le : ((k + 1 : ℤ) : ℝ) * Real.pi ≤ θ d := by push_cast; linarith
  have hθ_c := (ODE.continuousOn_slPruferPhase hab hq 1).mono (Icc_subset_Icc hac hdb)
  obtain ⟨t₁, ht₁, hθt₁⟩ := intermediate_value_Icc hcd hθ_c
    ⟨hk_ge, by push_cast at hk1_le; linarith [Real.pi_pos]⟩
  obtain ⟨t₂, ht₂, hθt₂⟩ := intermediate_value_Icc hcd hθ_c
    ⟨by push_cast; linarith [Real.pi_pos], hk1_le⟩
  have ht₁₂ : t₁ < t₂ := by
    by_contra! hle
    have hm := slPruferPhase_monotoneOn (eps := eps) hab ⟨hac.trans ht₂.1, ht₂.2.trans hdb⟩
      ⟨hac.trans ht₁.1, ht₁.2.trans hdb⟩ hle
    change θ t₂ ≤ θ t₁ at hm; push_cast at hθt₂; linarith [Real.pi_pos]
  let S := ODE.slFundamentalS (hessianPotential eps) 1 a b
  let S' := ODE.slFundamentalSDeriv (hessianPotential eps) 1 a b
  have hS : ∀ t ∈ Icc c d, ∀ m : ℤ, θ t = (m : ℝ) * Real.pi → S t = 0 := fun t ht m hm ↦ by
    rw [show S t = ODE.slPruferAmp _ 1 a b t * Real.sin (θ t) from
      ODE.slFundamentalS_eq_mul_sin_slPruferPhase hab hq ⟨hac.trans ht.1, ht.2.trans hdb⟩,
      hm, Real.sin_int_mul_pi, mul_zero]
  have hS_sl : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (localizedWell eps) S S' (Icc t₁ t₂) := by
    have hsl := isSturmLiouvilleSolOn_caratheodory
      (contDiff_hessianPotential eps).continuous.continuousOn
      ((ODE.isCaratheodorySLSolOn_slFundamentalS hab hq 1).mono_Icc (hac.trans ht₁.1) ht₁₂.le
        (ht₂.2.trans hdb))
    rwa [show (fun t ↦ 1 - hessianPotential eps t) = localizedWell eps by
      ext t; rw [hessianPotential_def]; ring] at hsl
  have hSne : ∃ t ∈ Icc t₁ t₂, S t ≠ 0 := by
    by_contra! hall
    have hS't₁ : S' t₁ = 0 := (uniqueDiffOn_Icc ht₁₂ t₁ (left_mem_Icc.mpr ht₁₂.le)).eq_deriv _
      (by simpa only [div_one] using hS_sl.hasDerivWithinAt_left (left_mem_Icc.mpr ht₁₂.le))
      ((hasDerivWithinAt_const t₁ (Icc t₁ t₂) (0 : ℝ)).congr (fun x hx ↦ hall x hx)
        (hS t₁ ht₁ k hθt₁))
    have h1 := (ODE.eqOn_zero_of_isCaratheodorySLSolOn
      (ODE.isCaratheodorySLSolOn_slFundamentalS hab hq 1)
      ⟨hac.trans ht₁.1, ht₁₂.le.trans (ht₂.2.trans hdb)⟩ (hS t₁ ht₁ k hθt₁) hS't₁).2
      (left_mem_Icc.mpr hab)
    simp at h1
  obtain ⟨z, hz, hz0⟩ := ODE.exists_mem_Ioo_eq_zero_of_ne_zero_endpoint ht₁₂ continuousOn_const
    (contDiff_localizedWell eps).continuous.continuousOn continuousOn_const
    (hqw_cont.mono (Icc_subset_Icc ht₁.1 ht₂.2)) (fun _ _ ↦ le_rfl)
    (fun t ht ↦ hq_le t ⟨ht₁.1.trans ht.1, ht.2.trans ht₂.2⟩)
    hS_sl (hw_sol.mono fun t ht ↦ hsub_dom ⟨ht₁.1.trans ht.1, ht.2.trans ht₂.2⟩)
    (hS t₁ ht₁ k hθt₁) (hS t₂ ht₂ (k + 1) hθt₂) hSne
    (Or.inl (hw_pos t₁ (hsub_dom ht₁)).ne')
  exact (hw_pos z (hsub_dom ⟨ht₁.1.trans hz.1.le, hz.2.le.trans ht₂.2⟩)).ne' hz0

private lemma pruferPhase_tail_barrier_lt {eps a b c d s : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1)
    (hs : s ^ 2 = 1) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hdom : ∀ t ∈ Icc c d, subkinkCenter eps + 3 ≤ s * t) :
    ODE.slPruferPhase (hessianPotential eps) 1 a b d -
      ODE.slPruferPhase (hessianPotential eps) 1 a b c < 2 * Real.pi := by
  obtain ⟨hw_sol, hw_bd⟩ := isSturmLiouvilleSolOn_tailBarrier (c := subkinkCenter eps + 3) hs
  have hX0_nn := subkinkCenter_nonneg heps (by linarith)
  refine pruferPhase_sub_lt_two_pi_of_barrier (eps := eps) hac hcd hdb (fun t ht ↦ hdom t ht)
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦
      by linarith [(hw_bd t (hdom t ht)).1]) (fun t ht ↦ ?_) hw_sol
    fun t ht ↦ by linarith [(hw_bd t ht).1]
  have hs_abs : |s| = 1 := by rw [← sq_abs] at hs; nlinarith [abs_nonneg s]
  have habs_t : |t| = s * t := by
    rw [← one_mul |t|, ← hs_abs, ← abs_mul, abs_of_nonneg (by linarith [hdom t ht])]
  have hlt := localizedWell_tail_exp_bound heps heps1 (R := 3) (t := t) (by linarith [hdom t ht])
  rw [habs_t] at hlt
  exact (hlt.trans (mul_le_mul_of_nonneg_right six_exp_neg_three_lt_half.le
    (Real.exp_pos _).le)).trans (hw_bd t (hdom t ht)).2

/-- Tail Prüfer-phase increment `< 2 * π` on `[c, d]` when `subkinkCenter eps + 3 ≤ c`. -/
theorem pruferPhase_tail_sub_lt_two_pi_right {eps a b c d : ℝ} (heps : 0 < eps)
    (heps1 : eps ≤ 1) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hc : subkinkCenter eps + 3 ≤ c) :
    ODE.slPruferPhase (hessianPotential eps) 1 a b d -
      ODE.slPruferPhase (hessianPotential eps) 1 a b c < 2 * Real.pi :=
  pruferPhase_tail_barrier_lt heps heps1 (s := 1) (by norm_num) hac hcd hdb fun t ht ↦ by
    rw [one_mul]; exact hc.trans ht.1

private lemma pruferPhase_tail_lt_two_pi_left {eps a b d : ℝ} (heps : 0 < eps)
    (heps1 : eps ≤ 1) (had : a ≤ d) (hdb : d ≤ b) (hd : d ≤ -(subkinkCenter eps + 3)) :
    ODE.slPruferPhase (hessianPotential eps) 1 a b d < 2 * Real.pi := by
  have h := pruferPhase_tail_barrier_lt heps heps1 (s := -1) (by norm_num) le_rfl had hdb
    fun t ht ↦ by linarith [ht.2.trans hd]
  rwa [ODE.slPruferPhase_initial, sub_zero] at h

/-- Exact Prüfer-phase sandwich `Θ / π - 1 ≤ dirichletBoundCount eps L < Θ / π` (`0 < L`). -/
theorem dirichletBoundCount_bounds {eps L : ℝ} (hL : 0 < L) :
    let Θ := ODE.slPruferPhase (hessianPotential eps) 1 (-L) L L
    Θ / Real.pi - 1 ≤ (dirichletBoundCount eps L : ℝ) ∧
      (dirichletBoundCount eps L : ℝ) < Θ / Real.pi := by
  intro Θ; have hab : -L < L := by linarith
  have hq := integrableOn_hessianPotential eps (-L) L
  have hΘ_pos : 0 < Θ := ODE.slPruferPhase_pos_of_mem_Ioc hq ⟨hab, le_rfl⟩
  have hceil : 1 ≤ ⌈Θ / Real.pi⌉₊ := Nat.ceil_pos.mpr (div_pos hΘ_pos Real.pi_pos)
  have hset : {m : ℕ | 1 ≤ m ∧ ODE.slDirichletEigenvalue (hessianPotential eps) (-L) L m < 1} =
      ↑(Finset.Ico 1 ⌈Θ / Real.pi⌉₊) := by
    ext m; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ico]
    exact and_congr_right fun hm ↦ by
      rw [← ODE.nat_mul_pi_lt_slPruferPhase_terminal_iff_slDirichletEigenvalue_lt hab hq hm,
        ← lt_div_iff₀ Real.pi_pos, Nat.lt_ceil]
  rw [dirichletBoundCount_def, hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_Ico,
    Nat.cast_sub hceil, Nat.cast_one]
  exact ⟨by linarith [Nat.le_ceil (Θ / Real.pi)],
    by linarith [Nat.ceil_lt_add_one (div_pos hΘ_pos Real.pi_pos).le]⟩

private lemma integral_Ici_one_add_mul_exp (c : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (1 + (t - c)) * Real.exp (-(t - c))) (Ici c) ∧
      ∫ t in Ici c, (1 + (t - c)) * Real.exp (-(t - c)) = 2 := by
  let F : ℝ → ℝ := fun t ↦ -(2 + (t - c)) * Real.exp (-(t - c))
  have hd : ∀ t : ℝ, HasDerivAt F ((1 + (t - c)) * Real.exp (-(t - c))) t := fun t ↦
    ((((hasDerivAt_id' t).sub_const c).const_add 2).fun_neg.fun_mul
      ((hasDerivAt_id' t).sub_const c).fun_neg.exp).congr_deriv (by ring)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hp : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (𝓝 0) := by
      simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h0 : Tendsto (fun t : ℝ ↦ -Real.exp c * (t * Real.exp (-t) + (2 - c) * Real.exp (-t)))
        atTop (𝓝 0) := by
      simpa using (hp.add ((Real.tendsto_exp_atBot.comp
        tendsto_neg_atTop_atBot).const_mul (2 - c))).const_mul (-Real.exp c)
    exact h0.congr fun t ↦ by
      dsimp only [F]; rw [show -(t - c) = c + -t by ring, Real.exp_add]; ring
  have hint := integrableOn_Ioi_deriv_of_nonneg' (a := c) (fun t _ ↦ hd t)
    (fun t (ht : c < t) ↦ mul_nonneg (by linarith) (Real.exp_pos _).le) hlim
  refine ⟨hint.congr_set_ae Ioi_ae_eq_Ici.symm, ?_⟩
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hd t) hint hlim]
  dsimp only [F]; simp

private lemma integral_Ici_exp_neg_sub (c x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(t - c))) (Ici x) ∧
      ∫ t in Ici x, Real.exp (-(t - c)) = Real.exp (-(x - c)) := by
  rw [show (fun t : ℝ ↦ Real.exp (-(t - c))) = fun t ↦ Real.exp c * Real.exp (-t) from
    funext fun t ↦ by rw [show -(t - c) = c + -t by ring, Real.exp_add],
    integral_Ici_eq_integral_Ioi]
  refine ⟨(integrableOn_exp_neg_Ioi x).congr_set_ae Ioi_ae_eq_Ici.symm |>.const_mul _, ?_⟩
  rw [integral_const_mul, integral_exp_neg_Ioi, ← Real.exp_add]; congr 1; ring

private lemma integral_Ici_abs_le_of_exp_bound {f : ℝ → ℝ} {c x M : ℝ}
    (hf_c : Continuous f) (hbd : ∀ r ≥ x, |f r| ≤ M * Real.exp (-(r - c))) :
    IntegrableOn f (Ici x) ∧ ∫ r in Ici x, |f r| ≤ M * Real.exp (-(x - c)) := by
  have hexp := integral_Ici_exp_neg_sub c x
  have hint : IntegrableOn f (Ici x) := (hexp.1.const_mul M).mono'
    (hf_c.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
    (by filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr; simpa using hbd r hr)
  have hmono := integral_mono_ae hint.abs (hexp.1.const_mul M)
    (by filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr; exact hbd r hr)
  rw [integral_const_mul, hexp.2] at hmono; exact ⟨hint, hmono⟩

private lemma localizedWell_tail_moment_le {eps : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1) :
    let L_out := subkinkCenter eps + 6
    IntegrableOn (fun t ↦ (1 + (t - L_out)) * localizedWell eps t) (Ici L_out) ∧
      (∫ t in Ici L_out, (1 + (t - L_out)) * localizedWell eps t) ≤ 1 / 4 := by
  intro L_out; have hX0_nn := subkinkCenter_nonneg heps (by linarith)
  have hshift := integral_Ici_one_add_mul_exp L_out
  have hmom : ∀ t ≥ L_out, (1 + (t - L_out)) * localizedWell eps t ≤
      6 * Real.exp (-6) * ((1 + (t - L_out)) * Real.exp (-(t - L_out))) := fun t ht ↦ by
    have h1 := localizedWell_tail_exp_bound heps heps1 (R := 6) (t := t)
      (by rw [abs_of_nonneg (by linarith)]; linarith)
    rw [abs_of_nonneg (by linarith)] at h1
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + (t - L_out))]
  have hint : IntegrableOn (fun t ↦ (1 + (t - L_out)) * localizedWell eps t) (Ici L_out) := by
    refine (hshift.1.const_mul (6 * Real.exp (-6))).mono'
      (((continuous_const.add (continuous_id.sub continuous_const)).mul
        (contDiff_localizedWell eps).continuous).aestronglyMeasurable.mono_measure
          Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : L_out ≤ t)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (localizedWell_nonneg eps t))]
    exact hmom t ht
  have hle := setIntegral_mono_on hint (hshift.1.const_mul (6 * Real.exp (-6)))
    measurableSet_Ici fun t ht ↦ hmom t ht
  rw [integral_const_mul, hshift.2] at hle
  exact ⟨hint, by nlinarith [six_exp_neg_six_lt_one_eighth]⟩

/-- First-moment integrability of `|localizedWell eps|` on `[0, ∞)` (`0 < eps`). -/
theorem localizedWell_first_moment_Ici {eps : ℝ} (heps : 0 < eps) :
    IntegrableOn (fun x ↦ (1 + x) * |localizedWell eps x|) (Ici 0) := by
  have hint0 : IntegrableOn (fun t : ℝ ↦ (1 + t) * Real.exp (-t)) (Ici 0) := by
    simpa only [sub_zero] using (integral_Ici_one_add_mul_exp 0).1
  refine (hint0.const_mul (6 * (3 + eps ^ 2) / eps ^ 2)).mono'
    (((continuous_const.add continuous_id).mul
      (contDiff_localizedWell eps).continuous.abs).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 0 ≤ x)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (abs_nonneg _)),
    abs_of_nonneg (localizedWell_nonneg eps x)]
  have hbd := localizedWell_le_exp heps x; rw [abs_of_nonneg hx] at hbd
  exact (mul_le_mul_of_nonneg_left hbd (by linarith)).trans_eq (by ring)

/-- Quantitative tail derivative and oscillation estimates on `[subkinkCenter eps + 6, ∞)` for
convergent zero-energy solutions `u'' + u_ε u = 0`. -/
theorem tail_integral_rep {eps : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hode : ∀ x, deriv (deriv u) x + localizedWell eps x * u x = 0)
    (hlim' : Tendsto (deriv u) atTop (𝓝 0)) {L : ℝ} (hlim : Tendsto u atTop (𝓝 L)) :
    let L_out := subkinkCenter eps + 6; let S := ⨆ s : Ici L_out, |u s.1|
    0 ≤ S ∧ (∀ r ≥ L_out, |deriv u r| ≤ 6 * Real.exp (-6) * S * Real.exp (-(r - L_out))) ∧
      ∀ x ≥ L_out, |u x - L| ≤ 1 / 8 * S := by
  intro L_out S; have hX0_nn := subkinkCenter_nonneg heps (by linarith)
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hlim 1 one_pos
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := L_out)
    (b := max R₀ L_out)).exists_bound_of_continuousOn hu.continuous.continuousOn
  have hbdd : BddAbove (range fun s : Ici L_out ↦ |u s.1|) := by
    refine ⟨max M₀ (|L| + 1), ?_⟩; rintro _ ⟨s, rfl⟩
    rcases le_or_gt s.1 (max R₀ L_out) with hs | hs
    · exact (by simpa [Real.norm_eq_abs] using hM₀ s.1 ⟨s.2, hs⟩ : |u s.1| ≤ M₀).trans
        (le_max_left _ _)
    · have hd := hR₀ s.1 ((le_max_left R₀ L_out).trans hs.le); rw [Real.dist_eq] at hd
      exact (by linarith [abs_sub_abs_le_abs_sub (u s.1) L] : |u s.1| ≤ |L| + 1).trans
        (le_max_right _ _)
  have hle_S : ∀ s ≥ L_out, |u s| ≤ S := fun s hs ↦ le_ciSup hbdd ⟨s, hs⟩
  have hS_nn : 0 ≤ S := (abs_nonneg (u L_out)).trans (hle_S L_out le_rfl)
  have hu'_bd : ∀ r ≥ L_out, |deriv u r| ≤ 6 * Real.exp (-6) * S * Real.exp (-(r - L_out)) :=
    fun r hr ↦ by
      obtain ⟨hint, hile⟩ := integral_Ici_abs_le_of_exp_bound
        (f := fun s ↦ localizedWell eps s * u s) (c := L_out) (x := r)
        (M := 6 * Real.exp (-6) * S)
        ((contDiff_localizedWell eps).continuous.mul hu.continuous) fun s hs ↦ by
          have ht := localizedWell_tail_exp_bound heps heps1 (R := 6) (t := s)
            (by rw [abs_of_nonneg (by linarith)]; linarith)
          rw [abs_of_nonneg (by linarith)] at ht
          rw [abs_mul, abs_of_nonneg (localizedWell_nonneg eps s)]
          exact (mul_le_mul ht (hle_S s (hr.trans hs)) (abs_nonneg _) (by positivity)).trans_eq
            (by ring)
      have h0 := integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ ↦
        (hu.differentiable_deriv_two s).hasDerivAt.fun_neg.congr_deriv (by linarith [hode s]))
        (hint.mono_set Ioi_subset_Ici_self) hlim'.neg
      rw [← integral_Ici_eq_integral_Ioi, neg_zero, zero_sub, neg_neg] at h0; rw [← h0]
      exact abs_integral_le_integral_abs.trans hile
  refine ⟨hS_nn, hu'_bd, fun x hx ↦ ?_⟩
  obtain ⟨hint, hile⟩ := integral_Ici_abs_le_of_exp_bound (f := deriv u) (c := L_out) (x := x)
    (M := 6 * Real.exp (-6) * S) ((contDiff_succ_iff_deriv (n := 1)).mp hu).2.2.continuous
    fun r hr ↦ hu'_bd r (hx.trans hr)
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun r _ ↦ (hu.differentiable (by norm_num) r).hasDerivAt)
    (hint.mono_set Ioi_subset_Ici_self) hlim
  rw [← integral_Ici_eq_integral_Ioi] at hval
  have h1 : |u x - L| ≤ 6 * Real.exp (-6) * S * Real.exp (-(x - L_out)) := by
    rw [← abs_neg, show -(u x - L) = L - u x by ring, ← hval]
    exact abs_integral_le_integral_abs.trans hile
  have h2 := mul_le_of_le_one_right
    (mul_nonneg (by positivity : 0 ≤ 6 * Real.exp (-6)) hS_nn)
    (Real.exp_le_one_iff.mpr (by linarith : -(x - L_out) ≤ 0))
  nlinarith [h1, h2, six_exp_neg_six_lt_one_eighth, hS_nn]

/-- Unit-mass specialization `vacuumMass 1 (1 / √2) = 1`. -/
theorem vacuumMass_unit : vacuumMass 1 (1 / Real.sqrt 2) = 1 := by
  rw [vacuumMass_def, mul_one]; exact mul_one_div_cancel (Real.sqrt_ne_zero'.mpr (by norm_num))

/-- Unit-mass dimensional localized well equals `localizedWell eps`. -/
theorem dimLocalizedWell_unit (eps : ℝ) :
    dimLocalizedWell 1 (1 / Real.sqrt 2) eps = localizedWell eps := by
  ext x; rw [dimLocalizedWell_def, vacuumMass_unit, one_pow, one_mul, one_mul]

/-- Any `C²` zero-energy solution `u'' + u_ε u = 0` (`0 < eps ≤ 1`) decaying to `0` at `+∞`
with `u' → 0` must vanish at the origin together with its derivative. -/
theorem eq_zero_of_tendsto_zero {eps : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hode : ∀ x, deriv (deriv u) x + localizedWell eps x * u x = 0)
    (hlim' : Tendsto (deriv u) atTop (𝓝 0)) (hlim : Tendsto u atTop (𝓝 0)) :
    u 0 = 0 ∧ deriv u 0 = 0 := by
  let L_out := subkinkCenter eps + 6; have hX0_nn := subkinkCenter_nonneg heps (by linarith)
  obtain ⟨_, _, hrep⟩ := tail_integral_rep heps heps1 hu hode hlim' hlim
  have hS0 : (⨆ s : Ici L_out, |u s.1|) = 0 := by
    have : (⨆ s : Ici L_out, |u s.1|) ≤ 1 / 8 * ⨆ s : Ici L_out, |u s.1| :=
      ciSup_le fun s ↦ by simpa [sub_zero] using hrep s.1 s.2
    linarith
  have htail : ∀ t ≥ L_out, u t = 0 := fun t ht ↦ by
    have h := hrep t ht; rw [sub_zero, hS0, mul_zero] at h; exact abs_nonpos_iff.mp h
  have hsl : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (localizedWell eps) u (deriv u)
      (Icc 0 (L_out + 1)) := ODE.isSturmLiouvilleSolOn_iff.mpr fun t _ ↦ ⟨zero_lt_one,
    by simpa only [div_one] using (hu.differentiable (by norm_num) t).hasDerivAt.hasDerivWithinAt,
    (hu.differentiable_deriv_two t).hasDerivAt.hasDerivWithinAt.congr_deriv
      (by linarith [hode t])⟩
  have hu'_L : deriv u L_out = 0 := by
    have hd0 := (hasDerivWithinAt_const L_out (Ici L_out) (0 : ℝ)).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall htail) (htail L_out le_rfl)
    rw [← ((hu.differentiable (by norm_num) L_out).hasDerivAt.hasDerivWithinAt (s := Ici
      L_out)).derivWithin (uniqueDiffWithinAt_Ici L_out),
      hd0.derivWithin (uniqueDiffWithinAt_Ici L_out)]
  exact ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const
    (contDiff_localizedWell eps).continuous.continuousOn hsl ⟨by dsimp [L_out]; linarith,
      by linarith⟩ (htail L_out le_rfl) hu'_L 0 ⟨le_rfl, by dsimp [L_out]; linarith⟩

/-- A continuous function converging to a nonzero limit at `+∞` is not in `L²(ℝ)`. -/
theorem not_memLp_of_tendsto_ne_zero {u : ℝ → ℝ} (hc : Continuous u) {L : ℝ}
    (hlim : Tendsto u atTop (𝓝 L)) (hL : L ≠ 0) : ¬MemLp u 2 volume := by
  intro hmem; have hpos : 0 < |L| / 2 := by positivity
  obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp hlim (|L| / 2) hpos
  have hconst : IntegrableOn (fun _ : ℝ ↦ (|L| / 2) ^ 2) (Ici X₀) := by
    refine ((memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mp hmem).integrableOn.mono'
      continuous_const.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : X₀ ≤ x)
    have hd := hX₀ x hx; rw [Real.dist_eq] at hd
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa [sq_abs] using pow_le_pow_left₀ hpos.le
      (by linarith [abs_sub_abs_le_abs_sub L (u x), abs_sub_comm L (u x)] : |L| / 2 ≤ |u x|) 2
  rw [integrableOn_const_iff, Real.volume_Ici] at hconst
  rcases hconst with h | h
  · rw [eNorm_eq_zero] at h; exact (pow_pos hpos 2).ne' h
  · exact lt_irrefl (⊤ : ENNReal) h

/-- Positive threshold tail solution `y₀` (`eq:cavity-count` stabilization): for `0 < eps ≤ 1`
and `L_out = subkinkCenter eps + 6`, `∫_{L_out}^∞ (1 + (t - L_out)) u_ε(t) dt ≤ 1/2` and there
exists a `C²` threshold solution `y₀'' + u_ε y₀ = 0` with `y₀ → 1`, `y₀' → 0`, and `1/2 ≤ y₀` on
`[L_out, ∞)`. -/
theorem exists_threshold_tail_pos_sol {eps : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1) :
    let L_out := subkinkCenter eps + 6
    (∫ t in Ici L_out, (1 + (t - L_out)) * localizedWell eps t) ≤ 1 / 2 ∧
      ∃ y₀ : ℝ → ℝ, ContDiff ℝ 2 y₀ ∧
        (∀ x, deriv (deriv y₀) x + localizedWell eps x * y₀ x = 0) ∧
        Tendsto (deriv y₀) atTop (𝓝 0) ∧ Tendsto y₀ atTop (𝓝 1) ∧
        ∀ t ≥ L_out, 1 / 2 ≤ y₀ t := by
  intro L_out; obtain ⟨_, hmom_le⟩ := localizedWell_tail_moment_le heps heps1
  refine ⟨by linarith, ?_⟩
  let v0 : ℝ := 1 / Real.sqrt 2; have hv0 : 0 < v0 := by positivity
  let y₁ := evenBoundMode 1 v0 eps 0; let y₂ := oddBoundMode 1 v0 eps 0
  have hy₁_cd : ContDiff ℝ 2 y₁ := (contDiff_evenBoundMode 1 v0 heps.ne' 0).of_le (by simp)
  have hy₂_cd : ContDiff ℝ 2 y₂ := (contDiff_oddBoundMode 1 v0 heps.ne' 0).of_le (by simp)
  have hy₁_ode : ∀ x, deriv (deriv y₁) x + localizedWell eps x * y₁ x = 0 := fun x ↦ by
    have h := deriv_deriv_evenBoundMode_sub zero_lt_one hv0 heps 0 x
    rw [vacuumMass_unit, dimLocalizedWell_unit] at h; linarith
  have hy₂_ode : ∀ x, deriv (deriv y₂) x + localizedWell eps x * y₂ x = 0 := fun x ↦ by
    have h := deriv_deriv_oddBoundMode_sub zero_lt_one hv0 heps 0 x
    rw [vacuumMass_unit, dimLocalizedWell_unit] at h; linarith
  have hq_c := (contDiff_localizedWell eps).continuous
  have hq_m := localizedWell_first_moment_Ici heps
  obtain ⟨s₁, hs₁, _⟩ := ODE.existsUnique_zero_energy_slope hq_c hq_m hy₁_cd hy₁_ode
  obtain ⟨s₂, hs₂, _⟩ := ODE.existsUnique_zero_energy_slope hq_c hq_m hy₂_cd hy₂_ode
  have hs_ne : s₁ ≠ 0 ∨ s₂ ≠ 0 := by
    by_contra! h0
    obtain ⟨c₁, hc₁, _⟩ := ODE.existsUnique_zero_energy_limit_of_bddAbove hq_c hq_m hy₁_cd hy₁_ode
      ((ODE.bddAbove_abs_iff_tendsto_deriv_zero_energy hq_c hq_m hy₁_cd hy₁_ode).mpr (h0.1 ▸ hs₁))
    obtain ⟨c₂, hc₂, _⟩ := ODE.existsUnique_zero_energy_limit_of_bddAbove hq_c hq_m hy₂_cd hy₂_ode
      ((ODE.bddAbove_abs_iff_tendsto_deriv_zero_energy hq_c hq_m hy₂_cd hy₂_ode).mpr (h0.2 ▸ hs₂))
    have h01 := tendsto_nhds_unique (tendsto_const_nhds.congr fun x ↦
      (scalarWronskian_evenBoundMode_oddBoundMode zero_lt_one hv0 heps 0 x).symm)
      (by simpa only [TauCeti.scalarWronskian_def] using
        (hc₁.mul (h0.2 ▸ hs₂)).sub ((h0.1 ▸ hs₁).mul hc₂) :
        Tendsto (fun x ↦ TauCeti.scalarWronskian y₁ (deriv y₁) y₂ (deriv y₂) x) atTop
          (𝓝 (c₁ * 0 - 0 * c₂)))
    norm_num at h01
  let y : ℝ → ℝ := fun x ↦ s₂ * y₁ x - s₁ * y₂ x
  have hy_cd : ContDiff ℝ 2 y := (contDiff_const.mul hy₁_cd).sub (contDiff_const.mul hy₂_cd)
  have hy_d : ∀ x, deriv y x = s₂ * deriv y₁ x - s₁ * deriv y₂ x := fun x ↦
    (((hy₁_cd.differentiable (by norm_num) x).hasDerivAt.const_mul s₂).sub
      ((hy₂_cd.differentiable (by norm_num) x).hasDerivAt.const_mul s₁)).deriv
  have hy_ode : ∀ x, deriv (deriv y) x + localizedWell eps x * y x = 0 := fun x ↦ by
    have hd2 : deriv (deriv y) x = s₂ * deriv (deriv y₁) x - s₁ * deriv (deriv y₂) x := by
      rw [funext hy_d]; exact (((hy₁_cd.differentiable_deriv_two x).hasDerivAt.const_mul s₂).sub
        ((hy₂_cd.differentiable_deriv_two x).hasDerivAt.const_mul s₁)).deriv
    rw [hd2]; linear_combination s₂ * hy₁_ode x - s₁ * hy₂_ode x
  have hy_sl : Tendsto (deriv y) atTop (𝓝 0) := by
    have h := (hs₁.const_mul s₂).sub (hs₂.const_mul s₁)
    rw [mul_comm s₂ s₁, sub_self] at h; exact h.congr fun x ↦ (hy_d x).symm
  obtain ⟨c, hc, _⟩ := ODE.existsUnique_zero_energy_limit_of_bddAbove hq_c hq_m hy_cd hy_ode
    ((ODE.bddAbove_abs_iff_tendsto_deriv_zero_energy hq_c hq_m hy_cd hy_ode).mpr hy_sl)
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    obtain ⟨hz1, hz2⟩ := eq_zero_of_tendsto_zero heps heps1 hy_cd hy_ode hy_sl (hc0 ▸ hc)
    have hy0_v : y 0 = s₂ := by
      dsimp [y, y₁, y₂]; rw [evenBoundMode_zero, oddBoundMode_zero]; ring
    have hy'0_v : deriv y 0 = -s₁ := by
      rw [hy_d, deriv_evenBoundMode_zero, deriv_oddBoundMode_zero zero_lt_one hv0.ne' eps 0]; ring
    rcases hs_ne with h | h <;> exact h (by linarith)
  let y₀ : ℝ → ℝ := fun x ↦ c⁻¹ * y x
  have hy₀_cd : ContDiff ℝ 2 y₀ := contDiff_const.mul hy_cd
  have hy₀_d : ∀ x, deriv y₀ x = c⁻¹ * deriv y x := fun x ↦
    ((hy_cd.differentiable (by norm_num) x).hasDerivAt.const_mul c⁻¹).deriv
  have hy₀_ode : ∀ x, deriv (deriv y₀) x + localizedWell eps x * y₀ x = 0 := fun x ↦ by
    have hd2 : deriv (deriv y₀) x = c⁻¹ * deriv (deriv y) x := by
      rw [funext hy₀_d]; exact ((hy_cd.differentiable_deriv_two x).hasDerivAt.const_mul c⁻¹).deriv
    rw [hd2]; dsimp only [y₀]; linear_combination c⁻¹ * hy_ode x
  have hy₀_lim : Tendsto y₀ atTop (𝓝 1) := by simpa [inv_mul_cancel₀ hc_ne] using hc.const_mul c⁻¹
  have hy₀_sl : Tendsto (deriv y₀) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hy_sl.const_mul c⁻¹).congr fun x ↦ (hy₀_d x).symm
  obtain ⟨_, _, hrep0⟩ := tail_integral_rep heps heps1 hy₀_cd hy₀_ode hy₀_sl hy₀_lim
  let S₀ := ⨆ s : Ici L_out, |y₀ s.1|
  have hS₀_le : S₀ ≤ 8 / 7 := by
    have hsup : S₀ ≤ 1 + 1 / 8 * S₀ := ciSup_le fun s ↦ by
      have h1 := hrep0 s.1 s.2; have h2 := abs_sub_abs_le_abs_sub (y₀ s.1) 1
      rw [abs_one] at h2; linarith
    linarith
  refine ⟨y₀, hy₀_cd, hy₀_ode, hy₀_sl, hy₀_lim, fun t ht ↦ ?_⟩
  linarith [abs_le.mp ((hrep0 t ht).trans (by change 1 / 8 * S₀ ≤ 1 / 7; linarith [hS₀_le]))]

private lemma hasDeriv_slPruferPhase_of_continuous {q : ℝ → ℝ} {lam a b : ℝ}
    (hab : a < b) (hq : ContinuousOn q (Icc a b)) :
    (∀ t ∈ Ico a b, HasDerivWithinAt (ODE.slPruferPhase q lam a b)
      (Real.cos (ODE.slPruferPhase q lam a b t) ^ 2 +
        (lam - q t) * Real.sin (ODE.slPruferPhase q lam a b t) ^ 2) (Ici t) t) ∧
    (∀ t ∈ Ioo a b, HasDerivAt (ODE.slPruferPhase q lam a b)
      (Real.cos (ODE.slPruferPhase q lam a b t) ^ 2 +
        (lam - q t) * Real.sin (ODE.slPruferPhase q lam a b t) ^ 2) t) := by
  let θ := ODE.slPruferPhase q lam a b
  have hq_int : IntegrableOn q (Icc a b) := hq.integrableOn_Icc
  have hθ_c := ODE.continuousOn_slPruferPhase hab.le hq_int lam
  have hg_c : ContinuousOn (fun t ↦ Real.cos (θ t) ^ 2 + (lam - q t) * Real.sin (θ t) ^ 2)
      (Icc a b) := ((Real.continuous_cos.comp_continuousOn hθ_c).pow 2).add
    ((continuousOn_const.sub hq).mul ((Real.continuous_sin.comp_continuousOn hθ_c).pow 2))
  have hd_Icc : ∀ t ∈ Icc a b, HasDerivWithinAt θ
      (Real.cos (θ t) ^ 2 + (lam - q t) * Real.sin (θ t) ^ 2) (Icc a b) t := fun t ht ↦
    have : Fact (t ∈ Icc a b) := ⟨ht⟩
    (intervalIntegral.integral_hasDerivWithinAt_right
      ((hg_c.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      (hg_c.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc t)
      (hg_c t ht)).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun _ hx ↦ ODE.slPruferPhase_eq_intervalIntegral hab.le
        hq_int hx) (ODE.slPruferPhase_eq_intervalIntegral hab.le hq_int ht)
  exact ⟨fun t ht ↦ (hd_Icc t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)),
    fun t ht ↦ (hd_Icc t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

private lemma slPruferPhase_Icc_le_add_const {eps a₁ b₁ a₂ b₂ c₀ d₀ C : ℝ}
    (ha₁ : a₁ ≤ c₀) (hcd : c₀ < d₀) (hb₁ : d₀ ≤ b₁) (ha₂ : a₂ ≤ c₀) (hb₂ : d₀ ≤ b₂)
    (hcos : ∀ u, Real.cos (u + C) ^ 2 = Real.cos u ^ 2)
    (hsin : ∀ u, Real.sin (u + C) ^ 2 = Real.sin u ^ 2)
    (hinit : ODE.slPruferPhase (hessianPotential eps) 1 a₁ b₁ c₀ ≤
      ODE.slPruferPhase (hessianPotential eps) 1 a₂ b₂ c₀ + C) :
    ODE.slPruferPhase (hessianPotential eps) 1 a₁ b₁ d₀ ≤
      ODE.slPruferPhase (hessianPotential eps) 1 a₂ b₂ d₀ + C := by
  have hcW : Continuous (hessianPotential eps) := (contDiff_hessianPotential eps).continuous
  have h1 := hasDeriv_slPruferPhase_of_continuous (lam := 1)
    (by linarith : a₁ < b₁) hcW.continuousOn
  have h2 := hasDeriv_slPruferPhase_of_continuous (lam := 1)
    (by linarith : a₂ < b₂) hcW.continuousOn
  exact ODE.prufer_phase_le (p₁ := fun _ ↦ 1) (p₂ := fun _ ↦ 1)
    (q₁ := fun t ↦ 1 - hessianPotential eps t) (q₂ := fun t ↦ 1 - hessianPotential eps t)
    continuousOn_const (continuousOn_const.sub hcW.continuousOn) (fun _ _ ↦ zero_lt_one)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    ((ODE.continuousOn_slPruferPhase (by linarith : a₁ ≤ b₁)
      (integrableOn_hessianPotential eps a₁ b₁) 1).mono (Icc_subset_Icc ha₁ hb₁))
    (((ODE.continuousOn_slPruferPhase (by linarith : a₂ ≤ b₂)
      (integrableOn_hessianPotential eps a₂ b₂) 1).mono (Icc_subset_Icc ha₂ hb₂)).add
        continuousOn_const)
    (fun t ht ↦ by simpa only [div_one] using h1.1 t ⟨ha₁.trans ht.1, ht.2.trans_le hb₁⟩)
    (fun t ht ↦ by
      simpa only [div_one] using ((h2.1 t ⟨ha₂.trans ht.1, ht.2.trans_le hb₂⟩).add
        (hasDerivWithinAt_const t (Ici t) C)).congr_deriv
          (by simp only [Pi.add_apply, add_zero, hcos, hsin]))
    hinit d₀ (right_mem_Icc.mpr hcd.le)

/-- Stabilization of `dirichletBoundCount` in the outer cutoff `L`: for `0 < eps ≤ 1`,
`dirichletBoundCount eps` is monotone on `Ioi 0`, and there exist `N_inf : ℕ` and
`L_stab ≥ subkinkCenter eps + 6` such that `dirichletBoundCount eps L = N_inf` for all
`L ≥ L_stab`. -/
theorem dirichletBoundCount_stabilizes {eps : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1) :
    MonotoneOn (dirichletBoundCount eps) (Ioi 0) ∧
      ∃ N_inf : ℕ, ∃ L_stab ≥ subkinkCenter eps + 6,
        ∀ L ≥ L_stab, dirichletBoundCount eps L = N_inf := by
  have hmono : MonotoneOn (dirichletBoundCount eps) (Ioi 0) := fun L₁ hL₁ L₂ _ h12 ↦ by
    change 0 < L₁ at hL₁
    obtain ⟨_, hN₁⟩ := dirichletBoundCount_bounds (eps := eps) hL₁
    obtain ⟨hN₂, _⟩ := dirichletBoundCount_bounds (eps := eps) (hL₁.trans_le h12)
    have hle := slPruferPhase_Icc_le_add_const (eps := eps) (a₁ := -L₁) (b₁ := L₁) (a₂ := -L₂)
      (b₂ := L₂) (c₀ := -L₁) (d₀ := L₁) (C := 0) le_rfl (by linarith) le_rfl (by linarith) h12
      (fun u ↦ by rw [add_zero]) (fun u ↦ by rw [add_zero]) (by
        rw [ODE.slPruferPhase_initial, add_zero]
        exact ODE.slPruferPhase_nonneg (integrableOn_hessianPotential eps (-L₂) L₂)
          ⟨by linarith, by linarith⟩)
    rw [add_zero] at hle
    have hinc := slPruferPhase_monotoneOn (eps := eps) (by linarith : -L₂ ≤ L₂)
      ⟨by linarith, h12⟩ (right_mem_Icc.mpr (by linarith)) h12
    have hdiv := div_le_div_of_nonneg_right (hle.trans hinc) Real.pi_pos.le
    exact Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith :
      (dirichletBoundCount eps L₁ : ℝ) < (dirichletBoundCount eps L₂ : ℝ) + 1))
  let L_out := subkinkCenter eps + 6
  have hX0_nn := subkinkCenter_nonneg heps (by linarith)
  have hL_out_pos : 0 < L_out := by linarith
  let Θ₀ := ODE.slPruferPhase (hessianPotential eps) 1 (-L_out) L_out L_out
  have hbd : ∀ L ≥ L_out, dirichletBoundCount eps L ≤ ⌈Θ₀ / Real.pi⌉₊ + 4 := fun L hL ↦ by
    have hθ_L_out :
        ODE.slPruferPhase (hessianPotential eps) 1 (-L) L L_out ≤ Θ₀ + 2 * Real.pi := by
      rcases eq_or_lt_of_le hL with rfl | hLt
      · linarith [Real.pi_pos]
      · exact slPruferPhase_Icc_le_add_const (eps := eps) (a₁ := -L) (b₁ := L) (a₂ := -L_out)
          (b₂ := L_out) (c₀ := -L_out) (d₀ := L_out) (C := 2 * Real.pi) (by linarith)
          (by linarith) hL le_rfl le_rfl
          (fun u ↦ by rw [show u + 2 * Real.pi = u + Real.pi + Real.pi by ring,
            Real.cos_add_pi, Real.cos_add_pi]; ring)
          (fun u ↦ by rw [show u + 2 * Real.pi = u + Real.pi + Real.pi by ring,
            Real.sin_add_pi, Real.sin_add_pi]; ring)
          (by rw [ODE.slPruferPhase_initial, zero_add]
              exact (pruferPhase_tail_lt_two_pi_left heps heps1 (a := -L) (b := L) (d := -L_out)
                (by linarith) (by linarith) (by dsimp [L_out]; linarith)).le)
    have hright := pruferPhase_tail_sub_lt_two_pi_right heps heps1 (a := -L) (b := L)
      (c := L_out) (d := L) (by linarith) hL le_rfl (by dsimp [L_out]; linarith)
    obtain ⟨_, hN_lt⟩ := dirichletBoundCount_bounds (eps := eps) (hL_out_pos.trans_le hL)
    have hdiv :
        ODE.slPruferPhase (hessianPotential eps) 1 (-L) L L / Real.pi < Θ₀ / Real.pi + 4 := by
      rw [div_lt_iff₀ Real.pi_pos, show (Θ₀ / Real.pi + 4) * Real.pi = Θ₀ + 4 * Real.pi by
        field_simp [Real.pi_pos.ne']]
      linarith
    exact (Nat.cast_lt.mp (by push_cast; linarith [Nat.le_ceil (Θ₀ / Real.pi)] :
      (dirichletBoundCount eps L : ℝ) < ((⌈Θ₀ / Real.pi⌉₊ + 4 : ℕ) : ℝ))).le
  let S : Set ℕ := {n : ℕ | ∃ L ≥ L_out, dirichletBoundCount eps L = n}
  have hS_bdd : BddAbove S := ⟨⌈Θ₀ / Real.pi⌉₊ + 4, by rintro n ⟨L, hL, rfl⟩; exact hbd L hL⟩
  obtain ⟨L_stab, hL_stab, hL_eq⟩ := Nat.sSup_mem (s := S)
    ⟨dirichletBoundCount eps L_out, L_out, le_rfl, rfl⟩ hS_bdd
  exact ⟨hmono, sSup S, L_stab, hL_stab, fun L hL ↦ le_antisymm
    (le_csSup hS_bdd ⟨L, hL_stab.trans hL, rfl⟩)
    (hL_eq ▸ hmono (hL_out_pos.trans_le hL_stab) (hL_out_pos.trans_le (hL_stab.trans hL)) hL)⟩

private lemma integral_abs_hessianPotential_sub_central_le {eps : ℝ} (heps : 0 < eps)
    (_heps1 : eps ≤ 1) :
    ∫ t in (0 : ℝ)..(subkinkCenter eps),
      |hessianPotential eps t - smallEpsCentralPlateau| ≤ 70 := by
  let X₀ := subkinkCenter eps; have hX0_nn : 0 ≤ X₀ := subkinkCenter_nonneg heps (by linarith)
  have hint := intervalIntegral.integral_mono_on (μ := volume) hX0_nn
    (((contDiff_hessianPotential eps).continuous.sub continuous_const).abs.intervalIntegrable
      0 X₀)
    ((by fun_prop : Continuous fun t ↦ 14 * (eps ^ 2 + Real.exp (t - X₀))).intervalIntegrable
      0 X₀)
    fun t ht ↦ by
      have h1 := abs_hessianPotential_sub_central_le heps (R := X₀ - t) (X := t)
        (by rw [abs_of_nonneg ht.1]; dsimp [X₀]; linarith)
      rwa [show -(X₀ - t) = t - X₀ by ring] at h1
  have hexp_int : ∫ t in (0 : ℝ)..X₀, Real.exp (t - X₀) = 1 - Real.exp (-X₀) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ Real.exp (t - X₀))
      (fun t _ ↦ (((hasDerivAt_id' t).sub_const X₀).exp).congr_deriv (by ring))
      ((by fun_prop : Continuous fun t ↦ Real.exp (t - X₀)).intervalIntegrable 0 X₀)
    rwa [sub_self, Real.exp_zero, zero_sub] at h
  have hg_val : ∫ t in (0 : ℝ)..X₀, 14 * (eps ^ 2 + Real.exp (t - X₀)) =
      14 * (X₀ * eps ^ 2 + (1 - Real.exp (-X₀))) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (continuous_const.intervalIntegrable 0 X₀)
        ((by fun_prop : Continuous fun t ↦ Real.exp (t - X₀)).intervalIntegrable 0 X₀),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, hexp_int]
  have h1 : X₀ ≤ 4 / eps := by
    have h2 : 2 * (2 / eps - 1) = 4 / eps - 2 := by ring
    dsimp [X₀]; rw [subkinkCenter_def]
    linarith [Real.log_le_sub_one_of_pos (div_pos zero_lt_two heps)]
  have h2 : X₀ * eps ^ 2 ≤ 4 * eps :=
    (mul_le_mul_of_nonneg_right h1 (sq_nonneg eps)).trans_eq (by field_simp [heps.ne'])
  dsimp only [Pi.sub_apply] at hint
  change ∫ t in (0 : ℝ)..X₀, |hessianPotential eps t - smallEpsCentralPlateau| ≤ 70
  linarith [hint, hg_val, Real.exp_pos (-X₀), h2, _heps1]

private lemma abs_slPruferPhase_sub_cavity_of_Icc {eps a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ b) :
    let θ := ODE.slPruferPhase (hessianPotential eps) 1 a b
    |θ d - θ c - cavityMaxWavenumber * (d - c)| ≤
      2 * Real.pi + 2 * ∫ t in c..d, |hessianPotential eps t - smallEpsCentralPlateau| := by
  intro θ; rcases eq_or_lt_of_le hcd with rfl | hlt
  · simp [Real.pi_pos.le]
  have hab : a < b := hac.trans_lt (hlt.trans_le hdb); let w := cavityMaxWavenumber
  have hw : 0 < w := by dsimp [w]; rw [cavityMaxWavenumber_def]; positivity
  have hw_sq : w ^ 2 = 3 / 4 := by
    dsimp [w]; rw [cavityMaxWavenumber_def, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcW := (contDiff_hessianPotential eps).continuous
  have hθ_c := (ODE.continuousOn_slPruferPhase hab.le
    (integrableOn_hessianPotential eps a b) 1).mono (Icc_subset_Icc hac hdb)
  let φ : ℝ → ℝ := fun t ↦ rescaledAngle w (θ t)
  have hφ_c : ContinuousOn φ (Icc c d) := (continuous_iff_continuousAt.mpr fun u ↦
    (hasDerivAt_rescaledAngle hw u).continuousAt).comp_continuousOn hθ_c
  let φ' : ℝ → ℝ := fun t ↦ w + w / slAngleDenom' w (θ t) *
    (smallEpsCentralPlateau - hessianPotential eps t) * Real.sin (θ t) ^ 2
  have hφ'_d : ∀ t ∈ Ioo c d, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    refine ((hasDerivAt_rescaledAngle hw (θ t)).comp t
      ((hasDeriv_slPruferPhase_of_continuous hab hcW.continuousOn).2 t
        ⟨hac.trans_lt ht.1, ht.2.trans_le hdb⟩)).congr_deriv ?_
    have hnum : Real.cos (θ t) ^ 2 + (1 - hessianPotential eps t) * Real.sin (θ t) ^ 2 =
        slAngleDenom' w (θ t) + (1 / 4 - hessianPotential eps t) * Real.sin (θ t) ^ 2 := by
      rw [slAngleDenom', hw_sq]; ring
    change w / slAngleDenom' w (θ t) *
      (Real.cos (θ t) ^ 2 + (1 - hessianPotential eps t) * Real.sin (θ t) ^ 2) = φ' t
    rw [hnum, mul_add, div_mul_cancel₀ _ (slAngleDenom'_pos hw _).ne']
    dsimp only [φ']; rw [smallEpsCentralPlateau_def]; ring
  have hφ'_c : ContinuousOn φ' (Icc c d) := continuousOn_const.add (((continuousOn_const.div
    (((Real.continuous_cos.comp_continuousOn hθ_c).pow 2).add (continuousOn_const.mul
      ((Real.continuous_sin.comp_continuousOn hθ_c).pow 2))) fun t _ ↦
        (slAngleDenom'_pos hw _).ne').mul
    (continuousOn_const.sub (hcW.continuousOn.mono (Icc_subset_Icc hac hdb)))).mul
    ((Real.continuous_sin.comp_continuousOn hθ_c).pow 2))
  have hsub_int : ∫ t in c..d, (φ' t - w) = φ d - φ c - w * (d - c) := by
    rw [intervalIntegral.integral_sub (hφ'_c.intervalIntegrable_of_Icc hlt.le)
      intervalIntegrable_const, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le
      hφ_c hφ'_d (hφ'_c.intervalIntegrable_of_Icc hlt.le), intervalIntegral.integral_const,
      smul_eq_mul]; ring
  have hint_abs : |φ d - φ c - w * (d - c)| ≤
      2 * ∫ t in c..d, |hessianPotential eps t - smallEpsCentralPlateau| := by
    rw [← hsub_int, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hlt.le).trans
      (intervalIntegral.integral_mono_on hlt.le
        ((hφ'_c.sub continuousOn_const).norm.intervalIntegrable_of_Icc hlt.le)
        (((hcW.continuousOn.mono (Icc_subset_Icc hac hdb)).sub
          continuousOn_const).abs.const_mul 2 |>.intervalIntegrable_of_Icc hlt.le) fun t _ ↦ ?_)
    rw [Real.norm_eq_abs, show φ' t - w = w / slAngleDenom' w (θ t) * Real.sin (θ t) ^ 2 *
        (smallEpsCentralPlateau - hessianPotential eps t) by dsimp [φ']; ring,
      abs_mul, abs_mul, abs_of_pos (div_pos hw (slAngleDenom'_pos hw _)),
      abs_of_nonneg (sq_nonneg _), abs_sub_comm smallEpsCentralPlateau]
    have hden : 3 / 4 ≤ slAngleDenom' w (θ t) := by
      dsimp [slAngleDenom']; rw [hw_sq]
      nlinarith [Real.sin_sq_add_cos_sq (θ t), sq_nonneg (Real.cos (θ t))]
    have hw_le : w ≤ 1 := by
      dsimp [w]; rw [cavityMaxWavenumber_def]
      linarith [(Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num : (3 : ℝ) < 2 ^ 2)]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (div_pos hw
      (slAngleDenom'_pos hw _)).le (Real.sin_sq_le_one (θ t))).trans
      ((div_le_div_of_nonneg_left hw.le (by norm_num) hden).trans (by linarith))) (abs_nonneg _)
  have h1 := abs_rescaledAngle_sub_le_pi hw (θ d); have h2 := abs_rescaledAngle_sub_le_pi hw (θ c)
  dsimp only [w] at hint_abs; rw [abs_le] at h1 h2 hint_abs ⊢; constructor <;> linarith

private lemma slPruferPhase_increment_le_eleven_halves {eps a b c d : ℝ} (hab : a ≤ b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    ODE.slPruferPhase (hessianPotential eps) 1 a b d -
      ODE.slPruferPhase (hessianPotential eps) 1 a b c ≤ 11 / 2 * (d - c) := by
  have hq := integrableOn_hessianPotential eps a b
  rw [slPruferPhase_sub_eq_intervalIntegral hab hq hac hcd hdb]
  have hθ_c := (ODE.continuousOn_slPruferPhase hab hq 1).mono (Icc_subset_Icc hac hdb)
  refine (intervalIntegral.integral_mono_on hcd
    ((((Real.continuous_cos.comp_continuousOn hθ_c).pow 2).add
      (((continuousOn_const (c := (1 : ℝ))).sub
        ((contDiff_hessianPotential eps).continuous.continuousOn.mono
          (Icc_subset_Icc hac hdb))).mul ((Real.continuous_sin.comp_continuousOn hθ_c).pow
            2))).intervalIntegrable_of_Icc hcd)
    intervalIntegrable_const fun t _ ↦ ?_).trans_eq
    (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Function.comp_apply,
    hessianPotential_def]
  rw [show 1 - (1 - localizedWell eps t) = localizedWell eps t by ring]
  nlinarith [Real.sin_sq_add_cos_sq (ODE.slPruferPhase (hessianPotential eps) 1 a b t),
    localizedWell_nonneg eps t, localizedWell_le_nine_halves eps t,
    sq_nonneg (Real.sin (ODE.slPruferPhase (hessianPotential eps) 1 a b t))]

private lemma pruferPhase_right_wing_bounds {eps a b L : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1)
    (ha : a ≤ subkinkCenter eps) (hL : subkinkCenter eps + 3 ≤ L) (hLb : L ≤ b) :
    let θ := ODE.slPruferPhase (hessianPotential eps) 1 a b
    0 ≤ θ L - θ (subkinkCenter eps) ∧ θ L - θ (subkinkCenter eps) ≤ 2 * Real.pi + 33 / 2 := by
  intro θ; have hX0_nn := subkinkCenter_nonneg heps (by linarith); have hab : a ≤ b := by linarith
  have h1 := slPruferPhase_increment_le_eleven_halves (eps := eps) hab ha
    (by linarith : subkinkCenter eps ≤ subkinkCenter eps + 3) (by linarith)
  have h2 := pruferPhase_tail_sub_lt_two_pi_right heps heps1 (a := a) (b := b)
    (c := subkinkCenter eps + 3) (d := L) (by linarith) hL hLb le_rfl
  exact ⟨sub_nonneg.mpr (slPruferPhase_monotoneOn (eps := eps) hab ⟨ha, by linarith⟩
    ⟨by linarith, hLb⟩ (by linarith)), by linarith⟩

/-- Rigorous small-`ε` Dirichlet cavity counting law (`eq:cavity-count`): for `0 < eps < 1`
and `L ≥ subkinkCenter eps + 10`, `|dirichletBoundCount eps L - (2√3/π) log(2/eps)| ≤ 115`. -/
theorem dirichletBoundCount_cavity_asymptotic :
    ∃ C > 0, ∃ eps0 > 0, ∀ eps ∈ Ioo 0 eps0, ∀ L ≥ subkinkCenter eps + 10,
      |(dirichletBoundCount eps L : ℝ) -
        (2 * Real.sqrt 3 / Real.pi) * Real.log (2 / eps)| ≤ C := by
  refine ⟨115, by norm_num, 1, zero_lt_one, fun eps ⟨heps, heps1⟩ L hL ↦ ?_⟩
  let X₀ := subkinkCenter eps; have hX0_nn : 0 ≤ X₀ := subkinkCenter_nonneg heps (by linarith)
  have hab : -L ≤ L := by linarith
  let θ := ODE.slPruferPhase (hessianPotential eps) 1 (-L) L
  have hmono := slPruferPhase_monotoneOn (eps := eps) hab
  have hleft := pruferPhase_tail_lt_two_pi_left heps heps1.le (a := -L) (b := L) (d := -(X₀ + 3))
    (by linarith) (by linarith) le_rfl
  have hleft_nn : 0 ≤ θ (-(X₀ + 3)) :=
    ODE.slPruferPhase_nonneg (integrableOn_hessianPotential eps (-L) L) ⟨by linarith, by linarith⟩
  have hmid_l := slPruferPhase_increment_le_eleven_halves (eps := eps) hab (by linarith)
    (by linarith : -(X₀ + 3) ≤ -X₀) (by linarith)
  have hmid_l_nn : 0 ≤ θ (-X₀) - θ (-(X₀ + 3)) := sub_nonneg.mpr
    (hmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))
  obtain ⟨hr_nn, hr_le⟩ := pruferPhase_right_wing_bounds heps heps1.le (a := -L) (b := L)
    (by linarith) (by linarith) le_rfl
  have hcav := abs_slPruferPhase_sub_cavity_of_Icc (eps := eps) (a := -L) (b := L)
    (c := -X₀) (d := X₀) (by linarith) (by linarith) (by linarith)
  have hint_pos := integral_abs_hessianPotential_sub_central_le heps heps1.le
  have hint_symm : ∫ t in (-X₀)..X₀, |hessianPotential eps t - smallEpsCentralPlateau| ≤ 140 := by
    let f : ℝ → ℝ := fun t ↦ |hessianPotential eps t - smallEpsCentralPlateau|
    have hf_c : Continuous f :=
      ((contDiff_hessianPotential eps).continuous.sub continuous_const).abs
    have hneg : ∫ t in (-X₀)..0, f t = ∫ t in (0 : ℝ)..X₀, f t := by
      have h := intervalIntegral.integral_comp_neg f (a := (0 : ℝ)) (b := X₀); rw [neg_zero] at h
      exact h.symm.trans (intervalIntegral.integral_congr fun t _ ↦ by
        simp only [f, hessianPotential_neg])
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf_c.intervalIntegrable (-X₀) 0)
      (hf_c.intervalIntegrable 0 X₀), hneg]; linarith
  have hθ_bd : |θ L - cavityMaxWavenumber * (2 * X₀)| ≤ 6 * Real.pi + 313 := by
    rw [show θ L - cavityMaxWavenumber * (2 * X₀) = θ (-(X₀ + 3)) + (θ (-X₀) - θ (-(X₀ + 3))) +
      (θ X₀ - θ (-X₀) - cavityMaxWavenumber * (X₀ - -X₀)) + (θ L - θ X₀) by ring, abs_le]
    rw [abs_le] at hcav; constructor <;> linarith [Real.pi_pos]
  obtain ⟨hN_lo, hN_hi⟩ := dirichletBoundCount_bounds (eps := eps) (by linarith : 0 < L)
  have hdiv_bd : |θ L / Real.pi - (2 * Real.sqrt 3 / Real.pi) * Real.log (2 / eps)| ≤ 114 := by
    rw [← cavityCountApprox_eq, cavityCountApprox_apply, subkinkSep_def, ← sub_div, abs_div,
      abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
    exact hθ_bd.trans (by linarith [Real.pi_gt_three])
  rw [abs_le] at hdiv_bd ⊢; constructor <;> linarith

/-- Half-line (`[0, L]`) threshold Prüfer phase asymptotic `|θ_half(L) - ρ_* X₀| ≤ 170` for
`0 < eps ≤ 1` and `L ≥ subkinkCenter eps + 3`. -/
theorem slPruferPhase_half_sub_cavity {eps L : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1)
    (hL : subkinkCenter eps + 3 ≤ L) :
    |ODE.slPruferPhase (hessianPotential eps) 1 0 L L -
      cavityMaxWavenumber * subkinkCenter eps| ≤ 170 := by
  let X₀ := subkinkCenter eps; have hX0_nn : 0 ≤ X₀ := subkinkCenter_nonneg heps (by linarith)
  let θ := ODE.slPruferPhase (hessianPotential eps) 1 0 L
  have hcav := abs_slPruferPhase_sub_cavity_of_Icc (eps := eps) (a := 0) (b := L)
    (c := 0) (d := X₀) le_rfl hX0_nn (by linarith)
  dsimp only at hcav; rw [ODE.slPruferPhase_initial, sub_zero, sub_zero] at hcav
  have hint := integral_abs_hessianPotential_sub_central_le heps heps1
  obtain ⟨hr_nn, hr_le⟩ := pruferPhase_right_wing_bounds heps heps1 hX0_nn hL le_rfl
  rw [show θ L - cavityMaxWavenumber * X₀ = (θ X₀ - cavityMaxWavenumber * X₀) +
    (θ L - θ X₀) by ring, abs_le]
  rw [abs_le] at hcav; constructor <;> linarith [Real.pi_pos, Real.pi_lt_d2]

end Papers.arxiv_2609_27178
