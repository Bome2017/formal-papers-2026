module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Shu, Junxiong Jia, Deyu Meng, Zongben
   Xu, "A Limit Theory of Foundation Models: A Mathematical Approach to Understanding Emergent
   Intelligence and Scaling Laws", arXiv:2604.24037 (v1), https://arxiv.org/abs/2604.24037.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24037.SpectralCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Errata Counterexamples for Proposition 1 (`arXiv:2604.24037v1`)

This module formalizes three concrete counterexamples to over-general claims in Proposition 1
of `arXiv:2604.24037v1`:
1. `counterexample_prop1_unbounded`: on unbounded `D = ℝ`, a `C¹` map `T` can have
   `Lip_ℝ(T) = 1/2 < 1`, unique fixed point `0`, yet `ρ(T'(0)) = 0 < 1/2`.
2. `counterexample_prop1_ii_eq_one`: at `Lip_D(T) = 1` on `D = closedBall (0 : ℂ) 1`, the
   smooth polynomial map `z ↦ (1 - (1 - ‖z‖^2)^2 / 2) * i * z` has `Lip_D(T) = 1` and
   unique fixed point `0`, yet `ρ(T'(0)) = 1/2 < 1`.
3. `counterexample_prop1_iii`: on `D = [0, 1]`, `T(x) = x^2 / 2` has
   `sup_{x ∈ [0, 1]} ρ(T'(x)) = 1` while `Lip_{[0, 1]}(T) = 0`.

## Main declarations

- `Papers.«arxiv-2604.24037».counterexample_prop1_unbounded`
- `Papers.«arxiv-2604.24037».counterexample_prop1_ii_eq_one`
- `Papers.«arxiv-2604.24037».counterexample_prop1_iii`

## Source correspondence

Corresponds to `LLMlimit.tex` (`arXiv:2604.24037v1`),
Proposition 1 (`\label{prop1}`).
-/

@[expose] public section

open Filter Metric Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2604_24037

section Prop1Counterexamples

/-- Piecewise `C¹` map on `ℝ` equal to `0` on `(-∞, 1]`, `(x - 1)^2 / 4` on `[1, 2]`, and
`x / 2 - 3 / 4` on `[2, ∞)`. -/
noncomputable def counterexampleProp1UnboundedMap (x : ℝ) : ℝ :=
  if x ≤ 1 then 0 else if x ≤ 2 then (x - 1) ^ 2 / 4 else x / 2 - 3 / 4

/-- Explicit derivative of `counterexampleProp1UnboundedMap`. -/
private noncomputable def counterexampleProp1UnboundedDeriv (x : ℝ) : ℝ :=
  if x ≤ 1 then 0 else if x ≤ 2 then (x - 1) / 2 else 1 / 2

private lemma hasDerivAt_counterexampleProp1Unbounded (x : ℝ) :
    HasDerivAt counterexampleProp1UnboundedMap (counterexampleProp1UnboundedDeriv x) x := by
  dsimp [counterexampleProp1UnboundedDeriv]
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · rw [ite_eq_left hx1.le]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx1] with y (hy : y < 1)
    dsimp only [counterexampleProp1UnboundedMap]
    exact ite_eq_left hy.le
  · rw [ite_eq_left le_rfl]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hbig : (fun h : ℝ ↦ counterexampleProp1UnboundedMap (1 + h) -
        counterexampleProp1UnboundedMap 1 - h • (0 : ℝ)) =O[𝓝 0] fun h ↦ h ^ 2 := by
      refine Asymptotics.IsBigO.of_bound (1 / 4) ?_
      filter_upwards [Iio_mem_nhds zero_lt_one] with h (hh : h < 1)
      dsimp only [counterexampleProp1UnboundedMap]
      have h11 : (1 : ℝ) ≤ 1 := le_rfl
      rw [ite_eq_left h11, smul_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases h1 : h ≤ 0
      · have hle : 1 + h ≤ 1 := by linarith
        rw [ite_eq_left hle, abs_zero]
        positivity
      · push Not at h1
        have hgt : ¬ (1 + h ≤ 1) := by linarith
        have h2 : 1 + h ≤ 2 := by linarith
        rw [ite_eq_right hgt, ite_eq_left h2]
        have heq : (1 + h - 1) ^ 2 / 4 = h ^ 2 / 4 := by ring
        rw [heq, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg h)]
        linarith
    exact hbig.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)
  · rcases lt_trichotomy x 2 with hx2 | rfl | hx2
    · have h1n : ¬ (x ≤ 1) := hx1.not_ge
      rw [ite_eq_right h1n, ite_eq_left hx2.le]
      have hquad : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 2 / 4) ((x - 1) / 2) x := by
        have h1 : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const 1
        convert (h1.pow 2).div_const (4 : ℝ) using 1
        push_cast
        ring
      refine hquad.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx1 hx2] with y ⟨hy1, hy2⟩
      dsimp only [counterexampleProp1UnboundedMap]
      rw [ite_eq_right hy1.not_ge, ite_eq_left hy2.le]
    · have h21 : ¬ ((2 : ℝ) ≤ 1) := by norm_num
      have h22 : (2 : ℝ) ≤ 2 := le_rfl
      rw [ite_eq_right h21, ite_eq_left h22]
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have hbig : (fun h : ℝ ↦ counterexampleProp1UnboundedMap (2 + h) -
          counterexampleProp1UnboundedMap 2 - h • ((2 - 1) / 2 : ℝ)) =O[𝓝 0] fun h ↦ h ^ 2 := by
        refine Asymptotics.IsBigO.of_bound (1 / 4) ?_
        filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with h (hh : -1 < h)
        dsimp only [counterexampleProp1UnboundedMap]
        rw [ite_eq_right h21, ite_eq_left h22, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hgt1 : ¬ (2 + h ≤ 1) := by linarith
        by_cases h2 : h ≤ 0
        · have hle2 : 2 + h ≤ 2 := by linarith
          rw [ite_eq_right hgt1, ite_eq_left hle2]
          have heq : (2 + h - 1) ^ 2 / 4 - (2 - 1) ^ 2 / 4 - h * ((2 - 1) / 2) = h ^ 2 / 4 := by
            ring
          rw [heq, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg h)]
          linarith
        · push Not at h2
          have hgt2 : ¬ (2 + h ≤ 2) := by linarith
          rw [ite_eq_right hgt1, ite_eq_right hgt2]
          have heq : (2 + h) / 2 - 3 / 4 - (2 - 1) ^ 2 / 4 - h * ((2 - 1) / 2) = 0 := by ring
          rw [heq, abs_zero]
          positivity
      exact hbig.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)
    · have h1n : ¬ (x ≤ 1) := by linarith
      have h2n : ¬ (x ≤ 2) := hx2.not_ge
      rw [ite_eq_right h1n, ite_eq_right h2n]
      have hlin : HasDerivAt (fun y : ℝ ↦ y / 2 - 3 / 4) (1 / 2) x := by
        simpa using ((hasDerivAt_id x).div_const (2 : ℝ)).sub_const (3 / 4 : ℝ)
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx2] with y (hy : 2 < y)
      dsimp only [counterexampleProp1UnboundedMap]
      rw [ite_eq_right (by linarith : ¬ (y ≤ 1)), ite_eq_right hy.not_ge]

/-- Counterexample showing Proposition 1(i) fails without boundedness of `D`:
`T` is `C¹` on `ℝ`, `Lip_ℝ(T) = 1/2 < 1`, `0` is the unique fixed point,
and `ρ(T'(0)) = 0 < 1/2`. -/
theorem counterexample_prop1_unbounded :
    let T := counterexampleProp1UnboundedMap
    IsLipschitzSelfMap Set.univ T ∧
      (∀ x : ℝ, DifferentiableAt ℝ T x) ∧
      Continuous (fderiv ℝ T) ∧
      T 0 = 0 ∧
      (∀ y : ℝ, T y = y → y = 0) ∧
      lipNumber Set.univ T = 1 / 2 ∧
      opSpectralRadius (fderiv ℝ T 0) = 0 := by
  dsimp only
  let T := counterexampleProp1UnboundedMap
  have hdiff : ∀ x : ℝ, DifferentiableAt ℝ T x := fun x ↦
    (hasDerivAt_counterexampleProp1Unbounded x).differentiableAt
  have hderiv_eq : ∀ x : ℝ, deriv T x = counterexampleProp1UnboundedDeriv x := fun x ↦
    (hasDerivAt_counterexampleProp1Unbounded x).deriv
  have hbound_deriv : ∀ x : ℝ, ‖counterexampleProp1UnboundedDeriv x‖ ≤ 1 / 2 := fun x ↦ by
    rw [Real.norm_eq_abs]
    dsimp [counterexampleProp1UnboundedDeriv]
    split_ifs with h1 h2
    · norm_num
    · rw [abs_le]
      constructor <;> linarith
    · norm_num
  have hT_lip : LipschitzWith (1 / 2 : ℝ≥0) T := by
    refine lipschitzWith_of_nnNorm_deriv_le hdiff fun x ↦ ?_
    change ‖deriv T x‖ ≤ ((1 / 2 : ℝ≥0) : ℝ)
    rw [hderiv_eq x]
    exact hbound_deriv x
  have hT_self : IsLipschitzSelfMap Set.univ T :=
    ⟨mapsTo_univ T _, ⟨1 / 2, hT_lip.lipschitzOnWith⟩⟩
  have hcont_deriv : Continuous counterexampleProp1UnboundedDeriv := by
    refine continuous_if_le continuous_id continuous_const
      continuousOn_const ?_ fun x hx ↦ by
        rw [hx]
        norm_num
    refine Continuous.continuousOn ?_
    refine continuous_if_le continuous_id continuous_const
      ((continuous_id.sub continuous_const).div_const (2 : ℝ)).continuousOn continuousOn_const
      fun x hx ↦ ?_
    rw [hx]
    norm_num
  have hcont_fderiv : Continuous (fderiv ℝ T) := by
    have heq : fderiv ℝ T = fun x ↦
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (counterexampleProp1UnboundedDeriv x) := by
      ext1 x
      apply ContinuousLinearMap.ext
      intro y
      rw [fderiv_eq_smul_deriv, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, smul_eq_mul, smul_eq_mul,
        hderiv_eq x, mul_comm]
    rw [heq]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp hcont_deriv
  have hT0 : T 0 = 0 := by
    dsimp [T, counterexampleProp1UnboundedMap]
    norm_num
  have hfderiv0 : fderiv ℝ T 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    rw [fderiv_eq_smul_deriv, hderiv_eq 0]
    dsimp [counterexampleProp1UnboundedDeriv]
    norm_num
  have hρ0 : opSpectralRadius (fderiv ℝ T 0) = 0 := by
    rw [hfderiv0]
    refine le_antisymm ?_ (opSpectralRadius_nonneg 0)
    have hle := opSpectralRadius_le_norm (0 : ℝ →L[ℝ] ℝ)
    simpa only [norm_zero] using hle
  have hiter_tail : ∀ n : ℕ, ∀ x : ℝ, 4 * 2 ^ n - 2 ≤ x →
      T^[n] x = x / 2 ^ n - (3 / 2) * (1 - 1 / 2 ^ n) := by
    intro n
    induction n with
    | zero =>
      intro x _
      simp
    | succ n ih =>
      intro x hx
      have hx' : 4 * (2 * (2 : ℝ) ^ n) - 2 ≤ x := by
        simpa only [pow_succ' (2 : ℝ) n] using hx
      have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have hx2 : 2 < x := by linarith
      have hTx : T x = x / 2 - 3 / 4 := by
        dsimp [T, counterexampleProp1UnboundedMap]
        rw [ite_eq_right (by linarith : ¬ (x ≤ 1)), ite_eq_right (by linarith : ¬ (x ≤ 2))]
      have hTx_ge : 4 * 2 ^ n - 2 ≤ T x := by
        rw [hTx]
        linarith
      rw [Function.iterate_succ_apply, ih (T x) hTx_ge, hTx, pow_succ']
      ring
  have h_lip_eq : lipNumber Set.univ T = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · calc lipNumber Set.univ T
          ≤ lubLip Set.univ T := lipNumber_le_lubLip Set.univ T
        _ ≤ 1 / 2 := by
            refine lubLip_le_of_forall (by norm_num) fun x _ y _ ↦ ?_
            exact hT_lip.dist_le_mul x y
    · refine le_ciInf fun n ↦ ?_
      have hn_pos : 0 < (n : ℕ) := n.pos
      let x₀ : ℝ := 4 * 2 ^ (n : ℕ)
      let y₀ : ℝ := x₀ + 1
      have hdiff_iter : T^[(n : ℕ)] y₀ - T^[(n : ℕ)] x₀ = 1 / 2 ^ (n : ℕ) := by
        rw [hiter_tail (n : ℕ) y₀ (by dsimp [y₀, x₀]; linarith),
          hiter_tail (n : ℕ) x₀ (by dsimp [x₀]; linarith)]
        dsimp [y₀, x₀]
        ring
      have hle_n : (1 / 2 : ℝ) ^ (n : ℕ) ≤ lubLip Set.univ (T^[(n : ℕ)]) := by
        refine le_lubLip_of_mul_dist_le (hT_self.iterate n).2 (mem_univ y₀) (mem_univ x₀)
          (by dsimp [y₀, x₀]; rw [Real.dist_eq]; norm_num) ?_
        rw [Real.dist_eq, Real.dist_eq, hdiff_iter, show y₀ - x₀ = 1 by dsimp [y₀]; ring,
          abs_one, mul_one, abs_of_nonneg (by positivity), one_div_pow, one_div]
      calc (1 / 2 : ℝ)
          = ((1 / 2 : ℝ) ^ (n : ℕ)) ^ (1 / ((n : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast (1 / 2 : ℝ) n, ← Real.rpow_mul (by norm_num),
              mul_one_div_cancel (Nat.cast_ne_zero.mpr hn_pos.ne'), Real.rpow_one]
        _ ≤ (lubLip Set.univ (T^[(n : ℕ)])) ^ (1 / ((n : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hle_n (by positivity)
  have huniq : ∀ y : ℝ, T y = y → y = 0 := fun y hy ↦ by
    have hdist := hT_lip.dist_le_mul y 0
    rw [hy, hT0, Real.dist_eq, sub_zero] at hdist
    have habs : |y| = 0 := by push_cast at hdist; linarith [abs_nonneg y]
    exact abs_eq_zero.mp habs
  exact ⟨hT_self, hdiff, hcont_fderiv, hT0, huniq, h_lip_eq, hρ0⟩

/-- Polynomial `C^∞` map `z ↦ (1 - (1 - ‖z‖^2)^2 / 2) * i * z` on `ℂ` refuting Proposition 1(ii)
at `Lip_D(T) = 1`. -/
noncomputable def counterexampleProp1IIEqOneMap (z : ℂ) : ℂ :=
  ((1 - (1 - ‖z‖ ^ 2) ^ 2 / 2 : ℝ) : ℂ) * Complex.I * z

private noncomputable def counterexampleProp1IIEqOnePhi (z : ℂ) : ℝ :=
  1 - (1 - ‖z‖ ^ 2) ^ 2 / 2

private noncomputable def counterexampleProp1IIEqOneRotFree (z : ℂ) : ℂ :=
  counterexampleProp1IIEqOnePhi z • z

private noncomputable def counterexampleProp1IIEqOneRadial (r : ℝ) : ℝ :=
  r * (1 - (1 - r ^ 2) ^ 2 / 2)

private noncomputable def counterexampleProp1IIEqOneRadialDeriv (r : ℝ) : ℝ :=
  1 - (1 - r ^ 2) ^ 2 / 2 + 2 * r ^ 2 * (1 - r ^ 2)

private lemma counterexampleProp1IIEqOne_norm_bound {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖counterexampleProp1IIEqOneMap z‖ ≤ 1 := by
  rw [mem_closedBall_zero_iff] at hz
  dsimp [counterexampleProp1IIEqOneMap]
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h01 : 0 ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1 :=
    ⟨sq_nonneg _, (sq_le_one_iff₀ (norm_nonneg z)).mpr hz⟩
  have hφ0 : 0 ≤ 1 - (1 - ‖z‖ ^ 2) ^ 2 / 2 := by nlinarith
  have hφ1 : 1 - (1 - ‖z‖ ^ 2) ^ 2 / 2 ≤ 1 := by nlinarith
  rw [abs_of_nonneg hφ0]
  calc (1 - (1 - ‖z‖ ^ 2) ^ 2 / 2) * ‖z‖
      ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hφ1 (norm_nonneg z)
    _ = ‖z‖ := one_mul _
    _ ≤ 1 := hz

private lemma hasFDerivAt_counterexampleProp1IIEqOnePhi (z : ℂ) :
    HasFDerivAt counterexampleProp1IIEqOnePhi ((1 - ‖z‖ ^ 2) • (2 • innerSL ℝ z)) z := by
  have hp : HasDerivAt (fun s : ℝ ↦ 1 - (1 - s) ^ 2 / 2) (1 - ‖z‖ ^ 2) (‖z‖ ^ 2) := by
    let t := ‖z‖ ^ 2
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2 / 2) (-(1 - t)) t := by
      convert (h1.pow 2).div_const (2 : ℝ) using 1
      push_cast
      ring
    convert h2.const_sub (1 : ℝ) using 1
    ring
  exact (hp.comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private lemma hasFDerivAt_counterexampleProp1IIEqOne (z : ℂ) :
    HasFDerivAt counterexampleProp1IIEqOneMap
      (counterexampleProp1IIEqOnePhi z • ContinuousLinearMap.mul ℝ ℂ Complex.I +
        ((1 - ‖z‖ ^ 2) • (2 • innerSL ℝ z)).smulRight (Complex.I * z)) z := by
  have hsmul := (hasFDerivAt_counterexampleProp1IIEqOnePhi z).fun_smul
    (ContinuousLinearMap.mul ℝ ℂ Complex.I).hasFDerivAt
  refine hsmul.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  dsimp [counterexampleProp1IIEqOneMap, counterexampleProp1IIEqOnePhi]
  exact mul_assoc _ _ _

private lemma hasFDerivAt_counterexampleProp1IIEqOneRotFree (y : ℂ) :
    HasFDerivAt counterexampleProp1IIEqOneRotFree
      (counterexampleProp1IIEqOnePhi y • ContinuousLinearMap.id ℝ ℂ +
        ((1 - ‖y‖ ^ 2) • (2 • innerSL ℝ y)).smulRight y) y :=
  (hasFDerivAt_counterexampleProp1IIEqOnePhi y).fun_smul (hasFDerivAt_id y)

private lemma counterexampleProp1IIEqOne_radial_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ counterexampleProp1IIEqOneRadial r ∧
      counterexampleProp1IIEqOneRadial r ≤ r ∧
      0 ≤ counterexampleProp1IIEqOneRadialDeriv r := by
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have hsub : 0 ≤ 1 - (1 - r ^ 2) ^ 2 / 2 := by nlinarith [sq_nonneg (1 - r ^ 2)]
  refine ⟨?_, ?_, ?_⟩
  · dsimp [counterexampleProp1IIEqOneRadial]; exact mul_nonneg hr0 hsub
  · dsimp [counterexampleProp1IIEqOneRadial]
    have hle1 : 1 - (1 - r ^ 2) ^ 2 / 2 ≤ 1 := by nlinarith [sq_nonneg (1 - r ^ 2)]
    nlinarith
  · dsimp [counterexampleProp1IIEqOneRadialDeriv]
    nlinarith [sq_nonneg (1 - r ^ 2), sq_nonneg r]

private lemma counterexampleProp1IIEqOne_radial_step {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let δ := 1 - r ^ 2
    let δ' := 1 - (counterexampleProp1IIEqOneRadial r) ^ 2
    counterexampleProp1IIEqOneRadialDeriv r ≤ (δ' / δ) ^ 2 ∧
      δ' ≤ δ * (1 + δ) ∧ 0 < δ' := by
  intro δ δ'
  have hδ_pos : 0 < δ := by dsimp [δ]; nlinarith
  have hδ_le1 : δ ≤ 1 := by dsimp [δ]; nlinarith
  have hg_sq : (counterexampleProp1IIEqOneRadial r) ^ 2 = (1 - δ) * (1 - δ ^ 2 / 2) ^ 2 := by
    dsimp [counterexampleProp1IIEqOneRadial, δ]; ring
  have hδ'_eq : δ' = δ * (1 + δ - δ ^ 2 - δ ^ 3 / 4 + δ ^ 4 / 4) := by
    dsimp [δ']; rw [hg_sq]; ring
  have hδ'_pos : 0 < δ' := by
    rw [hδ'_eq]
    exact mul_pos hδ_pos (by nlinarith [sq_nonneg δ])
  have hδ'_le : δ' ≤ δ * (1 + δ) := by
    rw [hδ'_eq]
    have hsub : 0 ≤ δ ^ 2 + δ ^ 3 / 4 - δ ^ 4 / 4 := by
      nlinarith [sq_nonneg δ, mul_nonneg (sq_nonneg δ) hδ_pos.le, sub_nonneg.mpr hδ_le1]
    nlinarith
  have hratio : δ' / δ = 1 + δ - δ ^ 2 - δ ^ 3 / 4 + δ ^ 4 / 4 := by
    rw [hδ'_eq, mul_div_cancel_left₀ _ hδ_pos.ne']
  have hratio_lb : 1 + δ - 5 / 4 * δ ^ 2 ≤ δ' / δ := by
    rw [hratio]
    have hq : 0 ≤ 1 - δ + δ ^ 2 := by nlinarith [sq_nonneg δ]
    have hpoly : 0 ≤ δ ^ 2 * (1 - δ + δ ^ 2) / 4 :=
      div_nonneg (mul_nonneg (sq_nonneg δ) hq) (by norm_num)
    linarith
  have hlb_nn : 0 ≤ 1 + δ - 5 / 4 * δ ^ 2 := by nlinarith [sq_nonneg δ]
  have hg'_eq : counterexampleProp1IIEqOneRadialDeriv r = 1 + 2 * δ - 5 / 2 * δ ^ 2 := by
    dsimp [counterexampleProp1IIEqOneRadialDeriv, δ]; ring
  have hsq_ge : counterexampleProp1IIEqOneRadialDeriv r ≤ (1 + δ - 5 / 4 * δ ^ 2) ^ 2 := by
    rw [hg'_eq]
    have hsq_diff : (1 + δ - 5 / 4 * δ ^ 2) ^ 2 - (1 + 2 * δ - 5 / 2 * δ ^ 2) =
        (δ * (1 - 5 / 4 * δ)) ^ 2 := by ring
    linarith [sq_nonneg (δ * (1 - 5 / 4 * δ))]
  exact ⟨hsq_ge.trans (pow_le_pow_left₀ hlb_nn hratio_lb 2), hδ'_le, hδ'_pos⟩

private lemma counterexampleProp1IIEqOne_radial_prod_bound {n : ℕ} (hn : 0 < n) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∏ k ∈ Finset.range n,
      counterexampleProp1IIEqOneRadialDeriv (counterexampleProp1IIEqOneRadial^[k] r)) ≤
      4 * ((n : ℝ) + 1) ^ 2 := by
  let g := counterexampleProp1IIEqOneRadial
  let g' := counterexampleProp1IIEqOneRadialDeriv
  let rseq : ℕ → ℝ := fun k ↦ g^[k] r
  let δseq : ℕ → ℝ := fun k ↦ 1 - (rseq k) ^ 2
  have hrseq_mem : ∀ k : ℕ, 0 ≤ rseq k ∧ rseq k < 1 := fun k ↦ by
    induction k with
    | zero => exact ⟨hr0, hr1⟩
    | succ k ih =>
      dsimp only [rseq]
      rw [Function.iterate_succ_apply']
      have hb := counterexampleProp1IIEqOne_radial_bounds ih.1 ih.2.le
      exact ⟨hb.1, hb.2.1.trans_lt ih.2⟩
  have hδseq_pos : ∀ k : ℕ, 0 < δseq k ∧ δseq k ≤ 1 := fun k ↦ by
    have hk := hrseq_mem k
    dsimp [δseq]
    exact ⟨by nlinarith, by nlinarith⟩
  have hδ_step : ∀ k : ℕ, g' (rseq k) ≤ (δseq (k + 1) / δseq k) ^ 2 ∧
      δseq (k + 1) ≤ δseq k * (1 + δseq k) := fun k ↦ by
    have hk := hrseq_mem k
    have hle := counterexampleProp1IIEqOne_radial_step hk.1 hk.2
    dsimp only [δseq, rseq, g, g']
    rw [Function.iterate_succ_apply']
    exact ⟨hle.1, hle.2.1⟩
  have htele_pos : ∀ {u : ℕ → ℝ} (hu : ∀ k, 0 < u k) (m : ℕ),
      (∏ k ∈ Finset.range m, u (k + 1) / u k) = u m / u 0 := by
    intro u hu m
    induction m with
    | zero => simp [div_self (hu 0).ne']
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, div_mul_div_comm,
        mul_comm (u m) (u (m + 1)), mul_div_mul_right _ _ (hu m).ne']
  have hprod_le : (∏ k ∈ Finset.range n, g' (rseq k)) ≤ (δseq n / δseq 0) ^ 2 := by
    calc (∏ k ∈ Finset.range n, g' (rseq k))
        ≤ ∏ k ∈ Finset.range n, (δseq (k + 1) / δseq k) ^ 2 :=
          Finset.prod_le_prod₀
            (fun k _ ↦ (counterexampleProp1IIEqOne_radial_bounds
              (hrseq_mem k).1 (hrseq_mem k).2.le).2.2)
            (fun k _ ↦ (hδ_step k).1)
      _ = (∏ k ∈ Finset.range n, δseq (k + 1) / δseq k) ^ 2 := by rw [Finset.prod_pow]
      _ = (δseq n / δseq 0) ^ 2 := by rw [htele_pos (fun k ↦ (hδseq_pos k).1) n]
  have hratio_bound : δseq n / δseq 0 ≤ 2 * ((n : ℝ) + 1) := by
    by_cases hbig : 1 / (2 * (n : ℝ)) ≤ δseq 0
    · calc δseq n / δseq 0
          ≤ 1 / (1 / (2 * (n : ℝ))) := div_le_div₀ zero_le_one (hδseq_pos n).2 (by positivity) hbig
        _ = 2 * (n : ℝ) := one_div_one_div _
        _ ≤ 2 * ((n : ℝ) + 1) := by linarith
    · push Not at hbig
      have hinv_le : ∀ k : ℕ, k ≤ n → δseq k ≤ 1 / ((2 * n - k : ℕ) : ℝ) := by
        intro k hkn
        induction k with
        | zero => simpa using hbig.le
        | succ k ih =>
          have ihk := ih (by omega)
          have h2nk1_pos : (0 : ℝ) < (2 * n - (k + 1) : ℕ) := Nat.cast_pos.mpr (by omega)
          have hcast : ((2 * n - k : ℕ) : ℝ) = ((2 * n - (k + 1) : ℕ) : ℝ) + 1 := by
            have h1 : 2 * n - k = (2 * n - (k + 1)) + 1 := by omega
            rw [h1, Nat.cast_add, Nat.cast_one]
          have h1add : 1 + δseq k ≤ 1 + 1 / ((2 * n - k : ℕ) : ℝ) := by linarith
          calc δseq (k + 1)
              ≤ δseq k * (1 + δseq k) := (hδ_step k).2
            _ ≤ (1 / ((2 * n - k : ℕ) : ℝ)) * (1 + 1 / ((2 * n - k : ℕ) : ℝ)) :=
                mul_le_mul ihk h1add (by linarith [(hδseq_pos k).1]) (by positivity)
            _ ≤ 1 / ((2 * n - (k + 1) : ℕ) : ℝ) := by
                rw [hcast]
                let m : ℝ := ((2 * n - (k + 1) : ℕ) : ℝ)
                have hm_pos : 0 < m := h2nk1_pos
                have hm1_pos : 0 < m + 1 := by positivity
                change (1 / (m + 1)) * (1 + 1 / (m + 1)) ≤ 1 / m
                have hident : (1 / (m + 1)) * (1 + 1 / (m + 1)) = (m + 2) / (m + 1) ^ 2 := by
                  field_simp [hm1_pos.ne']; ring
                rw [hident, div_le_div_iff₀ (sq_pos_of_pos hm1_pos) hm_pos]
                nlinarith
      have hstep_ratio : ∀ k ∈ Finset.range n,
          δseq (k + 1) / δseq k ≤
            ((2 * n - k : ℕ) : ℝ) / ((2 * n - (k + 1) : ℕ) : ℝ) := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hpos_k : 0 < δseq k := (hδseq_pos k).1
        have h2 : 1 + δseq k ≤ 1 + 1 / ((2 * n - k : ℕ) : ℝ) := by
          linarith [hinv_le k hk.le]
        have h2nk1_pos : (0 : ℝ) < (2 * n - (k + 1) : ℕ) := Nat.cast_pos.mpr (by omega)
        have hcast : ((2 * n - k : ℕ) : ℝ) = ((2 * n - (k + 1) : ℕ) : ℝ) + 1 := by
          have hsub : 2 * n - k = (2 * n - (k + 1)) + 1 := by omega
          rw [hsub, Nat.cast_add, Nat.cast_one]
        have h3 : 1 + 1 / ((2 * n - k : ℕ) : ℝ) ≤
            ((2 * n - k : ℕ) : ℝ) / ((2 * n - (k + 1) : ℕ) : ℝ) := by
          rw [hcast, one_add_div (by positivity), div_le_div_iff₀ (by positivity) h2nk1_pos]
          nlinarith
        calc δseq (k + 1) / δseq k
            ≤ (δseq k * (1 + δseq k)) / δseq k :=
              div_le_div_of_nonneg_right (hδ_step k).2 hpos_k.le
          _ = 1 + δseq k := mul_div_cancel_left₀ _ hpos_k.ne'
          _ ≤ 1 + 1 / ((2 * n - k : ℕ) : ℝ) := h2
          _ ≤ ((2 * n - k : ℕ) : ℝ) / ((2 * n - (k + 1) : ℕ) : ℝ) := h3
      have htele : ∀ m ≤ n,
          (∏ k ∈ Finset.range m,
            ((2 * n - k : ℕ) : ℝ) / ((2 * n - (k + 1) : ℕ) : ℝ)) =
            ((2 * n : ℕ) : ℝ) / ((2 * n - m : ℕ) : ℝ) := by
        intro m hmn
        induction m with
        | zero =>
          have hne : ((2 * n : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
          rw [Finset.prod_range_zero, Nat.sub_zero, div_self hne]
        | succ m ihm =>
          have hm_pos : ((2 * n - m : ℕ) : ℝ) ≠ 0 :=
            (Nat.cast_pos.mpr (by omega : 0 < 2 * n - m)).ne'
          rw [Finset.prod_range_succ, ihm (by omega), div_mul_div_comm,
            mul_comm (((2 * n - m : ℕ) : ℝ)), mul_div_mul_right _ _ hm_pos]
      calc δseq n / δseq 0
          = ∏ k ∈ Finset.range n, δseq (k + 1) / δseq k :=
            (htele_pos (fun k ↦ (hδseq_pos k).1) n).symm
        _ ≤ ∏ k ∈ Finset.range n, ((2 * n - k : ℕ) : ℝ) / ((2 * n - (k + 1) : ℕ) : ℝ) :=
            Finset.prod_le_prod₀
              (fun k _ ↦ div_nonneg (hδseq_pos (k + 1)).1.le (hδseq_pos k).1.le)
              hstep_ratio
        _ = ((2 * n : ℕ) : ℝ) / ((n : ℕ) : ℝ) := by
            rw [htele n le_rfl, show 2 * n - n = n by omega]
        _ = 2 := by
            push_cast
            field_simp [Nat.cast_ne_zero.mpr hn.ne']
        _ ≤ 2 * ((n : ℝ) + 1) := by linarith
  have hnonneg_ratio : 0 ≤ δseq n / δseq 0 :=
    div_nonneg (hδseq_pos n).1.le (hδseq_pos 0).1.le
  calc (∏ k ∈ Finset.range n, g' (rseq k))
      ≤ (δseq n / δseq 0) ^ 2 := hprod_le
    _ ≤ (2 * ((n : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ hnonneg_ratio hratio_bound 2
    _ = 4 * ((n : ℝ) + 1) ^ 2 := by ring

private lemma counterexampleProp1IIEqOneRotFree_eig (y w : ℂ) :
    fderiv ℝ counterexampleProp1IIEqOneRotFree y y =
      counterexampleProp1IIEqOneRadialDeriv ‖y‖ • y ∧
      (⟪y, w⟫_ℝ = 0 →
        fderiv ℝ counterexampleProp1IIEqOneRotFree y w =
          counterexampleProp1IIEqOnePhi y • w) := by
  rw [(hasFDerivAt_counterexampleProp1IIEqOneRotFree y).fderiv]
  constructor
  · rw [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, ← add_smul]
    congr 1
    dsimp [counterexampleProp1IIEqOnePhi, counterexampleProp1IIEqOneRadialDeriv]
    ring
  · intro hperp
    rw [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_apply, innerSL_apply_apply,
      hperp]
    simp

private lemma counterexampleProp1IIEqOneRotFree_parallel {z : ℂ} (hz : ‖z‖ ≤ 1) (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ counterexampleProp1IIEqOneRotFree^[k] z = c • z ∧
      ‖counterexampleProp1IIEqOneRotFree^[k] z‖ = counterexampleProp1IIEqOneRadial^[k] ‖z‖ := by
  let R := counterexampleProp1IIEqOneRotFree
  let φ := counterexampleProp1IIEqOnePhi
  let g := counterexampleProp1IIEqOneRadial
  induction k with
  | zero => exact ⟨1, zero_le_one, le_rfl, by simp, by simp⟩
  | succ k ih =>
    rcases ih with ⟨c, hc0, hc1, hvec, hnorm⟩
    rw [Function.iterate_succ_apply', hvec]
    have hcz_le : ‖c • z‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
      calc c * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hc1 (norm_nonneg z)
        _ = ‖z‖ := one_mul _
        _ ≤ 1 := hz
    have h01 : 0 ≤ ‖c • z‖ ^ 2 ∧ ‖c • z‖ ^ 2 ≤ 1 :=
      ⟨sq_nonneg _, (sq_le_one_iff₀ (norm_nonneg _)).mpr hcz_le⟩
    have hφ01 : 0 ≤ φ (c • z) ∧ φ (c • z) ≤ 1 := by
      dsimp only [φ, counterexampleProp1IIEqOnePhi]
      exact ⟨by nlinarith [sq_nonneg (1 - ‖c • z‖ ^ 2)],
        by nlinarith [sq_nonneg (1 - ‖c • z‖ ^ 2)]⟩
    have hprod_le1 : φ (c • z) * c ≤ 1 := by
      calc φ (c • z) * c ≤ 1 * c := mul_le_mul_of_nonneg_right hφ01.2 hc0
        _ = c := one_mul _
        _ ≤ 1 := hc1
    refine ⟨φ (c • z) * c, mul_nonneg hφ01.1 hc0, hprod_le1, ?_, ?_⟩
    · dsimp only [R, counterexampleProp1IIEqOneRotFree, φ]
      rw [mul_smul]
    · rw [Function.iterate_succ_apply', ← hnorm, hvec]
      have hnorm_R : ‖R (c • z)‖ = φ (c • z) * ‖c • z‖ := by
        dsimp only [R, counterexampleProp1IIEqOneRotFree, φ]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hφ01.1]
      rw [hnorm_R]
      dsimp only [g, counterexampleProp1IIEqOneRadial, φ, counterexampleProp1IIEqOnePhi]
      ring

private lemma counterexampleProp1IIEqOneRotFree_iterate_eig {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    fderiv ℝ (counterexampleProp1IIEqOneRotFree^[n]) z z =
      (∏ k ∈ Finset.range n,
        counterexampleProp1IIEqOneRadialDeriv (counterexampleProp1IIEqOneRadial^[k] ‖z‖)) • z ∧
      (∀ w : ℂ, ⟪z, w⟫_ℝ = 0 →
        fderiv ℝ (counterexampleProp1IIEqOneRotFree^[n]) z w =
          (∏ k ∈ Finset.range n,
            counterexampleProp1IIEqOnePhi (counterexampleProp1IIEqOneRotFree^[k] z)) • w) := by
  let R := counterexampleProp1IIEqOneRotFree
  have hR_diff : Differentiable ℝ R := fun y ↦
    (hasFDerivAt_counterexampleProp1IIEqOneRotFree y).differentiableAt
  induction n with
  | zero => simp
  | succ n ih =>
    have hcomp : fderiv ℝ (R^[n + 1]) z =
        (fderiv ℝ R (R^[n] z)).comp (fderiv ℝ (R^[n]) z) := by
      rw [Function.iterate_succ']
      exact fderiv_comp z (hR_diff (R^[n] z)) ((hR_diff.iterate n) z)
    rcases counterexampleProp1IIEqOneRotFree_parallel hz n with ⟨c, _, _, hvec, hnorm⟩
    constructor
    · rw [hcomp, ContinuousLinearMap.comp_apply, ih.1, map_smul, hvec]
      have hstep := (counterexampleProp1IIEqOneRotFree_eig (c • z) 0).1
      have h1 : fderiv ℝ R (c • z) z = counterexampleProp1IIEqOneRadialDeriv ‖c • z‖ • z := by
        by_cases hc_zero : c = 0
        · subst hc_zero
          rw [zero_smul, (hasFDerivAt_counterexampleProp1IIEqOneRotFree 0).fderiv]
          simp [counterexampleProp1IIEqOnePhi, counterexampleProp1IIEqOneRadialDeriv]
        · have hlin : (fderiv ℝ R (c • z)) (c • z) = c • (fderiv ℝ R (c • z) z) :=
            map_smul _ c z
          rw [hlin] at hstep
          have h2 := congrArg (c⁻¹ • ·) hstep
          simpa only [smul_smul, inv_mul_cancel₀ hc_zero, mul_inv_cancel₀ hc_zero, one_smul,
            mul_one, mul_comm c⁻¹, mul_assoc] using h2
      rw [h1, ← hvec, hnorm, smul_smul, Finset.prod_range_succ]
    · intro w hw
      rw [hcomp, ContinuousLinearMap.comp_apply, ih.2 w hw, map_smul]
      have hperp_Rn : ⟪R^[n] z, w⟫_ℝ = 0 := by
        rw [hvec, real_inner_smul_left, hw, mul_zero]
      rw [(counterexampleProp1IIEqOneRotFree_eig (R^[n] z) w).2 hperp_Rn, smul_smul,
        Finset.prod_range_succ]

private lemma counterexampleProp1IIEqOne_lubLip_iterate_bound
    (hT_self : IsLipschitzSelfMap (closedBall (0 : ℂ) 1) counterexampleProp1IIEqOneMap)
    {n : ℕ} (hn : 0 < n) :
    lubLip (closedBall (0 : ℂ) 1) (counterexampleProp1IIEqOneMap^[n]) ≤
      4 * ((n : ℝ) + 1) ^ 2 := by
  let D : Set ℂ := closedBall 0 1
  let T := counterexampleProp1IIEqOneMap
  let R := counterexampleProp1IIEqOneRotFree
  let φ := counterexampleProp1IIEqOnePhi
  let g := counterexampleProp1IIEqOneRadial
  let g' := counterexampleProp1IIEqOneRadialDeriv
  have hT_diff : Differentiable ℝ T := fun z ↦
    (hasFDerivAt_counterexampleProp1IIEqOne z).differentiableAt
  have hR_diff : Differentiable ℝ R := fun z ↦
    (hasFDerivAt_counterexampleProp1IIEqOneRotFree z).differentiableAt
  have hT_eq_R : ∀ z : ℂ, T z = Complex.I * R z := fun z ↦ by
    dsimp [T, counterexampleProp1IIEqOneMap, R, counterexampleProp1IIEqOneRotFree,
      counterexampleProp1IIEqOnePhi]
    ring
  have hR_I : ∀ z : ℂ, R (Complex.I * z) = Complex.I * R z := fun z ↦ by
    dsimp [R, counterexampleProp1IIEqOneRotFree, counterexampleProp1IIEqOnePhi]
    rw [norm_mul, Complex.norm_I, one_mul]
    ring
  have hT_pow_R : ∀ m : ℕ, ∀ z : ℂ, T^[m] z = Complex.I ^ m * R^[m] z := fun m z ↦ by
    induction m generalizing z with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, hT_eq_R]
      have hcomm : ∀ k : ℕ, ∀ w : ℂ, R (Complex.I ^ k * w) = Complex.I ^ k * R w := fun k w ↦ by
        induction k with
        | zero => simp
        | succ k ihk => rw [pow_succ', mul_assoc, hR_I, ihk, ← mul_assoc]
      rw [hcomm m (R^[m] z), Function.iterate_succ_apply']
      ring
  have hD_conv : Convex ℝ D := convex_closedBall 0 1
  have hD_int : (interior D).Nonempty := by
    rw [interior_closedBall (0 : ℂ) one_ne_zero]
    exact ⟨0, mem_ball_self zero_lt_one⟩
  have : Nonempty (interior D) := hD_int.to_subtype
  have hTn_diff : Differentiable ℝ (T^[n]) := hT_diff.iterate n
  rw [lubLip_eq_iSup_opNorm_fderiv hD_conv hD_int hTn_diff.continuous.continuousOn
    (fun z _ ↦ hTn_diff z) (hT_self.iterate n).2]
  refine ciSup_le fun z ↦ ?_
  let x : ℂ := z.1
  have hx_ball : x ∈ ball (0 : ℂ) 1 := by
    simpa only [x, D, interior_closedBall (0 : ℂ) one_ne_zero] using z.2
  have hx_lt1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx_ball
  have hT_fderiv : fderiv ℝ (T^[n]) x =
      (ContinuousLinearMap.mul ℝ ℂ (Complex.I ^ n)).comp (fderiv ℝ (R^[n]) x) := by
    have heq : T^[n] = (ContinuousLinearMap.mul ℝ ℂ (Complex.I ^ n)) ∘ (R^[n]) :=
      funext fun w ↦ hT_pow_R n w
    rw [heq]
    exact (((ContinuousLinearMap.mul ℝ ℂ (Complex.I ^ n)).hasFDerivAt).comp x
      ((hR_diff.iterate n) x).hasFDerivAt).fderiv
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [hT_fderiv, ContinuousLinearMap.comp_apply]
  change ‖Complex.I ^ n * fderiv ℝ (R^[n]) x v‖ ≤ 4 * ((n : ℝ) + 1) ^ 2 * ‖v‖
  rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  by_cases hx0 : x = 0
  · rw [hx0]
    have hw0 : ⟪(0 : ℂ), v⟫_ℝ = 0 := inner_zero_left v
    have hRn0 := (counterexampleProp1IIEqOneRotFree_iterate_eig (by norm_num : ‖(0 : ℂ)‖ ≤ 1) n).2
      v hw0
    rw [hRn0, norm_smul, Real.norm_eq_abs]
    have hprod_le1 : |∏ k ∈ Finset.range n, φ (R^[k] 0)| ≤ 1 := by
      rw [Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ ?_
      rcases counterexampleProp1IIEqOneRotFree_parallel (by norm_num : ‖(0 : ℂ)‖ ≤ 1) k with
        ⟨c, _, _, hvec, _⟩
      change |counterexampleProp1IIEqOnePhi (counterexampleProp1IIEqOneRotFree^[k] 0)| ≤ 1
      rw [hvec, smul_zero]
      dsimp [counterexampleProp1IIEqOnePhi]
      norm_num
    have hle4 : (1 : ℝ) ≤ 4 * ((n : ℝ) + 1) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      nlinarith
    calc |∏ k ∈ Finset.range n, φ (R^[k] 0)| * ‖v‖
        ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hprod_le1 (norm_nonneg v)
      _ ≤ (4 * ((n : ℝ) + 1) ^ 2) * ‖v‖ := mul_le_mul_of_nonneg_right hle4 (norm_nonneg v)
  · let a : ℝ := ⟪x, v⟫_ℝ / ‖x‖ ^ 2
    let w : ℂ := v - a • x
    have hw_perp : ⟪x, w⟫_ℝ = 0 := by
      dsimp only [w, a]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hnz : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0)
      field_simp [hnz]
      ring
    have hv_eq : v = a • x + w := by dsimp only [w]; abel
    have hv_sq : ‖v‖ ^ 2 = ‖a • x‖ ^ 2 + ‖w‖ ^ 2 := by
      conv_lhs => rw [hv_eq]
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (a • x) w
        (by rw [real_inner_smul_left, hw_perp, mul_zero])
    let lam_r : ℝ := ∏ k ∈ Finset.range n, g' (g^[k] ‖x‖)
    let lam_θ : ℝ := ∏ k ∈ Finset.range n, φ (R^[k] x)
    have hRn_v : fderiv ℝ (R^[n]) x v = (a * lam_r) • x + lam_θ • w := by
      conv_lhs => rw [hv_eq]
      rw [map_add, map_smul, (counterexampleProp1IIEqOneRotFree_iterate_eig hx_lt1.le n).1,
        (counterexampleProp1IIEqOneRotFree_iterate_eig hx_lt1.le n).2 w hw_perp, smul_smul]
    have h_orth : ⟪(a * lam_r) • x, lam_θ • w⟫_ℝ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, hw_perp, mul_zero, mul_zero]
    have hnorm_sq : ‖fderiv ℝ (R^[n]) x v‖ ^ 2 =
        lam_r ^ 2 * ‖a • x‖ ^ 2 + lam_θ ^ 2 * ‖w‖ ^ 2 := by
      rw [hRn_v]
      have hpyth : ‖(a * lam_r) • x + lam_θ • w‖ ^ 2 =
          ‖(a * lam_r) • x‖ ^ 2 + ‖lam_θ • w‖ ^ 2 := by
        simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h_orth
      rw [hpyth]
      have h1 : ‖(a * lam_r) • x‖ ^ 2 = lam_r ^ 2 * ‖a • x‖ ^ 2 := by
        rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
        ring
      have h2 : ‖lam_θ • w‖ ^ 2 = lam_θ ^ 2 * ‖w‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [h1, h2]
    have hlamr_le : lam_r ≤ 4 * ((n : ℝ) + 1) ^ 2 :=
      counterexampleProp1IIEqOne_radial_prod_bound hn (norm_nonneg _) hx_lt1
    have hgk_mem : ∀ j : ℕ, 0 ≤ g^[j] ‖x‖ ∧ g^[j] ‖x‖ ≤ 1 := fun j ↦ by
      induction j with
      | zero => exact ⟨norm_nonneg _, hx_lt1.le⟩
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        have hb := counterexampleProp1IIEqOne_radial_bounds ih.1 ih.2
        exact ⟨hb.1, hb.2.1.trans ih.2⟩
    have hlamr_nn : 0 ≤ lam_r :=
      Finset.prod_nonneg fun k _ ↦
        (counterexampleProp1IIEqOne_radial_bounds (hgk_mem k).1 (hgk_mem k).2).2.2
    have hlamt_le : |lam_θ| ≤ 1 := by
      dsimp only [lam_θ]
      rw [Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ ?_
      rcases counterexampleProp1IIEqOneRotFree_parallel hx_lt1.le k with ⟨c, hc0, hc1, hvec, _⟩
      change |counterexampleProp1IIEqOnePhi (counterexampleProp1IIEqOneRotFree^[k] x)| ≤ 1
      rw [hvec]
      have hcz_le : ‖c • x‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
        calc c * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
          _ = ‖x‖ := one_mul _
          _ ≤ 1 := hx_lt1.le
      have h01 : 0 ≤ ‖c • x‖ ^ 2 ∧ ‖c • x‖ ^ 2 ≤ 1 :=
        ⟨sq_nonneg _, (sq_le_one_iff₀ (norm_nonneg _)).mpr hcz_le⟩
      have hφ01 : 0 ≤ counterexampleProp1IIEqOnePhi (c • x) ∧
          counterexampleProp1IIEqOnePhi (c • x) ≤ 1 := by
        dsimp only [counterexampleProp1IIEqOnePhi]
        exact ⟨by nlinarith, by nlinarith⟩
      rw [abs_of_nonneg hφ01.1]
      exact hφ01.2
    have hlamt_sq_le : lam_θ ^ 2 ≤ (4 * ((n : ℝ) + 1) ^ 2) ^ 2 := by
      have h1 : |lam_θ| ≤ 4 * ((n : ℝ) + 1) ^ 2 := by
        have hge1 : (1 : ℝ) ≤ 4 * ((n : ℝ) + 1) ^ 2 := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
          nlinarith
        exact hlamt_le.trans hge1
      calc lam_θ ^ 2 = |lam_θ| ^ 2 := (sq_abs lam_θ).symm
        _ ≤ (4 * ((n : ℝ) + 1) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hlamr_sq_le : lam_r ^ 2 ≤ (4 * ((n : ℝ) + 1) ^ 2) ^ 2 :=
      pow_le_pow_left₀ hlamr_nn hlamr_le 2
    have hsq_le : ‖fderiv ℝ (R^[n]) x v‖ ^ 2 ≤ ((4 * ((n : ℝ) + 1) ^ 2) * ‖v‖) ^ 2 := by
      rw [hnorm_sq, mul_pow, hv_sq]
      calc lam_r ^ 2 * ‖a • x‖ ^ 2 + lam_θ ^ 2 * ‖w‖ ^ 2
          ≤ (4 * ((n : ℝ) + 1) ^ 2) ^ 2 * ‖a • x‖ ^ 2 +
            (4 * ((n : ℝ) + 1) ^ 2) ^ 2 * ‖w‖ ^ 2 := by gcongr
        _ = (4 * ((n : ℝ) + 1) ^ 2) ^ 2 * (‖a • x‖ ^ 2 + ‖w‖ ^ 2) := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le

private lemma tendsto_poly_rpow_inv :
    Tendsto (fun n : ℕ ↦ (4 * ((n : ℝ) + 1) ^ 2) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  have h4 : Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have ht : Tendsto ((fun x : ℝ ↦ (4 : ℝ) ^ x) ∘ fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop
        (𝓝 ((4 : ℝ) ^ (0 : ℝ))) :=
      ((Real.continuous_const_rpow (by norm_num : (4 : ℝ) ≠ 0)).tendsto 0).comp
        tendsto_inv_atTop_nhds_zero_nat
    rw [Real.rpow_zero] at ht
    simpa only [Function.comp_def, one_div] using ht
  have hn1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have hlog_div : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
      have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
        Filter.tendsto_atTop.mpr fun (b : ℝ) ↦ Filter.eventually_atTop.mpr
          ⟨Nat.ceil ((max b (0 : ℝ)) ^ 2), fun n hn ↦ by
            have hnn : (max b (0 : ℝ)) ^ 2 ≤ (n : ℝ) :=
              (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
            calc b ≤ max b (0 : ℝ) := le_max_left b (0 : ℝ)
              _ = Real.sqrt ((max b (0 : ℝ)) ^ 2) :=
                  (Real.sqrt_sq (le_max_right b (0 : ℝ))).symm
              _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hnn⟩
      have hrhs : Tendsto (fun n : ℕ ↦ 2 * Real.sqrt 2 * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa only [mul_zero, Function.comp_def] using
          (tendsto_const_nhds (x := 2 * Real.sqrt 2)).mul (tendsto_inv_atTop_zero.comp hsqrt_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n _
        exact div_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg n)
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        let u := Real.sqrt ((n : ℝ) + 1)
        have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
        have hlog_u : Real.log ((n : ℝ) + 1) ≤ 2 * u := by
          have hsq : u ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
          have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
          rw [← hsq, Real.log_pow]
          push_cast
          linarith
        have hu_le : u ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          refine Real.sqrt_le_sqrt ?_
          have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
          linarith
        calc Real.log ((n : ℝ) + 1) / (n : ℝ)
            ≤ (2 * (Real.sqrt 2 * Real.sqrt (n : ℝ))) / (n : ℝ) :=
              div_le_div_of_nonneg_right
                (hlog_u.trans (mul_le_mul_of_nonneg_left hu_le zero_le_two)) hn_pos.le
          _ = 2 * Real.sqrt 2 * (Real.sqrt (n : ℝ))⁻¹ := by
              have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
              have hsqn : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
              conv_lhs => rhs; rw [← hsqn]
              field_simp [hsn]
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (Real.log ((n : ℝ) + 1) / (n : ℝ))) atTop
        (𝓝 (Real.exp 0)) := (Real.continuous_exp.tendsto 0).comp hlog_div
    rw [Real.exp_zero] at hexp
    refine hexp.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n _
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), mul_one_div]
  have hmul : Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ (1 / (n : ℝ)) *
      (((n : ℝ) + 1) ^ (1 / (n : ℝ))) ^ 2) atTop (𝓝 (1 * 1 ^ 2)) := h4.mul (hn1.pow 2)
  rw [one_pow, mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n _
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast ((n : ℝ) + 1) 2,
    ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (((n : ℝ) + 1) ^ (1 / (n : ℝ))) 2,
    ← Real.rpow_mul (by positivity)]
  congr 2
  ring

/-- Counterexample showing Proposition 1(ii) fails when `Lip_D(T) = 1` even on compact convex
`D = closedBall (0 : ℂ) 1`: `T` is `C^∞` on `ℂ`, maps `D` into `D`, has `Lip_D(T) = 1`,
its unique fixed point is `0`, and `opSpectralRadius (fderiv ℝ T 0) = 1 / 2 < 1`. -/
theorem counterexample_prop1_ii_eq_one :
    let D : Set ℂ := closedBall 0 1
    let T := counterexampleProp1IIEqOneMap
    IsLipschitzSelfMap D T ∧
      Differentiable ℝ T ∧
      (∀ z ∈ D, T z = z → z = 0) ∧
      lipNumber D T = 1 ∧
      opSpectralRadius (fderiv ℝ T 0) = 1 / 2 := by
  dsimp only
  let D : Set ℂ := closedBall (0 : ℂ) 1
  let T := counterexampleProp1IIEqOneMap
  let φ := counterexampleProp1IIEqOnePhi
  have hφ_diff : Differentiable ℝ φ := fun z ↦
    (hasFDerivAt_counterexampleProp1IIEqOnePhi z).differentiableAt
  have hT_diff : Differentiable ℝ T := fun z ↦
    (hasFDerivAt_counterexampleProp1IIEqOne z).differentiableAt
  have hT_maps : MapsTo T D D := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    exact counterexampleProp1IIEqOne_norm_bound hz
  have hT_lip : IsLipschitzOn D T := by
    have hcont : Continuous (fderiv ℝ T) := by
      have hfeq : fderiv ℝ T = fun z : ℂ ↦
          φ z • ContinuousLinearMap.mul ℝ ℂ Complex.I +
            ((1 - ‖z‖ ^ 2) • (2 • innerSL ℝ z)).smulRight (Complex.I * z) :=
        funext fun z ↦ (hasFDerivAt_counterexampleProp1IIEqOne z).fderiv
      rw [hfeq]
      have hc1 : Continuous (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) • (2 • innerSL ℝ z)) :=
        (continuous_const.sub (continuous_norm.pow 2)).smul
          (continuous_const.smul (innerSL ℝ (E := ℂ)).continuous)
      have hc2 : Continuous (fun z : ℂ ↦
          ((1 - ‖z‖ ^ 2) • (2 • innerSL ℝ z)).smulRight (Complex.I * z)) :=
        (ContinuousLinearMap.smulRightL ℝ ℂ ℂ).continuous₂.comp₂ hc1
          (continuous_const.mul continuous_id)
      exact (hφ_diff.continuous.smul continuous_const).add hc2
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).bddAbove_image hcont.norm.continuousOn
    refine ⟨⟨max M 0, le_max_right M 0⟩, ?_⟩
    refine (convex_closedBall (0 : ℂ) 1).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z _ ↦ hT_diff z) fun z hz ↦ ?_
    exact NNReal.coe_le_coe.mp ((hM ⟨z, hz, rfl⟩).trans (le_max_left M 0))
  have hT_self : IsLipschitzSelfMap D T := ⟨hT_maps, hT_lip⟩
  have hfix : ∀ z ∈ D, T z = z → z = 0 := by
    intro z _ hz
    by_contra hnz
    have hcoeff : ((φ z : ℂ) * Complex.I) * z = 1 * z := by
      simpa only [one_mul, T, counterexampleProp1IIEqOneMap, φ, counterexampleProp1IIEqOnePhi]
        using hz
    have h1 : (φ z : ℂ) * Complex.I = 1 := mul_right_cancel₀ hnz hcoeff
    have him := congrArg Complex.re h1
    simp at him
  have hfderiv0 : fderiv ℝ T 0 = (1 / 2 : ℝ) • ContinuousLinearMap.mul ℝ ℂ Complex.I := by
    rw [(hasFDerivAt_counterexampleProp1IIEqOne 0).fderiv]
    ext w
    simp [counterexampleProp1IIEqOnePhi, Complex.real_smul]
    norm_num
  have hρ0 : opSpectralRadius (fderiv ℝ T 0) = 1 / 2 := by
    rw [hfderiv0, opSpectralRadius_def]
    have hmul_pow : ∀ n : ℕ, ((1 / 2 : ℝ) • ContinuousLinearMap.mul ℝ ℂ Complex.I) ^ n =
        ((1 / 2 : ℝ) ^ n) • (ContinuousLinearMap.mul ℝ ℂ (Complex.I ^ n)) := fun n ↦ by
      ext1 w
      induction n generalizing w with
      | zero =>
        change (ContinuousLinearMap.id ℝ ℂ) w = (1 : ℝ) • ((1 : ℂ) * w)
        simp
      | succ k ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          smul_apply, ih, smul_apply]
        change (1 / 2 : ℝ) • (Complex.I * ((1 / 2 : ℝ) ^ k • (Complex.I ^ k * w))) =
          ((1 / 2 : ℝ) ^ (k + 1)) • (Complex.I ^ (k + 1) * w)
        simp only [Complex.real_smul, pow_succ']
        push_cast
        ring
    have hpow_norm : ∀ n : ℕ, 0 < n →
        ‖((1 / 2 : ℝ) • ContinuousLinearMap.mul ℝ ℂ Complex.I) ^ n‖ = (1 / 2 : ℝ) ^ n := by
      intro n _
      rw [hmul_pow n, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hnorm_I : ‖ContinuousLinearMap.mul ℝ ℂ (Complex.I ^ n)‖ = 1 := by
        refine le_antisymm ?_ ?_
        · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
          change ‖Complex.I ^ n * w‖ ≤ 1 * ‖w‖
          rw [norm_mul, norm_pow, Complex.norm_I, one_pow]
        · have h1 := (ContinuousLinearMap.mul ℝ ℂ (Complex.I ^ n)).le_opNorm (1 : ℂ)
          change ‖Complex.I ^ n * (1 : ℂ)‖ ≤ _ at h1
          simpa only [mul_one, norm_one, norm_pow, Complex.norm_I, one_pow] using h1
      rw [hnorm_I, mul_one]
    have hconst : ∀ n : ℕ+,
        ‖((1 / 2 : ℝ) • ContinuousLinearMap.mul ℝ ℂ Complex.I) ^ (n : ℕ)‖ ^
          (1 / ((n : ℕ) : ℝ)) = 1 / 2 := fun n ↦ by
      rw [hpow_norm n n.pos, ← Real.rpow_natCast (1 / 2 : ℝ) n, ← Real.rpow_mul (by norm_num),
        mul_one_div_cancel (Nat.cast_ne_zero.mpr n.pos.ne'), Real.rpow_one]
    simp_rw [hconst]
    exact ciInf_const
  have hcircle : ∀ z : ℂ, ‖z‖ = 1 → ∀ n : ℕ, T^[n] z = Complex.I ^ n * z := by
    intro z hz n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have hnorm : ‖Complex.I ^ n * z‖ = 1 := by
        rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, hz]
      dsimp [T, counterexampleProp1IIEqOneMap]
      rw [hnorm]
      norm_num
      ring
  have hlow1 : 1 ≤ lipNumber D T := by
    refine le_ciInf fun n ↦ ?_
    have h1D : (1 : ℂ) ∈ D := by simp [D]
    have hm1D : (-1 : ℂ) ∈ D := by simp [D]
    have hdist : dist (T^[(n : ℕ)] (1 : ℂ)) (T^[(n : ℕ)] (-1 : ℂ)) = dist (1 : ℂ) (-1 : ℂ) := by
      rw [hcircle 1 (by simp) n, hcircle (-1) (by simp) n, dist_eq_norm, dist_eq_norm]
      have heq : Complex.I ^ (n : ℕ) * (1 : ℂ) - Complex.I ^ (n : ℕ) * (-1 : ℂ) =
          Complex.I ^ (n : ℕ) * ((1 : ℂ) - (-1 : ℂ)) := by ring
      rw [heq, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    have hle_n : 1 ≤ lubLip D (T^[(n : ℕ)]) :=
      le_lubLip_of_mul_dist_le (hT_self.iterate n).2 h1D hm1D
        (by rw [dist_eq_norm]; norm_num) (by rw [one_mul, hdist])
    calc (1 : ℝ)
        = (1 : ℝ) ^ (1 / ((n : ℕ) : ℝ)) := (Real.one_rpow _).symm
      _ ≤ (lubLip D (T^[(n : ℕ)])) ^ (1 / ((n : ℕ) : ℝ)) :=
          Real.rpow_le_rpow zero_le_one hle_n (by positivity)
  have hupp1 : lipNumber D T ≤ 1 := by
    refine le_of_tendsto_of_tendsto (tendsto_lubLip_iterate_rpow hT_self) tendsto_poly_rpow_inv ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.rpow_le_rpow (lubLip_nonneg D _)
      (counterexampleProp1IIEqOne_lubLip_iterate_bound hT_self hn) (by positivity)
  exact ⟨hT_self, hT_diff, hfix, le_antisymm hupp1 hlow1, hρ0⟩


/-- Counterexample showing Proposition 1(iii) fails even on compact convex `D = [0, 1]`:
for `T(x) = x ^ 2 / 2` on `[0, 1]`, `T` maps `[0, 1]` into `[0, 1]`, `L_{[0, 1]}(T) = 1`,
`sup_{x ∈ [0, 1]} ρ(T'(x)) = 1`, while `Lip_{[0, 1]}(T) = 0`. -/
theorem counterexample_prop1_iii :
    let D : Set ℝ := Icc 0 1
    let T : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    IsLipschitzSelfMap D T ∧
      Differentiable ℝ T ∧
      lipNumber D T = 0 ∧
      (⨆ x : D, opSpectralRadius (fderiv ℝ T x.1)) = 1 := by
  dsimp only
  let D : Set ℝ := Icc 0 1
  let T : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  have hT_diff : Differentiable ℝ T := fun x ↦ ((hasDerivAt_pow 2 x).div_const 2).differentiableAt
  have hT_deriv : ∀ x : ℝ, deriv T x = x := fun x ↦ by
    have hd : HasDerivAt T x x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    exact hd.deriv
  have hT_maps : MapsTo T D D := fun x hx ↦ by
    rw [mem_Icc] at hx ⊢
    dsimp only [T]
    refine ⟨by positivity, ?_⟩
    have hsq : x ^ 2 ≤ 1 := by nlinarith
    linarith
  have hT_lip : IsLipschitzOn D T := by
    refine ⟨1, ?_⟩
    refine (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_deriv_le (fun x _ ↦ hT_diff x)
      fun x hx ↦ ?_
    rw [hT_deriv x]
    rw [mem_Icc] at hx
    exact NNReal.coe_le_coe.mp (by simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2)
  have hT_self : IsLipschitzSelfMap D T := ⟨hT_maps, hT_lip⟩
  have hiter_formula : ∀ n : ℕ, ∀ x : ℝ, T^[n] x = 2 * (x / 2) ^ (2 ^ n) := by
    intro n x
    induction n with
    | zero => simp; ring
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp only [T]
      rw [mul_pow, ← pow_mul, ← pow_succ]
      ring
  have hiter_bound : ∀ n : ℕ, 0 < n →
      lubLip D (T^[n]) ≤ (2 ^ n : ℝ) * (1 / 2 : ℝ) ^ (2 ^ n - 1) := by
    intro n _
    refine lubLip_le_of_forall (by positivity) fun x hx y hy ↦ ?_
    have hdiff_n : Differentiable ℝ (T^[n]) := fun z ↦ by
      have heq : T^[n] = fun t : ℝ ↦ 2 * (t / 2) ^ (2 ^ n) := funext (hiter_formula n)
      rw [heq]
      exact ((((hasDerivAt_id z).div_const 2).pow (2 ^ n)).const_mul 2).differentiableAt
    have hderiv_n : ∀ z : ℝ, deriv (T^[n]) z = (2 ^ n : ℝ) * (z / 2) ^ (2 ^ n - 1) := fun z ↦ by
      have heq : T^[n] = fun t : ℝ ↦ 2 * (t / 2) ^ (2 ^ n) := funext (hiter_formula n)
      rw [heq]
      have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) z := (hasDerivAt_id z).div_const 2
      have h2 : HasDerivAt (fun t : ℝ ↦ (t / 2) ^ (2 ^ n))
          ((2 ^ n : ℕ) * (z / 2) ^ (2 ^ n - 1) * (1 / 2 : ℝ)) z := h1.pow (2 ^ n)
      have h3 := h2.const_mul 2
      convert h3.deriv using 1
      push_cast
      ring
    let K : ℝ≥0 := ⟨(2 ^ n : ℝ) * (1 / 2 : ℝ) ^ (2 ^ n - 1), by positivity⟩
    have hlip_n : LipschitzOnWith K (T^[n]) D := by
      refine (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_deriv_le (fun z _ ↦ hdiff_n z)
        fun z hz ↦ ?_
      rw [hderiv_n z]
      rw [mem_Icc] at hz
      have hnn : ‖(2 ^ n : ℝ) * (z / 2) ^ (2 ^ n - 1)‖ ≤
          (2 ^ n : ℝ) * (1 / 2 : ℝ) ^ (2 ^ n - 1) := by
        have hzp : 0 ≤ z / 2 := by linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hzp _))]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hzp (by linarith) _) (by positivity)
      exact NNReal.coe_le_coe.mp hnn
    exact hlip_n.dist_le_mul x hx y hy
  have hlip_zero : lipNumber D T = 0 := by
    refine le_antisymm ?_ (lipNumber_nonneg D T)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hpow_ge : ∀ n : ℕ, n ≥ 4 → n ^ 2 ≤ 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hk2 : 2 * k + 1 ≤ k ^ 2 := by nlinarith
        calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
          _ ≤ k ^ 2 + k ^ 2 := Nat.add_le_add_left hk2 _
          _ = 2 * k ^ 2 := (two_mul _).symm
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm
    have hlim_seq : Tendsto (fun n : ℕ ↦ 4 * ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim_seq.eventually_lt_const hε)
    let n := max N 4
    have hn4 : 4 ≤ n := le_max_right N 4
    have hn_pos : 0 < n := by omega
    have hnN : N ≤ n := le_max_left N 4
    have h_exp : n ^ 2 ≤ 2 ^ n := hpow_ge n hn4
    have h_bound_n : (lubLip D (T^[n])) ^ (1 / (n : ℝ)) ≤ 4 * (1 / 2 : ℝ) ^ n := by
      have h_lub : lubLip D (T^[n]) ≤ (4 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n) ^ n := by
        have hstep1 := hiter_bound n hn_pos
        have h12pow : (1 / 2 : ℝ) ^ (2 ^ n - 1) ≤ (1 / 2 : ℝ) ^ (n ^ 2) * 2 := by
          have h1 : (2 ^ n - 1 : ℕ) + 1 = 2 ^ n := Nat.sub_add_cancel (Nat.one_le_two_pow)
          have h2 : ((1 / 2 : ℝ) ^ (2 ^ n - 1)) = 2 * (1 / 2 : ℝ) ^ (2 ^ n) := by
            conv_rhs => rw [← h1, pow_succ']
            ring
          rw [h2]
          have h3 : (1 / 2 : ℝ) ^ (2 ^ n) ≤ (1 / 2 : ℝ) ^ (n ^ 2) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) h_exp
          linarith
        have h2le : (2 : ℝ) * (2 : ℝ) ^ n ≤ 4 ^ n := by
          have h2n : (2 : ℝ) ≤ 2 ^ n := by
            have : 1 ≤ n := by omega
            exact le_self_pow₀ (by norm_num) (by omega)
          have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
          nlinarith
        have hsq : n ^ 2 = n * n := sq n
        have hpow_mul : (1 / 2 : ℝ) ^ (n ^ 2) = ((1 / 2 : ℝ) ^ n) ^ n := by
          rw [hsq, pow_mul]
        calc lubLip D (T^[n])
            ≤ (2 ^ n : ℝ) * (1 / 2 : ℝ) ^ (2 ^ n - 1) := hstep1
          _ ≤ (2 ^ n : ℝ) * ((1 / 2 : ℝ) ^ (n ^ 2) * 2) := by
              gcongr
          _ = (2 * (2 ^ n : ℝ)) * ((1 / 2 : ℝ) ^ n) ^ n := by
              rw [hpow_mul]; ring
          _ ≤ (4 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n) ^ n := by
              gcongr
      calc (lubLip D (T^[n])) ^ (1 / (n : ℝ))
          ≤ ((4 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n) ^ n) ^ (1 / (n : ℝ)) :=
            Real.rpow_le_rpow (lubLip_nonneg D _) h_lub (by positivity)
        _ = ((4 * (1 / 2 : ℝ) ^ n) ^ n) ^ (1 / (n : ℝ)) := by
            rw [mul_pow]
        _ = 4 * (1 / 2 : ℝ) ^ n := by
            rw [show (1 : ℝ) / (n : ℝ) = ((n : ℝ))⁻¹ from one_div _,
              Real.pow_rpow_inv_natCast (by positivity) hn_pos.ne']
    exact (lipNumber_le_rpow D T hn_pos.ne').trans (h_bound_n.trans (hN n hnN).le)
  have h_sup : (⨆ x : D, opSpectralRadius (fderiv ℝ T x.1)) = 1 := by
    have hpt : ∀ x : D, opSpectralRadius (fderiv ℝ T x.1) = x.1 := fun x ↦ by
      have hf : fderiv ℝ T x.1 = x.1 • ContinuousLinearMap.id ℝ ℝ := by
        apply ContinuousLinearMap.ext
        intro y
        rw [fderiv_eq_smul_deriv, hT_deriv x.1, smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul, smul_eq_mul, mul_comm]
      rw [hf, opSpectralRadius_def]
      have hpow_norm : ∀ n : ℕ+,
          ‖(x.1 • ContinuousLinearMap.id ℝ ℝ) ^ (n : ℕ)‖ = x.1 ^ (n : ℕ) := fun n ↦ by
        have hpow : (x.1 • ContinuousLinearMap.id ℝ ℝ) ^ (n : ℕ) =
            (x.1 ^ (n : ℕ)) • ContinuousLinearMap.id ℝ ℝ := by
          apply ContinuousLinearMap.ext
          intro y
          induction (n : ℕ) with
          | zero => simp
          | succ k ih =>
            simp only [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
              smul_apply, ih, ContinuousLinearMap.id_apply, smul_eq_mul]
            ring
        rw [hpow, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg x.2.1 _),
          ContinuousLinearMap.norm_id, mul_one]
      have hconst : ∀ n : ℕ+,
          ‖(x.1 • ContinuousLinearMap.id ℝ ℝ) ^ (n : ℕ)‖ ^ (1 / ((n : ℕ) : ℝ)) = x.1 := fun n ↦ by
        rw [hpow_norm n, ← Real.rpow_natCast x.1 n, ← Real.rpow_mul x.2.1,
          mul_one_div_cancel (Nat.cast_ne_zero.mpr n.pos.ne'), Real.rpow_one]
      simp_rw [hconst]
      exact ciInf_const
    simp_rw [hpt]
    refine le_antisymm ?_ ?_
    · exact ciSup_le fun x ↦ x.2.2
    · have hbdd : BddAbove (range fun x : D ↦ (x : ℝ)) := ⟨1, by rintro _ ⟨x, rfl⟩; exact x.2.2⟩
      exact le_ciSup hbdd ⟨1, mem_Icc.mpr ⟨zero_le_one, le_rfl⟩⟩
  exact ⟨hT_self, hT_diff, hlip_zero, h_sup⟩

end Prop1Counterexamples

end Papers.arxiv_2604_24037
