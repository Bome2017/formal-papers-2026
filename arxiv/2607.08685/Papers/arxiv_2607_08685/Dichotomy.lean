module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunyi (Mark) Ma, "A Short Proof of Optimal
   Regularity for minimizers of the Alt-Phillips Problem", arXiv:2607.08685,
   https://arxiv.org/abs/2607.08685. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2607_08685.Defs
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Basic
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Diffeomorph

import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.PDE.Harnack.PoissonKernel
import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Dichotomy Argument for Alt–Phillips Minimizers

Formalizes Proposition `prop:dichotomy_argument` (Section 3 of
`main.tex`, `arXiv:2607.08685`) under standard Lean axioms.

For any dimension $d \ge 1$ and exponent $\gamma \in (0, 1)$, there exist a universal amplitude
constant $C_0 = C_0(d, \gamma) \ge 1$, a radius map $\eta = \eta(d, \gamma, \cdot)$ with
$\eta(\varepsilon) \in (0, 1/2)$ for every $\varepsilon \in (0, 1)$ (independent of $\xi$), and a
positivity-ratio map $c_0 = c_0(d, \gamma, \cdot)$ with $c_0(\xi) \in (0, 1)$ for every
$\xi \in (0, 1/2]$ (independent of $\varepsilon$), such that for any $\varepsilon \in (0, 1)$ and
$\xi \in (0, 1/2]$, there exists $a_* = a_*(d, \gamma, \varepsilon, \xi) \ge 1$ so that every
nonnegative $\lambda$-Alt–Phillips minimizer $u \in W^{1,2}(B_1)$ ($\lambda \in [0, 1]$) with
$\left(\fint_{B_1} u^2\right)^{1/2} = a \ge a_*$ satisfies either the $\beta$-decay alternative
$$\xi^{-\beta} \left(\fint_{B_\xi} u^2\right)^{1/2} \le \frac{1}{2} a$$
or the positive constant approximation alternative
$$c_0(\xi) a \le m \le C_0 a \quad \text{and} \quad
  \left(\fint_{B_{\eta(\varepsilon)}} |u - m|^2\,dx\right)^{1/2} \le \varepsilon a$$
for $m = a h(0)$, where $h$ is the harmonic replacement of $u / a$ on $B_1$ and
$\beta = \frac{2}{2 - \gamma}$.

## Main declarations

All public declarations are in the `Papers.arxiv_2607_08685` namespace:

* `dichotomy_argument_lambda`: the $\lambda$-parameterized dichotomy proposition for
  $\lambda \in [0, 1]$ with universal $C_0(d, \gamma) \ge 1$, $\xi$-independent
  $\eta(d, \gamma, \varepsilon)$, and $\varepsilon$-independent $c_0(d, \gamma, \xi)$.
* `dichotomy_argument`: the Alt–Phillips minimizer specialization ($\lambda = 1$) preserving the
  full parameter-independence hierarchy of `prop:dichotomy_argument`.

## Source correspondence

Corresponds to Section 3, Proposition `prop:dichotomy_argument` of
`main.tex` (`arXiv:2607.08685`).

-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.MeasureTheory TauCeti.PDE PDE
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

namespace Papers.arxiv_2607_08685

/-! ### Quantitative constants for the dichotomy alternatives -/

section Constants

private def dichotomyAmplitudeBound (d : ℕ) : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2 + 1)

private lemma one_le_dichotomyAmplitudeBound (d : ℕ) : 1 ≤ dichotomyAmplitudeBound d :=
  Real.one_le_rpow (by norm_num) (by positivity)

private def dichotomyDecayConst (d : ℕ) : ℝ := 3 * 2 ^ (3 * d + 8) * ((d : ℝ) + 1) ^ 2

private lemma one_lt_dichotomyDecayConst (d : ℕ) : 1 < dichotomyDecayConst d := by
  dsimp only [dichotomyDecayConst]
  have hpow : (256 : ℝ) ≤ 2 ^ (3 * d + 8) := by
    have hle : (2 : ℝ) ^ 8 ≤ (2 : ℝ) ^ (3 * d + 8) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hsq : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  nlinarith

private def dichotomySmallEta (d : ℕ) (ε : ℝ) : ℝ :=
  ε / (2 * Real.sqrt (dichotomyDecayConst d))

private lemma dichotomySmallEta_mem_Ioo (d : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    dichotomySmallEta d ε ∈ Set.Ioo 0 (1 / 2) := by
  have hD := one_lt_dichotomyDecayConst d
  have hsqrt : 1 < Real.sqrt (dichotomyDecayConst d) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hD
  refine ⟨div_pos hε0 (mul_pos zero_lt_two (by linarith)), ?_⟩
  rw [dichotomySmallEta, div_lt_div_iff₀ (by linarith) zero_lt_two]
  linarith

private lemma dichotomySmallEta_sq_mul (d : ℕ) (ε : ℝ) :
    2 * dichotomyDecayConst d * dichotomySmallEta d ε ^ 2 = (1 / 2) * ε ^ 2 := by
  have hD : 0 < dichotomyDecayConst d := zero_lt_one.trans (one_lt_dichotomyDecayConst d)
  dsimp only [dichotomySmallEta]
  rw [div_pow, mul_pow, Real.sq_sqrt hD.le]
  field_simp [hD.ne']

private def dichotomySmallC0 (d : ℕ) (γ ξ : ℝ) : ℝ :=
  ξ ^ altPhillipsExponent γ / (4 * (3 : ℝ) ^ d)

private lemma dichotomySmallC0_mem_Ioo (d : ℕ) {γ : ℝ} (hγ1 : γ < 1)
    {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1 / 2) :
    dichotomySmallC0 d γ ξ ∈ Set.Ioo 0 1 := by
  have hpow0 : 0 < ξ ^ altPhillipsExponent γ := Real.rpow_pos_of_pos hξ0 _
  have hpow1 : ξ ^ altPhillipsExponent γ ≤ 1 :=
    Real.rpow_le_one hξ0.le (hξ1.trans (by norm_num)) (altPhillipsExponent_pos hγ1).le
  have h3d : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  refine ⟨div_pos hpow0 (by positivity), ?_⟩
  rw [dichotomySmallC0, div_lt_one (by positivity)]; linarith

private lemma dichotomySmallC0_sq_mul (d : ℕ) (γ : ℝ) {ξ : ℝ} (hξ0 : 0 < ξ) :
    2 * (9 : ℝ) ^ d * ξ ^ (-2 * altPhillipsExponent γ) * dichotomySmallC0 d γ ξ ^ 2 = 1 / 8 := by
  set β : ℝ := altPhillipsExponent γ
  dsimp only [dichotomySmallC0]
  have hpow_cancel : ξ ^ (-2 * β) * (ξ ^ β) ^ 2 = 1 := by
    rw [← Real.rpow_two (ξ ^ β), ← Real.rpow_mul hξ0.le, ← Real.rpow_add hξ0]
    have hexp : -2 * β + β * 2 = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have h9 : (9 : ℝ) ^ d = ((3 : ℝ) ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h3ne : (3 : ℝ) ^ d ≠ 0 := (pow_pos (by norm_num : (0 : ℝ) < 3) d).ne'
  calc 2 * (9 : ℝ) ^ d * ξ ^ (-2 * β) * (ξ ^ β / (4 * (3 : ℝ) ^ d)) ^ 2
      = 2 * ((3 : ℝ) ^ d) ^ 2 / (16 * ((3 : ℝ) ^ d) ^ 2) * (ξ ^ (-2 * β) * (ξ ^ β) ^ 2) := by
          rw [h9]; ring
    _ = 1 / 8 := by rw [hpow_cancel, mul_one]; field_simp [h3ne]; norm_num

private def dichotomyThresholdA (d : ℕ) (γ ε ξ : ℝ) : ℝ :=
  48 + 384 * ξ ^ (-(d : ℝ) - 2 * altPhillipsExponent γ) +
    96 * dichotomySmallEta d ε ^ (-(d : ℝ)) * ε ^ (-2 : ℝ)

private lemma dichotomyThresholdA_terms_pos (d : ℕ) (γ ε ξ : ℝ) (hε0 : 0 < ε) (hξ0 : 0 < ξ) :
    0 < 384 * ξ ^ (-(d : ℝ) - 2 * altPhillipsExponent γ) ∧
      0 < 96 * dichotomySmallEta d ε ^ (-(d : ℝ)) * ε ^ (-2 : ℝ) := by
  have hη0 : 0 < dichotomySmallEta d ε :=
    div_pos hε0 (mul_pos zero_lt_two
      (Real.sqrt_pos.2 (zero_lt_one.trans (one_lt_dichotomyDecayConst d))))
  exact ⟨mul_pos (by norm_num) (Real.rpow_pos_of_pos hξ0 _),
    mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hη0 _)) (Real.rpow_pos_of_pos hε0 _)⟩

private lemma dichotomyThresholdA_xi_bound {d : ℕ} {γ ε ξ a : ℝ}
    (hε0 : 0 < ε) (hξ0 : 0 < ξ) (ha : dichotomyThresholdA d γ ε ξ ≤ a) :
    48 * ξ ^ (-(d : ℝ) - 2 * altPhillipsExponent γ) * a⁻¹ ≤ 1 / 8 := by
  have h2 := (dichotomyThresholdA_terms_pos d γ ε ξ hε0 hξ0).2
  set X : ℝ := ξ ^ (-(d : ℝ) - 2 * altPhillipsExponent γ)
  have hX : 0 < X := Real.rpow_pos_of_pos hξ0 _
  have hle : 384 * X ≤ a := by dsimp only [dichotomyThresholdA] at ha; linarith
  have hinv : a⁻¹ ≤ (384 * X)⁻¹ := inv_anti₀ (by positivity) hle
  calc 48 * X * a⁻¹ ≤ 48 * X * (384 * X)⁻¹ := by gcongr
    _ = 1 / 8 := by field_simp [hX.ne']; norm_num

private lemma dichotomyThresholdA_eta_bound {d : ℕ} {γ ε ξ a : ℝ}
    (hε0 : 0 < ε) (hξ0 : 0 < ξ) (ha : dichotomyThresholdA d γ ε ξ ≤ a) :
    48 * dichotomySmallEta d ε ^ (-(d : ℝ)) * a⁻¹ ≤ (1 / 2) * ε ^ 2 := by
  have h1 := (dichotomyThresholdA_terms_pos d γ ε ξ hε0 hξ0).1
  have hη0 : 0 < dichotomySmallEta d ε :=
    div_pos hε0 (mul_pos zero_lt_two
      (Real.sqrt_pos.2 (zero_lt_one.trans (one_lt_dichotomyDecayConst d))))
  set Y : ℝ := dichotomySmallEta d ε ^ (-(d : ℝ))
  have hY : 0 < Y := Real.rpow_pos_of_pos hη0 _
  have hε_inv : 0 < ε ^ (-2 : ℝ) := Real.rpow_pos_of_pos hε0 _
  have hle : 96 * Y * ε ^ (-2 : ℝ) ≤ a := by dsimp only [dichotomyThresholdA] at ha; linarith
  have hinv : a⁻¹ ≤ (96 * Y * ε ^ (-2 : ℝ))⁻¹ := inv_anti₀ (by positivity) hle
  have hε_sq : (ε ^ (-2 : ℝ))⁻¹ = ε ^ 2 := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hε0.le, inv_inv, Real.rpow_two]
  calc 48 * Y * a⁻¹ ≤ 48 * Y * (96 * Y * ε ^ (-2 : ℝ))⁻¹ := by gcongr
    _ = (48 * Y / (96 * Y)) * (ε ^ (-2 : ℝ))⁻¹ := by ring
    _ = (1 / 2) * ε ^ 2 := by rw [hε_sq]; field_simp [hY.ne']; norm_num

end Constants

/-! ### Rescaling and harmonic replacement bounds on the unit ball -/

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

section RescalingAndHarmonic

private lemma unitBallOpens_subset_ball (d : ℕ) :
    (unitBallOpens (Euc d) : Set (Euc d)) ⊆ Metric.ball (0 : Euc d) 1 := by
  rw [coe_unitBallOpens]

private lemma w1p_value_sub_eq {d : ℕ} (a b : W1p volume (unitBallOpens (Euc d)) 2) :
    W1p.value (a - b) = W1p.value a - W1p.value b := by
  rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]

private lemma w1p_value_smul_ae {d : ℕ} (c : ℝ) (u : W1p volume (unitBallOpens (Euc d)) 2) :
    (W1p.value (c • u) : Euc d → ℝ) =ᵐ[volume.restrict (unitBallOpens (Euc d))]
      fun x => c * W1p.value u x := by
  rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
  exact (Lp.coeFn_smul c (W1p.value u)).mono fun x hx => by rw [hx, Pi.smul_apply, smul_eq_mul]

private lemma rescaled_unitBall_L2_eq_one {d : ℕ} {u : W1p volume (unitBallOpens (Euc d)) 2}
    {a : ℝ} (ha0 : 0 < a)
    (ha_eq : Real.sqrt (⨍ x in Metric.ball (0 : Euc d) 1, (W1p.value u x) ^ 2 ∂volume) = a) :
    ⨍ x in Metric.ball (0 : Euc d) 1, (W1p.value (a⁻¹ • u) x) ^ 2 ∂volume = 1 := by
  have havg_nonneg : 0 ≤ ⨍ x in Metric.ball (0 : Euc d) 1, (W1p.value u x) ^ 2 ∂volume := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun _ => sq_nonneg _)
  have hsq_eq : ⨍ x in Metric.ball (0 : Euc d) 1, (W1p.value u x) ^ 2 ∂volume = a ^ 2 := by
    calc ⨍ x in Metric.ball (0 : Euc d) 1, (W1p.value u x) ^ 2 ∂volume
        = Real.sqrt (⨍ x in Metric.ball (0 : Euc d) 1,
            (W1p.value u x) ^ 2 ∂volume) ^ 2 := (Real.sq_sqrt havg_nonneg).symm
      _ = a ^ 2 := by rw [ha_eq]
  have hsmul : (W1p.value (a⁻¹ • u) : Euc d → ℝ) =ᵐ[volume.restrict (Metric.ball 0 1)]
      fun x => a⁻¹ * W1p.value u x := by
    simpa only [coe_unitBallOpens] using w1p_value_smul_ae a⁻¹ u
  have hae : (fun x => (W1p.value (a⁻¹ • u) x) ^ 2) =ᵐ[volume.restrict (Metric.ball 0 1)]
      fun x => (a⁻¹) ^ 2 * (W1p.value u x) ^ 2 :=
    hsmul.mono fun x hx => by dsimp only; rw [hx, mul_pow]
  rw [average_congr hae]
  simp_rw [← smul_eq_mul (a := (a⁻¹) ^ 2)]
  rw [average_const_smul, smul_eq_mul, hsq_eq]
  field_simp [ha0.ne']

private lemma altPhillips_rescaled_potential_bound {γ lam a : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (ha1 : 1 ≤ a) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    0 ≤ lam * a ^ (γ - 1) * (max z 0) ^ γ ∧
      lam * a ^ (γ - 1) * (max z 0) ^ γ ≤ 1 * (1 + z ^ 2) := by
  have ha_pos : 0 < a := by linarith
  have hpos_rpow : 0 ≤ (max z 0) ^ γ := Real.rpow_nonneg (le_max_right z 0) γ
  have ha_rpow_nonneg : 0 ≤ a ^ (γ - 1) := Real.rpow_nonneg ha_pos.le _
  refine ⟨mul_nonneg (mul_nonneg hlam.1 ha_rpow_nonneg) hpos_rpow, ?_⟩
  have ha_rpow_le : a ^ (γ - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1 (by linarith)
  have hlam_a : lam * a ^ (γ - 1) ≤ 1 := by
    nlinarith [hlam.1, hlam.2, ha_rpow_nonneg, ha_rpow_le]
  have h1 : lam * a ^ (γ - 1) * (max z 0) ^ γ ≤ (max z 0) ^ γ := by nlinarith
  have h2 : (max z 0) ^ γ ≤ 1 + z ^ 2 := by
    rcases le_or_gt (max z 0) 1 with hm | hm
    · calc (max z 0) ^ γ ≤ (1 : ℝ) ^ γ := Real.rpow_le_rpow (le_max_right z 0) hm hγ0.le
        _ = 1 := Real.one_rpow γ
        _ ≤ 1 + z ^ 2 := by linarith [sq_nonneg z]
    · have hz1 : 1 < z := (lt_max_iff.1 hm).resolve_right (by norm_num)
      rw [max_eq_left (by linarith)]
      calc z ^ γ ≤ z ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz1.le (by linarith)
        _ = z ^ 2 := Real.rpow_two z
        _ ≤ 1 + z ^ 2 := by linarith
  linarith

private lemma isPerturbedDirichletMinimizer_smul_altPhillips {d : ℕ} {γ lam a : ℝ}
    (ha1 : 1 ≤ a)
    {u : W1p volume (unitBallOpens (Euc d)) 2}
    (hu_min : IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam
      (unitBallOpens (Euc d)) u) :
    IsPerturbedDirichletMinimizer (fun _ z => lam * a ^ (γ - 1) * (max z 0) ^ γ)
      a⁻¹ (unitBallOpens (Euc d)) (a⁻¹ • u) := by
  have ha_pos : 0 < a := by linarith
  let F₁ : Euc d → ℝ → ℝ := fun _ z => (max z 0) ^ γ
  let F₂ : Euc d → ℝ → ℝ := fun _ z => lam * a ^ (γ - 1) * (max z 0) ^ γ
  have henergy_scale : ∀ y : W1p volume (unitBallOpens (Euc d)) 2,
      perturbedDirichletEnergy F₁ lam (unitBallOpens (Euc d)) (a • y) =
        a ^ 2 * perturbedDirichletEnergy F₂ a⁻¹ (unitBallOpens (Euc d)) y := by
    intro y
    rw [perturbedDirichletEnergy_def, perturbedDirichletEnergy_def, ← integral_const_mul (a ^ 2)]
    refine integral_congr_ae ?_
    have hgrad : (W1p.gradient (a • y) : Euc d → Euc d) =ᵐ[
        volume.restrict (unitBallOpens (Euc d))] fun x => a • W1p.gradient y x := by
      rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
      exact Lp.coeFn_smul a (W1p.gradient y)
    filter_upwards [w1p_value_smul_ae a y, hgrad] with x hvx hgx
    rw [hvx, hgx, norm_smul, Real.norm_of_nonneg ha_pos.le, mul_pow]
    dsimp only [F₁, F₂]
    have hmax : max (a * W1p.value y x) 0 = a * max (W1p.value y x) 0 := by
      rw [mul_max_of_nonneg (W1p.value y x) 0 ha_pos.le, mul_zero]
    rw [hmax, Real.mul_rpow ha_pos.le (le_max_right _ _)]
    have hexp : a ^ 2 * (a⁻¹ * (lam * a ^ (γ - 1))) = lam * a ^ γ := by
      have h1 : a ^ 2 * (a⁻¹ * (lam * a ^ (γ - 1))) = lam * (a * a ^ (γ - 1)) := by
        field_simp [ha_pos.ne']
      have h2 : a * a ^ (γ - 1) = a ^ γ := by
        conv_lhs => arg 1; rw [← Real.rpow_one a]
        rw [← Real.rpow_add ha_pos, add_sub_cancel]
      rw [h1, h2]
    rw [← mul_assoc lam (a ^ γ) _, ← hexp]
    ring
  rw [isPerturbedDirichletMinimizer_iff]
  intro φ hφ
  have hsub : a • (a⁻¹ • u + φ) - u ∈ w1p0Submodule volume (unitBallOpens (Euc d)) 2 := by
    rw [smul_add, smul_inv_smul₀ ha_pos.ne', add_sub_cancel_left]
    exact Submodule.smul_mem _ a hφ
  have hmin_a := hu_min (a • (a⁻¹ • u + φ)) hsub
  rw [henergy_scale (a⁻¹ • u + φ)] at hmin_a
  have hu_eq : u = a • (a⁻¹ • u) := (smul_inv_smul₀ ha_pos.ne' u).symm
  have hmin_u : a ^ 2 * perturbedDirichletEnergy F₂ a⁻¹ (unitBallOpens (Euc d)) (a⁻¹ • u) =
      perturbedDirichletEnergy F₁ lam (unitBallOpens (Euc d)) u := by
    conv_rhs => rw [hu_eq, henergy_scale (a⁻¹ • u)]
  rw [← hmin_u] at hmin_a
  exact le_of_mul_le_mul_left hmin_a (sq_pos_of_pos ha_pos)

private lemma harmonic_absorb_real {δ V₁ gw vh vwh vw : ℝ}
    (hδ0 : 0 < δ) (h48 : 48 * δ ≤ 1) (hV₁ : 0 < V₁)
    (hgw0 : 0 ≤ gw) (hvw : vw ≤ V₁) (hvwh : vwh ≤ 4 * gw)
    (hvh : vh ≤ 2 * vw + 2 * vwh) (hgrad : gw ≤ δ * (V₁ + vh)) :
    vwh ≤ 24 * δ * V₁ ∧ vh ≤ 3 * V₁ := by
  have h1 : gw ≤ 3 * δ * V₁ + 8 * δ * gw :=
    calc gw ≤ δ * (V₁ + vh) := hgrad
      _ ≤ δ * (V₁ + (2 * V₁ + 2 * (4 * gw))) := by gcongr; linarith
      _ = 3 * δ * V₁ + 8 * δ * gw := by ring
  have h8 : 8 * δ ≤ 1 / 2 := by linarith
  have h8gw : 8 * δ * gw ≤ (1 / 2) * gw := mul_le_mul_of_nonneg_right h8 hgw0
  have hgw_bd : gw ≤ 6 * δ * V₁ := by linarith
  have hvwh_bd : vwh ≤ 24 * δ * V₁ := by linarith
  have h24 : 24 * δ ≤ 1 / 2 := by linarith
  have h24V : 24 * δ * V₁ ≤ (1 / 2) * V₁ := mul_le_mul_of_nonneg_right h24 hV₁.le
  exact ⟨hvwh_bd, by linarith⟩

private lemma norm_grad_sub_sq_le_of_harmonic (n : ℕ)
    {G : Euc (n + 1) → ℝ → ℝ} (hG_meas : Measurable (Function.uncurry G))
    {δ : ℝ} (hδ0 : 0 < δ) (hG_bd : ∀ x z, 0 ≤ G x z ∧ G x z ≤ 1 * (1 + z ^ 2))
    {w h : W1p volume (unitBallOpens (Euc (n + 1))) 2}
    (hwh : w - h ∈ w1p0Submodule volume (unitBallOpens (Euc (n + 1))) 2)
    (hh_harm : ∀ φ : W1p0 volume (unitBallOpens (Euc (n + 1))) 2,
      energyFormH1 (fun _ => 1) 0 0 h φ = 0)
    (hw_min : IsPerturbedDirichletMinimizer G δ (unitBallOpens (Euc (n + 1))) w) :
    ‖W1p.gradient (w - h)‖ ^ 2 ≤
      δ * (volume.real (Metric.ball (0 : Euc (n + 1)) 1) + ‖W1p.value h‖ ^ 2) := by
  have hB1_lt : volume (unitBallOpens (Euc (n + 1)) : Set (Euc (n + 1))) ≠ ⊤ := by
    rw [coe_unitBallOpens]
    exact (measure_ball_lt_top (x := (0 : Euc (n + 1))) (r := 1)).ne
  have hinner0 : ⟪W1p.gradient h, W1p.gradient (w - h)⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have h0 := hh_harm ⟨w - h, hwh⟩
    rw [energyFormH1_zero_zero_eq_setIntegral] at h0
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans h0
    simp [EuclideanSpace.inner_eq_star_dotProduct]
  have hpyth : ‖W1p.gradient w‖ ^ 2 = ‖W1p.gradient h‖ ^ 2 + ‖W1p.gradient (w - h)‖ ^ 2 := by
    have hsplit : W1p.gradient w = W1p.gradient h + W1p.gradient (w - h) :=
      eq_add_of_sub_eq' (W1p.gradient_sub w h).symm
    rw [hsplit, norm_add_sq_real, hinner0]; ring
  have hhw : h - w ∈ w1p0Submodule volume (unitBallOpens (Euc (n + 1))) 2 := by
    rw [← neg_sub]
    exact Submodule.neg_mem (w1p0Submodule volume (unitBallOpens (Euc (n + 1))) 2).toSubmodule hwh
  have henergy := hw_min.le_of_sub_mem hhw
  rw [perturbedDirichletEnergy_eq_norm_gradient_sq_add G δ (unitBallOpens (Euc (n + 1))) w
      (integrableOn_comp_value_of_nonneg_of_le_mul_one_add_sq hB1_lt hG_meas hG_bd w),
    perturbedDirichletEnergy_eq_norm_gradient_sq_add G δ (unitBallOpens (Euc (n + 1))) h
      (integrableOn_comp_value_of_nonneg_of_le_mul_one_add_sq hB1_lt hG_meas hG_bd h)] at henergy
  have hw_G_nonneg : 0 ≤ δ * ∫ x in unitBallOpens (Euc (n + 1)), G x (W1p.value w x) :=
    mul_nonneg hδ0.le
      (setIntegral_nonneg (unitBallOpens (Euc (n + 1))).isOpen.measurableSet
        fun x _ => (hG_bd x _).1)
  have hgrad_G : ‖W1p.gradient (w - h)‖ ^ 2 ≤
      δ * ∫ x in unitBallOpens (Euc (n + 1)), G x (W1p.value h x) := by
    linarith
  have hdom : IntegrableOn (fun x => 1 * (1 + (W1p.value h x) ^ 2))
      (unitBallOpens (Euc (n + 1))) volume :=
    ((integrableOn_const hB1_lt).add (Lp.memLp (W1p.value h)).integrable_sq).const_mul 1
  have hG_int_le : ∫ x in unitBallOpens (Euc (n + 1)), G x (W1p.value h x) ≤
      volume.real (Metric.ball (0 : Euc (n + 1)) 1) + ‖W1p.value h‖ ^ 2 := by
    calc ∫ x in unitBallOpens (Euc (n + 1)), G x (W1p.value h x)
        ≤ ∫ x in unitBallOpens (Euc (n + 1)), 1 * (1 + (W1p.value h x) ^ 2) :=
          integral_mono_of_nonneg (ae_of_all _ fun x => (hG_bd x _).1) hdom
            (ae_of_all _ fun x => (hG_bd x _).2)
      _ = volume.real (Metric.ball (0 : Euc (n + 1)) 1) + ‖W1p.value h‖ ^ 2 := by
          have hnorm_sq : ∫ x in (unitBallOpens (Euc (n + 1)) : Set (Euc (n + 1))),
              (W1p.value h x) ^ 2 = ‖W1p.value h‖ ^ 2 := by
            rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.value h)]
            simp only [Real.norm_eq_abs, sq_abs]
          have hvol_eq : volume.real (unitBallOpens (Euc (n + 1)) : Set (Euc (n + 1))) =
              volume.real (Metric.ball (0 : Euc (n + 1)) 1) := by
            rw [coe_unitBallOpens]
          simp_rw [one_mul]
          rw [integral_add (integrableOn_const hB1_lt) (Lp.memLp (W1p.value h)).integrable_sq,
            setIntegral_const, smul_eq_mul, mul_one, hvol_eq, hnorm_sq]
  exact hgrad_G.trans (mul_le_mul_of_nonneg_left hG_int_le hδ0.le)

private lemma harmonic_replacement_L2_algebra (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (h48 : 48 * δ ≤ 1)
    {w h : W1p volume (unitBallOpens (Euc (n + 1))) 2}
    (hw_L2 : ⨍ x in Metric.ball (0 : Euc (n + 1)) 1, (W1p.value w x) ^ 2 ∂volume = 1)
    (hwh : w - h ∈ w1p0Submodule volume (unitBallOpens (Euc (n + 1))) 2)
    (hgrad_le : ‖W1p.gradient (w - h)‖ ^ 2 ≤
      δ * (volume.real (Metric.ball (0 : Euc (n + 1)) 1) + ‖W1p.value h‖ ^ 2)) :
    ‖W1p.value (w - h)‖ ^ 2 ≤
        24 * δ * volume.real (Metric.ball (0 : Euc (n + 1)) 1) ∧
      ‖W1p.value h‖ ^ 2 ≤
        3 * volume.real (Metric.ball (0 : Euc (n + 1)) 1) := by
  set V₁ : ℝ := volume.real (Metric.ball (0 : Euc (n + 1)) 1)
  have hV₁_pos : 0 < V₁ := measureReal_ball_pos volume 0 one_pos
  have hw_val_sq : ‖W1p.value w‖ ^ 2 ≤ V₁ := by
    have hnorm : ∫ x in Metric.ball (0 : Euc (n + 1)) 1, (W1p.value w x) ^ 2 =
        ‖W1p.value w‖ ^ 2 := by
      simp only [← coe_unitBallOpens]
      simpa only [Real.norm_eq_abs, sq_abs] using Lp.integral_norm_sq_eq_norm_sq (W1p.value w)
    rw [← hnorm]
    rw [setAverage_eq, smul_eq_mul, inv_mul_eq_one₀ hV₁_pos.ne'] at hw_L2
    exact hw_L2.symm.le
  have hpoincare : ‖W1p.value (w - h)‖ ^ 2 ≤ 4 * ‖W1p.gradient (w - h)‖ ^ 2 := by
    have hp := W1p.norm_value_le_mul_norm_gradient_of_subset_ball
      (unitBallOpens_subset_ball (n + 1)) hwh
    nlinarith [norm_nonneg (W1p.value (w - h)), norm_nonneg (W1p.gradient (w - h))]
  have hh_val_sq : ‖W1p.value h‖ ^ 2 ≤ 2 * ‖W1p.value w‖ ^ 2 + 2 * ‖W1p.value (w - h)‖ ^ 2 := by
    have hh_eq : W1p.value h = W1p.value w - W1p.value (w - h) := by
      rw [w1p_value_sub_eq, sub_sub_cancel]
    have htri : ‖W1p.value h‖ ≤ ‖W1p.value w‖ + ‖W1p.value (w - h)‖ := by
      rw [hh_eq]; exact norm_sub_le _ _
    nlinarith [norm_nonneg (W1p.value h), norm_nonneg (W1p.value w),
      norm_nonneg (W1p.value (w - h)), sq_nonneg (‖W1p.value w‖ - ‖W1p.value (w - h)‖)]
  exact harmonic_absorb_real hδ0 h48 hV₁_pos (sq_nonneg _) hw_val_sq hpoincare hh_val_sq hgrad_le

private lemma nonneg_of_harmonicOnNhd_of_nonneg_ae {d : ℕ}
    {H : Euc d → ℝ}
    (hH_harm : HarmonicOnNhd H (unitBallOpens (Euc d)))
    (hH_ae : ∀ᵐ x ∂volume.restrict (unitBallOpens (Euc d)), 0 ≤ H x) :
    ∀ z ∈ Metric.ball (0 : Euc d) 1, 0 ≤ H z := by
  rw [coe_unitBallOpens] at hH_harm hH_ae
  intro z hz
  by_contra! hlt
  have hcont : ContinuousAt H z :=
    hH_harm.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz)
  have hev : ∀ᶠ x in 𝓝 z, x ∈ Metric.ball (0 : Euc d) 1 ∧ H x < 0 :=
    Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz) (hcont.eventually (Iio_mem_nhds hlt))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.eventually_iff.1 hev
  have hle : volume (Metric.ball z r) ≤
      volume.restrict (Metric.ball (0 : Euc d) 1) {x | ¬ (0 ≤ H x)} := by
    rw [Measure.restrict_apply' measurableSet_ball]
    exact measure_mono fun x hx => ⟨not_le.2 (hr_sub hx).2, (hr_sub hx).1⟩
  rw [ae_iff.1 hH_ae] at hle
  exact (measure_ball_pos volume z hr_pos).not_ge hle

private lemma harmonic_origin_le_dichotomyAmplitudeBound (n : ℕ)
    {H : Euc (n + 1) → ℝ}
    (hH_harm : HarmonicOnNhd H (unitBallOpens (Euc (n + 1))))
    (hH_sq_int : IntegrableOn (fun x => ‖H x - 0‖ ^ 2) (Metric.ball 0 1) volume)
    (hH_sq_le : ∫ x in Metric.ball (0 : Euc (n + 1)) 1, H x ^ 2 ≤
      3 * volume.real (Metric.ball (0 : Euc (n + 1)) 1)) :
    H 0 ≤ dichotomyAmplitudeBound (n + 1) := by
  set V₁ : ℝ := volume.real (Metric.ball (0 : Euc (n + 1)) 1)
  have hV₁_pos : 0 < V₁ := measureReal_ball_pos volume 0 one_pos
  have hsub_half : Metric.closedBall (0 : Euc (n + 1)) (1 / 2) ⊆
      (unitBallOpens (Euc (n + 1)) : Set (Euc (n + 1))) := by
    rw [coe_unitBallOpens]; exact Metric.closedBall_subset_ball (by norm_num)
  have hpt := (hH_harm.mono hsub_half).measureReal_ball_mul_norm_sq_le_setIntegral (μ := volume)
  have hVhalf : volume.real (Metric.ball (0 : Euc (n + 1)) (1 / 2)) =
      (1 / 2 : ℝ) ^ (n + 1) * V₁ := by
    dsimp only [V₁]
    rw [Measure.addHaar_real_ball_of_pos volume (0 : Euc (n + 1)) (by norm_num),
      finrank_euclideanSpace_fin]
  have hint_mono : ∫ x in Metric.ball (0 : Euc (n + 1)) (1 / 2), H x ^ 2 ≤
      ∫ x in Metric.ball (0 : Euc (n + 1)) 1, H x ^ 2 := by
    have h := setIntegral_mono_set (by simpa only [sub_zero] using hH_sq_int)
      (ae_of_all _ fun _ => sq_nonneg _)
      (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)).eventuallySubset
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have h_half_le : (1 / 2 : ℝ) ^ (n + 1) * V₁ * H 0 ^ 2 ≤ 3 * V₁ := by
    rw [hVhalf] at hpt; simp only [Real.norm_eq_abs, sq_abs] at hpt
    exact hpt.trans (hint_mono.trans hH_sq_le)
  have h2mul : V₁ * H 0 ^ 2 ≤ V₁ * (3 * (2 : ℝ) ^ (n + 1)) := by
    have hmul := mul_le_mul_of_nonneg_left h_half_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1))
    have hlhs : (2 : ℝ) ^ (n + 1) * ((1 / 2 : ℝ) ^ (n + 1) * V₁ * H 0 ^ 2) = V₁ * H 0 ^ 2 := by
      rw [← mul_assoc, ← mul_assoc, ← mul_pow]; norm_num
    have hrhs : (2 : ℝ) ^ (n + 1) * (3 * V₁) = V₁ * (3 * (2 : ℝ) ^ (n + 1)) := by ring
    linarith
  have hsq_le : H 0 ^ 2 ≤ 3 * (2 : ℝ) ^ (n + 1) := le_of_mul_le_mul_left h2mul hV₁_pos
  have hM_sq : dichotomyAmplitudeBound (n + 1) ^ 2 = 4 * (2 : ℝ) ^ (n + 1) := by
    dsimp only [dichotomyAmplitudeBound]
    rw [← Real.rpow_two, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : (((n + 1 : ℕ) : ℝ) / 2 + 1) * 2 = ((n + 1 : ℕ) : ℝ) + 2 := by ring
    rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]; norm_num; ring
  have h34 : (3 : ℝ) * (2 : ℝ) ^ (n + 1) ≤ 4 * (2 : ℝ) ^ (n + 1) := by gcongr; norm_num
  have hM_nonneg : 0 ≤ dichotomyAmplitudeBound (n + 1) := by
    dsimp only [dichotomyAmplitudeBound]; positivity
  exact (le_abs_self (H 0)).trans
    (le_of_sq_le_sq (by simpa only [sq_abs] using hsq_le.trans (h34.trans_eq hM_sq.symm)) hM_nonneg)

private lemma exists_nonneg_harmonic_replacement_bounds (n : ℕ)
    {γ lam a : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (ha48 : 48 ≤ a) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {u : W1p volume (unitBallOpens (Euc (n + 1))) 2}
    (hu_nonneg : ∀ᵐ x ∂volume.restrict (unitBallOpens (Euc (n + 1))), 0 ≤ W1p.value u x)
    (hu_eq : Real.sqrt (⨍ x in Metric.ball (0 : Euc (n + 1)) 1,
      (W1p.value u x) ^ 2 ∂volume) = a)
    (hu_min : IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam
      (unitBallOpens (Euc (n + 1))) u) :
    ∃ (h : W1p volume (unitBallOpens (Euc (n + 1))) 2) (H : Euc (n + 1) → ℝ),
      HarmonicOnNhd H (unitBallOpens (Euc (n + 1))) ∧
      (W1p.value h : Euc (n + 1) → ℝ) =ᵐ[volume.restrict (unitBallOpens (Euc (n + 1)))] H ∧
      (∀ z ∈ Metric.ball (0 : Euc (n + 1)) 1, 0 ≤ H z) ∧
      H 0 ≤ dichotomyAmplitudeBound (n + 1) ∧
      ‖W1p.value (a⁻¹ • u - h)‖ ^ 2 ≤
        24 * a⁻¹ * volume.real (Metric.ball (0 : Euc (n + 1)) 1) ∧
      ∫ x in Metric.ball (0 : Euc (n + 1)) 1, H x ^ 2 ≤
        3 * volume.real (Metric.ball (0 : Euc (n + 1)) 1) := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have h48a : 48 * a⁻¹ ≤ 1 := by calc 48 * a⁻¹ ≤ 48 * (48 : ℝ)⁻¹ := by gcongr
    _ = 1 := by norm_num
  set ũ : W1p volume (unitBallOpens (Euc (n + 1))) 2 := a⁻¹ • u
  obtain ⟨h, hwh, hh_harm, ⟨H, hH_harm, hH_ae⟩, _⟩ :=
    exists_sub_mem_w1p0Submodule_harmonicOnNhd_ae_eq_of_subset_ball
      (unitBallOpens_subset_ball (n + 1)) ũ
  have hG_meas : Measurable (Function.uncurry
      fun (_ : Euc (n + 1)) (z : ℝ) => lam * a ^ (γ - 1) * (max z 0) ^ γ) :=
    (continuous_const.mul
      ((continuous_snd.max continuous_const).rpow_const fun _ => Or.inr hγ0.le)).measurable
  have hgrad_le := norm_grad_sub_sq_le_of_harmonic n hG_meas (inv_pos.2 ha0)
    (fun _ z => altPhillips_rescaled_potential_bound hγ0 hγ1 ha1 hlam z) hwh hh_harm
    (isPerturbedDirichletMinimizer_smul_altPhillips ha1 hu_min)
  obtain ⟨hdiff_bd, hh_bd⟩ := harmonic_replacement_L2_algebra n (inv_pos.2 ha0) h48a
    (rescaled_unitBall_L2_eq_one ha0 hu_eq) hwh hgrad_le
  have hũ_nonneg : ∀ᵐ x ∂volume.restrict (unitBallOpens (Euc (n + 1))), 0 ≤ W1p.value ũ x := by
    filter_upwards [hu_nonneg, w1p_value_smul_ae a⁻¹ u] with x hx hsmul
    rw [hsmul]; exact mul_nonneg (inv_nonneg.2 ha0.le) hx
  have hh_nonneg_ae := harmonicReplacement_nonneg_ae_of_nonneg_ae hũ_nonneg hwh hh_harm
  have hH_nonneg_ae : ∀ᵐ x ∂volume.restrict (unitBallOpens (Euc (n + 1))), 0 ≤ H x := by
    filter_upwards [hh_nonneg_ae, hH_ae] with x hx hEq
    exact hEq ▸ hx
  have hH_nonneg : ∀ z ∈ Metric.ball (0 : Euc (n + 1)) 1, 0 ≤ H z :=
    nonneg_of_harmonicOnNhd_of_nonneg_ae hH_harm hH_nonneg_ae
  have hH_ae_ball : (W1p.value h : Euc (n + 1) → ℝ) =ᵐ[volume.restrict (Metric.ball 0 1)] H := by
    simpa only [coe_unitBallOpens] using hH_ae
  have hH_memLp : MemLp H 2 (volume.restrict (Metric.ball 0 1)) := by
    have h1 : MemLp (W1p.value h) 2 (volume.restrict (Metric.ball 0 1)) := by
      simpa only [coe_unitBallOpens] using Lp.memLp (W1p.value h)
    exact h1.ae_eq hH_ae_ball
  have hH_sq_int : IntegrableOn (fun x => ‖H x - 0‖ ^ 2) (Metric.ball 0 1) volume := by
    rw [IntegrableOn]; simpa only [sub_zero] using hH_memLp.integrable_norm_pow two_ne_zero
  have hH_sq_eq : ∫ x in Metric.ball (0 : Euc (n + 1)) 1, H x ^ 2 = ‖W1p.value h‖ ^ 2 := by
    have h1 : ∫ x in Metric.ball (0 : Euc (n + 1)) 1, (W1p.value h x) ^ 2 = ‖W1p.value h‖ ^ 2 := by
      simp only [← coe_unitBallOpens]
      simpa only [Real.norm_eq_abs, sq_abs] using Lp.integral_norm_sq_eq_norm_sq (W1p.value h)
    rw [← h1]
    exact integral_congr_ae (hH_ae_ball.symm.mono fun _ hx => by dsimp only; rw [hx])
  have hH_sq_le : ∫ x in Metric.ball (0 : Euc (n + 1)) 1, H x ^ 2 ≤
      3 * volume.real (Metric.ball (0 : Euc (n + 1)) 1) :=
    hH_sq_eq.trans_le hh_bd
  have hH0_le : H 0 ≤ dichotomyAmplitudeBound (n + 1) :=
    harmonic_origin_le_dichotomyAmplitudeBound n hH_harm hH_sq_int hH_sq_le
  exact ⟨h, H, hH_harm, hH_ae, hH_nonneg, hH0_le, hdiff_bd, hH_sq_le⟩

end RescalingAndHarmonic

/-! ### Subball $L^2$ average comparison estimates -/

section SubballAverageEstimates

private lemma setAverage_ball_sub_mul_sq {d : ℕ}
    (u : W1p volume (unitBallOpens (Euc d)) 2) {a c r : ℝ} (ha : a ≠ 0) (hr1 : r ≤ 1) :
    ⨍ x in Metric.ball (0 : Euc d) r, (W1p.value u x - a * c) ^ 2 ∂volume =
      a ^ 2 * ⨍ x in Metric.ball (0 : Euc d) r, (W1p.value (a⁻¹ • u) x - c) ^ 2 ∂volume := by
  have hae : (fun x => (W1p.value u x - a * c) ^ 2) =ᵐ[volume.restrict (Metric.ball (0 : Euc d) r)]
      fun x => a ^ 2 * (W1p.value (a⁻¹ • u) x - c) ^ 2 := by
    have hsmul : (W1p.value (a⁻¹ • u) : Euc d → ℝ) =ᵐ[volume.restrict (Metric.ball 0 1)]
        fun x => a⁻¹ * W1p.value u x := by
      simpa only [coe_unitBallOpens] using w1p_value_smul_ae a⁻¹ u
    have hsub := ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hr1) hsmul
    refine hsub.mono fun x hx => ?_
    dsimp only; rw [hx]
    have hmul : a * (a⁻¹ * W1p.value u x - c) = W1p.value u x - a * c := by field_simp [ha]
    rw [← hmul, mul_pow]
  rw [average_congr hae]
  simp_rw [← smul_eq_mul (a := a ^ 2)]
  rw [average_const_smul, smul_eq_mul]

private lemma setAverage_ball_sub_sq_le {d : ℕ}
    (ũ h : W1p volume (unitBallOpens (Euc d)) 2) {H : Euc d → ℝ}
    (hH_ae : (W1p.value h : Euc d → ℝ) =ᵐ[volume.restrict (unitBallOpens (Euc d))] H)
    {c r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ⨍ x in Metric.ball (0 : Euc d) r, (W1p.value ũ x - c) ^ 2 ∂volume ≤
      2 * r ^ (-(d : ℝ)) *
        (‖W1p.value (ũ - h)‖ ^ 2 / volume.real (Metric.ball (0 : Euc d) 1)) +
      2 * ⨍ x in Metric.ball (0 : Euc d) r, (H x - c) ^ 2 ∂volume := by
  have hsub : Metric.ball (0 : Euc d) r ⊆ Metric.ball 0 1 := Metric.ball_subset_ball hr1
  have hsub_u : Metric.ball (0 : Euc d) r ⊆ (unitBallOpens (Euc d) : Set (Euc d)) := by
    rw [coe_unitBallOpens]; exact hsub
  set V₁ : ℝ := volume.real (Metric.ball (0 : Euc d) 1)
  have hV₁_pos : 0 < V₁ := measureReal_ball_pos volume 0 one_pos
  have hVr_eq : volume.real (Metric.ball (0 : Euc d) r) = r ^ d * V₁ := by
    dsimp only [V₁]
    rw [Measure.addHaar_real_ball_of_pos volume (0 : Euc d) hr0, finrank_euclideanSpace_fin]
  have hae_diff : (fun x => (W1p.value ũ x - H x) ^ 2) =ᵐ[
      volume.restrict (Metric.ball (0 : Euc d) r)]
      fun x => (W1p.value (ũ - h) x) ^ 2 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_u hH_ae,
      ae_restrict_of_ae_restrict_of_subset hsub_u (W1p.value_sub_ae ũ h)] with x hHx hsub_x
    rw [hsub_x, Pi.sub_apply, hHx]
  have hint_diff : IntegrableOn (fun x => (W1p.value ũ x - H x) ^ 2)
      (Metric.ball (0 : Euc d) r) volume := by
    rw [IntegrableOn]
    exact ((Lp.memLp (W1p.value (ũ - h))).integrable_sq.mono_measure
      (Measure.restrict_mono hsub_u le_rfl)).congr hae_diff.symm
  have hint_H : IntegrableOn (fun x => (H x - c) ^ 2)
      (Metric.ball (0 : Euc d) r) volume := by
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Euc d) 1)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have h1 : MemLp (W1p.value h) 2 (volume.restrict (Metric.ball 0 1)) := by
      simpa only [coe_unitBallOpens] using Lp.memLp (W1p.value h)
    have h2 : (W1p.value h : Euc d → ℝ) =ᵐ[volume.restrict (Metric.ball 0 1)] H := by
      simpa only [coe_unitBallOpens] using hH_ae
    have hH_int1 : IntegrableOn (fun x => (H x - c) ^ 2) (Metric.ball 0 1) volume := by
      rw [IntegrableOn]
      simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
        ((h1.ae_eq h2).sub (memLp_const c)).integrable_norm_pow two_ne_zero
    exact hH_int1.mono_set hsub
  have h1 : ∫ x in Metric.ball (0 : Euc d) r, (W1p.value ũ x - c) ^ 2 ≤
      2 * (∫ x in Metric.ball (0 : Euc d) r, (W1p.value ũ x - H x) ^ 2) +
        2 * (∫ x in Metric.ball (0 : Euc d) r, (H x - c) ^ 2) := by
    calc ∫ x in Metric.ball (0 : Euc d) r, (W1p.value ũ x - c) ^ 2
        ≤ ∫ x in Metric.ball (0 : Euc d) r,
            (2 * (W1p.value ũ x - H x) ^ 2 + 2 * (H x - c) ^ 2) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
            ((hint_diff.const_mul 2).add (hint_H.const_mul 2)) (ae_of_all _ fun x => ?_)
          dsimp only
          have hsplit : W1p.value ũ x - c = (W1p.value ũ x - H x) + (H x - c) := by ring
          rw [hsplit]; nlinarith [sq_nonneg ((W1p.value ũ x - H x) - (H x - c))]
      _ = 2 * (∫ x in Metric.ball (0 : Euc d) r, (W1p.value ũ x - H x) ^ 2) +
            2 * (∫ x in Metric.ball (0 : Euc d) r, (H x - c) ^ 2) := by
          rw [integral_add (hint_diff.const_mul 2) (hint_H.const_mul 2),
            integral_const_mul, integral_const_mul]
  have h2 : ∫ x in Metric.ball (0 : Euc d) r, (W1p.value ũ x - H x) ^ 2 ≤
      ‖W1p.value (ũ - h)‖ ^ 2 := by
    rw [integral_congr_ae hae_diff]
    have hmono := setIntegral_mono_set (Lp.memLp (W1p.value (ũ - h))).integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _) hsub_u.eventuallySubset
    have hnorm_eq : ∫ x in (unitBallOpens (Euc d) : Set (Euc d)),
        (W1p.value (ũ - h) x) ^ 2 = ‖W1p.value (ũ - h)‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.value (ũ - h))]
      simp only [Real.norm_eq_abs, sq_abs]
    exact hmono.trans_eq hnorm_eq
  have hint_mono : ∫ x in Metric.ball (0 : Euc d) r, (W1p.value ũ x - c) ^ 2 ≤
      2 * ‖W1p.value (ũ - h)‖ ^ 2 +
        2 * (∫ x in Metric.ball (0 : Euc d) r, (H x - c) ^ 2) :=
    h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 zero_le_two) le_rfl)
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hVr_eq]
  have hinv_nonneg : 0 ≤ (r ^ d * V₁)⁻¹ := inv_nonneg.2 (by positivity)
  have hrpow_eq : (r ^ d * V₁)⁻¹ * (2 * ‖W1p.value (ũ - h)‖ ^ 2) =
      2 * r ^ (-(d : ℝ)) * (‖W1p.value (ũ - h)‖ ^ 2 / V₁) := by
    rw [Real.rpow_neg hr0.le, Real.rpow_natCast]
    field_simp [hV₁_pos.ne', (pow_pos hr0 d).ne']
  calc (r ^ d * V₁)⁻¹ * ∫ x in Metric.ball (0 : Euc d) r, (W1p.value ũ x - c) ^ 2
      ≤ (r ^ d * V₁)⁻¹ * (2 * ‖W1p.value (ũ - h)‖ ^ 2 +
          2 * (∫ x in Metric.ball (0 : Euc d) r, (H x - c) ^ 2)) :=
        mul_le_mul_of_nonneg_left hint_mono hinv_nonneg
    _ = (r ^ d * V₁)⁻¹ * (2 * ‖W1p.value (ũ - h)‖ ^ 2) +
          2 * ((r ^ d * V₁)⁻¹ * ∫ x in Metric.ball (0 : Euc d) r, (H x - c) ^ 2) := by ring
    _ = 2 * r ^ (-(d : ℝ)) * (‖W1p.value (ũ - h)‖ ^ 2 / V₁) +
          2 * ((r ^ d * V₁)⁻¹ * ∫ x in Metric.ball (0 : Euc d) r, (H x - c) ^ 2) := by
        rw [hrpow_eq]

private lemma setAverage_ball_harmonic_sq_le_of_harnack {d : ℕ}
    {H : Euc d → ℝ}
    (hH_harm : HarmonicOnNhd H (unitBallOpens (Euc d)))
    (hH_nonneg : ∀ z ∈ Metric.ball (0 : Euc d) 1, 0 ≤ H z)
    {ξ c₀ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1 / 2) (hH0 : H 0 ≤ c₀) :
    ⨍ x in Metric.ball (0 : Euc d) ξ, (H x - 0) ^ 2 ∂volume ≤ (9 : ℝ) ^ d * c₀ ^ 2 := by
  have hsub2ξ : Metric.ball (0 : Euc d) (2 * ξ) ⊆ (unitBallOpens (Euc d) : Set (Euc d)) := by
    rw [coe_unitBallOpens]; exact Metric.ball_subset_ball (by linarith)
  have hH_harm' : HarmonicOnNhd H (Metric.ball (0 : Euc d) (2 * ξ)) := hH_harm.mono hsub2ξ
  have hH_nonneg' : ∀ z ∈ Metric.ball (0 : Euc d) (2 * ξ), 0 ≤ H z :=
    fun z hz => hH_nonneg z (Metric.ball_subset_ball (by linarith) hz)
  have hpt : ∀ x ∈ Metric.ball (0 : Euc d) ξ, H x ^ 2 ≤ (9 : ℝ) ^ d * c₀ ^ 2 := by
    intro x hx
    have hharn := hH_harm'.le_add_div_sub_pow_mul_of_nonneg hH_nonneg' (by linarith : ξ < 2 * ξ)
      (Metric.ball_subset_closedBall hx) (Metric.mem_closedBall_self hξ0.le)
    have hratio : (2 * ξ + ξ) / (2 * ξ - ξ) = 3 := by field_simp [hξ0.ne']; ring
    rw [hratio, finrank_euclideanSpace_fin] at hharn
    have hx_nonneg : 0 ≤ H x := hH_nonneg x (Metric.ball_subset_ball (by linarith) hx)
    have hx_le : H x ≤ (3 : ℝ) ^ d * c₀ :=
      hharn.trans (mul_le_mul_of_nonneg_left hH0 (by positivity))
    calc H x ^ 2 ≤ ((3 : ℝ) ^ d * c₀) ^ 2 := pow_le_pow_left₀ hx_nonneg hx_le 2
      _ = (9 : ℝ) ^ d * c₀ ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul]; norm_num
  have hVξ_pos : 0 < volume.real (Metric.ball (0 : Euc d) ξ) := measureReal_ball_pos volume 0 hξ0
  rw [setAverage_eq, smul_eq_mul]
  have hint : ∫ x in Metric.ball (0 : Euc d) ξ, (H x - 0) ^ 2 ≤
      ∫ _ in Metric.ball (0 : Euc d) ξ, (9 : ℝ) ^ d * c₀ ^ 2 := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (integrableOn_const measure_ball_lt_top.ne) ?_
    refine (ae_restrict_mem measurableSet_ball).mono fun x hx => ?_
    simpa only [sub_zero] using hpt x hx
  rw [setIntegral_const, smul_eq_mul] at hint
  rw [inv_mul_le_iff₀ hVξ_pos]
  exact hint

private lemma setAverage_ball_harmonic_sub_origin_sq_le (n : ℕ)
    {H : Euc (n + 1) → ℝ}
    (hH_harm : HarmonicOnNhd H (unitBallOpens (Euc (n + 1))))
    (hH_sq_int : IntegrableOn (fun x => ‖H x - 0‖ ^ 2) (Metric.ball 0 1) volume)
    (hH_sq_le : ∫ x in Metric.ball (0 : Euc (n + 1)) 1, H x ^ 2 ≤
      3 * volume.real (Metric.ball (0 : Euc (n + 1)) 1))
    {η : ℝ} (hη0 : 0 < η) (hη_half : η < 1 / 2) :
    ⨍ x in Metric.ball (0 : Euc (n + 1)) η, (H x - H 0) ^ 2 ∂volume ≤
      dichotomyDecayConst (n + 1) * η ^ 2 := by
  rw [coe_unitBallOpens] at hH_harm
  have hη1 : η ≤ 1 := hη_half.le.trans (by norm_num)
  have hsub_η : Metric.closedBall (0 : Euc (n + 1)) η ⊆ Metric.ball (0 : Euc (n + 1)) 1 :=
    Metric.closedBall_subset_ball (hη_half.trans (by norm_num))
  have hmean : ⨍ y in Metric.ball (0 : Euc (n + 1)) η, H y ∂volume = H 0 :=
    (hH_harm.mono hsub_η).setAverage_ball_eq hη0
  have hdecay := hH_harm.setIntegral_ball_norm_sub_setAverage_sq_le hH_sq_int hη0.le hη1
  simp only [sub_zero, Real.norm_eq_abs, sq_abs, finrank_euclideanSpace_fin, div_one, hmean]
    at hdecay
  set V₁ : ℝ := volume.real (Metric.ball (0 : Euc (n + 1)) 1)
  have hV₁_pos : 0 < V₁ := measureReal_ball_pos volume 0 one_pos
  have hVη_eq : volume.real (Metric.ball (0 : Euc (n + 1)) η) = η ^ (n + 1) * V₁ := by
    dsimp only [V₁]
    rw [Measure.addHaar_real_ball_of_pos volume (0 : Euc (n + 1)) hη0, finrank_euclideanSpace_fin]
  have hint_le : ∫ x in Metric.ball (0 : Euc (n + 1)) η, (H x - H 0) ^ 2 ≤
      dichotomyDecayConst (n + 1) * η ^ (n + 1 + 2) * V₁ := by
    calc ∫ x in Metric.ball (0 : Euc (n + 1)) η, (H x - H 0) ^ 2
        ≤ 2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2 * η ^ (n + 1 + 2) *
            ∫ x in Metric.ball (0 : Euc (n + 1)) 1, H x ^ 2 := hdecay
      _ ≤ 2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2 * η ^ (n + 1 + 2) * (3 * V₁) :=
          mul_le_mul_of_nonneg_left hH_sq_le (by positivity)
      _ = dichotomyDecayConst (n + 1) * η ^ (n + 1 + 2) * V₁ := by
          dsimp only [dichotomyDecayConst]; push_cast; ring
  rw [setAverage_eq, smul_eq_mul, hVη_eq]
  calc (η ^ (n + 1) * V₁)⁻¹ * ∫ x in Metric.ball (0 : Euc (n + 1)) η, (H x - H 0) ^ 2
      ≤ (η ^ (n + 1) * V₁)⁻¹ * (dichotomyDecayConst (n + 1) * η ^ (n + 1 + 2) * V₁) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 (by positivity))
    _ = dichotomyDecayConst (n + 1) * η ^ 2 := by
        field_simp [hV₁_pos.ne', (pow_pos hη0 (n + 1)).ne']; ring

end SubballAverageEstimates

attribute [local irreducible] dichotomyDecayConst

private lemma dichotomy_second_case_avg {n : ℕ} {γ ε ξ a : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hξ0 : 0 < ξ) (ha0 : 0 < a)
    (ha : dichotomyThresholdA (n + 1) γ ε ξ ≤ a)
    {u h : W1p volume (unitBallOpens (Euc (n + 1))) 2}
    {H : Euc (n + 1) → ℝ}
    (hH_harm : HarmonicOnNhd H (unitBallOpens (Euc (n + 1))))
    (hH_ae : (W1p.value h : Euc (n + 1) → ℝ) =ᵐ[volume.restrict (unitBallOpens (Euc (n + 1)))] H)
    (hdiff_div : ‖W1p.value (a⁻¹ • u - h)‖ ^ 2 /
      volume.real (Metric.ball (0 : Euc (n + 1)) 1) ≤ 24 * a⁻¹)
    (hH_sq_le : ∫ x in Metric.ball (0 : Euc (n + 1)) 1, H x ^ 2 ≤
      3 * volume.real (Metric.ball (0 : Euc (n + 1)) 1)) :
    Real.sqrt (⨍ x in Metric.ball (0 : Euc (n + 1)) (dichotomySmallEta (n + 1) ε),
      (W1p.value u x - a * H 0) ^ 2 ∂volume) ≤ ε * a := by
  set η : ℝ := dichotomySmallEta (n + 1) ε
  set V₁ : ℝ := volume.real (Metric.ball (0 : Euc (n + 1)) 1)
  have hη_mem := dichotomySmallEta_mem_Ioo (n + 1) hε0 hε1
  have hη0 : 0 < η := hη_mem.1
  have hη_half : η < 1 / 2 := hη_mem.2
  have hη_le1 : η ≤ 1 := hη_half.le.trans (by norm_num)
  have hH_sq_int : IntegrableOn (fun x => ‖H x - 0‖ ^ 2) (Metric.ball 0 1) volume := by
    have h1 : MemLp (W1p.value h) 2 (volume.restrict (Metric.ball 0 1)) := by
      simpa only [coe_unitBallOpens] using Lp.memLp (W1p.value h)
    have h2 : (W1p.value h : Euc (n + 1) → ℝ) =ᵐ[volume.restrict (Metric.ball 0 1)] H := by
      simpa only [coe_unitBallOpens] using hH_ae
    rw [IntegrableOn]; simpa only [sub_zero] using (h1.ae_eq h2).integrable_norm_pow two_ne_zero
  have hũ_sub := setAverage_ball_sub_sq_le (a⁻¹ • u) h hH_ae (c := H 0) hη0 hη_le1
  have hH_avg :=
    setAverage_ball_harmonic_sub_origin_sq_le n hH_harm hH_sq_int hH_sq_le hη0 hη_half
  have hũ_avg : ⨍ x in Metric.ball (0 : Euc (n + 1)) η,
      (W1p.value (a⁻¹ • u) x - H 0) ^ 2 ∂volume ≤ ε ^ 2 := by
    have h1 : 2 * η ^ (-((n + 1 : ℕ) : ℝ)) * (‖W1p.value (a⁻¹ • u - h)‖ ^ 2 / V₁) ≤
        48 * η ^ (-((n + 1 : ℕ) : ℝ)) * a⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_left hdiff_div
        (mul_nonneg zero_le_two (Real.rpow_nonneg hη0.le (-((n + 1 : ℕ) : ℝ))))
      exact hmul.trans_eq (by ring)
    have hterm1 :=
      dichotomyThresholdA_eta_bound (d := n + 1) (γ := γ) (ε := ε) (ξ := ξ) hε0 hξ0 ha
    have hterm2 : 2 * (dichotomyDecayConst (n + 1) * η ^ 2) = (1 / 2) * ε ^ 2 :=
      (mul_assoc (2 : ℝ) (dichotomyDecayConst (n + 1)) (η ^ 2)).symm.trans
        (dichotomySmallEta_sq_mul (n + 1) ε)
    have hterm2_le : 2 * ⨍ x in Metric.ball (0 : Euc (n + 1)) η, (H x - H 0) ^ 2 ∂volume ≤
        (1 / 2) * ε ^ 2 :=
      (mul_le_mul_of_nonneg_left hH_avg zero_le_two).trans_eq hterm2
    linarith only [hũ_sub, h1, hterm1, hterm2_le]
  have hu_avg : ⨍ x in Metric.ball (0 : Euc (n + 1)) η,
      (W1p.value u x - a * H 0) ^ 2 ∂volume ≤ (ε * a) ^ 2 := by
    rw [setAverage_ball_sub_mul_sq u ha0.ne' hη_le1]
    exact (mul_le_mul_of_nonneg_left hũ_avg (sq_nonneg a)).trans_eq (by ring)
  exact Real.sqrt_le_iff.2 ⟨mul_nonneg hε0.le ha0.le, hu_avg⟩

/-! ### Main Dichotomy Theorems -/

/-- **Parameterized Dichotomy Argument (`prop:dichotomy_argument` for $\lambda \in [0, 1]$).**
For any dimension $d \ge 1$ and $\gamma \in (0, 1)$, there exist $C_0 = C_0(d, \gamma) \ge 1$,
$\eta = \eta(d, \gamma, \cdot)$ mapping $\varepsilon \in (0, 1)$ into $(0, 1/2)$ independently of
$\xi$, and $c_0 = c_0(d, \gamma, \cdot)$ mapping $\xi \in (0, 1/2]$ into $(0, 1)$ independently of
$\varepsilon$, such that for any $\varepsilon \in (0, 1)$ and $\xi \in (0, 1/2]$, there exists
$a_* = a_*(d, \gamma, \varepsilon, \xi) \ge 1$ so that every nonnegative local minimizer
$u \in W^{1,2}(B_1)$ of
`perturbedDirichletEnergy (fun _ z => (max z 0) ^ γ) lam (unitBallOpens (EuclideanSpace ℝ (Fin d)))`
with $\lambda \in [0, 1]$ and $\left(\fint_{B_1} u^2\right)^{1/2} = a \ge a_*$ satisfies either
$$\xi^{-\beta} \left(\fint_{B_\xi} u^2\right)^{1/2} \le \frac{1}{2} a$$
or there exists $m > 0$ with $c_0(\xi) a \le m \le C_0 a$ and
$$\left(\fint_{B_{\eta(\varepsilon)}} |u - m|^2\,dx\right)^{1/2} \le \varepsilon a.$$ -/
theorem dichotomy_argument_lambda {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∃ η : ℝ → ℝ, (∀ {ε : ℝ}, 0 < ε → ε < 1 → η ε ∈ Set.Ioo 0 (1 / 2)) ∧
      ∃ c₀ : ℝ → ℝ, (∀ {ξ : ℝ}, 0 < ξ → ξ ≤ 1 / 2 → c₀ ξ ∈ Set.Ioo 0 1) ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∀ {ξ : ℝ}, 0 < ξ → ξ ≤ 1 / 2 →
          ∃ aStar : ℝ, 1 ≤ aStar ∧
            ∀ {lam : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 →
            ∀ {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2} {a : ℝ},
              (∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d))),
                0 ≤ W1p.value u x) →
              Real.sqrt (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
                (W1p.value u x) ^ 2 ∂volume) = a →
              aStar ≤ a →
              IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam
                (unitBallOpens (EuclideanSpace ℝ (Fin d))) u →
              ξ ^ (-altPhillipsExponent γ) *
                  Real.sqrt (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ξ,
                    (W1p.value u x) ^ 2 ∂volume) ≤ (1 / 2) * a ∨
                ∃ m : ℝ, 0 < m ∧ c₀ ξ * a ≤ m ∧ m ≤ C₀ * a ∧
                  Real.sqrt (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (η ε),
                    (W1p.value u x - m) ^ 2 ∂volume) ≤ ε * a := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Nat.succ_eq_add_one] at hn; subst hn
  refine ⟨dichotomyAmplitudeBound (n + 1), one_le_dichotomyAmplitudeBound (n + 1),
    dichotomySmallEta (n + 1), fun {ε} hε0 hε1 => dichotomySmallEta_mem_Ioo (n + 1) hε0 hε1,
    dichotomySmallC0 (n + 1) γ, fun {ξ} hξ0 hξ1 => dichotomySmallC0_mem_Ioo (n + 1) hγ1 hξ0 hξ1,
    fun {ε} hε0 hε1 {ξ} hξ0 hξ1 => ?_⟩
  set η : ℝ := dichotomySmallEta (n + 1) ε
  set c₀ : ℝ := dichotomySmallC0 (n + 1) γ ξ
  set aStar : ℝ := dichotomyThresholdA (n + 1) γ ε ξ
  have h1a : 1 ≤ aStar := by
    obtain ⟨h1, h2⟩ := dichotomyThresholdA_terms_pos (n + 1) γ ε ξ hε0 hξ0
    dsimp only [aStar, dichotomyThresholdA, η]; linarith
  refine ⟨aStar, h1a, fun {lam} hlam {u} {a} hu_nonneg hu_eq ha hu_min => ?_⟩
  have ha48 : 48 ≤ a := by
    obtain ⟨h1, h2⟩ := dichotomyThresholdA_terms_pos (n + 1) γ ε ξ hε0 hξ0
    dsimp only [aStar, dichotomyThresholdA, η] at ha; linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨h, H, hH_harm, hH_ae, hH_nonneg, hH0_le, hdiff_bd, hH_sq_le⟩ :=
    exists_nonneg_harmonic_replacement_bounds n hγ0 hγ1 ha48 hlam hu_nonneg hu_eq hu_min
  set ũ : W1p volume (unitBallOpens (Euc (n + 1))) 2 := a⁻¹ • u
  set V₁ : ℝ := volume.real (Metric.ball (0 : Euc (n + 1)) 1)
  have hV₁_pos : 0 < V₁ := measureReal_ball_pos volume 0 one_pos
  have hdiff_div : ‖W1p.value (ũ - h)‖ ^ 2 / V₁ ≤ 24 * a⁻¹ := (div_le_iff₀ hV₁_pos).2 hdiff_bd
  rcases le_or_gt (H 0) c₀ with hH0_le_c0 | hH0_gt_c0
  · refine Or.inl ?_
    set β : ℝ := altPhillipsExponent γ
    have hξ_le1 : ξ ≤ 1 := hξ1.trans (by norm_num)
    have hũ_sub := setAverage_ball_sub_sq_le ũ h hH_ae (c := 0) hξ0 hξ_le1
    have hH_avg := setAverage_ball_harmonic_sq_le_of_harnack hH_harm hH_nonneg hξ0 hξ1 hH0_le_c0
    have hũ_avg : ⨍ x in Metric.ball (0 : Euc (n + 1)) ξ, (W1p.value ũ x) ^ 2 ∂volume ≤
        48 * ξ ^ (-((n + 1 : ℕ) : ℝ)) * a⁻¹ + 2 * (9 : ℝ) ^ (n + 1) * c₀ ^ 2 := by
      have h1 : 2 * ξ ^ (-((n + 1 : ℕ) : ℝ)) * (‖W1p.value (ũ - h)‖ ^ 2 / V₁) ≤
          48 * ξ ^ (-((n + 1 : ℕ) : ℝ)) * a⁻¹ :=
        calc 2 * ξ ^ (-((n + 1 : ℕ) : ℝ)) * (‖W1p.value (ũ - h)‖ ^ 2 / V₁)
            ≤ 2 * ξ ^ (-((n + 1 : ℕ) : ℝ)) * (24 * a⁻¹) := by gcongr
          _ = 48 * ξ ^ (-((n + 1 : ℕ) : ℝ)) * a⁻¹ := by ring
      have h2 := mul_le_mul_of_nonneg_left hH_avg zero_le_two
      rw [← mul_assoc] at h2
      simpa only [sub_zero] using hũ_sub.trans (add_le_add h1 h2)
    have hscaled : ξ ^ (-2 * β) *
        ⨍ x in Metric.ball (0 : Euc (n + 1)) ξ, (W1p.value ũ x) ^ 2 ∂volume ≤ 1 / 4 := by
      have hrpow_split : ξ ^ (-2 * β) * ξ ^ (-((n + 1 : ℕ) : ℝ)) =
          ξ ^ (-((n + 1 : ℕ) : ℝ) - 2 * β) := by rw [← Real.rpow_add hξ0]; congr 1; ring
      have hterm1 := dichotomyThresholdA_xi_bound hε0 hξ0 ha
      have hterm2 := dichotomySmallC0_sq_mul (n + 1) γ hξ0
      calc ξ ^ (-2 * β) * ⨍ x in Metric.ball (0 : Euc (n + 1)) ξ, (W1p.value ũ x) ^ 2 ∂volume
          ≤ ξ ^ (-2 * β) *
              (48 * ξ ^ (-((n + 1 : ℕ) : ℝ)) * a⁻¹ + 2 * (9 : ℝ) ^ (n + 1) * c₀ ^ 2) :=
            mul_le_mul_of_nonneg_left hũ_avg (Real.rpow_nonneg hξ0.le _)
        _ = 48 * (ξ ^ (-2 * β) * ξ ^ (-((n + 1 : ℕ) : ℝ))) * a⁻¹ +
              2 * (9 : ℝ) ^ (n + 1) * ξ ^ (-2 * β) * c₀ ^ 2 := by ring
        _ = 48 * ξ ^ (-((n + 1 : ℕ) : ℝ) - 2 * β) * a⁻¹ + 1 / 8 := by rw [hrpow_split, hterm2]
        _ ≤ 1 / 8 + 1 / 8 := by linarith
        _ = 1 / 4 := by norm_num
    have hu_avg : ⨍ x in Metric.ball (0 : Euc (n + 1)) ξ, (W1p.value u x) ^ 2 ∂volume ≤
        ((1 / 2) * a * ξ ^ β) ^ 2 := by
      have hmul_eq := setAverage_ball_sub_mul_sq u ha0.ne' (c := 0) hξ_le1
      simp only [mul_zero, sub_zero] at hmul_eq; rw [hmul_eq]
      have hpow_pos : 0 < ξ ^ (2 * β) := Real.rpow_pos_of_pos hξ0 _
      have hũ_le : ⨍ x in Metric.ball (0 : Euc (n + 1)) ξ,
          (W1p.value ũ x) ^ 2 ∂volume ≤ (1 / 4) * ξ ^ (2 * β) := by
        rw [show (-2 * β : ℝ) = -(2 * β) by ring, Real.rpow_neg hξ0.le,
          inv_mul_le_iff₀ hpow_pos] at hscaled
        linarith
      have hξ_sq : (ξ ^ β) ^ 2 = ξ ^ (2 * β) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hξ0.le]; congr 1; ring
      calc a ^ 2 * ⨍ x in Metric.ball (0 : Euc (n + 1)) ξ, (W1p.value ũ x) ^ 2 ∂volume
          ≤ a ^ 2 * ((1 / 4) * ξ ^ (2 * β)) := by gcongr
        _ = ((1 / 2) * a * ξ ^ β) ^ 2 := by rw [← hξ_sq]; ring
    have hsqrt_le : Real.sqrt (⨍ x in Metric.ball (0 : Euc (n + 1)) ξ,
        (W1p.value u x) ^ 2 ∂volume) ≤ (1 / 2) * a * ξ ^ β :=
      Real.sqrt_le_iff.2 ⟨by positivity, hu_avg⟩
    calc ξ ^ (-β) * Real.sqrt (⨍ x in Metric.ball (0 : Euc (n + 1)) ξ,
          (W1p.value u x) ^ 2 ∂volume)
        ≤ ξ ^ (-β) * ((1 / 2) * a * ξ ^ β) :=
          mul_le_mul_of_nonneg_left hsqrt_le (Real.rpow_nonneg hξ0.le _)
      _ = (1 / 2) * a * (ξ ^ (-β) * ξ ^ β) := by ring
      _ = (1 / 2) * a := by rw [← Real.rpow_add hξ0, neg_add_cancel, Real.rpow_zero, mul_one]
  · refine Or.inr ?_
    have hc₀_pos : 0 < c₀ := (dichotomySmallC0_mem_Ioo (n + 1) hγ1 hξ0 hξ1).1
    set m : ℝ := a * H 0
    have hm_low : c₀ * a ≤ m :=
      calc c₀ * a = a * c₀ := mul_comm _ _
        _ ≤ a * H 0 := mul_le_mul_of_nonneg_left hH0_gt_c0.le ha0.le
    have hm_high : m ≤ dichotomyAmplitudeBound (n + 1) * a :=
      calc a * H 0 ≤ a * dichotomyAmplitudeBound (n + 1) := mul_le_mul_of_nonneg_left hH0_le ha0.le
        _ = dichotomyAmplitudeBound (n + 1) * a := mul_comm _ _
    exact ⟨m, mul_pos ha0 (hc₀_pos.trans hH0_gt_c0), hm_low, hm_high,
      dichotomy_second_case_avg hε0 hε1 hξ0 ha0 ha hH_harm hH_ae hdiff_div hH_sq_le⟩

/-- **Dichotomy Argument for Alt–Phillips Minimizers (`prop:dichotomy_argument`, $\lambda = 1$).**
Specialization of `dichotomy_argument_lambda` to local minimizers
`IsAltPhillipsMinimizer γ (unitBallOpens (EuclideanSpace ℝ (Fin d))) u`, preserving the universal
amplitude constant $C_0 = C_0(d, \gamma) \ge 1$, the $\xi$-independent radius map
$\eta = \eta(d, \gamma, \cdot)$, and the $\varepsilon$-independent positivity-ratio map
$c_0 = c_0(d, \gamma, \cdot)$. -/
theorem dichotomy_argument {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∃ η : ℝ → ℝ, (∀ {ε : ℝ}, 0 < ε → ε < 1 → η ε ∈ Set.Ioo 0 (1 / 2)) ∧
      ∃ c₀ : ℝ → ℝ, (∀ {ξ : ℝ}, 0 < ξ → ξ ≤ 1 / 2 → c₀ ξ ∈ Set.Ioo 0 1) ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∀ {ξ : ℝ}, 0 < ξ → ξ ≤ 1 / 2 →
          ∃ aStar : ℝ, 1 ≤ aStar ∧
            ∀ {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2} {a : ℝ},
              (∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d))),
                0 ≤ W1p.value u x) →
              Real.sqrt (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
                (W1p.value u x) ^ 2 ∂volume) = a →
              aStar ≤ a →
              IsAltPhillipsMinimizer γ (unitBallOpens (EuclideanSpace ℝ (Fin d))) u →
              ξ ^ (-altPhillipsExponent γ) *
                  Real.sqrt (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ξ,
                    (W1p.value u x) ^ 2 ∂volume) ≤ (1 / 2) * a ∨
                ∃ m : ℝ, 0 < m ∧ c₀ ξ * a ≤ m ∧ m ≤ C₀ * a ∧
                  Real.sqrt (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (η ε),
                    (W1p.value u x - m) ^ 2 ∂volume) ≤ ε * a := by
  obtain ⟨C₀, hC₀, η, hη, c₀, hc₀, hmain⟩ := dichotomy_argument_lambda hd hγ0 hγ1
  refine ⟨C₀, hC₀, η, hη, c₀, hc₀, fun {ε} hε0 hε1 {ξ} hξ0 hξ1 => ?_⟩
  obtain ⟨aStar, haStar, hu_all⟩ := hmain hε0 hε1 hξ0 hξ1
  exact ⟨aStar, haStar, fun hu_nonneg hu_eq ha hu_min =>
    hu_all ⟨zero_le_one, le_rfl⟩ hu_nonneg hu_eq ha ((isAltPhillipsMinimizer_def γ _ _).1 hu_min)⟩

end Papers.arxiv_2607_08685
