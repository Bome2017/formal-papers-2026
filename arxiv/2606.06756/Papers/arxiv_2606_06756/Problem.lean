module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, C. Yalçın Kaya,
   Xuemei Liu, "A Primal--Dual Penalty Algorithm and Optimal Control of the Double Integrator",
   arXiv:2606.06756, https://arxiv.org/abs/2606.06756. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.ExactPenalty.Duality
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Double Integrator Optimal Control Problem, Integral Reformulation, and Analytical Solution

Formalization of Section 1 (Problem (P)), Section 2.1 (reformulation (P1) and augmented penalty
Lagrangian), Section 2.3 (analytical solution), Appendix Lemma A.1 (double-integrator Riesz
representer), and Step 0 of the Appendix proof of Theorem 3.1 from:
Regina S. Burachik, C. Yalçın Kaya, and Xuemei Liu,
*A Primal--Dual Penalty Algorithm and Optimal Control of the Double Integrator*,
`arXiv:2606.06756`.

## Main declarations

* `L2Unit`, `toL2Unit`, `gammaL2`, `oneL2`, `affineL2`: canonical $L^2([0, 1]; \mathbb{R})$
  Hilbert space and standard affine / linear test controls.
* `diLambda1`, `diLambda2`, `diLambda1_eq_inner_gammaL2`, `diLambda2_eq_inner_oneL2`:
  double-integrator and single-integrator linear functionals and Lemma A.1.
* `r1`, `r2`, `diState2`, `diState1`, `diH1`, `diH2`, `diH`,
  `diState_boundary_iff_diH_eq_zero`: Problem (P) to Problem (P1) integral reformulation.
* `diPhi`, `diPenaltySigma`, `diLagrangian`, `diDualFun`, `diSolSet`, `diMinVal`:
  penalty Lagrangian, dual function, constrained solution set, and optimal value connected
  to `PaperLib.Optimization.ExactPenalty.Duality`.
* `optC1`, `optC2`, `optControlL2`, `optState1`, `optState2`, `optControlL2_mem_diSolSet`,
  `mem_diSolSet_iff_eq_optControlL2`: analytical solution to Problem (P) and uniqueness.

## Source correspondence

* Problem (P) & (P1), Eqns. \eqref{eq:xP1reformulation}--\eqref{eq:LagrnCarUnconstr}
  (`PDP_DI.tex`): `r1`, `r2`, `diState1`, `diState2`,
  `diH1`, `diH2`, `diH`, `diPhi`, `diLagrangian`.
* Section 2.3, Eqns. \eqref{solnCarUnconstr}--\eqref{cPenaltyCarUnconstr}:
  `optC1`, `optC2`, `optControlL2`, `optState1`, `optState2`, `mem_diSolSet_iff_eq_optControlL2`.
* Appendix Lemma A.1: `diLambda1_eq_inner_gammaL2`.
* Appendix Proof Step 0, Eqns. \eqref{eq:h1_ab}--\eqref{eq:phi_P1}:
  `diH1_affineL2`, `diH2_affineL2`, `diPhi_affineL2`.

## Formalization Notes

None in this module (compiled under standard Lean axioms).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set PaperLib
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2606_06756

/-! ### 1. Canonical Hilbert space $L^2([0, 1]; \mathbb{R})$ and affine controls -/

/-- The Hilbert space ${\cal L}^2([0, 1]; \mathbb{R})$ equipped with the Lebesgue measure
restricted to `[0, 1]`. -/
abbrev L2Unit : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))

/-- Every function continuous on `[0, 1]` belongs to $L^2([0, 1]; \mathbb{R})$. -/
theorem memLp_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.bddAbove_image (hf.norm)
  have hmeas : AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    hf.aestronglyMeasurable measurableSet_Icc
  refine MemLp.of_bound hmeas (max M 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact le_trans (hM ⟨t, ht, rfl⟩) (le_max_left M 0)

/-- Embed any function continuous on `[0, 1]` into `L2Unit`. -/
def toL2Unit (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) : L2Unit :=
  (memLp_of_continuousOn hf).toLp f

/-- Definitional formula for `toL2Unit`. -/
theorem toL2Unit_def (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    toL2Unit f hf = (memLp_of_continuousOn hf).toLp f := rfl

/-- Almost-everywhere representative of `toL2Unit f hf` on `[0, 1]`. -/
theorem toL2Unit_ae_eq (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    (toL2Unit f hf : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] f :=
  MemLp.coeFn_toLp (memLp_of_continuousOn hf)

/-- Two continuous functions on `[0, 1]` have equal `toL2Unit` images iff they agree pointwise on
`[0, 1]`. -/
theorem toL2Unit_eq_toL2Unit_iff {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    toL2Unit f hf = toL2Unit g hg ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = g t := by
  constructor
  · intro heq t ht
    have hae : f =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] g :=
      (toL2Unit_ae_eq f hf).symm.trans (by rw [heq]; exact toL2Unit_ae_eq g hg)
    have hcont : ContinuousOn (fun x ↦ f x - g x) (Set.Icc (0 : ℝ) 1) := hf.sub hg
    have hzero_ae : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
        f x - g x = 0 := hae.mono fun x hx ↦ sub_eq_zero.mpr hx
    have hcl : closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 :=
      closure_Ioo zero_ne_one
    have hzero_on_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x - g x = 0 := by
      intro x hx
      by_contra hne
      have hpos : 0 < |f x - g x| := abs_pos.mpr hne
      have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
      have hnhds : ∀ᶠ y in 𝓝 x, |f y - g y| > 0 := by
        have hcont_at : ContinuousAt (fun y ↦ |f y - g y|) x :=
          (hcont.continuousAt (Icc_mem_nhds hx.1 hx.2)).abs
        exact hcont_at.eventually (lt_mem_nhds hpos)
      obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hnhds
      let r := min δ (min (x - 0) (1 - x))
      have hr : 0 < r := lt_min hδpos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
      have hsub : Set.Ioo (x - r) (x + r) ⊆
          Set.Icc (0 : ℝ) 1 ∩ {y | f y - g y ≠ 0} := by
        intro y hy
        refine ⟨⟨by linarith [hy.1, min_le_right δ (min (x - 0) (1 - x)),
          min_le_left (x - 0) (1 - x)],
          by linarith [hy.2, min_le_right δ (min (x - 0) (1 - x)),
          min_le_right (x - 0) (1 - x)]⟩, ?_⟩
        have hdist : dist y x < δ := by
          rw [Real.dist_eq, abs_sub_lt_iff]
          constructor <;> linarith [hy.1, hy.2, min_le_left δ (min (x - 0) (1 - x))]
        exact abs_pos.mp (hδ hdist)
      have hvol_pos : 0 < MeasureTheory.volume (Set.Ioo (x - r) (x + r)) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      have hmeas_zero : MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
          {y | f y - g y ≠ 0} = 0 := ae_iff.mp hzero_ae
      have hnull_res : MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
          (Set.Ioo (x - r) (x + r)) = 0 :=
        measure_mono_null (fun y hy ↦ (hsub hy).2) hmeas_zero
      rw [MeasureTheory.Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr (fun y hy ↦ (hsub hy).1)] at hnull_res
      exact hvol_pos.ne' hnull_res
    have hzero_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x - g x = 0 := by
      intro x hx
      by_contra hne
      have hcw : ContinuousWithinAt (fun y ↦ f y - g y) (Set.Ioo (0 : ℝ) 1) x :=
        (hcont x hx).mono Set.Ioo_subset_Icc_self
      have hev : ∀ᶠ y in 𝓝[Set.Ioo (0 : ℝ) 1] x, f y - g y ≠ 0 :=
        hcw.tendsto.eventually_ne hne
      have hne_bot : (𝓝[Set.Ioo (0 : ℝ) 1] x).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (hcl ▸ hx)
      obtain ⟨y, hy⟩ := (hev.and self_mem_nhdsWithin).exists
      exact hy.1 (hzero_on_Ioo y hy.2)
    exact sub_eq_zero.mp (hzero_Icc t ht)
  · intro hfg
    refine MemLp.toLp_congr (memLp_of_continuousOn hf) (memLp_of_continuousOn hg) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hfg t ht

/-- Any element `u : L2Unit` is integrable on `Set.Icc 0 1`. -/
theorem integrableOn_of_L2Unit (u : L2Unit) :
    IntegrableOn (u : ℝ → ℝ) (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
  (Lp.memLp u).integrable one_le_two

/-- Any element `u : L2Unit` is interval-integrable on `[a, b] ⊆ [0, 1]`. -/
theorem intervalIntegrable_of_L2Unit (u : L2Unit) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IntervalIntegrable (u : ℝ → ℝ) MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (integrableOn_of_L2Unit u).mono_set
    (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb))

/-- Inner product in `L2Unit` as a Lebesgue interval integral on `0..1`. -/
theorem inner_eq_integral (u v : L2Unit) :
    ⟪u, v⟫_ℝ = ∫ t in (0 : ℝ)..1, (u : ℝ → ℝ) t * (v : ℝ → ℝ) t := by
  rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards with t
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Squared norm in `L2Unit` as a Lebesgue interval integral on `0..1`. -/
theorem norm_sq_eq_integral (u : L2Unit) :
    ‖u‖ ^ 2 = ∫ t in (0 : ℝ)..1, ((u : ℝ → ℝ) t) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t _ ↦ ?_)
  ring

/-- Inner product with `toL2Unit f hf` on the right equals `∫ t in 0..1, u t * f t`. -/
theorem inner_toL2Unit_right (u : L2Unit) (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    ⟪u, toL2Unit f hf⟫_ℝ = ∫ t in (0 : ℝ)..1, (u : ℝ → ℝ) t * f t := by
  rw [inner_eq_integral, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [toL2Unit_ae_eq f hf] with t ht
  rw [ht]

/-- Inner product with `toL2Unit f hf` on the left equals `∫ t in 0..1, f t * u t`. -/
theorem inner_toL2Unit_left (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (u : L2Unit) :
    ⟪toL2Unit f hf, u⟫_ℝ = ∫ t in (0 : ℝ)..1, f t * (u : ℝ → ℝ) t := by
  rw [real_inner_comm, inner_toL2Unit_right]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t _ ↦ mul_comm _ _)

/-- Pointwise function $\gamma(t) = 1 - t$ from Lemma 3.1 / Lemma A.1. -/
def gammaFun (t : ℝ) : ℝ := 1 - t

/-- Definitional formula for `gammaFun`. -/
theorem gammaFun_def : gammaFun = fun t : ℝ ↦ 1 - t := rfl

/-- Evaluation formula for `gammaFun`. -/
@[simp, grind =]
theorem gammaFun_apply (t : ℝ) : gammaFun t = 1 - t := rfl

/-- `gammaFun` is continuous on `[0, 1]`. -/
theorem continuousOn_gammaFun : ContinuousOn gammaFun (Set.Icc (0 : ℝ) 1) :=
  (continuous_const.sub continuous_id).continuousOn

/-- The element $\gamma \in {\cal L}^2([0, 1]; \mathbb{R})$ defined by $\gamma(t) = 1 - t$. -/
def gammaL2 : L2Unit := toL2Unit gammaFun continuousOn_gammaFun

/-- The constant function `1` is continuous on `[0, 1]`. -/
theorem continuousOn_oneFun : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (0 : ℝ) 1) :=
  continuousOn_const

/-- The constant element $\xi \equiv 1$ in ${\cal L}^2([0, 1]; \mathbb{R})$. -/
def oneL2 : L2Unit := toL2Unit (fun _ ↦ 1) continuousOn_oneFun

/-- Affine function $t \mapsto a t + b$. -/
def affineFun (a b t : ℝ) : ℝ := a * t + b

/-- Definitional formula for `affineFun`. -/
theorem affineFun_def (a b : ℝ) : affineFun a b = fun t ↦ a * t + b := rfl

/-- Evaluation formula for `affineFun`. -/
@[simp, grind =]
theorem affineFun_apply (a b t : ℝ) : affineFun a b t = a * t + b := rfl

/-- `affineFun a b` is continuous on `[0, 1]`. -/
theorem continuousOn_affineFun (a b : ℝ) :
    ContinuousOn (affineFun a b) (Set.Icc (0 : ℝ) 1) :=
  ((continuous_const.mul continuous_id).add continuous_const).continuousOn

/-- The affine control $t \mapsto a t + b$ as an element of `L2Unit`. -/
def affineL2 (a b : ℝ) : L2Unit := toL2Unit (affineFun a b) (continuousOn_affineFun a b)

/-- Almost-everywhere representative of `affineL2 a b` on `[0, 1]`. -/
theorem affineL2_ae_eq (a b : ℝ) :
    (affineL2 a b : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)]
      affineFun a b :=
  toL2Unit_ae_eq (affineFun a b) (continuousOn_affineFun a b)

/-- Explicit representation of `affineL2 a b` as a linear combination of `gammaL2` and `oneL2`:
$a t + b = (-a)\gamma(t) + (a + b)\cdot 1$. -/
theorem affineL2_eq_smul_gammaL2_add_smul_oneL2 (a b : ℝ) :
    affineL2 a b = (-a) • gammaL2 + (a + b) • oneL2 := by
  have hL : ContinuousOn (fun t ↦ (-a) * gammaFun t + (a + b) * (1 : ℝ)) (Set.Icc (0 : ℝ) 1) :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).add continuous_const).continuousOn
  have h1 : (-a) • gammaL2 + (a + b) • oneL2 =
      toL2Unit (fun t ↦ (-a) * gammaFun t + (a + b) * (1 : ℝ)) hL := by
    simp only [gammaL2, oneL2, toL2Unit]
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards with t
    simp [smul_eq_mul]
  rw [h1, affineL2, toL2Unit_eq_toL2Unit_iff]
  intro t _
  simp only [affineFun_apply, gammaFun_apply]
  ring

/-- Equality of two affine elements in `L2Unit` forces equality of their slope and intercept. -/
theorem affineL2_eq_iff {a₁ b₁ a₂ b₂ : ℝ} :
    affineL2 a₁ b₁ = affineL2 a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro heq
    rw [affineL2, affineL2, toL2Unit_eq_toL2Unit_iff] at heq
    have h0 := heq 0 ⟨le_rfl, zero_le_one⟩
    have h1 := heq 1 ⟨zero_le_one, le_rfl⟩
    simp only [affineFun_apply, mul_zero, zero_add, mul_one] at h0 h1
    exact ⟨by linarith, h0⟩
  · rintro ⟨rfl, rfl⟩; rfl

@[simp]
theorem affineL2_zero_zero : affineL2 0 0 = 0 := by
  have hz : toL2Unit (fun _ : ℝ ↦ (0 : ℝ)) continuousOn_const = 0 :=
    MemLp.toLp_zero (memLp_of_continuousOn continuousOn_const)
  rw [← hz, affineL2, toL2Unit_eq_toL2Unit_iff]
  intro t _; simp

/-! ### 2. Double-integrator functionals, Lemma A.1, and Problem (P) ↔ (P1) -/

/-- Double-integrator linear functional
$\Lambda_1(u) = \int_0^1 \left[\int_0^t u(\tau)\,d\tau\right] dt$. -/
def diLambda1 (u : L2Unit) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..t, (u : ℝ → ℝ) τ

/-- Definitional formula for `diLambda1`. -/
theorem diLambda1_def (u : L2Unit) :
    diLambda1 u = ∫ t in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..t, (u : ℝ → ℝ) τ := rfl

/-- Single-integrator linear functional $\Lambda_2(u) = \int_0^1 u(t)\,dt$. -/
def diLambda2 (u : L2Unit) : ℝ :=
  ∫ t in (0 : ℝ)..1, (u : ℝ → ℝ) t

/-- Definitional formula for `diLambda2`. -/
theorem diLambda2_def (u : L2Unit) :
    diLambda2 u = ∫ t in (0 : ℝ)..1, (u : ℝ → ℝ) t := rfl

/-- **Single-integrator Riesz representation**: $\Lambda_2(u) = \langle u, \xi \rangle_{L^2}$
where $\xi \equiv 1$ on `[0, 1]`. -/
theorem diLambda2_eq_inner_oneL2 (u : L2Unit) :
    diLambda2 u = ⟪u, oneL2⟫_ℝ := by
  rw [oneL2, inner_toL2Unit_right, diLambda2_def]
  simp only [mul_one]

/-- **Lemma A.1**: for every $u \in {\cal L}^2([0, 1]; \mathbb{R})$,
$\Lambda_1(u) = \langle u, \gamma \rangle_{L^2} = \int_0^1 u(\tau)(1 - \tau)\,d\tau$. -/
theorem diLambda1_eq_inner_gammaL2 (u : L2Unit) :
    diLambda1 u = ⟪u, gammaL2⟫_ℝ := by
  rw [gammaL2, inner_toL2Unit_right, diLambda1_def]
  let μ : Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; norm_num)
  have hu_int : Integrable (u : ℝ → ℝ) μ :=
    (integrableOn_of_L2Unit u).mono_set Set.Ioc_subset_Icc_self
  let K : ℝ → ℝ → ℝ := fun t τ ↦ if τ ≤ t then (u : ℝ → ℝ) τ else 0
  have hK_eq : Function.uncurry K =
      Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p : ℝ × ℝ ↦ (u : ℝ → ℝ) p.2) := by
    ext ⟨t, τ⟩; simp [K, Set.indicator]
  have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
    rw [hK_eq]
    exact (hu_int.comp_snd μ).indicator (measurableSet_le measurable_snd measurable_fst)
  have hL : (∫ t in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..t, (u : ℝ → ℝ) τ) =
      ∫ t, (∫ τ, K t τ ∂μ) ∂μ := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [intervalIntegral.integral_of_le ht.1.le]
    have hset : Set.Ioc (0 : ℝ) t = Set.Iic t ∩ Set.Ioc (0 : ℝ) 1 := by
      ext τ; constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans ht.2⟩
      · rintro ⟨h2, h1, _⟩; exact ⟨h1, h2⟩
    calc ∫ τ in Set.Ioc (0 : ℝ) t, (u : ℝ → ℝ) τ
        = ∫ τ in Set.Iic t ∩ Set.Ioc (0 : ℝ) 1, (u : ℝ → ℝ) τ := by rw [hset]
      _ = ∫ τ in Set.Iic t, (u : ℝ → ℝ) τ ∂μ := by
          rw [Measure.restrict_restrict measurableSet_Iic]
      _ = ∫ τ, Set.indicator (Set.Iic t) (u : ℝ → ℝ) τ ∂μ :=
          (integral_indicator measurableSet_Iic).symm
      _ = ∫ τ, K t τ ∂μ := by
          congr 1
  have hR : (∫ τ, (∫ t, K t τ ∂μ) ∂μ) = ∫ τ in (0 : ℝ)..1, (u : ℝ → ℝ) τ * gammaFun τ := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    have hK_ind : (fun t ↦ K t τ) = Set.indicator (Set.Ici τ) (fun _ ↦ (u : ℝ → ℝ) τ) := by
      ext t; simp [K, Set.indicator]
    have hset : Set.Ici τ ∩ Set.Ioc (0 : ℝ) 1 = Set.Icc τ 1 := by
      ext t; constructor
      · rintro ⟨ht1, _, ht3⟩; exact ⟨ht1, ht3⟩
      · rintro ⟨ht1, ht2⟩; exact ⟨ht1, hτ.1.trans_le ht1, ht2⟩
    calc ∫ t, K t τ ∂μ
        = ∫ t, Set.indicator (Set.Ici τ) (fun _ ↦ (u : ℝ → ℝ) τ) t ∂μ := by rw [hK_ind]
      _ = ∫ t in Set.Ici τ, (u : ℝ → ℝ) τ ∂μ := integral_indicator measurableSet_Ici
      _ = ∫ t in Set.Icc τ 1, (u : ℝ → ℝ) τ := by
          rw [Measure.restrict_restrict measurableSet_Ici, hset]
      _ = (MeasureTheory.volume (Set.Icc τ 1)).toReal • (u : ℝ → ℝ) τ := setIntegral_const _
      _ = (u : ℝ → ℝ) τ * gammaFun τ := by
          rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hτ.2), smul_eq_mul,
            mul_comm, gammaFun_apply]
  exact hL.trans ((integral_integral_swap hK_int).trans hR)

/-- Boundary constant $r_1 = v_0 + s_0 - s_f$ from \eqref{eq:r1_r2}. -/
def r1 (s₀ s_f v₀ : ℝ) : ℝ := v₀ + s₀ - s_f

/-- Definitional formula for `r1`. -/
theorem r1_def (s₀ s_f v₀ : ℝ) : r1 s₀ s_f v₀ = v₀ + s₀ - s_f := rfl

/-- Boundary constant $r_2 = v_0 - v_f$ from \eqref{eq:r1_r2}. -/
def r2 (v₀ v_f : ℝ) : ℝ := v₀ - v_f

/-- Definitional formula for `r2`. -/
theorem r2_def (v₀ v_f : ℝ) : r2 v₀ v_f = v₀ - v_f := rfl

/-- First integral constraint function $h_1(u) = r_1 + \Lambda_1(u)$ from \eqref{eq:h_p1}. -/
def diH1 (r₁ : ℝ) (u : L2Unit) : ℝ := r₁ + diLambda1 u

/-- Definitional formula for `diH1`. -/
theorem diH1_def (r₁ : ℝ) (u : L2Unit) : diH1 r₁ u = r₁ + diLambda1 u := rfl

/-- Second integral constraint function $h_2(u) = r_2 + \Lambda_2(u)$ from \eqref{eq:h_p1}. -/
def diH2 (r₂ : ℝ) (u : L2Unit) : ℝ := r₂ + diLambda2 u

/-- Definitional formula for `diH2`. -/
theorem diH2_def (r₂ : ℝ) (u : L2Unit) : diH2 r₂ u = r₂ + diLambda2 u := rfl

/-- Vector constraint map $h(u) = (h_1(u), h_2(u))$ from \eqref{eq:h_p1}. -/
def diH (r₁ r₂ : ℝ) (u : L2Unit) : ℝ × ℝ := (diH1 r₁ u, diH2 r₂ u)

/-- Definitional formula for `diH`. -/
theorem diH_def (r₁ r₂ : ℝ) (u : L2Unit) : diH r₁ r₂ u = (diH1 r₁ u, diH2 r₂ u) := rfl

/-- Velocity state trajectory $x_2(t) = v_0 + \int_0^t u(\tau)\,d\tau$. -/
def diState2 (v₀ : ℝ) (u : L2Unit) (t : ℝ) : ℝ :=
  v₀ + ∫ τ in (0 : ℝ)..t, (u : ℝ → ℝ) τ

/-- Definitional formula for `diState2`. -/
theorem diState2_def (v₀ : ℝ) (u : L2Unit) (t : ℝ) :
    diState2 v₀ u t = v₀ + ∫ τ in (0 : ℝ)..t, (u : ℝ → ℝ) τ := rfl

/-- Position state trajectory $x_1(t) = s_0 + \int_0^t x_2(\tau)\,d\tau$. -/
def diState1 (s₀ v₀ : ℝ) (u : L2Unit) (t : ℝ) : ℝ :=
  s₀ + ∫ τ in (0 : ℝ)..t, diState2 v₀ u τ

/-- Definitional formula for `diState1`. -/
theorem diState1_def (s₀ v₀ : ℝ) (u : L2Unit) (t : ℝ) :
    diState1 s₀ v₀ u t = s₀ + ∫ τ in (0 : ℝ)..t, diState2 v₀ u τ := rfl

/-- Initial values of the state trajectories: $x_1(0) = s_0$ and $x_2(0) = v_0$. -/
@[simp]
theorem diState1_zero (s₀ v₀ : ℝ) (u : L2Unit) : diState1 s₀ v₀ u 0 = s₀ := by
  simp [diState1_def]

@[simp]
theorem diState2_zero (v₀ : ℝ) (u : L2Unit) : diState2 v₀ u 0 = v₀ := by
  simp [diState2_def]

/-- Problem (P) to Problem (P1) reformulation: the terminal boundary conditions
$x_1(1) = s_f$ and $x_2(1) = v_f$ hold if and only if $h_1(u) = 0$ and $h_2(u) = 0$. -/
theorem diState_boundary_iff_diH_eq_zero (s₀ s_f v₀ v_f : ℝ) (u : L2Unit) :
    (diState1 s₀ v₀ u 1 = s_f ∧ diState2 v₀ u 1 = v_f) ↔
      diH (r1 s₀ s_f v₀) (r2 v₀ v_f) u = (0, 0) := by
  have hint : IntervalIntegrable (fun τ ↦ ∫ s in (0 : ℝ)..τ, (u : ℝ → ℝ) s)
      MeasureTheory.volume 0 1 := by
    have hcont : ContinuousOn (fun τ ↦ ∫ s in (0 : ℝ)..τ, (u : ℝ → ℝ) s) (Set.Icc 0 1) := by
      simpa [Set.uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := (1 : ℝ))
          (by simpa [Set.uIcc_of_le zero_le_one] using integrableOn_of_L2Unit u)
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have hx2 : diState2 v₀ u 1 = v₀ + diLambda2 u := rfl
  have hx1 : diState1 s₀ v₀ u 1 = s₀ + v₀ + diLambda1 u := by
    rw [diState1_def]
    simp only [diState2_def]
    rw [intervalIntegral.integral_add intervalIntegrable_const hint,
      intervalIntegral.integral_const, sub_zero, one_smul]
    rw [diLambda1_def]
    ring
  rw [diH_def, Prod.ext_iff]
  simp only [diH1_def, diH2_def, r1_def, r2_def, hx1, hx2]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ### 3. Objective, penalty Lagrangian, dual function, and analytical solution -/

/-- Objective functional $\varphi(u) = \tfrac{1}{2}\|u\|_{{\cal L}^2}^2 =
\tfrac{1}{2}\int_0^1 u^2(t)\,dt$. -/
def diPhi (u : L2Unit) : ℝ := (1 / 2 : ℝ) * ‖u‖ ^ 2

/-- Definitional formula for `diPhi`. -/
theorem diPhi_def (u : L2Unit) : diPhi u = (1 / 2 : ℝ) * ‖u‖ ^ 2 := rfl

/-- Integral representation $\varphi(u) = \tfrac{1}{2}\int_0^1 u^2(t)\,dt$. -/
theorem diPhi_eq_half_integral_sq (u : L2Unit) :
    diPhi u = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, ((u : ℝ → ℝ) t) ^ 2 := by
  rw [diPhi_def, norm_sq_eq_integral]

/-- Finite-dimensional $\ell_1$-norm penalty functional $\sigma(y_1, y_2) = |y_1| + |y_2|$ on
$\mathbb{R}^2$. -/
def diPenaltySigma (y : ℝ × ℝ) : ℝ := |y.1| + |y.2|

/-- Definitional formula for `diPenaltySigma`. -/
theorem diPenaltySigma_def (y : ℝ × ℝ) : diPenaltySigma y = |y.1| + |y.2| := rfl

@[simp, grind =]
theorem diPenaltySigma_apply (y₁ y₂ : ℝ) : diPenaltySigma (y₁, y₂) = |y₁| + |y₂| := rfl

theorem diPenaltySigma_zero : diPenaltySigma (0 : ℝ × ℝ) = 0 := by
  simp [diPenaltySigma_def]

theorem diPenaltySigma_nonneg (y : ℝ × ℝ) : 0 ≤ diPenaltySigma y := by
  rw [diPenaltySigma_def]; positivity

/-- Penalty Lagrangian $L(u, c) = \varphi(u) + c(|h_1(u)| + |h_2(u)|)$ from
\eqref{eq:LagrnCarUnconstr}, instantiated on `Optimization.penaltyLagrangian`. -/
def diLagrangian (r₁ r₂ : ℝ) (u : L2Unit) (c : ℝ) : ℝ :=
  Optimization.penaltyLagrangian diPhi (diH r₁ r₂) diPenaltySigma u c

/-- Definitional formula for `diLagrangian`. -/
theorem diLagrangian_def (r₁ r₂ : ℝ) (u : L2Unit) (c : ℝ) :
    diLagrangian r₁ r₂ u c = Optimization.penaltyLagrangian diPhi (diH r₁ r₂) diPenaltySigma u c :=
  rfl

@[simp, grind =]
theorem diLagrangian_apply (r₁ r₂ : ℝ) (u : L2Unit) (c : ℝ) :
    diLagrangian r₁ r₂ u c = diPhi u + c * (|diH1 r₁ u| + |diH2 r₂ u|) := by
  rw [diLagrangian_def, Optimization.penaltyLagrangian_apply]
  rfl

/-- Dual function $q(c) = \inf_{u \in L^2([0,1];\mathbb{R})} L(u, c)$ for Problem (P),
instantiated on `Optimization.penaltyDualFun`. -/
def diDualFun (r₁ r₂ c : ℝ) : ℝ :=
  Optimization.penaltyDualFun diPhi (diH r₁ r₂) diPenaltySigma c

/-- Definitional formula for `diDualFun`. -/
theorem diDualFun_def (r₁ r₂ c : ℝ) :
    diDualFun r₁ r₂ c = Optimization.penaltyDualFun diPhi (diH r₁ r₂) diPenaltySigma c := rfl

/-- Set of constrained global optimal controls $S(P)$ for Problem (P1). -/
def diSolSet (r₁ r₂ : ℝ) : Set L2Unit :=
  Optimization.eqConstrainedMinSet diPhi (diH r₁ r₂)

/-- Definitional formula for `diSolSet`. -/
theorem diSolSet_def (r₁ r₂ : ℝ) :
    diSolSet r₁ r₂ = Optimization.eqConstrainedMinSet diPhi (diH r₁ r₂) := rfl

@[simp, grind =]
theorem mem_diSolSet_iff {r₁ r₂ : ℝ} {u : L2Unit} :
    u ∈ diSolSet r₁ r₂ ↔
      diH r₁ r₂ u = (0, 0) ∧ IsMinOn diPhi {v : L2Unit | diH r₁ r₂ v = (0, 0)} u :=
  Optimization.mem_eqConstrainedMinSet_iff

/-- Closed-form optimal value $M_P = 6 r_1^2 - 6 r_1 r_2 + 2 r_2^2$ of Problem (P). -/
def diMinVal (r₁ r₂ : ℝ) : ℝ := 6 * r₁ ^ 2 - 6 * r₁ * r₂ + 2 * r₂ ^ 2

/-- Definitional formula for `diMinVal`. -/
theorem diMinVal_def (r₁ r₂ : ℝ) :
    diMinVal r₁ r₂ = 6 * r₁ ^ 2 - 6 * r₁ * r₂ + 2 * r₂ ^ 2 := rfl

/-- Step-0 evaluation of `diLambda1` and `diLambda2` on `affineL2 a b`. -/
theorem diLambda2_affineL2 (a b : ℝ) : diLambda2 (affineL2 a b) = (a + 2 * b) / 2 := by
  rw [diLambda2_def, intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [MeasureTheory.integral_congr_ae (affineL2_ae_eq a b)]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (a / 2) * x ^ 2 + b * x) (affineFun a b t) t := by
    intro t _
    have h1 := ((hasDerivAt_pow 2 t).const_mul (a / 2)).add ((hasDerivAt_id' t).const_mul b)
    convert h1 using 1
    simp only [affineFun_apply]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuousOn_affineFun a b).intervalIntegrable_of_Icc zero_le_one)]
  ring

theorem diLambda1_affineL2 (a b : ℝ) : diLambda1 (affineL2 a b) = (a + 3 * b) / 6 := by
  rw [diLambda1_eq_inner_gammaL2, gammaL2, inner_toL2Unit_right]
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hae : (fun t ↦ (affineL2 a b : ℝ → ℝ) t * gammaFun t) =ᵐ[
      MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun t ↦ affineFun a b t * gammaFun t := by
    filter_upwards [affineL2_ae_eq a b] with t ht
    rw [ht]
  rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (-a / 3) * x ^ 3 + ((a - b) / 2) * x ^ 2 + b * x)
        (affineFun a b t * gammaFun t) t := by
    intro t _
    have h1 := (((hasDerivAt_pow 3 t).const_mul (-a / 3)).add
      ((hasDerivAt_pow 2 t).const_mul ((a - b) / 2))).add ((hasDerivAt_id' t).const_mul b)
    convert h1 using 1
    simp only [affineFun_apply, gammaFun_apply]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuousOn_affineFun a b).mul continuousOn_gammaFun).intervalIntegrable_of_Icc
      zero_le_one)]
  ring

/-- Step-0 formula \eqref{eq:h1_ab}: $h_1(at + b) = \frac{a + 3b + 6 r_1}{6}$. -/
theorem diH1_affineL2 (r₁ a b : ℝ) : diH1 r₁ (affineL2 a b) = (a + 3 * b + 6 * r₁) / 6 := by
  rw [diH1_def, diLambda1_affineL2]; ring

/-- Step-0 formula \eqref{eq:h2_ab}: $h_2(at + b) = \frac{a + 2b + 2 r_2}{2}$. -/
theorem diH2_affineL2 (r₂ a b : ℝ) : diH2 r₂ (affineL2 a b) = (a + 2 * b + 2 * r₂) / 2 := by
  rw [diH2_def, diLambda2_affineL2]; ring

/-- Step-0 formula \eqref{eq:phi_P1}: $\varphi(at + b) = \tfrac{1}{6}a^2 + \tfrac{1}{2}ab +
\tfrac{1}{2}b^2$. -/
theorem diPhi_affineL2 (a b : ℝ) :
    diPhi (affineL2 a b) = (1 / 6 : ℝ) * a ^ 2 + (1 / 2 : ℝ) * a * b + (1 / 2 : ℝ) * b ^ 2 := by
  rw [diPhi_eq_half_integral_sq, intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hae : (fun t ↦ ((affineL2 a b : ℝ → ℝ) t) ^ 2) =ᵐ[
      MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun t ↦ (affineFun a b t) ^ 2 := by
    filter_upwards [affineL2_ae_eq a b] with t ht
    rw [ht]
  rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (a ^ 2 / 3) * x ^ 3 + (a * b) * x ^ 2 + b ^ 2 * x)
        ((affineFun a b t) ^ 2) t := by
    intro t _
    have h1 := (((hasDerivAt_pow 3 t).const_mul (a ^ 2 / 3)).add
      ((hasDerivAt_pow 2 t).const_mul (a * b))).add ((hasDerivAt_id' t).const_mul (b ^ 2))
    convert h1 using 1
    simp only [affineFun_apply]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuousOn_affineFun a b).pow 2).intervalIntegrable_of_Icc zero_le_one)]
  ring

/-- Analytical optimal control slope $c_1 = -12(s_f - s_0) + 6(v_0 + v_f)$ from
\eqref{cPenaltyCarUnconstr}. -/
def optC1 (s₀ s_f v₀ v_f : ℝ) : ℝ := -12 * (s_f - s₀) + 6 * (v₀ + v_f)

/-- Definitional formula for `optC1`. -/
theorem optC1_def (s₀ s_f v₀ v_f : ℝ) :
    optC1 s₀ s_f v₀ v_f = -12 * (s_f - s₀) + 6 * (v₀ + v_f) := by rfl

/-- Analytical optimal control intercept $c_2 = 6(s_f - s_0) - 2(2v_0 + v_f)$ from
\eqref{cPenaltyCarUnconstr}. -/
def optC2 (s₀ s_f v₀ v_f : ℝ) : ℝ := 6 * (s_f - s₀) - 2 * (2 * v₀ + v_f)

/-- Definitional formula for `optC2`. -/
theorem optC2_def (s₀ s_f v₀ v_f : ℝ) :
    optC2 s₀ s_f v₀ v_f = 6 * (s_f - s₀) - 2 * (2 * v₀ + v_f) := by rfl

theorem optC1_eq (s₀ s_f v₀ v_f : ℝ) :
    optC1 s₀ s_f v₀ v_f = 12 * r1 s₀ s_f v₀ - 6 * r2 v₀ v_f := by
  simp only [optC1, r1_def, r2_def]; ring

theorem optC2_eq (s₀ s_f v₀ v_f : ℝ) :
    optC2 s₀ s_f v₀ v_f = -6 * r1 s₀ s_f v₀ + 2 * r2 v₀ v_f := by
  simp only [optC2, r1_def, r2_def]; ring

/-- Analytical optimal control $u^*(t) = (12 r_1 - 6 r_2) t + (-6 r_1 + 2 r_2)$ in `L2Unit`. -/
def optControlL2 (r₁ r₂ : ℝ) : L2Unit :=
  affineL2 (12 * r₁ - 6 * r₂) (-6 * r₁ + 2 * r₂)

/-- Definitional formula for `optControlL2`. -/
theorem optControlL2_def (r₁ r₂ : ℝ) :
    optControlL2 r₁ r₂ = affineL2 (12 * r₁ - 6 * r₂) (-6 * r₁ + 2 * r₂) := by rfl

/-- Analytical optimal position trajectory $x_1^*(t)$ from \eqref{solnCarUnconstr}. -/
def optState1 (s₀ s_f v₀ v_f t : ℝ) : ℝ :=
  (1 / 6 : ℝ) * optC1 s₀ s_f v₀ v_f * t ^ 3 +
    (1 / 2 : ℝ) * optC2 s₀ s_f v₀ v_f * t ^ 2 + v₀ * t + s₀

/-- Definitional formula for `optState1`. -/
theorem optState1_def (s₀ s_f v₀ v_f t : ℝ) :
    optState1 s₀ s_f v₀ v_f t =
      (1 / 6 : ℝ) * optC1 s₀ s_f v₀ v_f * t ^ 3 +
        (1 / 2 : ℝ) * optC2 s₀ s_f v₀ v_f * t ^ 2 + v₀ * t + s₀ := by rfl

/-- Analytical optimal velocity trajectory $x_2^*(t)$ from \eqref{solnCarUnconstr}. -/
def optState2 (s₀ s_f v₀ v_f t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * optC1 s₀ s_f v₀ v_f * t ^ 2 + optC2 s₀ s_f v₀ v_f * t + v₀

/-- Definitional formula for `optState2`. -/
theorem optState2_def (s₀ s_f v₀ v_f t : ℝ) :
    optState2 s₀ s_f v₀ v_f t =
      (1 / 2 : ℝ) * optC1 s₀ s_f v₀ v_f * t ^ 2 + optC2 s₀ s_f v₀ v_f * t + v₀ := by rfl

/-- Exact ODE and boundary-condition verification for the analytical solution
\eqref{solnCarUnconstr}--\eqref{cPenaltyCarUnconstr}. -/
theorem hasDerivAt_optState (s₀ s_f v₀ v_f t : ℝ) :
    HasDerivAt (optState1 s₀ s_f v₀ v_f) (optState2 s₀ s_f v₀ v_f t) t ∧
      HasDerivAt (optState2 s₀ s_f v₀ v_f)
        (affineFun (optC1 s₀ s_f v₀ v_f) (optC2 s₀ s_f v₀ v_f) t) t := by
  constructor
  · have h := ((((hasDerivAt_pow 3 t).const_mul ((1 / 6 : ℝ) * optC1 s₀ s_f v₀ v_f)).add
      ((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * optC2 s₀ s_f v₀ v_f))).add
      ((hasDerivAt_id' t).const_mul v₀)).add (hasDerivAt_const t s₀)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · simp only [optState1, Pi.add_apply]
    · simp only [optState2]; ring
  · have h := (((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * optC1 s₀ s_f v₀ v_f)).add
      ((hasDerivAt_id' t).const_mul (optC2 s₀ s_f v₀ v_f))).add (hasDerivAt_const t v₀)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · simp only [optState2, Pi.add_apply]
    · simp only [affineFun_apply]; ring

theorem optState_boundary (s₀ s_f v₀ v_f : ℝ) :
    optState1 s₀ s_f v₀ v_f 0 = s₀ ∧ optState1 s₀ s_f v₀ v_f 1 = s_f ∧
      optState2 s₀ s_f v₀ v_f 0 = v₀ ∧ optState2 s₀ s_f v₀ v_f 1 = v_f := by
  simp only [optState1, optState2, optC1, optC2]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem diH_optControlL2 (r₁ r₂ : ℝ) : diH r₁ r₂ (optControlL2 r₁ r₂) = (0, 0) := by
  rw [diH_def, optControlL2, diH1_affineL2, diH2_affineL2, Prod.ext_iff]
  constructor <;> dsimp <;> ring

theorem diPhi_optControlL2 (r₁ r₂ : ℝ) : diPhi (optControlL2 r₁ r₂) = diMinVal r₁ r₂ := by
  rw [optControlL2, diPhi_affineL2, diMinVal_def]
  ring

/-- Hilbert-space orthogonality characterization of $S(P)$: `optControlL2 r₁ r₂` is the unique
global optimal control of Problem (P1). -/
theorem mem_diSolSet_iff_eq_optControlL2 {r₁ r₂ : ℝ} {u : L2Unit} :
    u ∈ diSolSet r₁ r₂ ↔ u = optControlL2 r₁ r₂ := by
  have hfeas_opt : diH r₁ r₂ (optControlL2 r₁ r₂) = (0, 0) := diH_optControlL2 r₁ r₂
  have horth : ∀ v : L2Unit, diH r₁ r₂ v = (0, 0) →
      ⟪optControlL2 r₁ r₂, v - optControlL2 r₁ r₂⟫_ℝ = 0 := by
    intro v hv
    have hv1 : diH1 r₁ v = 0 := congrArg Prod.fst hv
    have hv2 : diH2 r₂ v = 0 := congrArg Prod.snd hv
    have ho1 : diH1 r₁ (optControlL2 r₁ r₂) = 0 := congrArg Prod.fst hfeas_opt
    have ho2 : diH2 r₂ (optControlL2 r₁ r₂) = 0 := congrArg Prod.snd hfeas_opt
    have hlam1 : ⟪v - optControlL2 r₁ r₂, gammaL2⟫_ℝ = 0 := by
      rw [inner_sub_left, ← diLambda1_eq_inner_gammaL2, ← diLambda1_eq_inner_gammaL2]
      linarith [hv1, ho1, diH1_def r₁ v, diH1_def r₁ (optControlL2 r₁ r₂)]
    have hlam2 : ⟪v - optControlL2 r₁ r₂, oneL2⟫_ℝ = 0 := by
      rw [inner_sub_left, ← diLambda2_eq_inner_oneL2, ← diLambda2_eq_inner_oneL2]
      linarith [hv2, ho2, diH2_def r₂ v, diH2_def r₂ (optControlL2 r₁ r₂)]
    let d : L2Unit := v - optControlL2 r₁ r₂
    have hinner_d : ⟪d, optControlL2 r₁ r₂⟫_ℝ = 0 := by
      rw [optControlL2, affineL2_eq_smul_gammaL2_add_smul_oneL2, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, hlam1, hlam2]
      ring
    rw [real_inner_comm]
    exact hinner_d
  have hpyth : ∀ v : L2Unit, diH r₁ r₂ v = (0, 0) →
      diPhi v = diPhi (optControlL2 r₁ r₂) + (1 / 2 : ℝ) * ‖v - optControlL2 r₁ r₂‖ ^ 2 := by
    intro v hv
    have hsub : v = optControlL2 r₁ r₂ + (v - optControlL2 r₁ r₂) := by abel
    have hn : ‖v‖ ^ 2 = ‖optControlL2 r₁ r₂‖ ^ 2 + ‖v - optControlL2 r₁ r₂‖ ^ 2 := by
      conv_lhs => rw [hsub]
      rw [norm_add_sq_real, horth v hv]
      ring
    simp only [diPhi_def, hn]; ring
  constructor
  · intro hu
    rw [mem_diSolSet_iff] at hu
    have hle : diPhi u ≤ diPhi (optControlL2 r₁ r₂) := hu.2 hfeas_opt
    rw [hpyth u hu.1] at hle
    have hnorm0 : ‖u - optControlL2 r₁ r₂‖ ^ 2 ≤ 0 := by linarith
    have hnorm_zero : ‖u - optControlL2 r₁ r₂‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  · rintro rfl
    rw [mem_diSolSet_iff]
    refine ⟨hfeas_opt, fun v hv ↦ ?_⟩
    change diPhi (optControlL2 r₁ r₂) ≤ diPhi v
    rw [hpyth v hv]
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖v - optControlL2 r₁ r₂‖ ^ 2 := by positivity
    linarith

theorem optControlL2_mem_diSolSet (r₁ r₂ : ℝ) :
    optControlL2 r₁ r₂ ∈ diSolSet r₁ r₂ :=
  mem_diSolSet_iff_eq_optControlL2.mpr rfl

end Papers.arxiv_2606_06756
