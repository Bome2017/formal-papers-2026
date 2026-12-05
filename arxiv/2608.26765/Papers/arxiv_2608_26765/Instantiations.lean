module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Ping Tang, Guan-Ju Peng, "Characterizing
   Client-Independent Stationary Bias for SCAFFOLD and FedAvg in Federated Learning",
   arXiv:2608.26765 (v1), https://arxiv.org/abs/2608.26765v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26765.LogCoshObjective
public import Papers.arxiv_2608_26765.MainResult

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Un-Centered Translation Equivalence, Numerical-Study Instantiations, and Negative Controls

This module establishes the coordinate-translation equivalence for general un-centered $C^5$
strongly convex objectives and records the exact mathematical instantiations and negative controls
companion to the simulation protocol of `arXiv:2608.26765v1`.

## Main declarations

* `UnCenteredObjective`, `UnCenteredObjective.translate`, `shiftState`, `rawLocalIter`,
  `rawNextGlobal`, `rawNextControlVec`, `rawNextState`, `rawNextState_shiftState`,
  `rawScaffoldKernel`, `rawStationaryLaw`, `raw_stationary_bias_expansion`: coordinate translation
  showing that general un-centered $C^5$ strongly convex objectives with unique minimizer
  $x^\star \in \mathbb{R}$ satisfy the identical Markov-chain dynamics and stationary-bias
  expansion for $\mathbb{E}[x] - x^\star$ with $a = g''(x^\star)$ and $\tau = g'''(x^\star)$.
* `logCosh_rademacher_main_instantiation`: Section 7 specialization for `logCoshObjective` and
  `rademacherNoise` (`H = 2, 4` and
  `simNormalizedStat`), together with nonvanishing under `asymmetricNoise`.
* `quadratic_negative_control`, `deterministic_negative_control`: Appendix J negative controls for
  `quadraticObjective` ($\tau = 0$, $B_{20}^{\mathrm{SCAF}}(H) = 0$) and `zeroNoise` ($\sigma = 0$,
  exact zero stationary bias under `Measure.dirac 0`).

## Source correspondence

* `sections/07_numerical_study.tex`: Concrete log-cosh and noise instantiations.
* `appendix/A_scope_and_inputs.tex`: General un-centered $C^5$ strongly convex objective scope.
* `appendix/J_numerical_details.tex`: Quadratic and deterministic negative controls.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2608_26765

attribute [local instance] BoundedNoiseLaw.isProb
section Helpers

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma iteratedDeriv_add_const {g : ℝ → ℝ} (c : ℝ) (hg : ContDiff ℝ 5 g) :
    ∀ k : ℕ, k ≤ 5 →
      iteratedDeriv k (fun y : ℝ ↦ g (y + c)) = fun y : ℝ ↦ iteratedDeriv k g (y + c)
  | 0, _ => by
      ext y
      simp only [iteratedDeriv_zero]
  | k + 1, hk => by
      have ih := iteratedDeriv_add_const c hg k (Nat.le_of_succ_le hk)
      ext y
      rw [congr_fun (iteratedDeriv_succ (n := k) (f := fun z : ℝ ↦ g (z + c))) y, ih]
      have hk5 : (k : WithTop ℕ∞) < 5 := by exact_mod_cast (by omega : k < 5)
      have hdiff : Differentiable ℝ (iteratedDeriv k g) :=
        hg.differentiable_iteratedDeriv k hk5
      have hidc : HasDerivAt (fun z : ℝ ↦ z + c) 1 y := by
        simpa using (hasDerivAt_id y).add_const c
      have hd : HasDerivAt (fun z : ℝ ↦ iteratedDeriv k g (z + c))
          (deriv (iteratedDeriv k g) (y + c) * 1) y := by
        simpa only [Function.comp_def] using (hdiff (y + c)).hasDerivAt.comp y hidc
      rw [hd.deriv, mul_one, ← congr_fun (iteratedDeriv_succ (n := k) (f := g)) (y + c)]

end Helpers

section UnCenteredTranslation

/-- Smooth strongly convex scalar objective with a general (not necessarily zero) unique minimizer
$x^\star \in \mathbb{R}$, matching `appendix/A_scope_and_inputs.tex` Assumption `\label{ass:scope}`
prior to translating coordinates by $x^\star$. -/
@[ext]
structure UnCenteredObjective where
  /-- Objective function $g : \mathbb{R} \to \mathbb{R}$. -/
  g : ℝ → ℝ
  /-- Unique minimizer $x^\star \in \mathbb{R}$ satisfying $g'(x^\star) = 0$. -/
  xStar : ℝ
  /-- Strong convexity parameter $\mu > 0$. -/
  μ : ℝ
  /-- Smoothness parameter $L \ge \mu$. -/
  L : ℝ
  /-- Uniform third-derivative bound $K_3 \ge 0$. -/
  K₃ : ℝ
  /-- Uniform fourth-derivative bound $K_4 \ge 0$. -/
  K₄ : ℝ
  /-- Uniform fifth-derivative bound $K_5 \ge 0$. -/
  K₅ : ℝ
  /-- Positivity of $\mu$. -/
  μ_pos : 0 < μ
  /-- Ordering $\mu \le L$. -/
  μ_le_L : μ ≤ L
  /-- Nonnegativity of $K_3$. -/
  K₃_nonneg : 0 ≤ K₃
  /-- Nonnegativity of $K_4$. -/
  K₄_nonneg : 0 ≤ K₄
  /-- Nonnegativity of $K_5$. -/
  K₅_nonneg : 0 ≤ K₅
  /-- Five-times continuous differentiability of $g$. -/
  contDiff : ContDiff ℝ 5 g
  /-- First-order stationarity $g'(x^\star) = 0$. -/
  deriv_xStar : deriv g xStar = 0
  /-- Uniform strong convexity $\mu \le g''(y)$. -/
  second_deriv_ge : ∀ y : ℝ, μ ≤ iteratedDeriv 2 g y
  /-- Uniform smoothness $g''(y) \le L$. -/
  second_deriv_le : ∀ y : ℝ, iteratedDeriv 2 g y ≤ L
  /-- Uniform bound $|g'''(y)| \le K_3$. -/
  third_deriv_abs_le : ∀ y : ℝ, |iteratedDeriv 3 g y| ≤ K₃
  /-- Uniform bound $|g''''(y)| \le K_4$. -/
  fourth_deriv_abs_le : ∀ y : ℝ, |iteratedDeriv 4 g y| ≤ K₄
  /-- Uniform bound $|g^{(5)}(y)| \le K_5$. -/
  fifth_deriv_abs_le : ∀ y : ℝ, |iteratedDeriv 5 g y| ≤ K₅

namespace UnCenteredObjective

variable (uobj : UnCenteredObjective)

/-- Translated zero-optimum objective $f(y) := g(y + x^\star)$. -/
def translate : SmoothObjective where
  f := fun y ↦ uobj.g (y + uobj.xStar)
  μ := uobj.μ
  L := uobj.L
  K₃ := uobj.K₃
  K₄ := uobj.K₄
  K₅ := uobj.K₅
  μ_pos := uobj.μ_pos
  μ_le_L := uobj.μ_le_L
  K₃_nonneg := uobj.K₃_nonneg
  K₄_nonneg := uobj.K₄_nonneg
  K₅_nonneg := uobj.K₅_nonneg
  contDiff := uobj.contDiff.comp ((contDiff_id (n := 5)).add contDiff_const)
  deriv_zero := by
    have h1 := congr_fun (iteratedDeriv_add_const uobj.xStar uobj.contDiff 1 (by norm_num)) 0
    rw [iteratedDeriv_one, iteratedDeriv_one, zero_add] at h1
    exact h1.trans uobj.deriv_xStar
  second_deriv_ge y := by
    rw [congr_fun (iteratedDeriv_add_const uobj.xStar uobj.contDiff 2 (by norm_num)) y]
    exact uobj.second_deriv_ge (y + uobj.xStar)
  second_deriv_le y := by
    rw [congr_fun (iteratedDeriv_add_const uobj.xStar uobj.contDiff 2 (by norm_num)) y]
    exact uobj.second_deriv_le (y + uobj.xStar)
  third_deriv_abs_le y := by
    rw [congr_fun (iteratedDeriv_add_const uobj.xStar uobj.contDiff 3 (by norm_num)) y]
    exact uobj.third_deriv_abs_le (y + uobj.xStar)
  fourth_deriv_abs_le y := by
    rw [congr_fun (iteratedDeriv_add_const uobj.xStar uobj.contDiff 4 (by norm_num)) y]
    exact uobj.fourth_deriv_abs_le (y + uobj.xStar)
  fifth_deriv_abs_le y := by
    rw [congr_fun (iteratedDeriv_add_const uobj.xStar uobj.contDiff 5 (by norm_num)) y]
    exact uobj.fifth_deriv_abs_le (y + uobj.xStar)

/-- Translated objective evaluation $f(y) = g(y + x^\star)$. -/
@[simp]
theorem translate_f (y : ℝ) : uobj.translate.f y = uobj.g (y + uobj.xStar) := by
  rfl

/-- Translated curvature matches $g''(x^\star)$. -/
@[simp]
theorem translate_a : uobj.translate.a = iteratedDeriv 2 uobj.g uobj.xStar := by
  rw [SmoothObjective.a_def]
  exact (congr_fun (iteratedDeriv_add_const uobj.xStar uobj.contDiff 2 (by norm_num)) 0).trans
    (by simp)

/-- Translated third derivative matches $g'''(x^\star)$. -/
@[simp]
theorem translate_τ : uobj.translate.τ = iteratedDeriv 3 uobj.g uobj.xStar := by
  rw [SmoothObjective.τ_def]
  exact (congr_fun (iteratedDeriv_add_const uobj.xStar uobj.contDiff 3 (by norm_num)) 0).trans
    (by simp)

/-- Translated fourth derivative matches $g''''(x^\star)$. -/
@[simp]
theorem translate_κ : uobj.translate.κ = iteratedDeriv 4 uobj.g uobj.xStar := by
  rw [SmoothObjective.κ_def]
  exact (congr_fun (iteratedDeriv_add_const uobj.xStar uobj.contDiff 4 (by norm_num)) 0).trans
    (by simp)

end UnCenteredObjective

/-- Coordinate shift $(x, \xi) \mapsto (x + x^\star, \xi)$ on `ZeroSumState N`. -/
def shiftState (xStar : ℝ) {N : ℕ} (z : ZeroSumState N) : ZeroSumState N :=
  (z.1 + xStar, z.2)

@[simp]
theorem shiftState_fst (xStar : ℝ) {N : ℕ} (z : ZeroSumState N) :
    (shiftState xStar z).1 = z.1 + xStar := by
  rfl

@[simp]
theorem shiftState_snd (xStar : ℝ) {N : ℕ} (z : ZeroSumState N) :
    (shiftState xStar z).2 = z.2 := by
  rfl

/-- Un-centered local SCAFFOLD iterate for `uobj : UnCenteredObjective`. -/
def rawLocalIter (uobj : UnCenteredObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) (c : Fin N) : ℕ → ℝ
  | 0 => z.1
  | h + 1 =>
    let prev := rawLocalIter uobj γ z ω c h
    let ε := if hh : h < H then ω (c, ⟨h, hh⟩) else 0
    prev - γ * (deriv uobj.g prev + z.2.1 c + ε)

/-- Exact translation invariance of local SCAFFOLD iterates for $h \le H$:
`rawLocalIter uobj γ (shiftState uobj.xStar z) ω c h =
localIter uobj.translate γ z ω c h + uobj.xStar`. -/
theorem rawLocalIter_shiftState (uobj : UnCenteredObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) (c : Fin N) :
    ∀ {h : ℕ}, h ≤ H → rawLocalIter uobj γ (shiftState uobj.xStar z) ω c h =
      localIter uobj.translate γ z ω c h + uobj.xStar
  | 0, _ => by
    unfold rawLocalIter
    rw [localIter_zero, shiftState_fst]
  | h + 1, hh => by
    have hh_lt : h < H := Nat.lt_of_succ_le hh
    have ih := rawLocalIter_shiftState uobj γ z ω c hh_lt.le
    have hderiv : ∀ y : ℝ, deriv uobj.translate.f y = deriv uobj.g (y + uobj.xStar) := fun y ↦ by
      have h1 := congr_fun (iteratedDeriv_add_const uobj.xStar uobj.contDiff 1 (by norm_num)) y
      rw [iteratedDeriv_one, iteratedDeriv_one] at h1
      have htf : uobj.translate.f = fun z ↦ uobj.g (z + uobj.xStar) := by
        ext z; exact uobj.translate_f z
      rw [htf]
      exact h1
    unfold rawLocalIter
    simp only [hh_lt, ↓reduceDIte]
    rw [ih, shiftState_snd, localIter_succ_of_lt uobj.translate γ z ω c hh_lt, hderiv]
    ring

/-- Un-centered round-end global model update for `uobj`. -/
def rawNextGlobal (uobj : UnCenteredObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) : ℝ :=
  (N : ℝ)⁻¹ * ∑ c : Fin N, rawLocalIter uobj γ z ω c H

/-- Un-centered round-end control vector update for `uobj`. -/
def rawNextControlVec (uobj : UnCenteredObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) (c : Fin N) : ℝ :=
  z.2.1 c + (rawLocalIter uobj γ z ω c H - rawNextGlobal uobj γ z ω) / (γ * H)

private lemma sum_rawNextControlVec_eq_zero (uobj : UnCenteredObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) :
    ∑ c : Fin N, rawNextControlVec uobj γ z ω c = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hdiff : ∑ c : Fin N, (rawLocalIter uobj γ z ω c H - rawNextGlobal uobj γ z ω) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        rawNextGlobal, mul_inv_cancel_left₀ hN0, sub_self]
    simp_rw [rawNextControlVec, Finset.sum_add_distrib, ← Finset.sum_div, hdiff, zero_div,
      add_zero, sum_zeroSumSubspace]

/-- Un-centered one-round SCAFFOLD transition map on `ZeroSumState N`. -/
def rawNextState (uobj : UnCenteredObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) : ZeroSumState N :=
  (rawNextGlobal uobj γ z ω,
    ⟨WithLp.toLp 2 (rawNextControlVec uobj γ z ω),
      by simpa using sum_rawNextControlVec_eq_zero uobj γ z ω⟩)

/-- Exact equivariance of `rawNextState` under `shiftState uobj.xStar` for $N > 0$. -/
theorem rawNextState_shiftState (uobj : UnCenteredObjective) {N H : ℕ} (hN : 0 < N)
    (γ : ℝ) (z : ZeroSumState N) (ω : NoiseArray N H) :
    rawNextState uobj γ (shiftState uobj.xStar z) ω =
      shiftState uobj.xStar (nextState uobj.translate γ z ω) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hg : rawNextGlobal uobj γ (shiftState uobj.xStar z) ω =
      nextGlobal uobj.translate γ z ω + uobj.xStar := by
    unfold rawNextGlobal
    simp_rw [rawLocalIter_shiftState uobj γ z ω _ le_rfl, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hN0, ← nextGlobal_def]
  have hctl : ∀ c : Fin N,
      rawNextControlVec uobj γ (shiftState uobj.xStar z) ω c =
        nextControlVec uobj.translate γ z ω c := fun c ↦ by
    unfold rawNextControlVec
    rw [shiftState_snd, rawLocalIter_shiftState uobj γ z ω c le_rfl, hg, nextControlVec_apply]
    ring
  unfold rawNextState
  ext1
  · simp only [shiftState_fst, nextState_fst]
    exact hg
  · ext c
    simp only [shiftState_snd, nextState_snd, nextControlSubspace_coe_apply]
    exact hctl c

private lemma continuous_rawLocalIter (uobj : UnCenteredObjective) {N H : ℕ} (γ : ℝ)
    (c : Fin N) :
    ∀ h : ℕ, Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ rawLocalIter uobj γ p.1 p.2 c h)
  | 0 => continuous_fst.comp continuous_fst
  | h + 1 => by
      have ih := continuous_rawLocalIter uobj (H := H) γ c h
      have hderiv : Continuous (deriv uobj.g) := by
        have h1 : deriv uobj.g = iteratedDeriv 1 uobj.g := iteratedDeriv_one.symm
        rw [h1]
        exact uobj.contDiff.continuous_iteratedDeriv 1 (by norm_num)
      have hξ : Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ p.1.2.1 c) :=
        (continuous_controlCoord c).comp continuous_fst
      have hε : Continuous (fun p : ZeroSumState N × NoiseArray N H ↦
          if hh : h < H then p.2 (c, ⟨h, hh⟩) else 0) := by
        by_cases hh : h < H
        · simp only [hh, ↓reduceDIte]
          exact (continuous_apply ((c, (⟨h, hh⟩ : Fin H)) : Fin N × Fin H)).comp continuous_snd
        · simp only [hh, ↓reduceDIte]
          exact continuous_const
      unfold rawLocalIter
      exact ih.sub (continuous_const.mul (((hderiv.comp ih).add hξ).add hε))

private lemma continuous_rawNextState (uobj : UnCenteredObjective) {N H : ℕ} (γ : ℝ) :
    Continuous (fun p : ZeroSumState N × NoiseArray N H ↦
      rawNextState uobj (H := H) γ p.1 p.2) := by
  have hg : Continuous (fun p : ZeroSumState N × NoiseArray N H ↦
      rawNextGlobal uobj (H := H) γ p.1 p.2) := by
    unfold rawNextGlobal
    refine continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦
      continuous_rawLocalIter uobj (H := H) γ c H)
  unfold rawNextState
  refine hg.prodMk (Continuous.subtype_mk ?_ _)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).comp (continuous_pi fun c ↦ ?_)
  unfold rawNextControlVec
  exact ((continuous_controlCoord c).comp continuous_fst).add
    (((continuous_rawLocalIter uobj (H := H) γ c H).sub hg).div_const _)

/-- Markov transition kernel of the un-centered SCAFFOLD chain for `uobj`. -/
def rawScaffoldKernel (uobj : UnCenteredObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) : Kernel (ZeroSumState N) (ZeroSumState N) :=
  Kernel.mk (fun z ↦ (noiseProductLaw N H noise).map (rawNextState uobj (H := H) γ z)) <| by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hmeas_z : ∀ z : ZeroSumState N, Measurable (rawNextState uobj (H := H) γ z) := fun z ↦
      ((continuous_rawNextState uobj (H := H) γ).comp
        (continuous_const.prodMk continuous_id)).measurable
    have heq : (fun z : ZeroSumState N ↦
          ((noiseProductLaw N H noise).map (rawNextState uobj (H := H) γ z)) s) =
        fun z : ZeroSumState N ↦
          ∫⁻ ω : NoiseArray N H, s.indicator 1 (rawNextState uobj (H := H) γ z ω)
            ∂(noiseProductLaw N H noise) := by
      ext z
      rw [Measure.map_apply (hmeas_z z) hs, ← lintegral_indicator_one (hs.preimage (hmeas_z z))]
      rfl
    rw [heq]
    exact ((measurable_const.indicator hs).comp
      (continuous_rawNextState uobj (H := H) γ).measurable).lintegral_prod_right'

private lemma rawScaffoldKernel_apply (uobj : UnCenteredObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) (z : ZeroSumState N) :
    rawScaffoldKernel uobj noise N H γ z =
      (noiseProductLaw N H noise).map (rawNextState uobj (H := H) γ z) := by
  rfl

/-- Stationary distribution $\pi_{\gamma,N,H}^{\mathrm{raw}}$ of the un-centered SCAFFOLD
process for `uobj`, obtained by shifting `stationaryLaw uobj.translate noise N H γ` by
$x^\star$. -/
def rawStationaryLaw (uobj : UnCenteredObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) : Measure (ZeroSumState N) :=
  (stationaryLaw uobj.translate noise N H γ).map (shiftState uobj.xStar)

private lemma rawStationaryLaw_eq (uobj : UnCenteredObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) :
    rawStationaryLaw uobj noise N H γ =
      (stationaryLaw uobj.translate noise N H γ).map (shiftState uobj.xStar) := by
  rfl

/-- `rawStationaryLaw` is a probability measure. -/
instance instIsProbabilityMeasureRawStationaryLaw (uobj : UnCenteredObjective)
    (noise : BoundedNoiseLaw) (N H : ℕ) (γ : ℝ) :
    IsProbabilityMeasure (rawStationaryLaw uobj noise N H γ) := by
  rw [rawStationaryLaw_eq]
  have hcont : Continuous (shiftState uobj.xStar (N := N)) :=
    (continuous_fst.add continuous_const).prodMk continuous_snd
  exact (Measure.isProbabilityMeasure_map_iff hcont.measurable.aemeasurable).2 inferInstance

/-- Exact invariance of `rawStationaryLaw` under `rawScaffoldKernel` and exact bias
equivalence $\int x\,d\pi^{\mathrm{raw}} - x^\star = b_{\gamma,N,H}(f_{\mathrm{trans}})$,
delivering Theorem `\label{thm:main}` directly for un-centered objectives $g$ with optimum
$x^\star \ne 0$ and coefficients $a = g''(x^\star)$, $\tau = g'''(x^\star)$. -/
theorem raw_stationary_bias_expansion (uobj : UnCenteredObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    (∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaStationary uobj.translate H →
      (rawScaffoldKernel uobj noise N H γ).Invariant (rawStationaryLaw uobj noise N H γ) ∧
      (∫ z, z.1 ∂(rawStationaryLaw uobj noise N H γ) - uobj.xStar =
        stationaryBias uobj.translate noise N H γ)) ∧
    ∃ γ₀ > 0, ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ γ₀ →
      (∫ z, z.1 ∂(rawStationaryLaw uobj noise N H γ) - uobj.xStar =
        -(iteratedDeriv 3 uobj.g uobj.xStar * noise.σ ^ 2) /
            (4 * (iteratedDeriv 2 uobj.g uobj.xStar) ^ 2) * (γ / (N : ℝ)) -
          (iteratedDeriv 3 uobj.g uobj.xStar * noise.σ ^ 2) /
            (12 * iteratedDeriv 2 uobj.g uobj.xStar) *
            (((H : ℝ) - 1) * (5 * (H : ℝ) - 1) / (H : ℝ)) * γ ^ 2 +
          biasRemainder uobj.translate noise N H γ) ∧
      |biasRemainder uobj.translate noise N H γ| ≤ C * (γ ^ 2 / (N : ℝ) + γ ^ 3) := by
  have hpart1 : ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaStationary uobj.translate H →
      (rawScaffoldKernel uobj noise N H γ).Invariant (rawStationaryLaw uobj noise N H γ) ∧
      (∫ z, z.1 ∂(rawStationaryLaw uobj noise N H γ) - uobj.xStar =
        stationaryBias uobj.translate noise N H γ) := fun N hN γ hγ0 hγ ↦ by
    have hN_pos : 0 < N := by omega
    have hshift_cont : Continuous (shiftState uobj.xStar (N := N)) :=
      (continuous_fst.add continuous_const).prodMk continuous_snd
    have hinv_t := stationaryLaw_invariant uobj.translate noise hN hH hγ0 hγ
    have hinv : (rawScaffoldKernel uobj noise N H γ).Invariant
        (rawStationaryLaw uobj noise N H γ) := by
      rw [Kernel.Invariant, rawStationaryLaw_eq]
      have hbind : (rawScaffoldKernel uobj noise N H γ) ∘ₘ
            ((stationaryLaw uobj.translate noise N H γ).map (shiftState uobj.xStar)) =
          ((scaffoldKernel uobj.translate noise N H γ) ∘ₘ
            (stationaryLaw uobj.translate noise N H γ)).map (shiftState uobj.xStar) := by
        rw [Measure.bind_map hshift_cont.measurable.aemeasurable
            (rawScaffoldKernel uobj noise N H γ).aemeasurable,
          Measure.map_bind (scaffoldKernel uobj.translate noise N H γ).aemeasurable
            hshift_cont.measurable.aemeasurable]
        refine Measure.bind_congr_right (.of_forall fun z ↦ ?_)
        dsimp only
        rw [rawScaffoldKernel_apply, scaffoldKernel_apply,
          Measure.map_map hshift_cont.measurable
            (continuous_nextState_right uobj.translate γ z).measurable]
        exact Measure.map_congr (.of_forall fun ω ↦ rawNextState_shiftState uobj hN_pos γ z ω)
      rw [hbind, hinv_t.def]
    have hbias : ∫ z, z.1 ∂(rawStationaryLaw uobj noise N H γ) - uobj.xStar =
        stationaryBias uobj.translate noise N H γ := by
      rw [rawStationaryLaw_eq, integral_map hshift_cont.measurable.aemeasurable
        continuous_fst.aestronglyMeasurable]
      simp only [shiftState_fst]
      rw [integral_add (integrable_stationaryLaw_of_continuous uobj.translate noise continuous_fst)
        (integrable_const uobj.xStar), integral_const, smul_eq_mul, Measure.real_def,
        measure_univ, ENNReal.toReal_one, one_mul, stationaryBias_def]
      ring
    exact ⟨hinv, hbias⟩
  obtain ⟨γ₀, hγ₀, C, hC0, hmain⟩ := main_stationary_bias_expansion uobj.translate noise hH
  refine ⟨hpart1, min γ₀ (gammaStationary uobj.translate H),
    lt_min hγ₀ (gammaStationary_pos uobj.translate (by omega)), C, hC0, fun N hN γ hγ0 hγ ↦ ?_⟩
  have h1 := (hpart1 hN hγ0 (hγ.trans (min_le_right _ _))).2
  have h2 := hmain hN hγ0 (hγ.trans (min_le_left _ _))
  rw [UnCenteredObjective.translate_a, UnCenteredObjective.translate_τ] at h2
  exact ⟨h1.trans h2.1, h2.2⟩

end UnCenteredTranslation

section NumericalStudyAndNegativeControls

/-- Section 7 specialization for `logCoshObjective` under `rademacherNoise`: for fixed $H \ge
2$, the normalized residual `simNormalizedStat`
of `stationaryBias` converges to $-\frac{(H - 1)(5 H - 1)}{24 H}$ uniformly at rate
$O_H(1 / N + \gamma)$, with $B_{20}^{\mathrm{SCAF}}(2) = -3/16$,
$B_{20}^{\mathrm{SCAF}}(4) = -19/32$, and nonzero second-order bias coefficients under both
`rademacherNoise` and `asymmetricNoise`. -/
theorem logCosh_rademacher_main_instantiation {H : ℕ} (hH : 2 ≤ H) :
    (B20SCAF logCoshObjective rademacherNoise 2 = -3 / 16) ∧
      (B20SCAF logCoshObjective rademacherNoise 4 = -19 / 32) ∧
      (B20SCAF logCoshObjective rademacherNoise H ≠ 0) ∧
      (B20SCAF logCoshObjective asymmetricNoise H ≠ 0) ∧
      (∃ γ₀ > 0, ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ γ₀ →
        |simNormalizedStat (stationaryBias logCoshObjective rademacherNoise N H γ) γ N -
            (-(((H : ℝ) - 1) * (5 * (H : ℝ) - 1)) / (24 * (H : ℝ)))| ≤
          C * ((1 : ℝ) / (N : ℝ) + γ)) := by
  obtain ⟨γ₀, hγ₀, C, hC0, hmain⟩ := main_stationary_bias_expansion logCoshObjective rademacherNoise
    hH
  refine ⟨B20SCAF_logCosh_rademacher_two, B20SCAF_logCosh_rademacher_four,
    B20SCAF_logCosh_rademacher_ne_zero hH, B20SCAF_logCosh_asymmetric_ne_zero hH,
    γ₀, hγ₀, C, hC0, fun N hN γ hγ0 hγ ↦ ?_⟩
  have h1 := hmain hN hγ0 hγ
  have hrem : |stationaryBias logCoshObjective rademacherNoise N H γ -
      (-(logCoshObjective.τ * rademacherNoise.σ ^ 2) / (4 * logCoshObjective.a ^ 2) *
          (γ / (N : ℝ)) +
        B20SCAF logCoshObjective rademacherNoise H * γ ^ 2)| ≤ C * remScale γ N := by
    have hdiff : stationaryBias logCoshObjective rademacherNoise N H γ -
        (-(logCoshObjective.τ * rademacherNoise.σ ^ 2) / (4 * logCoshObjective.a ^ 2) *
            (γ / (N : ℝ)) +
          B20SCAF logCoshObjective rademacherNoise H * γ ^ 2) =
        biasRemainder logCoshObjective rademacherNoise N H γ := by
      rw [biasRemainder_def]
    rw [hdiff]
    have hrew : stationaryBias logCoshObjective rademacherNoise N H γ =
        -(logCoshObjective.τ * rademacherNoise.σ ^ 2) / (4 * logCoshObjective.a ^ 2) *
            (γ / (N : ℝ)) +
          B20SCAF logCoshObjective rademacherNoise H * γ ^ 2 +
          biasRemainder logCoshObjective rademacherNoise N H γ := by
      rw [h1.1, B20SCAF_def]
      ring
    have heq : biasRemainder logCoshObjective rademacherNoise N H γ =
        stationaryBias logCoshObjective rademacherNoise N H γ -
          (-(logCoshObjective.τ * rademacherNoise.σ ^ 2) / (4 * logCoshObjective.a ^ 2) *
              (γ / (N : ℝ)) -
            (logCoshObjective.τ * rademacherNoise.σ ^ 2) / (12 * logCoshObjective.a) *
              (((H : ℝ) - 1) * (5 * (H : ℝ) - 1) / (H : ℝ)) * γ ^ 2) := by
      linarith [h1.1]
    rw [← remScale_def] at h1
    exact h1.2
  simpa only [B20SCAF_logCosh_rademacher] using
    simNormalizedStat_sub_B20SCAF_le hγ0 (by omega : 1 ≤ N) hrem

/-- Quadratic negative control (`appendix/J_numerical_details.tex`): for `quadraticObjective` and
any bounded noise law, both displayed bias coefficients vanish and
$|b_{\gamma,N,H}| \le C_H\bigl(\frac{\gamma^2}{N} + \gamma^3\bigr)$ (in fact the stationary mean
vanishes identically in the linear contraction regime). -/
theorem quadratic_negative_control (noise : BoundedNoiseLaw) {H : ℕ} (hH : 2 ≤ H) :
    B20SCAF quadraticObjective noise H = 0 ∧
      ∃ γ₀ > 0, ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ γ₀ →
        |stationaryBias quadraticObjective noise N H γ| ≤ C * (γ ^ 2 / (N : ℝ) + γ ^ 3) := by
  obtain ⟨γ₀, hγ₀, C, hC0, hmain⟩ := main_stationary_bias_expansion quadraticObjective noise hH
  refine ⟨B20SCAF_quadratic_eq_zero noise H, γ₀, hγ₀, C, hC0, fun N hN γ hγ0 hγ ↦ ?_⟩
  have h1 := hmain hN hγ0 hγ
  rw [quadraticObjective_τ] at h1
  have hrew : stationaryBias quadraticObjective noise N H γ =
      biasRemainder quadraticObjective noise N H γ := by
    have h0 := h1.1
    norm_num at h0
    exact h0
  rw [hrew]
  exact h1.2

/-- Exact deterministic negative control (`appendix/J_numerical_details.tex`): under `zeroNoise`,
the Dirac point mass at `0` is invariant under `scaffoldKernel`, so `stationaryLaw = Measure.dirac
0` and `stationaryBias obj zeroNoise N H γ = 0` identically for $N \ge 2$, $H \ge 2$, and
$0 < \gamma \le \gamma_{\mathrm{stat}}(H)$. -/
theorem deterministic_negative_control (obj : SmoothObjective) {N H : ℕ} (hN : 2 ≤ N)
    (hH : 2 ≤ H) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ gammaStationary obj H) :
    stationaryBias obj zeroNoise N H γ = 0 := by
  have hnoise_dirac : noiseProductLaw N H zeroNoise = Measure.dirac 0 := by
    rw [noiseProductLaw_def]
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    by_cases h0 : (0 : NoiseArray N H) ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem h0, Pi.one_apply]
      have hprod : ∀ i : Fin N × Fin H, zeroNoise.law (s i) = 1 := fun i ↦ by
        have hi : (0 : ℝ) ∈ s i := h0 i trivial
        rw [zeroNoise_law, Measure.dirac_apply' _ (hs i), Set.indicator_of_mem hi, Pi.one_apply]
      exact (Finset.prod_eq_one fun i _ ↦ hprod i).symm
    · rw [Set.indicator_of_notMem h0]
      simp only [Set.mem_univ_pi] at h0
      push Not at h0
      obtain ⟨i₀, hi₀⟩ := h0
      have hi₀' : (0 : ℝ) ∉ s i₀ := hi₀
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by
        rw [zeroNoise_law, Measure.dirac_apply' _ (hs i₀), Set.indicator_of_notMem hi₀'])).symm
  have hlocal0 : ∀ (c : Fin N) {h : ℕ}, h ≤ H →
      localIter obj (H := H) γ (0 : ZeroSumState N) 0 c h = 0 := by
    intro c h hh
    induction h with
    | zero => exact localIter_zero obj γ 0 0 c
    | succ h ih =>
      have hh_lt : h < H := Nat.lt_of_succ_le hh
      rw [localIter_succ_of_lt obj γ 0 0 c hh_lt, ih hh_lt.le, obj.deriv_zero]
      simp
  have hnext0 : nextState obj (N := N) (H := H) γ 0 0 = 0 := by
    ext1
    · simp [nextState_fst, nextGlobal_def, hlocal0 _ le_rfl]
    · ext c
      simp [nextState_snd, nextControlSubspace_coe_apply, nextControlVec_apply, nextGlobal_def,
        hlocal0 _ le_rfl]
  have hinv : (scaffoldKernel obj zeroNoise N H γ).Invariant (Measure.dirac (0 : ZeroSumState N)) :=
    by
    rw [Kernel.Invariant, Measure.dirac_bind (scaffoldKernel obj zeroNoise N H γ).measurable,
      scaffoldKernel_apply, hnoise_dirac,
      Measure.map_dirac (0 : NoiseArray N H), hnext0]
  have heq : Measure.dirac (0 : ZeroSumState N) = stationaryLaw obj zeroNoise N H γ :=
    stationaryLaw_unique obj zeroNoise hN hH hγ0 hγ _ hinv
  rw [stationaryBias_def, ← heq, integral_dirac]
  rfl

end NumericalStudyAndNegativeControls

end Papers.arxiv_2608_26765
