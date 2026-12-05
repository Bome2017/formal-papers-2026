/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Hanmin Li, Xun Qian,
   Peter Richtárik, "Broximal Alignment for Global Non-Convex Optimization", arXiv:2604.13483,
   https://arxiv.org/abs/2604.13483. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_13483/README.md.
-/

public import Papers.arxiv_2604_13483.Aiming
public import Papers.arxiv_2604_13483.Basic
public import Papers.arxiv_2604_13483.Defs

import PaperLib.Optimization.VariationalAnalysis.NearestPoint
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Counterexample to Connectedness of Minimizers under Aiming

Constructs an explicit everywhere differentiable function on $\mathbb{R}^2$ satisfying the
aiming condition (`IsAimingWith 1`) whose global minimizer set is disconnected, refuting
Proposition `\label{prop:aiming_connected}` in Appendix C.6 of `arXiv:2604.13483` when
$\mathcal{X}_f$ is unbounded (and the corresponding `Aiming` / `Disconnected X_f` entry in
`\label{tab:summary}`).

## Main declarations

- `aimingCounterexampleFun`, `aimingCounterexampleFun_def`: explicit everywhere differentiable
  counterexample $f(x, y) = \exp(A(x))\, y^6 (e^{-x} - y)^2$ on $\{0 < y < e^{-x}\}$ and $0$
  elsewhere.
- `aimingCounterexampleFun_differentiable`, `aimingCounterexampleFun_isAimingWith`,
  `aimingCounterexampleFun_not_isConnected`: verification of all standing hypotheses, aiming with
  $\theta = 1$, and disconnectedness of $\mathcal{X}_f$.
- `aiming_not_isConnected_counterexample`, `prop_aiming_connected_false`: explicit existential
  witness and negated universal disproof theorem under all standing and local hypotheses.

## Source correspondence

Read against `example_paper.tex` (`arXiv:2604.13483`):
- Section 3.2 (`\label{tab:summary}`, row `Aiming`, `Disconnected X_f`) and Appendix C.6:
  `aimingCounterexampleFun`,
  `aiming_not_isConnected_counterexample`, `prop_aiming_connected_false`.

## Formalization Notes

Proposition `\label{prop:aiming_connected}` in Appendix C.6 (`example_paper.tex:1189`) claims
that every differentiable function $f : \mathbb{R}^d \to \mathbb{R}$ satisfying the aiming
condition has a connected global minimizer set $\mathcal{X}_f$. That claim fails for $d \ge 2$
when $\mathcal{X}_f$ is unbounded (`prop_aiming_connected_false`). Repairs assuming bounded
(compact) $\mathcal{X}_f$ or $d = 1$ appear in `Papers.arxiv_2604_13483.Aiming`, together
with the standing-hypothesis non-vacuity witness `aiming_standing_nonvacuous`.
-/

public section

open Filter Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2604_13483

section Counterexample

private noncomputable def pt2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

private lemma pt2_zero (a b : ℝ) : pt2 a b 0 = a := rfl

private lemma pt2_one (a b : ℝ) : pt2 a b 1 = b := rfl

private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

private lemma coord_sub_abs_le_norm (p q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |q i - p i| ≤ ‖q - p‖ := by
  have h := PiLp.norm_apply_le (q - p) i
  simpa [Real.norm_eq_abs] using h

private lemma abs_exp_sub_exp_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm (Real.exp a) (Real.exp b), abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
      abs_of_nonneg (sub_nonneg.mpr hab)]
    have h1 : a - b + 1 ≤ Real.exp (a - b) := Real.add_one_le_exp (a - b)
    have h2 : Real.exp b * (1 - Real.exp (a - b)) = Real.exp b - Real.exp a := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      ring_nf
    have h3 : Real.exp b - Real.exp a ≤ Real.exp b * (b - a) := by
      rw [← h2]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos b).le
    exact h3.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (sub_nonneg.mpr hab))
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    have h1 : b - a + 1 ≤ Real.exp (b - a) := Real.add_one_le_exp (b - a)
    have h2 : Real.exp a * (1 - Real.exp (b - a)) = Real.exp a - Real.exp b := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      ring_nf
    have h3 : Real.exp a - Real.exp b ≤ Real.exp a * (a - b) := by
      rw [← h2]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos a).le
    exact h3.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (sub_nonneg.mpr hba))

private noncomputable def aimingA (x : ℝ) : ℝ :=
  -1000 * Real.exp (2 * x) + 1000 * Real.exp (2 * Real.exp (-x))

private noncomputable def aimingADeriv (x : ℝ) : ℝ :=
  -2000 * Real.exp (2 * x) - 2000 * Real.exp (-x) * Real.exp (2 * Real.exp (-x))

private lemma hasDerivAt_aimingA (x : ℝ) : HasDerivAt aimingA (aimingADeriv x) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -1000 * Real.exp (2 * u)) (-2000 * Real.exp (2 * x)) x := by
    have h2x : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (2 * u)) (Real.exp (2 * x) * 2) x :=
      (Real.hasDerivAt_exp (2 * x)).comp x h2x
    convert hexp.const_mul (-1000) using 1
    ring
  have h2 : HasDerivAt (fun u : ℝ ↦ 1000 * Real.exp (2 * Real.exp (-u)))
      (-2000 * Real.exp (-x) * Real.exp (2 * Real.exp (-x))) x := by
    have hexp2 : HasDerivAt (fun u : ℝ ↦ Real.exp (2 * Real.exp (-u)))
        (Real.exp (2 * Real.exp (-x)) * (2 * (Real.exp (-x) * (-1)))) x :=
      ((hasDerivAt_id x).neg.exp.const_mul 2).exp
    convert hexp2.const_mul 1000 using 1
    ring
  exact (h1.fun_add h2).congr_deriv (by dsimp [aimingADeriv]; ring)

/-- Explicit everywhere differentiable counterexample on $\mathbb{R}^2$ demonstrating that an
aiming function can have a disconnected global minimizer set when $\mathcal{X}_f$ is unbounded:
$f(x, y) = \exp(A(x))\, y^6 (e^{-x} - y)^2$ on $\{0 < y < e^{-x}\}$ and $0$ elsewhere, where
$A(x) = -1000 e^{2x} + 1000 e^{2 e^{-x}}$. -/
noncomputable def aimingCounterexampleFun (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 < v 1 ∧ v 1 < Real.exp (-v 0) then
    Real.exp (-1000 * Real.exp (2 * v 0) + 1000 * Real.exp (2 * Real.exp (-v 0))) *
      v 1 ^ 6 * (Real.exp (-v 0) - v 1) ^ 2
  else 0

/-- Definitional unfolding of `aimingCounterexampleFun`. -/
theorem aimingCounterexampleFun_def (v : EuclideanSpace ℝ (Fin 2)) :
    aimingCounterexampleFun v =
      if 0 < v 1 ∧ v 1 < Real.exp (-v 0) then
        Real.exp (-1000 * Real.exp (2 * v 0) + 1000 * Real.exp (2 * Real.exp (-v 0))) *
          v 1 ^ 6 * (Real.exp (-v 0) - v 1) ^ 2
      else 0 := by rfl

private lemma aimingCounterexampleFun_nonneg (v : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ aimingCounterexampleFun v := by
  rw [aimingCounterexampleFun_def]
  split_ifs <;> positivity

private lemma aimingCounterexampleFun_pos_of_mem {v : EuclideanSpace ℝ (Fin 2)}
    (hv0 : 0 < v 1) (hv1 : v 1 < Real.exp (-v 0)) :
    0 < aimingCounterexampleFun v := by
  rw [aimingCounterexampleFun_def]
  split_ifs with h
  · have hdiff : 0 < Real.exp (-v 0) - v 1 := sub_pos.mpr hv1
    positivity
  · exact absurd ⟨hv0, hv1⟩ h

private lemma aimingCounterexampleFun_eq_zero_iff (v : EuclideanSpace ℝ (Fin 2)) :
    aimingCounterexampleFun v = 0 ↔ v 1 ≤ 0 ∨ Real.exp (-v 0) ≤ v 1 := by
  constructor
  · intro hv
    by_contra h
    rw [not_or, not_le, not_le] at h
    exact (aimingCounterexampleFun_pos_of_mem h.1 h.2).ne' hv
  · intro hv
    rw [aimingCounterexampleFun_def]
    split_ifs with h
    · exfalso
      rcases hv with h0 | h1 <;> linarith [h.1, h.2]
    · rfl

private lemma aimingCounterexampleFun_globalMinimizers :
    globalMinimizers (fun z ↦ (aimingCounterexampleFun z : EReal)) =
      {v : EuclideanSpace ℝ (Fin 2) | v 1 ≤ 0 ∨ Real.exp (-v 0) ≤ v 1} := by
  ext v
  rw [mem_globalMinimizers_coe_iff]
  constructor
  · intro hv
    have h0 : aimingCounterexampleFun (pt2 0 0) = 0 :=
      (aimingCounterexampleFun_eq_zero_iff (pt2 0 0)).mpr (Or.inl (by simp [pt2_one]))
    have hle : aimingCounterexampleFun v ≤ 0 := by simpa [h0] using hv (pt2 0 0)
    have heq : aimingCounterexampleFun v = 0 :=
      le_antisymm hle (aimingCounterexampleFun_nonneg v)
    exact (aimingCounterexampleFun_eq_zero_iff v).mp heq
  · intro hv y
    rw [(aimingCounterexampleFun_eq_zero_iff v).mpr hv]
    exact aimingCounterexampleFun_nonneg y

private lemma hasFDerivAt_zero_of_quad_bound {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hfp : f p = 0) {C : ℝ}
    (hbound : ∀ᶠ q in 𝓝 p, 0 ≤ f q ∧ f q ≤ C * ‖q - p‖ ^ 2) :
    HasFDerivAt f (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p := by
  rw [hasFDerivAt_iff_tendsto]
  have hle : ∀ᶠ q in 𝓝 p,
      ‖q - p‖⁻¹ * ‖f q - f p - (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (q - p)‖ ≤
        C * ‖q - p‖ := by
    filter_upwards [hbound] with q ⟨hq0, hqC⟩
    simp only [hfp, sub_zero, zero_apply, Real.norm_eq_abs, abs_of_nonneg hq0]
    by_cases hqp : q = p
    · subst hqp
      simp [hfp]
    · have hnpos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqp)
      calc
        ‖q - p‖⁻¹ * f q ≤ ‖q - p‖⁻¹ * (C * ‖q - p‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hqC (inv_nonneg.mpr hnpos.le)
        _ = C * ‖q - p‖ := by
          field_simp [hnpos.ne']
  have hnonneg : ∀ᶠ q in 𝓝 p,
      0 ≤ ‖q - p‖⁻¹ * ‖f q - f p - (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (q - p)‖ := by
    filter_upwards with q
    positivity
  have hlim : Tendsto (fun q : EuclideanSpace ℝ (Fin 2) ↦ C * ‖q - p‖) (𝓝 p)
      (𝓝 (C * ‖p - p‖)) :=
    tendsto_const_nhds.mul ((continuous_id.sub continuous_const).norm.tendsto p)
  rw [sub_self, norm_zero, mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hnonneg hle

private lemma hasFDerivAt_bump (p : EuclideanSpace ℝ (Fin 2)) :
    let bump := fun v : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (aimingA (v 0)) * v 1 ^ 6 * (Real.exp (-v 0) - v 1) ^ 2
    ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt bump L p ∧
        ∀ w : EuclideanSpace ℝ (Fin 2),
          L w =
            bump p * aimingADeriv (p 0) * w 0 +
              Real.exp (aimingA (p 0)) * (6 * p 1 ^ 5) * (Real.exp (-p 0) - p 1) ^ 2 * w 1 +
              Real.exp (aimingA (p 0)) * p 1 ^ 6 *
                (2 * (Real.exp (-p 0) - p 1) * (-Real.exp (-p 0) * w 0 - w 1)) := by
  intro bump
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))) p := by
    simpa [EuclideanSpace.inner_single_left] using
      (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).hasFDerivAt (x := p)
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
      (innerSL ℝ (EuclideanSpace.single 1 (1 : ℝ))) p := by
    simpa [EuclideanSpace.inner_single_left] using
      (innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).hasFDerivAt (x := p)
  have hA : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ aimingA (z 0))
      (aimingADeriv (p 0) • innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) p := by
    simpa [Function.comp_def] using (hasDerivAt_aimingA (p 0)).comp_hasFDerivAt p h0
  have hExpA : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (aimingA (z 0)))
      (Real.exp (aimingA (p 0)) •
        (aimingADeriv (p 0) • innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))) p :=
    hA.exp
  have hPow6 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 ^ 6)
      (((6 : ℕ) • p 1 ^ 5) • innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) p :=
    h1.pow 6
  have hExpNeg : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-z 0))
      (Real.exp (-p 0) • -innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) p :=
    h0.neg.exp
  have hDiffSq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (Real.exp (-z 0) - z 1) ^ 2)
      (((2 : ℕ) • (Real.exp (-p 0) - p 1) ^ 1) •
        (Real.exp (-p 0) • -innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) -
          innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))) p :=
    (hExpNeg.fun_sub h1).pow 2
  have hBump := (hExpA.fun_mul hPow6).fun_mul hDiffSq
  refine ⟨_, hBump, fun w ↦ ?_⟩
  simp only [add_apply, sub_apply, smul_apply, neg_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, pow_one, innerSL_apply_apply, EuclideanSpace.inner_single_left,
    starRingEnd_apply, star_trivial, one_mul, bump]
  ring

private lemma differentiableAt_and_fderiv_counterexample (p : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ aimingCounterexampleFun p ∧
      (0 < p 1 → p 1 < Real.exp (-p 0) →
        ∀ w : EuclideanSpace ℝ (Fin 2),
          fderiv ℝ aimingCounterexampleFun p w =
            aimingCounterexampleFun p * aimingADeriv (p 0) * w 0 +
              Real.exp (aimingA (p 0)) * (6 * p 1 ^ 5) * (Real.exp (-p 0) - p 1) ^ 2 * w 1 +
              Real.exp (aimingA (p 0)) * p 1 ^ 6 *
                (2 * (Real.exp (-p 0) - p 1) * (-Real.exp (-p 0) * w 0 - w 1))) := by
  let bump : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦
    Real.exp (aimingA (v 0)) * v 1 ^ 6 * (Real.exp (-v 0) - v 1) ^ 2
  have h0_cont : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) :=
    (ContinuousLinearMap.continuous (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))).congr
      fun v ↦ by simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have h1_cont : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) :=
    (ContinuousLinearMap.continuous (innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).congr
      fun v ↦ by simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have hexp_cont : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-v 0)) :=
    Real.continuous_exp.comp h0_cont.neg
  have hcase : (0 < p 1 ∧ p 1 < Real.exp (-p 0)) ∨
      (p 1 < 0 ∨ Real.exp (-p 0) < p 1) ∨ p 1 = 0 ∨ p 1 = Real.exp (-p 0) := by
    rcases lt_trichotomy (p 1) 0 with hneg | hzero | hpos
    · exact Or.inr (Or.inl (Or.inl hneg))
    · exact Or.inr (Or.inr (Or.inl hzero))
    · rcases lt_trichotomy (p 1) (Real.exp (-p 0)) with hlt | heq | hgt
      · exact Or.inl ⟨hpos, hlt⟩
      · exact Or.inr (Or.inr (Or.inr heq))
      · exact Or.inr (Or.inl (Or.inr hgt))
  rcases hcase with hpD | hpOut | hp0 | hpExp
  · obtain ⟨L, hL, hLw⟩ := hasFDerivAt_bump p
    have hD_open : IsOpen {v : EuclideanSpace ℝ (Fin 2) | 0 < v 1 ∧ v 1 < Real.exp (-v 0)} :=
      (isOpen_lt continuous_const h1_cont).inter (isOpen_lt h1_cont hexp_cont)
    have hev : aimingCounterexampleFun =ᶠ[𝓝 p] bump := by
      filter_upwards [hD_open.mem_nhds hpD] with q hq
      rw [aimingCounterexampleFun_def, ite_eq_left_iff.mpr fun h ↦ absurd hq h]
      dsimp [bump, aimingA]
    have hf : HasFDerivAt aimingCounterexampleFun L p := hL.congr_of_eventuallyEq hev
    refine ⟨hf.differentiableAt, fun _ _ w ↦ ?_⟩
    rw [hf.fderiv, hLw w]
    have hp_val : aimingCounterexampleFun p = bump p := by
      rw [aimingCounterexampleFun_def, ite_eq_left_iff.mpr fun h ↦ absurd hpD h]
      dsimp [bump, aimingA]
    rw [hp_val]
  · have hOut_open :
        IsOpen {v : EuclideanSpace ℝ (Fin 2) | v 1 < 0 ∨ Real.exp (-v 0) < v 1} :=
      (isOpen_lt h1_cont continuous_const).union (isOpen_lt hexp_cont h1_cont)
    have hev : aimingCounterexampleFun =ᶠ[𝓝 p] 0 := by
      filter_upwards [hOut_open.mem_nhds hpOut] with q hq
      refine (aimingCounterexampleFun_eq_zero_iff q).mpr ?_
      rcases hq with h | h
      · exact Or.inl h.le
      · exact Or.inr h.le
    have hf : HasFDerivAt aimingCounterexampleFun (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p :=
      (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hev
    exact ⟨hf.differentiableAt, fun h1 h2 _ ↦ by rcases hpOut with h | h <;> linarith⟩
  · have hfp : aimingCounterexampleFun p = 0 :=
      (aimingCounterexampleFun_eq_zero_iff p).mpr (Or.inl hp0.le)
    let M : ℝ := Real.exp (1000 * Real.exp (2 * Real.exp (1 - p 0))) *
      (Real.exp (1 - p 0)) ^ 2
    have hbound : ∀ᶠ q in 𝓝 p, 0 ≤ aimingCounterexampleFun q ∧
        aimingCounterexampleFun q ≤ M * ‖q - p‖ ^ 2 := by
      filter_upwards [Metric.ball_mem_nhds p zero_lt_one] with q hq
      rw [Metric.mem_ball, dist_eq_norm] at hq
      refine ⟨aimingCounterexampleFun_nonneg q, ?_⟩
      by_cases hqD : 0 < q 1 ∧ q 1 < Real.exp (-q 0)
      · have hq0_ge : p 0 - 1 ≤ q 0 := by
          have := (abs_le.mp ((coord_sub_abs_le_norm p q 0).trans hq.le)).1
          linarith
        have hnegq : -q 0 ≤ 1 - p 0 := by linarith
        have hexp_negq : Real.exp (-q 0) ≤ Real.exp (1 - p 0) := Real.exp_le_exp.mpr hnegq
        have hA_le : aimingA (q 0) ≤ 1000 * Real.exp (2 * Real.exp (1 - p 0)) := by
          have h1 : -1000 * Real.exp (2 * q 0) ≤ 0 := by nlinarith [Real.exp_pos (2 * q 0)]
          have h2 : Real.exp (2 * Real.exp (-q 0)) ≤ Real.exp (2 * Real.exp (1 - p 0)) :=
            Real.exp_le_exp.mpr (by linarith)
          dsimp [aimingA]
          linarith
        have hq1_le : |q 1| ≤ ‖q - p‖ := by
          simpa [hp0] using coord_sub_abs_le_norm p q 1
        have hq1_lt_one : |q 1| ≤ 1 := hq1_le.trans hq.le
        have hpow6 : q 1 ^ 6 ≤ ‖q - p‖ ^ 2 := by
          have hq1_sq : q 1 ^ 2 ≤ 1 := by
            have := (sq_le_sq₀ (abs_nonneg (q 1)) zero_le_one).mpr hq1_lt_one
            simpa using this
          have hq1_4 : q 1 ^ 4 ≤ 1 := by nlinarith [sq_nonneg (q 1)]
          have hsq_norm : q 1 ^ 2 ≤ ‖q - p‖ ^ 2 := by
            have := (sq_le_sq₀ (abs_nonneg (q 1)) (norm_nonneg (q - p))).mpr hq1_le
            simpa using this
          calc
            q 1 ^ 6 = q 1 ^ 4 * q 1 ^ 2 := by ring
            _ ≤ 1 * ‖q - p‖ ^ 2 := mul_le_mul hq1_4 hsq_norm (sq_nonneg _) zero_le_one
            _ = ‖q - p‖ ^ 2 := one_mul _
        have hdiff_sq : (Real.exp (-q 0) - q 1) ^ 2 ≤ (Real.exp (1 - p 0)) ^ 2 := by
          have h0_le : 0 ≤ Real.exp (-q 0) - q 1 := sub_nonneg.mpr hqD.2.le
          have hle : Real.exp (-q 0) - q 1 ≤ Real.exp (1 - p 0) := by linarith [hqD.1]
          exact (sq_le_sq₀ h0_le (Real.exp_pos _).le).mpr hle
        rw [aimingCounterexampleFun_def]
        split_ifs
        have hexpA_le : Real.exp (aimingA (q 0)) ≤
            Real.exp (1000 * Real.exp (2 * Real.exp (1 - p 0))) :=
          Real.exp_le_exp.mpr hA_le
        dsimp [aimingA] at hexpA_le
        calc
          Real.exp (-1000 * Real.exp (2 * q 0) + 1000 * Real.exp (2 * Real.exp (-q 0))) *
              q 1 ^ 6 * (Real.exp (-q 0) - q 1) ^ 2
            ≤ Real.exp (1000 * Real.exp (2 * Real.exp (1 - p 0))) *
                ‖q - p‖ ^ 2 * (Real.exp (1 - p 0)) ^ 2 := by
              refine mul_le_mul (mul_le_mul hexpA_le hpow6 (by positivity) (by positivity))
                hdiff_sq (by positivity) (by positivity)
          _ = M * ‖q - p‖ ^ 2 := by
              dsimp [M]
              ring
      · rw [aimingCounterexampleFun_def]
        split_ifs
        positivity
    have hf := hasFDerivAt_zero_of_quad_bound hfp hbound
    exact ⟨hf.differentiableAt, fun h1 _ _ ↦ by linarith⟩
  · have hfp : aimingCounterexampleFun p = 0 :=
      (aimingCounterexampleFun_eq_zero_iff p).mpr (Or.inr hpExp.ge)
    let K : ℝ := Real.exp (1 - p 0) + 1
    let M : ℝ := Real.exp (1000 * Real.exp (2 * Real.exp (1 - p 0))) *
      (Real.exp (1 - p 0)) ^ 6 * K ^ 2
    have hbound : ∀ᶠ q in 𝓝 p, 0 ≤ aimingCounterexampleFun q ∧
        aimingCounterexampleFun q ≤ M * ‖q - p‖ ^ 2 := by
      filter_upwards [Metric.ball_mem_nhds p zero_lt_one] with q hq
      rw [Metric.mem_ball, dist_eq_norm] at hq
      refine ⟨aimingCounterexampleFun_nonneg q, ?_⟩
      by_cases hqD : 0 < q 1 ∧ q 1 < Real.exp (-q 0)
      · have hq0_ge : p 0 - 1 ≤ q 0 := by
          have := (abs_le.mp ((coord_sub_abs_le_norm p q 0).trans hq.le)).1
          linarith
        have hnegq : -q 0 ≤ 1 - p 0 := by linarith
        have hnegp : -p 0 ≤ 1 - p 0 := by linarith
        have hexp_negq : Real.exp (-q 0) ≤ Real.exp (1 - p 0) := Real.exp_le_exp.mpr hnegq
        have hexpA_le : Real.exp (aimingA (q 0)) ≤
            Real.exp (1000 * Real.exp (2 * Real.exp (1 - p 0))) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : -1000 * Real.exp (2 * q 0) ≤ 0 := by nlinarith [Real.exp_pos (2 * q 0)]
          have h2 : Real.exp (2 * Real.exp (-q 0)) ≤ Real.exp (2 * Real.exp (1 - p 0)) :=
            Real.exp_le_exp.mpr (by linarith)
          dsimp [aimingA]
          linarith
        have hpow6_le : q 1 ^ 6 ≤ (Real.exp (1 - p 0)) ^ 6 := by
          have hq1_le : q 1 ≤ Real.exp (1 - p 0) := hqD.2.le.trans hexp_negq
          exact pow_le_pow_left₀ hqD.1.le hq1_le 6
        have hexp_lip :
            |Real.exp (-q 0) - Real.exp (-p 0)| ≤ Real.exp (1 - p 0) * |q 0 - p 0| := by
          have h := abs_exp_sub_exp_le hnegq hnegp
          rwa [show (-q 0) - (-p 0) = -(q 0 - p 0) by ring, abs_neg] at h
        have hdiff_le : Real.exp (-q 0) - q 1 ≤ K * ‖q - p‖ := by
          have hsplit : Real.exp (-q 0) - q 1 =
              (Real.exp (-q 0) - Real.exp (-p 0)) + (p 1 - q 1) := by
            rw [hpExp]
            ring
          calc
            Real.exp (-q 0) - q 1 ≤ |Real.exp (-q 0) - Real.exp (-p 0)| + |p 1 - q 1| := by
              rw [hsplit]
              exact (le_abs_self _).trans (abs_add_le _ _)
            _ ≤ Real.exp (1 - p 0) * |q 0 - p 0| + |q 1 - p 1| := by
              rw [abs_sub_comm (p 1) (q 1)]
              exact add_le_add hexp_lip le_rfl
            _ ≤ Real.exp (1 - p 0) * ‖q - p‖ + ‖q - p‖ := by
              refine add_le_add (mul_le_mul_of_nonneg_left (coord_sub_abs_le_norm p q 0)
                (Real.exp_pos _).le) (coord_sub_abs_le_norm p q 1)
            _ = K * ‖q - p‖ := by
              dsimp [K]
              ring
        have hdiff_sq : (Real.exp (-q 0) - q 1) ^ 2 ≤ K ^ 2 * ‖q - p‖ ^ 2 := by
          have h0 : 0 ≤ Real.exp (-q 0) - q 1 := sub_nonneg.mpr hqD.2.le
          have hsq := (sq_le_sq₀ h0 (by positivity)).mpr hdiff_le
          rwa [mul_pow] at hsq
        rw [aimingCounterexampleFun_def]
        split_ifs
        dsimp [aimingA] at hexpA_le
        calc
          Real.exp (-1000 * Real.exp (2 * q 0) + 1000 * Real.exp (2 * Real.exp (-q 0))) *
              q 1 ^ 6 * (Real.exp (-q 0) - q 1) ^ 2
            ≤ Real.exp (1000 * Real.exp (2 * Real.exp (1 - p 0))) *
                (Real.exp (1 - p 0)) ^ 6 * (K ^ 2 * ‖q - p‖ ^ 2) := by
              refine mul_le_mul (mul_le_mul hexpA_le hpow6_le (by positivity) (by positivity))
                hdiff_sq (by positivity) (by positivity)
          _ = M * ‖q - p‖ ^ 2 := by
              dsimp [M]
              ring
      · rw [aimingCounterexampleFun_def]
        split_ifs
        positivity
    have hf := hasFDerivAt_zero_of_quad_bound hfp hbound
    exact ⟨hf.differentiableAt, fun _ h2 _ ↦ by linarith⟩

/-- `aimingCounterexampleFun` is differentiable everywhere on `EuclideanSpace ℝ (Fin 2)`. -/
theorem aimingCounterexampleFun_differentiable : Differentiable ℝ aimingCounterexampleFun :=
  fun p ↦ (differentiableAt_and_fderiv_counterexample p).1

private lemma aiming_counterexample_branch1 {p pBar : EuclideanSpace ℝ (Fin 2)}
    (hp0 : 0 < p 1) (hp1 : p 1 < Real.exp (-p 0))
    (hpBar_near : pBar ∈ VariationalAnalysis.nearestPts
      (globalMinimizers (fun z ↦ (aimingCounterexampleFun z : EReal))) p)
    (hyBar_le : pBar 1 ≤ 0) :
    aimingCounterexampleFun p ≤ ⟪gradient aimingCounterexampleFun p, p - pBar⟫ := by
  have hx0_mem : pt2 (p 0) 0 ∈
      globalMinimizers (fun z ↦ (aimingCounterexampleFun z : EReal)) := by
    rw [aimingCounterexampleFun_globalMinimizers]
    exact Or.inl (by simp [pt2_one])
  have hxExp_mem : pt2 (p 0) (Real.exp (-p 0)) ∈
      globalMinimizers (fun z ↦ (aimingCounterexampleFun z : EReal)) := by
    rw [aimingCounterexampleFun_globalMinimizers]
    exact Or.inr (by simp [pt2_zero, pt2_one])
  have hle1 : ‖p - pBar‖ ^ 2 ≤ ‖p - pt2 (p 0) 0‖ ^ 2 :=
    (mem_nearestPts_iff_norm_sub_sq_le.mp hpBar_near).2 _ hx0_mem
  rw [norm_sq_fin2, norm_sq_fin2] at hle1
  simp only [PiLp.sub_apply, pt2_zero, pt2_one, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero, zero_add] at hle1
  have hy_pos : 0 < p 1 - pBar 1 := by linarith
  have hy_sq : p 1 ^ 2 ≤ (p 1 - pBar 1) ^ 2 :=
    (sq_le_sq₀ hp0.le hy_pos.le).mpr (by linarith)
  have hxBar_eq : pBar 0 = p 0 := by
    have hsq0 : (p 0 - pBar 0) ^ 2 = 0 := by nlinarith [sq_nonneg (p 0 - pBar 0)]
    linarith [eq_zero_of_pow_eq_zero hsq0]
  have hyBar_eq : pBar 1 = 0 := by
    have hsq1 : (p 1 - pBar 1) ^ 2 = p 1 ^ 2 := by nlinarith [sq_nonneg (p 0 - pBar 0)]
    have hsum : (p 1 - pBar 1 - p 1) * (p 1 - pBar 1 + p 1) = 0 := by linarith
    rcases mul_eq_zero.mp hsum with h | h <;> linarith
  have hle2 : ‖p - pt2 (p 0) 0‖ ^ 2 ≤ ‖p - pt2 (p 0) (Real.exp (-p 0))‖ ^ 2 := by
    have h := (mem_nearestPts_iff_norm_sub_sq_le.mp hpBar_near).2 _ hxExp_mem
    rw [norm_sq_fin2] at h ⊢
    simp only [PiLp.sub_apply, pt2_zero, pt2_one, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, zero_add] at h ⊢
    simpa [hxBar_eq, hyBar_eq] using h
  rw [norm_sq_fin2, norm_sq_fin2] at hle2
  simp only [PiLp.sub_apply, pt2_zero, pt2_one, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero, zero_add] at hle2
  have h2y : 2 * p 1 ≤ Real.exp (-p 0) := by
    have hdiff_pos : 0 < Real.exp (-p 0) - p 1 := sub_pos.mpr hp1
    nlinarith
  have hf_eq := (differentiableAt_and_fderiv_counterexample p).2 hp0 hp1 (p - pBar)
  rw [inner_gradient_left, hf_eq]
  simp only [PiLp.sub_apply, hxBar_eq, hyBar_eq, sub_self, sub_zero, mul_zero, zero_add]
  have hfp_pos : 0 < aimingCounterexampleFun p := aimingCounterexampleFun_pos_of_mem hp0 hp1
  have hfp_eq : aimingCounterexampleFun p =
      Real.exp (aimingA (p 0)) * p 1 ^ 6 * (Real.exp (-p 0) - p 1) ^ 2 := by
    rw [aimingCounterexampleFun_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hp0, hp1⟩ h]
    dsimp [aimingA]
  have hden : 0 < Real.exp (-p 0) - p 1 := sub_pos.mpr hp1
  have hident :
      Real.exp (aimingA (p 0)) * (6 * p 1 ^ 5) * (Real.exp (-p 0) - p 1) ^ 2 * p 1 +
        Real.exp (aimingA (p 0)) * p 1 ^ 6 * (2 * (Real.exp (-p 0) - p 1) * (0 - p 1)) =
        aimingCounterexampleFun p * (6 - 2 * p 1 / (Real.exp (-p 0) - p 1)) := by
    rw [hfp_eq]
    field_simp [hden.ne']
    ring
  rw [hident]
  have hquot : 2 * p 1 / (Real.exp (-p 0) - p 1) ≤ 2 := by
    rw [div_le_iff₀ hden]
    linarith
  exact le_trans (by linarith [hfp_pos])
    (mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ 6 - 2 * p 1 / (Real.exp (-p 0) - p 1))
      hfp_pos.le)

private lemma aiming_counterexample_branch2 {p pBar : EuclideanSpace ℝ (Fin 2)}
    (hp0 : 0 < p 1) (hp1 : p 1 < Real.exp (-p 0))
    (hpBar_near : pBar ∈ VariationalAnalysis.nearestPts
      (globalMinimizers (fun z ↦ (aimingCounterexampleFun z : EReal))) p)
    (hyBar_ge : Real.exp (-pBar 0) ≤ pBar 1) :
    aimingCounterexampleFun p ≤ ⟪gradient aimingCounterexampleFun p, p - pBar⟫ := by
  have hcurve_mem : ∀ u : ℝ, pt2 u (Real.exp (-u)) ∈
      globalMinimizers (fun z ↦ (aimingCounterexampleFun z : EReal)) := by
    intro u
    rw [aimingCounterexampleFun_globalMinimizers]
    exact Or.inr (by simp [pt2_zero, pt2_one])
  have hx0_mem : pt2 (p 0) 0 ∈
      globalMinimizers (fun z ↦ (aimingCounterexampleFun z : EReal)) := by
    rw [aimingCounterexampleFun_globalMinimizers]
    exact Or.inl (by simp [pt2_one])
  have hyBar_ge_y : p 1 ≤ pBar 1 := by
    by_contra hlt
    rw [not_le] at hlt
    have hmem : pt2 (pBar 0) (p 1) ∈
        globalMinimizers (fun z ↦ (aimingCounterexampleFun z : EReal)) := by
      rw [aimingCounterexampleFun_globalMinimizers]
      exact Or.inr (by simp [pt2_zero, pt2_one]; linarith)
    have hle := (mem_nearestPts_iff_norm_sub_sq_le.mp hpBar_near).2 _ hmem
    rw [norm_sq_fin2, norm_sq_fin2] at hle
    simp only [PiLp.sub_apply, pt2_zero, pt2_one, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero] at hle
    have hpos_sq : 0 < (p 1 - pBar 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hlt)
    linarith
  let φ : ℝ → ℝ := fun u ↦ (u - p 0) ^ 2 + (Real.exp (-u) - p 1) ^ 2
  have hφ_deriv : ∀ u : ℝ,
      HasDerivAt φ (2 * (u - p 0) - 2 * Real.exp (-u) * (Real.exp (-u) - p 1)) u := by
    intro u
    have h1 := ((hasDerivAt_id u).sub_const (p 0)).pow 2
    have h2 := ((hasDerivAt_id u).neg.exp.sub_const (p 1)).pow 2
    exact (h1.fun_add h2).congr_deriv (by simp; ring)
  have hφ_ge : ∀ u : ℝ, ‖p - pBar‖ ^ 2 ≤ φ u := by
    intro u
    have hle := (mem_nearestPts_iff_norm_sub_sq_le.mp hpBar_near).2 _ (hcurve_mem u)
    rw [norm_sq_fin2] at hle ⊢
    rw [norm_sq_fin2] at hle
    simp only [PiLp.sub_apply, pt2_zero, pt2_one] at hle ⊢
    have hrev : φ u = (p 0 - u) ^ 2 + (p 1 - Real.exp (-u)) ^ 2 := by
      dsimp [φ]
      ring
    linarith
  have hy_lt_exp : p 1 < Real.exp (-pBar 0) := by
    by_contra hle
    rw [not_lt] at hle
    let u₀ : ℝ := -Real.log (p 1)
    have hu₀_exp : Real.exp (-u₀) = p 1 := by
      simp [u₀, Real.exp_log hp0]
    have hx_lt_u₀ : p 0 < u₀ := by
      have h_exp : Real.exp (-u₀) < Real.exp (-p 0) := hu₀_exp.symm ▸ hp1
      linarith [Real.exp_lt_exp.mp h_exp]
    have hu₀_le_xBar : u₀ ≤ pBar 0 := by
      have h_exp : Real.exp (-pBar 0) ≤ Real.exp (-u₀) := hu₀_exp.symm ▸ hle
      linarith [Real.exp_le_exp.mp h_exp]
    have hφu₀ : φ u₀ ≤ ‖p - pBar‖ ^ 2 := by
      have hu₀_eq : φ u₀ = (u₀ - p 0) ^ 2 := by
        dsimp [φ]
        rw [hu₀_exp, sub_self, zero_pow two_ne_zero, add_zero]
      rw [hu₀_eq, norm_sq_fin2]
      simp only [PiLp.sub_apply]
      have hsq : (u₀ - p 0) ^ 2 ≤ (p 0 - pBar 0) ^ 2 := by
        rw [show (p 0 - pBar 0) ^ 2 = (pBar 0 - p 0) ^ 2 by ring]
        exact (sq_le_sq₀ (sub_nonneg.mpr hx_lt_u₀.le) (by linarith)).mpr (by linarith)
      linarith [sq_nonneg (p 1 - pBar 1)]
    have hslope := (hφ_deriv u₀).tendsto_slope_zero
    have hpos_deriv : 0 < 2 * (u₀ - p 0) - 2 * Real.exp (-u₀) * (Real.exp (-u₀) - p 1) := by
      rw [hu₀_exp]
      linarith
    have hev : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), t < 0 ∧
        0 < t⁻¹ * (φ (u₀ + t) - φ u₀) := by
      have h1 : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), t < 0 := eventually_nhdsWithin_of_forall fun _ ht ↦ ht
      have h2 : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), 0 < t⁻¹ * (φ (u₀ + t) - φ u₀) := by
        have hsub : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
          nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht
        have h3 := (hslope.mono_left hsub).eventually (lt_mem_nhds hpos_deriv)
        simpa [smul_eq_mul] using h3
      exact h1.and h2
    obtain ⟨t, ht_neg, ht_pos⟩ := hev.exists
    have hφ_lt : φ (u₀ + t) < φ u₀ := by
      have ht_inv_neg : t⁻¹ < 0 := inv_lt_zero.mpr ht_neg
      nlinarith
    linarith [hφ_ge (u₀ + t)]
  have hyBar_eq : pBar 1 = Real.exp (-pBar 0) := by
    refine le_antisymm ?_ hyBar_ge
    by_contra hgt
    rw [not_le] at hgt
    have hle := (mem_nearestPts_iff_norm_sub_sq_le.mp hpBar_near).2 _ (hcurve_mem (pBar 0))
    rw [norm_sq_fin2, norm_sq_fin2] at hle
    simp only [PiLp.sub_apply, pt2_zero, pt2_one] at hle
    have h1 : 0 ≤ Real.exp (-pBar 0) - p 1 := sub_nonneg.mpr hy_lt_exp.le
    have h2 : Real.exp (-pBar 0) - p 1 < pBar 1 - p 1 := by linarith
    have hsq : (p 1 - Real.exp (-pBar 0)) ^ 2 < (p 1 - pBar 1) ^ 2 := by nlinarith
    linarith
  have hφ_min : IsMinOn φ Set.univ (pBar 0) := by
    intro u _
    have h0 : φ (pBar 0) = ‖p - pBar‖ ^ 2 := by
      rw [norm_sq_fin2]
      simp only [PiLp.sub_apply, hyBar_eq]
      dsimp [φ]
      ring
    rw [h0]
    exact hφ_ge u
  have hderiv_zero :
      2 * (pBar 0 - p 0) - 2 * Real.exp (-pBar 0) * (Real.exp (-pBar 0) - p 1) = 0 :=
    (hφ_min.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero (hφ_deriv (pBar 0))
  have hxBar_diff : pBar 0 - p 0 = Real.exp (-pBar 0) * (Real.exp (-pBar 0) - p 1) := by linarith
  have hx_lt_xBar : p 0 < pBar 0 := by
    have hpos : 0 < Real.exp (-pBar 0) * (Real.exp (-pBar 0) - p 1) :=
      mul_pos (Real.exp_pos _) (sub_pos.mpr hy_lt_exp)
    linarith
  have hle_origin : ‖p - pBar‖ ^ 2 ≤ ‖p - pt2 (p 0) 0‖ ^ 2 :=
    (mem_nearestPts_iff_norm_sub_sq_le.mp hpBar_near).2 _ hx0_mem
  rw [norm_sq_fin2, norm_sq_fin2] at hle_origin
  simp only [PiLp.sub_apply, pt2_zero, pt2_one, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero, zero_add] at hle_origin
  have hsq_x : (pBar 0 - p 0) ^ 2 ≤ p 1 ^ 2 := by
    have h1 : (p 0 - pBar 0) ^ 2 ≤ p 1 ^ 2 := by linarith [sq_nonneg (p 1 - pBar 1)]
    linarith [show (pBar 0 - p 0) ^ 2 = (p 0 - pBar 0) ^ 2 by ring]
  have hxBar_sub_le : pBar 0 - p 0 ≤ p 1 := by nlinarith
  have hxBar_lt_sum : pBar 0 < p 0 + Real.exp (-p 0) := by linarith
  have hsq_s : (Real.exp (-pBar 0) - p 1) ^ 2 ≤ p 1 ^ 2 := by
    have h1 : (p 1 - pBar 1) ^ 2 ≤ p 1 ^ 2 := by linarith [sq_nonneg (p 0 - pBar 0)]
    rw [hyBar_eq] at h1
    linarith [show (Real.exp (-pBar 0) - p 1) ^ 2 = (p 1 - Real.exp (-pBar 0)) ^ 2 by ring]
  have hs_le_y : Real.exp (-pBar 0) - p 1 ≤ p 1 := by nlinarith [sub_pos.mpr hy_lt_exp]
  have hy_ge_half : Real.exp (-pBar 0) ≤ 2 * p 1 := by linarith
  have hA_bound : 6 / p 1 ≤ Real.exp (-pBar 0) * (-aimingADeriv (p 0)) := by
    rw [div_le_iff₀ hp0]
    have hexp2 :
        Real.exp (-2 * pBar 0) ≥ Real.exp (-2 * p 0) * Real.exp (-2 * Real.exp (-p 0)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hprod_lb : Real.exp (-2 * p 0) * Real.exp (-2 * Real.exp (-p 0)) ≤
        2 * p 1 * Real.exp (-pBar 0) := by
      have h1 : Real.exp (-pBar 0) * Real.exp (-pBar 0) = Real.exp (-2 * pBar 0) := by
        rw [← Real.exp_add]
        ring_nf
      have hsq_le : Real.exp (-2 * pBar 0) ≤ 2 * p 1 * Real.exp (-pBar 0) := by
        rw [← h1]
        exact mul_le_mul_of_nonneg_right hy_ge_half (Real.exp_pos (-pBar 0)).le
      exact hexp2.trans hsq_le
    have hnegA : -aimingADeriv (p 0) =
        2000 * Real.exp (2 * p 0) + 2000 * Real.exp (-p 0) * Real.exp (2 * Real.exp (-p 0)) := by
      dsimp [aimingADeriv]
      ring
    have hmain : 12 ≤ 2 * p 1 * Real.exp (-pBar 0) * (-aimingADeriv (p 0)) := by
      rw [hnegA]
      rcases le_or_gt 0 (p 0) with hx_nonneg | hx_neg
      · have hexp_neg_le : Real.exp (-p 0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hexp_e2 : Real.exp (-2 : ℝ) ≤ Real.exp (-2 * Real.exp (-p 0)) :=
          Real.exp_le_exp.mpr (by linarith)
        have h9 : Real.exp (2 : ℝ) < 9 := by
          have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
          have h2 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]
            norm_num
          rw [h2]
          nlinarith [Real.exp_pos 1]
        have he_inv : (1 : ℝ) / 9 < Real.exp (-2 : ℝ) := by
          rw [Real.exp_neg, ← one_div]
          exact one_div_lt_one_div_of_lt (Real.exp_pos 2) h9
        have hterm : 12 ≤ Real.exp (-2 * p 0) * Real.exp (-2 * Real.exp (-p 0)) *
            (2000 * Real.exp (2 * p 0)) := by
          have hcancel : Real.exp (-2 * p 0) * Real.exp (2 * p 0) = 1 := by
            rw [← Real.exp_add]
            simp
          calc
            (12 : ℝ) ≤ 2000 * ((1 : ℝ) / 9) := by norm_num
            _ ≤ 2000 * Real.exp (-2 * Real.exp (-p 0)) := by linarith
            _ = (Real.exp (-2 * p 0) * Real.exp (2 * p 0)) *
                (2000 * Real.exp (-2 * Real.exp (-p 0))) := by rw [hcancel, one_mul]
            _ = Real.exp (-2 * p 0) * Real.exp (-2 * Real.exp (-p 0)) *
                (2000 * Real.exp (2 * p 0)) := by ring
        have h1 : 12 ≤ 2 * p 1 * Real.exp (-pBar 0) * (2000 * Real.exp (2 * p 0)) :=
          hterm.trans (mul_le_mul_of_nonneg_right hprod_lb (by positivity))
        have h2 : 2 * p 1 * Real.exp (-pBar 0) * (2000 * Real.exp (2 * p 0)) ≤
            2 * p 1 * Real.exp (-pBar 0) *
              (2000 * Real.exp (2 * p 0) +
                2000 * Real.exp (-p 0) * Real.exp (2 * Real.exp (-p 0))) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
        exact h1.trans h2
      · have hcancel1 : Real.exp (-2 * Real.exp (-p 0)) * Real.exp (2 * Real.exp (-p 0)) = 1 := by
          rw [← Real.exp_add]
          simp
        have hexp_gt1 : 1 ≤ Real.exp (-3 * p 0) := Real.one_le_exp (by linarith)
        have hterm : 2000 ≤ Real.exp (-2 * p 0) * Real.exp (-2 * Real.exp (-p 0)) *
            (2000 * Real.exp (-p 0) * Real.exp (2 * Real.exp (-p 0))) := by
          have hprod : Real.exp (-2 * p 0) * Real.exp (-p 0) = Real.exp (-3 * p 0) := by
            rw [← Real.exp_add]
            ring_nf
          calc
            (2000 : ℝ) ≤ 2000 * Real.exp (-3 * p 0) := by linarith
            _ = 2000 * (Real.exp (-2 * p 0) * Real.exp (-p 0)) *
                (Real.exp (-2 * Real.exp (-p 0)) * Real.exp (2 * Real.exp (-p 0))) := by
              rw [hprod, hcancel1, mul_one]
            _ = Real.exp (-2 * p 0) * Real.exp (-2 * Real.exp (-p 0)) *
                (2000 * Real.exp (-p 0) * Real.exp (2 * Real.exp (-p 0))) := by ring
        have h1 : 2000 ≤ 2 * p 1 * Real.exp (-pBar 0) *
            (2000 * Real.exp (-p 0) * Real.exp (2 * Real.exp (-p 0))) :=
          hterm.trans (mul_le_mul_of_nonneg_right hprod_lb (by positivity))
        have h2 : 2 * p 1 * Real.exp (-pBar 0) *
            (2000 * Real.exp (-p 0) * Real.exp (2 * Real.exp (-p 0))) ≤
            2 * p 1 * Real.exp (-pBar 0) *
              (2000 * Real.exp (2 * p 0) +
                2000 * Real.exp (-p 0) * Real.exp (2 * Real.exp (-p 0))) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
        linarith
    linarith
  let s : ℝ := Real.exp (-pBar 0) - p 1
  have hs_pos : 0 < s := sub_pos.mpr hy_lt_exp
  have hs_bound : Real.exp (-p 0) - p 1 ≤ s * (1 + Real.exp (-p 0) * Real.exp (-pBar 0)) := by
    have hadd1 := Real.add_one_le_exp (-(pBar 0 - p 0))
    have hexp_neg : Real.exp (-p 0) * Real.exp (-(pBar 0 - p 0)) = Real.exp (-pBar 0) := by
      rw [← Real.exp_add]
      ring_nf
    have hmul : Real.exp (-p 0) * (-(pBar 0 - p 0) + 1) ≤ Real.exp (-pBar 0) := by
      rw [← hexp_neg]
      exact mul_le_mul_of_nonneg_left hadd1 (Real.exp_pos _).le
    have hexp_diff : Real.exp (-p 0) - Real.exp (-pBar 0) ≤
        (pBar 0 - p 0) * Real.exp (-p 0) := by linarith
    have hx_sub_eq : pBar 0 - p 0 = Real.exp (-pBar 0) * s := hxBar_diff
    rw [hx_sub_eq] at hexp_diff
    linarith
  have hf_eq := (differentiableAt_and_fderiv_counterexample p).2 hp0 hp1 (p - pBar)
  rw [inner_gradient_left, hf_eq]
  have hw0 : (p - pBar) 0 = -s * Real.exp (-pBar 0) := by
    simp only [PiLp.sub_apply]
    dsimp [s]
    linarith
  have hw1 : (p - pBar) 1 = -s := by
    simp only [PiLp.sub_apply, hyBar_eq]
    dsimp [s]
    ring
  rw [hw0, hw1]
  have hfp_eq : aimingCounterexampleFun p =
      Real.exp (aimingA (p 0)) * p 1 ^ 6 * (Real.exp (-p 0) - p 1) ^ 2 := by
    rw [aimingCounterexampleFun_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hp0, hp1⟩ h]
    dsimp [aimingA]
  have hfp_pos : 0 < aimingCounterexampleFun p := aimingCounterexampleFun_pos_of_mem hp0 hp1
  have hden : 0 < Real.exp (-p 0) - p 1 := sub_pos.mpr hp1
  have hident :
      aimingCounterexampleFun p * aimingADeriv (p 0) * (-s * Real.exp (-pBar 0)) +
        Real.exp (aimingA (p 0)) * (6 * p 1 ^ 5) * (Real.exp (-p 0) - p 1) ^ 2 * (-s) +
        Real.exp (aimingA (p 0)) * p 1 ^ 6 *
          (2 * (Real.exp (-p 0) - p 1) * (-Real.exp (-p 0) * (-s * Real.exp (-pBar 0)) - -s)) =
        aimingCounterexampleFun p *
          (s * (Real.exp (-pBar 0) * (-aimingADeriv (p 0)) - 6 / p 1) +
            2 * s * (1 + Real.exp (-p 0) * Real.exp (-pBar 0)) / (Real.exp (-p 0) - p 1)) := by
    rw [hfp_eq]
    field_simp [hp0.ne', hden.ne']
    ring
  rw [hident]
  have hfirst : 0 ≤ s * (Real.exp (-pBar 0) * (-aimingADeriv (p 0)) - 6 / p 1) :=
    mul_nonneg hs_pos.le (sub_nonneg.mpr hA_bound)
  have hsecond :
      2 ≤ 2 * s * (1 + Real.exp (-p 0) * Real.exp (-pBar 0)) / (Real.exp (-p 0) - p 1) := by
    rw [le_div_iff₀ hden]
    linarith
  have hcoeff : (1 : ℝ) ≤
      s * (Real.exp (-pBar 0) * (-aimingADeriv (p 0)) - 6 / p 1) +
        2 * s * (1 + Real.exp (-p 0) * Real.exp (-pBar 0)) / (Real.exp (-p 0) - p 1) := by
    linarith
  simpa using mul_le_mul_of_nonneg_left hcoeff hfp_pos.le

/-- `aimingCounterexampleFun` satisfies `IsAimingWith 1`. -/
theorem aimingCounterexampleFun_isAimingWith : IsAimingWith 1 aimingCounterexampleFun := by
  rw [isAimingWith_iff]
  refine ⟨zero_lt_one, ⟨pt2 0 0, ?_⟩, aimingCounterexampleFun_nonneg, fun p ↦ ?_⟩
  · exact (aimingCounterexampleFun_eq_zero_iff (pt2 0 0)).mpr (Or.inl (by simp [pt2_one]))
  · let S := globalMinimizers (fun z ↦ (aimingCounterexampleFun z : EReal))
    by_cases hpD : 0 < p 1 ∧ p 1 < Real.exp (-p 0)
    · have hS_eq : S = {v : EuclideanSpace ℝ (Fin 2) | v 1 ≤ 0 ∨ Real.exp (-v 0) ≤ v 1} :=
        aimingCounterexampleFun_globalMinimizers
      have hS_ne : S.Nonempty := ⟨pt2 0 0, by rw [hS_eq]; exact Or.inl (by simp [pt2_one])⟩
      have h0_cont : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) :=
        (ContinuousLinearMap.continuous
          (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))).congr
            fun v ↦ by simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]
      have h1_cont : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) :=
        (ContinuousLinearMap.continuous
          (innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).congr
            fun v ↦ by simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]
      have hS_closed : IsClosed S := by
        rw [hS_eq]
        exact (isClosed_le h1_cont continuous_const).union
          (isClosed_le (Real.continuous_exp.comp h0_cont.neg) h1_cont)
      obtain ⟨pBar, hpBar_near⟩ :=
        VariationalAnalysis.nonempty_nearestPts_of_isClosed hS_ne hS_closed p
      have hpBar_S : pBar ∈ S := VariationalAnalysis.nearestPts_subset S p hpBar_near
      rw [hS_eq, mem_ofPred_eq] at hpBar_S
      refine ⟨pBar, hpBar_near, ?_⟩
      rw [one_mul]
      rcases hpBar_S with hyBar_le | hyBar_ge
      · exact aiming_counterexample_branch1 hpD.1 hpD.2 hpBar_near hyBar_le
      · exact aiming_counterexample_branch2 hpD.1 hpD.2 hpBar_near hyBar_ge
    · have hpS : p ∈ S := by
        change p ∈ globalMinimizers (fun z ↦ (aimingCounterexampleFun z : EReal))
        rw [aimingCounterexampleFun_globalMinimizers, mem_ofPred_eq]
        rw [not_and_or, not_lt, not_lt] at hpD
        exact hpD
      refine ⟨p, VariationalAnalysis.self_mem_nearestPts hpS, ?_⟩
      have hfp0 : aimingCounterexampleFun p = 0 := by
        rw [aimingCounterexampleFun_def]
        split_ifs
        rfl
      simp [hfp0]

/-- The global minimizer set of `aimingCounterexampleFun` is disconnected. -/
theorem aimingCounterexampleFun_not_isConnected :
    ¬ IsConnected (globalMinimizers (fun z ↦ (aimingCounterexampleFun z : EReal))) := by
  intro hconn
  have hpre := hconn.isPreconnected
  rw [aimingCounterexampleFun_globalMinimizers, isPreconnected_iff_subset_of_disjoint] at hpre
  have h0_cont : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) :=
    (ContinuousLinearMap.continuous
      (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))).congr
        fun v ↦ by simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have h1_cont : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) :=
    (ContinuousLinearMap.continuous
      (innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).congr
        fun v ↦ by simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]
  let U₁ : Set (EuclideanSpace ℝ (Fin 2)) := {v | v 1 < Real.exp (-v 0) / 2}
  let U₂ : Set (EuclideanSpace ℝ (Fin 2)) := {v | Real.exp (-v 0) / 2 < v 1}
  have hU₁ : IsOpen U₁ :=
    isOpen_lt h1_cont ((Real.continuous_exp.comp h0_cont.neg).div_const 2)
  have hU₂ : IsOpen U₂ :=
    isOpen_lt ((Real.continuous_exp.comp h0_cont.neg).div_const 2) h1_cont
  have hsub : {v : EuclideanSpace ℝ (Fin 2) | v 1 ≤ 0 ∨ Real.exp (-v 0) ≤ v 1} ⊆ U₁ ∪ U₂ := by
    rintro v (hv | hv)
    · left
      dsimp [U₁]
      linarith [Real.exp_pos (-v 0)]
    · right
      dsimp [U₂]
      linarith [Real.exp_pos (-v 0)]
  have hdisj :
      {v : EuclideanSpace ℝ (Fin 2) | v 1 ≤ 0 ∨ Real.exp (-v 0) ≤ v 1} ∩ (U₁ ∩ U₂) = ∅ := by
    ext v
    simp only [U₁, U₂, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨_, h1, h2⟩
    linarith
  rcases hpre U₁ U₂ hU₁ hU₂ hsub hdisj with h1 | h2
  · have hmem : pt2 0 1 ∈ {v : EuclideanSpace ℝ (Fin 2) | v 1 ≤ 0 ∨ Real.exp (-v 0) ≤ v 1} :=
      Or.inr (by simp [pt2_zero, pt2_one])
    have hnot : pt2 0 1 ∈ U₁ := h1 hmem
    dsimp [U₁] at hnot
    simp only [pt2_zero, pt2_one, neg_zero, Real.exp_zero] at hnot
    norm_num at hnot
  · have hmem : pt2 0 0 ∈ {v : EuclideanSpace ℝ (Fin 2) | v 1 ≤ 0 ∨ Real.exp (-v 0) ≤ v 1} :=
      Or.inl (by simp [pt2_one])
    have hnot : pt2 0 0 ∈ U₂ := h2 hmem
    dsimp [U₂] at hnot
    simp only [pt2_zero, pt2_one, neg_zero, Real.exp_zero] at hnot
    norm_num at hnot

/-- Counterexample refuting `\label{prop:aiming_connected}` without a boundedness hypothesis:
there exists a differentiable function $f : \mathbb{R}^2 \to \mathbb{R}$ satisfying all standing
hypotheses (`IsProperPotential`, `LowerSemicontinuous`, nonempty minimizer set) and `IsAiming`
whose global minimizer set is not connected. -/
theorem aiming_not_isConnected_counterexample :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      VariationalAnalysis.IsProperPotential (fun z ↦ (f z : EReal)) ∧
        LowerSemicontinuous (fun z ↦ (f z : EReal)) ∧
        (globalMinimizers (fun z ↦ (f z : EReal))).Nonempty ∧
        Differentiable ℝ f ∧
        IsAiming f ∧
        ¬ IsConnected (globalMinimizers (fun z ↦ (f z : EReal))) := by
  refine ⟨aimingCounterexampleFun, ?_, ?_, ⟨pt2 0 0, ?_⟩, aimingCounterexampleFun_differentiable,
    isAiming_iff.mpr ⟨1, aimingCounterexampleFun_isAimingWith⟩,
    aimingCounterexampleFun_not_isConnected⟩
  · exact VariationalAnalysis.isProperPotential_iff.mpr
      ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨pt2 0 0, EReal.coe_ne_top _⟩⟩
  · exact (continuous_coe_real_ereal.comp
      aimingCounterexampleFun_differentiable.continuous).lowerSemicontinuous
  · rw [aimingCounterexampleFun_globalMinimizers]
    exact Or.inl (by simp [pt2_one])

/-- Explicit refutation of `\label{prop:aiming_connected}` under all standing and local paper
hypotheses: the universal connectedness claim fails in dimension $d = 2$ (and hence for general
$d \ge 2$). -/
theorem prop_aiming_connected_false :
    ¬ (∀ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ),
      VariationalAnalysis.IsProperPotential (fun z ↦ (f z : EReal)) →
      LowerSemicontinuous (fun z ↦ (f z : EReal)) →
      (globalMinimizers (fun z ↦ (f z : EReal))).Nonempty →
      Differentiable ℝ f →
      IsAiming f →
      IsConnected (globalMinimizers (fun z ↦ (f z : EReal)))) := by
  intro h
  obtain ⟨f, hprop, hlsc, hne, hdiff, haim, hnot⟩ := aiming_not_isConnected_counterexample
  exact hnot (h 2 f hprop hlsc hne hdiff haim)

end Counterexample

end Papers.arxiv_2604_13483
