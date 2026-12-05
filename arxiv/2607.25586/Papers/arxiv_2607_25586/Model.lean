module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Wang, Leonardo Cianfanelli, Giacomo
   Como, Wenjun Mei, "A Minimal Dynamical Model for Incubation-Outbreak Transitions in Social
   Norm Diffusion", arXiv:2607.25586 (v1), https://arxiv.org/abs/2607.25586v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Analysis.ODE.BoundedLipschitzFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Regularity
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Incubation-Outbreak Social Norm Diffusion Model: Setup, Well-Posedness, and Invariant

Formalization of the minimal two-dimensional dynamical model for social norm diffusion
(`arXiv:2607.25586v1`), covering the unscaled and time-rescaled vector fields, positive invariance
and global smooth well-posedness on the physical state triangle, monotonicity of internal belief
adoption, and conservation of the first integral along trajectories.

## Main declarations

* `stateSet`, `isClosed_stateSet`, `isCompact_stateSet`, `convex_stateSet`: compact convex
  physical state domain $\{(x, y) \in \mathbb{R}^2 : 0 \le y \le x \le 1\}$.
* `unscaledField`, `normField`, `normField_eq_unscaledField`, `contDiff_normField`,
  `locallyLipschitz_normField`: unscaled and time-rescaled vector fields and regularity.
* `isGlobalForwardODESol_normField_iff_unscaled`: equivalence between global forward solutions of
  the unscaled system with parameters $(\alpha, \beta, \gamma)$ and the rescaled system with
  $(\beta / \alpha, \gamma / \alpha)$.
* `snd_eq_mul_exp_of_localSol`, `snd_nonneg_of_localSol`, `snd_pos_of_pos`,
  `one_sub_fst_eq_mul_exp_of_localSol`, `fst_le_one_of_localSol`, `fst_lt_one_of_lt`,
  `snd_le_fst_of_localSol`, `mem_stateSet_of_localForwardODESol`,
  `isForwardInvariant_stateSet`, `isForwardInvariantOn_stateSet`: integrating-factor bounds and
  positive invariance of `stateSet`.
* `sol`, `existsUnique_globalForwardODESol`, `monotoneOn_fst_of_mem_stateSet`,
  `monotoneOn_fst_of_globalSol`, `strictMonoOn_fst_of_pos`: canonical global $C^\infty$ flow,
  global forward well-posedness, and monotonicity of the internal supporter fraction.
* `invariantH`, `hasDerivAt_invariantH_snd`, `strictMono_invariantH_snd`,
  `tendsto_abs_invariantH_atTop_one`, `hasDerivAt_invariantH_comp`, `invariantH_sol_eq`:
  invariant of motion, vertical strict monotonicity, boundary blow-up at $x \to 1^-$, and
  conservation along trajectories.

## Source correspondence

* Source: `draft_R2.tex` (`arXiv:2607.25586v1`).
* Section 2 (`\label{sec:model}`, `\eqref{equ_x}`, `\eqref{equ_y}`, `\eqref{sys_dynamics}`):
  `unscaledField`, `normField`, `isGlobalForwardODESol_normField_iff_unscaled`.
* Section 3: `stateSet`,
  `mem_stateSet_of_localForwardODESol`, `isForwardInvariant_stateSet`,
  `existsUnique_globalForwardODESol`, `sol`, `monotoneOn_fst_of_mem_stateSet`.
* Section 4: `invariantH`,
  `hasDerivAt_invariantH_snd`, `strictMono_invariantH_snd`, `tendsto_abs_invariantH_atTop_one`,
  `hasDerivAt_invariantH_comp`, `invariantH_sol_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ContDiff intervalIntegral NNReal Topology

namespace Papers.arxiv_2607_25586

private lemma hasDerivAt_fst_comp {p : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (hd : HasDerivAt p v t) : HasDerivAt (fun s ↦ (p s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd

private lemma hasDerivAt_snd_comp {p : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (hd : HasDerivAt p v t) : HasDerivAt (fun s ↦ (p s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd

/-! ## 1. State Space and Vector Fields -/

section StateAndFields

/-- Physical state domain `{(x, y) : 0 ≤ y ∧ y ≤ x ∧ x ≤ 1}` of internal belief fraction `x` and
public advocacy fraction `y`. -/
def stateSet : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}

/-- Defining equality for `stateSet`. -/
theorem stateSet_def : stateSet = {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1} := rfl

@[simp, grind =]
theorem mem_stateSet_iff {p : ℝ × ℝ} : p ∈ stateSet ↔ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1 :=
  Iff.rfl

/-- The origin `(0, 0)` belongs to `stateSet`. -/
theorem zero_mem_stateSet : ((0, 0) : ℝ × ℝ) ∈ stateSet :=
  ⟨le_rfl, le_rfl, zero_le_one⟩

/-- The physical state domain `stateSet` is nonempty. -/
theorem nonempty_stateSet : stateSet.Nonempty :=
  ⟨(0, 0), zero_mem_stateSet⟩

/-- Every state in `stateSet` has product norm at most `1`. -/
theorem norm_le_one_of_mem_stateSet {p : ℝ × ℝ} (hp : p ∈ stateSet) : ‖p‖ ≤ 1 := by
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨abs_le.mpr ⟨by linarith [hp.1, hp.2.1], hp.2.2⟩,
    abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2.1, hp.2.2]⟩⟩

/-- The physical state domain `stateSet` is closed in `ℝ × ℝ`. -/
theorem isClosed_stateSet : IsClosed stateSet :=
  (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_fst).inter
      (isClosed_le continuous_fst continuous_const))

/-- The physical state domain `stateSet` is compact. -/
theorem isCompact_stateSet : IsCompact stateSet :=
  isCompact_of_isClosed_isBounded isClosed_stateSet <|
    (isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset fun _ hp ↦
      mem_closedBall_zero_iff.mpr (norm_le_one_of_mem_stateSet hp)

/-- The physical state domain `stateSet` is convex. -/
theorem convex_stateSet : Convex ℝ stateSet := by
  rintro ⟨x₁, x₂⟩ hx ⟨y₁, y₂⟩ hy a b ha hb hab
  simp only [mem_stateSet_iff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx hy ⊢
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Unscaled social norm diffusion vector field with conversion rate `α`, mobilization rate `β`,
and fatigue decay rate `γ`. -/
def unscaledField (α β γ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (α * (1 - p.1) * p.2, β * (p.1 - p.2) * p.2 - γ * p.2)

/-- Defining equality for `unscaledField`. -/
theorem unscaledField_def (α β γ : ℝ) (p : ℝ × ℝ) :
    unscaledField α β γ p = (α * (1 - p.1) * p.2, β * (p.1 - p.2) * p.2 - γ * p.2) := rfl

@[simp, grind =]
theorem unscaledField_apply (α β γ : ℝ) (p : ℝ × ℝ) :
    unscaledField α β γ p = (α * (1 - p.1) * p.2, β * (p.1 - p.2) * p.2 - γ * p.2) := rfl

/-- Time-rescaled social norm diffusion vector field with dimensionless mobilization ratio `β` and
fatigue ratio `γ`. -/
def normField (β γ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - p.1) * p.2, β * (p.1 - p.2) * p.2 - γ * p.2)

/-- Defining equality for `normField`. -/
theorem normField_def (β γ : ℝ) (p : ℝ × ℝ) :
    normField β γ p = ((1 - p.1) * p.2, β * (p.1 - p.2) * p.2 - γ * p.2) := rfl

@[simp, grind =]
theorem normField_apply (β γ : ℝ) (p : ℝ × ℝ) :
    normField β γ p = ((1 - p.1) * p.2, β * (p.1 - p.2) * p.2 - γ * p.2) := rfl

/-- The normalized vector field `normField β γ` coincides with `unscaledField 1 β γ`. -/
theorem normField_eq_unscaledField (β γ : ℝ) : normField β γ = unscaledField 1 β γ := by
  ext p <;> simp

/-- The normalized vector field `normField β γ` is real-analytic (`C^ω`) on `ℝ × ℝ`. -/
theorem contDiff_top_normField (β γ : ℝ) : ContDiff ℝ ⊤ (normField β γ) := by
  refine ContDiff.prodMk ((contDiff_const.sub contDiff_fst).mul contDiff_snd) ?_
  exact ((contDiff_const.mul (contDiff_fst.sub contDiff_snd)).mul contDiff_snd).sub
    (contDiff_const.mul contDiff_snd)

/-- The normalized vector field `normField β γ` is `C^∞` on `ℝ × ℝ`. -/
theorem contDiff_normField (β γ : ℝ) : ContDiff ℝ ∞ (normField β γ) :=
  (contDiff_top_normField β γ).of_le le_top

/-- The normalized vector field `normField β γ` is locally Lipschitz on `ℝ × ℝ`. -/
theorem locallyLipschitz_normField (β γ : ℝ) : LocallyLipschitz (normField β γ) :=
  ((contDiff_normField β γ).of_le (by simp)).locallyLipschitz

/-- Rescaling time by `τ = α * t` (`0 < α`) gives a bijection between global forward solutions in
`stateSet` of `unscaledField α β γ` and those of `normField (β / α) (γ / α)`. -/
theorem isGlobalForwardODESol_normField_iff_unscaled {α β γ : ℝ} (hα : 0 < α)
    (p₀ : ℝ × ℝ) (p : ℝ → ℝ × ℝ) :
    ODE.IsGlobalForwardODESol (normField (β / α) (γ / α)) stateSet p₀ (fun τ ↦ p (τ / α)) ↔
      ODE.IsGlobalForwardODESol (unscaledField α β γ) stateSet p₀ p := by
  refine ⟨fun h ↦ ⟨?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩,
    fun h ↦ ⟨?_, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩⟩
  · simpa using h.1
  · have hmem := h.2.1 (α * t) (mul_nonneg hα.le ht)
    simpa [mul_div_cancel_left₀ _ hα.ne'] using hmem
  · have hmaps : MapsTo (fun u : ℝ ↦ α * u) (Ici 0) (Ici 0) :=
      fun u hu ↦ mul_nonneg hα.le hu
    have hmul : HasDerivAt (fun u : ℝ ↦ α * u) α t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul α
    have hs := (h.2.2 (α * t) (mul_nonneg hα.le ht)).scomp t hmul.hasDerivWithinAt hmaps
    dsimp only at hs
    rw [mul_div_cancel_left₀ _ hα.ne'] at hs
    have hs' : HasDerivWithinAt p (α • normField (β / α) (γ / α) (p t)) (Ici 0) t :=
      hs.congr (f₁ := p) (fun u _ ↦ by simp [mul_div_cancel_left₀ _ hα.ne'])
        (by simp [mul_div_cancel_left₀ _ hα.ne'])
    refine hs'.congr_deriv ?_
    ext <;> simp <;> field_simp [hα.ne']
  · simpa using h.1
  · exact h.2.1 (τ / α) (div_nonneg hτ hα.le)
  · have hmaps : MapsTo (fun u : ℝ ↦ u / α) (Ici 0) (Ici 0) :=
      fun u hu ↦ div_nonneg hu hα.le
    have hdiv : HasDerivAt (fun u : ℝ ↦ u / α) α⁻¹ τ := by
      simpa only [one_div] using (hasDerivAt_id' τ).div_const α
    have hs := (h.2.2 (τ / α) (div_nonneg hτ hα.le)).scomp τ hdiv.hasDerivWithinAt hmaps
    refine hs.congr_deriv ?_
    ext <;> simp <;> field_simp [hα.ne']

end StateAndFields

/-! ## 2. Integrating-Factor Identities and Positive Invariance -/

section Invariance

private lemma eq_mul_exp_of_hasDerivAt_mul {a b : ℝ} (hab : a ≤ b) {f q : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hq_cont : ContinuousOn q (Icc a b))
    (hf' : ∀ t ∈ Ioo a b, HasDerivAt f (q t * f t) t) :
    ∀ t ∈ Icc a b, f t = f a * Real.exp (∫ s in a..t, q s) := by
  intro t ht
  let Q : ℝ → ℝ := fun r ↦ ∫ s in a..r, q s
  have hqInt : IntervalIntegrable q volume a b := hq_cont.intervalIntegrable_of_Icc hab
  have hQ_cont : ContinuousOn Q (Icc a t) := by
    have hu : uIcc a b = Icc a b := uIcc_of_le hab
    have hprim := intervalIntegral.continuousOn_primitive_interval' hqInt
      (by rw [hu]; exact ⟨le_rfl, hab⟩)
    exact (hu ▸ hprim).mono (Icc_subset_Icc_right ht.2)
  have hQ_deriv : ∀ r ∈ Ioo a t, HasDerivAt Q (q r) r := by
    intro r hr
    have hsub : uIcc a r ⊆ uIcc a b := uIcc_subset_uIcc_left (by
      simpa only [uIcc_of_le hab] using ⟨hr.1.le, hr.2.le.trans ht.2⟩)
    exact intervalIntegral.integral_hasDerivAt_right (hqInt.mono_set hsub)
      ((hq_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r
        ⟨hr.1, hr.2.trans_le ht.2⟩)
      ((hq_cont.mono Ioo_subset_Icc_self).continuousAt
        (isOpen_Ioo.mem_nhds ⟨hr.1, hr.2.trans_le ht.2⟩))
  let g : ℝ → ℝ := fun r ↦ f r * Real.exp (-Q r)
  have hg_cont : ContinuousOn g (Icc a t) :=
    (hf_cont.mono (Icc_subset_Icc_right ht.2)).mul
      (Real.continuous_exp.comp_continuousOn hQ_cont.neg)
  have hg_deriv : ∀ r ∈ Ioo a t, HasDerivAt g 0 r := by
    intro r hr
    convert! (hf' r ⟨hr.1, hr.2.trans_le ht.2⟩).mul (hQ_deriv r hr).neg.exp using 1
    ring
  have hle₁ : g t ≤ g a * Real.exp (∫ _ in a..t, (0 : ℝ)) :=
    TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1 hg_cont continuousOn_const
      intervalIntegrable_const hg_deriv (fun _ _ ↦ by simp)
  have hle₂ : g a * Real.exp (-(∫ _ in a..t, (0 : ℝ))) ≤ g t :=
    TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1 hg_cont continuousOn_const
      intervalIntegrable_const hg_deriv (fun _ _ ↦ by simp)
  simp only [intervalIntegral.integral_zero, neg_zero, Real.exp_zero, mul_one] at hle₁ hle₂
  have hgt : g t = g a := le_antisymm hle₁ hle₂
  have hga : g a = f a := by simp [g, Q]
  rw [hga] at hgt
  calc
    f t = g t * Real.exp (Q t) := by
      dsimp [g]
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = f a * Real.exp (Q t) := by rw [hgt]

/-- Integrating-factor identity for the public advocacy component `y` along any local forward
solution on `[0, T]`. -/
theorem snd_eq_mul_exp_of_localSol {β γ : ℝ} {p₀ : ℝ × ℝ} {T : ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsLocalForwardODESol (normField β γ) univ p₀ T p) :
    ∀ t ∈ Icc 0 T, (p t).2 = p₀.2 * Real.exp (∫ s in 0..t, (β * ((p s).1 - (p s).2) - γ)) := by
  have h0 : (p 0).2 = p₀.2 := by rw [hp.apply_zero]
  rw [← h0]
  refine eq_mul_exp_of_hasDerivAt_mul hp.nonneg hp.continuousOn.snd ?_ fun t ht ↦ ?_
  · exact ((continuousOn_const.mul (hp.continuousOn.fst.sub hp.continuousOn.snd)).sub
      continuousOn_const)
  · convert! hasDerivAt_snd_comp (hp.hasDerivAt ht) using 1
    simp only [normField_apply]
    ring

/-- If `0 ≤ p₀.2`, then `(p t).2 ≥ 0` on `[0, T]` for any local forward solution. -/
theorem snd_nonneg_of_localSol {β γ : ℝ} {p₀ : ℝ × ℝ} {T : ℝ} {p : ℝ → ℝ × ℝ}
    (hp₀ : 0 ≤ p₀.2) (hp : ODE.IsLocalForwardODESol (normField β γ) univ p₀ T p) :
    ∀ t ∈ Icc 0 T, 0 ≤ (p t).2 := fun t ht ↦ by
  rw [snd_eq_mul_exp_of_localSol hp t ht]
  exact mul_nonneg hp₀ (Real.exp_pos _).le

/-- If `0 < p₀.2`, then `0 < (p t).2` on `[0, T]` for any local forward solution. -/
theorem snd_pos_of_pos {β γ : ℝ} {p₀ : ℝ × ℝ} {T : ℝ} {p : ℝ → ℝ × ℝ}
    (hp₀ : 0 < p₀.2) (hp : ODE.IsLocalForwardODESol (normField β γ) univ p₀ T p) :
    ∀ t ∈ Icc 0 T, 0 < (p t).2 := fun t ht ↦ by
  rw [snd_eq_mul_exp_of_localSol hp t ht]
  exact mul_pos hp₀ (Real.exp_pos _)

/-- Integrating-factor identity for `1 - x(t)` along any local forward solution on `[0, T]`. -/
theorem one_sub_fst_eq_mul_exp_of_localSol {β γ : ℝ} {p₀ : ℝ × ℝ} {T : ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsLocalForwardODESol (normField β γ) univ p₀ T p) :
    ∀ t ∈ Icc 0 T, 1 - (p t).1 = (1 - p₀.1) * Real.exp (∫ s in 0..t, -(p s).2) := by
  have h0 : 1 - (p 0).1 = 1 - p₀.1 := by rw [hp.apply_zero]
  rw [← h0]
  refine eq_mul_exp_of_hasDerivAt_mul hp.nonneg (continuousOn_const.sub hp.continuousOn.fst)
    hp.continuousOn.snd.neg fun t ht ↦ ?_
  convert! (hasDerivAt_fst_comp (hp.hasDerivAt ht)).const_sub 1 using 1
  simp only [normField_apply]
  ring

/-- If `p₀.1 ≤ 1`, then `(p t).1 ≤ 1` on `[0, T]` for any local forward solution. -/
theorem fst_le_one_of_localSol {β γ : ℝ} {p₀ : ℝ × ℝ} {T : ℝ} {p : ℝ → ℝ × ℝ}
    (hp₀ : p₀.1 ≤ 1) (hp : ODE.IsLocalForwardODESol (normField β γ) univ p₀ T p) :
    ∀ t ∈ Icc 0 T, (p t).1 ≤ 1 := fun t ht ↦ by
  have h := one_sub_fst_eq_mul_exp_of_localSol hp t ht
  have hnonneg : 0 ≤ (1 - p₀.1) * Real.exp (∫ s in 0..t, -(p s).2) :=
    mul_nonneg (sub_nonneg.mpr hp₀) (Real.exp_pos _).le
  linarith

/-- If `p₀.1 < 1`, then `(p t).1 < 1` on `[0, T]` for any local forward solution. -/
theorem fst_lt_one_of_lt {β γ : ℝ} {p₀ : ℝ × ℝ} {T : ℝ} {p : ℝ → ℝ × ℝ}
    (hp₀ : p₀.1 < 1) (hp : ODE.IsLocalForwardODESol (normField β γ) univ p₀ T p) :
    ∀ t ∈ Icc 0 T, (p t).1 < 1 := fun t ht ↦ by
  have h := one_sub_fst_eq_mul_exp_of_localSol hp t ht
  have hpos : 0 < (1 - p₀.1) * Real.exp (∫ s in 0..t, -(p s).2) :=
    mul_pos (sub_pos.mpr hp₀) (Real.exp_pos _)
  linarith

/-- For `0 < γ` and `p₀ ∈ stateSet`, any local forward solution satisfies `y(t) ≤ x(t)` on
`[0, T]`. -/
theorem snd_le_fst_of_localSol {β γ : ℝ} (hγ : 0 < γ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet)
    {T : ℝ} {p : ℝ → ℝ × ℝ} (hp : ODE.IsLocalForwardODESol (normField β γ) univ p₀ T p) :
    ∀ t ∈ Icc 0 T, (p t).2 ≤ (p t).1 := by
  intro t ht
  let z : ℝ → ℝ := fun s ↦ (p s).1 - (p s).2
  let z' : ℝ → ℝ := fun s ↦ (1 - (p s).1) * (p s).2 - (β * ((p s).1 - (p s).2) * (p s).2 -
    γ * (p s).2)
  let q : ℝ → ℝ := fun s ↦ β * (p s).2
  have hz_cont : ContinuousOn z (Icc 0 t) :=
    (hp.continuousOn.fst.sub hp.continuousOn.snd).mono (Icc_subset_Icc_right ht.2)
  have hq_cont : ContinuousOn q (Icc 0 t) :=
    (continuousOn_const.mul hp.continuousOn.snd).mono (Icc_subset_Icc_right ht.2)
  have hz_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt z (z' s) s := fun s hs ↦ by
    have hd := hp.hasDerivAt ⟨hs.1, hs.2.trans_le ht.2⟩
    convert (hasDerivAt_fst_comp hd).sub (hasDerivAt_snd_comp hd) using 1
    simp [z', normField_apply]
  have hineq : ∀ s ∈ Ioo 0 t, 0 ≤ z' s + q s * z s := by
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hy : 0 ≤ (p s).2 := snd_nonneg_of_localSol hp₀.1 hp s hsT
    have hx : (p s).1 ≤ 1 := fst_le_one_of_localSol hp₀.2.2 hp s hsT
    have halg : z' s + q s * z s = (1 - (p s).1 + γ) * (p s).2 := by
      dsimp [z, z', q]; ring
    rw [halg]
    exact mul_nonneg (by linarith) hy
  have hcmp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1 hz_cont
    (hq_cont.mono Ioo_subset_Icc_self) (hq_cont.intervalIntegrable_of_Icc ht.1) hz_deriv hineq
  have hz0 : 0 ≤ z 0 := by
    dsimp [z]
    rw [hp.apply_zero]
    exact sub_nonneg.mpr hp₀.2.1
  have hnonneg : 0 ≤ z 0 * Real.exp (-(∫ s in 0..t, q s)) :=
    mul_nonneg hz0 (Real.exp_pos _).le
  exact sub_nonneg.mp (hnonneg.trans hcmp)

/-- For `0 < γ` and `p₀ ∈ stateSet`, every local forward solution on `[0, T]` remains in
`stateSet`. -/
theorem mem_stateSet_of_localForwardODESol {β γ : ℝ} (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) {T : ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsLocalForwardODESol (normField β γ) univ p₀ T p) :
    ∀ t ∈ Icc 0 T, p t ∈ stateSet := fun t ht ↦
  ⟨snd_nonneg_of_localSol hp₀.1 hp t ht,
    snd_le_fst_of_localSol hγ hp₀ hp t ht,
    fst_le_one_of_localSol hp₀.2.2 hp t ht⟩

/-- The physical state triangle `stateSet` is globally forward invariant for `normField β γ`
whenever `0 < γ`. -/
theorem isForwardInvariant_stateSet {β γ : ℝ} (hγ : 0 < γ) :
    ODE.IsForwardInvariant (normField β γ) stateSet :=
  fun p₀ hp₀ p hp t ht ↦
    mem_stateSet_of_localForwardODESol hγ (p₀ := p₀) hp₀ (p := p) (hp.restrict_Icc ht) t
      ⟨ht, le_rfl⟩

/-- The physical state triangle `stateSet` is domain-relatively forward invariant for
`normField β γ` whenever `0 < γ`. -/
theorem isForwardInvariantOn_stateSet {β γ : ℝ} (hγ : 0 < γ) :
    ODE.IsForwardInvariantOn (normField β γ) stateSet stateSet :=
  fun p₀ hp₀ p hp t ht ↦
    isForwardInvariant_stateSet hγ p₀ hp₀ p (hp.mono_domain (subset_univ _)) t ht

end Invariance

/-! ## 3. Global Smooth Flow, Well-Posedness, and Monotonicity -/

section GlobalFlow

/-- Existence of a globally `C^∞` flow on `ℝ × ℝ` agreeing with `normField β γ` on `‖p‖ ≤ 2`. -/
theorem exists_cutoffFlow (β γ : ℝ) :
    ∃ Φ : (ℝ × ℝ) → ℝ → ℝ × ℝ,
      (∀ p₀, Φ p₀ 0 = p₀) ∧
      (∀ p₀, ContDiff ℝ ∞ (Φ p₀)) ∧
      (∀ p₀ t, ‖Φ p₀ t‖ ≤ 2 → HasDerivAt (Φ p₀) (normField β γ (Φ p₀ t)) t) ∧
      (∀ p₀ s t, Φ p₀ (s + t) = Φ (Φ p₀ s) t) := by
  let b : ContDiffBump ((0, 0) : ℝ × ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  let v : ℝ × ℝ → ℝ × ℝ := fun p ↦ b p • normField β γ p
  have hv_smooth : ContDiff ℝ ∞ v :=
    (b.contDiff (n := (⊤ : ℕ∞))).smul (contDiff_normField β γ)
  have hv_c1 : ContDiff ℝ 1 v := hv_smooth.of_le (by simp)
  have hv_lip : ∀ p, ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball p r) := by
    intro p
    obtain ⟨L, s, hs, hL⟩ := hv_c1.locallyLipschitz p
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
    exact ⟨r, hr, L, hL.mono hsub⟩
  have hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ p, ‖v p‖ ≤ M := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall ((0, 0) : ℝ × ℝ) 3).exists_bound_of_continuousOn
      hv_smooth.continuous.norm.continuousOn
    refine ⟨max M₀ 0, le_max_right _ _, fun p ↦ ?_⟩
    by_cases hp : p ∈ Metric.closedBall ((0, 0) : ℝ × ℝ) 3
    · have hb : ‖v p‖ ≤ M₀ := by simpa only [norm_norm] using hM₀ p hp
      exact hb.trans (le_max_left M₀ 0)
    · rw [Metric.mem_closedBall, not_le] at hp
      have hb0 : b p = 0 := b.zero_of_le_dist hp.le
      simp [v, hb0]
  let Φ := ODE.boundedLipschitzFlow v hv_lip hv_bdd
  refine ⟨Φ, ODE.boundedLipschitzFlow_zero v hv_lip hv_bdd, fun p₀ ↦ ?_,
    fun p₀ t ht ↦ ?_, ODE.boundedLipschitzFlow_add v hv_lip hv_bdd⟩
  · have hd : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt (Φ p₀) (v (Φ p₀ t)) univ t :=
      fun t _ ↦ (ODE.hasDerivAt_boundedLipschitzFlow v hv_lip hv_bdd p₀ t).hasDerivWithinAt
    have hcd : ContDiffOn ℝ ∞ (Φ p₀) univ := by
      simpa using TauCeti.contDiffOn_succ_of_hasDerivWithinAt_comp
        uniqueDiffOn_univ hv_smooth.contDiffOn (mapsTo_univ _ _) hd
    exact contDiffOn_univ.mp hcd
  · have hmem : Φ p₀ t ∈ Metric.closedBall ((0, 0) : ℝ × ℝ) 2 :=
      mem_closedBall_zero_iff.mpr ht
    have hv_eq : v (Φ p₀ t) = normField β γ (Φ p₀ t) := by
      simp [v, b.one_of_mem_closedBall hmem]
    rw [← hv_eq]
    exact ODE.hasDerivAt_boundedLipschitzFlow v hv_lip hv_bdd p₀ t

/-- Canonical global smooth flow `sol β γ p₀ t` on `ℝ × ℝ` agreeing with the normalized social
norm diffusion ODE on `‖p‖ ≤ 2` (and hence globally forward in time for every initial state in
`stateSet`). -/
noncomputable def sol (β γ : ℝ) (p₀ : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (exists_cutoffFlow β γ).choose p₀ t

/-- Defining equality for `sol`. -/
theorem sol_def (β γ : ℝ) (p₀ : ℝ × ℝ) (t : ℝ) :
    sol β γ p₀ t = (exists_cutoffFlow β γ).choose p₀ t := rfl

@[simp, grind =]
theorem sol_zero (β γ : ℝ) (p₀ : ℝ × ℝ) : sol β γ p₀ 0 = p₀ :=
  (exists_cutoffFlow β γ).choose_spec.1 p₀

/-- For every initial condition `p₀`, `sol β γ p₀` is `C^∞` on all of `ℝ`. -/
theorem contDiff_sol (β γ : ℝ) (p₀ : ℝ × ℝ) : ContDiff ℝ ∞ (sol β γ p₀) :=
  (exists_cutoffFlow β γ).choose_spec.2.1 p₀

/-- Additive semigroup property of `sol` on `ℝ`. -/
theorem sol_add (β γ : ℝ) (p₀ : ℝ × ℝ) (s t : ℝ) :
    sol β γ p₀ (s + t) = sol β γ (sol β γ p₀ s) t :=
  (exists_cutoffFlow β γ).choose_spec.2.2.2 p₀ s t

/-- Whenever `‖sol β γ p₀ t‖ ≤ 2`, `sol β γ p₀` solves the normalized ODE at `t`. -/
theorem hasDerivAt_sol_of_norm_le {β γ : ℝ} {p₀ : ℝ × ℝ} {t : ℝ}
    (ht : ‖sol β γ p₀ t‖ ≤ 2) :
    HasDerivAt (sol β γ p₀) (normField β γ (sol β γ p₀ t)) t :=
  (exists_cutoffFlow β γ).choose_spec.2.2.1 p₀ t ht

/-- For `0 < γ` and `p₀ ∈ stateSet`, `sol β γ p₀ t` remains in `stateSet` for all `t ≥ 0`. -/
theorem sol_mem_stateSet {β γ : ℝ} (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) {t : ℝ} (ht : 0 ≤ t) :
    sol β γ p₀ t ∈ stateSet := by
  let B : Set ℝ := {s ∈ Icc 0 t | 3 / 2 ≤ ‖sol β γ p₀ s‖}
  have hB_closed : IsClosed B :=
    isClosed_Icc.inter (isClosed_le continuous_const (contDiff_sol β γ p₀).continuous.norm)
  have hB_empty : B = ∅ := by
    by_contra hne
    let t₁ := sInf B
    have ht₁ : t₁ ∈ B := hB_closed.csInf_mem (nonempty_iff_ne_empty.mpr hne) ⟨0, fun _ hs ↦ hs.1.1⟩
    have ht₁_pos : 0 < t₁ := by
      rcases eq_or_lt_of_le ht₁.1.1 with h0eq | hpos
      · have h0 : ‖sol β γ p₀ 0‖ ≤ 1 := by
          rw [sol_zero]; exact norm_le_one_of_mem_stateSet hp₀
        have ht₁_ge : 3 / 2 ≤ ‖sol β γ p₀ 0‖ := h0eq ▸ ht₁.2
        linarith
      · exact hpos
    have hle2 : ∀ s ∈ Icc 0 t₁, ‖sol β γ p₀ s‖ ≤ 2 := by
      intro s hs
      rcases eq_or_lt_of_le hs.2 with hst | hlt
      · rw [hst]
        have hcont : ContinuousWithinAt (fun r ↦ ‖sol β γ p₀ r‖) (Ioo 0 t₁) t₁ :=
          (contDiff_sol β γ p₀).continuous.norm.continuousAt.continuousWithinAt
        have hev : ∀ᶠ r in 𝓝[Ioo 0 t₁] t₁, ‖sol β γ p₀ r‖ ≤ 3 / 2 := by
          filter_upwards [self_mem_nhdsWithin] with r hr
          have hr_not : r ∉ B := fun hmem ↦ hr.2.not_ge (csInf_le ⟨0, fun _ hu ↦ hu.1.1⟩ hmem)
          have hr_icc : r ∈ Icc 0 t := ⟨hr.1.le, hr.2.le.trans ht₁.1.2⟩
          by_contra hgt
          exact hr_not ⟨hr_icc, (not_le.mp hgt).le⟩
        have : (𝓝[Ioo (0 : ℝ) t₁] t₁).NeBot := by
          rw [nhdsWithin_Ioo_eq_nhdsLT ht₁_pos]; infer_instance
        exact (le_of_tendsto hcont hev).trans (by norm_num)
      · have hs_not : s ∉ B := fun hmem ↦ hlt.not_ge (csInf_le ⟨0, fun _ hu ↦ hu.1.1⟩ hmem)
        have hs_icc : s ∈ Icc 0 t := ⟨hs.1, hs.2.trans ht₁.1.2⟩
        by_contra hgt
        exact hs_not ⟨hs_icc, by linarith⟩
    have hloc : ODE.IsLocalForwardODESol (normField β γ) univ p₀ t₁ (sol β γ p₀) :=
      ⟨ht₁.1.1, sol_zero β γ p₀, fun _ _ ↦ mem_univ _,
        fun s hs ↦ (hasDerivAt_sol_of_norm_le (hle2 s hs)).hasDerivWithinAt⟩
    have hmem_t₁ := mem_stateSet_of_localForwardODESol hγ hp₀ hloc t₁ ⟨ht₁.1.1, le_rfl⟩
    have hnorm_t₁ := norm_le_one_of_mem_stateSet hmem_t₁
    linarith [ht₁.2]
  have hle2 : ∀ s ∈ Icc 0 t, ‖sol β γ p₀ s‖ ≤ 2 := fun s hs ↦ by
    have hs_not : s ∉ B := by rw [hB_empty]; exact notMem_empty s
    by_contra hgt
    exact hs_not ⟨hs, by linarith⟩
  have hloc : ODE.IsLocalForwardODESol (normField β γ) univ p₀ t (sol β γ p₀) :=
    ⟨ht, sol_zero β γ p₀, fun _ _ ↦ mem_univ _,
      fun s hs ↦ (hasDerivAt_sol_of_norm_le (hle2 s hs)).hasDerivWithinAt⟩
  exact mem_stateSet_of_localForwardODESol hγ hp₀ hloc t ⟨ht, le_rfl⟩

/-- For `0 < γ` and `p₀ ∈ stateSet`, `sol β γ p₀` satisfies the normalized ODE
`HasDerivAt (sol β γ p₀) (normField β γ (sol β γ p₀ t)) t` at every `t ≥ 0`. -/
theorem hasDerivAt_sol_of_mem_stateSet {β γ : ℝ} (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (sol β γ p₀) (normField β γ (sol β γ p₀ t)) t :=
  hasDerivAt_sol_of_norm_le
    ((norm_le_one_of_mem_stateSet (sol_mem_stateSet hγ hp₀ ht)).trans one_le_two)

/-- For `0 < γ` and `p₀ ∈ stateSet`, there exists `δ > 0` such that `sol β γ p₀` is a `C^∞`
solution of `normField β γ` on the open ray `(-δ, ∞)`. -/
theorem exists_pos_hasDerivAt_sol_Ioi {β γ : ℝ} (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) :
    ∃ δ > 0, (∀ t ∈ Ioi (-δ), HasDerivAt (sol β γ p₀) (normField β γ (sol β γ p₀ t)) t) ∧
      ContDiffOn ℝ ∞ (sol β γ p₀) (Ioi (-δ)) := by
  have hcont : ContinuousAt (fun t ↦ ‖sol β γ p₀ t‖) 0 :=
    (contDiff_sol β γ p₀).continuous.norm.continuousAt
  have h0 : ‖sol β γ p₀ 0‖ < 2 := by
    rw [sol_zero]
    exact (norm_le_one_of_mem_stateSet hp₀).trans_lt one_lt_two
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (hcont (Iio_mem_nhds h0))
  refine ⟨δ, hδ_pos, fun t ht ↦ hasDerivAt_sol_of_norm_le ?_,
    (contDiff_sol β γ p₀).contDiffOn⟩
  rcases le_or_gt 0 t with ht0 | ht0
  · exact (norm_le_one_of_mem_stateSet (sol_mem_stateSet hγ hp₀ ht0)).trans one_le_two
  · have ht' : -δ < t := ht
    have hmem : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg ht0]
      linarith
    exact (hball hmem).le

/-- For `0 < γ` and `p₀ ∈ stateSet`, `sol β γ p₀` is a global forward ODE solution in
`stateSet`. -/
theorem isGlobalForwardODESol_sol {β γ : ℝ} (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) :
    ODE.IsGlobalForwardODESol (normField β γ) stateSet p₀ (sol β γ p₀) :=
  ⟨sol_zero β γ p₀, fun _ ht ↦ sol_mem_stateSet hγ hp₀ ht,
    fun _ ht ↦ (hasDerivAt_sol_of_mem_stateSet hγ hp₀ ht).hasDerivWithinAt⟩

/-- Any local forward solution on `[0, T]` starting at `p₀ ∈ stateSet` agrees with `sol β γ p₀` on
`[0, T]` when `0 < γ`. -/
theorem eq_sol_of_isLocalForwardODESol {β γ : ℝ} (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) {T : ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsLocalForwardODESol (normField β γ) univ p₀ T p) :
    EqOn p (sol β γ p₀) (Icc 0 T) :=
  ODE.eqOn_Icc_of_locallyLipschitzOn (locallyLipschitz_normField β γ).locallyLipschitzOn
    hp (((isGlobalForwardODESol_sol hγ hp₀).mono_domain (subset_univ _)).restrict_Icc hp.nonneg)

/-- Any local forward solution on `[0, T]` in `stateSet` starting at `p₀ ∈ stateSet` agrees with
`sol β γ p₀` on `[0, T]` when `0 < γ`. -/
theorem eq_sol_of_isLocalForwardODESol_stateSet {β γ : ℝ} (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) {T : ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsLocalForwardODESol (normField β γ) stateSet p₀ T p) :
    EqOn p (sol β γ p₀) (Icc 0 T) :=
  eq_sol_of_isLocalForwardODESol hγ hp₀ (hp.mono_domain (subset_univ _))

/-- Any global forward solution in `univ` starting at `p₀ ∈ stateSet` agrees with `sol β γ p₀`
on `[0, ∞)` when `0 < γ`. -/
theorem eq_sol_of_isGlobalForwardODESol {β γ : ℝ} (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (normField β γ) univ p₀ p) :
    EqOn p (sol β γ p₀) (Ici 0) :=
  ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitz_normField β γ).locallyLipschitzOn
    hp ((isGlobalForwardODESol_sol hγ hp₀).mono_domain (subset_univ _))

/-- Any global forward solution in `stateSet` starting at `p₀ ∈ stateSet` agrees with
`sol β γ p₀` on `[0, ∞)` when `0 < γ`. -/
theorem eq_sol_of_isGlobalForwardODESol_stateSet {β γ : ℝ} (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (normField β γ) stateSet p₀ p) :
    EqOn p (sol β γ p₀) (Ici 0) :=
  eq_sol_of_isGlobalForwardODESol hγ hp₀ (hp.mono_domain (subset_univ _))

/-- Global forward existence, `C^∞` regularity, positive invariance of `stateSet`, and global
uniqueness for the normalized social norm diffusion model. -/
theorem existsUnique_globalForwardODESol {β γ : ℝ} (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) :
    ∃ p : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (normField β γ) stateSet p₀ p ∧
      ContDiffOn ℝ ∞ p (Ici 0) ∧
      ∀ q : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (normField β γ) univ p₀ q → EqOn q p (Ici 0) :=
  ⟨sol β γ p₀, isGlobalForwardODESol_sol hγ hp₀, (contDiff_sol β γ p₀).contDiffOn,
    fun _ hq ↦ eq_sol_of_isGlobalForwardODESol hγ hp₀ hq⟩

/-- Along `sol β γ p₀` starting in `stateSet` (`0 < γ`), the internal belief fraction
`t ↦ (sol β γ p₀ t).1` is monotonically non-decreasing on `[0, ∞)`. -/
theorem monotoneOn_fst_of_mem_stateSet {β γ : ℝ} (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) :
    MonotoneOn (fun t ↦ (sol β γ p₀ t).1) (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (f' := fun t ↦ (normField β γ (sol β γ p₀ t)).1)
    (contDiff_sol β γ p₀).continuous.fst.continuousOn ?_ ?_
  · intro t ht
    have ht0 : 0 ≤ t := (interior_Ici (a := (0 : ℝ)) ▸ ht).le
    exact (hasDerivAt_fst_comp
      (hasDerivAt_sol_of_mem_stateSet hγ hp₀ ht0)).hasDerivWithinAt.mono interior_subset
  · intro t ht
    have ht0 : 0 ≤ t := (interior_Ici (a := (0 : ℝ)) ▸ ht).le
    have hmem := sol_mem_stateSet (β := β) hγ hp₀ ht0
    simp only [normField_apply]
    exact mul_nonneg (sub_nonneg.mpr hmem.2.2) hmem.1

/-- Along any global forward solution in `univ` starting in `stateSet` (`0 < γ`), the internal
belief fraction `t ↦ (p t).1` is monotonically non-decreasing on `[0, ∞)`. -/
theorem monotoneOn_fst_of_globalSol {β γ : ℝ} (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (normField β γ) univ p₀ p) :
    MonotoneOn (fun t ↦ (p t).1) (Ici 0) := by
  have heq := eq_sol_of_isGlobalForwardODESol hγ hp₀ hp
  intro a ha b hb hab
  change (p a).1 ≤ (p b).1
  rw [heq ha, heq hb]
  exact monotoneOn_fst_of_mem_stateSet hγ hp₀ ha hb hab

/-- Along any global forward solution in `stateSet` starting in `stateSet` (`0 < γ`), the
internal belief fraction `t ↦ (p t).1` is monotonically non-decreasing on `[0, ∞)`. -/
theorem monotoneOn_fst_of_globalSol_stateSet {β γ : ℝ} (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (normField β γ) stateSet p₀ p) :
    MonotoneOn (fun t ↦ (p t).1) (Ici 0) :=
  monotoneOn_fst_of_globalSol hγ hp₀ (hp.mono_domain (subset_univ _))

/-- When `p₀ ∈ stateSet` satisfies `p₀.1 < 1` and `0 < p₀.2` (`0 < γ`), the internal belief
fraction `t ↦ (sol β γ p₀ t).1` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_fst_of_pos {β γ : ℝ} (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) (hx₀ : p₀.1 < 1) (hy₀ : 0 < p₀.2) :
    StrictMonoOn (fun t ↦ (sol β γ p₀ t).1) (Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (f' := fun t ↦ (normField β γ (sol β γ p₀ t)).1)
    (contDiff_sol β γ p₀).continuous.fst.continuousOn ?_ ?_
  · intro t ht
    have ht0 : 0 ≤ t := (interior_Ici (a := (0 : ℝ)) ▸ ht).le
    exact (hasDerivAt_fst_comp
      (hasDerivAt_sol_of_mem_stateSet hγ hp₀ ht0)).hasDerivWithinAt.mono interior_subset
  · intro t ht
    have ht0 : 0 ≤ t := (interior_Ici (a := (0 : ℝ)) ▸ ht).le
    have hloc := ((isGlobalForwardODESol_sol (β := β) hγ hp₀).mono_domain
      (subset_univ _)).restrict_Icc ht0
    have hlt1 : (sol β γ p₀ t).1 < 1 := fst_lt_one_of_lt hx₀ hloc t ⟨ht0, le_rfl⟩
    have hpos2 : 0 < (sol β γ p₀ t).2 := snd_pos_of_pos hy₀ hloc t ⟨ht0, le_rfl⟩
    simp only [normField_apply]
    exact mul_pos (sub_pos.mpr hlt1) hpos2

end GlobalFlow

/-! ## 4. Invariant of Motion -/

section InvariantOfMotion

/-- First integral `H_β(x, y)` of the normalized social norm diffusion system on `[0, 1) × [0, 1]`.
For `β = 1`, `H_1(x, y) = (y + γ - 1) / (1 - x) - log (1 - x)`; for `β ≠ 1`,
`H_β(x, y) = (y + γ / β - 1) * (1 - x) ^ (-β) - (β / (1 - β)) * (1 - x) ^ (1 - β)`. -/
noncomputable def invariantH (β γ x y : ℝ) : ℝ :=
  if β = 1 then (y + γ - 1) / (1 - x) - Real.log (1 - x)
  else (y + γ / β - 1) * (1 - x) ^ (-β) - (β / (1 - β)) * (1 - x) ^ (1 - β)

/-- Defining equality for `invariantH`. -/
theorem invariantH_def (β γ x y : ℝ) :
    invariantH β γ x y =
      if β = 1 then (y + γ - 1) / (1 - x) - Real.log (1 - x)
      else (y + γ / β - 1) * (1 - x) ^ (-β) - (β / (1 - β)) * (1 - x) ^ (1 - β) := rfl

@[simp, grind =]
theorem invariantH_one (γ x y : ℝ) :
    invariantH 1 γ x y = (y + γ - 1) / (1 - x) - Real.log (1 - x) := by
  simp [invariantH]

/-- Formula for `invariantH β γ x y` when `β ≠ 1`. -/
theorem invariantH_ne_one {β : ℝ} (hβ : β ≠ 1) (γ x y : ℝ) :
    invariantH β γ x y =
      (y + γ / β - 1) * (1 - x) ^ (-β) - (β / (1 - β)) * (1 - x) ^ (1 - β) := by
  simp [invariantH, hβ]

/-- Partial derivative of `invariantH β γ x y` with respect to `y`, together with its strict
positivity for `0 < β` and `x < 1`. -/
theorem hasDerivAt_invariantH_snd {β γ x y : ℝ} (hβ : 0 < β) (hx : x < 1) :
    HasDerivAt (fun u ↦ invariantH β γ x u)
      (if β = 1 then (1 - x)⁻¹ else (1 - x) ^ (-β)) y ∧
      0 < (if β = 1 then (1 - x)⁻¹ else (1 - x) ^ (-β)) := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx
  by_cases h1 : β = 1
  · subst h1
    simp only [invariantH_one, ↓reduceIte, inv_pos, hpos, and_true]
    have hd :=
      ((((hasDerivAt_id' y).add_const γ).sub_const 1).mul_const (1 - x)⁻¹).sub_const
        (Real.log (1 - x))
    simpa [div_eq_mul_inv] using hd
  · simp only [invariantH_ne_one h1, h1, ↓reduceIte]
    refine ⟨?_, Real.rpow_pos_of_pos hpos (-β)⟩
    have hd :=
      ((((hasDerivAt_id' y).add_const (γ / β)).sub_const 1).mul_const
        ((1 - x) ^ (-β))).sub_const ((β / (1 - β)) * (1 - x) ^ (1 - β))
    simpa using hd

/-- For `0 < β` and `x < 1`, `u ↦ invariantH β γ x u` is strictly increasing on `ℝ`. -/
theorem strictMono_invariantH_snd {β γ x : ℝ} (hβ : 0 < β) (hx : x < 1) :
    StrictMono (fun u ↦ invariantH β γ x u) :=
  strictMono_of_hasDerivAt_pos
    (f' := fun _ ↦ if β = 1 then (1 - x)⁻¹ else (1 - x) ^ (-β))
    (fun u ↦ (hasDerivAt_invariantH_snd (γ := γ) (y := u) hβ hx).1)
    (fun u ↦ (hasDerivAt_invariantH_snd (γ := γ) (y := u) hβ hx).2)

private lemma tendsto_one_sub_nhdsLT :
    Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_id (x := 𝓝 (1 : ℝ)))).mono_left nhdsWithin_le_nhds),
      by filter_upwards [self_mem_nhdsWithin] with x hx; exact sub_pos.mpr hx⟩

private lemma tendsto_rpow_neg_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun u : ℝ ↦ u ^ (-r)) (𝓝[>] 0) atTop := by
  have hpow : Tendsto (fun u : ℝ ↦ u ^ r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun u : ℝ ↦ u ^ r) 0 :=
        Real.continuousAt_rpow_const 0 r (Or.inr hr.le)
      simpa [Real.zero_rpow hr.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact Real.rpow_pos_of_pos hu r
  have hinv := tendsto_inv_nhdsGT_zero.comp hpow
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (Real.rpow_neg hu.le r).symm

/-- Boundary divergence of `invariantH β γ x y` to `+∞` as `x → 1⁻` when `1 - γ / β < y` or
`1 ≤ β ∧ y = 1 - γ / β`. -/
theorem tendsto_invariantH_atTop_one {β γ y : ℝ} (hβ : 0 < β)
    (h : 1 - γ / β < y ∨ (1 ≤ β ∧ y = 1 - γ / β)) :
    Tendsto (fun x ↦ invariantH β γ x y) (𝓝[<] 1) atTop := by
  have hcomp : (fun x ↦ invariantH β γ x y) =
      (fun u ↦ invariantH β γ (1 - u) y) ∘ (fun x ↦ 1 - x) := by
    ext x; simp
  rw [hcomp]
  refine Tendsto.comp ?_ tendsto_one_sub_nhdsLT
  by_cases h1 : β = 1
  · subst h1
    have hge : 0 ≤ y + γ - 1 := by
      rcases h with hgt | ⟨_, heq⟩ <;> linarith
    have hlog : Tendsto (fun u : ℝ ↦ -Real.log u) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have hsum : Tendsto (fun u : ℝ ↦ (y + γ - 1) / u + -Real.log u) (𝓝[>] 0) atTop := by
      refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hlog
      filter_upwards [self_mem_nhdsWithin] with u hu
      linarith [div_nonneg hge hu.le]
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u _
    simp [invariantH_one, sub_eq_add_neg]
  · have hrewrite :
        (fun u : ℝ ↦ (y + γ / β - 1) * u ^ (-β) - (β / (1 - β)) * u ^ (1 - β)) =ᶠ[𝓝[>] 0]
        (fun u : ℝ ↦ ((y + γ / β - 1) - (β / (1 - β)) * u) * u ^ (-β)) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu_pow : u ^ (1 - β) = u ^ (-β) * u := by
        have h1b : (1 : ℝ) - β = -β + 1 := by ring
        rw [h1b, Real.rpow_add hu (-β) 1, Real.rpow_one]
      rw [hu_pow]
      ring
    have hsimp : (fun u : ℝ ↦ invariantH β γ (1 - u) y) =
        fun u : ℝ ↦ (y + γ / β - 1) * u ^ (-β) - (β / (1 - β)) * u ^ (1 - β) := by
      ext u; simp [invariantH_ne_one h1]
    rw [hsimp]
    rcases lt_or_eq_of_le (by rcases h with hgt | ⟨_, heq⟩ <;> linarith : 1 - γ / β ≤ y) with
      hgt | heq
    · have hpos_c : 0 < y + γ / β - 1 := by linarith
      have hL : Tendsto (fun u : ℝ ↦ (y + γ / β - 1) - (β / (1 - β)) * u)
          (𝓝[>] 0) (𝓝 (y + γ / β - 1)) := by
        have ht0 : Tendsto (fun u : ℝ ↦ (y + γ / β - 1) - (β / (1 - β)) * u)
            (𝓝 0) (𝓝 (y + γ / β - 1)) := by
          simpa using (tendsto_const_nhds (x := y + γ / β - 1)).sub
            ((tendsto_const_nhds (x := β / (1 - β))).mul (tendsto_id (x := 𝓝 (0 : ℝ))))
        exact ht0.mono_left nhdsWithin_le_nhds
      exact (Tendsto.pos_mul_atTop hpos_c hL (tendsto_rpow_neg_nhdsGT_zero hβ)).congr'
        hrewrite.symm
    · have h1lt : 1 < β := by
        rcases h with hgt | ⟨hle, _⟩
        · linarith
        · exact lt_of_le_of_ne hle (Ne.symm h1)
      have hc_pos : 0 < β / (β - 1) := div_pos hβ (sub_pos.mpr h1lt)
      have hpow : Tendsto (fun u : ℝ ↦ (β / (β - 1)) * u ^ (-(β - 1))) (𝓝[>] 0) atTop :=
        (tendsto_rpow_neg_nhdsGT_zero (sub_pos.mpr h1lt)).const_mul_atTop hc_pos
      refine hpow.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u _
      have hy0 : y + γ / β - 1 = 0 := by linarith
      have hneg1 : -(β - 1) = 1 - β := by ring
      have hcoef : -(β / (1 - β)) = β / (β - 1) := by
        have h1b : 1 - β = -(β - 1) := by ring
        rw [h1b, div_neg, neg_neg]
      rw [hy0, zero_mul, zero_sub, hneg1, ← neg_mul, hcoef]

/-- Boundary divergence of `invariantH β γ x y` to `-∞` as `x → 1⁻` when `y < 1 - γ / β`. -/
theorem tendsto_invariantH_atBot_one {β γ y : ℝ} (hβ : 0 < β) (hy : y < 1 - γ / β) :
    Tendsto (fun x ↦ invariantH β γ x y) (𝓝[<] 1) atBot := by
  have hcomp : (fun x ↦ invariantH β γ x y) =
      (fun u ↦ invariantH β γ (1 - u) y) ∘ (fun x ↦ 1 - x) := by
    ext x; simp
  rw [hcomp]
  refine Tendsto.comp ?_ tendsto_one_sub_nhdsLT
  by_cases h1 : β = 1
  · subst h1
    have hneg_c : y + γ - 1 < 0 := by linarith
    have hmul_log : Tendsto (fun u : ℝ ↦ (y + γ - 1) - u * Real.log u)
        (𝓝[>] 0) (𝓝 (y + γ - 1)) := by
      have hc : Tendsto (fun u : ℝ ↦ (y + γ - 1) - u * Real.log u) (𝓝 0) (𝓝 (y + γ - 1)) := by
        simpa using (tendsto_const_nhds (x := y + γ - 1)).sub
          (Real.continuous_mul_log.tendsto (0 : ℝ))
      exact hc.mono_left nhdsWithin_le_nhds
    have hprod := Tendsto.neg_mul_atTop hneg_c hmul_log tendsto_inv_nhdsGT_zero
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [invariantH_one, sub_sub_cancel]
    field_simp [hu.ne']
  · have hneg_c : y + γ / β - 1 < 0 := by linarith
    have hL : Tendsto (fun u : ℝ ↦ (y + γ / β - 1) - (β / (1 - β)) * u)
        (𝓝[>] 0) (𝓝 (y + γ / β - 1)) := by
      have hc : Tendsto (fun u : ℝ ↦ (y + γ / β - 1) - (β / (1 - β)) * u)
          (𝓝 0) (𝓝 (y + γ / β - 1)) := by
        simpa using (tendsto_const_nhds (x := y + γ / β - 1)).sub
          ((tendsto_const_nhds (x := β / (1 - β))).mul (tendsto_id (x := 𝓝 (0 : ℝ))))
      exact hc.mono_left nhdsWithin_le_nhds
    have hprod := Tendsto.neg_mul_atTop hneg_c hL (tendsto_rpow_neg_nhdsGT_zero hβ)
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu_pow : u ^ (1 - β) = u ^ (-β) * u := by
      have h1b : (1 : ℝ) - β = -β + 1 := by ring
      rw [h1b, Real.rpow_add hu (-β) 1, Real.rpow_one]
    simp only [invariantH_ne_one h1, sub_sub_cancel]
    rw [hu_pow]
    ring

/-- Boundary blow-up `|invariantH β γ x y| → +∞` as `x → 1⁻` for `0 < β` and
`1 ≤ β ∨ y ≠ 1 - γ / β`. -/
theorem tendsto_abs_invariantH_atTop_one {β γ y : ℝ} (hβ : 0 < β)
    (h : 1 ≤ β ∨ y ≠ 1 - γ / β) :
    Tendsto (fun x ↦ |invariantH β γ x y|) (𝓝[<] 1) atTop := by
  rcases lt_trichotomy y (1 - γ / β) with hlt | rfl | hgt
  · exact tendsto_abs_atBot_atTop.comp (tendsto_invariantH_atBot_one hβ hlt)
  · have h1 : 1 ≤ β := by
      rcases h with hle | hne
      · exact hle
      · exact False.elim (hne rfl)
    exact tendsto_abs_atTop_atTop.comp (tendsto_invariantH_atTop_one hβ (Or.inr ⟨h1, rfl⟩))
  · exact tendsto_abs_atTop_atTop.comp (tendsto_invariantH_atTop_one hβ (Or.inl hgt))

/-- Time derivative of `invariantH β γ (x s) (y s)` vanishes whenever `0 < β` and `(x, y)`
solves the normalized social norm diffusion ODE at `t` with `x t < 1`. -/
theorem hasDerivAt_invariantH_comp {β γ : ℝ} (hβ : 0 < β) {x y x' y' : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (x' t) t) (hy : HasDerivAt y (y' t) t) (hx_lt : x t < 1)
    (hx' : x' t = (1 - x t) * y t) (hy' : y' t = β * (x t - y t) * y t - γ * y t) :
    HasDerivAt (fun s ↦ invariantH β γ (x s) (y s)) 0 t := by
  have hpos : 0 < 1 - x t := sub_pos.mpr hx_lt
  have hne : 1 - x t ≠ 0 := hpos.ne'
  by_cases h1 : β = 1
  · subst h1
    simp only [invariantH_one]
    have hnum : HasDerivAt (fun s ↦ y s + γ - 1) (y' t) t := by
      simpa using (hy.add_const γ).sub_const 1
    have hden : HasDerivAt (fun s ↦ 1 - x s) (-x' t) t := by
      simpa using hx.const_sub 1
    have hdiv := hnum.div hden hne
    have hlog := hden.log hne
    convert! hdiv.sub hlog using 1
    rw [hx', hy']
    field_simp [hne]
    ring
  · simp only [invariantH_ne_one h1]
    have hden : HasDerivAt (fun s ↦ 1 - x s) (-x' t) t := by
      simpa using hx.const_sub 1
    have hpow1 := hden.rpow_const (p := -β) (Or.inl hne)
    have hpow2 := hden.rpow_const (p := 1 - β) (Or.inl hne)
    have hterm1 := ((hy.add_const (γ / β)).sub_const 1).mul hpow1
    have hterm2 := hpow2.const_mul (β / (1 - β))
    convert! hterm1.sub hterm2 using 1
    have hsub1 : -β - 1 = -β + (-1) := sub_eq_add_neg _ _
    have hp1 : (1 - x t) ^ (-β - 1) = (1 - x t) ^ (-β) * (1 - x t)⁻¹ := by
      rw [hsub1, Real.rpow_add hpos (-β) (-1), Real.rpow_neg_one]
    have hp2 : (1 - x t) ^ (1 - β - 1) = (1 - x t) ^ (-β) := by
      ring_nf
    rw [hp1, hp2, hx', hy']
    have h1b : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    field_simp [hne, h1b, hβ.ne']
    ring

/-- Time derivative of `invariantH β γ (p s).1 (p s).2` vanishes whenever `0 < β`,
`HasDerivAt p (normField β γ (p t)) t`, and `(p t).1 < 1`. -/
theorem hasDerivAt_invariantH_of_hasDerivAt {β γ : ℝ} (hβ : 0 < β) {p : ℝ → ℝ × ℝ} {t : ℝ}
    (hp : HasDerivAt p (normField β γ (p t)) t) (hx_lt : (p t).1 < 1) :
    HasDerivAt (fun s ↦ invariantH β γ (p s).1 (p s).2) 0 t :=
  hasDerivAt_invariantH_comp hβ
    (x' := fun r ↦ (normField β γ (p r)).1) (y' := fun r ↦ (normField β γ (p r)).2)
    (hasDerivAt_fst_comp hp) (hasDerivAt_snd_comp hp) hx_lt rfl rfl

/-- Conservation of `invariantH` along `sol β γ p₀` for `0 < β`, `0 < γ`, `p₀ ∈ stateSet`, and
`p₀.1 < 1`. -/
theorem invariantH_sol_eq {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) (hx₀ : p₀.1 < 1) :
    ∀ t ≥ 0, invariantH β γ (sol β γ p₀ t).1 (sol β γ p₀ t).2 = invariantH β γ p₀.1 p₀.2 := by
  intro t ht
  let f : ℝ → ℝ := fun s ↦ invariantH β γ (sol β γ p₀ s).1 (sol β γ p₀ s).2
  have hloc := ((isGlobalForwardODESol_sol (β := β) hγ hp₀).mono_domain
    (subset_univ _)).restrict_Icc ht
  have hf_deriv : ∀ s ∈ Icc 0 t, HasDerivAt f 0 s := by
    intro s hs
    have hd := hasDerivAt_sol_of_mem_stateSet (β := β) hγ hp₀ hs.1
    have hs_lt : (sol β γ p₀ s).1 < 1 := fst_lt_one_of_lt hx₀ hloc s hs
    exact hasDerivAt_invariantH_of_hasDerivAt hβ hd hs_lt
  have hf_cont : ContinuousOn f (Icc 0 t) :=
    fun s hs ↦ (hf_deriv s hs).continuousAt.continuousWithinAt
  have hle₁ : f t ≤ f 0 * Real.exp (∫ _ in 0..t, (0 : ℝ)) :=
    TauCeti.le_mul_exp_integral_of_deriv_le_mul ht hf_cont continuousOn_const
      intervalIntegrable_const (fun s hs ↦ hf_deriv s (Ioo_subset_Icc_self hs))
      (fun _ _ ↦ by simp)
  have hle₂ : f 0 * Real.exp (-(∫ _ in 0..t, (0 : ℝ))) ≤ f t :=
    TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht hf_cont continuousOn_const
      intervalIntegrable_const (fun s hs ↦ hf_deriv s (Ioo_subset_Icc_self hs))
      (fun _ _ ↦ by simp)
  simp only [intervalIntegral.integral_zero, neg_zero, Real.exp_zero, mul_one] at hle₁ hle₂
  have hft : f t = f 0 := le_antisymm hle₁ hle₂
  simpa [f] using hft

/-- Conservation of `invariantH` along any global forward solution in `univ` starting in
`stateSet` with `p₀.1 < 1` (`0 < β`, `0 < γ`). -/
theorem invariantH_eq_of_isGlobalForwardODESol {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) (hx₀ : p₀.1 < 1) {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (normField β γ) univ p₀ p) :
    ∀ t ≥ 0, invariantH β γ (p t).1 (p t).2 = invariantH β γ p₀.1 p₀.2 := by
  intro t ht
  rw [eq_sol_of_isGlobalForwardODESol hγ hp₀ hp ht]
  exact invariantH_sol_eq hβ hγ hp₀ hx₀ t ht

/-- Conservation of `invariantH` along any global forward solution in `stateSet` starting in
`stateSet` with `p₀.1 < 1` (`0 < β`, `0 < γ`). -/
theorem invariantH_eq_of_isGlobalForwardODESol_stateSet {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) (hx₀ : p₀.1 < 1) {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (normField β γ) stateSet p₀ p) :
    ∀ t ≥ 0, invariantH β γ (p t).1 (p t).2 = invariantH β γ p₀.1 p₀.2 :=
  invariantH_eq_of_isGlobalForwardODESol hβ hγ hp₀ hx₀ (hp.mono_domain (subset_univ _))

/-- Conservation of `invariantH` along any local forward solution on `[0, T]` in `univ` starting in
`stateSet` with `p₀.1 < 1` (`0 < β`, `0 < γ`). -/
theorem invariantH_eq_of_isLocalForwardODESol {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) (hx₀ : p₀.1 < 1) {T : ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsLocalForwardODESol (normField β γ) univ p₀ T p) :
    ∀ t ∈ Icc 0 T, invariantH β γ (p t).1 (p t).2 = invariantH β γ p₀.1 p₀.2 := by
  intro t ht
  rw [eq_sol_of_isLocalForwardODESol hγ hp₀ hp ht]
  exact invariantH_sol_eq hβ hγ hp₀ hx₀ t ht.1

/-- Conservation of `invariantH` along any local forward solution on `[0, T]` in `stateSet`
starting in `stateSet` with `p₀.1 < 1` (`0 < β`, `0 < γ`). -/
theorem invariantH_eq_of_isLocalForwardODESol_stateSet {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) (hx₀ : p₀.1 < 1) {T : ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsLocalForwardODESol (normField β γ) stateSet p₀ T p) :
    ∀ t ∈ Icc 0 T, invariantH β γ (p t).1 (p t).2 = invariantH β γ p₀.1 p₀.2 :=
  invariantH_eq_of_isLocalForwardODESol hβ hγ hp₀ hx₀ (hp.mono_domain (subset_univ _))

end InvariantOfMotion

end Papers.arxiv_2607_25586
