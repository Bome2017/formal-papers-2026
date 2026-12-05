module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Ho Lau, Taige Wang, "Periodic solution
   and its stability of a damped BBM equation posed on $\mathbb{T}$", arXiv:2607.23431,
   https://arxiv.org/abs/2607.23431. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23431.Defs
public import Papers.arxiv_2607_23431.LinearSemigroup
public import Papers.arxiv_2607_23431.LinearEstimates
public import Papers.arxiv_2607_23431.Multilinear
public import Papers.arxiv_2607_23431.KimKwak

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Mild Solutions and Contraction Engine for the Damped BBM Equation

Duhamel integral API, mild solution predicates, unconditional uniqueness, remainder-equation
equivalence, and the Banach contraction / grid-stitching engine for the damped
Benjamin–Bona–Mahony equation and its generalized power nonlinearity on
$\mathbb{T} = \mathbb{R}/\mathbb{Z}$, proved under standard Lean axioms.

## Main declarations

* `duhamelInt_congr`, `duhamelInt_neg`, `duhamelInt_add`, `duhamelInt_sub`, `duhamelInt_shift`,
  `yNorm_bbmLinearOp_le`.
* `IsGenBBMMildSolOn`, `IsGenBBMMildSol`, `IsBBMMildSolOn`, `IsBBMMildSol`, `genBBMMildSolDeriv`,
  `isGenBBMMildSolOn_unique`, `isGenBBMMildSol_unique`.
* `IsRemainderMildSolOn`, `IsRemainderMildSol`, `remainderMildSolDeriv`,
  `isRemainderMildSolOn_unique`, `isRemainderMildSol_unique`, `isBBMMildSolOn_iff_remainder`,
  `isBBMMildSol_iff_remainder`, `yNorm_remainderMildSolDeriv_le`.
* `exists_shifted_nonlin_fixedPoint`, `yNorm_le_of_grid`, `stitch_grid_duhamel`,
  `exists_genBBMMildSolOn_of_small`, `exists_remainderMildSolOn_ball`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23431

open Complex Filter MeasureTheory Real Set Topology
open scoped NNReal

/-! ### Section 1: Duhamel Integral API, Mild Solutions, Uniqueness, and Remainder Bridge -/

section DuhamelAndMildSolutions

/-- Congruence of `duhamelInt` on $[\tau, t]$ for $\tau \le t$. -/
theorem duhamelInt_congr {β γ ℓ τ t : ℝ} (hτt : τ ≤ t) {g₁ g₂ : ℝ → HPerZero ℓ}
    (h : ∀ s ∈ Set.Icc τ t, g₁ s = g₂ s) :
    duhamelInt β γ ℓ τ g₁ t = duhamelInt β γ ℓ τ g₂ t := by
  rw [congr_fun (duhamelInt_def β γ ℓ τ g₁) t, congr_fun (duhamelInt_def β γ ℓ τ g₂) t]
  exact intervalIntegral.integral_congr fun s hs ↦ by rw [Set.uIcc_of_le hτt] at hs; rw [h s hs]

/-- Negation linearity of `duhamelInt`. -/
theorem duhamelInt_neg (β γ ℓ τ : ℝ) (g : ℝ → HPerZero ℓ) (t : ℝ) :
    duhamelInt β γ ℓ τ (fun s ↦ -g s) t = -duhamelInt β γ ℓ τ g t := by
  rw [congr_fun (duhamelInt_def β γ ℓ τ _) t, congr_fun (duhamelInt_def β γ ℓ τ g) t]
  simp only [map_neg, intervalIntegral.integral_neg]

private theorem intervalIntegrable_semigroup_apply {β γ ℓ τ t : ℝ} (hτt : τ ≤ t)
    {g : ℝ → HPerZero ℓ} (hg : ContinuousOn g (Set.Icc τ t)) :
    IntervalIntegrable (fun s ↦ bbmSemigroupOp β γ ℓ (t - s) (g s)) volume τ t :=
  ((((continuous_bbmSemigroupOp β γ ℓ).comp
    (continuous_const.sub continuous_id)).continuousOn).clm_apply hg).intervalIntegrable_of_Icc hτt

/-- Additivity of `duhamelInt` on $[\tau, t]$ for continuous forcings. -/
theorem duhamelInt_add {β γ ℓ τ t : ℝ} (hτt : τ ≤ t) {g₁ g₂ : ℝ → HPerZero ℓ}
    (hg₁ : ContinuousOn g₁ (Set.Icc τ t)) (hg₂ : ContinuousOn g₂ (Set.Icc τ t)) :
    duhamelInt β γ ℓ τ (fun s ↦ g₁ s + g₂ s) t =
      duhamelInt β γ ℓ τ g₁ t + duhamelInt β γ ℓ τ g₂ t := by
  rw [congr_fun (duhamelInt_def β γ ℓ τ _) t, congr_fun (duhamelInt_def β γ ℓ τ g₁) t,
    congr_fun (duhamelInt_def β γ ℓ τ g₂) t]; simp_rw [map_add]
  exact intervalIntegral.integral_add (intervalIntegrable_semigroup_apply hτt hg₁)
    (intervalIntegrable_semigroup_apply hτt hg₂)

/-- Subtractivity of `duhamelInt` on $[\tau, t]$ for continuous forcings. -/
theorem duhamelInt_sub {β γ ℓ τ t : ℝ} (hτt : τ ≤ t) {g₁ g₂ : ℝ → HPerZero ℓ}
    (hg₁ : ContinuousOn g₁ (Set.Icc τ t)) (hg₂ : ContinuousOn g₂ (Set.Icc τ t)) :
    duhamelInt β γ ℓ τ (fun s ↦ g₁ s - g₂ s) t =
      duhamelInt β γ ℓ τ g₁ t - duhamelInt β γ ℓ τ g₂ t := by
  rw [congr_fun (duhamelInt_def β γ ℓ τ _) t, congr_fun (duhamelInt_def β γ ℓ τ g₁) t,
    congr_fun (duhamelInt_def β γ ℓ τ g₂) t]; simp_rw [map_sub]
  exact intervalIntegral.integral_sub (intervalIntegrable_semigroup_apply hτt hg₁)
    (intervalIntegrable_semigroup_apply hτt hg₂)

/-- Time-translation equivariance of `duhamelInt`. -/
theorem duhamelInt_shift (β γ ℓ τ h : ℝ) (g : ℝ → HPerZero ℓ) (t : ℝ) :
    duhamelInt β γ ℓ (τ + h) g (t + h) = duhamelInt β γ ℓ τ (fun s ↦ g (s + h)) t := by
  rw [congr_fun (duhamelInt_def β γ ℓ (τ + h) g) (t + h), congr_fun (duhamelInt_def β γ ℓ τ _) t,
    ← intervalIntegral.integral_comp_add_right
      (fun s ↦ bbmSemigroupOp β γ ℓ (t + h - s) (g s)) h]
  congr 1; funext s; rw [show t + h - (s + h) = t - s by ring]

/-- Continuity of composition with `invHelmholtzSubTwo`. -/
theorem continuousOn_invHelmholtzSubTwo {ℓ : ℝ} {s : Set ℝ} {f : ℝ → HPerZero (ℓ - 2)}
    (hf : ContinuousOn f s) : ContinuousOn (fun r ↦ invHelmholtzSubTwo ℓ (f r)) s :=
  (invHelmholtzSubTwo ℓ).continuous.comp_continuousOn hf

/-- Continuity of the time-shifted semigroup orbit $t \mapsto S(t - \tau) u_0$. -/
theorem continuousOn_semigroup_sub {β γ ℓ τ : ℝ} {s : Set ℝ} (u₀ : HPerZero ℓ) :
    ContinuousOn (fun t ↦ bbmSemigroupOp β γ ℓ (t - τ) u₀) s :=
  (((continuous_bbmSemigroupOp β γ ℓ).comp
    (continuous_id.sub continuous_const)).clm_apply continuous_const).continuousOn

private theorem hasDerivAt_semigroup_sub (β γ ℓ τ t : ℝ) (u₀ : HPerZero ℓ) :
    HasDerivAt (fun s ↦ bbmSemigroupOp β γ ℓ (s - τ) u₀)
      (bbmLinearOp β γ ℓ (bbmSemigroupOp β γ ℓ (t - τ) u₀)) t := by
  simpa only [Function.comp_def, one_smul] using
    (hasDerivAt_bbmSemigroupOp_apply β γ ℓ u₀ (t - τ)).scomp t ((hasDerivAt_id' t).sub_const τ)

/-- Continuity on $[0, \infty)$ deduced from continuity on bounded intervals $[0, b]$ covering
every $t \ge 0$. -/
theorem continuousOn_Ici_of_Icc_cover {E : Type*} [TopologicalSpace E] {u : ℝ → E}
    (h : ∀ t : ℝ, 0 ≤ t → ∃ b > t, ContinuousOn u (Set.Icc 0 b)) :
    ContinuousOn u (Set.Ici 0) := fun t ht ↦ by
  obtain ⟨b, hbt, hloc⟩ := h t ht
  exact (hloc t ⟨ht, hbt.le⟩).mono_of_mem_nhdsWithin <|
    Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds hbt))
      fun _ ⟨h0, h1⟩ ↦ ⟨h0, h1.le⟩

/-- Continuity of `linearMildSol` on $[0, \infty)$ for continuous forcing on $[0, \infty)$. -/
theorem linearMildSol_continuousOn_Ici {β γ ℓ : ℝ} (ϕ : HPerZero ℓ)
    {f : ℝ → HPerZero (ℓ - 2)} (hf : ContinuousOn f (Set.Ici 0)) :
    ContinuousOn (linearMildSol β γ ℓ ϕ f) (Set.Ici 0) :=
  continuousOn_Ici_of_Icc_cover fun t ht ↦
    ⟨t + 1, by linarith, linearMildSol_continuousOn (by linarith) ϕ (hf.mono fun _ hs ↦ hs.1)⟩

/-- Space-time $Y_{\tau,T}$ bound for the bounded linear operator `bbmLinearOp`. -/
theorem yNorm_bbmLinearOp_le {β γ ℓ τ T : ℝ} (hT : 0 ≤ T) {w : ℝ → HPerZero ℓ}
    (hw : ContinuousOn w (Set.Icc τ (τ + T))) :
    yNorm τ T (fun t ↦ bbmLinearOp β γ ℓ (w t)) ≤ (|β| + |γ| + 1) * yNorm τ T w := by
  set M : ℝ := |β| + |γ| + 1
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hAw : ContinuousOn (fun t ↦ bbmLinearOp β γ ℓ (w t)) (Set.Icc τ (τ + T)) :=
    (bbmLinearOp β γ ℓ).continuous.comp_continuousOn hw
  rw [yNorm_def, yNorm_def, mul_add]
  refine add_le_add (supNormIcc_le (mul_nonneg hM (supNormIcc_nonneg _ _ _)) fun t ht ↦
    (norm_bbmLinearOp_apply_le β γ ℓ (w t)).trans
      (mul_le_mul_of_nonneg_left (norm_le_supNormIcc hw ht) hM)) ?_
  refine (pow_le_pow_iff_left₀ (l2NormIcc_nonneg _ _ _)
    (mul_nonneg hM (l2NormIcc_nonneg _ _ _)) two_ne_zero).1 ?_
  rw [l2NormIcc_sq_eq_intervalIntegral hT, mul_pow, l2NormIcc_sq_eq_intervalIntegral hT,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on (by linarith)
    ((hAw.norm.pow 2).intervalIntegrable_of_Icc (by linarith))
    (((hw.norm.pow 2).const_mul _).intervalIntegrable_of_Icc (by linarith)) fun t _ ↦ by
      simpa only [mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (norm_bbmLinearOp_apply_le β γ ℓ (w t)) 2

/-- Mild solution predicate on $[\tau, \tau + T]$ for the generalized damped BBM equation. -/
def IsGenBBMMildSolOn (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ} (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ)
    (β γ τ T : ℝ) (ϕ : HPerZero ℓ) (f : ℝ → HPerZero (ℓ - 2)) (u : ℝ → HPerZero ℓ) : Prop :=
  ContinuousOn u (Set.Icc τ (τ + T)) ∧
    ∀ t ∈ Set.Icc τ (τ + T), u t = bbmSemigroupOp β γ ℓ (t - τ) ϕ +
      duhamelInt β γ ℓ τ (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (u s)) t

@[simp, grind =] theorem isGenBBMMildSolOn_iff (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (β γ τ T : ℝ) (ϕ : HPerZero ℓ)
    (f : ℝ → HPerZero (ℓ - 2)) (u : ℝ → HPerZero ℓ) :
    IsGenBBMMildSolOn p hp hℓ β γ τ T ϕ f u ↔
      ContinuousOn u (Set.Icc τ (τ + T)) ∧
        ∀ t ∈ Set.Icc τ (τ + T), u t = bbmSemigroupOp β γ ℓ (t - τ) ϕ +
          duhamelInt β γ ℓ τ (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (u s)) t :=
  Iff.rfl

/-- Global mild solution predicate on $[0, \infty)$ for the generalized damped BBM equation. -/
def IsGenBBMMildSol (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ} (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ)
    (β γ : ℝ) (ϕ : HPerZero ℓ) (f : ℝ → HPerZero (ℓ - 2)) (u : ℝ → HPerZero ℓ) : Prop :=
  ContinuousOn u (Set.Ici 0) ∧
    ∀ t : ℝ, 0 ≤ t → u t = bbmSemigroupOp β γ ℓ t ϕ +
      duhamelInt β γ ℓ 0 (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (u s)) t

@[simp, grind =] theorem isGenBBMMildSol_iff (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (β γ : ℝ) (ϕ : HPerZero ℓ)
    (f : ℝ → HPerZero (ℓ - 2)) (u : ℝ → HPerZero ℓ) :
    IsGenBBMMildSol p hp hℓ β γ ϕ f u ↔
      ContinuousOn u (Set.Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t → u t = bbmSemigroupOp β γ ℓ t ϕ +
          duhamelInt β γ ℓ 0 (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (u s)) t :=
  Iff.rfl

/-- Quadratic ($p = 2$) BBM mild solution on $[\tau, \tau + T]$ for $\ell \ge 0$. -/
abbrev IsBBMMildSolOn {ℓ : ℝ} (hℓ : 0 ≤ ℓ) := IsGenBBMMildSolOn 2 le_rfl (kimKwakExp_two_le hℓ)

/-- Global quadratic ($p = 2$) BBM mild solution on $[0, \infty)$ for $\ell \ge 0$. -/
abbrev IsBBMMildSol {ℓ : ℝ} (hℓ : 0 ≤ ℓ) := IsGenBBMMildSol 2 le_rfl (kimKwakExp_two_le hℓ)

/-- Formal time derivative of a generalized damped BBM mild solution. -/
def genBBMMildSolDeriv (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ} (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ)
    (β γ : ℝ) (f : ℝ → HPerZero (ℓ - 2)) (u : ℝ → HPerZero ℓ) (t : ℝ) : HPerZero ℓ :=
  bbmLinearOp β γ ℓ (u t) + invHelmholtzSubTwo ℓ (f t) - bbmNonlin p hp hℓ (u t)

theorem genBBMMildSolDeriv_def (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (β γ : ℝ) (f : ℝ → HPerZero (ℓ - 2))
    (u : ℝ → HPerZero ℓ) :
    genBBMMildSolDeriv p hp hℓ β γ f u = fun t ↦
      bbmLinearOp β γ ℓ (u t) + invHelmholtzSubTwo ℓ (f t) - bbmNonlin p hp hℓ (u t) := by rfl

@[simp, grind =] theorem genBBMMildSolDeriv_apply (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (β γ : ℝ) (f : ℝ → HPerZero (ℓ - 2))
    (u : ℝ → HPerZero ℓ) (t : ℝ) :
    genBBMMildSolDeriv p hp hℓ β γ f u t =
      bbmLinearOp β γ ℓ (u t) + invHelmholtzSubTwo ℓ (f t) - bbmNonlin p hp hℓ (u t) := by rfl

theorem IsGenBBMMildSolOn.at_left {p : ℕ} {hp : 2 ≤ p} {ℓ : ℝ}
    {hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ} {β γ τ T : ℝ} {ϕ : HPerZero ℓ}
    {f : ℝ → HPerZero (ℓ - 2)} {u : ℝ → HPerZero ℓ}
    (hu : IsGenBBMMildSolOn p hp hℓ β γ τ T ϕ f u) (hT : 0 ≤ T) : u τ = ϕ := by
  simpa only [sub_self, bbmSemigroupOp_zero_apply, duhamelInt_self, add_zero] using
    hu.2 τ ⟨le_rfl, by linarith⟩

theorem IsGenBBMMildSol.at_zero {p : ℕ} {hp : 2 ≤ p} {ℓ : ℝ}
    {hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ} {β γ : ℝ} {ϕ : HPerZero ℓ}
    {f : ℝ → HPerZero (ℓ - 2)} {u : ℝ → HPerZero ℓ}
    (hu : IsGenBBMMildSol p hp hℓ β γ ϕ f u) : u 0 = ϕ := by
  simpa only [bbmSemigroupOp_zero_apply, duhamelInt_self, add_zero] using hu.2 0 le_rfl

theorem IsGenBBMMildSol.toOn {p : ℕ} {hp : 2 ≤ p} {ℓ : ℝ}
    {hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ} {β γ τ T : ℝ} {ϕ : HPerZero ℓ}
    {f : ℝ → HPerZero (ℓ - 2)} {u : ℝ → HPerZero ℓ}
    (hu : IsGenBBMMildSol p hp hℓ β γ ϕ f u) (hf : ContinuousOn f (Set.Ici 0)) (hτ : 0 ≤ τ) :
    IsGenBBMMildSolOn p hp hℓ β γ τ T (u τ) f u := by
  refine ⟨hu.1.mono fun _ hs ↦ hτ.trans hs.1, fun t ht ↦ ?_⟩
  have h0t : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0 := fun _ hs ↦ hs.1
  have hg : ContinuousOn (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (u s))
      (Set.Icc 0 t) :=
    (continuousOn_invHelmholtzSubTwo (hf.mono h0t)).sub
      (continuousOn_bbmNonlin p hp hℓ (hu.1.mono h0t))
  rw [hu.2 t (hτ.trans ht.1), hu.2 τ hτ, duhamelInt_split hτ ht.1 hg, map_add,
    ← bbmSemigroupOp_add_apply, show t - τ + τ = t by ring, add_assoc]

theorem IsGenBBMMildSol.shift {p : ℕ} {hp : 2 ≤ p} {ℓ : ℝ}
    {hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ} {β γ τ : ℝ} {ϕ : HPerZero ℓ}
    {f : ℝ → HPerZero (ℓ - 2)} {u : ℝ → HPerZero ℓ}
    (hu : IsGenBBMMildSol p hp hℓ β γ ϕ f u) (hf : ContinuousOn f (Set.Ici 0)) (hτ : 0 ≤ τ) :
    IsGenBBMMildSol p hp hℓ β γ (u τ) (fun s ↦ f (s + τ)) (fun t ↦ u (t + τ)) := by
  refine ⟨hu.1.comp (continuous_id.add continuous_const).continuousOn
    (fun s hs ↦ by simp only [Set.mem_Ici] at hs ⊢; linarith), fun t ht ↦ ?_⟩
  have h := (hu.toOn (T := t) hf hτ).2 (t + τ) ⟨by linarith, by linarith⟩
  have hsh := duhamelInt_shift β γ ℓ 0 τ
    (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (u s)) t
  rw [show t + τ - τ = t by ring] at h; rw [zero_add] at hsh; exact h.trans (by rw [hsh])

theorem IsGenBBMMildSolOn.hasDerivAt {p : ℕ} {hp : 2 ≤ p} {ℓ : ℝ}
    {hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ} {β γ τ T t : ℝ} {ϕ : HPerZero ℓ}
    {f : ℝ → HPerZero (ℓ - 2)} {u : ℝ → HPerZero ℓ}
    (hu : IsGenBBMMildSolOn p hp hℓ β γ τ T ϕ f u)
    (hf : ContinuousOn f (Set.Icc τ (τ + T))) (ht : t ∈ Set.Ioo τ (τ + T)) :
    HasDerivAt u (genBBMMildSolDeriv p hp hℓ β γ f u t) t := by
  have hg : ContinuousOn (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (u s))
      (Set.Icc τ (τ + T)) :=
    (continuousOn_invHelmholtzSubTwo hf).sub (continuousOn_bbmNonlin p hp hℓ hu.1)
  have hD := duhamelInt_hasDerivAt (β := β) (γ := γ) (a := τ) (b := τ + T)
    ⟨le_rfl, (ht.1.trans ht.2).le⟩ ht hg
  have hsum := ((hasDerivAt_semigroup_sub β γ ℓ τ t ϕ).add hD).congr_of_eventuallyEq <| by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hu.2 s (Set.Ioo_subset_Icc_self hs)
  refine hsum.congr_deriv ?_
  rw [genBBMMildSolDeriv_apply, hu.2 t (Set.Ioo_subset_Icc_self ht), map_add]; abel

theorem IsGenBBMMildSol.hasDerivAt {p : ℕ} {hp : 2 ≤ p} {ℓ : ℝ}
    {hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ} {β γ t : ℝ} {ϕ : HPerZero ℓ}
    {f : ℝ → HPerZero (ℓ - 2)} {u : ℝ → HPerZero ℓ}
    (hu : IsGenBBMMildSol p hp hℓ β γ ϕ f u) (hf : ContinuousOn f (Set.Ici 0)) (ht : 0 < t) :
    HasDerivAt u (genBBMMildSolDeriv p hp hℓ β γ f u t) t :=
  (hu.toOn (τ := 0) (T := t + 1) hf le_rfl).hasDerivAt (hf.mono fun _ hs ↦ hs.1) ⟨ht, by linarith⟩

private theorem eq_on_Icc_of_shifted_nonlin {p : ℕ} {hp : 2 ≤ p} {ℓ : ℝ}
    {hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ} (β γ : ℝ) {τ T : ℝ} (hT : 0 ≤ T)
    {shift u₁ u₂ : ℝ → HPerZero ℓ}
    (hsh : ContinuousOn shift (Set.Icc τ (τ + T)))
    (hu₁ : ContinuousOn u₁ (Set.Icc τ (τ + T))) (hu₂ : ContinuousOn u₂ (Set.Icc τ (τ + T)))
    (hdiff : ∀ t ∈ Set.Icc τ (τ + T), u₁ t - u₂ t = duhamelInt β γ ℓ τ (fun s ↦
      bbmNonlin p hp hℓ (shift s + u₂ s) - bbmNonlin p hp hℓ (shift s + u₁ s)) t) :
    ∀ t ∈ Set.Icc τ (τ + T), u₁ t = u₂ t := by
  have hs₁ : ContinuousOn (fun s ↦ shift s + u₁ s) (Set.Icc τ (τ + T)) := hsh.add hu₁
  have hs₂ : ContinuousOn (fun s ↦ shift s + u₂ s) (Set.Icc τ (τ + T)) := hsh.add hu₂
  set R : ℝ := max (supNormIcc τ T (fun s ↦ shift s + u₁ s))
    (supNormIcc τ T (fun s ↦ shift s + u₂ s))
  have hR_nn : 0 ≤ R := le_max_of_le_left (supNormIcc_nonneg _ _ _)
  set L : ℝ := kimKwakConst p hp hℓ * R ^ (p - 1) + 1
  have hL : 0 < L := by
    linarith [mul_nonneg (kimKwakConst_pos p hp hℓ).le (pow_nonneg hR_nn (p - 1))]
  set ω₀ : ℝ := max 0 (-bbmDecayRate β γ)
  set α : ℝ := ω₀ + 2 * L
  let h : ℝ → ℝ := fun t ↦ Real.exp (-α * (t - τ)) * ‖u₁ t - u₂ t‖
  have hh_c : ContinuousOn h (Set.Icc τ (τ + T)) := ((Real.continuous_exp.comp
    ((continuous_id.sub continuous_const).const_mul (-α))).continuousOn).mul (hu₁.sub hu₂).norm
  have hh_nn (t : ℝ) : 0 ≤ h t := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  set M : ℝ := sSup (h '' Set.Icc τ (τ + T))
  have hM_ge (s : ℝ) (hs : s ∈ Set.Icc τ (τ + T)) : h s ≤ M :=
    le_csSup (isCompact_Icc.image_of_continuousOn hh_c).bddAbove ⟨s, hs, rfl⟩
  have hM_nn : 0 ≤ M := (hh_nn τ).trans (hM_ge τ ⟨le_rfl, by linarith⟩)
  have hstep (t : ℝ) (ht : t ∈ Set.Icc τ (τ + T)) : h t ≤ M / 2 := by
    have hsub : Set.Icc τ t ⊆ Set.Icc τ (τ + T) := Set.Icc_subset_Icc_right ht.2
    have hcd := (continuousOn_bbmNonlin p hp hℓ (hs₂.mono hsub)).sub
      (continuousOn_bbmNonlin p hp hℓ (hs₁.mono hsub))
    have h1 : h t ≤ ∫ s in τ..t, Real.exp (-α * (t - τ)) *
        (Real.exp (-bbmDecayRate β γ * (t - s)) *
          ‖bbmNonlin p hp hℓ (shift s + u₂ s) - bbmNonlin p hp hℓ (shift s + u₁ s)‖) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (by rw [hdiff t ht]; exact norm_duhamelInt_le_exp_integral ht.1 hcd) (Real.exp_pos _).le
    have hexp_c (c : ℝ) : ContinuousOn (fun s ↦ Real.exp (c * (t - s))) (Set.Icc τ t) :=
      (Real.continuous_exp.comp ((continuous_const.sub continuous_id).const_mul c)).continuousOn
    have hmono : (∫ s in τ..t, Real.exp (-α * (t - τ)) *
        (Real.exp (-bbmDecayRate β γ * (t - s)) *
          ‖bbmNonlin p hp hℓ (shift s + u₂ s) - bbmNonlin p hp hℓ (shift s + u₁ s)‖)) ≤
        ∫ s in τ..t, Real.exp (-(2 * L) * (t - s)) * (L * M) := by
      refine intervalIntegral.integral_mono_on ht.1
        ((continuousOn_const.mul ((hexp_c _).mul hcd.norm)).intervalIntegrable_of_Icc ht.1)
        (((hexp_c _).mul continuousOn_const).intervalIntegrable_of_Icc ht.1) fun s hs ↦ ?_
      have hmax : max ‖shift s + u₂ s‖ ‖shift s + u₁ s‖ ≤ R :=
        max_le ((norm_le_supNormIcc hs₂ (hsub hs)).trans (le_max_right _ _))
          ((norm_le_supNormIcc hs₁ (hsub hs)).trans (le_max_left _ _))
      have hC : kimKwakConst p hp hℓ * max ‖shift s + u₂ s‖ ‖shift s + u₁ s‖ ^ (p - 1) ≤ L := by
        have := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hmax (p - 1))
          (kimKwakConst_pos p hp hℓ).le
        dsimp only [L]; linarith
      have hlip : ‖bbmNonlin p hp hℓ (shift s + u₂ s) - bbmNonlin p hp hℓ (shift s + u₁ s)‖ ≤
          L * ‖u₁ s - u₂ s‖ :=
        (norm_bbmNonlin_sub_le p hp hℓ _ _).trans <|
          (by rw [add_sub_add_left_eq_sub, norm_sub_rev] :
            _ = kimKwakConst p hp hℓ * max ‖shift s + u₂ s‖ ‖shift s + u₁ s‖ ^ (p - 1) *
              ‖u₁ s - u₂ s‖).le.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
      have hnorm_le : ‖u₁ s - u₂ s‖ ≤ Real.exp (α * (s - τ)) * M := by
        have hsm := mul_le_mul_of_nonneg_left (hM_ge s ⟨hs.1, hs.2.trans ht.2⟩)
          (Real.exp_pos (α * (s - τ))).le
        dsimp only [h] at hsm
        rwa [← mul_assoc, ← Real.exp_add, show α * (s - τ) + -α * (s - τ) = 0 by ring,
          Real.exp_zero, one_mul] at hsm
      have hexp_le : Real.exp (-bbmDecayRate β γ * (t - s)) ≤ Real.exp (ω₀ * (t - s)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.2 hs.2))
      have hprod : Real.exp (-α * (t - τ)) * Real.exp (ω₀ * (t - s)) * Real.exp (α * (s - τ)) =
          Real.exp (-(2 * L) * (t - s)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [α]; ring
      calc _ ≤ Real.exp (-α * (t - τ)) * (Real.exp (ω₀ * (t - s)) *
              (L * (Real.exp (α * (s - τ)) * M))) := mul_le_mul_of_nonneg_left
            (mul_le_mul hexp_le (hlip.trans (mul_le_mul_of_nonneg_left hnorm_le hL.le))
              (norm_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (-(2 * L) * (t - s)) * (L * M) := by rw [← hprod]; ring
    have hexp_int : ∫ s in τ..t, Real.exp (-(2 * L) * (t - s)) ≤ 1 / (2 * L) := by
      have hrew : (fun s : ℝ ↦ Real.exp (-(2 * L) * (t - s))) =
          fun s : ℝ ↦ Real.exp (-(2 * L) * t) * Real.exp ((2 * L) * s) := by
        funext s; rw [← Real.exp_add]; congr 1; ring
      rw [hrew, intervalIntegral.integral_const_mul, TauCeti.integral_exp_mul (by positivity),
        mul_div_assoc', mul_sub, ← Real.exp_add, ← Real.exp_add,
        show -(2 * L) * t + 2 * L * t = 0 by ring, Real.exp_zero,
        show -(2 * L) * t + 2 * L * τ = -(2 * L) * (t - τ) by ring]
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(2 * L) * (t - τ))])
        (by positivity)
    calc h t ≤ (∫ s in τ..t, Real.exp (-(2 * L) * (t - s))) * (L * M) :=
          (h1.trans hmono).trans_eq (intervalIntegral.integral_mul_const _ _)
      _ ≤ (1 / (2 * L)) * (L * M) := mul_le_mul_of_nonneg_right hexp_int (mul_nonneg hL.le hM_nn)
      _ = M / 2 := by field_simp
  have hM_zero : M = 0 := by
    have : M ≤ M / 2 :=
      Real.sSup_le (fun _ hy ↦ by rcases hy with ⟨t, ht, rfl⟩; exact hstep t ht) (by linarith)
    linarith
  intro t ht
  exact sub_eq_zero.1 <| norm_eq_zero.1 <|
    (mul_eq_zero.mp (le_antisymm ((hM_ge t ht).trans_eq hM_zero) (hh_nn t))).resolve_left
      (Real.exp_pos _).ne'

/-- Unconditional uniqueness of generalized damped BBM mild solutions on $[\tau, \tau + T]$. -/
theorem isGenBBMMildSolOn_unique {p : ℕ} {hp : 2 ≤ p} {ℓ : ℝ}
    {hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ} {β γ τ T : ℝ} (hT : 0 ≤ T)
    {ϕ : HPerZero ℓ} {f : ℝ → HPerZero (ℓ - 2)} (hf : ContinuousOn f (Set.Icc τ (τ + T)))
    {u₁ u₂ : ℝ → HPerZero ℓ} (hu₁ : IsGenBBMMildSolOn p hp hℓ β γ τ T ϕ f u₁)
    (hu₂ : IsGenBBMMildSolOn p hp hℓ β γ τ T ϕ f u₂) :
    ∀ t ∈ Set.Icc τ (τ + T), u₁ t = u₂ t := by
  refine eq_on_Icc_of_shifted_nonlin (hp := hp) (hℓ := hℓ) β γ hT (shift := fun _ ↦ 0)
    continuousOn_const hu₁.1 hu₂.1 fun t ht ↦ ?_
  have hsub : Set.Icc τ t ⊆ Set.Icc τ (τ + T) := Set.Icc_subset_Icc_right ht.2
  have hg₁ : ContinuousOn (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (u₁ s))
      (Set.Icc τ t) :=
    (continuousOn_invHelmholtzSubTwo (hf.mono hsub)).sub
      (continuousOn_bbmNonlin p hp hℓ (hu₁.1.mono hsub))
  have hg₂ : ContinuousOn (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (u₂ s))
      (Set.Icc τ t) :=
    (continuousOn_invHelmholtzSubTwo (hf.mono hsub)).sub
      (continuousOn_bbmNonlin p hp hℓ (hu₂.1.mono hsub))
  rw [hu₁.2 t ht, hu₂.2 t ht, add_sub_add_left_eq_sub, ← duhamelInt_sub ht.1 hg₁ hg₂]
  exact duhamelInt_congr ht.1 fun s _ ↦ by simp only [zero_add]; abel

/-- Unconditional uniqueness of global generalized damped BBM mild solutions on $[0, \infty)$. -/
theorem isGenBBMMildSol_unique {p : ℕ} {hp : 2 ≤ p} {ℓ : ℝ}
    {hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ} {β γ : ℝ} {ϕ : HPerZero ℓ}
    {f : ℝ → HPerZero (ℓ - 2)} (hf : ContinuousOn f (Set.Ici 0)) {u₁ u₂ : ℝ → HPerZero ℓ}
    (hu₁ : IsGenBBMMildSol p hp hℓ β γ ϕ f u₁) (hu₂ : IsGenBBMMildSol p hp hℓ β γ ϕ f u₂) :
    ∀ t : ℝ, 0 ≤ t → u₁ t = u₂ t := fun t ht ↦
  isGenBBMMildSolOn_unique ht (hf.mono fun _ hs ↦ hs.1)
    (by simpa only [hu₁.at_zero] using hu₁.toOn (τ := 0) (T := t) hf le_rfl)
    (by simpa only [hu₂.at_zero] using hu₂.toOn (τ := 0) (T := t) hf le_rfl) t ⟨ht, by linarith⟩

/-- Mild solution predicate on $[\tau, \tau + T]$ for the quadratic remainder equation. -/
def IsRemainderMildSolOn {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (β γ τ T : ℝ) (w₀ : HPerZero ℓ)
    (v w : ℝ → HPerZero ℓ) : Prop :=
  ContinuousOn w (Set.Icc τ (τ + T)) ∧
    ∀ t ∈ Set.Icc τ (τ + T), w t = bbmSemigroupOp β γ ℓ (t - τ) w₀ -
      duhamelInt β γ ℓ τ (fun s ↦ bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) (v s + w s)) t

@[simp, grind =] theorem isRemainderMildSolOn_iff {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (β γ τ T : ℝ)
    (w₀ : HPerZero ℓ) (v w : ℝ → HPerZero ℓ) :
    IsRemainderMildSolOn hℓ β γ τ T w₀ v w ↔
      ContinuousOn w (Set.Icc τ (τ + T)) ∧
        ∀ t ∈ Set.Icc τ (τ + T), w t = bbmSemigroupOp β γ ℓ (t - τ) w₀ -
          duhamelInt β γ ℓ τ (fun s ↦ bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) (v s + w s)) t :=
  Iff.rfl

/-- Global mild solution predicate on $[0, \infty)$ for the quadratic remainder equation. -/
def IsRemainderMildSol {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (β γ : ℝ) (v w : ℝ → HPerZero ℓ) : Prop :=
  ContinuousOn w (Set.Ici 0) ∧
    ∀ t : ℝ, 0 ≤ t →
      w t = -duhamelInt β γ ℓ 0 (fun s ↦ bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) (v s + w s)) t

@[simp, grind =] theorem isRemainderMildSol_iff {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (β γ : ℝ)
    (v w : ℝ → HPerZero ℓ) :
    IsRemainderMildSol hℓ β γ v w ↔
      ContinuousOn w (Set.Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t →
          w t = -duhamelInt β γ ℓ 0
            (fun s ↦ bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) (v s + w s)) t :=
  Iff.rfl

/-- Formal time derivative of a remainder mild solution. -/
def remainderMildSolDeriv {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (β γ : ℝ) (v w : ℝ → HPerZero ℓ) (t : ℝ) :
    HPerZero ℓ :=
  bbmLinearOp β γ ℓ (w t) - bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) (v t + w t)

theorem remainderMildSolDeriv_def {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (β γ : ℝ) (v w : ℝ → HPerZero ℓ) :
    remainderMildSolDeriv hℓ β γ v w = fun t ↦
      bbmLinearOp β γ ℓ (w t) - bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) (v t + w t) := by rfl

@[simp, grind =] theorem remainderMildSolDeriv_apply {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (β γ : ℝ)
    (v w : ℝ → HPerZero ℓ) (t : ℝ) :
    remainderMildSolDeriv hℓ β γ v w t =
      bbmLinearOp β γ ℓ (w t) - bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) (v t + w t) := by rfl

theorem IsRemainderMildSolOn.at_left {ℓ : ℝ} {hℓ : 0 ≤ ℓ} {β γ τ T : ℝ} {w₀ : HPerZero ℓ}
    {v w : ℝ → HPerZero ℓ} (hw : IsRemainderMildSolOn hℓ β γ τ T w₀ v w) (hT : 0 ≤ T) :
    w τ = w₀ := by
  simpa only [sub_self, bbmSemigroupOp_zero_apply, duhamelInt_self, sub_zero] using
    hw.2 τ ⟨le_rfl, by linarith⟩

theorem IsRemainderMildSol.at_zero {ℓ : ℝ} {hℓ : 0 ≤ ℓ} {β γ : ℝ} {v w : ℝ → HPerZero ℓ}
    (hw : IsRemainderMildSol hℓ β γ v w) : w 0 = 0 := by
  simpa only [duhamelInt_self, neg_zero] using hw.2 0 le_rfl

theorem IsRemainderMildSol.toOn {ℓ : ℝ} {hℓ : 0 ≤ ℓ} {β γ τ T : ℝ} {v w : ℝ → HPerZero ℓ}
    (hw : IsRemainderMildSol hℓ β γ v w) (hv : ContinuousOn v (Set.Ici 0)) (hτ : 0 ≤ τ) :
    IsRemainderMildSolOn hℓ β γ τ T (w τ) v w := by
  refine ⟨hw.1.mono fun _ hs ↦ hτ.trans hs.1, fun t ht ↦ ?_⟩
  have h0t : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0 := fun _ hs ↦ hs.1
  have hvw : ContinuousOn (fun s ↦ v s + w s) (Set.Icc 0 t) := (hv.mono h0t).add (hw.1.mono h0t)
  rw [hw.2 t (hτ.trans ht.1), hw.2 τ hτ,
    duhamelInt_split hτ ht.1 (continuousOn_bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) hvw), map_neg]
  abel

theorem IsRemainderMildSolOn.hasDerivAt {ℓ : ℝ} {hℓ : 0 ≤ ℓ} {β γ τ T t : ℝ} {w₀ : HPerZero ℓ}
    {v w : ℝ → HPerZero ℓ} (hw : IsRemainderMildSolOn hℓ β γ τ T w₀ v w)
    (hv : ContinuousOn v (Set.Icc τ (τ + T))) (ht : t ∈ Set.Ioo τ (τ + T)) :
    HasDerivAt w (remainderMildSolDeriv hℓ β γ v w t) t := by
  have hvw : ContinuousOn (fun s ↦ v s + w s) (Set.Icc τ (τ + T)) := hv.add hw.1
  have hD := duhamelInt_hasDerivAt (β := β) (γ := γ) (a := τ) (b := τ + T)
    ⟨le_rfl, (ht.1.trans ht.2).le⟩ ht (continuousOn_bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) hvw)
  have hsub := ((hasDerivAt_semigroup_sub β γ ℓ τ t w₀).sub hD).congr_of_eventuallyEq <| by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hw.2 s (Set.Ioo_subset_Icc_self hs)
  refine hsub.congr_deriv ?_
  rw [remainderMildSolDeriv_apply, hw.2 t (Set.Ioo_subset_Icc_self ht), map_sub]; abel

theorem IsRemainderMildSol.hasDerivAt {ℓ : ℝ} {hℓ : 0 ≤ ℓ} {β γ t : ℝ} {v w : ℝ → HPerZero ℓ}
    (hw : IsRemainderMildSol hℓ β γ v w) (hv : ContinuousOn v (Set.Ici 0)) (ht : 0 < t) :
    HasDerivAt w (remainderMildSolDeriv hℓ β γ v w t) t :=
  (hw.toOn (τ := 0) (T := t + 1) hv le_rfl).hasDerivAt (hv.mono fun _ hs ↦ hs.1) ⟨ht, by linarith⟩

/-- Unconditional uniqueness of remainder mild solutions on $[\tau, \tau + T]$. -/
theorem isRemainderMildSolOn_unique {ℓ : ℝ} {hℓ : 0 ≤ ℓ} {β γ τ T : ℝ} (hT : 0 ≤ T)
    {w₀ : HPerZero ℓ} {v : ℝ → HPerZero ℓ} (hv : ContinuousOn v (Set.Icc τ (τ + T)))
    {w₁ w₂ : ℝ → HPerZero ℓ} (hw₁ : IsRemainderMildSolOn hℓ β γ τ T w₀ v w₁)
    (hw₂ : IsRemainderMildSolOn hℓ β γ τ T w₀ v w₂) :
    ∀ t ∈ Set.Icc τ (τ + T), w₁ t = w₂ t := by
  refine eq_on_Icc_of_shifted_nonlin (hp := le_rfl) (hℓ := kimKwakExp_two_le hℓ) β γ hT hv hw₁.1
    hw₂.1 fun t ht ↦ ?_
  have hsub : Set.Icc τ t ⊆ Set.Icc τ (τ + T) := Set.Icc_subset_Icc_right ht.2
  have hN₁ : ContinuousOn (fun s ↦ bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) (v s + w₁ s))
      (Set.Icc τ t) := continuousOn_bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ)
    ((hv.mono hsub).add (hw₁.1.mono hsub))
  have hN₂ : ContinuousOn (fun s ↦ bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) (v s + w₂ s))
      (Set.Icc τ t) := continuousOn_bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ)
    ((hv.mono hsub).add (hw₂.1.mono hsub))
  rw [hw₁.2 t ht, hw₂.2 t ht, sub_sub_sub_cancel_left, ← duhamelInt_sub ht.1 hN₂ hN₁]

/-- Unconditional uniqueness of global remainder mild solutions on $[0, \infty)$. -/
theorem isRemainderMildSol_unique {ℓ : ℝ} {hℓ : 0 ≤ ℓ} {β γ : ℝ} {v : ℝ → HPerZero ℓ}
    (hv : ContinuousOn v (Set.Ici 0)) {w₁ w₂ : ℝ → HPerZero ℓ}
    (hw₁ : IsRemainderMildSol hℓ β γ v w₁) (hw₂ : IsRemainderMildSol hℓ β γ v w₂) :
    ∀ t : ℝ, 0 ≤ t → w₁ t = w₂ t := fun t ht ↦
  isRemainderMildSolOn_unique ht (hv.mono fun _ hs ↦ hs.1)
    (by simpa only [hw₁.at_zero] using hw₁.toOn (τ := 0) (T := t) hv le_rfl)
    (by simpa only [hw₂.at_zero] using hw₂.toOn (τ := 0) (T := t) hv le_rfl) t ⟨ht, by linarith⟩

/-- Exact equivalence between BBM mild solutions $u = v + w$ on $[\tau, \tau + T]$ and remainder
mild solutions $w$. -/
theorem isBBMMildSolOn_iff_remainder {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {β γ τ T : ℝ}
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) (ϕ : HPerZero ℓ) (w₀ : HPerZero ℓ)
    {f : ℝ → HPerZero (ℓ - 2)} (hf : ContinuousOn f (Set.Icc 0 (τ + T))) (w : ℝ → HPerZero ℓ) :
    IsBBMMildSolOn hℓ β γ τ T (linearMildSol β γ ℓ ϕ f τ + w₀) f
        (fun t ↦ linearMildSol β γ ℓ ϕ f t + w t) ↔
      IsRemainderMildSolOn hℓ β γ τ T w₀ (linearMildSol β γ ℓ ϕ f) w := by
  let v := linearMildSol β γ ℓ ϕ f
  have hv_c : ContinuousOn v (Set.Icc τ (τ + T)) :=
    (linearMildSol_continuousOn (by linarith) ϕ hf).mono (Set.Icc_subset_Icc_left hτ)
  have hc_iff : ContinuousOn (fun t ↦ v t + w t) (Set.Icc τ (τ + T)) ↔
      ContinuousOn w (Set.Icc τ (τ + T)) :=
    ⟨fun h ↦ (h.sub hv_c).congr fun t _ ↦ by simp, fun hw ↦ hv_c.add hw⟩
  have hpt (hcu : ContinuousOn (fun t ↦ v t + w t) (Set.Icc τ (τ + T))) (t : ℝ)
      (ht : t ∈ Set.Icc τ (τ + T)) :
      (v t + w t = bbmSemigroupOp β γ ℓ (t - τ) (v τ + w₀) +
        duhamelInt β γ ℓ τ (fun s ↦ invHelmholtzSubTwo ℓ (f s) -
          bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) (v s + w s)) t) ↔
      (w t = bbmSemigroupOp β γ ℓ (t - τ) w₀ -
        duhamelInt β γ ℓ τ (fun s ↦ bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) (v s + w s)) t) := by
    have hv_sp : v t = bbmSemigroupOp β γ ℓ (t - τ) (v τ) +
        duhamelInt β γ ℓ τ (fun s ↦ invHelmholtzSubTwo ℓ (f s)) t :=
      linearMildSol_split (β := β) (γ := γ) hτ ht.1 ϕ (hf.mono (Set.Icc_subset_Icc_right ht.2))
    rw [map_add, duhamelInt_sub ht.1
      (continuousOn_invHelmholtzSubTwo (hf.mono (Set.Icc_subset_Icc hτ ht.2)))
      (continuousOn_bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ)
        (hcu.mono (Set.Icc_subset_Icc_right ht.2))), hv_sp]
    exact ⟨fun h ↦ eq_of_sub_eq_zero (by rw [← sub_eq_zero.2 h]; abel),
      fun h ↦ eq_of_sub_eq_zero (by rw [h]; abel)⟩
  exact ⟨fun ⟨hcu, heq⟩ ↦ ⟨hc_iff.1 hcu, fun t ht ↦ (hpt hcu t ht).1 (heq t ht)⟩,
    fun ⟨hcw, heq⟩ ↦ ⟨hc_iff.2 hcw, fun t ht ↦ (hpt (hc_iff.2 hcw) t ht).2 (heq t ht)⟩⟩

/-- Exact global equivalence between BBM mild solutions $u = v + w$ on $[0, \infty)$ and global
remainder mild solutions $w$. -/
theorem isBBMMildSol_iff_remainder {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {β γ : ℝ} (ϕ : HPerZero ℓ)
    {f : ℝ → HPerZero (ℓ - 2)} (hf : ContinuousOn f (Set.Ici 0)) (w : ℝ → HPerZero ℓ) :
    IsBBMMildSol hℓ β γ ϕ f (fun t ↦ linearMildSol β γ ℓ ϕ f t + w t) ↔
      IsRemainderMildSol hℓ β γ (linearMildSol β γ ℓ ϕ f) w := by
  let v := linearMildSol β γ ℓ ϕ f
  have hv_c : ContinuousOn v (Set.Ici 0) := linearMildSol_continuousOn_Ici ϕ hf
  have hc_iff : ContinuousOn (fun t ↦ v t + w t) (Set.Ici 0) ↔ ContinuousOn w (Set.Ici 0) :=
    ⟨fun h ↦ (h.sub hv_c).congr fun t _ ↦ by simp, fun hw ↦ hv_c.add hw⟩
  have hpt (hcu : ContinuousOn (fun t ↦ v t + w t) (Set.Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
      (v t + w t = bbmSemigroupOp β γ ℓ t ϕ +
        duhamelInt β γ ℓ 0 (fun s ↦ invHelmholtzSubTwo ℓ (f s) -
          bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) (v s + w s)) t) ↔
      (w t = -duhamelInt β γ ℓ 0
        (fun s ↦ bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) (v s + w s)) t) := by
    have h0t : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0 := fun _ hs ↦ hs.1
    rw [duhamelInt_sub ht (continuousOn_invHelmholtzSubTwo (hf.mono h0t))
      (continuousOn_bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) (hcu.mono h0t)),
      show v t = bbmSemigroupOp β γ ℓ t ϕ +
        duhamelInt β γ ℓ 0 (fun s ↦ invHelmholtzSubTwo ℓ (f s)) t from
          congr_fun (linearMildSol_def β γ ℓ ϕ f) t]
    exact ⟨fun h ↦ eq_of_sub_eq_zero (by rw [← sub_eq_zero.2 h]; abel),
      fun h ↦ eq_of_sub_eq_zero (by rw [h]; abel)⟩
  exact ⟨fun ⟨hcu, heq⟩ ↦ ⟨hc_iff.1 hcu, fun t ht ↦ (hpt hcu t ht).1 (heq t ht)⟩,
    fun ⟨hcw, heq⟩ ↦ ⟨hc_iff.2 hcw, fun t ht ↦ (hpt (hc_iff.2 hcw) t ht).2 (heq t ht)⟩⟩

/-- Space-time $Y_{\tau,T}$ estimate for `remainderMildSolDeriv`. -/
theorem yNorm_remainderMildSolDeriv_le {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (β γ : ℝ) {τ T : ℝ} (hT : 0 ≤ T)
    {v w : ℝ → HPerZero ℓ} (hv : ContinuousOn v (Set.Icc τ (τ + T)))
    (hw : ContinuousOn w (Set.Icc τ (τ + T))) :
    yNorm τ T (remainderMildSolDeriv hℓ β γ v w) ≤
      (|β| + |γ| + 1) * yNorm τ T w +
        kimKwakConst 2 le_rfl (kimKwakExp_two_le hℓ) * (yNorm τ T v + yNorm τ T w) ^ 2 := by
  have hvw : ContinuousOn (fun s ↦ v s + w s) (Set.Icc τ (τ + T)) := hv.add hw
  have h1 := yNorm_bbmNonlin_le 2 le_rfl (kimKwakExp_two_le hℓ) τ T hvw
  rw [show (2 : ℕ) = (2 : ℝ) by norm_num, mul_div_cancel_left₀ _ two_ne_zero] at h1
  rw [remainderMildSolDeriv_def]
  exact (yNorm_sub_le ((bbmLinearOp β γ ℓ).continuous.comp_continuousOn hw)
    (continuousOn_bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) hvw)).trans <|
    add_le_add (yNorm_bbmLinearOp_le hT hw) <| h1.trans <| mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (yNorm_nonneg _ _ _) (yNorm_add_le hv hw) 2)
      (kimKwakConst_pos 2 le_rfl (kimKwakExp_two_le hℓ)).le

end DuhamelAndMildSolutions

/-! ### Section 2: Contraction Engine and Grid Stitching -/

section ContractionEngine

/-- Semigroup $Y_{\tau,T}$-norm constant $1 + (2\omega)^{-1/2}$. -/
abbrev bbmSemigroupConst (β γ : ℝ) : ℝ := 1 + 1 / Real.sqrt (2 * bbmDecayRate β γ)

/-- Positivity of `bbmSemigroupConst` strictly above $1$. -/
theorem bbmSemigroupConst_gt_one {β γ : ℝ} (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) :
    1 < bbmSemigroupConst β γ := by
  have hω := bbmDecayRate_pos hγ
  linarith [show 0 < 1 / Real.sqrt (2 * bbmDecayRate β γ) by positivity]

/-- Combined Duhamel-nonlinearity constant in $Y_{\tau,T}$. -/
abbrev bbmDuhamelNonlinConst (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (β γ : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * bbmDecayRate β γ) + 1 / bbmDecayRate β γ) * (2 * kimKwakConst p hp hℓ)

/-- Strict positivity of `bbmDuhamelNonlinConst`. -/
theorem bbmDuhamelNonlinConst_pos (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) {β γ : ℝ}
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) : 0 < bbmDuhamelNonlinConst p hp hℓ β γ := by
  have hω := bbmDecayRate_pos hγ; have hK := kimKwakConst_pos p hp hℓ; positivity

/-- The real-valued subspace $\{u \in H^\ell_{\mathrm{per},0} : u \text{ is real}\}$ is closed. -/
theorem isClosed_isReal (ℓ : ℝ) : IsClosed {u : HPerZero ℓ | u.IsReal} := by
  have hset : {u : HPerZero ℓ | u.IsReal} = ⋂ k : ℤ,
      {u : HPerZero ℓ | (HPer.coeffCLM (ℓ := ℓ) (-k)) u.1 = star ((HPer.coeffCLM k) u.1)} := by
    ext u; simp [HPerZero.isReal_iff]
  rw [hset]
  exact isClosed_iInter fun k ↦ isClosed_eq
    ((HPer.coeffCLM (-k)).continuous.comp continuous_subtype_val)
    (continuous_star.comp ((HPer.coeffCLM k).continuous.comp continuous_subtype_val))

/-- $Y_{\tau,T}$ estimate for the Duhamel integral of the power nonlinearity `bbmNonlin`. -/
theorem yNorm_duhamelInt_bbmNonlin_le {p : ℕ} (hp : 2 ≤ p) {β γ ℓ τ T : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ)
    (hT : 0 ≤ T) {u : ℝ → HPerZero ℓ} (hu : ContinuousOn u (Set.Icc τ (τ + T))) :
    yNorm τ T (duhamelInt β γ ℓ τ (fun s ↦ bbmNonlin p hp hℓ (u s))) ≤
      bbmDuhamelNonlinConst p hp hℓ β γ * yNorm τ T u ^ p := by
  have hω := bbmDecayRate_pos hγ
  have hdiv : 2 * kimKwakConst p hp hℓ / (p : ℝ) ≤ 2 * kimKwakConst p hp hℓ :=
    div_le_self (by linarith [kimKwakConst_pos p hp hℓ]) (by exact_mod_cast (by omega : 1 ≤ p))
  exact ((yNorm_duhamelInt_le hγ hT (continuousOn_bbmNonlin p hp hℓ hu)).trans
    (mul_le_mul_of_nonneg_left ((l2NormIcc_le_yNorm _ _ _).trans
      ((yNorm_bbmNonlin_le p hp hℓ τ T hu).trans
        (mul_le_mul_of_nonneg_right hdiv (pow_nonneg (yNorm_nonneg _ _ _) p))))
      (by positivity))).trans_eq (by ring)

/-- $Y_{\tau,T}$ difference estimate for the Duhamel integral of `bbmNonlin`. -/
theorem yNorm_duhamelInt_bbmNonlin_sub_le {p : ℕ} (hp : 2 ≤ p) {β γ ℓ τ T : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ)
    (hT : 0 ≤ T) {u v : ℝ → HPerZero ℓ}
    (hu : ContinuousOn u (Set.Icc τ (τ + T))) (hv : ContinuousOn v (Set.Icc τ (τ + T))) :
    yNorm τ T (fun t ↦ duhamelInt β γ ℓ τ (fun s ↦ bbmNonlin p hp hℓ (u s)) t -
        duhamelInt β γ ℓ τ (fun s ↦ bbmNonlin p hp hℓ (v s)) t) ≤
      bbmDuhamelNonlinConst p hp hℓ β γ * max (yNorm τ T u) (yNorm τ T v) ^ (p - 1) *
        yNorm τ T (fun s ↦ u s - v s) := by
  have hω := bbmDecayRate_pos hγ
  rw [yNorm_congr fun t ht ↦ (duhamelInt_sub ht.1
    (continuousOn_bbmNonlin p hp hℓ (hu.mono (Set.Icc_subset_Icc_right ht.2)))
    (continuousOn_bbmNonlin p hp hℓ (hv.mono (Set.Icc_subset_Icc_right ht.2)))).symm]
  exact ((yNorm_duhamelInt_le (β := β) (γ := γ) hγ hT
    ((continuousOn_bbmNonlin p hp hℓ hu).sub (continuousOn_bbmNonlin p hp hℓ hv))).trans
      (mul_le_mul_of_nonneg_left ((l2NormIcc_le_yNorm _ _ _).trans
        (yNorm_bbmNonlin_sub_le p hp hℓ τ T hu hv)) (by positivity))).trans_eq (by ring)

/-- Banach fixed-point existence in $Y_{\tau,T}$ for shifted nonlinear Duhamel equations. -/
theorem exists_shifted_nonlin_fixedPoint {p : ℕ} (hp : 2 ≤ p) {β γ ℓ τ T R : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ)
    (hT : 0 ≤ T) (hR : 0 ≤ R) {h shift : ℝ → HPerZero ℓ}
    (hh : ContinuousOn h (Set.Icc τ (τ + T))) (hsh : ContinuousOn shift (Set.Icc τ (τ + T)))
    (hself : yNorm τ T h + bbmDuhamelNonlinConst p hp hℓ β γ * (yNorm τ T shift + R) ^ p ≤ R)
    (hcontr_bd : bbmDuhamelNonlinConst p hp hℓ β γ * (yNorm τ T shift + R) ^ (p - 1) ≤ 1 / 2) :
    ∃ u : ℝ → HPerZero ℓ, ContinuousOn u (Set.Icc τ (τ + T)) ∧
      (∀ t ∈ Set.Icc τ (τ + T), u t = h t -
        duhamelInt β γ ℓ τ (fun s ↦ bbmNonlin p hp hℓ (shift s + u s)) t) ∧
      yNorm τ T u ≤ R ∧
      ((∀ t ∈ Set.Icc τ (τ + T), (h t).IsReal) → (∀ t ∈ Set.Icc τ (τ + T), (shift t).IsReal) →
        ∀ t ∈ Set.Icc τ (τ + T), (u t).IsReal) := by
  have hCN_pos := bbmDuhamelNonlinConst_pos p hp hℓ hγ
  have hsum_c (q : YSpace τ T (HPerZero ℓ)) :
      ContinuousOn (fun s ↦ shift s + q.extend s) (Set.Icc τ (τ + T)) :=
    hsh.add q.continuousOn_extend
  let ΦFun (q : YSpace τ T (HPerZero ℓ)) (t : ℝ) : HPerZero ℓ :=
    h t - duhamelInt β γ ℓ τ (fun s ↦ bbmNonlin p hp hℓ (shift s + q.extend s)) t
  have hΦ_c (q : YSpace τ T (HPerZero ℓ)) : ContinuousOn (ΦFun q) (Set.Icc τ (τ + T)) :=
    hh.sub (duhamelInt_continuousOn hT (continuousOn_bbmNonlin p hp hℓ (hsum_c q)))
  let Φ (q : YSpace τ T (HPerZero ℓ)) : YSpace τ T (HPerZero ℓ) := YSpace.ofContinuousOn (hΦ_c q)
  set s := Metric.closedBall (0 : YSpace τ T (HPerZero ℓ)) R
  have hmap : MapsTo Φ s s := fun q hq ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hq ⊢; rw [YSpace.norm_ofContinuousOn]
    have hsum_le : yNorm τ T (fun s ↦ shift s + q.extend s) ≤ yNorm τ T shift + R :=
      (yNorm_add_le hsh q.continuousOn_extend).trans
        (add_le_add le_rfl (by rw [← YSpace.norm_eq q]; exact hq))
    have hN := (yNorm_duhamelInt_bbmNonlin_le hp hℓ hγ hT (hsum_c q)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (yNorm_nonneg _ _ _) hsum_le p) hCN_pos.le)
    exact ((yNorm_sub_le hh (duhamelInt_continuousOn (β := β) (γ := γ) hT
      (continuousOn_bbmNonlin p hp hℓ (hsum_c q)))).trans (add_le_add le_rfl hN)).trans hself
  have hcw : ContractingWith (1 / 2 : ℝ≥0) (hmap.restrict Φ s s) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    change dist (Φ x.1) (Φ y.1) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x.1 y.1
    have hx : ‖x.1‖ ≤ R := by simpa only [s, Metric.mem_closedBall, dist_zero_right] using x.2
    have hy : ‖y.1‖ ≤ R := by simpa only [s, Metric.mem_closedBall, dist_zero_right] using y.2
    have hext : ∀ t ∈ Set.Icc τ (τ + T), (Φ x.1 - Φ y.1).extend t =
        duhamelInt β γ ℓ τ (fun r ↦ bbmNonlin p hp hℓ (shift r + y.1.extend r)) t -
          duhamelInt β γ ℓ τ (fun r ↦ bbmNonlin p hp hℓ (shift r + x.1.extend r)) t := fun t ht ↦ by
      rw [YSpace.extend_of_mem _ ht, YSpace.toContinuousMap_sub, ContinuousMap.sub_apply]
      dsimp only [Φ]; rw [YSpace.ofContinuousOn_apply, YSpace.ofContinuousOn_apply]
      dsimp only [ΦFun]; abel
    rw [dist_eq_norm, dist_eq_norm, YSpace.norm_eq, yNorm_congr hext,
      show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]
    have hsub := yNorm_duhamelInt_bbmNonlin_sub_le hp hℓ hγ hT (hsum_c y.1) (hsum_c x.1)
    have hdiff_eq : yNorm τ T (fun r ↦ (shift r + y.1.extend r) - (shift r + x.1.extend r)) =
        ‖x.1 - y.1‖ := by
      rw [norm_sub_rev, YSpace.norm_eq]
      exact yNorm_congr fun r hr ↦ by
        rw [add_sub_add_left_eq_sub, YSpace.extend_of_mem y.1 hr, YSpace.extend_of_mem x.1 hr,
          YSpace.extend_of_mem (y.1 - x.1) hr, YSpace.toContinuousMap_sub, ContinuousMap.sub_apply]
    rw [hdiff_eq] at hsub
    have hmax : max (yNorm τ T (fun r ↦ shift r + y.1.extend r))
        (yNorm τ T (fun r ↦ shift r + x.1.extend r)) ≤ yNorm τ T shift + R :=
      max_le ((yNorm_add_le hsh y.1.continuousOn_extend).trans
          (add_le_add le_rfl (by rwa [← YSpace.norm_eq y.1])))
        ((yNorm_add_le hsh x.1.continuousOn_extend).trans
          (add_le_add le_rfl (by rwa [← YSpace.norm_eq x.1])))
    exact hsub.trans <| mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_of_le_left (yNorm_nonneg _ _ _)) hmax (p - 1)) hCN_pos.le).trans
        hcontr_bd) (norm_nonneg _)
  obtain ⟨q, hqs, hfix, htend, _⟩ := hcw.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    hmap (Metric.mem_closedBall_self hR) (edist_ne_top _ _)
  rw [Metric.mem_closedBall, dist_zero_right] at hqs
  refine ⟨q.extend, q.continuousOn_extend, fun t ht ↦ ?_, by rwa [← YSpace.norm_eq q],
    fun hh_r hsh_r t ht ↦ ?_⟩
  · have hqt := congrArg (fun z : YSpace τ T (HPerZero ℓ) ↦ z.toContinuousMap ⟨t, ht⟩) hfix.symm
    rw [YSpace.extend_of_mem q ht]; dsimp only [Φ] at hqt; rwa [YSpace.ofContinuousOn_apply] at hqt
  · have hind : ∀ n : ℕ, Φ^[n] 0 ∈ s ∧ ∀ r, ((Φ^[n] 0).toContinuousMap r).IsReal := fun n ↦ by
      induction n with
      | zero => exact ⟨Metric.mem_closedBall_self hR, fun _ ↦ HPerZero.isReal_zero⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']; refine ⟨hmap ih.1, fun r ↦ ?_⟩
        dsimp only [Φ]; rw [YSpace.ofContinuousOn_apply]; dsimp only [ΦFun]
        refine (hh_r r.1 r.2).sub <| duhamelInt_isReal r.2.1
          ((continuousOn_bbmNonlin p hp hℓ (hsum_c _)).mono (Set.Icc_subset_Icc_right r.2.2))
          fun r' hr' ↦ ?_
        have hr'_m : r' ∈ Set.Icc τ (τ + T) := ⟨hr'.1, hr'.2.trans r.2.2⟩
        rw [YSpace.extend_of_mem _ hr'_m]
        exact bbmNonlin_isReal p hp hℓ ((hsh_r r' hr'_m).add (ih.2 ⟨r', hr'_m⟩))
    have heval : Continuous (fun z : YSpace τ T (HPerZero ℓ) ↦ z.toContinuousMap ⟨t, ht⟩) :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun z₁ z₂ ↦ by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
        simpa only [YSpace.toContinuousMap_sub, ContinuousMap.sub_apply] using
          YSpace.eval_norm_le (z₁ - z₂) ⟨t, ht⟩).continuous
    rw [YSpace.extend_of_mem q ht]
    exact (isClosed_isReal ℓ).mem_of_tendsto (heval.continuousAt.tendsto.comp htend)
      (Filter.Eventually.of_forall fun n ↦ (hind n).2 ⟨t, ht⟩)

/-- Uniform $Y_{\tau,T}$ bound on all $\tau \ge 0$ from a uniform bound on the $T$-grid
$[kT, (k + 1)T]$. -/
theorem yNorm_le_of_grid {E : Type*} [NormedAddCommGroup E] {T B : ℝ} (hT : 0 < T)
    (hB : 0 ≤ B) {u : ℝ → E} (hu : ContinuousOn u (Set.Ici 0))
    (hgrid : ∀ k : ℕ, yNorm ((k : ℝ) * T) T u ≤ B) :
    ∀ τ : ℝ, 0 ≤ τ → yNorm τ T u ≤ 3 * B := fun τ hτ ↦ by
  set k : ℕ := Nat.floor (τ / T)
  have hk_le : (k : ℝ) * T ≤ τ := (le_div_iff₀ hT).1 (Nat.floor_le (div_nonneg hτ hT.le))
  have hk_lt : τ < ((k + 1 : ℕ) : ℝ) * T := (div_lt_iff₀ hT).1 <| by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (τ / T)
  have h1 : (k : ℝ) * T + T = ((k + 1 : ℕ) : ℝ) * T := by push_cast; ring
  have h2 : ((k + 1 : ℕ) : ℝ) * T + T = ((k + 2 : ℕ) : ℝ) * T := by push_cast; ring
  have hk0 : (0 : ℝ) ≤ (k : ℝ) * T := by positivity
  have hk10 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * T := by positivity
  have hsup : supNormIcc τ T u ≤ B := supNormIcc_le hB fun s hs ↦ by
    rcases le_total s (((k + 1 : ℕ) : ℝ) * T) with hsl | hsr
    · exact (norm_le_yNorm (hu.mono fun _ hr ↦ hk0.trans hr.1)
        ⟨hk_le.trans hs.1, by rwa [h1]⟩).trans (hgrid k)
    · exact (norm_le_yNorm (hu.mono fun _ hr ↦ hk10.trans hr.1)
        ⟨hsr, by rw [h2]; linarith [hs.2, hk_lt]⟩).trans (hgrid (k + 1))
  have hl2 : l2NormIcc τ T u ≤ 2 * B := by
    refine (pow_le_pow_iff_left₀ (l2NormIcc_nonneg _ _ _) (by positivity) two_ne_zero).1 ?_
    rw [l2NormIcc_sq]
    have hu_big : ContinuousOn u (Set.Icc ((k : ℝ) * T) (((k + 2 : ℕ) : ℝ) * T)) :=
      hu.mono fun _ hr ↦ hk0.trans hr.1
    have hmono : ∫ s in Set.Icc τ (τ + T), ‖u s‖ ^ 2 ≤
        ∫ s in Set.Icc ((k : ℝ) * T) (((k + 2 : ℕ) : ℝ) * T), ‖u s‖ ^ 2 :=
      setIntegral_mono_set (hu_big.norm.pow 2).integrableOn_Icc
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall (Set.Icc_subset_Icc hk_le (by linarith [hk_lt, h2])))
    have hsplit : ∫ s in Set.Icc ((k : ℝ) * T) (((k + 2 : ℕ) : ℝ) * T), ‖u s‖ ^ 2 =
        l2NormIcc ((k : ℝ) * T) T u ^ 2 + l2NormIcc (((k + 1 : ℕ) : ℝ) * T) T u ^ 2 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [h1, h2]),
        l2NormIcc_sq_eq_intervalIntegral hT.le, l2NormIcc_sq_eq_intervalIntegral hT.le, h1, h2]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (((hu_big.mono (Set.Icc_subset_Icc_right (by linarith [h2]))).norm.pow
          2).intervalIntegrable_of_Icc (by linarith [h1]))
        (((hu_big.mono (Set.Icc_subset_Icc_left (by linarith [h1]))).norm.pow
          2).intervalIntegrable_of_Icc (by linarith [h2]))).symm
    have ha := pow_le_pow_left₀ (l2NormIcc_nonneg _ _ _)
      ((l2NormIcc_le_yNorm _ _ _).trans (hgrid k)) 2
    have hb := pow_le_pow_left₀ (l2NormIcc_nonneg _ _ _)
      ((l2NormIcc_le_yNorm _ _ _).trans (hgrid (k + 1))) 2
    nlinarith [hmono.trans_eq hsplit, sq_nonneg B]
  rw [yNorm_def]; linarith

/-- Stitching local Duhamel solutions on grid intervals $[kT, (k + 1)T]$ into a global mild
solution on $[0, \infty)$ with uniform $Y_{\tau,T}$ bound and reality propagation. -/
theorem stitch_grid_duhamel {β γ ℓ T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    (P : HPerZero ℓ → Prop) (RProp : Prop) (u_init : HPerZero ℓ) (hu_init : P u_init)
    (G : ℝ → HPerZero ℓ → HPerZero ℓ)
    (hG_cont : ∀ {a b : ℝ} {u : ℝ → HPerZero ℓ}, 0 ≤ a →
      ContinuousOn u (Set.Icc a b) → ContinuousOn (fun s ↦ G s (u s)) (Set.Icc a b))
    (hstep : ∀ (k : ℕ) (u₀ : HPerZero ℓ), P u₀ →
      ∃ u_loc : ℝ → HPerZero ℓ, ContinuousOn u_loc (Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T)) ∧
        (∀ t ∈ Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T), u_loc t =
          bbmSemigroupOp β γ ℓ (t - (k : ℝ) * T) u₀ +
            duhamelInt β γ ℓ ((k : ℝ) * T) (fun s ↦ G s (u_loc s)) t) ∧
        yNorm ((k : ℝ) * T) T u_loc ≤ B ∧ P (u_loc (((k + 1 : ℕ) : ℝ) * T)) ∧
        (u₀.IsReal → RProp →
          ∀ t ∈ Set.Icc ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T), (u_loc t).IsReal)) :
    ∃ u : ℝ → HPerZero ℓ, ContinuousOn u (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t →
        u t = bbmSemigroupOp β γ ℓ t u_init + duhamelInt β γ ℓ 0 (fun s ↦ G s (u s)) t) ∧
      (∀ τ : ℝ, 0 ≤ τ → yNorm τ T u ≤ 3 * B) ∧
      (u_init.IsReal → RProp → ∀ t : ℝ, 0 ≤ t → (u t).IsReal) := by
  let State := {u₀ : HPerZero ℓ // P u₀}
  let seq : ℕ → State := Nat.rec ⟨u_init, hu_init⟩ fun k s ↦
    ⟨(hstep k s.1 s.2).choose (((k + 1 : ℕ) : ℝ) * T), (hstep k s.1 s.2).choose_spec.2.2.2.1⟩
  let piece (k : ℕ) : ℝ → HPerZero ℓ := (hstep k (seq k).1 (seq k).2).choose
  have hp_c (k : ℕ) : ContinuousOn (piece k) (Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T)) :=
    (hstep k (seq k).1 (seq k).2).choose_spec.1
  have hp_eq (k : ℕ) : ∀ t ∈ Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T),
      piece k t = bbmSemigroupOp β γ ℓ (t - (k : ℝ) * T) (seq k).1 +
        duhamelInt β γ ℓ ((k : ℝ) * T) (fun s ↦ G s (piece k s)) t :=
    (hstep k (seq k).1 (seq k).2).choose_spec.2.1
  have hp_bd (k : ℕ) : yNorm ((k : ℝ) * T) T (piece k) ≤ B :=
    (hstep k (seq k).1 (seq k).2).choose_spec.2.2.1
  have hp_real (k : ℕ) : (seq k).1.IsReal → RProp →
      ∀ t ∈ Set.Icc ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T), (piece k t).IsReal :=
    (hstep k (seq k).1 (seq k).2).choose_spec.2.2.2.2
  have hp_left (k : ℕ) : piece k ((k : ℝ) * T) = (seq k).1 := by
    simpa only [sub_self, bbmSemigroupOp_zero_apply, duhamelInt_self, add_zero] using
      hp_eq k ((k : ℝ) * T) ⟨le_rfl, by linarith⟩
  let u : ℝ → HPerZero ℓ := fun t ↦ piece (Nat.floor (t / T)) t
  have hfl_lt (t : ℝ) : t < ((Nat.floor (t / T) + 1 : ℕ) : ℝ) * T := (div_lt_iff₀ hT).1 <| by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t / T)
  have hu_eq (k : ℕ) (t : ℝ) (ht : t ∈ Set.Icc ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T)) :
      u t = piece k t := by
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · have hfl : Nat.floor (t / T) = k :=
        (Nat.floor_eq_iff (div_nonneg ((by positivity : (0 : ℝ) ≤ (k : ℝ) * T).trans ht.1) hT.le)).2
          ⟨(le_div_iff₀ hT).2 ht.1,
            (div_lt_iff₀ hT).2 (by simpa only [Nat.cast_add, Nat.cast_one] using hlt)⟩
      dsimp only [u]; rw [hfl]
    · have hfl : Nat.floor ((((k + 1 : ℕ) : ℝ) * T) / T) = k + 1 := by
        rw [mul_div_cancel_right₀ _ hT.ne', Nat.floor_natCast]
      dsimp only [u]; rw [hfl, hp_left (k + 1)]
  have hu_Icc : ∀ N : ℕ, ContinuousOn u (Set.Icc 0 ((N : ℝ) * T)) := fun N ↦ by
    induction N with
    | zero => simpa only [Nat.cast_zero, zero_mul, Set.Icc_self] using continuousOn_singleton u 0
    | succ N ih =>
      have hge : (N : ℝ) * T + T = ((N + 1 : ℕ) : ℝ) * T := by push_cast; ring
      have hU : Set.Icc (0 : ℝ) ((N : ℝ) * T) ∪ Set.Icc ((N : ℝ) * T) (((N + 1 : ℕ) : ℝ) * T) =
          Set.Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * T) :=
        Set.Icc_union_Icc_eq_Icc (by positivity) (by linarith)
      have hgrid : ContinuousOn u (Set.Icc ((N : ℝ) * T) (((N + 1 : ℕ) : ℝ) * T)) :=
        ((hp_c N).congr fun t ht ↦ hu_eq N t (by rwa [hge] at ht)).mono (by rw [hge])
      rw [← hU]; exact ih.union_of_isClosed hgrid isClosed_Icc isClosed_Icc
  have hu_cont : ContinuousOn u (Set.Ici 0) :=
    continuousOn_Ici_of_Icc_cover fun t _ ↦ ⟨_, hfl_lt t, hu_Icc _⟩
  have hu_duh_N : ∀ N : ℕ, ∀ t ∈ Set.Icc 0 ((N : ℝ) * T),
      u t = bbmSemigroupOp β γ ℓ t u_init + duhamelInt β γ ℓ 0 (fun s ↦ G s (u s)) t := fun N ↦ by
    induction N with
    | zero =>
      intro t ht; have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1; subst ht0
      rw [bbmSemigroupOp_zero_apply, duhamelInt_self, add_zero,
        hu_eq 0 0 ⟨by simp, by positivity⟩, show (0 : ℝ) = (0 : ℕ) * T by simp, hp_left 0]; rfl
    | succ N ih =>
      intro t ht; rcases le_total t ((N : ℝ) * T) with hle | hge
      · exact ih t ⟨ht.1, hle⟩
      · have hend : (N : ℝ) * T + T = ((N + 1 : ℕ) : ℝ) * T := by push_cast; ring
        have hloc := hp_eq N t (by rw [hend]; exact ⟨hge, ht.2⟩)
        have hcongr : duhamelInt β γ ℓ ((N : ℝ) * T) (fun s ↦ G s (piece N s)) t =
            duhamelInt β γ ℓ ((N : ℝ) * T) (fun s ↦ G s (u s)) t :=
          duhamelInt_congr hge fun s hs ↦ by rw [hu_eq N s ⟨hs.1, hs.2.trans ht.2⟩]
        rw [← hu_eq N t ⟨hge, ht.2⟩,
          show (seq N).1 = u ((N : ℝ) * T) by
            rw [hu_eq N ((N : ℝ) * T) ⟨le_rfl, by linarith⟩, hp_left N],
          ih ((N : ℝ) * T) ⟨by positivity, le_rfl⟩, map_add, ← bbmSemigroupOp_add_apply,
          show t - (N : ℝ) * T + (N : ℝ) * T = t by ring, hcongr] at hloc
        rw [hloc, duhamelInt_split (by positivity : (0 : ℝ) ≤ (N : ℝ) * T) hge
          (hG_cont le_rfl (hu_cont.mono fun _ hs ↦ hs.1)), add_assoc]
  refine ⟨u, hu_cont, fun t ht ↦ hu_duh_N _ t ⟨ht, (hfl_lt t).le⟩,
    yNorm_le_of_grid (B := B) hT hB hu_cont fun k ↦ by
      rw [yNorm_congr fun s hs ↦ hu_eq k s
        (by rwa [show (k : ℝ) * T + T = ((k + 1 : ℕ) : ℝ) * T by push_cast; ring] at hs)]
      exact hp_bd k,
    fun hinit_r hR t ht ↦ ?_⟩
  have hseq_r : ∀ k : ℕ, (seq k).1.IsReal := fun k ↦ by
    induction k with
    | zero => exact hinit_r
    | succ k ih => exact hp_real k ih hR _ ⟨by push_cast; linarith, le_rfl⟩
  set k : ℕ := Nat.floor (t / T)
  have hk_mem : t ∈ Set.Icc ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T) :=
    ⟨(le_div_iff₀ hT).1 (Nat.floor_le (div_nonneg ht hT.le)), (hfl_lt t).le⟩
  rw [hu_eq k t hk_mem]; exact hp_real k (hseq_r k) hR t hk_mem

/-- Local small-data contraction well-posedness for the generalized damped BBM equation on
$[\tau, \tau + T]$ ($p \ge 2$, $\ell \ge (p - 2)/(2p)$), with constants $K > 1$ and $\eta > 0$
independent of both $\tau$ and $T \ge 0$. -/
theorem exists_genBBMMildSolOn_of_small (p : ℕ) (hp : 2 ≤ p) {β γ ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) :
    ∃ K > 1, ∃ η > 0, ∀ (τ T : ℝ), 0 ≤ T →
      ∀ (u₀ : HPerZero ℓ) (f : ℝ → HPerZero (ℓ - 2)), ContinuousOn f (Set.Icc τ (τ + T)) →
        ‖u₀‖ + l2NormIcc τ T f ≤ η → ∃ u : ℝ → HPerZero ℓ,
          IsGenBBMMildSolOn p hp hℓ β γ τ T u₀ f u ∧
          (∀ u', IsGenBBMMildSolOn p hp hℓ β γ τ T u₀ f u' →
            ∀ t ∈ Set.Icc τ (τ + T), u' t = u t) ∧
          yNorm τ T u ≤ K * (‖u₀‖ + l2NormIcc τ T f) ∧
          (u₀.IsReal → (∀ t ∈ Set.Icc τ (τ + T), (f t).IsReal) →
            ∀ t ∈ Set.Icc τ (τ + T), (u t).IsReal) := by
  have hω := bbmDecayRate_pos hγ
  set C_S : ℝ := bbmSemigroupConst β γ
  set C_D : ℝ := 1 / Real.sqrt (2 * bbmDecayRate β γ) + 1 / bbmDecayRate β γ
  set C_lin : ℝ := max C_S C_D
  have hClin_gt : 1 < C_lin := (bbmSemigroupConst_gt_one hγ).trans_le (le_max_left _ _)
  set C_N : ℝ := bbmDuhamelNonlinConst p hp hℓ β γ
  have hCN_pos : 0 < C_N := bbmDuhamelNonlinConst_pos p hp hℓ hγ
  set K : ℝ := 2 * C_lin
  set η : ℝ := min 1 (1 / (2 * C_N)) / K
  refine ⟨K, by dsimp only [K]; linarith, η, by dsimp only [η, K]; positivity,
    fun τ T hT u₀ f hf hsmall ↦ ?_⟩
  set R : ℝ := K * (‖u₀‖ + l2NormIcc τ T f)
  have hR_nn : 0 ≤ R := mul_nonneg (by dsimp only [K]; linarith)
    (add_nonneg (norm_nonneg _) (l2NormIcc_nonneg _ _ _))
  have hR_le : R ≤ min 1 (1 / (2 * C_N)) :=
    (mul_le_mul_of_nonneg_left hsmall (show 0 ≤ K by dsimp only [K]; linarith)).trans_eq
      (mul_div_cancel₀ _ (by dsimp only [K]; linarith))
  have hRp_le : C_N * R ^ (p - 1) ≤ 1 / 2 := by
    have hpow : R ^ (p - 1) ≤ R := by
      simpa only [pow_one] using
        pow_le_pow_of_le_one hR_nn (hR_le.trans (min_le_left _ _)) (by omega : 1 ≤ p - 1)
    calc C_N * R ^ (p - 1) ≤ C_N * R := mul_le_mul_of_nonneg_left hpow hCN_pos.le
      _ ≤ C_N * (1 / (2 * C_N)) :=
          mul_le_mul_of_nonneg_left (hR_le.trans (min_le_right _ _)) hCN_pos.le
      _ = 1 / 2 := by field_simp
  let hLin : ℝ → HPerZero ℓ := fun t ↦
    bbmSemigroupOp β γ ℓ (t - τ) u₀ + duhamelInt β γ ℓ τ (fun s ↦ invHelmholtzSubTwo ℓ (f s)) t
  have hh_c : ContinuousOn hLin (Set.Icc τ (τ + T)) :=
    (continuousOn_semigroup_sub u₀).add
      (duhamelInt_continuousOn hT (continuousOn_invHelmholtzSubTwo hf))
  have hh_y : yNorm τ T hLin ≤ R / 2 := by
    have hIf : yNorm τ T (duhamelInt β γ ℓ τ (fun s ↦ invHelmholtzSubTwo ℓ (f s))) ≤
        C_D * l2NormIcc τ T f := by
      simpa only [l2NormIcc_def, norm_invHelmholtzSubTwo] using
        yNorm_duhamelInt_le (β := β) (γ := γ) hγ hT (continuousOn_invHelmholtzSubTwo hf)
    have htri : yNorm τ T hLin ≤ C_S * ‖u₀‖ + C_D * l2NormIcc τ T f :=
      (yNorm_add_le (continuousOn_semigroup_sub u₀)
        (duhamelInt_continuousOn hT (continuousOn_invHelmholtzSubTwo hf))).trans
          (add_le_add (yNorm_semigroup_le hγ τ hT u₀) hIf)
    have h1 := mul_le_mul_of_nonneg_right (le_max_left C_S C_D) (norm_nonneg u₀)
    have h2 := mul_le_mul_of_nonneg_right (le_max_right C_S C_D) (l2NormIcc_nonneg τ T f)
    dsimp only [R, K, C_lin] at *; linarith
  have hsh0 : yNorm τ T (fun _ : ℝ ↦ (0 : HPerZero ℓ)) = 0 := yNorm_zero τ T
  have hself : yNorm τ T hLin + C_N * (yNorm τ T (fun _ ↦ (0 : HPerZero ℓ)) + R) ^ p ≤ R := by
    rw [hsh0, zero_add, show R ^ p = R ^ (p - 1) * R by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)], ← mul_assoc]
    linarith [(mul_le_mul_of_nonneg_right hRp_le hR_nn).trans_eq (by ring : (1 / 2) * R = R / 2)]
  obtain ⟨u, hu_c, hu_eq, hu_bd, hu_real⟩ := exists_shifted_nonlin_fixedPoint hp hℓ hγ hT hR_nn
    hh_c continuousOn_const hself (by rwa [hsh0, zero_add])
  have hsol : IsGenBBMMildSolOn p hp hℓ β γ τ T u₀ f u := ⟨hu_c, fun t ht ↦ by
    have h := hu_eq t ht; simp only [hLin, zero_add] at h
    rw [h, duhamelInt_sub ht.1
      (continuousOn_invHelmholtzSubTwo (hf.mono (Set.Icc_subset_Icc_right ht.2)))
      (continuousOn_bbmNonlin p hp hℓ (hu_c.mono (Set.Icc_subset_Icc_right ht.2)))]; abel⟩
  refine ⟨u, hsol, fun u' hu' ↦ isGenBBMMildSolOn_unique hT hf hu' hsol, hu_bd,
    fun hu₀_r hf_r t ht ↦ hu_real (fun r hr ↦ (bbmSemigroupOp_isReal β γ ℓ (r - τ) hu₀_r).add <|
      duhamelInt_isReal hr.1
        (continuousOn_invHelmholtzSubTwo (hf.mono (Set.Icc_subset_Icc_right hr.2)))
        fun s hs ↦ invHelmholtzSubTwo_isReal ℓ (hf_r s ⟨hs.1, hs.2.trans hr.2⟩))
      (fun _ _ ↦ HPerZero.isReal_zero) t ht⟩

/-- Contraction existence of a unique quadratic remainder mild solution on $[\tau, \tau + T]$ in
the $Y_{\tau,T}$-ball of radius $R$. -/
theorem exists_remainderMildSolOn_ball {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {β γ τ T R : ℝ}
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (w₀ : HPerZero ℓ) {v : ℝ → HPerZero ℓ} (hv : ContinuousOn v (Set.Icc τ (τ + T)))
    (hself : bbmSemigroupConst β γ * ‖w₀‖ +
      bbmDuhamelNonlinConst 2 le_rfl (kimKwakExp_two_le hℓ) β γ * (yNorm τ T v + R) ^ 2 ≤ R)
    (hcontr_bd : bbmDuhamelNonlinConst 2 le_rfl (kimKwakExp_two_le hℓ) β γ *
      (yNorm τ T v + R) ≤ 1 / 2) :
    ∃ w : ℝ → HPerZero ℓ, IsRemainderMildSolOn hℓ β γ τ T w₀ v w ∧
      (∀ w', IsRemainderMildSolOn hℓ β γ τ T w₀ v w' → ∀ t ∈ Set.Icc τ (τ + T), w' t = w t) ∧
      yNorm τ T w ≤ R ∧
      (w₀.IsReal → (∀ t ∈ Set.Icc τ (τ + T), (v t).IsReal) →
        ∀ t ∈ Set.Icc τ (τ + T), (w t).IsReal) := by
  obtain ⟨w, hw_c, hw_eq, hw_bd, hw_real⟩ := exists_shifted_nonlin_fixedPoint le_rfl
    (kimKwakExp_two_le hℓ) hγ hT hR (continuousOn_semigroup_sub w₀) hv
    ((add_le_add (yNorm_semigroup_le hγ τ hT w₀) le_rfl).trans hself)
    (by simpa only [show (2 : ℕ) - 1 = 1 by rfl, pow_one] using hcontr_bd)
  exact ⟨w, ⟨hw_c, hw_eq⟩, fun w' hw' ↦ isRemainderMildSolOn_unique hT hv hw' ⟨hw_c, hw_eq⟩,
    hw_bd, fun hw₀_r hv_r t ht ↦ hw_real (fun r _ ↦ bbmSemigroupOp_isReal β γ ℓ (r - τ) hw₀_r)
      hv_r t ht⟩

end ContractionEngine

end Papers.arxiv_2607_23431
