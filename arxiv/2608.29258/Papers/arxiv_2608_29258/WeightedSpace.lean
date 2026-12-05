module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qianqian Li, Qiao Xin, Huicheng Yin, "Global small data radial symmetric solutions of 3D semilinear
Euler-Poisson-Darboux equations", arXiv:2608.29258, https://arxiv.org/abs/2608.29258v1. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Weighted Radial Banach Space `X_κ` (`arXiv:2608.29258`)

Defines the spacetime light-cone weights `weightA`, `weightB` and the complete weighted normed
vector space `WeightedRadialSpace κ` (`\eqref{eq:Xkappa}`) for Qianqian Li, Qiao Xin, and Huicheng
Yin, *Global small data radial symmetric solutions of 3D semilinear Euler-Poisson-Darboux equations*
(`arXiv:2608.29258`).

## Main declarations

* `weightA`, `weightB`, `weightedVal`, `weightedValSet`.
* `WeightedRadialSpace`, `WeightedRadialSpace.mkOfBounds`,
  `WeightedRadialSpace.instNormedAddCommGroup`, `WeightedRadialSpace.instNormedSpace`,
  `WeightedRadialSpace.instCompleteSpace`.
* `WeightedRadialSpace.abs_apply_le_norm`, `WeightedRadialSpace.abs_deriv_mul_le_norm`,
  `WeightedRadialSpace.weightedRadialSpace_nonzero_witness`.

## Source correspondence

* `Li-XinQ-Yin_F2_.tex`:
  - Section 1 (`\eqref{qq:method-space}`).
  - Section 3 (`\eqref{eq:Xkappa}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2608_29258

section WeightedSpace

/-- Spacetime light-cone weight `A(t, r) = 1 + t + r`. -/
def weightA (t r : ℝ) : ℝ := 1 + t + r

/-- Characteristic distance weight `B(t, r) = 1 + t - r`. -/
def weightB (t r : ℝ) : ℝ := 1 + t - r

theorem weightA_def (t r : ℝ) : weightA t r = 1 + t + r := rfl
theorem weightB_def (t r : ℝ) : weightB t r = 1 + t - r := rfl

theorem weightA_pos {t r : ℝ} (ht : 1 ≤ t) (hr : 0 ≤ r) : 0 < weightA t r := by
  rw [weightA_def]; linarith

theorem one_le_weightB {t r : ℝ} (hr : r ≤ t) : 1 ≤ weightB t r := by
  rw [weightB_def]; linarith

/-- Pointwise weighted quantity entering the `X_κ` norm at `(t, r)`. -/
def weightedVal (κ : ℝ) (f : ℝ × ℝ → ℝ) (t r : ℝ) : ℝ :=
  weightA t r * weightB t r ^ (κ - 1) * |f (t, r)| +
    weightA t r * weightB t r ^ (κ - 1) / (1 + r) * |deriv (fun y ↦ y * f (t, y)) r|

theorem weightedVal_def (κ : ℝ) (f : ℝ × ℝ → ℝ) (t r : ℝ) :
    weightedVal κ f t r =
      weightA t r * weightB t r ^ (κ - 1) * |f (t, r)| +
        weightA t r * weightB t r ^ (κ - 1) / (1 + r) * |deriv (fun y ↦ y * f (t, y)) r| := rfl

theorem weightedVal_nonneg (κ : ℝ) (f : ℝ × ℝ → ℝ) {t r : ℝ} (ht : 1 ≤ t) (hr0 : 0 ≤ r)
    (hrt : r ≤ t) : 0 ≤ weightedVal κ f t r := by
  rw [weightedVal_def]
  have hA : 0 < weightA t r := weightA_pos ht hr0
  have hB : 0 < weightB t r := by linarith [one_le_weightB hrt]
  have h1r : 0 < 1 + r := by linarith
  positivity

/-- Set of weighted values on the forward cone `{(t, r) | 1 ≤ t ∧ 0 ≤ r ≤ t}` defining `‖f‖_{X_κ}`.
-/
def weightedValSet (κ : ℝ) (f : ℝ × ℝ → ℝ) : Set ℝ :=
  { v : ℝ | ∃ t r : ℝ, 1 ≤ t ∧ 0 ≤ r ∧ r ≤ t ∧ v = weightedVal κ f t r }

theorem weightedValSet_nonempty (κ : ℝ) (f : ℝ × ℝ → ℝ) : (weightedValSet κ f).Nonempty :=
  ⟨weightedVal κ f 1 0, 1, 0, le_rfl, le_rfl, zero_le_one, rfl⟩

/-- The weighted radial Banach space `X_κ` (`\eqref{eq:Xkappa}`): even continuous functions
`w(t, r)` on `[1, ∞) × ℝ` with continuous `∂_r(r w)` on `[1, ∞) × ℝ`, light-cone support
`|r| ≤ t`, finite `X_κ` norm, and canonical zero extension on `t < 1`. -/
structure WeightedRadialSpace (κ : ℝ) where
  /-- Underlying function `w : ℝ × ℝ → ℝ`. -/
  toFun : ℝ × ℝ → ℝ
  /-- Canonical zero normalization for `t < 1`. -/
  zero_of_lt_one' : ∀ {t r : ℝ}, t < 1 → toFun (t, r) = 0
  /-- Continuity on `[1, ∞) × ℝ`. -/
  continuousOn' : ContinuousOn toFun (Set.Ici (1 : ℝ) ×ˢ Set.univ)
  /-- Evenness in the radial variable `r` for `t ≥ 1`. -/
  even' : ∀ {t : ℝ}, 1 ≤ t → ∀ r : ℝ, toFun (t, -r) = toFun (t, r)
  /-- Radial differentiability of `r ↦ r w(t, r)` on `ℝ` for every `t ≥ 1`. -/
  differentiable_mul' : ∀ {t : ℝ}, 1 ≤ t → Differentiable ℝ (fun r ↦ r * toFun (t, r))
  /-- Joint continuity of `∂_r(r w)` on `[1, ∞) × ℝ`. -/
  continuousOn_deriv_mul' :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ y * toFun (p.1, y)) p.2)
      (Set.Ici (1 : ℝ) ×ˢ Set.univ)
  /-- Light-cone support condition: `w(t, r) = 0` for `|r| > t`. -/
  support_cone' : ∀ {t r : ℝ}, 1 ≤ t → t < |r| → toFun (t, r) = 0
  /-- Finiteness of the weighted supremum norm. -/
  bddAbove' : BddAbove (weightedValSet κ toFun)

namespace WeightedRadialSpace

section Core

variable {κ : ℝ}

instance : CoeFun (WeightedRadialSpace κ) (fun _ ↦ ℝ × ℝ → ℝ) where
  coe := WeightedRadialSpace.toFun

@[ext]
theorem ext {w₁ w₂ : WeightedRadialSpace κ} (h : ∀ p : ℝ × ℝ, w₁ p = w₂ p) : w₁ = w₂ := by
  cases w₁; cases w₂; simp only [mk.injEq]; exact funext h

theorem ext_Ici {w₁ w₂ : WeightedRadialSpace κ} (h : ∀ t r : ℝ, 1 ≤ t → w₁ (t, r) = w₂ (t, r)) :
    w₁ = w₂ := by
  ext ⟨t, r⟩
  rcases le_or_gt 1 t with ht | ht
  · exact h t r ht
  · rw [w₁.zero_of_lt_one' ht, w₂.zero_of_lt_one' ht]

theorem zero_of_lt_one (w : WeightedRadialSpace κ) {t r : ℝ} (ht : t < 1) : w (t, r) = 0 :=
  w.zero_of_lt_one' ht

theorem continuousOn (w : WeightedRadialSpace κ) :
    ContinuousOn w (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
  w.continuousOn'

theorem even_snd (w : WeightedRadialSpace κ) {t : ℝ} (ht : 1 ≤ t) (r : ℝ) :
    w (t, -r) = w (t, r) :=
  w.even' ht r

theorem differentiable_mul_snd (w : WeightedRadialSpace κ) {t : ℝ} (ht : 1 ≤ t) :
    Differentiable ℝ (fun r ↦ r * w (t, r)) :=
  w.differentiable_mul' ht

theorem continuousOn_deriv_mul_snd (w : WeightedRadialSpace κ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ y * w (p.1, y)) p.2)
      (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
  w.continuousOn_deriv_mul'

theorem support_cone (w : WeightedRadialSpace κ) {t r : ℝ} (ht : 1 ≤ t) (hr : t < |r|) :
    w (t, r) = 0 :=
  w.support_cone' ht hr

/-- Because `{(t, r) | 1 ≤ t ∧ |r| ≤ t}` is closed, vanishing for `|r| > t` and `t < 1` implies
that the topological support of `w` is contained in the closed cone `{(t, r) | 1 ≤ t ∧ |r| ≤ t}`. -/
theorem tsupport_subset_cone (w : WeightedRadialSpace κ) :
    tsupport (w : ℝ × ℝ → ℝ) ⊆ { p : ℝ × ℝ | 1 ≤ p.1 ∧ |p.2| ≤ p.1 } := by
  have hclosed : IsClosed { p : ℝ × ℝ | 1 ≤ p.1 ∧ |p.2| ≤ p.1 } :=
    isClosed_le continuous_const continuous_fst |>.inter
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_fst)
  refine closure_minimal (fun p hp ↦ ?_) hclosed
  rcases lt_or_ge p.1 1 with ht | ht
  · exact absurd (w.zero_of_lt_one ht) hp
  · refine ⟨ht, ?_⟩
    by_contra hlt
    push Not at hlt
    exact hp (w.support_cone ht hlt)

/-- Evenness of `∂_r(r w(t, r))` in `r` for `t ≥ 1`. -/
theorem deriv_mul_even (w : WeightedRadialSpace κ) {t : ℝ} (ht : 1 ≤ t) (r : ℝ) :
    deriv (fun y ↦ y * w (t, y)) (-r) = deriv (fun y ↦ y * w (t, y)) r := by
  have hodd : (fun y ↦ -y * w (t, -y)) = fun y ↦ -(y * w (t, y)) := funext fun y ↦ by
    rw [w.even_snd ht y]; ring
  have hd : HasDerivAt (fun y ↦ -y * w (t, -y)) (-deriv (fun y ↦ y * w (t, y)) (-r)) r := by
    simpa [Function.comp_def] using
      ((w.differentiable_mul_snd ht (-r)).hasDerivAt.scomp r (hasDerivAt_neg r))
  rw [hodd] at hd
  have hneg := (w.differentiable_mul_snd ht r).hasDerivAt.neg
  have heq := hd.unique hneg
  linarith

/-- Vanishing of `∂_r(r w(t, r))` strictly outside the light cone `|r| > t`. -/
theorem deriv_mul_eq_zero_of_cone (w : WeightedRadialSpace κ) {t r : ℝ} (ht : 1 ≤ t)
    (hr : t < |r|) :
    deriv (fun y ↦ y * w (t, y)) r = 0 := by
  have hopen : IsOpen { y : ℝ | t < |y| } := isOpen_lt continuous_const continuous_abs
  have hev : (fun y ↦ y * w (t, y)) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hr] with y hy
    simp [w.support_cone ht hy]
  rw [hev.deriv_eq, deriv_const]

/-- At `r = 0`, `∂_r(r w(t, r))` evaluates to `w(t, 0)`. -/
theorem deriv_mul_zero (w : WeightedRadialSpace κ) {t : ℝ} (ht : 1 ≤ t) :
    deriv (fun y ↦ y * w (t, y)) 0 = w (t, 0) := by
  have hw0 : ContinuousAt (fun y ↦ w (t, y)) 0 := by
    have hcont : Continuous (fun y ↦ w (t, y)) :=
      continuousOn_univ.mp <| w.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn fun y _ ↦ ⟨ht, trivial⟩
    exact hcont.continuousAt
  have hd : HasDerivAt (fun y ↦ y * w (t, y)) (w (t, 0)) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (hw0.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
    simp [slope_def_field, hy]
  exact hd.deriv

end Core

section AlgebraAndNorm

variable {κ : ℝ}

private lemma weightedSet_add_bddAbove {w₁ w₂ : WeightedRadialSpace κ} :
    BddAbove (weightedValSet κ (fun p ↦ w₁ p + w₂ p)) := by
  obtain ⟨M₁, hM₁⟩ := w₁.bddAbove'
  obtain ⟨M₂, hM₂⟩ := w₂.bddAbove'
  refine ⟨M₁ + M₂, ?_⟩
  rintro v ⟨t, r, ht, hr0, hrt, rfl⟩
  have hA : 0 ≤ weightA t r := (weightA_pos ht hr0).le
  have hB0 : 0 ≤ weightB t r := by linarith [one_le_weightB hrt]
  have hB : 0 ≤ weightB t r ^ (κ - 1) := by positivity
  have h1r : 0 ≤ 1 + r := by linarith
  have hderiv : deriv (fun y ↦ y * (w₁ (t, y) + w₂ (t, y))) r =
      deriv (fun y ↦ y * w₁ (t, y)) r + deriv (fun y ↦ y * w₂ (t, y)) r := by
    have hfun : (fun y ↦ y * (w₁ (t, y) + w₂ (t, y))) =
        (fun y ↦ y * w₁ (t, y)) + fun y ↦ y * w₂ (t, y) := funext fun y ↦ by
      simp [mul_add]
    rw [hfun, deriv_add (w₁.differentiable_mul_snd ht r) (w₂.differentiable_mul_snd ht r)]
  have hle : weightedVal κ (fun p ↦ w₁ p + w₂ p) t r ≤
      weightedVal κ w₁ t r + weightedVal κ w₂ t r := by
    simp only [weightedVal_def, hderiv]
    have h1 := abs_add_le (w₁ (t, r)) (w₂ (t, r))
    have h2 := abs_add_le (deriv (fun y ↦ y * w₁ (t, y)) r) (deriv (fun y ↦ y * w₂ (t, y)) r)
    have hm1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hA hB)
    have hm2 := mul_le_mul_of_nonneg_left h2 (div_nonneg (mul_nonneg hA hB) h1r)
    linarith
  exact hle.trans (add_le_add (hM₁ ⟨t, r, ht, hr0, hrt, rfl⟩) (hM₂ ⟨t, r, ht, hr0, hrt, rfl⟩))

private lemma weightedSet_smul_bddAbove (c : ℝ) (w : WeightedRadialSpace κ) :
    BddAbove (weightedValSet κ (fun p ↦ c * w p)) := by
  obtain ⟨M, hM⟩ := w.bddAbove'
  refine ⟨|c| * M, ?_⟩
  rintro v ⟨t, r, ht, hr0, hrt, rfl⟩
  have hderiv : deriv (fun y ↦ y * (c * w (t, y))) r = c * deriv (fun y ↦ y * w (t, y)) r := by
    have hfun : (fun y ↦ y * (c * w (t, y))) = fun y ↦ c * (y * w (t, y)) :=
      funext fun y ↦ by ring
    rw [hfun, deriv_const_mul c (w.differentiable_mul_snd ht r)]
  have heq : weightedVal κ (fun p ↦ c * w p) t r = |c| * weightedVal κ w t r := by
    simp only [weightedVal_def, hderiv, abs_mul]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left (hM ⟨t, r, ht, hr0, hrt, rfl⟩) (abs_nonneg c)

instance : Zero (WeightedRadialSpace κ) where
  zero :=
    { toFun := fun _ ↦ 0
      zero_of_lt_one' := fun _ ↦ rfl
      continuousOn' := continuousOn_const
      even' := fun _ _ ↦ rfl
      differentiable_mul' := fun _ ↦ by simp [differentiable_const]
      continuousOn_deriv_mul' := by simp only [mul_zero, deriv_const']; exact continuousOn_const
      support_cone' := fun _ _ ↦ rfl
      bddAbove' := ⟨0, by rintro v ⟨t, r, -, -, -, rfl⟩; simp [weightedVal_def]⟩ }

instance : Add (WeightedRadialSpace κ) where
  add w₁ w₂ :=
    { toFun := fun p ↦ w₁ p + w₂ p
      zero_of_lt_one' := fun ht ↦ by simp [w₁.zero_of_lt_one ht, w₂.zero_of_lt_one ht]
      continuousOn' := w₁.continuousOn.add w₂.continuousOn
      even' := fun ht r ↦ by simp [w₁.even_snd ht r, w₂.even_snd ht r]
      differentiable_mul' := fun {t} ht ↦ by
        have hfun : (fun r ↦ r * (w₁ (t, r) + w₂ (t, r))) =
            (fun r ↦ r * w₁ (t, r)) + fun r ↦ r * w₂ (t, r) := funext fun r ↦ by simp [mul_add]
        rw [hfun]
        exact (w₁.differentiable_mul_snd ht).add (w₂.differentiable_mul_snd ht)
      continuousOn_deriv_mul' := by
        have hcongr : Set.EqOn
            (fun p : ℝ × ℝ ↦ deriv (fun y ↦ y * (w₁ (p.1, y) + w₂ (p.1, y))) p.2)
            (fun p : ℝ × ℝ ↦ deriv (fun y ↦ y * w₁ (p.1, y)) p.2 +
              deriv (fun y ↦ y * w₂ (p.1, y)) p.2)
            (Set.Ici (1 : ℝ) ×ˢ Set.univ) := fun p hp ↦ by
          have hfun : (fun y ↦ y * (w₁ (p.1, y) + w₂ (p.1, y))) =
              (fun y ↦ y * w₁ (p.1, y)) + fun y ↦ y * w₂ (p.1, y) := funext fun y ↦ by
            simp [mul_add]
          dsimp only
          rw [hfun, deriv_add (w₁.differentiable_mul_snd hp.1 p.2)
            (w₂.differentiable_mul_snd hp.1 p.2)]
        exact (w₁.continuousOn_deriv_mul_snd.add w₂.continuousOn_deriv_mul_snd).congr
          fun p hp ↦ by simpa only [Pi.add_apply] using hcongr hp
      support_cone' := fun ht hr ↦ by simp [w₁.support_cone ht hr, w₂.support_cone ht hr]
      bddAbove' := by exact weightedSet_add_bddAbove }

instance : Neg (WeightedRadialSpace κ) where
  neg w :=
    { toFun := fun p ↦ -w p
      zero_of_lt_one' := fun ht ↦ by simp [w.zero_of_lt_one ht]
      continuousOn' := w.continuousOn.neg
      even' := fun ht r ↦ by simp [w.even_snd ht r]
      differentiable_mul' := fun {t} ht ↦ by
        have hfun : (fun r ↦ r * -w (t, r)) = fun r ↦ -(r * w (t, r)) := funext fun r ↦ by ring
        rw [hfun]
        exact (w.differentiable_mul_snd ht).neg
      continuousOn_deriv_mul' := by
        have hcongr : Set.EqOn
            (fun p : ℝ × ℝ ↦ deriv (fun y ↦ y * -w (p.1, y)) p.2)
            (fun p : ℝ × ℝ ↦ -deriv (fun y ↦ y * w (p.1, y)) p.2)
            (Set.Ici (1 : ℝ) ×ˢ Set.univ) := fun p hp ↦ by
          have hfun : (fun y ↦ y * -w (p.1, y)) = fun y ↦ -(y * w (p.1, y)) :=
            funext fun y ↦ by ring
          dsimp only
          rw [hfun]
          exact ((w.differentiable_mul_snd hp.1 p.2).hasDerivAt.neg).deriv
        exact w.continuousOn_deriv_mul_snd.neg.congr
          fun p hp ↦ by simpa only [Pi.neg_apply] using hcongr hp
      support_cone' := fun ht hr ↦ by simp [w.support_cone ht hr]
      bddAbove' := by
        obtain ⟨M, hM⟩ := w.bddAbove'
        refine ⟨M, ?_⟩
        rintro v ⟨t, r, ht, hr0, hrt, rfl⟩
        have hderiv : deriv (fun y ↦ y * -w (t, y)) r = -deriv (fun y ↦ y * w (t, y)) r := by
          have hfun : (fun y ↦ y * -w (t, y)) = fun y ↦ -(y * w (t, y)) :=
            funext fun y ↦ by ring
          rw [hfun]
          exact ((w.differentiable_mul_snd ht r).hasDerivAt.neg).deriv
        have heq : weightedVal κ (fun p ↦ -w p) t r = weightedVal κ w t r := by
          simp only [weightedVal_def, hderiv, abs_neg]
        rw [heq]
        exact hM ⟨t, r, ht, hr0, hrt, rfl⟩ }

instance : Sub (WeightedRadialSpace κ) where
  sub w₁ w₂ := w₁ + (-w₂)

instance : SMul ℝ (WeightedRadialSpace κ) where
  smul c w :=
    { toFun := fun p ↦ c * w p
      zero_of_lt_one' := fun ht ↦ by simp [w.zero_of_lt_one ht]
      continuousOn' := continuousOn_const.mul w.continuousOn
      even' := fun ht r ↦ by simp [w.even_snd ht r]
      differentiable_mul' := fun {t} ht ↦ by
        have hfun : (fun r ↦ r * (c * w (t, r))) = fun r ↦ c * (r * w (t, r)) :=
          funext fun r ↦ by ring
        rw [hfun]
        exact (w.differentiable_mul_snd ht).const_mul c
      continuousOn_deriv_mul' := by
        have hcongr : Set.EqOn
            (fun p : ℝ × ℝ ↦ deriv (fun y ↦ y * (c * w (p.1, y))) p.2)
            (fun p : ℝ × ℝ ↦ c * deriv (fun y ↦ y * w (p.1, y)) p.2)
            (Set.Ici (1 : ℝ) ×ˢ Set.univ) := fun p hp ↦ by
          have hfun : (fun y ↦ y * (c * w (p.1, y))) = fun y ↦ c * (y * w (p.1, y)) :=
            funext fun y ↦ by ring
          dsimp only
          rw [hfun, deriv_const_mul c (w.differentiable_mul_snd hp.1 p.2)]
        exact (continuousOn_const.mul w.continuousOn_deriv_mul_snd).congr
          fun p hp ↦ by simpa only [Pi.mul_apply] using hcongr hp
      support_cone' := fun ht hr ↦ by simp [w.support_cone ht hr]
      bddAbove' := by exact weightedSet_smul_bddAbove c w }

@[simp] theorem zero_apply (p : ℝ × ℝ) : (0 : WeightedRadialSpace κ) p = 0 := rfl
@[simp] theorem add_apply (w₁ w₂ : WeightedRadialSpace κ) (p : ℝ × ℝ) :
    (w₁ + w₂) p = w₁ p + w₂ p := rfl
@[simp] theorem neg_apply (w : WeightedRadialSpace κ) (p : ℝ × ℝ) : (-w) p = -w p := rfl
@[simp] theorem sub_apply (w₁ w₂ : WeightedRadialSpace κ) (p : ℝ × ℝ) :
    (w₁ - w₂) p = w₁ p - w₂ p := rfl
@[simp] theorem smul_apply (c : ℝ) (w : WeightedRadialSpace κ) (p : ℝ × ℝ) :
    (c • w) p = c * w p := rfl

instance : AddCommGroup (WeightedRadialSpace κ) where
  add_assoc a b c := by ext p; simp [add_assoc]
  zero_add a := by ext p; simp
  add_zero a := by ext p; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext p; simp
  add_comm a b := by ext p; simp [add_comm]
  sub_eq_add_neg _ _ := rfl

instance : Module ℝ (WeightedRadialSpace κ) where
  one_smul a := by ext p; simp
  mul_smul r s a := by ext p; simp [mul_assoc]
  smul_zero r := by ext p; simp
  smul_add r a b := by ext p; simp [mul_add]
  add_smul r s a := by ext p; simp [add_mul]
  zero_smul a := by ext p; simp

/-- Weighted norm `‖w‖_{X_κ}` in `\eqref{eq:Xkappa}`. -/
instance : Norm (WeightedRadialSpace κ) where
  norm w := sSup (weightedValSet κ w)

theorem norm_eq_sSup (w : WeightedRadialSpace κ) : ‖w‖ = sSup (weightedValSet κ w) := rfl

theorem weightedVal_le_norm (w : WeightedRadialSpace κ) {t r : ℝ} (ht : 1 ≤ t) (hr0 : 0 ≤ r)
    (hrt : r ≤ t) :
    weightedVal κ w t r ≤ ‖w‖ :=
  le_csSup w.bddAbove' ⟨t, r, ht, hr0, hrt, rfl⟩

theorem norm_le_of_forall_weightedVal_le (w : WeightedRadialSpace κ) {C : ℝ}
    (hC : ∀ t r : ℝ, 1 ≤ t → 0 ≤ r → r ≤ t → weightedVal κ w t r ≤ C) :
    ‖w‖ ≤ C := by
  refine csSup_le (weightedValSet_nonempty κ w) ?_
  rintro v ⟨t, r, ht, hr0, hrt, rfl⟩
  exact hC t r ht hr0 hrt

theorem norm_nonneg (w : WeightedRadialSpace κ) : 0 ≤ ‖w‖ :=
  (weightedVal_nonneg κ w le_rfl le_rfl zero_le_one).trans
    (weightedVal_le_norm w le_rfl le_rfl zero_le_one)

private theorem norm_smul_eq (c : ℝ) (w : WeightedRadialSpace κ) : ‖c • w‖ = |c| * ‖w‖ := by
  refine le_antisymm ?_ ?_
  · refine norm_le_of_forall_weightedVal_le (c • w) fun t r ht hr0 hrt ↦ ?_
    have hderiv : deriv (fun y ↦ y * (c • w) (t, y)) r = c * deriv (fun y ↦ y * w (t, y)) r := by
      have hfun : (fun y ↦ y * (c • w) (t, y)) = fun y ↦ c * (y * w (t, y)) :=
        funext fun y ↦ by simp only [smul_apply]; ring
      rw [hfun, deriv_const_mul c (w.differentiable_mul_snd ht r)]
    have heq : weightedVal κ (⇑(c • w)) t r = |c| * weightedVal κ w t r := by
      rw [weightedVal_def, weightedVal_def, smul_apply, hderiv, abs_mul, abs_mul]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (weightedVal_le_norm w ht hr0 hrt) (abs_nonneg c)
  · by_cases hc : c = 0
    · subst hc; simp [norm_nonneg]
    · have hinv := mul_le_mul_of_nonneg_left
        (norm_le_of_forall_weightedVal_le w (C := |c|⁻¹ * ‖c • w‖) fun t r ht hr0 hrt ↦ ?_)
        (abs_nonneg c)
      · calc |c| * ‖w‖ ≤ |c| * (|c|⁻¹ * ‖c • w‖) := hinv
          _ = ‖c • w‖ := by field_simp [abs_ne_zero.mpr hc]
      · have hderiv : deriv (fun y ↦ y * w (t, y)) r =
            c⁻¹ * deriv (fun y ↦ y * (c • w) (t, y)) r := by
          have hfun : (fun y ↦ y * w (t, y)) = fun y ↦ c⁻¹ * (y * (c • w) (t, y)) :=
            funext fun y ↦ by simp only [smul_apply]; field_simp [hc]
          rw [hfun, deriv_const_mul c⁻¹ ((c • w).differentiable_mul_snd ht r)]
        have heq : weightedVal κ w t r = |c|⁻¹ * weightedVal κ (⇑(c • w)) t r := by
          have hsc : |w (t, r)| = |c|⁻¹ * |(c • w) (t, r)| := by
            simp only [smul_apply, abs_mul]; field_simp [abs_ne_zero.mpr hc]
          rw [weightedVal_def, weightedVal_def, hderiv, abs_mul, abs_inv, hsc]
          ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left (weightedVal_le_norm (c • w) ht hr0 hrt)
          (inv_nonneg.mpr (abs_nonneg c))

private theorem norm_add_le_add (w₁ w₂ : WeightedRadialSpace κ) : ‖w₁ + w₂‖ ≤ ‖w₁‖ + ‖w₂‖ := by
  refine norm_le_of_forall_weightedVal_le (w₁ + w₂) fun t r ht hr0 hrt ↦ ?_
  have hA : 0 ≤ weightA t r := (weightA_pos ht hr0).le
  have hB0 : 0 ≤ weightB t r := by linarith [one_le_weightB hrt]
  have hB : 0 ≤ weightB t r ^ (κ - 1) := by positivity
  have h1r : 0 ≤ 1 + r := by linarith
  have hderiv : deriv (fun y ↦ y * (w₁ + w₂) (t, y)) r =
      deriv (fun y ↦ y * w₁ (t, y)) r + deriv (fun y ↦ y * w₂ (t, y)) r := by
    have hfun : (fun y ↦ y * (w₁ + w₂) (t, y)) =
        (fun y ↦ y * w₁ (t, y)) + fun y ↦ y * w₂ (t, y) := funext fun y ↦ by simp [mul_add]
    rw [hfun, deriv_add (w₁.differentiable_mul_snd ht r) (w₂.differentiable_mul_snd ht r)]
  have hle : weightedVal κ (⇑(w₁ + w₂)) t r ≤ weightedVal κ w₁ t r + weightedVal κ w₂ t r := by
    rw [weightedVal_def, weightedVal_def, weightedVal_def, add_apply, hderiv]
    have hm1 := mul_le_mul_of_nonneg_left (abs_add_le (w₁ (t, r)) (w₂ (t, r))) (mul_nonneg hA hB)
    have hm2 := mul_le_mul_of_nonneg_left
      (abs_add_le (deriv (fun y ↦ y * w₁ (t, y)) r) (deriv (fun y ↦ y * w₂ (t, y)) r))
      (div_nonneg (mul_nonneg hA hB) h1r)
    linarith
  exact hle.trans
    (add_le_add (weightedVal_le_norm w₁ ht hr0 hrt) (weightedVal_le_norm w₂ ht hr0 hrt))

private theorem eq_zero_of_norm_eq_zero {w : WeightedRadialSpace κ} (hw : ‖w‖ = 0) : w = 0 := by
  refine ext_Ici fun t r ht ↦ ?_
  rcases le_or_gt |r| t with hrt | hrt
  · have hval : weightedVal κ w t (|r|) = 0 := by
      have h1 := weightedVal_nonneg κ w ht (abs_nonneg r) hrt
      have h2 := (weightedVal_le_norm w ht (abs_nonneg r) hrt).trans_eq hw
      linarith
    have hA : 0 < weightA t (|r|) := weightA_pos ht (abs_nonneg r)
    have hB : 0 < weightB t (|r|) ^ (κ - 1) :=
      Real.rpow_pos_of_pos (by linarith [one_le_weightB hrt]) _
    have h1r : 0 < 1 + |r| := by positivity
    have hterm1 : weightA t (|r|) * weightB t (|r|) ^ (κ - 1) * |w (t, |r|)| = 0 := by
      rw [weightedVal_def] at hval
      have h2nn : 0 ≤ weightA t (|r|) * weightB t (|r|) ^ (κ - 1) / (1 + |r|) *
          |deriv (fun y ↦ y * w (t, y)) (|r|)| := by positivity
      have h1nn : 0 ≤ weightA t (|r|) * weightB t (|r|) ^ (κ - 1) * |w (t, |r|)| := by positivity
      linarith
    have habs : |w (t, |r|)| = 0 := by
      rcases mul_eq_zero.mp hterm1 with hcoeff | hwabs
      · exact absurd hcoeff (mul_pos hA hB).ne'
      · exact hwabs
    have hw0 : w (t, r) = 0 := by
      rcases le_or_gt 0 r with hr | hr
      · rw [abs_of_nonneg hr] at habs; exact abs_eq_zero.mp habs
      · rw [abs_of_neg hr, w.even_snd ht r] at habs; exact abs_eq_zero.mp habs
    simpa [zero_apply] using hw0
  · simpa [zero_apply] using w.support_cone ht hrt

instance instNormedAddCommGroup : NormedAddCommGroup (WeightedRadialSpace κ) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by
        apply le_antisymm _ (norm_nonneg 0)
        exact norm_le_of_forall_weightedVal_le 0 fun t r ht hr0 hrt ↦ by
          simp [weightedVal_def, mul_zero]
      add_le' := by exact norm_add_le_add
      neg' := fun w ↦ by simpa [neg_one_smul] using norm_smul_eq (-1 : ℝ) w
      eq_zero_of_map_eq_zero' := by exact fun {w} hw ↦ eq_zero_of_norm_eq_zero hw }

instance instNormedSpace : NormedSpace ℝ (WeightedRadialSpace κ) where
  norm_smul_le c w := by rw [norm_smul_eq, Real.norm_eq_abs]

/-- Pointwise bound on `|w(t, r)|` for `w : WeightedRadialSpace κ`, `t ≥ 1`, `0 ≤ r ≤ t`. -/
theorem abs_apply_le_norm (w : WeightedRadialSpace κ) {t r : ℝ} (ht : 1 ≤ t) (hr0 : 0 ≤ r)
    (hrt : r ≤ t) :
    |w (t, r)| ≤ ‖w‖ * (weightA t r)⁻¹ * (weightB t r) ^ (1 - κ) := by
  have hA : 0 < weightA t r := weightA_pos ht hr0
  have hB : 0 < weightB t r := by linarith [one_le_weightB hrt]
  have hBpow : 0 < weightB t r ^ (κ - 1) := Real.rpow_pos_of_pos hB _
  have h1 : weightA t r * weightB t r ^ (κ - 1) * |w (t, r)| ≤ weightedVal κ w t r := by
    rw [weightedVal_def]
    have h2 : 0 ≤ weightA t r * weightB t r ^ (κ - 1) / (1 + r) *
        |deriv (fun y ↦ y * w (t, y)) r| := by
      have : 0 ≤ 1 + r := by linarith
      positivity
    linarith
  have hle : weightA t r * weightB t r ^ (κ - 1) * |w (t, r)| ≤ ‖w‖ :=
    h1.trans (weightedVal_le_norm w ht hr0 hrt)
  have hinvB : (weightB t r ^ (κ - 1))⁻¹ = weightB t r ^ (1 - κ) := by
    rw [← Real.rpow_neg hB.le, show -(κ - 1) = 1 - κ by ring]
  calc |w (t, r)|
      = (weightA t r * weightB t r ^ (κ - 1))⁻¹ *
          (weightA t r * weightB t r ^ (κ - 1) * |w (t, r)|) := by
        field_simp [hA.ne', hBpow.ne']
    _ ≤ (weightA t r * weightB t r ^ (κ - 1))⁻¹ * ‖w‖ :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (mul_nonneg hA.le hBpow.le))
    _ = ‖w‖ * (weightA t r)⁻¹ * (weightB t r) ^ (1 - κ) := by
        rw [mul_inv, hinvB]; ring

/-- Pointwise bound on `|∂_r(r w(t, r))|` for `w : WeightedRadialSpace κ`, `t ≥ 1`, `0 ≤ r ≤ t`. -/
theorem abs_deriv_mul_le_norm (w : WeightedRadialSpace κ) {t r : ℝ} (ht : 1 ≤ t) (hr0 : 0 ≤ r)
    (hrt : r ≤ t) :
    |deriv (fun y ↦ y * w (t, y)) r| ≤
      ‖w‖ * (1 + r) * (weightA t r)⁻¹ * (weightB t r) ^ (1 - κ) := by
  have hA : 0 < weightA t r := weightA_pos ht hr0
  have hB : 0 < weightB t r := by linarith [one_le_weightB hrt]
  have hBpow : 0 < weightB t r ^ (κ - 1) := Real.rpow_pos_of_pos hB _
  have h1r : 0 < 1 + r := by linarith
  have h1 : weightA t r * weightB t r ^ (κ - 1) / (1 + r) *
      |deriv (fun y ↦ y * w (t, y)) r| ≤ weightedVal κ w t r := by
    rw [weightedVal_def]
    have h2 : 0 ≤ weightA t r * weightB t r ^ (κ - 1) * |w (t, r)| := by positivity
    linarith
  have hle : weightA t r * weightB t r ^ (κ - 1) / (1 + r) *
      |deriv (fun y ↦ y * w (t, y)) r| ≤ ‖w‖ :=
    h1.trans (weightedVal_le_norm w ht hr0 hrt)
  have hinvB : (weightB t r ^ (κ - 1))⁻¹ = weightB t r ^ (1 - κ) := by
    rw [← Real.rpow_neg hB.le, show -(κ - 1) = 1 - κ by ring]
  calc |deriv (fun y ↦ y * w (t, y)) r|
      = ((1 + r) * (weightA t r)⁻¹ * (weightB t r ^ (κ - 1))⁻¹) *
          (weightA t r * weightB t r ^ (κ - 1) / (1 + r) *
            |deriv (fun y ↦ y * w (t, y)) r|) := by
        field_simp [hA.ne', hBpow.ne', h1r.ne']
    _ ≤ ((1 + r) * (weightA t r)⁻¹ * (weightB t r ^ (κ - 1))⁻¹) * ‖w‖ :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ‖w‖ * (1 + r) * (weightA t r)⁻¹ * (weightB t r) ^ (1 - κ) := by
        rw [hinvB]; ring

/-- Helper constructor for elements of `WeightedRadialSpace κ` from uniform weighted bounds. -/
def mkOfBounds (f : ℝ × ℝ → ℝ)
    (hzero : ∀ {t r : ℝ}, t < 1 → f (t, r) = 0)
    (hcont : ContinuousOn f (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (heven : ∀ {t : ℝ}, 1 ≤ t → ∀ r : ℝ, f (t, -r) = f (t, r))
    (hdiff : ∀ {t : ℝ}, 1 ≤ t → Differentiable ℝ (fun r ↦ r * f (t, r)))
    (hcont_deriv : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ y * f (p.1, y)) p.2)
      (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hsupp : ∀ {t r : ℝ}, 1 ≤ t → t < |r| → f (t, r) = 0)
    (C : ℝ) (hbd : ∀ {t r : ℝ}, 1 ≤ t → 0 ≤ r → r ≤ t → weightedVal κ f t r ≤ C) :
    WeightedRadialSpace κ where
  toFun := f
  zero_of_lt_one' := hzero
  continuousOn' := hcont
  even' := heven
  differentiable_mul' := hdiff
  continuousOn_deriv_mul' := hcont_deriv
  support_cone' := hsupp
  bddAbove' := ⟨C, by rintro v ⟨t, r, ht, hr0, hrt, rfl⟩; exact hbd ht hr0 hrt⟩

theorem norm_mkOfBounds_le (f : ℝ × ℝ → ℝ)
    (hzero : ∀ {t r : ℝ}, t < 1 → f (t, r) = 0)
    (hcont : ContinuousOn f (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (heven : ∀ {t : ℝ}, 1 ≤ t → ∀ r : ℝ, f (t, -r) = f (t, r))
    (hdiff : ∀ {t : ℝ}, 1 ≤ t → Differentiable ℝ (fun r ↦ r * f (t, r)))
    (hcont_deriv : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ y * f (p.1, y)) p.2)
      (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hsupp : ∀ {t r : ℝ}, 1 ≤ t → t < |r| → f (t, r) = 0)
    (C : ℝ) (hbd : ∀ {t r : ℝ}, 1 ≤ t → 0 ≤ r → r ≤ t → weightedVal κ f t r ≤ C) :
    ‖mkOfBounds f hzero hcont heven hdiff hcont_deriv hsupp C hbd‖ ≤ C :=
  norm_le_of_forall_weightedVal_le _ fun _ _ ht hr0 hrt ↦ hbd ht hr0 hrt

private lemma strip_abs_bound (κ T : ℝ) (hT : 1 ≤ T) (w : WeightedRadialSpace κ) :
    let K := (1 + T) / 2 * (1 + T) ^ |κ - 1|
    ∀ t r : ℝ, 1 ≤ t → t ≤ T →
      |w (t, r)| ≤ K * ‖w‖ ∧ |deriv (fun y ↦ y * w (t, y)) r| ≤ K * ‖w‖ := by
  intro K t r ht htT
  have h1T : 1 ≤ 1 + T := by linarith
  have hK_nn : 0 ≤ K := by positivity
  rcases le_or_gt |r| t with hrt | hrt
  · have hq0 : 0 ≤ |r| := abs_nonneg r
    have hA_ge : 2 ≤ weightA t (|r|) := by rw [weightA_def]; linarith
    have h1q_le : 1 + |r| ≤ 1 + T := by linarith
    have hB_ge : 1 ≤ weightB t (|r|) := one_le_weightB hrt
    have hB_le : weightB t (|r|) ≤ 1 + T := by rw [weightB_def]; linarith
    have hB_inv_le : weightB t (|r|) ^ (1 - κ) ≤ (1 + T) ^ |κ - 1| := by
      have h1 : weightB t (|r|) ^ (1 - κ) ≤ weightB t (|r|) ^ |κ - 1| :=
        Real.rpow_le_rpow_of_exponent_le hB_ge (by linarith [neg_abs_le (κ - 1)])
      have h2 : weightB t (|r|) ^ |κ - 1| ≤ (1 + T) ^ |κ - 1| :=
        Real.rpow_le_rpow (by linarith) hB_le (abs_nonneg _)
      exact h1.trans h2
    have hval1 : |w (t, r)| ≤ (1 / 2 * (1 + T) ^ |κ - 1|) * ‖w‖ := by
      have hw_abs : |w (t, r)| = |w (t, |r|)| := by
        rcases le_or_gt 0 r with hr | hr
        · rw [abs_of_nonneg hr]
        · rw [abs_of_neg hr, w.even_snd ht r]
      rw [hw_abs]
      have hbd := abs_apply_le_norm w ht hq0 hrt
      have hA_inv : (weightA t (|r|))⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact inv_anti₀ two_pos hA_ge
      calc |w (t, |r|)| ≤ ‖w‖ * (weightA t (|r|))⁻¹ * weightB t (|r|) ^ (1 - κ) := hbd
        _ ≤ ‖w‖ * (1 / 2) * (1 + T) ^ |κ - 1| := by
            have := norm_nonneg w; gcongr
        _ = (1 / 2 * (1 + T) ^ |κ - 1|) * ‖w‖ := by ring
    have hval2 : |deriv (fun y ↦ y * w (t, y)) r| ≤ K * ‖w‖ := by
      have hd_abs :
          |deriv (fun y ↦ y * w (t, y)) r| = |deriv (fun y ↦ y * w (t, y)) (|r|)| := by
        rcases le_or_gt 0 r with hr | hr
        · rw [abs_of_nonneg hr]
        · rw [abs_of_neg hr, w.deriv_mul_even ht r]
      rw [hd_abs]
      have hbd := abs_deriv_mul_le_norm w ht hq0 hrt
      have hA_inv : (weightA t (|r|))⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact inv_anti₀ two_pos hA_ge
      calc |deriv (fun y ↦ y * w (t, y)) (|r|)|
          ≤ ‖w‖ * (1 + |r|) * (weightA t (|r|))⁻¹ * weightB t (|r|) ^ (1 - κ) := hbd
        _ ≤ ‖w‖ * (1 + T) * (1 / 2) * (1 + T) ^ |κ - 1| := by
            have := norm_nonneg w; gcongr
        _ = K * ‖w‖ := by dsimp only [K]; ring
    refine ⟨hval1.trans ?_, hval2⟩
    have hhalf : (1 / 2 : ℝ) ≤ (1 + T) / 2 := by linarith
    have h3 : 1 / 2 * (1 + T) ^ |κ - 1| ≤ K := by dsimp only [K]; gcongr
    exact mul_le_mul_of_nonneg_right h3 (norm_nonneg w)
  · rw [w.support_cone ht hrt, w.deriv_mul_eq_zero_of_cone ht hrt, abs_zero]
    exact ⟨mul_nonneg hK_nn (norm_nonneg w), mul_nonneg hK_nn (norm_nonneg w)⟩

private lemma cauchy_pointwise_and_strip {κ : ℝ} {u : ℕ → WeightedRadialSpace κ}
    (hu : CauchySeq u) :
    ∃ (w v : ℝ × ℝ → ℝ),
      (∀ t r, t < 1 → w (t, r) = 0 ∧ v (t, r) = 0) ∧
      (∀ T : ℝ, 1 ≤ T →
        TendstoUniformlyOn (fun n p ↦ u n p) w atTop (Set.Icc 1 T ×ˢ Set.univ) ∧
        TendstoUniformlyOn (fun n p ↦ deriv (fun y ↦ y * u n (p.1, y)) p.2) v atTop
          (Set.Icc 1 T ×ˢ Set.univ)) := by
  have hpt : ∀ p : ℝ × ℝ, CauchySeq (fun n ↦ u n p) ∧
      CauchySeq (fun n ↦ deriv (fun y ↦ y * u n (p.1, y)) p.2) := by
    intro ⟨t, r⟩
    rcases lt_or_ge t 1 with ht | ht
    · constructor
      · rw [Metric.cauchySeq_iff]
        intro ε hε
        refine ⟨0, fun m _ n _ ↦ ?_⟩
        simpa [(u m).zero_of_lt_one ht, (u n).zero_of_lt_one ht] using hε
      · rw [Metric.cauchySeq_iff]
        intro ε hε
        refine ⟨0, fun m _ n _ ↦ ?_⟩
        have hzero : ∀ k, deriv (fun y ↦ y * u k (t, y)) r = 0 := fun k ↦ by
          rw [show (fun y ↦ y * u k (t, y)) = fun _ ↦ (0 : ℝ) from funext fun y ↦ by
            rw [(u k).zero_of_lt_one ht, mul_zero], deriv_const]
        simpa [hzero] using hε
    · set K := (1 + t) / 2 * (1 + t) ^ |κ - 1|
      have hK_nn : 0 ≤ K := by positivity
      rw [Metric.cauchySeq_iff] at hu
      refine ⟨Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_, Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_⟩
      · obtain ⟨N, hN⟩ := hu (ε / (K + 1)) (div_pos hε (by positivity))
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        have hbd := (strip_abs_bound κ t ht (u m - u n) t r ht le_rfl).1
        rw [Real.dist_eq]
        change |(u m - u n) (t, r)| < ε
        have hlt := hN m hm n hn
        rw [dist_eq_norm] at hlt
        calc |(u m - u n) (t, r)| ≤ K * ‖u m - u n‖ := hbd
          _ ≤ (K + 1) * ‖u m - u n‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hlt (by positivity)
          _ = ε := by field_simp [(by positivity : K + 1 ≠ 0)]
      · obtain ⟨N, hN⟩ := hu (ε / (K + 1)) (div_pos hε (by positivity))
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        have hbd := (strip_abs_bound κ t ht (u m - u n) t r ht le_rfl).2
        have hsub : deriv (fun y ↦ y * (u m - u n) (t, y)) r =
            deriv (fun y ↦ y * u m (t, y)) r - deriv (fun y ↦ y * u n (t, y)) r := by
          have hfun : (fun y ↦ y * (u m - u n) (t, y)) =
              (fun y ↦ y * u m (t, y)) - fun y ↦ y * u n (t, y) := funext fun y ↦ by
            simp [mul_sub]
          rw [hfun, deriv_sub ((u m).differentiable_mul_snd ht r)
            ((u n).differentiable_mul_snd ht r)]
        rw [Real.dist_eq, ← hsub]
        have hlt := hN m hm n hn
        rw [dist_eq_norm] at hlt
        calc |deriv (fun y ↦ y * (u m - u n) (t, y)) r| ≤ K * ‖u m - u n‖ := hbd
          _ ≤ (K + 1) * ‖u m - u n‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hlt (by positivity)
          _ = ε := by field_simp [(by positivity : K + 1 ≠ 0)]
  choose w hw_lim using fun p ↦ cauchySeq_tendsto_of_complete (hpt p).1
  choose v hv_lim using fun p ↦ cauchySeq_tendsto_of_complete (hpt p).2
  refine ⟨w, v, fun t r ht ↦ ?_, fun T hT ↦ ?_⟩
  · have hw0 : w (t, r) = 0 := tendsto_nhds_unique (hw_lim (t, r))
      (tendsto_const_nhds.congr fun n ↦ ((u n).zero_of_lt_one ht).symm)
    have hv0 : v (t, r) = 0 := tendsto_nhds_unique (hv_lim (t, r))
      (tendsto_const_nhds.congr fun n ↦ by
        rw [show (fun y ↦ y * u n (t, y)) = fun _ ↦ (0 : ℝ) from funext fun y ↦ by
          rw [(u n).zero_of_lt_one ht, mul_zero], deriv_const])
    exact ⟨hw0, hv0⟩
  · set K := (1 + T) / 2 * (1 + T) ^ |κ - 1|
    rw [Metric.tendstoUniformlyOn_iff, Metric.tendstoUniformlyOn_iff]
    rw [Metric.cauchySeq_iff] at hu
    refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
    · obtain ⟨N, hN⟩ := hu (ε / (2 * (K + 1))) (div_pos hε (by positivity))
      refine eventually_atTop.mpr ⟨N, fun n hn p hp ↦ ?_⟩
      have hle : ∀ m ≥ N, |(u m - u n) p| ≤ K * (ε / (2 * (K + 1))) := fun m hm ↦ by
        have h1 := (strip_abs_bound κ T hT (u m - u n) p.1 p.2 hp.1.1 hp.1.2).1
        have hlt := hN m hm n hn
        rw [dist_eq_norm] at hlt
        exact h1.trans (mul_le_mul_of_nonneg_left hlt.le (by positivity))
      have hlim : Tendsto (fun m ↦ |(u m - u n) p|) atTop (𝓝 |w p - u n p|) := by
        simpa [sub_apply] using ((hw_lim p).sub tendsto_const_nhds).abs
      have hle' : |w p - u n p| ≤ K * (ε / (2 * (K + 1))) :=
        le_of_tendsto hlim (eventually_atTop.mpr ⟨N, hle⟩)
      rw [Real.dist_eq]
      calc |w p - u n p| ≤ K * (ε / (2 * (K + 1))) := hle'
        _ ≤ (K + 1) * (ε / (2 * (K + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 2 := by field_simp [(by positivity : K + 1 ≠ 0)]
        _ < ε := half_lt_self hε
    · obtain ⟨N, hN⟩ := hu (ε / (2 * (K + 1))) (div_pos hε (by positivity))
      refine eventually_atTop.mpr ⟨N, fun n hn p hp ↦ ?_⟩
      have hsub : ∀ m, deriv (fun y ↦ y * (u m - u n) (p.1, y)) p.2 =
          deriv (fun y ↦ y * u m (p.1, y)) p.2 - deriv (fun y ↦ y * u n (p.1, y)) p.2 :=
        fun m ↦ by
          have hfun : (fun y ↦ y * (u m - u n) (p.1, y)) =
              (fun y ↦ y * u m (p.1, y)) - fun y ↦ y * u n (p.1, y) := funext fun y ↦ by
            simp [mul_sub]
          rw [hfun, deriv_sub ((u m).differentiable_mul_snd hp.1.1 p.2)
            ((u n).differentiable_mul_snd hp.1.1 p.2)]
      have hle : ∀ m ≥ N, |deriv (fun y ↦ y * u m (p.1, y)) p.2 -
          deriv (fun y ↦ y * u n (p.1, y)) p.2| ≤ K * (ε / (2 * (K + 1))) := fun m hm ↦ by
        rw [← hsub m]
        have h1 := (strip_abs_bound κ T hT (u m - u n) p.1 p.2 hp.1.1 hp.1.2).2
        have hlt := hN m hm n hn
        rw [dist_eq_norm] at hlt
        exact h1.trans (mul_le_mul_of_nonneg_left hlt.le (by positivity))
      have hlim : Tendsto (fun m ↦ |deriv (fun y ↦ y * u m (p.1, y)) p.2 -
          deriv (fun y ↦ y * u n (p.1, y)) p.2|) atTop
          (𝓝 |v p - deriv (fun y ↦ y * u n (p.1, y)) p.2|) :=
        ((hv_lim p).sub tendsto_const_nhds).abs
      have hle' : |v p - deriv (fun y ↦ y * u n (p.1, y)) p.2| ≤ K * (ε / (2 * (K + 1))) :=
        le_of_tendsto hlim (eventually_atTop.mpr ⟨N, hle⟩)
      rw [Real.dist_eq]
      calc |v p - deriv (fun y ↦ y * u n (p.1, y)) p.2| ≤ K * (ε / (2 * (K + 1))) := hle'
        _ ≤ (K + 1) * (ε / (2 * (K + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 2 := by field_simp [(by positivity : K + 1 ≠ 0)]
        _ < ε := half_lt_self hε

instance instCompleteSpace : CompleteSpace (WeightedRadialSpace κ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨w, v, hzero, hstrip⟩ := cauchy_pointwise_and_strip hu
  have hw_cont : ContinuousOn w (Set.Ici (1 : ℝ) ×ˢ Set.univ) := by
    intro p hp
    set T := max 1 p.1 + 1
    have hT : 1 ≤ T := by dsimp [T]; linarith [le_max_left 1 p.1]
    have hp_lt_T : p.1 < T := lt_of_le_of_lt (le_max_right 1 p.1) (lt_add_one _)
    have hpT : p ∈ Set.Icc (1 : ℝ) T ×ˢ Set.univ := ⟨⟨hp.1, hp_lt_T.le⟩, trivial⟩
    have hcont_T : ContinuousOn w (Set.Icc (1 : ℝ) T ×ˢ Set.univ) :=
      (hstrip T hT).1.continuousOn (Eventually.of_forall fun n ↦
        (u n).continuousOn.mono (Set.prod_mono Set.Icc_subset_Ici_self Subset.rfl)).frequently
    have hmem : Set.Icc (1 : ℝ) T ×ˢ Set.univ ∈ 𝓝[Set.Ici (1 : ℝ) ×ˢ Set.univ] p := by
      refine mem_nhdsWithin.mpr ⟨Set.Iio T ×ˢ Set.univ, isOpen_Iio.prod isOpen_univ,
        ⟨hp_lt_T, trivial⟩, ?_⟩
      rintro q ⟨hq_lt, hq_ici⟩
      exact ⟨⟨hq_ici.1, hq_lt.1.le⟩, trivial⟩
    exact (hcont_T p hpT).mono_of_mem_nhdsWithin hmem
  have hv_cont : ContinuousOn v (Set.Ici (1 : ℝ) ×ˢ Set.univ) := by
    intro p hp
    set T := max 1 p.1 + 1
    have hT : 1 ≤ T := by dsimp [T]; linarith [le_max_left 1 p.1]
    have hp_lt_T : p.1 < T := lt_of_le_of_lt (le_max_right 1 p.1) (lt_add_one _)
    have hpT : p ∈ Set.Icc (1 : ℝ) T ×ˢ Set.univ := ⟨⟨hp.1, hp_lt_T.le⟩, trivial⟩
    have hcont_T : ContinuousOn v (Set.Icc (1 : ℝ) T ×ˢ Set.univ) :=
      (hstrip T hT).2.continuousOn (Eventually.of_forall fun n ↦
        (u n).continuousOn_deriv_mul_snd.mono
          (Set.prod_mono Set.Icc_subset_Ici_self Subset.rfl)).frequently
    have hmem : Set.Icc (1 : ℝ) T ×ˢ Set.univ ∈ 𝓝[Set.Ici (1 : ℝ) ×ˢ Set.univ] p := by
      refine mem_nhdsWithin.mpr ⟨Set.Iio T ×ˢ Set.univ, isOpen_Iio.prod isOpen_univ,
        ⟨hp_lt_T, trivial⟩, ?_⟩
      rintro q ⟨hq_lt, hq_ici⟩
      exact ⟨⟨hq_ici.1, hq_lt.1.le⟩, trivial⟩
    exact (hcont_T p hpT).mono_of_mem_nhdsWithin hmem
  have hderiv : ∀ {t : ℝ}, 1 ≤ t → ∀ r : ℝ,
      HasDerivAt (fun y ↦ y * w (t, y)) (v (t, r)) r := by
    intro t ht r
    have hunif_v : TendstoUniformly (fun n r ↦ deriv (fun y ↦ y * u n (t, y)) r)
        (fun r ↦ v (t, r)) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      have hv_s := Metric.tendstoUniformlyOn_iff.mp (hstrip t ht).2 ε hε
      filter_upwards [hv_s] with n hn y
      exact hn (t, y) ⟨⟨ht, le_rfl⟩, trivial⟩
    refine hasDerivAt_of_tendstoUniformly (f := fun n y ↦ y * u n (t, y)) hunif_v ?_ ?_ r
    · refine Eventually.of_forall fun n y ↦ ((u n).differentiable_mul_snd ht y).hasDerivAt
    · intro y
      have hw_s := (hstrip t ht).1.tendsto_at (x := (t, y)) ⟨⟨ht, le_rfl⟩, trivial⟩
      exact tendsto_const_nhds.mul hw_s
  have heven : ∀ {t : ℝ}, 1 ≤ t → ∀ r : ℝ, w (t, -r) = w (t, r) := by
    intro t ht r
    have h1 := (hstrip t ht).1.tendsto_at (x := (t, -r)) ⟨⟨ht, le_rfl⟩, Set.mem_univ (-r)⟩
    have h2 := (hstrip t ht).1.tendsto_at (x := (t, r)) ⟨⟨ht, le_rfl⟩, Set.mem_univ r⟩
    exact tendsto_nhds_unique h1 (h2.congr fun n ↦ ((u n).even_snd ht r).symm)
  have hsupp : ∀ {t r : ℝ}, 1 ≤ t → t < |r| → w (t, r) = 0 := by
    intro t r ht hr
    have h1 := (hstrip t ht).1.tendsto_at (x := (t, r)) ⟨⟨ht, le_rfl⟩, Set.mem_univ r⟩
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n ↦ ((u n).support_cone ht hr).symm)
  have hw_diff : ∀ {t : ℝ}, 1 ≤ t → Differentiable ℝ (fun r ↦ r * w (t, r)) :=
    fun ht r ↦ (hderiv ht r).differentiableAt
  have hv_eq : ∀ {t : ℝ}, 1 ≤ t → ∀ r : ℝ, deriv (fun y ↦ y * w (t, y)) r = v (t, r) :=
    fun ht r ↦ (hderiv ht r).deriv
  have hcont_deriv : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ y * w (p.1, y)) p.2)
      (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
    hv_cont.congr fun p hp ↦ hv_eq hp.1 p.2
  have hcauchy_val : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ t r : ℝ, 1 ≤ t → 0 ≤ r → r ≤ t →
      weightedVal κ (fun p ↦ u m p - w p) t r ≤ ε := by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm t r ht hr0 hrt ↦ ?_⟩
    have hw_lim : Tendsto (fun n ↦ u n (t, r)) atTop (𝓝 (w (t, r))) :=
      (hstrip t ht).1.tendsto_at (x := (t, r)) ⟨⟨ht, le_rfl⟩, trivial⟩
    have hv_lim : Tendsto (fun n ↦ deriv (fun y ↦ y * u n (t, y)) r) atTop (𝓝 (v (t, r))) :=
      (hstrip t ht).2.tendsto_at (x := (t, r)) ⟨⟨ht, le_rfl⟩, trivial⟩
    have hlim_val : Tendsto (fun n ↦ weightedVal κ (⇑(u m - u n)) t r) atTop
        (𝓝 (weightedVal κ (fun p ↦ u m p - w p) t r)) := by
      have hderiv_sub : ∀ n, deriv (fun y ↦ y * (u m - u n) (t, y)) r =
          deriv (fun y ↦ y * u m (t, y)) r - deriv (fun y ↦ y * u n (t, y)) r := fun n ↦ by
        have hfun : (fun y ↦ y * (u m - u n) (t, y)) =
            (fun y ↦ y * u m (t, y)) - fun y ↦ y * u n (t, y) := funext fun y ↦ by simp [mul_sub]
        rw [hfun, deriv_sub ((u m).differentiable_mul_snd ht r)
          ((u n).differentiable_mul_snd ht r)]
      have hderiv_w : deriv (fun y ↦ y * (u m (t, y) - w (t, y))) r =
          deriv (fun y ↦ y * u m (t, y)) r - v (t, r) := by
        have hfun : (fun y ↦ y * (u m (t, y) - w (t, y))) =
            (fun y ↦ y * u m (t, y)) - fun y ↦ y * w (t, y) := funext fun y ↦ by simp [mul_sub]
        rw [hfun, deriv_sub ((u m).differentiable_mul_snd ht r) (hw_diff ht r), hv_eq ht r]
      rw [weightedVal_def, hderiv_w]
      refine ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hw_lim).abs).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub hv_lim).abs)).congr fun n ↦ ?_
      rw [weightedVal_def, sub_apply, hderiv_sub n]
    refine le_of_tendsto hlim_val (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    exact (weightedVal_le_norm (u m - u n) ht hr0 hrt).trans (by
      simpa [dist_eq_norm] using (hN m hm n hn).le)
  obtain ⟨N₁, hN₁⟩ := hcauchy_val 1 zero_lt_one
  have hbdd_w : BddAbove (weightedValSet κ w) := by
    refine ⟨‖u N₁‖ + 1, ?_⟩
    rintro val ⟨t, r, ht, hr0, hrt, rfl⟩
    have hA : 0 ≤ weightA t r := (weightA_pos ht hr0).le
    have hB0 : 0 ≤ weightB t r := by linarith [one_le_weightB hrt]
    have hB : 0 ≤ weightB t r ^ (κ - 1) := by positivity
    have h1r : 0 ≤ 1 + r := by linarith
    have hderiv_split : deriv (fun y ↦ y * w (t, y)) r =
        deriv (fun y ↦ y * u N₁ (t, y)) r - deriv (fun y ↦ y * (u N₁ (t, y) - w (t, y))) r := by
      have hfun : (fun y ↦ y * w (t, y)) =
          (fun y ↦ y * u N₁ (t, y)) - fun y ↦ y * (u N₁ (t, y) - w (t, y)) :=
        funext fun y ↦ by simp only [Pi.sub_apply]; ring
      have hdiff_sub : DifferentiableAt ℝ (fun y ↦ y * (u N₁ (t, y) - w (t, y))) r := by
        have hfun2 : (fun y ↦ y * (u N₁ (t, y) - w (t, y))) =
            (fun y ↦ y * u N₁ (t, y)) - fun y ↦ y * w (t, y) :=
          funext fun y ↦ by simp only [Pi.sub_apply]; ring
        rw [hfun2]
        exact ((u N₁).differentiable_mul_snd ht r).sub (hw_diff ht r)
      rw [hfun, deriv_sub ((u N₁).differentiable_mul_snd ht r) hdiff_sub]
    have htri : weightedVal κ w t r ≤
        weightedVal κ (u N₁) t r + weightedVal κ (fun p ↦ u N₁ p - w p) t r := by
      rw [weightedVal_def, weightedVal_def, weightedVal_def]
      have h1 : |w (t, r)| ≤ |u N₁ (t, r)| + |u N₁ (t, r) - w (t, r)| := by
        calc |w (t, r)| = |u N₁ (t, r) - (u N₁ (t, r) - w (t, r))| := by ring_nf
          _ ≤ |u N₁ (t, r)| + |u N₁ (t, r) - w (t, r)| := abs_sub _ _
      have h2 : |deriv (fun y ↦ y * w (t, y)) r| ≤
          |deriv (fun y ↦ y * u N₁ (t, y)) r| +
            |deriv (fun y ↦ y * (u N₁ (t, y) - w (t, y))) r| := by
        rw [hderiv_split]
        exact abs_sub _ _
      have hm1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hA hB)
      have hm2 := mul_le_mul_of_nonneg_left h2 (div_nonneg (mul_nonneg hA hB) h1r)
      linarith
    exact htri.trans
      (add_le_add (weightedVal_le_norm (u N₁) ht hr0 hrt) (hN₁ N₁ le_rfl t r ht hr0 hrt))
  let wObj : WeightedRadialSpace κ :=
    { toFun := w
      zero_of_lt_one' := fun ht ↦ (hzero _ _ ht).1
      continuousOn' := hw_cont
      even' := heven
      differentiable_mul' := hw_diff
      continuousOn_deriv_mul' := hcont_deriv
      support_cone' := hsupp
      bddAbove' := hbdd_w }
  refine ⟨wObj, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hcauchy_val (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖u n - wObj‖ ≤ ε / 2 :=
    norm_le_of_forall_weightedVal_le (u n - wObj) fun t r ht hr0 hrt ↦ hN n hn t r ht hr0 hrt
  exact hle.trans_lt (half_lt_self hε)

/-- Concrete non-vacuity witness for `WeightedRadialSpace κ`: for every `κ : ℝ`, the smooth
compactly supported bump `(t, r) ↦ Real.smoothTransition (2 - t) * Real.smoothTransition (1 - r²)`
(truncated to `0` on `t < 1`) belongs to `WeightedRadialSpace κ` and is nonzero. -/
theorem weightedRadialSpace_nonzero_witness (κ : ℝ) :
    ∃ w : WeightedRadialSpace κ, w ≠ 0 := by
  classical
  let φ : ℝ → ℝ := fun r ↦ Real.smoothTransition (1 - r ^ 2)
  let η : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 - t)
  have hφ_cd : ContDiff ℝ ∞ φ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
  have hη_cd : ContDiff ℝ ∞ η :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  let f : ℝ × ℝ → ℝ := fun p ↦ if 1 ≤ p.1 then η p.1 * φ p.2 else 0
  have hzero : ∀ {t r : ℝ}, t < 1 → f (t, r) = 0 := fun ht ↦ by
    dsimp only [f]
    split_ifs with h
    · exact absurd h (not_le.mpr ht)
    · rfl
  have hcont : ContinuousOn f (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
    ((hη_cd.continuous.comp continuous_fst).mul
      (hφ_cd.continuous.comp continuous_snd)).continuousOn.congr fun p hp ↦ by
      dsimp only [f]
      split_ifs with h
      · rfl
      · exact absurd hp.1 h
  have heven : ∀ {t : ℝ}, 1 ≤ t → ∀ r : ℝ, f (t, -r) = f (t, r) := fun ht r ↦ by
    simp [f, ht, φ]
  have hdiff : ∀ {t : ℝ}, 1 ≤ t → Differentiable ℝ (fun r ↦ r * f (t, r)) := fun {t} ht ↦ by
    have hfun : (fun r : ℝ ↦ r * f (t, r)) = fun r ↦ r * (η t * φ r) :=
      funext fun r ↦ by simp [f, ht]
    rw [hfun]
    exact differentiable_id.mul (differentiable_const _ |>.mul (hφ_cd.differentiable (by simp)))
  have hderiv_eq : ∀ {t r : ℝ}, 1 ≤ t →
      deriv (fun y ↦ y * f (t, y)) r = η t * (φ r + r * deriv φ r) := by
    intro t r ht
    have hfun : (fun y : ℝ ↦ y * f (t, y)) = fun y ↦ η t * (y * φ y) :=
      funext fun y ↦ by simp [f, ht]; ring
    have hdφ : HasDerivAt φ (deriv φ r) r := (hφ_cd.differentiable (by simp) r).hasDerivAt
    have hd : HasDerivAt (fun y ↦ η t * (y * φ y)) (η t * (1 * φ r + r * deriv φ r)) r :=
      ((hasDerivAt_id r).mul hdφ).const_mul (η t)
    rw [hfun, hd.deriv, one_mul]
  have hcont_deriv : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ y * f (p.1, y)) p.2)
      (Set.Ici (1 : ℝ) ×ˢ Set.univ) := by
    have hcont_rhs : Continuous (fun p : ℝ × ℝ ↦ η p.1 * (φ p.2 + p.2 * deriv φ p.2)) :=
      (hη_cd.continuous.comp continuous_fst).mul
        ((hφ_cd.continuous.comp continuous_snd).add
          (continuous_snd.mul ((hφ_cd.continuous_deriv (by simp)).comp continuous_snd)))
    exact hcont_rhs.continuousOn.congr fun p hp ↦ hderiv_eq (t := p.1) (r := p.2) hp.1
  have hsupp : ∀ {t r : ℝ}, 1 ≤ t → t < |r| → f (t, r) = 0 := by
    intro t r ht hr
    have hr1 : 1 < |r| := ht.trans_lt hr
    have hle : 1 - r ^ 2 ≤ 0 := by
      have hsq : 1 < r ^ 2 := by rw [← sq_abs]; nlinarith
      linarith
    simp [f, ht, φ, Real.smoothTransition.zero_of_nonpos hle]
  have hcont_wv : ContinuousOn (fun p : ℝ × ℝ ↦ weightedVal κ f p.1 p.2)
      (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hA_cont : Continuous (fun p : ℝ × ℝ ↦ weightA p.1 p.2) := by
      simpa [weightA_def] using show Continuous (fun p : ℝ × ℝ ↦ 1 + p.1 + p.2) by fun_prop
    have hB_cont : ContinuousOn (fun p : ℝ × ℝ ↦ weightB p.1 p.2 ^ (κ - 1))
        (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1) := by
      refine ContinuousOn.rpow_const ?_ fun p hp ↦ Or.inl ?_
      · simpa [weightB_def] using
          (show Continuous (fun p : ℝ × ℝ ↦ 1 + p.1 - p.2) by fun_prop).continuousOn
      · rw [weightB_def]; linarith [hp.1.1, hp.2.2]
    have h1r_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (1 + p.2)⁻¹)
        (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1) :=
      ContinuousOn.inv₀ (by fun_prop) fun p hp ↦ by linarith [hp.2.1]
    have hf_sub : ContinuousOn f (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1) :=
      hcont.mono fun p hp ↦ ⟨hp.1.1, trivial⟩
    have hd_sub : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ y * f (p.1, y)) p.2)
        (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1) :=
      hcont_deriv.mono fun p hp ↦ ⟨hp.1.1, trivial⟩
    have hterm1 : ContinuousOn (fun p : ℝ × ℝ ↦ weightA p.1 p.2 * weightB p.1 p.2 ^ (κ - 1) *
        |f p|) (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1) :=
      ((hA_cont.continuousOn.mul hB_cont).mul hf_sub.abs)
    have hterm2 : ContinuousOn (fun p : ℝ × ℝ ↦ weightA p.1 p.2 * weightB p.1 p.2 ^ (κ - 1) /
        (1 + p.2) * |deriv (fun y ↦ y * f (p.1, y)) p.2|)
        (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1) := by
      have hdiv : ContinuousOn (fun p : ℝ × ℝ ↦ weightA p.1 p.2 * weightB p.1 p.2 ^ (κ - 1) /
          (1 + p.2)) (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1) :=
        ((hA_cont.continuousOn.mul hB_cont).mul h1r_cont).congr fun p _ ↦ by
          simp [div_eq_mul_inv]
      exact hdiv.mul hd_sub.abs
    exact (hterm1.add hterm2).congr fun p _ ↦ rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont_wv
  let M : ℝ := max C 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hbd : ∀ {t r : ℝ}, 1 ≤ t → 0 ≤ r → r ≤ t → weightedVal κ f t r ≤ M := by
    intro t r ht hr0 hrt
    by_cases ht2 : t ≤ 2
    · by_cases hr1 : r ≤ 1
      · exact ((le_abs_self _).trans (hC (t, r) ⟨⟨ht, ht2⟩, ⟨hr0, hr1⟩⟩)).trans
          (le_max_left _ _)
      · push Not at hr1
        have hopen : IsOpen { y : ℝ | 1 < y } := isOpen_lt continuous_const continuous_id
        have hev : (fun y ↦ y * f (t, y)) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hr1] with y hy
          have hle : 1 - y ^ 2 ≤ 0 := by nlinarith
          simp [f, ht, φ, Real.smoothTransition.zero_of_nonpos hle]
        have hfr0 : f (t, r) = 0 := by
          have hle : 1 - r ^ 2 ≤ 0 := by nlinarith
          simp [f, ht, φ, Real.smoothTransition.zero_of_nonpos hle]
        rw [weightedVal_def, hfr0, hev.deriv_eq, deriv_const]
        simpa [abs_zero] using hM0
    · push Not at ht2
      have hη0 : η t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      have hfun0 : (fun y ↦ y * f (t, y)) = fun _ ↦ (0 : ℝ) := funext fun y ↦ by
        simp [f, ht, hη0]
      have hfr0 : f (t, r) = 0 := by simp [f, ht, hη0]
      rw [weightedVal_def, hfr0, hfun0, deriv_const]
      simpa [abs_zero] using hM0
  let w : WeightedRadialSpace κ :=
    mkOfBounds f hzero hcont heven hdiff hcont_deriv hsupp M hbd
  refine ⟨w, fun hw0 ↦ ?_⟩
  have h10 : w (1, 0) = 1 := by
    have hη1 : η 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hφ0 : φ 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simp [w, mkOfBounds, f, hη1, hφ0]
  have hzero10 : w (1, 0) = 0 := by rw [hw0]; rfl
  linarith

end AlgebraAndNorm

end WeightedRadialSpace

end WeightedSpace

end Papers.arxiv_2608_29258

end
