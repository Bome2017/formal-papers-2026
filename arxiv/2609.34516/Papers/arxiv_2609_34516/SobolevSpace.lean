module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "On the
   Nazarov--Shcheglova Conjecture for Sharp Sobolev Inequalities: The Case (n,p)=(3,2)",
   arXiv:2609.34516 (v1), https://arxiv.org/abs/2609.34516. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# One-Dimensional Sobolev Spaces, Optimal Constants, and Rescaling

This module sets up the canonical one-dimensional Sobolev spaces on `(0, 1)` and `(-1, 1)` on top
of `TauCeti.Wkp` and `PaperLib.Analysis.Sobolev.OneDimensionalHigher`, defines the sharp
Sobolev constant `\lambda_3(n, k, p, q)` on `\mathring W_p^n(0, 1)`, defines the constrained
Hilbert-Sobolev space `X = \{V \in H_0^2(-1, 1) : \int_{-1}^1 V(t)\,dt = 0\}`, the constant `C_*`,
and the second-derivative operator `D^2 : X \to L^2(-1, 1)`.

## Main declarations

* `Papers.arxiv_2609_34516.sobolevDerivL`: continuous `k`-th weak derivative map
  `W^{n,p}(a, b) \toL[\mathbb{R}] L^p(a, b)` for `k \le n`.
* `Papers.arxiv_2609_34516.zeroBoundarySobolev01`: the zero-boundary Sobolev subspace
  `\mathring W_p^n(0, 1)`.
* `Papers.arxiv_2609_34516.lambda3`, `Papers.arxiv_2609_34516.IsExtremalLambda3`,
  `Papers.arxiv_2609_34516.IsSymmetricMidpoint01`: optimal Sobolev constant, extremals, and
  symmetry about `1 / 2`.
* `Papers.arxiv_2609_34516.spaceX`, `Papers.arxiv_2609_34516.constantCStar`,
  `Papers.arxiv_2609_34516.IsExtremalCStar`, `Papers.arxiv_2609_34516.operatorD2`: the
  zero-mean `H_0^2(-1, 1)` subspace `X`, sharp constant `C_*`, and second-derivative operator.

## Source correspondence

* `article.tex` (`arXiv:2609.34516v1`):
  * `\eqref{eq:lambda3}`: `zeroBoundarySobolev01`, `lambda3`, `IsExtremalLambda3`.
  * `\eqref{eq:X}`: `spaceX`.
  * `\eqref{eq:Cstar}`: `constantCStar`, `IsExtremalCStar`.
  * `\eqref{eq:D2}`: `operatorD2`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2609_34516

open TauCeti

/-- The open unit interval `(0, 1)`. -/
abbrev unitIoo : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- The open symmetric interval `(-1, 1)`. -/
abbrev symmIoo : Opens ℝ := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩

local instance instIsFiniteMeasureIoo01 :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩

local instance instIsFiniteMeasureIooM11 :
    IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) := ⟨by simp⟩

local instance instIsFiniteMeasureUnitIoo :
    IsFiniteMeasure (volume.restrict (unitIoo : Set ℝ)) := ⟨by simp⟩

local instance instIsFiniteMeasureSymmIoo :
    IsFiniteMeasure (volume.restrict (symmIoo : Set ℝ)) := ⟨by simp⟩

/-! ### Isometric identification of 1D iterated gradients with `ℝ` -/

/-- Evaluation at `1` in every slot identifies `TauCeti.IteratedGradient ℝ j` isometrically with
`ℝ`. -/
@[expose] def iteratedGradientRealEquiv : (j : ℕ) → IteratedGradient ℝ j ≃ₗᵢ[ℝ] ℝ
  | 0 => LinearIsometryEquiv.refl ℝ ℝ
  | j + 1 =>
      { toFun := fun A ↦ iteratedGradientRealEquiv j (A 1)
        invFun := fun c ↦
          (ContinuousLinearMap.id ℝ ℝ).smulRight ((iteratedGradientRealEquiv j).symm c)
        left_inv := fun A ↦ by
          refine ContinuousLinearMap.ext fun v ↦ ?_
          change ((ContinuousLinearMap.id ℝ ℝ).smulRight
            ((iteratedGradientRealEquiv j).symm (iteratedGradientRealEquiv j (A 1)))) v = A v
          rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
            LinearIsometryEquiv.symm_apply_apply]
          have hv : A v = v • A 1 := by
            simpa only [smul_eq_mul, mul_one] using map_smul A v (1 : ℝ)
          exact hv.symm
        right_inv := fun c ↦ by
          change iteratedGradientRealEquiv j
            (((ContinuousLinearMap.id ℝ ℝ).smulRight ((iteratedGradientRealEquiv j).symm c)) 1) = c
          rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
            LinearIsometryEquiv.apply_symm_apply]
        map_add' := fun A B ↦ by
          change iteratedGradientRealEquiv j ((A + B) 1) =
            iteratedGradientRealEquiv j (A 1) + iteratedGradientRealEquiv j (B 1)
          rw [add_apply, map_add]
        map_smul' := fun c A ↦ by
          change iteratedGradientRealEquiv j ((c • A) 1) =
            c • iteratedGradientRealEquiv j (A 1)
          rw [smul_apply, map_smul]
        norm_map' := fun A ↦ by
          change ‖iteratedGradientRealEquiv j (A 1)‖ = ‖A‖
          rw [LinearIsometryEquiv.norm_map]
          refine le_antisymm ?_ ?_
          · simpa only [norm_one, mul_one] using A.le_opNorm (1 : ℝ)
          · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
              have hv : A v = v • A 1 := by
                simpa only [smul_eq_mul, mul_one] using map_smul A v (1 : ℝ)
              rw [hv, norm_smul, Real.norm_eq_abs, mul_comm] }

theorem iteratedGradientRealEquiv_zero (x : ℝ) : iteratedGradientRealEquiv 0 x = x := rfl

theorem iteratedGradientRealEquiv_succ (j : ℕ) (A : IteratedGradient ℝ (j + 1)) :
    iteratedGradientRealEquiv (j + 1) A = iteratedGradientRealEquiv j (A 1) := rfl

/-! ### Truncation and weak derivatives on bounded intervals -/

section IntervalSobolev

variable (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Continuous linear truncation `W^{n,p}(a, b) →L[ℝ] W^{m,p}(a, b)` for `m ≤ n`. -/
@[expose] def truncateWkpL : {n m : ℕ} → (h : m ≤ n) →
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n →L[ℝ] Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p m
  | 0, m, h =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero h
      hm ▸ ContinuousLinearMap.id ℝ _
  | n + 1, m, h =>
      if h' : m = n + 1 then
        h' ▸ ContinuousLinearMap.id ℝ _
      else
        (truncateWkpL (Nat.le_of_lt_succ (lt_of_le_of_ne h h'))).comp (Wkp.lowerOrderL n)

@[simp]
theorem truncateWkpL_refl (n : ℕ) :
    truncateWkpL a b p (le_refl n) = ContinuousLinearMap.id ℝ _ := by
  cases n with
  | zero => rfl
  | succ n => simp [truncateWkpL]

theorem truncateWkpL_succ_of_le {m n : ℕ} (h : m ≤ n) :
    truncateWkpL a b p (Nat.le_succ_of_le h) =
      (truncateWkpL a b p h).comp (Wkp.lowerOrderL n) := by
  have hne : m ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le h)
  simp [truncateWkpL, hne]

theorem truncateWkpL_succ_apply {m n : ℕ} (h : m ≤ n)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (n + 1)) :
    truncateWkpL a b p (Nat.le_succ_of_le h) u =
      truncateWkpL a b p h (Wkp.lowerOrder n u) := by
  rw [truncateWkpL_succ_of_le, ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply]

/-- Continuous linear `k`-th weak derivative `W^{n,p}(a, b) →L[ℝ] L^p(a, b)` for `k ≤ n`. -/
@[expose] def sobolevDerivL (n k : ℕ) (hk : k ≤ n) :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n →L[ℝ] Lp ℝ p (volume.restrict (Ioo a b)) :=
  match k with
  | 0 => (Wkp.valueL 0).comp (truncateWkpL a b p hk)
  | j + 1 =>
      (((iteratedGradientRealEquiv j).toContinuousLinearEquiv.toContinuousLinearMap).compLpL
        p (volume.restrict (Ioo a b))).comp
        ((Wkp.iteratedGradientL j).comp (truncateWkpL a b p hk))

theorem sobolevDerivL_succ (n j : ℕ) (hk : j + 1 ≤ n) :
    sobolevDerivL a b p n (j + 1) hk =
      (((iteratedGradientRealEquiv j).toContinuousLinearEquiv.toContinuousLinearMap).compLpL
        p (volume.restrict (Ioo a b))).comp
        ((Wkp.iteratedGradientL j).comp (truncateWkpL a b p hk)) :=
  rfl

theorem sobolevDerivL_zero (n : ℕ) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    sobolevDerivL a b p n 0 (Nat.zero_le n) u = Wkp.value n u := by
  induction n with
  | zero =>
      rw [sobolevDerivL, truncateWkpL_refl, ContinuousLinearMap.comp_id, Wkp.valueL_apply]
  | succ n ih =>
      rw [sobolevDerivL, truncateWkpL_succ_of_le a b p (Nat.zero_le n),
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply]
      have h0 : (Wkp.valueL 0) ((truncateWkpL a b p (Nat.zero_le n)) (Wkp.lowerOrder n u)) =
          sobolevDerivL a b p n 0 (Nat.zero_le n) (Wkp.lowerOrder n u) := rfl
      rw [h0, ih, Wkp.value_succ]

theorem sobolevDerivL_one_two (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    sobolevDerivL a b p 2 1 (by decide) u = W1p.gradient (Wkp.lowerOrder 1 u) := by
  rw [sobolevDerivL, truncateWkpL_succ_of_le a b p (le_refl 1), truncateWkpL_refl,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Wkp.lowerOrderL_apply, Wkp.iteratedGradientL_apply, Wkp.iteratedGradient_zero]
  let eqv := (iteratedGradientRealEquiv 0).toContinuousLinearEquiv.toContinuousLinearMap
  apply Lp.ext
  filter_upwards [eqv.coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := p)
    (W1p.gradient (Wkp.lowerOrder 1 u))] with x hx
  exact hx

theorem sobolevDerivL_two_two_ae (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    (sobolevDerivL a b p 2 2 le_rfl u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ Wkp.iteratedGradient 1 u x 1 := by
  rw [sobolevDerivL, truncateWkpL_refl, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.comp_apply, Wkp.iteratedGradientL_apply]
  let eqv := (iteratedGradientRealEquiv 1).toContinuousLinearEquiv.toContinuousLinearMap
  filter_upwards [eqv.coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := p)
    (Wkp.iteratedGradient 1 u)] with x hx
  exact hx

theorem sobolevDerivL_one_three (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 3) :
    sobolevDerivL a b p 3 1 (by decide) u =
      W1p.gradient (Wkp.lowerOrder 1 (Wkp.lowerOrder 2 u)) := by
  have htr : truncateWkpL a b p (by decide : 1 ≤ 3) u =
      Wkp.lowerOrder 1 (Wkp.lowerOrder 2 u) := by
    rw [truncateWkpL_succ_apply a b p (by decide : 1 ≤ 2),
      truncateWkpL_succ_apply a b p (le_refl 1), truncateWkpL_refl,
      ContinuousLinearMap.id_apply]
  rw [sobolevDerivL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    htr, Wkp.iteratedGradientL_apply, Wkp.iteratedGradient_zero]
  let eqv := (iteratedGradientRealEquiv 0).toContinuousLinearEquiv.toContinuousLinearMap
  apply Lp.ext
  filter_upwards [eqv.coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := p)
    (W1p.gradient (Wkp.lowerOrder 1 (Wkp.lowerOrder 2 u)))] with x hx
  exact hx

theorem sobolevDerivL_two_three_ae (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 3) :
    (sobolevDerivL a b p 3 2 (by decide) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 u) x 1 := by
  have htr : truncateWkpL a b p (by decide : 2 ≤ 3) u = Wkp.lowerOrder 2 u := by
    rw [truncateWkpL_succ_apply a b p (le_refl 2), truncateWkpL_refl,
      ContinuousLinearMap.id_apply]
  rw [sobolevDerivL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    htr, Wkp.iteratedGradientL_apply]
  let eqv := (iteratedGradientRealEquiv 1).toContinuousLinearEquiv.toContinuousLinearMap
  filter_upwards [eqv.coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := p)
    (Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 u))] with x hx
  exact hx

theorem sobolevDerivL_three_three_ae (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 3) :
    (sobolevDerivL a b p 3 3 le_rfl u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ Wkp.iteratedGradient 2 u x 1 1 := by
  rw [sobolevDerivL, truncateWkpL_refl, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.comp_apply, Wkp.iteratedGradientL_apply]
  let eqv := (iteratedGradientRealEquiv 2).toContinuousLinearEquiv.toContinuousLinearMap
  filter_upwards [eqv.coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := p)
    (Wkp.iteratedGradient 2 u)] with x hx
  exact hx

private lemma hasWeakFDerivOn_sobolevDerivL_succ (m : ℕ)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (m + 2)) :
    HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (sobolevDerivL a b p (m + 2) (m + 1) (Nat.le_succ _) u)
      (fun x ↦ innerSL ℝ (sobolevDerivL a b p (m + 2) (m + 2) le_rfl u x)) := by
  let eqv0 := (iteratedGradientRealEquiv m).toContinuousLinearEquiv.toContinuousLinearMap
  let eqv1 := (iteratedGradientRealEquiv (m + 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have hH := (Wkp.hasWeakFDerivOn_iteratedGradient m u).clm_comp eqv0
  have hg : sobolevDerivL a b p (m + 2) (m + 1) (Nat.le_succ _) u =
      eqv0.compLpL p (volume.restrict (Ioo a b))
        (Wkp.iteratedGradient m (Wkp.lowerOrder (m + 1) u)) := by
    rw [sobolevDerivL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      truncateWkpL_succ_apply a b p (le_refl (m + 1)), truncateWkpL_refl,
      ContinuousLinearMap.id_apply, Wkp.iteratedGradientL_apply]
  have hh : sobolevDerivL a b p (m + 2) (m + 2) le_rfl u =
      eqv1.compLpL p (volume.restrict (Ioo a b))
        (Wkp.iteratedGradient (m + 1) u) := by
    rw [sobolevDerivL, truncateWkpL_refl, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.comp_apply, Wkp.iteratedGradientL_apply]
  refine (hH.congr_ae ?_).congr_ae_deriv ?_
  · rw [hg]
    filter_upwards [eqv0.coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := p)
      (Wkp.iteratedGradient m (Wkp.lowerOrder (m + 1) u))] with x hx
    exact hx.symm
  · rw [hh]
    filter_upwards [eqv1.coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := p)
      (Wkp.iteratedGradient (m + 1) u)] with x hx
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, hx, innerSL_apply_apply, real_inner_eq_re_inner,
      RCLike.re_to_real]
    have hv : Wkp.iteratedGradient (m + 1) u x v = v • Wkp.iteratedGradient (m + 1) u x 1 := by
      simpa only [smul_eq_mul, mul_one] using
        map_smul (Wkp.iteratedGradient (m + 1) u x) v (1 : ℝ)
    dsimp only [eqv0, eqv1]
    rw [hv, map_smul]
    change v * iteratedGradientRealEquiv m ((Wkp.iteratedGradient (m + 1) u x) 1) =
      ⟪iteratedGradientRealEquiv (m + 1) (Wkp.iteratedGradient (m + 1) u x), v⟫_ℝ
    rw [iteratedGradientRealEquiv_succ, real_inner_comm]
    exact mul_comm _ _

private def derivW1pOfSucc (m : ℕ)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (m + 2)) :
    W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p :=
  W1p.mk (sobolevDerivL a b p (m + 2) (m + 1) (Nat.le_succ _) u)
    (sobolevDerivL a b p (m + 2) (m + 2) le_rfl u)
    (hasWeakFDerivOn_sobolevDerivL_succ a b p m u)

private lemma value_derivW1pOfSucc (m : ℕ)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (m + 2)) :
    W1p.value (derivW1pOfSucc a b p m u) =
      sobolevDerivL a b p (m + 2) (m + 1) (Nat.le_succ _) u :=
  W1p.value_mk _ _ _

private lemma gradient_derivW1pOfSucc (m : ℕ)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (m + 2)) :
    W1p.gradient (derivW1pOfSucc a b p m u) =
      sobolevDerivL a b p (m + 2) (m + 2) le_rfl u :=
  W1p.gradient_mk _ _ _

/-- Iterated `W^{1,p}`-valued weak derivative `W^{k+1,p}(a, b) →L[ℝ] W^{1,p}(a, b)`. -/
def iteratedDerivW1pL (k : ℕ) :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1) →L[ℝ] W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p :=
  match k with
  | 0 => Wkp.firstOrderL 0
  | m + 1 =>
      let gL := sobolevDerivL a b p (m + 2) (m + 1) (Nat.le_succ _)
      let hL := sobolevDerivL a b p (m + 2) (m + 2) le_rfl
      LinearMap.mkContinuous
        { toFun := derivW1pOfSucc a b p m
          map_add' := fun u v ↦ by
            apply W1p.ext_value
            symm
            rw [value_derivW1pOfSucc, ← W1p.valueL_apply, map_add, W1p.valueL_apply,
              W1p.valueL_apply, value_derivW1pOfSucc, value_derivW1pOfSucc, map_add]
          map_smul' := fun c u ↦ by
            apply W1p.ext_value
            symm
            rw [RingHom.id_apply, value_derivW1pOfSucc, ← W1p.valueL_apply, map_smul,
              W1p.valueL_apply, value_derivW1pOfSucc, map_smul] }
        (‖gL‖ + ‖hL‖) fun u ↦ by
          calc
            ‖derivW1pOfSucc a b p m u‖ ≤
                ‖W1p.value (derivW1pOfSucc a b p m u)‖ +
                  ‖W1p.gradient (derivW1pOfSucc a b p m u)‖ :=
              W1p.norm_le_norm_value_add_norm_gradient _
            _ = ‖gL u‖ + ‖hL u‖ := by
              rw [value_derivW1pOfSucc, gradient_derivW1pOfSucc]
            _ ≤ ‖gL‖ * ‖u‖ + ‖hL‖ * ‖u‖ :=
              add_le_add (gL.le_opNorm u) (hL.le_opNorm u)
            _ = (‖gL‖ + ‖hL‖) * ‖u‖ := by ring

theorem iteratedDerivW1pL_zero :
    iteratedDerivW1pL a b p 0 = Wkp.firstOrderL 0 := by
  rw [iteratedDerivW1pL]

theorem value_iteratedDerivW1pL (k : ℕ)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) :
    W1p.value (iteratedDerivW1pL a b p k u) = sobolevDerivL a b p (k + 1) k (Nat.le_succ k) u := by
  cases k with
  | zero =>
      rw [iteratedDerivW1pL, Wkp.firstOrderL_apply, Wkp.value_firstOrder, sobolevDerivL_zero]
  | succ m =>
      exact value_derivW1pOfSucc a b p m u

theorem gradient_iteratedDerivW1pL_succ (m : ℕ)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (m + 2)) :
    W1p.gradient (iteratedDerivW1pL a b p (m + 1) u) =
      sobolevDerivL a b p (m + 2) (m + 2) le_rfl u :=
  gradient_derivW1pOfSucc a b p m u

/-- For `j < n`, the `j`-th weak derivative of `u ∈ W^{n,p}(a, b)` as an element of
`W^{1,p}(a, b)`. -/
def sobolevDerivW1pL (n j : ℕ) (hj : j < n) :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n →L[ℝ] W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p :=
  (iteratedDerivW1pL a b p j).comp (truncateWkpL a b p (Nat.succ_le_of_lt hj))

theorem sobolevDerivW1pL_apply (n j : ℕ) (hj : j < n)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    sobolevDerivW1pL a b p n j hj u =
      iteratedDerivW1pL a b p j (truncateWkpL a b p (Nat.succ_le_of_lt hj) u) := by
  rw [sobolevDerivW1pL, ContinuousLinearMap.comp_apply]

theorem value_sobolevDerivW1pL {n j : ℕ} (hj : j < n)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    W1p.value (sobolevDerivW1pL a b p n j hj u) =
      sobolevDerivL a b p n j hj.le u := by
  rw [sobolevDerivW1pL, ContinuousLinearMap.comp_apply, value_iteratedDerivW1pL]
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ m ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hm
      · simp
      · rw [truncateWkpL_succ_apply a b p (Nat.succ_le_of_lt hm), ih hm]
        cases j with
        | zero =>
            rw [sobolevDerivL_zero, sobolevDerivL_zero, Wkp.value_succ]
        | succ r =>
            rw [sobolevDerivL, sobolevDerivL, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.comp_apply, truncateWkpL_succ_apply a b p hm.le]

end IntervalSobolev

/-! ### Sobolev spaces on `(0, 1)`, `\mathring W_p^n(0, 1)`, and `\lambda_3(n, k, p, q)` -/

/-- The zero-boundary Sobolev space `\mathring W_p^n(0, 1)` consisting of functions in
`W_p^n(0, 1)` whose derivatives of order `j = 0, \dots, n - 1` vanish at `0` and `1`
(`\eqref{eq:lambda3}`). -/
@[expose] def zeroBoundarySobolev01 (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (Wkp volume unitIoo p n) where
  carrier := {u | ∀ (j : ℕ) (hj : j < n),
    W1p.intervalTraceL (zero_lt_one (α := ℝ)) (sobolevDerivW1pL 0 1 p n j hj u) = (0, 0)}
  zero_mem' j hj := by
    change W1p.intervalTraceL (zero_lt_one (α := ℝ)) (sobolevDerivW1pL 0 1 p n j hj 0) = (0, 0)
    rw [map_zero, map_zero]
    rfl
  add_mem' hu hv j hj := by
    change W1p.intervalTraceL (zero_lt_one (α := ℝ))
      (sobolevDerivW1pL 0 1 p n j hj (_ + _)) = (0, 0)
    rw [map_add, map_add, hu j hj, hv j hj, Prod.mk_add_mk, add_zero]
  smul_mem' c u hu j hj := by
    change W1p.intervalTraceL (zero_lt_one (α := ℝ))
      (sobolevDerivW1pL 0 1 p n j hj (c • _)) = (0, 0)
    rw [map_smul, map_smul, hu j hj, Prod.smul_mk, smul_zero]

theorem mem_zeroBoundarySobolev01_iff {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : Wkp volume unitIoo p n} :
    u ∈ zeroBoundarySobolev01 n p ↔
      ∀ (j : ℕ) (hj : j < n),
        W1p.intervalTraceL (zero_lt_one (α := ℝ)) (sobolevDerivW1pL 0 1 p n j hj u) = (0, 0) :=
  Iff.rfl

/-- For `k < n` and `1 ≤ q ≤ ∞`, the `k`-th derivative of `u ∈ \mathring W_p^n(0, 1)` viewed in
`L^q(0, 1)` via its continuous representative on `[0, 1]`. -/
@[expose] def sobolevDeriv01Lp (n k : ℕ) (hk : k < n) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : zeroBoundarySobolev01 n p) : Lp ℝ q (volume.restrict (Ioo (0 : ℝ) 1)) :=
  let rep : C(Icc (0 : ℝ) 1, ℝ) :=
    W1p.intervalRepresentativeL (zero_lt_one (α := ℝ)) (sobolevDerivW1pL 0 1 p n k hk u.1)
  let fn : ℝ → ℝ := fun x ↦ rep (projIcc (0 : ℝ) 1 zero_le_one x)
  have hmem : MemLp fn q (volume.restrict (Ioo (0 : ℝ) 1)) :=
    MemLp.of_bound (rep.continuous.comp continuous_projIcc).aestronglyMeasurable ‖rep‖
      (ae_of_all _ fun _ ↦ rep.norm_coe_le_norm _)
  hmem.toLp fn

theorem sobolevDeriv01Lp_def (n k : ℕ) (hk : k < n) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : zeroBoundarySobolev01 n p) :
    sobolevDeriv01Lp n k hk p q u =
      (MemLp.of_bound
        ((W1p.intervalRepresentativeL (zero_lt_one (α := ℝ))
          (sobolevDerivW1pL 0 1 p n k hk u.1)).continuous.comp
          continuous_projIcc).aestronglyMeasurable
        ‖W1p.intervalRepresentativeL (zero_lt_one (α := ℝ))
          (sobolevDerivW1pL 0 1 p n k hk u.1)‖
        (ae_of_all _ fun _ ↦ (W1p.intervalRepresentativeL (zero_lt_one (α := ℝ))
          (sobolevDerivW1pL 0 1 p n k hk u.1)).norm_coe_le_norm _)).toLp
        (fun x ↦ W1p.intervalRepresentativeL (zero_lt_one (α := ℝ))
          (sobolevDerivW1pL 0 1 p n k hk u.1) (projIcc (0 : ℝ) 1 zero_le_one x)) :=
  rfl

/-- The sharp Sobolev constant `\lambda_3(n, k, p, q)` for integers `n > k ≥ 0` and
`1 ≤ p, q ≤ ∞` (`\eqref{eq:lambda3}`). -/
@[expose] def lambda3 (n k : ℕ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] : ℝ :=
  if hk : k < n then
    sSup {r : ℝ | ∃ (u : zeroBoundarySobolev01 n p), u ≠ 0 ∧
      r = ‖sobolevDeriv01Lp n k hk p q u‖ / ‖sobolevDerivL 0 1 p n n le_rfl u.1‖}
  else 0

theorem lambda3_def (n k : ℕ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] :
    lambda3 n k p q =
      if hk : k < n then
        sSup {r : ℝ | ∃ (u : zeroBoundarySobolev01 n p), u ≠ 0 ∧
          r = ‖sobolevDeriv01Lp n k hk p q u‖ / ‖sobolevDerivL 0 1 p n n le_rfl u.1‖}
      else 0 :=
  rfl

/-- A nonzero function `u ∈ \mathring W_p^n(0, 1)` is an extremal function for
`\lambda_3(n, k, p, q)` if it achieves equality in `\eqref{eq:lambda3}`. -/
@[expose] def IsExtremalLambda3 (n k : ℕ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : zeroBoundarySobolev01 n p) : Prop :=
  ∃ (hk : k < n), u ≠ 0 ∧
    ‖sobolevDeriv01Lp n k hk p q u‖ =
      lambda3 n k p q * ‖sobolevDerivL 0 1 p n n le_rfl u.1‖

/-- Symmetry of a function `u ∈ W_p^n(0, 1)` (`n ≥ 1`) about the midpoint `x = 1 / 2`:
`u(1 - x) = u(x)` for all `x ∈ [0, 1]`. -/
@[expose] def IsSymmetricMidpoint01 {n : ℕ} (hn : 1 ≤ n) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Wkp volume unitIoo p n) : Prop :=
  ∀ x : Icc (0 : ℝ) 1,
    W1p.intervalRepresentativeL (zero_lt_one (α := ℝ))
      (sobolevDerivW1pL 0 1 p n 0 hn u)
      ⟨1 - x.1, ⟨sub_nonneg.2 x.2.2, sub_le_self 1 x.2.1⟩⟩ =
    W1p.intervalRepresentativeL (zero_lt_one (α := ℝ))
      (sobolevDerivW1pL 0 1 p n 0 hn u) x

/-! ### Constrained Sobolev space `X` on `(-1, 1)`, constant `C_*`, and operator `D^2` -/

/-- The constrained Sobolev space
`X = \{V \in H_0^2(-1, 1) : \int_{-1}^1 V(t)\,dt = 0\}` (`\eqref{eq:X}`). -/
@[expose] def spaceX : Submodule ℝ (Wkp volume symmIoo 2 2) where
  carrier := {V |
    W1p.intervalTraceL (by norm_num : (-1 : ℝ) < 1) (Wkp.firstOrderL 1 V) = (0, 0) ∧
    W1p.intervalTraceL (by norm_num : (-1 : ℝ) < 1) (Wkp.derivW1pL (-1) 1 2 V) = (0, 0) ∧
    ∫ t in Ioo (-1 : ℝ) 1, Wkp.value 2 V t = 0}
  zero_mem' := by
    refine ⟨?_, ?_, ?_⟩
    · rw [map_zero, map_zero]
      rfl
    · rw [map_zero, map_zero]
      rfl
    · have hae : (Wkp.value 2 (0 : Wkp volume symmIoo 2 2) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo (-1 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
        rw [← Wkp.valueL_apply, map_zero]
        exact Lp.coeFn_zero ℝ 2 _
      rw [integral_congr_ae hae, MeasureTheory.integral_zero]
  add_mem' {U V} hU hV := by
    refine ⟨?_, ?_, ?_⟩
    · rw [map_add, map_add, hU.1, hV.1, Prod.mk_add_mk, add_zero]
    · rw [map_add, map_add, hU.2.1, hV.2.1, Prod.mk_add_mk, add_zero]
    · have hae : (Wkp.value 2 (U + V) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
          fun t ↦ Wkp.value 2 U t + Wkp.value 2 V t := by
        rw [Wkp.value_add]
        exact Lp.coeFn_add (Wkp.value 2 U) (Wkp.value 2 V)
      have hU_int : IntegrableOn (Wkp.value 2 U : ℝ → ℝ) (Ioo (-1 : ℝ) 1) volume :=
        (Lp.memLp (Wkp.value 2 U)).integrable one_le_two
      have hV_int : IntegrableOn (Wkp.value 2 V : ℝ → ℝ) (Ioo (-1 : ℝ) 1) volume :=
        (Lp.memLp (Wkp.value 2 V)).integrable one_le_two
      rw [integral_congr_ae hae, integral_add hU_int hV_int, hU.2.2, hV.2.2, add_zero]
  smul_mem' c {V} hV := by
    refine ⟨?_, ?_, ?_⟩
    · rw [map_smul, map_smul, hV.1, Prod.smul_mk, smul_zero]
    · rw [map_smul, map_smul, hV.2.1, Prod.smul_mk, smul_zero]
    · have hae : (Wkp.value 2 (c • V) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
          fun t ↦ c * Wkp.value 2 V t := by
        rw [Wkp.value_smul]
        filter_upwards [Lp.coeFn_smul c (Wkp.value 2 V)] with t ht
        simpa [smul_eq_mul] using ht
      rw [integral_congr_ae hae, MeasureTheory.integral_const_mul, hV.2.2, mul_zero]

theorem mem_spaceX_iff {V : Wkp volume symmIoo 2 2} :
    V ∈ spaceX ↔
      W1p.intervalTraceL (by norm_num : (-1 : ℝ) < 1) (Wkp.firstOrderL 1 V) = (0, 0) ∧
      W1p.intervalTraceL (by norm_num : (-1 : ℝ) < 1) (Wkp.derivW1pL (-1) 1 2 V) = (0, 0) ∧
      ∫ t in Ioo (-1 : ℝ) 1, Wkp.value 2 V t = 0 :=
  Iff.rfl

/-- The second-derivative linear operator `D^2 : X →ₗ[ℝ] L^2(-1, 1)` (`\eqref{eq:D2}`). -/
@[expose] def operatorD2 : spaceX →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
  (sobolevDerivL (-1) 1 2 2 2 le_rfl).toLinearMap.comp spaceX.subtype

theorem operatorD2_apply (V : spaceX) :
    operatorD2 V = sobolevDerivL (-1) 1 2 2 2 le_rfl V.1 :=
  rfl

/-- The optimal constant
`C_* = \sup_{V \in X \setminus \{0\}} \|V\|_{L^1(-1, 1)} / \|V''\|_{L^2(-1, 1)}`
(`\eqref{eq:Cstar}`). -/
@[expose] def constantCStar : ℝ :=
  sSup {r : ℝ | ∃ (V : spaceX), V ≠ 0 ∧
    r = (∫ t in Ioo (-1 : ℝ) 1, |Wkp.value 2 V.1 t|) / ‖operatorD2 V‖}

theorem constantCStar_def :
    constantCStar =
      sSup {r : ℝ | ∃ (V : spaceX), V ≠ 0 ∧
        r = (∫ t in Ioo (-1 : ℝ) 1, |Wkp.value 2 V.1 t|) / ‖operatorD2 V‖} :=
  rfl

/-- A nonzero function `V ∈ X` is an extremal function for `\eqref{eq:Cstar}` if it attains the
supremum `C_*`. -/
@[expose] def IsExtremalCStar (V : spaceX) : Prop :=
  V ≠ 0 ∧ (∫ t in Ioo (-1 : ℝ) 1, |Wkp.value 2 V.1 t|) = constantCStar * ‖operatorD2 V‖

end Papers.arxiv_2609_34516

end
