module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Hindov, Evgeniy Lokharu, "On a class
   of sharp Sobolev type estimates with weights", arXiv:2605.25637,
   https://arxiv.org/abs/2605.25637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Papers.arxiv_2605_25637.ExplicitSolver
public import Papers.arxiv_2605_25637.SobolevEquiv

import PaperLib.Analysis.Sobolev.WkpReflexive
import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Existence of a Weighted Sobolev Minimizer via Tonelli's Direct Method

This module supplies the variational existence argument cited at the beginning of Section 2 of
`arXiv:2605.25637` (`Final_arxiv_valid.tex`, line 253).

## Main declarations

* `Papers.arxiv_2605_25637.inH1k0_eqOn_cauchyKernelIntegral`: Cauchy integral representation
  of every `u ∈ InH1k0 k` on `[0, 1]`.
* `Papers.arxiv_2605_25637.wkp0Rep` and `Papers.arxiv_2605_25637.pointEvalL`: canonical
  `C^m([0, 1])` representative and continuous point-evaluation dual functional on
  `TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)`.
* `Papers.arxiv_2605_25637.wkp0_norm_le_const_mul_iteratedGradient`: full Sobolev norm
  control by the highest weak derivative norm (`‖U‖ ≤ (m + 2) * ‖Wkp.iteratedGradient m U‖`).
* `Papers.arxiv_2605_25637.tendsto_integral_abs_mul_of_tendsto_weak` and
  `Papers.arxiv_2605_25637.exists_weighted_sobolev_minimizer`: weak sequential continuity of the
  weighted `L¹` constraint and attainment of a minimizer `u₀ ∈ H^k_0(0, 1)` for
  `∫_0^1 (u^{(k)})^2` subject to `∫_0^1 |u| ρ = 1`, via `TauCeti.Wkp0` reflexivity and Tonelli's
  direct method.

## Source correspondence

* `Final_arxiv_valid.tex` (`arXiv:2605.25637`):
  - Section 1 (`\eqref{inf}`, lines 125–129) and Section 2 (line 253), proving existence of a
    variational minimizer in `H^k_0(0, 1)`.

## Formalization Notes

* None.
-/

@[expose] public section

namespace Papers.arxiv_2605_25637

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff ENNReal Polynomial Topology

local instance instIsFiniteMeasureUnitIntervalOpenVar :
    IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) := by
  change IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1))
  exact ⟨by simp⟩

private lemma zero_le_one_v : (0 : ℝ) ≤ 1 := zero_le_one

/-! ### Cauchy integral representation of `H^k_0(0, 1)` -/

private lemma inH1k0_iteratedDeriv_eqOn_cauchy {k : ℕ} {u : ℝ → ℝ} (hu : InH1k0 k u) :
    ∀ n < k, ∀ x ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin (k - 1 - n) u (Icc (0 : ℝ) 1) x =
        cauchyKernelIntegral (iteratedDerivWithin k u (Icc (0 : ℝ) 1)) n x := by
  intro n
  induction n with
  | zero =>
    intro hn x hx
    rw [Nat.sub_zero, cauchyKernelIntegral_zero_order,
      hu.integral_iteratedDeriv (k - 1) (by omega) x hx, show k - 1 + 1 = k by omega]
  | succ n ih =>
    intro hn x hx
    have hn_lt : n < k := by omega
    have h_ih := ih hn_lt
    have hlt_left : k - 1 - (n + 1) < k := by omega
    rw [hu.integral_iteratedDeriv (k - 1 - (n + 1)) hlt_left x hx,
      show k - 1 - (n + 1) + 1 = k - 1 - n by omega,
      cauchyKernelIntegral_succ_eq_integral hu.intervalIntegrable_top n hx]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hx.1] at ht
    exact h_ih t ⟨ht.1, ht.2.trans hx.2⟩

/-- Every `u ∈ InH1k0 k` (`k ≥ 1`) equals `cauchyKernelIntegral u^{(k)} (k - 1)` on `[0, 1]`. -/
theorem inH1k0_eqOn_cauchyKernelIntegral {k : ℕ} {u : ℝ → ℝ} (hu : InH1k0 k u) :
    EqOn u (cauchyKernelIntegral (iteratedDerivWithin k u (Icc (0 : ℝ) 1)) (k - 1))
      (Icc (0 : ℝ) 1) := by
  intro x hx
  have hk1 : 1 ≤ k := hu.hk
  have h := inH1k0_iteratedDeriv_eqOn_cauchy hu (k - 1) (by omega) x hx
  rwa [Nat.sub_self, iteratedDerivWithin_zero] at h

/-! ### Canonical `Wkp0` representative and continuous point evaluation -/

/-- Canonical `C^m([0, 1])` representative of `U : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)`
in `InH1k0 (m + 1)`. -/
noncomputable def wkp0Rep (m : ℕ) (U : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)) : ℝ → ℝ :=
  Classical.choose (inH1k0_of_wkp0 U)

/-- The canonical representative `wkp0Rep m U` belongs to `InH1k0 (m + 1)`. -/
theorem wkp0Rep_inH1k0 (m : ℕ) (U : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)) :
    InH1k0 (m + 1) (wkp0Rep m U) :=
  (Classical.choose_spec (inH1k0_of_wkp0 U)).1

/-- The canonical representative `wkp0Rep m U` agrees a.e. on `(0, 1)` with
`Wkp.value (m + 1) U`. -/
theorem wkp0Rep_ae (m : ℕ) (U : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)) :
    (TauCeti.Wkp.value (m + 1) (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] wkp0Rep m U :=
  (Classical.choose_spec (inH1k0_of_wkp0 U)).2.1

/-- The top derivative `(wkp0Rep m U)^{(m + 1)}` agrees a.e. on `(0, 1)` with the evaluated
weak gradient `evalIteratedGradient m (Wkp.iteratedGradient m U x)`. -/
theorem wkp0Rep_deriv_ae (m : ℕ) (U : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)) :
    iteratedDerivWithin (m + 1) (wkp0Rep m U) (Icc (0 : ℝ) 1)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x => evalIteratedGradient m
        (TauCeti.Wkp.iteratedGradient m
          (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) x) :=
  (Classical.choose_spec (inH1k0_of_wkp0 U)).2.2

/-- Any continuous function on `[0, 1]` agreeing a.e. on `(0, 1)` with `Wkp.value (m + 1) U`
equals `wkp0Rep m U` everywhere on `[0, 1]`. -/
theorem wkp0Rep_eqOn_of_ae {m : ℕ} (U : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1))
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Icc (0 : ℝ) 1))
    (hv_ae : (TauCeti.Wkp.value (m + 1)
        (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v) :
    EqOn (wkp0Rep m U) v (Icc (0 : ℝ) 1) := by
  have hae : wkp0Rep m U =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v :=
    (wkp0Rep_ae m U).symm.trans hv_ae
  have hoo : EqOn (wkp0Rep m U) v (Ioo (0 : ℝ) 1) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioo
      (((wkp0Rep_inH1k0 m U).continuousOn_iteratedDeriv (Nat.succ_pos m)).mono
        Ioo_subset_Icc_self)
      (hv_cont.mono Ioo_subset_Icc_self)
  exact hoo.of_subset_closure
    ((wkp0Rep_inH1k0 m U).continuousOn_iteratedDeriv (Nat.succ_pos m)) hv_cont
    Ioo_subset_Icc_self (closure_Ioo (zero_lt_one' ℝ).ne).ge

/-- Additivity of `wkp0Rep m` on `[0, 1]`. -/
theorem wkp0Rep_add (m : ℕ) (U V : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)) :
    EqOn (wkp0Rep m (U + V)) (wkp0Rep m U + wkp0Rep m V) (Icc (0 : ℝ) 1) := by
  refine wkp0Rep_eqOn_of_ae (U + V)
    (((wkp0Rep_inH1k0 m U).continuousOn_iteratedDeriv (Nat.succ_pos m)).add
      ((wkp0Rep_inH1k0 m V).continuousOn_iteratedDeriv (Nat.succ_pos m))) ?_
  have hcoe : ((U + V : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)) :
      TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) = (U : _) + (V : _) :=
    Submodule.coe_add U V
  have hval : TauCeti.Wkp.value (m + 1)
      ((U + V : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)) :
        TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) =
      TauCeti.Wkp.value (m + 1) (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) +
        TauCeti.Wkp.value (m + 1) (V : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) := by
    rw [hcoe, TauCeti.Wkp.value_add]
  rw [hval]
  filter_upwards [Lp.coeFn_add
    (TauCeti.Wkp.value (m + 1) (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)))
    (TauCeti.Wkp.value (m + 1) (V : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1))),
    wkp0Rep_ae m U, wkp0Rep_ae m V] with x hx hU hV
  rw [hx, Pi.add_apply, hU, hV, Pi.add_apply]

/-- Scalar homogeneity of `wkp0Rep m` on `[0, 1]`. -/
theorem wkp0Rep_smul (m : ℕ) (c : ℝ) (U : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)) :
    EqOn (wkp0Rep m (c • U)) (c • wkp0Rep m U) (Icc (0 : ℝ) 1) := by
  refine wkp0Rep_eqOn_of_ae (c • U)
    (((wkp0Rep_inH1k0 m U).continuousOn_iteratedDeriv (Nat.succ_pos m)).const_smul c) ?_
  have hcoe : ((c • U : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)) :
      TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) = c • (U : _) :=
    Submodule.coe_smul c U
  have hval : TauCeti.Wkp.value (m + 1)
      ((c • U : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)) :
        TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) =
      c • TauCeti.Wkp.value (m + 1) (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) := by
    rw [hcoe, TauCeti.Wkp.value_smul]
  rw [hval]
  filter_upwards [Lp.coeFn_smul c
    (TauCeti.Wkp.value (m + 1) (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1))),
    wkp0Rep_ae m U] with x hx hU
  rw [hx, Pi.smul_apply, hU, Pi.smul_apply]

/-- Pointwise bound `|wkp0Rep m U x| ≤ ‖Wkp.iteratedGradient m U‖` for `x ∈ [0, 1]`. -/
theorem abs_wkp0Rep_le_norm_iteratedGradient (m : ℕ)
    (U : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |wkp0Rep m U x| ≤
      ‖TauCeti.Wkp.iteratedGradient m (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1))‖ := by
  have hle := abs_iteratedDerivWithin_le_sqrt_integral_sq (wkp0Rep_inH1k0 m U) 0
    (Nat.succ_pos m) x hx
  have h_eq : ∫ t in (0 : ℝ)..1,
      (iteratedDerivWithin (m + 1) (wkp0Rep m U) (Icc (0 : ℝ) 1) t) ^ 2 =
      ‖TauCeti.Wkp.iteratedGradient m (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1))‖ ^ 2 :=
    (norm_iteratedGradient_wkp0_eq (wkp0Rep_inH1k0 m U) (wkp0Rep_ae m U)).symm
  rw [iteratedDerivWithin_zero] at hle
  exact hle.trans_eq (by rw [h_eq, Real.sqrt_sq (norm_nonneg _)])

/-- Pointwise bound `|wkp0Rep m U x| ≤ ‖U‖` for `x ∈ [0, 1]`. -/
theorem abs_wkp0Rep_le_norm (m : ℕ) (U : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |wkp0Rep m U x| ≤ ‖U‖ := by
  have h1 := abs_wkp0Rep_le_norm_iteratedGradient m U hx
  have h2 := TauCeti.Wkp.norm_iteratedGradient_le m
    (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1))
  have hnorm : ‖(U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1))‖ = ‖U‖ := rfl
  exact (h1.trans h2).trans_eq hnorm

/-- Continuous point evaluation `U ↦ wkp0Rep m U x` for `x ∈ [0, 1]`. -/
noncomputable def pointEvalL (m : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    StrongDual ℝ (TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)) :=
  LinearMap.mkContinuous
    { toFun := fun U => wkp0Rep m U x
      map_add' := fun U V => wkp0Rep_add m U V hx
      map_smul' := fun c U => by simp [wkp0Rep_smul m c U hx, smul_eq_mul] }
    1
    fun U => by
      simpa only [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs] using
        abs_wkp0Rep_le_norm m U hx

/-- Application formula for `pointEvalL`: `pointEvalL m hx U = wkp0Rep m U x`. -/
theorem pointEvalL_apply (m : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (U : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)) :
    pointEvalL m hx U = wkp0Rep m U x := rfl

/-! ### Coercivity of `‖Wkp.iteratedGradient m U‖` on `Wkp0` -/

private lemma norm_value_le_norm_iteratedGradient (r : ℕ)
    (W : TauCeti.Wkp0 volume unitIntervalOpen 2 (r + 1)) :
    ‖TauCeti.Wkp.value (r + 1) (W : TauCeti.Wkp volume unitIntervalOpen 2 (r + 1))‖ ≤
      ‖TauCeti.Wkp.iteratedGradient r (W : TauCeti.Wkp volume unitIntervalOpen 2 (r + 1))‖ := by
  have hbd := Lp.norm_le_of_ae_bound
    (norm_nonneg (TauCeti.Wkp.iteratedGradient r
      (W : TauCeti.Wkp volume unitIntervalOpen 2 (r + 1))))
    (f := TauCeti.Wkp.value (r + 1) (W : TauCeti.Wkp volume unitIntervalOpen 2 (r + 1))) ?_
  · have hmeas_one :
        (measureUnivNNReal (volume.restrict (unitIntervalOpen : Set ℝ)) : ℝ) = 1 := by
      change ((volume.restrict (Ioo (0 : ℝ) 1)) univ).toReal = 1
      simp
    simpa only [hmeas_one, Real.one_rpow, one_mul] using hbd
  · filter_upwards [wkp0Rep_ae r W, ae_restrict_mem measurableSet_Ioo] with x hx hxoo
    rw [hx, Real.norm_eq_abs]
    exact abs_wkp0Rep_le_norm_iteratedGradient r W (Ioo_subset_Icc_self hxoo)

private lemma wkp0_norm_le_const_mul_sqrt_integral :
    ∀ (r : ℕ) (W : TauCeti.Wkp0 volume unitIntervalOpen 2 (r + 1)),
      ‖W‖ ≤ ((r : ℝ) + 2) *
        Real.sqrt (∫ x in (0 : ℝ)..1,
          (iteratedDerivWithin (r + 1) (wkp0Rep r W) (Icc (0 : ℝ) 1) x) ^ 2) := by
  intro r
  induction r with
  | zero =>
    intro W
    have htri := TauCeti.Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 0
      (W : TauCeti.Wkp volume unitIntervalOpen 2 1)
    have hlo : TauCeti.Wkp.lowerOrder 0 (W : TauCeti.Wkp volume unitIntervalOpen 2 1) =
        TauCeti.Wkp.value 1 (W : TauCeti.Wkp volume unitIntervalOpen 2 1) := by
      rw [TauCeti.Wkp.lowerOrder_zero, TauCeti.Wkp.value_one]
    have hval_le := norm_value_le_norm_iteratedGradient 0 W
    have h_eq : ∫ x in (0 : ℝ)..1,
        (iteratedDerivWithin 1 (wkp0Rep 0 W) (Icc (0 : ℝ) 1) x) ^ 2 =
        ‖TauCeti.Wkp.iteratedGradient 0 (W : TauCeti.Wkp volume unitIntervalOpen 2 1)‖ ^ 2 :=
      (norm_iteratedGradient_wkp0_eq (wkp0Rep_inH1k0 0 W) (wkp0Rep_ae 0 W)).symm
    have hsq : ‖TauCeti.Wkp.iteratedGradient 0 (W : TauCeti.Wkp volume unitIntervalOpen 2 1)‖ =
        Real.sqrt (∫ x in (0 : ℝ)..1,
          (iteratedDerivWithin (0 + 1) (wkp0Rep 0 W) (Icc (0 : ℝ) 1) x) ^ 2) := by
      change ‖TauCeti.Wkp.iteratedGradient 0 (W : TauCeti.Wkp volume unitIntervalOpen 2 1)‖ =
        Real.sqrt (∫ x in (0 : ℝ)..1,
          (iteratedDerivWithin 1 (wkp0Rep 0 W) (Icc (0 : ℝ) 1) x) ^ 2)
      rw [h_eq, Real.sqrt_sq (norm_nonneg _)]
    have hnorm : ‖W‖ = ‖(W : TauCeti.Wkp volume unitIntervalOpen 2 1)‖ := rfl
    rw [hlo] at htri
    calc
      ‖W‖ = ‖(W : TauCeti.Wkp volume unitIntervalOpen 2 1)‖ := hnorm
      _ ≤ ‖TauCeti.Wkp.value 1 (W : TauCeti.Wkp volume unitIntervalOpen 2 1)‖ +
            ‖TauCeti.Wkp.iteratedGradient 0 (W : TauCeti.Wkp volume unitIntervalOpen 2 1)‖ := htri
      _ ≤ 2 * ‖TauCeti.Wkp.iteratedGradient 0 (W : TauCeti.Wkp volume unitIntervalOpen 2 1)‖ := by
          linarith
      _ = ((0 : ℕ) + 2 : ℝ) * Real.sqrt (∫ x in (0 : ℝ)..1,
            (iteratedDerivWithin (0 + 1) (wkp0Rep 0 W) (Icc (0 : ℝ) 1) x) ^ 2) := by
          rw [← hsq]
          norm_num
  | succ r ih =>
    intro W
    let W' : TauCeti.Wkp0 volume unitIntervalOpen 2 (r + 1) := TauCeti.Wkp0.lowerOrderL (r + 1) W
    have htri := TauCeti.Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient (r + 1)
      (W : TauCeti.Wkp volume unitIntervalOpen 2 (r + 2))
    have hW'_coe : (W' : TauCeti.Wkp volume unitIntervalOpen 2 (r + 1)) =
        TauCeti.Wkp.lowerOrder (r + 1) (W : TauCeti.Wkp volume unitIntervalOpen 2 (r + 2)) :=
      TauCeti.Wkp0.coe_lowerOrderL (r + 1) W
    have hval_eq : TauCeti.Wkp.value (r + 1)
        (W' : TauCeti.Wkp volume unitIntervalOpen 2 (r + 1)) =
        TauCeti.Wkp.value (r + 2) (W : TauCeti.Wkp volume unitIntervalOpen 2 (r + 2)) := by
      rw [hW'_coe, ← TauCeti.Wkp.value_succ]
    have hrep_eqOn : EqOn (wkp0Rep r W') (wkp0Rep (r + 1) W) (Icc (0 : ℝ) 1) := by
      refine wkp0Rep_eqOn_of_ae W'
        ((wkp0Rep_inH1k0 (r + 1) W).continuousOn_iteratedDeriv (Nat.succ_pos (r + 1))) ?_
      rw [hval_eq]
      exact wkp0Rep_ae (r + 1) W
    have hderiv_eqOn : EqOn (iteratedDerivWithin (r + 1) (wkp0Rep r W') (Icc (0 : ℝ) 1))
        (iteratedDerivWithin (r + 1) (wkp0Rep (r + 1) W) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
      fun x hx => iteratedDerivWithin_congr hrep_eqOn hx
    let S := ∫ x in (0 : ℝ)..1,
      (iteratedDerivWithin (r + 2) (wkp0Rep (r + 1) W) (Icc (0 : ℝ) 1) x) ^ 2
    have hS_nn : 0 ≤ S :=
      intervalIntegral.integral_nonneg zero_le_one_v fun _ _ => sq_nonneg _
    have h_int_le :
        ∫ x in (0 : ℝ)..1,
            (iteratedDerivWithin (r + 1) (wkp0Rep r W') (Icc (0 : ℝ) 1) x) ^ 2 ≤ S := by
      have hcongr :
          ∫ x in (0 : ℝ)..1,
              (iteratedDerivWithin (r + 1) (wkp0Rep r W') (Icc (0 : ℝ) 1) x) ^ 2 =
            ∫ x in (0 : ℝ)..1,
              (iteratedDerivWithin (r + 1) (wkp0Rep (r + 1) W) (Icc (0 : ℝ) 1) x) ^ 2 := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le zero_le_one_v] at hx
        rw [hderiv_eqOn hx]
      rw [hcongr]
      have hcont := (wkp0Rep_inH1k0 (r + 1) W).continuousOn_iteratedDeriv (Nat.lt_succ_self (r + 1))
      have hint_sq : IntervalIntegrable (fun x =>
          (iteratedDerivWithin (r + 1) (wkp0Rep (r + 1) W) (Icc (0 : ℝ) 1) x) ^ 2) volume 0 1 :=
        (hcont.pow 2).intervalIntegrable_of_Icc zero_le_one_v
      have hmono := intervalIntegral.integral_mono_on zero_le_one_v hint_sq
        intervalIntegrable_const fun x hx => by
          have habs := abs_iteratedDerivWithin_le_sqrt_integral_sq (wkp0Rep_inH1k0 (r + 1) W)
            (r + 1) (Nat.lt_succ_self (r + 1)) x hx
          have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
          simpa only [sq_abs] using hsq
      have hconst_rhs : ∫ _x in (0 : ℝ)..1, Real.sqrt S ^ 2 = S := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, Real.sq_sqrt hS_nn]
      exact hmono.trans_eq hconst_rhs
    have hsqrt_le :
        Real.sqrt (∫ x in (0 : ℝ)..1,
            (iteratedDerivWithin (r + 1) (wkp0Rep r W') (Icc (0 : ℝ) 1) x) ^ 2) ≤
          Real.sqrt S := Real.sqrt_le_sqrt h_int_le
    have hW'_le : ‖W'‖ ≤ ((r : ℝ) + 2) * Real.sqrt S :=
      (ih W').trans (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))
    have h_eq : ∫ x in (0 : ℝ)..1,
        (iteratedDerivWithin (r + 2) (wkp0Rep (r + 1) W) (Icc (0 : ℝ) 1) x) ^ 2 =
        ‖TauCeti.Wkp.iteratedGradient (r + 1)
          (W : TauCeti.Wkp volume unitIntervalOpen 2 (r + 2))‖ ^ 2 :=
      (norm_iteratedGradient_wkp0_eq (wkp0Rep_inH1k0 (r + 1) W) (wkp0Rep_ae (r + 1) W)).symm
    have hgrad_eq :
        ‖TauCeti.Wkp.iteratedGradient (r + 1)
            (W : TauCeti.Wkp volume unitIntervalOpen 2 (r + 2))‖ = Real.sqrt S := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← h_eq]
    have hW'_norm :
        ‖TauCeti.Wkp.lowerOrder (r + 1) (W : TauCeti.Wkp volume unitIntervalOpen 2 (r + 2))‖ =
          ‖W'‖ := by
      rw [← hW'_coe]
      rfl
    change ‖(W : TauCeti.Wkp volume unitIntervalOpen 2 (r + 2))‖ ≤ _
    rw [hW'_norm, hgrad_eq] at htri
    push_cast
    linarith

/-- Full Sobolev norm coercivity bound on `TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)`:
`‖U‖ ≤ (m + 2) * ‖TauCeti.Wkp.iteratedGradient m U‖`. -/
theorem wkp0_norm_le_const_mul_iteratedGradient (m : ℕ)
    (U : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)) :
    ‖U‖ ≤ ((m : ℝ) + 2) *
      ‖TauCeti.Wkp.iteratedGradient m (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1))‖ := by
  have h := wkp0_norm_le_const_mul_sqrt_integral m U
  have h_eq : ∫ x in (0 : ℝ)..1,
      (iteratedDerivWithin (m + 1) (wkp0Rep m U) (Icc (0 : ℝ) 1) x) ^ 2 =
      ‖TauCeti.Wkp.iteratedGradient m (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1))‖ ^ 2 :=
    (norm_iteratedGradient_wkp0_eq (wkp0Rep_inH1k0 m U) (wkp0Rep_ae m U)).symm
  exact h.trans_eq (by rw [h_eq, Real.sqrt_sq (norm_nonneg _)])

/-! ### Positivity, weak sequential continuity, and minimizer existence -/

/-- If `f` is continuous on `[0, 1]` and strictly positive on `(0, 1)`, and `ρ ≥ 0` a.e. on
`(0, 1)` with `0 < ∫_0^1 ρ`, then `0 < ∫_0^1 f(x) ρ(x) dx`. -/
theorem integral_pos_of_pos_on_Ioo {f ρ : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc (0 : ℝ) 1))
    (hf_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < f x) (hρ_int : IntervalIntegrable ρ volume 0 1)
    (hρ_nn : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → 0 ≤ ρ x)
    (hρ_pos : 0 < ∫ x in (0 : ℝ)..1, ρ x) :
    0 < ∫ x in (0 : ℝ)..1, f x * ρ x := by
  have hf_uIcc : ContinuousOn f (uIcc (0 : ℝ) 1) := by
    rwa [uIcc_of_le zero_le_one_v]
  have h_all_int : IntervalIntegrable (fun x => f x * ρ x) volume 0 1 :=
    hρ_int.continuousOn_mul hf_uIcc
  have h_nn_Ioc : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)), 0 ≤ f x * ρ x := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hρ_nn, volume.ae_ne 1] with x hxρ hx1 hxIoc
    have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hxIoc.1, lt_of_le_of_ne hxIoc.2 hx1⟩
    exact mul_nonneg (hf_pos x hx_oo).le (hxρ hx_oo)
  have h_nonneg : 0 ≤ ∫ x in (0 : ℝ)..1, f x * ρ x := by
    rw [intervalIntegral.integral_of_le zero_le_one_v]
    exact integral_nonneg_of_ae h_nn_Ioc
  refine lt_of_le_of_ne h_nonneg fun hzero => ?_
  have hzero' : ∫ x in Ioc (0 : ℝ) 1, f x * ρ x = 0 := by
    rw [← intervalIntegral.integral_of_le zero_le_one_v]
    exact hzero.symm
  have h_int_Ioc : IntegrableOn (fun x => f x * ρ x) (Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one_v).mp h_all_int
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae h_nn_Ioc h_int_Ioc).mp hzero'
  have hae_ρ0 : ρ =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    have hae0' := (ae_restrict_iff' measurableSet_Ioc).mp hae0
    filter_upwards [hae0', volume.ae_ne 1] with x hx0 hx1 hxIoc
    have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hxIoc.1, lt_of_le_of_ne hxIoc.2 hx1⟩
    exact (mul_eq_zero.mp (hx0 hxIoc)).resolve_left (hf_pos x hx_oo).ne'
  have hρ_zero : ∫ x in (0 : ℝ)..1, ρ x = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one_v, integral_congr_ae hae_ρ0]
    simp
  linarith

/-- Weak convergence `U_n ⇀ U₀` in `TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)` implies
`∫_0^1 |u_n(x)| ρ(x) dx → ∫_0^1 |u₀(x)| ρ(x) dx` for any `ρ ∈ L^1(0, 1)`. -/
theorem tendsto_integral_abs_mul_of_tendsto_weak {m : ℕ} {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable ρ volume 0 1)
    {U : ℕ → TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)}
    {U₀ : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)}
    (hlim : Tendsto (fun n => toWeakSpace ℝ _ (U n)) atTop (𝓝 (toWeakSpace ℝ _ U₀))) :
    Tendsto (fun n => ∫ x in (0 : ℝ)..1, |wkp0Rep m (U n) x| * ρ x) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, |wkp0Rep m U₀ x| * ρ x)) := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one_v]
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hlim.isBounded_range_of_toWeakSpace
  let bound : ℝ → ℝ := fun x => max M 0 * |ρ x|
  have hρ_Ioc : Integrable ρ (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one_v).mp hρ_int
  have hbound_int : Integrable bound (volume.restrict (Ioc (0 : ℝ) 1)) :=
    hρ_Ioc.abs.const_mul (max M 0)
  refine MeasureTheory.tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
  · intro n
    have hcont : ContinuousOn (fun x => |wkp0Rep m (U n) x|) (Ioc (0 : ℝ) 1) :=
      ((wkp0Rep_inH1k0 m (U n)).continuousOn_iteratedDeriv (Nat.succ_pos m)).abs.mono
        Ioc_subset_Icc_self
    exact (hcont.aestronglyMeasurable measurableSet_Ioc).mul hρ_Ioc.aestronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
    have hU_le : |wkp0Rep m (U n) x| ≤ max M 0 :=
      ((abs_wkp0Rep_le_norm m (U n) hxIcc).trans (hM (U n) (mem_range_self n))).trans
        (le_max_left M 0)
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_right hU_le (abs_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
    have hpt : Tendsto (fun n => wkp0Rep m (U n) x) atTop (𝓝 (wkp0Rep m U₀ x)) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim (pointEvalL m hxIcc)
    exact (hpt.abs).mul_const (ρ x)

private lemma poly_comp_one_sub_deriv (P : ℝ[X]) :
    ∀ r x, iteratedDeriv r (fun t => P.eval (1 - t)) x =
      (-1 : ℝ) ^ r * iteratedDeriv r (fun t => P.eval t) (1 - x) := by
  intro r
  induction r with
  | zero => intro x; simp
  | succ r ih =>
    intro x
    have heq : iteratedDeriv r (fun t => P.eval (1 - t)) =
        fun t => (-1 : ℝ) ^ r * (Polynomial.derivative^[r] P).eval (1 - t) := by
      ext t
      rw [ih t, Polynomial.iteratedDeriv]
    have hcomp : HasDerivAt (fun t => (-1 : ℝ) ^ r * (Polynomial.derivative^[r] P).eval (1 - t))
        ((-1 : ℝ) ^ (r + 1) * (Polynomial.derivative^[r + 1] P).eval (1 - x)) x := by
      have hd1 : HasDerivAt (fun t => 1 - t) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
      have hd2 := ((Polynomial.derivative^[r] P).hasDerivAt (1 - x)).comp x hd1
      have hd3 := hd2.const_mul ((-1 : ℝ) ^ r)
      have heq_rhs : (-1 : ℝ) ^ r *
          ((Polynomial.derivative (Polynomial.derivative^[r] P)).eval (1 - x) * (-1)) =
          (-1 : ℝ) ^ (r + 1) * (Polynomial.derivative^[r + 1] P).eval (1 - x) := by
        rw [Function.iterate_succ_apply', pow_succ]
        ring
      rwa [heq_rhs] at hd3
    rw [iteratedDeriv_succ, heq, hcomp.deriv, Polynomial.iteratedDeriv]

private lemma testBump_inH1k0 (m : ℕ) :
    InH1k0 (m + 1) (fun x : ℝ => x ^ (m + 1) * (1 - x) ^ (m + 1)) := by
  let P : ℝ[X] := Polynomial.X ^ (m + 1) * (1 - Polynomial.X) ^ (m + 1)
  have hu_eval : (fun x : ℝ => x ^ (m + 1) * (1 - x) ^ (m + 1)) = fun x => P.eval x := by
    ext x
    simp [P]
  have hu_cd : ContDiff ℝ (m + 1 : ℕ) (fun x : ℝ => x ^ (m + 1) * (1 - x) ^ (m + 1)) := by
    fun_prop
  refine inH1k0_of_contDiffOn (Nat.succ_pos m) hu_cd.contDiffOn fun j hj => ?_
  have h0 : iteratedDeriv j (fun x : ℝ => x ^ (m + 1) * (1 - x) ^ (m + 1)) 0 = 0 := by
    have hcd1 : ContDiffAt ℝ j (fun x : ℝ => x ^ (m + 1)) 0 := by fun_prop
    have hcd2 : ContDiffAt ℝ j (fun x : ℝ => (1 - x) ^ (m + 1)) 0 := by fun_prop
    change iteratedDeriv j ((fun x : ℝ => x ^ (m + 1)) * fun x : ℝ => (1 - x) ^ (m + 1)) 0 = 0
    rw [iteratedDeriv_mul hcd1 hcd2]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    have him : i < m + 1 := lt_of_le_of_lt hi hj
    simp [iteratedDeriv_pow, zero_pow (by omega : m + 1 - i ≠ 0)]
  have hsymm : (fun t => P.eval (1 - t)) = fun t => P.eval t := by
    ext t
    simp only [P, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X]
    ring
  have h0w : iteratedDerivWithin j (fun x : ℝ => x ^ (m + 1) * (1 - x) ^ (m + 1))
      (Icc (0 : ℝ) 1) 0 = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
      (hu_cd.contDiffAt.of_le (by exact_mod_cast hj.le)) (left_mem_Icc.mpr zero_le_one_v), h0]
  have h1w : iteratedDerivWithin j (fun x : ℝ => x ^ (m + 1) * (1 - x) ^ (m + 1))
      (Icc (0 : ℝ) 1) 1 = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
      (hu_cd.contDiffAt.of_le (by exact_mod_cast hj.le)) (right_mem_Icc.mpr zero_le_one_v)]
    have h1 := poly_comp_one_sub_deriv P j 0
    rw [hsymm, sub_zero, ← hu_eval, h0] at h1
    have hsign : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    exact (mul_eq_zero.mp h1.symm).resolve_left hsign
  exact ⟨h0w, h1w⟩

/-- Existence of a variational minimizer `u₀ ∈ H^k_0(0, 1)` minimizing `∫_0^1 (u^{(k)})^2`
subject to `∫_0^1 |u| ρ = 1`. -/
theorem exists_weighted_sobolev_minimizer {k : ℕ} (hk : 1 ≤ k) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable ρ volume 0 1)
    (hρ_nn : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → 0 ≤ ρ x)
    (hρ_pos : 0 < ∫ x in (0 : ℝ)..1, ρ x) :
    ∃ u₀ : ℝ → ℝ, InH1k0 k u₀ ∧ (∫ x in (0 : ℝ)..1, |u₀ x| * ρ x = 1) ∧
      ∀ v : ℝ → ℝ, InH1k0 k v → (∫ x in (0 : ℝ)..1, |v x| * ρ x = 1) →
        ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x) ^ 2 ≤
          ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k v (Icc (0 : ℝ) 1) x) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  let E := TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)
  let C : Set E := {U : E | ∫ x in (0 : ℝ)..1, |wkp0Rep m U x| * ρ x = 1}
  let ψ : E → ℝ := fun U =>
    ‖TauCeti.Wkp.iteratedGradient m (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1))‖ ^ 2
  let φ : E → EReal := fun U => (ψ U : EReal)
  have hC_ne : C.Nonempty := by
    let b : ℝ → ℝ := fun x => x ^ (m + 1) * (1 - x) ^ (m + 1)
    have hb_inH1 := testBump_inH1k0 m
    have hb_pos : 0 < ∫ x in (0 : ℝ)..1, |b x| * ρ x := by
      refine integral_pos_of_pos_on_Ioo (hb_inH1.continuousOn_iteratedDeriv (Nat.succ_pos m)).abs
        (fun x hx => abs_pos.mpr (by
          dsimp [b]
          exact (mul_pos (pow_pos hx.1 _) (pow_pos (sub_pos.mpr hx.2) _)).ne'))
        hρ_int hρ_nn hρ_pos
    let b1 : ℝ → ℝ := (∫ x in (0 : ℝ)..1, |b x| * ρ x)⁻¹ • b
    have hb1_inH1 : InH1k0 (m + 1) b1 := hb_inH1.smul _
    have hb1_norm : ∫ x in (0 : ℝ)..1, |b1 x| * ρ x = 1 := by
      have heq : (fun x => |b1 x| * ρ x) =
          fun x => (∫ y in (0 : ℝ)..1, |b y| * ρ y)⁻¹ * (|b x| * ρ x) := by
        ext x
        simp only [b1, Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_pos (inv_pos.mpr hb_pos)]
        ring
      rw [heq, intervalIntegral.integral_const_mul, inv_mul_cancel₀ hb_pos.ne']
    obtain ⟨U, hU_val, _⟩ := exists_wkp0_of_inH1k0 hb1_inH1
    have hrep : EqOn (wkp0Rep m U) b1 (Icc (0 : ℝ) 1) :=
      wkp0Rep_eqOn_of_ae U (hb1_inH1.continuousOn_iteratedDeriv (Nat.succ_pos m)) hU_val
    refine ⟨U, ?_⟩
    have hcongr : ∫ x in (0 : ℝ)..1, |wkp0Rep m U x| * ρ x =
        ∫ x in (0 : ℝ)..1, |b1 x| * ρ x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one_v] at hx
      rw [hrep hx]
    change ∫ x in (0 : ℝ)..1, |wkp0Rep m U x| * ρ x = 1
    rw [hcongr, hb1_norm]
  have hC_closed : TauCeti.IsWeakSeqClosed C := by
    rw [TauCeti.isWeakSeqClosed_iff]
    intro U U₀ hUC hlim
    have ht := tendsto_integral_abs_mul_of_tendsto_weak hρ_int hlim
    have hconst : Tendsto (fun n => ∫ x in (0 : ℝ)..1, |wkp0Rep m (U n) x| * ρ x)
        atTop (𝓝 1) := by
      simpa only [show (fun n => ∫ x in (0 : ℝ)..1, |wkp0Rep m (U n) x| * ρ x) = fun _ => (1 : ℝ)
        from funext fun n => hUC n] using tendsto_const_nhds
    exact tendsto_nhds_unique ht hconst
  let T : E →L[ℝ] Lp (TauCeti.IteratedGradient ℝ m) 2
      (volume.restrict (unitIntervalOpen : Set ℝ)) :=
    (TauCeti.Wkp.iteratedGradientL m).comp
      (TauCeti.wkp0Submodule volume unitIntervalOpen 2 (m + 1)).toSubmodule.subtypeL
  have hψ_eq : ψ = fun U => ‖T U‖ ^ 2 := funext fun U => by
    change ‖TauCeti.Wkp.iteratedGradient m
        (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1))‖ ^ 2 =
      ‖(TauCeti.Wkp.iteratedGradientL m)
        (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1))‖ ^ 2
    rw [TauCeti.Wkp.iteratedGradientL_apply]
  have hψ_conv : ConvexOn ℝ univ ψ := ⟨convex_univ, fun x _ y _ a b ha hb hab => by
    have htri : ‖T (a • x + b • y)‖ ≤ a * ‖T x‖ + b * ‖T y‖ := by
      rw [map_add, map_smul, map_smul]
      exact (norm_add_le _ _).trans (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : 0 ≤ a * b * (‖T x‖ - ‖T y‖) ^ 2 := by positivity
    rw [hψ_eq]
    simp only [smul_eq_mul]
    nlinarith⟩
  have hψ_cont : Continuous ψ := by
    rw [hψ_eq]
    exact (T.continuous.norm).pow 2
  have hφ_lsc : TauCeti.IsWeakSeqLowerSemicontinuousOn φ C :=
    (hψ_conv.isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
      (hψ_cont.lowerSemicontinuous.lowerSemicontinuousOn univ)).mono (subset_univ C)
  have hφ_coerc : TauCeti.IsNormCoerciveOn φ C := by
    refine TauCeti.isNormCoerciveOn_of_rpow_norm_le
      (α := (((m : ℝ) + 2) ^ 2)⁻¹) (β := 0) (p := 2) (by positivity) (by norm_num) fun U _ => ?_
    rw [EReal.coe_le_coe_iff, sub_zero, Real.rpow_two]
    have hbd := wkp0_norm_le_const_mul_iteratedGradient m U
    have hsq := pow_le_pow_left₀ (norm_nonneg U) hbd 2
    rw [mul_pow] at hsq
    change (((m : ℝ) + 2) ^ 2)⁻¹ * ‖U‖ ^ 2 ≤ ψ U
    rw [inv_mul_le_iff₀ (by positivity)]
    exact hsq
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) :=
    TauCeti.Wkp0.surjective_inclusionInDoubleDual (by norm_num : (1 : ℝ≥0∞) < 2)
      (by simp : (2 : ℝ≥0∞) ≠ ⊤) (m + 1)
  obtain ⟨U₀, hU₀C, hU₀_min, _⟩ :=
    TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn hrefl hC_ne hC_closed hφ_lsc
      (Or.inr hφ_coerc)
  refine ⟨wkp0Rep m U₀, wkp0Rep_inH1k0 m U₀, hU₀C, fun v hv hv_norm => ?_⟩
  obtain ⟨V, hV_val, _⟩ := exists_wkp0_of_inH1k0 hv
  have hV_rep : EqOn (wkp0Rep m V) v (Icc (0 : ℝ) 1) :=
    wkp0Rep_eqOn_of_ae V (hv.continuousOn_iteratedDeriv (Nat.succ_pos m)) hV_val
  have hVC : V ∈ C := by
    have hcongr : ∫ x in (0 : ℝ)..1, |wkp0Rep m V x| * ρ x =
        ∫ x in (0 : ℝ)..1, |v x| * ρ x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one_v] at hx
      rw [hV_rep hx]
    change ∫ x in (0 : ℝ)..1, |wkp0Rep m V x| * ρ x = 1
    rw [hcongr, hv_norm]
  have hmin_r := EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hU₀_min V hVC)
  dsimp only [ψ] at hmin_r
  rwa [norm_iteratedGradient_wkp0_eq (wkp0Rep_inH1k0 m U₀) (wkp0Rep_ae m U₀),
    norm_iteratedGradient_wkp0_eq hv hV_val] at hmin_r

end Papers.arxiv_2605_25637
