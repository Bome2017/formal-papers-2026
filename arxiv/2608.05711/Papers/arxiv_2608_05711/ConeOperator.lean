module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ao Xiao, "Positive solutions to
   semipositone problems with mean curvature operator in Minkowski space", arXiv:2608.05711,
   https://arxiv.org/abs/2608.05711v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ao Xiao, "Positive solutions to semipositone
problems with mean curvature operator in Minkowski space", arXiv:2608.05711 (v1),
https://arxiv.org/abs/2608.05711v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2608_05711/README.md.
-/

public import PaperLib.Analysis.FixedPoint.ConeOmittedDirection
public import PaperLib.Analysis.ODE.MixedSturmEigen
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2608_05711.MinkowskiOperator
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Algebra
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Weighted $C^1([0, 1])$ Cone and Completely Continuous Integral Operator

This module formalizes the weighted Banach space $C^1([0, 1])$ equipped with the scaled norm
$\|(u, \varepsilon u')\| = \max(\|u\|_\infty, \varepsilon \|u'\|_\infty)$, the positive cone
$K = \{u \in C^1([0, 1]) \mid u(t) \ge \delta_\beta G_\beta(t, t) \|u\|_\infty\}$, principal
eigenfunction membership $\phi_1(b) \in K \setminus \{0\}$, complete continuity of the nonlinear
Green's operator $(A u)(t) = \int_0^1 G_\beta(t, s) (f(s, u(s)) h(u'(s)) + \beta(s) u(s))\,ds$
on truncated cone balls $K_R$ ($0 \le R < 1$), and the one-to-one correspondence between positive
solutions of the Minkowski mixed boundary value problem and nontrivial fixed points of $A$ in $K$
under standard Lean axioms, following Section 2 of Ao Xiao, *Positive solutions to semipositone
problems with mean curvature operator in Minkowski space* (`arXiv:2608.05711v1`,
https://arxiv.org/abs/2608.05711v1).

## Main declarations

* Weighted $C^1([0, 1])$ Banach carrier: `I01`, `C0`, `extendC0`, `scaledC1Submodule`,
  `isClosed_scaledC1Submodule`, `ScaledC1`, `c1Val`, `c1ScaledDeriv`, `c1Deriv`, `c1Fun`,
  `c1DerivFun`, `norm_c1Val_le_norm`, `mul_norm_c1Deriv_le_norm`, `c1Fun_le_norm_c1Val`,
  `abs_c1DerivFun_le`, `contDiffOn_one_c1Fun`, `derivWithin_c1Fun_eq`, `mkScaledC1`.
* Positive cone and principal eigenfunction: `positiveCone`, `isProperConvexCone_positiveCone`,
  `c1Fun_nonneg_of_mem_positiveCone`, `firstEigScaledC1`, `firstEigScaledC1_mem_positiveCone`,
  `norm_c1Val_firstEigScaledC1`, `firstEigScaledC1_ne_zero`.
* Nonlinear Green's operator and fixed-point correspondence: `nonlinearityTerm`, `nonlinearOp`,
  `c1Fun_nonlinearOp_eq`, `c1DerivFun_nonlinearOp_eq`, `mapsTo_nonlinearOp_positiveCone`,
  `continuousOn_nonlinearOp`, `isCompact_closure_image_nonlinearOp`,
  `isPositiveMinkowskiMixedSol_of_fixedPoint_nonlinearOp`,
  `isPositiveMinkowskiMixedSol_iff_fixedPoint_nonlinearOp`.

## Source correspondence

* Section 2, `(2.5)`–`(2.7)` and Lemmas 2.2–2.3: `positiveCone`,
  `isProperConvexCone_positiveCone`, `firstEigScaledC1_mem_positiveCone`, `nonlinearityTerm`,
  `nonlinearOp`, `mapsTo_nonlinearOp_positiveCone`, `continuousOn_nonlinearOp`,
  `isCompact_closure_image_nonlinearOp`, `isPositiveMinkowskiMixedSol_iff_fixedPoint_nonlinearOp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_05711

open Filter Interval MeasureTheory Metric Set Topology

/-! ### 1. Weighted $C^1([0, 1])$ Banach Space Carrier -/

/-- The closed unit interval `[0, 1] ⊆ ℝ`. -/
abbrev I01 : Set ℝ := Set.Icc (0 : ℝ) 1

/-- The Banach space `C([0, 1], ℝ)` equipped with the uniform supremum norm. -/
abbrev C0 : Type := C(I01, ℝ)

/-- Constant clamping extension of `u : C([0, 1], ℝ)` to `ℝ` via `TauCeti.extendIcc`. -/
noncomputable def extendC0 (u : C0) : ℝ → ℝ :=
  TauCeti.extendIcc 0 1 zero_le_one (fun t ↦ if ht : t ∈ I01 then u ⟨t, ht⟩ else 0)

/-- Function-level unfolding of `extendC0`. -/
theorem extendC0_def (u : C0) :
    extendC0 u =
      TauCeti.extendIcc 0 1 zero_le_one (fun t ↦ if ht : t ∈ I01 then u ⟨t, ht⟩ else 0) := by
  rfl

/-- Pointwise evaluation of `extendC0`. -/
theorem extendC0_apply (u : C0) (t : ℝ) :
    extendC0 u t =
      TauCeti.extendIcc 0 1 zero_le_one (fun s ↦ if hs : s ∈ I01 then u ⟨s, hs⟩ else 0) t := by
  rfl

private theorem extendC0_eq_projIcc (u : C0) (t : ℝ) :
    extendC0 u t = u (Set.projIcc 0 1 zero_le_one t) := by
  rw [extendC0_apply, TauCeti.extendIcc_apply]
  split_ifs with hs
  · rfl
  · exact absurd (Set.projIcc 0 1 zero_le_one t).2 hs

/-- Agreement of `extendC0 u` with `u` on `[0, 1]`. -/
@[simp, grind =]
theorem extendC0_of_mem (u : C0) {t : ℝ} (ht : t ∈ I01) : extendC0 u t = u ⟨t, ht⟩ := by
  rw [extendC0_eq_projIcc, Set.projIcc_of_mem zero_le_one ht]

/-- Global continuity of `extendC0 u` on `ℝ`. -/
theorem continuous_extendC0 (u : C0) : Continuous (extendC0 u) := by
  rw [show extendC0 u = fun t ↦ u (Set.projIcc 0 1 zero_le_one t) from
    funext (extendC0_eq_projIcc u)]
  exact u.continuous.comp continuous_projIcc

@[simp]
private theorem extendC0_zero : extendC0 0 = 0 := by
  ext t; simp only [extendC0_eq_projIcc]; rfl

private theorem extendC0_add (u v : C0) : extendC0 (u + v) = extendC0 u + extendC0 v := by
  ext t; simp only [extendC0_eq_projIcc, Pi.add_apply]; rfl

private theorem extendC0_smul (c : ℝ) (u : C0) : extendC0 (c • u) = c • extendC0 u := by
  ext t; simp only [extendC0_eq_projIcc, Pi.smul_apply]; rfl

private theorem abs_extendC0_le_norm (u : C0) (t : ℝ) : |extendC0 u t| ≤ ‖u‖ := by
  rw [extendC0_eq_projIcc, ← Real.norm_eq_abs]
  exact ContinuousMap.norm_coe_le_norm u _

/-- Closed linear subspace of `C([0, 1], ℝ) × C([0, 1], ℝ)` consisting of `C¹([0, 1])` graphs
`(u, ε u')` with derivative weight `ε > 0`. -/
noncomputable def scaledC1Submodule (ε : ℝ) (_hε : 0 < ε) : Submodule ℝ (C0 × C0) where
  carrier := {p | ∀ (t : ℝ) (ht : t ∈ I01),
    HasDerivWithinAt (extendC0 p.1) (ε⁻¹ * p.2 ⟨t, ht⟩) I01 t}
  zero_mem' t ht := by
    have h0 : (0 : C0 × C0).1 = 0 := rfl
    have h2 : (0 : C0 × C0).2 ⟨t, ht⟩ = 0 := rfl
    rw [h0, h2, extendC0_zero, mul_zero]
    exact hasDerivWithinAt_const t I01 (0 : ℝ)
  add_mem' {p q} hp hq t ht := by
    have h1 : (p + q).1 = p.1 + q.1 := rfl
    rw [h1, extendC0_add]
    simpa [ContinuousMap.add_apply, mul_add] using (hp t ht).add (hq t ht)
  smul_mem' c {p} hp t ht := by
    have h1 : (c • p).1 = c • p.1 := rfl
    rw [h1, extendC0_smul]
    simpa [ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm, mul_comm] using
      (hp t ht).const_smul c

/-- Membership characterization for `scaledC1Submodule`. -/
theorem mem_scaledC1Submodule_iff {ε : ℝ} {hε : 0 < ε} {p : C0 × C0} :
    p ∈ scaledC1Submodule ε hε ↔
      ∀ (t : ℝ) (ht : t ∈ I01), HasDerivWithinAt (extendC0 p.1) (ε⁻¹ * p.2 ⟨t, ht⟩) I01 t := by
  rfl

private theorem mem_scaledC1Submodule_iff_integral {ε : ℝ} {hε : 0 < ε} {p : C0 × C0} :
    p ∈ scaledC1Submodule ε hε ↔
      ∀ t ∈ I01,
        extendC0 p.1 t - extendC0 p.1 0 = ∫ s in (0 : ℝ)..t, ε⁻¹ * extendC0 p.2 s := by
  constructor
  · intro hp t ht
    have hcont : ContinuousOn (extendC0 p.1) (Icc 0 t) := (continuous_extendC0 p.1).continuousOn
    have hderiv : ∀ s ∈ Ioo 0 t,
        HasDerivAt (extendC0 p.1) (ε⁻¹ * extendC0 p.2 s) s := by
      intro s hs
      have hs01 : s ∈ I01 := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      rw [extendC0_of_mem p.2 hs01]
      exact (hp s hs01).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    have hint : IntervalIntegrable (fun s ↦ ε⁻¹ * extendC0 p.2 s) volume 0 t :=
      (continuous_const.mul (continuous_extendC0 p.2)).intervalIntegrable 0 t
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont hderiv hint).symm
  · intro hftc t ht
    let g : ℝ → ℝ := fun r ↦ extendC0 p.1 0 + ∫ s in (0 : ℝ)..r, ε⁻¹ * extendC0 p.2 s
    have hg_eq : EqOn (extendC0 p.1) g I01 := fun r hr ↦ by
      dsimp only [g]
      linarith [hftc r hr]
    have hg_deriv : HasDerivWithinAt g (ε⁻¹ * extendC0 p.2 t) I01 t := by
      have hprim := (((continuous_const : Continuous fun _ : ℝ ↦ ε⁻¹).mul
        (continuous_extendC0 p.2)).integral_hasStrictDerivAt 0 t).hasDerivAt
      exact (hprim.const_add (extendC0 p.1 0)).hasDerivWithinAt
    exact (hg_deriv.congr hg_eq (hg_eq ht)).congr_deriv (by rw [extendC0_of_mem p.2 ht])

/-- Closedness of `scaledC1Submodule ε hε` in `C([0, 1], ℝ) × C([0, 1], ℝ)`. -/
theorem isClosed_scaledC1Submodule (ε : ℝ) (hε : 0 < ε) :
    IsClosed (scaledC1Submodule ε hε : Set (C0 × C0)) := by
  have heq : (scaledC1Submodule ε hε : Set (C0 × C0)) =
      ⋂ (t : ℝ) (ht : t ∈ I01),
        {p : C0 × C0 |
          p.1 ⟨t, ht⟩ - p.1 ⟨0, left_mem_Icc.2 zero_le_one⟩ =
            ∫ s in (0 : ℝ)..t, ε⁻¹ * extendC0 p.2 s} := by
    ext p
    simp only [SetLike.mem_coe, mem_scaledC1Submodule_iff_integral, mem_iInter, mem_ofPred_eq]
    refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
    · have h0 := extendC0_of_mem p.1 (left_mem_Icc.2 zero_le_one)
      have ht' := extendC0_of_mem p.1 ht
      linarith [h t ht]
    · rw [extendC0_of_mem p.1 ht, extendC0_of_mem p.1 (left_mem_Icc.2 zero_le_one)]
      exact h t ht
  rw [heq]
  refine isClosed_iInter fun t ↦ isClosed_iInter fun ht ↦ ?_
  let L : C0 →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ s in (0 : ℝ)..t, ε⁻¹ * extendC0 v s
      map_add' := fun u v ↦ by
        simp only [extendC0_add, Pi.add_apply, mul_add]
        exact intervalIntegral.integral_add
          ((continuous_const.mul (continuous_extendC0 u)).intervalIntegrable 0 t)
          ((continuous_const.mul (continuous_extendC0 v)).intervalIntegrable 0 t)
      map_smul' := fun c v ↦ by
        simp only [extendC0_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hmul : (fun s ↦ ε⁻¹ * (c * extendC0 v s)) =
            fun s ↦ c * (ε⁻¹ * extendC0 v s) := by ext s; ring
        rw [hmul, intervalIntegral.integral_const_mul] }
    (C := |ε⁻¹| * |t - 0|) fun v ↦ by
      rw [Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (E := ℝ) (a := 0) (b := t) (C := |ε⁻¹| * ‖v‖) fun s _ ↦ ?_).trans_eq
        (show (|ε⁻¹| * ‖v‖) * |t - 0| = (|ε⁻¹| * |t - 0|) * ‖v‖ by ring)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_extendC0_le_norm v s) (abs_nonneg _)
  have hlhs : Continuous (fun p : C0 × C0 ↦
      p.1 ⟨t, ht⟩ - p.1 ⟨0, left_mem_Icc.2 zero_le_one⟩) :=
    ((continuous_eval_const _).comp continuous_fst).sub
      ((continuous_eval_const _).comp continuous_fst)
  have hrhs : Continuous (fun p : C0 × C0 ↦ ∫ s in (0 : ℝ)..t, ε⁻¹ * extendC0 p.2 s) :=
    L.continuous.comp continuous_snd
  exact isClosed_eq hlhs hrhs

/-- The Banach space `C¹([0, 1])` equipped with the weighted graph norm
`‖p‖ = max ‖u‖ (ε ‖u'‖)`. -/
abbrev ScaledC1 (ε : ℝ) (hε : 0 < ε) : Type := scaledC1Submodule ε hε

/-- Completeness of the weighted `C¹([0, 1])` Banach space `ScaledC1 ε hε`. -/
noncomputable instance instCompleteSpaceScaledC1 (ε : ℝ) (hε : 0 < ε) :
    CompleteSpace (ScaledC1 ε hε) :=
  (isClosed_scaledC1Submodule ε hε).completeSpace_coe

/-- Value component `u ∈ C([0, 1], ℝ)` of `p = (u, ε u') ∈ ScaledC1 ε hε`. -/
def c1Val {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) : C0 := p.1.1

/-- Scaled derivative component `ε u' ∈ C([0, 1], ℝ)` of `p = (u, ε u') ∈ ScaledC1 ε hε`. -/
def c1ScaledDeriv {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) : C0 := p.1.2

/-- Unscaled derivative component `u' ∈ C([0, 1], ℝ)` of `p = (u, ε u') ∈ ScaledC1 ε hε`. -/
noncomputable def c1Deriv {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) : C0 := ε⁻¹ • c1ScaledDeriv p

/-- Clamped global function `ℝ → ℝ` representing `u` for `p ∈ ScaledC1 ε hε`. -/
noncomputable def c1Fun {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) (t : ℝ) : ℝ :=
  extendC0 (c1Val p) t

/-- Clamped global derivative `ℝ → ℝ` representing `u'` for `p ∈ ScaledC1 ε hε`. -/
noncomputable def c1DerivFun {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) (t : ℝ) : ℝ :=
  ε⁻¹ * extendC0 (c1ScaledDeriv p) t

@[simp, grind =]
theorem c1Val_apply {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) : c1Val p = p.1.1 := by rfl

@[simp, grind =]
theorem c1ScaledDeriv_apply {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) :
    c1ScaledDeriv p = p.1.2 := by rfl

@[simp, grind =]
theorem c1Deriv_apply {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) :
    c1Deriv p = ε⁻¹ • c1ScaledDeriv p := by rfl

@[simp, grind =]
theorem c1Fun_apply {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) (t : ℝ) :
    c1Fun p t = extendC0 (c1Val p) t := by rfl

@[simp, grind =]
theorem c1DerivFun_apply {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) (t : ℝ) :
    c1DerivFun p t = ε⁻¹ * extendC0 (c1ScaledDeriv p) t := by rfl

theorem c1Fun_of_mem {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) {t : ℝ} (ht : t ∈ I01) :
    c1Fun p t = c1Val p ⟨t, ht⟩ :=
  extendC0_of_mem (c1Val p) ht

theorem c1DerivFun_of_mem {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) {t : ℝ} (ht : t ∈ I01) :
    c1DerivFun p t = ε⁻¹ * c1ScaledDeriv p ⟨t, ht⟩ := by
  rw [c1DerivFun_apply, extendC0_of_mem (c1ScaledDeriv p) ht]

theorem c1Val_zero {ε : ℝ} {hε : 0 < ε} : c1Val (0 : ScaledC1 ε hε) = 0 := by rfl
theorem c1ScaledDeriv_zero {ε : ℝ} {hε : 0 < ε} :
    c1ScaledDeriv (0 : ScaledC1 ε hε) = 0 := by rfl
theorem c1Val_add {ε : ℝ} {hε : 0 < ε} (p q : ScaledC1 ε hε) :
    c1Val (p + q) = c1Val p + c1Val q := by rfl
theorem c1ScaledDeriv_add {ε : ℝ} {hε : 0 < ε} (p q : ScaledC1 ε hε) :
    c1ScaledDeriv (p + q) = c1ScaledDeriv p + c1ScaledDeriv q := by rfl
theorem c1Val_sub {ε : ℝ} {hε : 0 < ε} (p q : ScaledC1 ε hε) :
    c1Val (p - q) = c1Val p - c1Val q := by rfl
theorem c1ScaledDeriv_sub {ε : ℝ} {hε : 0 < ε} (p q : ScaledC1 ε hε) :
    c1ScaledDeriv (p - q) = c1ScaledDeriv p - c1ScaledDeriv q := by rfl
theorem c1Val_neg {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) :
    c1Val (-p) = -c1Val p := by rfl
theorem c1ScaledDeriv_neg {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) :
    c1ScaledDeriv (-p) = -c1ScaledDeriv p := by rfl
theorem c1Val_smul {ε : ℝ} {hε : 0 < ε} (c : ℝ) (p : ScaledC1 ε hε) :
    c1Val (c • p) = c • c1Val p := by rfl
theorem c1ScaledDeriv_smul {ε : ℝ} {hε : 0 < ε} (c : ℝ) (p : ScaledC1 ε hε) :
    c1ScaledDeriv (c • p) = c • c1ScaledDeriv p := by rfl

theorem c1Fun_zero {ε : ℝ} {hε : 0 < ε} (t : ℝ) : c1Fun (0 : ScaledC1 ε hε) t = 0 := by
  simp [c1Fun_apply]

theorem c1Fun_add {ε : ℝ} {hε : 0 < ε} (p q : ScaledC1 ε hε) (t : ℝ) :
    c1Fun (p + q) t = c1Fun p t + c1Fun q t := by
  rw [c1Fun_apply, c1Val_add, extendC0_add, Pi.add_apply]; rfl

theorem c1Fun_neg {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) (t : ℝ) :
    c1Fun (-p) t = -c1Fun p t := by
  have h : (-p : ScaledC1 ε hε) = (-1 : ℝ) • p := (neg_one_smul ℝ p).symm
  rw [h, c1Fun_apply, c1Val_smul, extendC0_smul, Pi.smul_apply, smul_eq_mul, neg_one_mul]; rfl

theorem c1Fun_smul {ε : ℝ} {hε : 0 < ε} (c : ℝ) (p : ScaledC1 ε hε) (t : ℝ) :
    c1Fun (c • p) t = c * c1Fun p t := by
  rw [c1Fun_apply, c1Val_smul, extendC0_smul, Pi.smul_apply, smul_eq_mul]; rfl

theorem c1Fun_sub {ε : ℝ} {hε : 0 < ε} (p q : ScaledC1 ε hε) (t : ℝ) :
    c1Fun (p - q) t = c1Fun p t - c1Fun q t := by
  rw [sub_eq_add_neg, c1Fun_add, c1Fun_neg, ← sub_eq_add_neg]

theorem c1DerivFun_sub {ε : ℝ} {hε : 0 < ε} (p q : ScaledC1 ε hε) (t : ℝ) :
    c1DerivFun (p - q) t = c1DerivFun p t - c1DerivFun q t := by
  rw [c1DerivFun_apply, c1DerivFun_apply, c1DerivFun_apply, c1ScaledDeriv_sub,
    sub_eq_add_neg, show -c1ScaledDeriv q = (-1 : ℝ) • c1ScaledDeriv q from (neg_one_smul _ _).symm,
    extendC0_add, extendC0_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Exact norm formula `‖p‖ = max ‖c1Val p‖ ‖c1ScaledDeriv p‖` on `ScaledC1 ε hε`. -/
theorem norm_scaledC1_eq {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) :
    ‖p‖ = max ‖c1Val p‖ ‖c1ScaledDeriv p‖ := by rfl

/-- The uniform norm of `c1Val p` is bounded by `‖p‖`. -/
theorem norm_c1Val_le_norm {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) : ‖c1Val p‖ ≤ ‖p‖ :=
  le_max_left _ _

/-- The uniform norm of `c1ScaledDeriv p` is bounded by `‖p‖`. -/
theorem norm_c1ScaledDeriv_le_norm {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) :
    ‖c1ScaledDeriv p‖ ≤ ‖p‖ :=
  le_max_right _ _

/-- The weighted derivative norm `ε * ‖c1Deriv p‖` is bounded by `‖p‖`. -/
theorem mul_norm_c1Deriv_le_norm {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) :
    ε * ‖c1Deriv p‖ ≤ ‖p‖ := by
  rw [c1Deriv_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le),
    ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  exact norm_c1ScaledDeriv_le_norm p

/-- Pointwise bound `|c1Fun p t| ≤ ‖c1Val p‖` for all `t : ℝ`. -/
theorem abs_c1Fun_le_norm_c1Val {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) (t : ℝ) :
    |c1Fun p t| ≤ ‖c1Val p‖ :=
  abs_extendC0_le_norm (c1Val p) t

/-- Pointwise upper bound `c1Fun p t ≤ ‖c1Val p‖` for all `t : ℝ`. -/
theorem c1Fun_le_norm_c1Val {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) (t : ℝ) :
    c1Fun p t ≤ ‖c1Val p‖ :=
  (le_abs_self _).trans (abs_c1Fun_le_norm_c1Val p t)

/-- Pointwise derivative bound `|c1DerivFun p t| ≤ ε⁻¹ * ‖p‖` for all `t : ℝ`. -/
theorem abs_c1DerivFun_le {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) (t : ℝ) :
    |c1DerivFun p t| ≤ ε⁻¹ * ‖p‖ := by
  rw [c1DerivFun_apply, abs_mul, abs_of_pos (inv_pos.2 hε)]
  exact mul_le_mul_of_nonneg_left
    ((abs_extendC0_le_norm (c1ScaledDeriv p) t).trans (norm_c1ScaledDeriv_le_norm p))
    (inv_nonneg.2 hε.le)

/-- Within-`[0, 1]` differentiability of `c1Fun p` with derivative `c1DerivFun p`. -/
theorem hasDerivWithinAt_c1Fun {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) {t : ℝ} (ht : t ∈ I01) :
    HasDerivWithinAt (c1Fun p) (c1DerivFun p t) I01 t := by
  rw [c1DerivFun_of_mem p ht]
  exact p.2 t ht

/-- Within-`[0, 1]` derivative identity `derivWithin (c1Fun p) I01 t = c1DerivFun p t`. -/
theorem derivWithin_c1Fun_eq {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) {t : ℝ} (ht : t ∈ I01) :
    derivWithin (c1Fun p) I01 t = c1DerivFun p t :=
  (hasDerivWithinAt_c1Fun p ht).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

/-- Interior derivative identity `deriv (c1Fun p) t = c1DerivFun p t` on `(0, 1)`. -/
theorem deriv_c1Fun_eq {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (c1Fun p) t = c1DerivFun p t :=
  ((hasDerivWithinAt_c1Fun p (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)).deriv

/-- Continuous differentiability `ContDiffOn ℝ 1 (c1Fun p) I01` of every element of
`ScaledC1 ε hε`. -/
theorem contDiffOn_one_c1Fun {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) :
    ContDiffOn ℝ 1 (c1Fun p) I01 := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
  refine ⟨fun t ht ↦ (hasDerivWithinAt_c1Fun p ht).differentiableWithinAt, ?_⟩
  have hcont : ContinuousOn (c1DerivFun p) I01 :=
    (continuous_const.mul (continuous_extendC0 (c1ScaledDeriv p))).continuousOn
  exact hcont.congr fun t ht ↦ derivWithin_c1Fun_eq p ht

/-- Canonical constructor embedding any `u : ℝ → ℝ` with `ContDiffOn ℝ 1 u I01` into
`ScaledC1 ε hε`. -/
noncomputable def mkScaledC1 {ε : ℝ} {hε : 0 < ε} {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u I01) :
    ScaledC1 ε hε :=
  ⟨(⟨fun t : I01 ↦ u t.1, hu.continuousOn.domRestrict⟩,
    ⟨fun t : I01 ↦ ε * derivWithin u I01 t.1,
      (continuousOn_const.mul
        (hu.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)).domRestrict⟩), by
    intro t ht
    have hd : HasDerivWithinAt u (derivWithin u I01 t) I01 t :=
      (hu.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have heq : EqOn (extendC0 ⟨fun s : I01 ↦ u s.1, hu.continuousOn.domRestrict⟩) u I01 :=
      fun s hs ↦ extendC0_of_mem _ hs
    refine (hd.congr heq (heq ht)).congr_deriv ?_
    change derivWithin u I01 t = ε⁻¹ * (ε * derivWithin u I01 t)
    rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]⟩

/-- Evaluation of `c1Fun (mkScaledC1 hu)` on `[0, 1]`. -/
theorem c1Fun_mkScaledC1 {ε : ℝ} {hε : 0 < ε} {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u I01)
    {t : ℝ} (ht : t ∈ I01) :
    c1Fun (mkScaledC1 (hε := hε) hu) t = u t :=
  extendC0_of_mem _ ht

/-- Evaluation of `c1DerivFun (mkScaledC1 hu)` on `[0, 1]`. -/
theorem c1DerivFun_mkScaledC1 {ε : ℝ} {hε : 0 < ε} {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u I01)
    {t : ℝ} (ht : t ∈ I01) :
    c1DerivFun (mkScaledC1 (hε := hε) hu) t = derivWithin u I01 t := by
  rw [c1DerivFun_of_mem _ ht]
  change ε⁻¹ * (ε * derivWithin u I01 t) = derivWithin u I01 t
  rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]

/-! ### 2. Positive Cone `K` and Principal Eigenfunction Membership -/

/-- The positive cone `K = {p ∈ ScaledC1 ε hε | ∀ t ∈ [0, 1], δ_β G_β(t, t) ‖u‖ ≤ u(t)}`. -/
def positiveCone (β : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε) : Set (ScaledC1 ε hε) :=
  {p | ∀ t : I01, ODE.mixedBvpDelta β * ODE.mixedBvpGreen β t.1 t.1 * ‖c1Val p‖ ≤ c1Val p t}

/-- Definitional unfolding of `positiveCone`. -/
theorem positiveCone_def (β : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε) :
    positiveCone β ε hε =
      {p | ∀ t : I01,
        ODE.mixedBvpDelta β * ODE.mixedBvpGreen β t.1 t.1 * ‖c1Val p‖ ≤ c1Val p t} := by
  rfl

/-- Membership characterization for `positiveCone`. -/
@[simp, grind =]
theorem mem_positiveCone_iff {β : ℝ → ℝ} {ε : ℝ} {hε : 0 < ε} {p : ScaledC1 ε hε} :
    p ∈ positiveCone β ε hε ↔
      ∀ t : I01, ODE.mixedBvpDelta β * ODE.mixedBvpGreen β t.1 t.1 * ‖c1Val p‖ ≤ c1Val p t := by
  rfl

/-- Pointwise nonnegativity `0 ≤ c1Fun p t` on `[0, 1]` for every `p ∈ positiveCone β ε hε`. -/
theorem c1Fun_nonneg_of_mem_positiveCone {β : ℝ → ℝ} (hβ : ContinuousOn β I01)
    (hβ_nonneg : ∀ t ∈ I01, 0 ≤ β t) {ε : ℝ} {hε : 0 < ε} {p : ScaledC1 ε hε}
    (hp : p ∈ positiveCone β ε hε) {t : ℝ} (ht : t ∈ I01) :
    0 ≤ c1Fun p t := by
  have hnonneg : 0 ≤ ODE.mixedBvpDelta β * ODE.mixedBvpGreen β t t * ‖c1Val p‖ :=
    mul_nonneg
      (mul_nonneg (ODE.mixedBvpDelta_pos hβ hβ_nonneg).le
        (ODE.mixedBvpGreen_nonneg hβ hβ_nonneg ht ht))
      (norm_nonneg _)
  rw [c1Fun_of_mem p ht]
  exact hnonneg.trans (hp ⟨t, ht⟩)

/-- Strict interior positivity `0 < c1Fun p t` on `(0, 1)` for `p ∈ positiveCone β ε hε` with
`0 < ‖c1Val p‖`. -/
theorem c1Fun_pos_of_mem_positiveCone {β : ℝ → ℝ} (hβ : ContinuousOn β I01)
    (hβ_nonneg : ∀ t ∈ I01, 0 ≤ β t) {ε : ℝ} {hε : 0 < ε} {p : ScaledC1 ε hε}
    (hp : p ∈ positiveCone β ε hε) (hp_val : 0 < ‖c1Val p‖) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < c1Fun p t := by
  have ht_Icc : t ∈ I01 := Ioo_subset_Icc_self ht
  have ht_Ico : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hpos : 0 < ODE.mixedBvpDelta β * ODE.mixedBvpGreen β t t * ‖c1Val p‖ :=
    mul_pos
      (mul_pos (ODE.mixedBvpDelta_pos hβ hβ_nonneg)
        (ODE.mixedBvpGreen_pos hβ hβ_nonneg ht_Ico ht_Ico))
      hp_val
  rw [c1Fun_of_mem p ht_Icc]
  exact hpos.trans_le (hp ⟨t, ht_Icc⟩)

private theorem eq_zero_of_c1Val_eq_zero {ε : ℝ} {hε : 0 < ε} {p : ScaledC1 ε hε}
    (hval0 : c1Val p = 0) : p = 0 := by
  have hfun0 : EqOn (c1Fun p) (fun _ ↦ 0) I01 := fun t ht ↦ by
    rw [c1Fun_of_mem p ht, hval0]; rfl
  apply Subtype.ext; apply Prod.ext
  · exact hval0
  · ext t
    have hd : derivWithin (c1Fun p) I01 t.1 = 0 := by
      rw [derivWithin_congr hfun0 (hfun0 t.2)]
      exact (hasDerivWithinAt_const t.1 I01 (0 : ℝ)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one t.1 t.2)
    have hd' := derivWithin_c1Fun_eq p t.2
    rw [hd, c1DerivFun_of_mem p t.2] at hd'
    have h := congrArg (fun x ↦ ε * x) hd'.symm
    rwa [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul, mul_zero] at h

/-- `positiveCone β ε hε` is a proper closed convex cone in `ScaledC1 ε hε`. -/
theorem isProperConvexCone_positiveCone {β : ℝ → ℝ} (hβ : ContinuousOn β I01)
    (hβ_nonneg : ∀ t ∈ I01, 0 ≤ β t) (ε : ℝ) (hε : 0 < ε) :
    IsProperConvexCone (positiveCone β ε hε) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have heq : positiveCone β ε hε =
        ⋂ t : I01,
          {p : ScaledC1 ε hε |
            ODE.mixedBvpDelta β * ODE.mixedBvpGreen β t.1 t.1 * ‖c1Val p‖ ≤ c1Val p t} := by
      ext p; simp
    rw [heq]
    refine isClosed_iInter fun t ↦ ?_
    have hval : Continuous (fun p : ScaledC1 ε hε ↦ c1Val p) :=
      continuous_fst.comp continuous_subtype_val
    exact isClosed_le (continuous_const.mul hval.norm) ((continuous_eval_const t).comp hval)
  · intro p hp q hq a b ha hb hab t
    have hc : 0 ≤ ODE.mixedBvpDelta β * ODE.mixedBvpGreen β t.1 t.1 :=
      mul_nonneg (ODE.mixedBvpDelta_pos hβ hβ_nonneg).le
        (ODE.mixedBvpGreen_nonneg hβ hβ_nonneg t.2 t.2)
    have hnorm : ‖c1Val (a • p + b • q)‖ ≤ a * ‖c1Val p‖ + b * ‖c1Val q‖ := by
      rw [c1Val_add, c1Val_smul, c1Val_smul]
      calc ‖a • c1Val p + b • c1Val q‖ ≤ ‖a • c1Val p‖ + ‖b • c1Val q‖ := norm_add_le _ _
        _ = a * ‖c1Val p‖ + b * ‖c1Val q‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    calc ODE.mixedBvpDelta β * ODE.mixedBvpGreen β t.1 t.1 * ‖c1Val (a • p + b • q)‖
        ≤ ODE.mixedBvpDelta β * ODE.mixedBvpGreen β t.1 t.1 *
            (a * ‖c1Val p‖ + b * ‖c1Val q‖) :=
          mul_le_mul_of_nonneg_left hnorm hc
      _ = a * (ODE.mixedBvpDelta β * ODE.mixedBvpGreen β t.1 t.1 * ‖c1Val p‖) +
            b * (ODE.mixedBvpDelta β * ODE.mixedBvpGreen β t.1 t.1 * ‖c1Val q‖) := by ring
      _ ≤ a * c1Val p t + b * c1Val q t :=
          add_le_add (mul_le_mul_of_nonneg_left (hp t) ha) (mul_le_mul_of_nonneg_left (hq t) hb)
      _ = c1Val (a • p + b • q) t := by simp [ContinuousMap.add_apply, ContinuousMap.smul_apply]
  · intro t
    simp
  · intro c hc p hp t
    have hnonneg : 0 ≤ ODE.mixedBvpDelta β * ODE.mixedBvpGreen β t.1 t.1 :=
      mul_nonneg (ODE.mixedBvpDelta_pos hβ hβ_nonneg).le
        (ODE.mixedBvpGreen_nonneg hβ hβ_nonneg t.2 t.2)
    rw [c1Val_smul, norm_smul, Real.norm_of_nonneg hc, ContinuousMap.smul_apply, smul_eq_mul]
    calc ODE.mixedBvpDelta β * ODE.mixedBvpGreen β t.1 t.1 * (c * ‖c1Val p‖)
        = c * (ODE.mixedBvpDelta β * ODE.mixedBvpGreen β t.1 t.1 * ‖c1Val p‖) := by ring
      _ ≤ c * c1Val p t := mul_le_mul_of_nonneg_left (hp t) hc
  · intro p hp hnp
    have hval0 : c1Val p = 0 := by
      ext t
      have h1 : 0 ≤ c1Fun p t.1 := c1Fun_nonneg_of_mem_positiveCone hβ hβ_nonneg hp t.2
      have h2 : 0 ≤ c1Fun (-p) t.1 := c1Fun_nonneg_of_mem_positiveCone hβ hβ_nonneg hnp t.2
      rw [c1Fun_neg] at h2
      rw [c1Fun_of_mem p t.2] at h1 h2
      change c1Val p t = 0
      linarith
    exact eq_zero_of_c1Val_eq_zero hval0

private theorem mem_positiveCone_of_eqOn_mixedBvpGreenOp {β g : ℝ → ℝ}
    (hβ : ContinuousOn β I01) (hβ_nonneg : ∀ t ∈ I01, 0 ≤ β t)
    (hg_cont : ContinuousOn g I01) (hg_nonneg : ∀ s ∈ I01, 0 ≤ g s)
    {ε : ℝ} {hε : 0 < ε} {p : ScaledC1 ε hε}
    (heq : EqOn (c1Fun p) (ODE.mixedBvpGreenOp β g) I01) :
    p ∈ positiveCone β ε hε := by
  let S_sup : ℝ := ⨆ r ∈ I01, |ODE.mixedBvpGreenOp β g r|
  have hbdd : BddAbove (range fun r : ℝ ↦ ⨆ (_ : r ∈ I01), |ODE.mixedBvpGreenOp β g r|) := by
    refine ⟨‖c1Val p‖, ?_⟩
    rintro y ⟨r, rfl⟩
    dsimp only
    by_cases hr : r ∈ I01
    · rw [ciSup_pos hr, ← heq hr]
      exact abs_c1Fun_le_norm_c1Val p r
    · rw [ciSup_neg hr, Real.sSup_empty]
      exact norm_nonneg _
  have hle_sup : ∀ r ∈ I01, |ODE.mixedBvpGreenOp β g r| ≤ S_sup := fun r hr ↦ by
    have h := le_ciSup hbdd r
    rwa [ciSup_pos hr] at h
  have hS_nonneg : 0 ≤ S_sup :=
    (abs_nonneg _).trans (hle_sup 0 (left_mem_Icc.2 zero_le_one))
  have hnorm_le : ‖c1Val p‖ ≤ S_sup := by
    rw [ContinuousMap.norm_le (c1Val p) hS_nonneg]
    intro r
    rw [Real.norm_eq_abs, ← c1Fun_of_mem p r.2, heq r.2]
    exact hle_sup r.1 r.2
  intro t
  have hc : 0 ≤ ODE.mixedBvpDelta β * ODE.mixedBvpGreen β t.1 t.1 :=
    mul_nonneg (ODE.mixedBvpDelta_pos hβ hβ_nonneg).le
      (ODE.mixedBvpGreen_nonneg hβ hβ_nonneg t.2 t.2)
  rw [← c1Fun_of_mem p t.2, heq t.2]
  exact (mul_le_mul_of_nonneg_left hnorm_le hc).trans
    (ODE.mixedBvpDelta_mul_diag_mul_iSup_abs_mixedBvpGreenOp_le hβ hβ_nonneg hg_cont hg_nonneg t.2)

/-- The principal Sturm–Liouville eigenfunction `φ₁(b)` embedded into `ScaledC1 ε hε`. -/
noncomputable def firstEigScaledC1 (b : ℝ → ℝ) (hb : IsNonzeroContinuousWeight b)
    (ε : ℝ) (hε : 0 < ε) : ScaledC1 ε hε :=
  mkScaledC1 (hε := hε) ((ODE.mixedBvpFirstEigFun_spec hb.1 hb.2.1 hb.2.2).1.of_le one_le_two)

/-- Evaluation of `c1Fun (firstEigScaledC1 b hb ε hε)` on `[0, 1]`. -/
theorem c1Fun_firstEigScaledC1 {b : ℝ → ℝ} (hb : IsNonzeroContinuousWeight b)
    (ε : ℝ) (hε : 0 < ε) {t : ℝ} (ht : t ∈ I01) :
    c1Fun (firstEigScaledC1 b hb ε hε) t = ODE.mixedBvpFirstEigFun b t :=
  c1Fun_mkScaledC1 _ ht

/-- The principal eigenfunction `firstEigScaledC1 b hb ε hε` belongs to `positiveCone β ε hε`. -/
theorem firstEigScaledC1_mem_positiveCone {β b : ℝ → ℝ} (hβ : ContinuousOn β I01)
    (hβ_nonneg : ∀ t ∈ I01, 0 ≤ β t) (hb : IsNonzeroContinuousWeight b)
    (ε : ℝ) (hε : 0 < ε) :
    firstEigScaledC1 b hb ε hε ∈ positiveCone β ε hε := by
  have hspec := ODE.mixedBvpFirstEigFun_spec hb.1 hb.2.1 hb.2.2
  have hlam_pos : 0 < ODE.mixedBvpFirstEig b := ODE.mixedBvpFirstEig_pos hb.1 hb.2.1 hb.2.2
  have hφ_nonneg : ∀ t ∈ I01, 0 ≤ ODE.mixedBvpFirstEigFun b t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · rw [hspec.2.2.2.2]
    · exact (ODE.mixedBvpFirstEigFun_pos_on_Ico hb.1 hb.2.1 hb.2.2 ⟨ht.1, hlt⟩).le
  let g : ℝ → ℝ := fun t ↦ (ODE.mixedBvpFirstEig b * b t + β t) * ODE.mixedBvpFirstEigFun b t
  have hg_cont : ContinuousOn g I01 :=
    ((continuousOn_const.mul hb.1).add hβ).mul hspec.1.continuousOn
  have hg_nonneg : ∀ s ∈ I01, 0 ≤ g s := fun s hs ↦
    mul_nonneg (add_nonneg (mul_nonneg hlam_pos.le (hb.2.1 s hs)) (hβ_nonneg s hs))
      (hφ_nonneg s hs)
  have hode : ∀ t ∈ Ioo (0 : ℝ) 1,
      -deriv (deriv (ODE.mixedBvpFirstEigFun b)) t + β t * ODE.mixedBvpFirstEigFun b t = g t := by
    intro t ht
    have h1 := hspec.2.1 t (Ioo_subset_Icc_self ht)
    dsimp only [g]
    linarith
  have hbc0 : derivWithin (ODE.mixedBvpFirstEigFun b) I01 0 = 0 := by
    have hβ_eig : ContinuousOn (fun s ↦ -ODE.mixedBvpFirstEig b * b s) I01 :=
      continuousOn_const.mul hb.1
    rw [ODE.mixedBvpFirstEigFun_def,
      ((ODE.hasDerivAt_mixedBvpEta hβ_eig 0).hasDerivWithinAt (s := I01)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one)),
      ← ODE.deriv_mixedBvpEta_eq hβ_eig 0, ODE.deriv_mixedBvpEta_zero hβ_eig]
  have huniq : EqOn (ODE.mixedBvpFirstEigFun b) (ODE.mixedBvpGreenOp β g) I01 :=
    ODE.mixedBvpGreenOp_unique hβ hβ_nonneg hg_cont hspec.1 hode hbc0 hspec.2.2.2.2
  refine mem_positiveCone_of_eqOn_mixedBvpGreenOp hβ hβ_nonneg hg_cont hg_nonneg fun t ht ↦ ?_
  rw [c1Fun_firstEigScaledC1 hb ε hε ht, huniq ht]

/-- Uniform norm `‖c1Val (firstEigScaledC1 b hb ε hε)‖ = 1`. -/
theorem norm_c1Val_firstEigScaledC1 {b : ℝ → ℝ} (hb : IsNonzeroContinuousWeight b)
    (ε : ℝ) (hε : 0 < ε) :
    ‖c1Val (firstEigScaledC1 b hb ε hε)‖ = 1 := by
  have hspec := ODE.mixedBvpFirstEigFun_spec hb.1 hb.2.1 hb.2.2
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le (c1Val (firstEigScaledC1 b hb ε hε)) zero_le_one]
    intro t
    rw [Real.norm_eq_abs, ← c1Fun_of_mem _ t.2, c1Fun_firstEigScaledC1 hb ε hε t.2]
    have hnonneg : 0 ≤ ODE.mixedBvpFirstEigFun b t.1 := by
      rcases eq_or_lt_of_le t.2.2 with h1 | hlt
      · rw [h1, hspec.2.2.2.2]
      · exact (ODE.mixedBvpFirstEigFun_pos_on_Ico hb.1 hb.2.1 hb.2.2 ⟨t.2.1, hlt⟩).le
    rw [abs_of_nonneg hnonneg]
    exact ODE.mixedBvpFirstEigFun_le_one hb.1 hb.2.1 hb.2.2 t.2
  · have h0 : (0 : ℝ) ∈ I01 := left_mem_Icc.2 zero_le_one
    have hle := ContinuousMap.norm_coe_le_norm (c1Val (firstEigScaledC1 b hb ε hε)) ⟨0, h0⟩
    rw [Real.norm_eq_abs, ← c1Fun_of_mem _ h0, c1Fun_firstEigScaledC1 hb ε hε h0,
      hspec.2.2.1, abs_one] at hle
    exact hle

/-- The principal eigenfunction `firstEigScaledC1 b hb ε hε` is nonzero in `ScaledC1 ε hε`. -/
theorem firstEigScaledC1_ne_zero {b : ℝ → ℝ} (hb : IsNonzeroContinuousWeight b)
    (ε : ℝ) (hε : 0 < ε) :
    firstEigScaledC1 b hb ε hε ≠ 0 := by
  intro h0
  have hn := congrArg (fun p : ScaledC1 ε hε ↦ ‖c1Val p‖) h0
  rw [norm_c1Val_firstEigScaledC1 hb ε hε, c1Val_zero, norm_zero] at hn
  exact one_ne_zero hn

/-! ### 3. Completely Continuous Nonlinear Operator `A` and Fixed Points -/

/-- Shifted nonnegative nonlinearity `F(p)(s) = f(s, u(s)) h(u'(s)) + β(s) u(s)`. -/
noncomputable def nonlinearityTerm (f : ℝ → ℝ → ℝ) (β : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (p : ScaledC1 ε hε) (s : ℝ) : ℝ :=
  f s (c1Fun p s) * minkowskiAuxH (c1DerivFun p s) + β s * c1Fun p s

/-- Function-level unfolding of `nonlinearityTerm`. -/
theorem nonlinearityTerm_def (f : ℝ → ℝ → ℝ) (β : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (p : ScaledC1 ε hε) :
    nonlinearityTerm f β ε hε p =
      fun s ↦ f s (c1Fun p s) * minkowskiAuxH (c1DerivFun p s) + β s * c1Fun p s := by
  rfl

/-- Pointwise evaluation of `nonlinearityTerm`. -/
@[simp, grind =]
theorem nonlinearityTerm_apply (f : ℝ → ℝ → ℝ) (β : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (p : ScaledC1 ε hε) (s : ℝ) :
    nonlinearityTerm f β ε hε p s =
      f s (c1Fun p s) * minkowskiAuxH (c1DerivFun p s) + β s * c1Fun p s := by
  rfl

/-- Continuity of `nonlinearityTerm f β ε hε p` on `[0, 1]` whenever `c1Fun p` maps `[0, 1]`
into `[0, 1)`. -/
theorem continuousOn_nonlinearityTerm {f : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (I01 ×ˢ Ico 0 1)) (hβ : ContinuousOn β I01)
    {ε : ℝ} {hε : 0 < ε} {p : ScaledC1 ε hε} (hp : ∀ t ∈ I01, c1Fun p t ∈ Ico 0 1) :
    ContinuousOn (nonlinearityTerm f β ε hε p) I01 := by
  have hf_comp : ContinuousOn (fun s ↦ f s (c1Fun p s)) I01 :=
    hf.comp (continuousOn_id.prodMk (contDiffOn_one_c1Fun p).continuousOn)
      fun s hs ↦ ⟨hs, hp s hs⟩
  have hh_comp : ContinuousOn (fun s ↦ minkowskiAuxH (c1DerivFun p s)) I01 :=
    (continuous_minkowskiAuxH.comp
      (continuous_const.mul (continuous_extendC0 (c1ScaledDeriv p)))).continuousOn
  exact (hf_comp.mul hh_comp).add (hβ.mul (contDiffOn_one_c1Fun p).continuousOn)

/-- Nonnegativity `0 ≤ nonlinearityTerm f β ε hε p s` on `[0, 1]` under `(H1)`. -/
theorem nonlinearityTerm_nonneg {f : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hf : IsSemipositoneNonlinearity f β) {ε : ℝ} {hε : 0 < ε} {p : ScaledC1 ε hε}
    (hp : ∀ t ∈ I01, c1Fun p t ∈ Ico 0 1) {s : ℝ} (hs : s ∈ I01) :
    0 ≤ nonlinearityTerm f β ε hε p s := by
  have hfl := hf.2.2.2.2 s hs (c1Fun p s) (hp s hs)
  have hh0 : 0 ≤ minkowskiAuxH (c1DerivFun p s) := minkowskiAuxH_nonneg _
  have hh1 : minkowskiAuxH (c1DerivFun p s) ≤ 1 := minkowskiAuxH_le_one _
  have hβu : 0 ≤ β s * c1Fun p s := mul_nonneg (hf.2.2.2.1 s hs) (hp s hs).1
  have hmul1 : -(β s * c1Fun p s) ≤ f s (c1Fun p s) * minkowskiAuxH (c1DerivFun p s) := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : -(β s * c1Fun p s) ≤ f s (c1Fun p s)) hh0
    have h2 : -(β s * c1Fun p s) ≤ -(β s * c1Fun p s) * minkowskiAuxH (c1DerivFun p s) := by
      have h3 := mul_le_mul_of_nonneg_left hh1 hβu
      linarith
    linarith
  rw [nonlinearityTerm_apply]
  linarith

private theorem c1Fun_mem_Ico_of_mem_coneTruncatedBall {β : ℝ → ℝ} (hβ : ContinuousOn β I01)
    (hβ_nonneg : ∀ t ∈ I01, 0 ≤ β t) {ε : ℝ} {hε : 0 < ε} {R : ℝ} (hR1 : R < 1)
    {p : ScaledC1 ε hε} (hp : p ∈ coneTruncatedBall (positiveCone β ε hε) R)
    {t : ℝ} (ht : t ∈ I01) :
    c1Fun p t ∈ Ico (0 : ℝ) 1 :=
  ⟨c1Fun_nonneg_of_mem_positiveCone hβ hβ_nonneg hp.1 ht,
    (c1Fun_le_norm_c1Val p t).trans_lt ((norm_c1Val_le_norm p).trans_lt (hp.2.trans_lt hR1))⟩

/-- The nonlinear integral operator `(A p)(t) = ∫₀¹ G_β(t, s) F(p)(s) ds` on `ScaledC1 ε hε`. -/
noncomputable def nonlinearOp (f : ℝ → ℝ → ℝ) (β : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (p : ScaledC1 ε hε) : ScaledC1 ε hε := by
  classical
  exact if h : ContDiffOn ℝ 1 (ODE.mixedBvpGreenOp β (nonlinearityTerm f β ε hε p)) I01 then
    mkScaledC1 (hε := hε) h
  else
    0

private theorem contDiffOn_two_mixedBvpGreenOp_nonlinearityTerm {f : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hf : IsSemipositoneNonlinearity f β) {ε : ℝ} {hε : 0 < ε} {p : ScaledC1 ε hε}
    (hp : ∀ t ∈ I01, c1Fun p t ∈ Ico 0 1) :
    ContDiffOn ℝ 2 (ODE.mixedBvpGreenOp β (nonlinearityTerm f β ε hε p)) I01 :=
  ODE.contDiffOn_mixedBvpGreenOp hf.2.2.1 hf.2.2.2.1
    (continuousOn_nonlinearityTerm hf.1 hf.2.2.1 hp)

private theorem nonlinearOp_eq_mkScaledC1 {f : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hf : IsSemipositoneNonlinearity f β) {ε : ℝ} {hε : 0 < ε} {p : ScaledC1 ε hε}
    (hp : ∀ t ∈ I01, c1Fun p t ∈ Ico 0 1) :
    nonlinearOp f β ε hε p =
      mkScaledC1 (hε := hε)
        ((contDiffOn_two_mixedBvpGreenOp_nonlinearityTerm hf hp).of_le one_le_two) := by
  classical
  have h1 : ContDiffOn ℝ 1 (ODE.mixedBvpGreenOp β (nonlinearityTerm f β ε hε p)) I01 :=
    (contDiffOn_two_mixedBvpGreenOp_nonlinearityTerm hf hp).of_le one_le_two
  simp only [nonlinearOp]
  split_ifs
  rfl

/-- Pointwise evaluation `c1Fun (nonlinearOp f β ε hε p) t = (S_β F(p))(t)` on `[0, 1]` whenever
`c1Fun p` maps `[0, 1]` into `[0, 1)`. -/
theorem c1Fun_nonlinearOp_eq_of_mem_Ico {f : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hf : IsSemipositoneNonlinearity f β) {ε : ℝ} {hε : 0 < ε} {p : ScaledC1 ε hε}
    (hp : ∀ s ∈ I01, c1Fun p s ∈ Ico 0 1) {t : ℝ} (ht : t ∈ I01) :
    c1Fun (nonlinearOp f β ε hε p) t = ODE.mixedBvpGreenOp β (nonlinearityTerm f β ε hε p) t := by
  rw [nonlinearOp_eq_mkScaledC1 hf hp, c1Fun_mkScaledC1 _ ht]

/-- Pointwise derivative `c1DerivFun (nonlinearOp f β ε hε p) t = (S_β F(p))'_[0,1](t)` on
`[0, 1]` whenever `c1Fun p` maps `[0, 1]` into `[0, 1)`. -/
theorem c1DerivFun_nonlinearOp_eq_of_mem_Ico {f : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hf : IsSemipositoneNonlinearity f β) {ε : ℝ} {hε : 0 < ε} {p : ScaledC1 ε hε}
    (hp : ∀ s ∈ I01, c1Fun p s ∈ Ico 0 1) {t : ℝ} (ht : t ∈ I01) :
    c1DerivFun (nonlinearOp f β ε hε p) t =
      derivWithin (ODE.mixedBvpGreenOp β (nonlinearityTerm f β ε hε p)) I01 t := by
  rw [nonlinearOp_eq_mkScaledC1 hf hp, c1DerivFun_mkScaledC1 _ ht]

/-- Pointwise evaluation `c1Fun (nonlinearOp f β ε hε p) t = (S_β F(p))(t)` on `[0, 1]` for
`p ∈ coneTruncatedBall (positiveCone β ε hε) R` (`R < 1`). -/
theorem c1Fun_nonlinearOp_eq {f : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hf : IsSemipositoneNonlinearity f β) {ε : ℝ} {hε : 0 < ε} {R : ℝ} (hR1 : R < 1)
    {p : ScaledC1 ε hε} (hp : p ∈ coneTruncatedBall (positiveCone β ε hε) R)
    {t : ℝ} (ht : t ∈ I01) :
    c1Fun (nonlinearOp f β ε hε p) t = ODE.mixedBvpGreenOp β (nonlinearityTerm f β ε hε p) t :=
  c1Fun_nonlinearOp_eq_of_mem_Ico hf
    (fun _ hs ↦ c1Fun_mem_Ico_of_mem_coneTruncatedBall hf.2.2.1 hf.2.2.2.1 hR1 hp hs) ht

/-- Pointwise derivative `c1DerivFun (nonlinearOp f β ε hε p) t = (S_β F(p))'_[0,1](t)` on
`[0, 1]` for `p ∈ coneTruncatedBall (positiveCone β ε hε) R` (`R < 1`). -/
theorem c1DerivFun_nonlinearOp_eq {f : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hf : IsSemipositoneNonlinearity f β) {ε : ℝ} {hε : 0 < ε} {R : ℝ} (hR1 : R < 1)
    {p : ScaledC1 ε hε} (hp : p ∈ coneTruncatedBall (positiveCone β ε hε) R)
    {t : ℝ} (ht : t ∈ I01) :
    c1DerivFun (nonlinearOp f β ε hε p) t =
      derivWithin (ODE.mixedBvpGreenOp β (nonlinearityTerm f β ε hε p)) I01 t :=
  c1DerivFun_nonlinearOp_eq_of_mem_Ico hf
    (fun _ hs ↦ c1Fun_mem_Ico_of_mem_coneTruncatedBall hf.2.2.1 hf.2.2.2.1 hR1 hp hs) ht

/-- $C^2([0, 1])$ regularity of `c1Fun (nonlinearOp f β ε hε p)` whenever `c1Fun p` maps
`[0, 1]` into `[0, 1)`. -/
theorem contDiffOn_two_c1Fun_nonlinearOp_of_mem_Ico {f : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hf : IsSemipositoneNonlinearity f β) {ε : ℝ} {hε : 0 < ε} {p : ScaledC1 ε hε}
    (hp : ∀ s ∈ I01, c1Fun p s ∈ Ico 0 1) :
    ContDiffOn ℝ 2 (c1Fun (nonlinearOp f β ε hε p)) I01 :=
  (contDiffOn_two_mixedBvpGreenOp_nonlinearityTerm hf hp).congr fun _ ht ↦
    c1Fun_nonlinearOp_eq_of_mem_Ico hf hp ht

/-- Interior ODE `-(A p)''(t) + β(t) (A p)(t) = F(p)(t)` on `(0, 1)` whenever `c1Fun p` maps
`[0, 1]` into `[0, 1)`. -/
theorem c1Fun_nonlinearOp_ode_Ioo_of_mem_Ico {f : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hf : IsSemipositoneNonlinearity f β) {ε : ℝ} {hε : 0 < ε} {p : ScaledC1 ε hε}
    (hp : ∀ s ∈ I01, c1Fun p s ∈ Ico 0 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    -deriv (deriv (c1Fun (nonlinearOp f β ε hε p))) t +
        β t * c1Fun (nonlinearOp f β ε hε p) t =
      nonlinearityTerm f β ε hε p t := by
  have hev : c1Fun (nonlinearOp f β ε hε p) =ᶠ[𝓝 t]
      ODE.mixedBvpGreenOp β (nonlinearityTerm f β ε hε p) :=
    Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) fun _ hs ↦
      c1Fun_nonlinearOp_eq_of_mem_Ico hf hp hs
  rw [hev.deriv.deriv_eq, c1Fun_nonlinearOp_eq_of_mem_Ico hf hp (Ioo_subset_Icc_self ht)]
  exact ODE.mixedBvpGreenOp_ode_Ioo hf.2.2.1 hf.2.2.2.1
    (continuousOn_nonlinearityTerm hf.1 hf.2.2.1 hp) ht

/-- Neumann boundary condition `(A p)'_[0,1](0) = 0` whenever `c1Fun p` maps `[0, 1]` into
`[0, 1)`. -/
theorem derivWithin_c1Fun_nonlinearOp_zero_of_mem_Ico {f : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hf : IsSemipositoneNonlinearity f β) {ε : ℝ} {hε : 0 < ε} {p : ScaledC1 ε hε}
    (hp : ∀ s ∈ I01, c1Fun p s ∈ Ico 0 1) :
    derivWithin (c1Fun (nonlinearOp f β ε hε p)) I01 0 = 0 := by
  rw [derivWithin_c1Fun_eq _ (left_mem_Icc.2 zero_le_one),
    c1DerivFun_nonlinearOp_eq_of_mem_Ico hf hp (left_mem_Icc.2 zero_le_one),
    ODE.derivWithin_mixedBvpGreenOp_zero hf.2.2.1
      (continuousOn_nonlinearityTerm hf.1 hf.2.2.1 hp)]

/-- Dirichlet boundary condition `(A p)(1) = 0` whenever `c1Fun p` maps `[0, 1]` into
`[0, 1)`. -/
theorem c1Fun_nonlinearOp_one_of_mem_Ico {f : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hf : IsSemipositoneNonlinearity f β) {ε : ℝ} {hε : 0 < ε} {p : ScaledC1 ε hε}
    (hp : ∀ s ∈ I01, c1Fun p s ∈ Ico 0 1) :
    c1Fun (nonlinearOp f β ε hε p) 1 = 0 := by
  rw [c1Fun_nonlinearOp_eq_of_mem_Ico hf hp (right_mem_Icc.2 zero_le_one),
    ODE.mixedBvpGreenOp_one hf.2.2.1 (continuousOn_nonlinearityTerm hf.1 hf.2.2.1 hp)]

/-- Cone invariance `A(K_R) ⊆ K` for `0 ≤ R` and `R < 1`. -/
theorem mapsTo_nonlinearOp_positiveCone {f : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hf : IsSemipositoneNonlinearity f β) (ε : ℝ) (hε : 0 < ε)
    {R : ℝ} (_hR0 : 0 ≤ R) (hR1 : R < 1) :
    MapsTo (nonlinearOp f β ε hε) (coneTruncatedBall (positiveCone β ε hε) R)
      (positiveCone β ε hε) := by
  intro p hp
  have hp_ico : ∀ s ∈ I01, c1Fun p s ∈ Ico 0 1 := fun _ hs ↦
    c1Fun_mem_Ico_of_mem_coneTruncatedBall hf.2.2.1 hf.2.2.2.1 hR1 hp hs
  exact mem_positiveCone_of_eqOn_mixedBvpGreenOp hf.2.2.1 hf.2.2.2.1
    (continuousOn_nonlinearityTerm hf.1 hf.2.2.1 hp_ico)
    (fun _ hs ↦ nonlinearityTerm_nonneg hf hp_ico hs)
    (fun _ ht ↦ c1Fun_nonlinearOp_eq_of_mem_Ico hf hp_ico ht)

private theorem exists_green_and_weight_bounds {f : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hf : IsSemipositoneNonlinearity f β) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    (∃ M_G ≥ 0, ∀ t ∈ I01, ∀ s ∈ I01, |ODE.mixedBvpGreen β t s| ≤ M_G) ∧
      (∃ M_β ≥ 0, ∀ s ∈ I01, |β s| ≤ M_β) ∧
      (∃ M_f ≥ 0, ∀ s ∈ I01, ∀ u ∈ Icc (0 : ℝ) R, |f s u| ≤ M_f) := by
  obtain ⟨p_G, -, hp_G⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩⟩
    ((ODE.continuous_mixedBvpGreen hf.2.2.1).abs.continuousOn)
  obtain ⟨s_β, -, hs_β⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.2 zero_le_one⟩ hf.2.2.1.abs
  have hK_sub : I01 ×ˢ Icc (0 : ℝ) R ⊆ I01 ×ˢ Ico (0 : ℝ) 1 :=
    prod_mono Subset.rfl fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hR1⟩
  obtain ⟨p_f, -, hp_f⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), ⟨left_mem_Icc.2 zero_le_one, ⟨le_rfl, hR0⟩⟩⟩ ((hf.1.mono hK_sub).abs)
  exact ⟨⟨|ODE.mixedBvpGreen β p_G.1 p_G.2|, abs_nonneg _,
      fun t ht s hs ↦ hp_G (show (t, s) ∈ I01 ×ˢ I01 from ⟨ht, hs⟩)⟩,
    ⟨|β s_β|, abs_nonneg _, fun _ hs ↦ hs_β hs⟩,
    ⟨|f p_f.1 p_f.2|, abs_nonneg _,
      fun s hs u hu ↦ hp_f (show (s, u) ∈ I01 ×ˢ Icc 0 R from ⟨hs, hu⟩)⟩⟩

/-- Continuity of `nonlinearOp f β ε hε` on the truncated cone ball `K_R` for `0 ≤ R < 1`. -/
theorem continuousOn_nonlinearOp {f : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hf : IsSemipositoneNonlinearity f β) (ε : ℝ) (hε : 0 < ε)
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    ContinuousOn (nonlinearOp f β ε hε) (coneTruncatedBall (positiveCone β ε hε) R) := by
  rw [Metric.continuousOn_iff]
  obtain ⟨⟨M_G, hM_G0, hM_G⟩, ⟨M_β, hM_β0, hM_β⟩, ⟨M_f, _, hM_f⟩⟩ :=
    exists_green_and_weight_bounds hf hR0 hR1
  have hK_sub : I01 ×ˢ Icc (0 : ℝ) R ⊆ I01 ×ˢ Ico (0 : ℝ) 1 :=
    prod_mono Subset.rfl fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hR1⟩
  have hf_unif : UniformContinuousOn f.uncurry (I01 ×ˢ Icc (0 : ℝ) R) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hf.1.mono hK_sub)
  have hh_unif : UniformContinuousOn minkowskiAuxH (Icc (-(ε⁻¹ * R)) (ε⁻¹ * R)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous continuous_minkowskiAuxH.continuousOn
  let C_op : ℝ := max M_G (ε * (M_β * M_G + 1)) + 1
  have hC_op_pos : 0 < C_op := by
    have : 0 ≤ max M_G (ε * (M_β * M_G + 1)) := le_trans hM_G0 (le_max_left _ _)
    linarith
  let C_term : ℝ := M_f + M_β + 1
  have hC_term_pos : 0 < C_term := by linarith
  intro p₀ hp₀ η hη
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.1 hf_unif
    (η / (3 * C_op)) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.1 hh_unif
    (η / (3 * C_op * C_term)) (by positivity)
  let δ : ℝ := min (min δ₁ (ε * δ₂)) (η / (3 * C_op * C_term))
  refine ⟨δ, lt_min (lt_min hδ₁_pos (mul_pos hε hδ₂_pos)) (by positivity), fun p hp hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist
  have hterm_diff : ∀ s ∈ I01,
      |nonlinearityTerm f β ε hε p s - nonlinearityTerm f β ε hε p₀ s| ≤ η / C_op := by
    intro s hs
    have hu_mem : c1Fun p s ∈ Icc (0 : ℝ) R :=
      ⟨(c1Fun_mem_Ico_of_mem_coneTruncatedBall hf.2.2.1 hf.2.2.2.1 hR1 hp hs).1,
        (c1Fun_le_norm_c1Val p s).trans ((norm_c1Val_le_norm p).trans hp.2)⟩
    have hu₀_mem : c1Fun p₀ s ∈ Icc (0 : ℝ) R :=
      ⟨(c1Fun_mem_Ico_of_mem_coneTruncatedBall hf.2.2.1 hf.2.2.2.1 hR1 hp₀ hs).1,
        (c1Fun_le_norm_c1Val p₀ s).trans ((norm_c1Val_le_norm p₀).trans hp₀.2)⟩
    have hw_mem : c1DerivFun p s ∈ Icc (-(ε⁻¹ * R)) (ε⁻¹ * R) :=
      abs_le.1 ((abs_c1DerivFun_le p s).trans
        (mul_le_mul_of_nonneg_left hp.2 (inv_nonneg.2 hε.le)))
    have hw₀_mem : c1DerivFun p₀ s ∈ Icc (-(ε⁻¹ * R)) (ε⁻¹ * R) :=
      abs_le.1 ((abs_c1DerivFun_le p₀ s).trans
        (mul_le_mul_of_nonneg_left hp₀.2 (inv_nonneg.2 hε.le)))
    have hdu : |c1Fun p s - c1Fun p₀ s| ≤ ‖p - p₀‖ := by
      rw [← c1Fun_sub]; exact (abs_c1Fun_le_norm_c1Val (p - p₀) s).trans (norm_c1Val_le_norm _)
    have hdw : |c1DerivFun p s - c1DerivFun p₀ s| ≤ ε⁻¹ * ‖p - p₀‖ := by
      rw [← c1DerivFun_sub]; exact abs_c1DerivFun_le (p - p₀) s
    have hdist_su : dist (s, c1Fun p s) (s, c1Fun p₀ s) < δ₁ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
      exact hdu.trans_lt (hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hdist_w : dist (c1DerivFun p s) (c1DerivFun p₀ s) < δ₂ := by
      rw [Real.dist_eq]
      have hlt : ‖p - p₀‖ < ε * δ₂ :=
        hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      calc |c1DerivFun p s - c1DerivFun p₀ s| ≤ ε⁻¹ * ‖p - p₀‖ := hdw
        _ < ε⁻¹ * (ε * δ₂) := mul_lt_mul_of_pos_left hlt (inv_pos.2 hε)
        _ = δ₂ := by rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
    have hdf : |f s (c1Fun p s) - f s (c1Fun p₀ s)| < η / (3 * C_op) := by
      simpa [Real.dist_eq] using
        hδ₁ (s, c1Fun p s) ⟨hs, hu_mem⟩ (s, c1Fun p₀ s) ⟨hs, hu₀_mem⟩ hdist_su
    have hdh : |minkowskiAuxH (c1DerivFun p s) - minkowskiAuxH (c1DerivFun p₀ s)| <
        η / (3 * C_op * C_term) := by
      simpa [Real.dist_eq] using hδ₂ (c1DerivFun p s) hw_mem (c1DerivFun p₀ s) hw₀_mem hdist_w
    have hprod_le :
        |f s (c1Fun p s) * minkowskiAuxH (c1DerivFun p s) -
            f s (c1Fun p₀ s) * minkowskiAuxH (c1DerivFun p₀ s)| ≤
          2 * (η / (3 * C_op)) := by
      have hid :
          f s (c1Fun p s) * minkowskiAuxH (c1DerivFun p s) -
              f s (c1Fun p₀ s) * minkowskiAuxH (c1DerivFun p₀ s) =
            (f s (c1Fun p s) - f s (c1Fun p₀ s)) * minkowskiAuxH (c1DerivFun p s) +
              f s (c1Fun p₀ s) *
                (minkowskiAuxH (c1DerivFun p s) - minkowskiAuxH (c1DerivFun p₀ s)) := by
        ring
      rw [hid]
      have hh_abs : |minkowskiAuxH (c1DerivFun p s)| ≤ 1 := by
        rw [abs_of_nonneg (minkowskiAuxH_nonneg _)]; exact minkowskiAuxH_le_one _
      have ht1 : |(f s (c1Fun p s) - f s (c1Fun p₀ s)) * minkowskiAuxH (c1DerivFun p s)| ≤
          η / (3 * C_op) := by
        rw [abs_mul]
        exact (mul_le_mul hdf.le hh_abs (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      have ht2 : |f s (c1Fun p₀ s) *
          (minkowskiAuxH (c1DerivFun p s) - minkowskiAuxH (c1DerivFun p₀ s))| ≤
          η / (3 * C_op) := by
        rw [abs_mul]
        calc |f s (c1Fun p₀ s)| *
              |minkowskiAuxH (c1DerivFun p s) - minkowskiAuxH (c1DerivFun p₀ s)|
            ≤ C_term * (η / (3 * C_op * C_term)) :=
              mul_le_mul (by linarith [hM_f s hs (c1Fun p₀ s) hu₀_mem]) hdh.le
                (abs_nonneg _) hC_term_pos.le
          _ = η / (3 * C_op) := by field_simp [hC_term_pos.ne']
      linarith [abs_add_le
        ((f s (c1Fun p s) - f s (c1Fun p₀ s)) * minkowskiAuxH (c1DerivFun p s))
        (f s (c1Fun p₀ s) * (minkowskiAuxH (c1DerivFun p s) - minkowskiAuxH (c1DerivFun p₀ s)))]
    have hβ_le : |β s * c1Fun p s - β s * c1Fun p₀ s| ≤ η / (3 * C_op) := by
      rw [← mul_sub, abs_mul]
      calc |β s| * |c1Fun p s - c1Fun p₀ s|
          ≤ C_term * (η / (3 * C_op * C_term)) :=
            mul_le_mul (by linarith [hM_β s hs])
              (hdu.trans (hdist.le.trans (min_le_right _ _))) (abs_nonneg _) hC_term_pos.le
        _ = η / (3 * C_op) := by field_simp [hC_term_pos.ne']
    have hsum_id : nonlinearityTerm f β ε hε p s - nonlinearityTerm f β ε hε p₀ s =
        (f s (c1Fun p s) * minkowskiAuxH (c1DerivFun p s) -
            f s (c1Fun p₀ s) * minkowskiAuxH (c1DerivFun p₀ s)) +
          (β s * c1Fun p s - β s * c1Fun p₀ s) := by
      simp only [nonlinearityTerm_apply]; ring
    rw [hsum_id]
    have htri := abs_add_le
      (f s (c1Fun p s) * minkowskiAuxH (c1DerivFun p s) -
        f s (c1Fun p₀ s) * minkowskiAuxH (c1DerivFun p₀ s))
      (β s * c1Fun p s - β s * c1Fun p₀ s)
    have hthree : 2 * (η / (3 * C_op)) + η / (3 * C_op) = η / C_op := by ring
    linarith
  have hp_ico : ∀ s ∈ I01, c1Fun p s ∈ Ico 0 1 := fun _ hs ↦
    c1Fun_mem_Ico_of_mem_coneTruncatedBall hf.2.2.1 hf.2.2.2.1 hR1 hp hs
  have hp₀_ico : ∀ s ∈ I01, c1Fun p₀ s ∈ Ico 0 1 := fun _ hs ↦
    c1Fun_mem_Ico_of_mem_coneTruncatedBall hf.2.2.1 hf.2.2.2.1 hR1 hp₀ hs
  let U := ODE.mixedBvpGreenOp β (nonlinearityTerm f β ε hε p)
  let U₀ := ODE.mixedBvpGreenOp β (nonlinearityTerm f β ε hε p₀)
  have hu_diff_le : ∀ t ∈ I01,
      |c1Fun (nonlinearOp f β ε hε p) t - c1Fun (nonlinearOp f β ε hε p₀) t| ≤
        M_G * (η / C_op) := by
    intro t ht
    rw [c1Fun_nonlinearOp_eq_of_mem_Ico hf hp_ico ht,
      c1Fun_nonlinearOp_eq_of_mem_Ico hf hp₀_ico ht,
      ODE.mixedBvpGreenOp_apply, ODE.mixedBvpGreenOp_apply]
    have hint1 : IntervalIntegrable
        (fun s ↦ ODE.mixedBvpGreen β t s * nonlinearityTerm f β ε hε p s) volume 0 1 :=
      (((ODE.continuous_mixedBvpGreen hf.2.2.1).comp
        (continuous_const.prodMk continuous_id)).continuousOn.mul
        (continuousOn_nonlinearityTerm hf.1 hf.2.2.1 hp_ico)).intervalIntegrable_of_Icc zero_le_one
    have hint2 : IntervalIntegrable
        (fun s ↦ ODE.mixedBvpGreen β t s * nonlinearityTerm f β ε hε p₀ s) volume 0 1 :=
      (((ODE.continuous_mixedBvpGreen hf.2.2.1).comp
        (continuous_const.prodMk continuous_id)).continuousOn.mul
        (continuousOn_nonlinearityTerm hf.1 hf.2.2.1 hp₀_ico)).intervalIntegrable_of_Icc zero_le_one
    rw [← intervalIntegral.integral_sub hint1 hint2, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (E := ℝ) (a := 0) (b := 1)
      (C := M_G * (η / C_op)) fun s hs ↦ ?_).trans_eq (by simp)
    rw [uIoc_of_le zero_le_one] at hs
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact mul_le_mul (hM_G t ht s (Ioc_subset_Icc_self hs))
      (hterm_diff s (Ioc_subset_Icc_self hs)) (abs_nonneg _) hM_G0
  have hw_diff_le : ∀ t ∈ I01,
      |c1DerivFun (nonlinearOp f β ε hε p) t - c1DerivFun (nonlinearOp f β ε hε p₀) t| ≤
        (M_β * M_G + 1) * (η / C_op) := by
    intro t ht
    let W : ℝ → ℝ := fun s ↦ derivWithin U I01 s - derivWithin U₀ I01 s
    have hud := uniqueDiffOn_Icc zero_lt_one
    have hU'_c1 : ContDiffOn ℝ 1 (derivWithin U I01) I01 := by
      have h := contDiffOn_two_mixedBvpGreenOp_nonlinearityTerm hf hp_ico
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud] at h
      exact h.2.2
    have hU₀'_c1 : ContDiffOn ℝ 1 (derivWithin U₀ I01) I01 := by
      have h := contDiffOn_two_mixedBvpGreenOp_nonlinearityTerm hf hp₀_ico
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud] at h
      exact h.2.2
    have hW_deriv : ∀ s ∈ I01,
        HasDerivWithinAt W
          (β s * (U s - U₀ s) - (nonlinearityTerm f β ε hε p s - nonlinearityTerm f β ε hε p₀ s))
          I01 s := by
      intro s hs
      have hode1 := ODE.mixedBvpGreenOp_ode hf.2.2.1 hf.2.2.2.1
        (continuousOn_nonlinearityTerm hf.1 hf.2.2.1 hp_ico) hs
      have hode2 := ODE.mixedBvpGreenOp_ode hf.2.2.1 hf.2.2.2.1
        (continuousOn_nonlinearityTerm hf.1 hf.2.2.1 hp₀_ico) hs
      refine ((hU'_c1.differentiableOn one_ne_zero s hs).hasDerivWithinAt.sub
        (hU₀'_c1.differentiableOn one_ne_zero s hs).hasDerivWithinAt).congr_deriv ?_
      dsimp only [U, U₀] at hode1 hode2 ⊢
      linarith
    have hW0 : W 0 = 0 := by
      dsimp only [W, U, U₀]
      rw [ODE.derivWithin_mixedBvpGreenOp_zero hf.2.2.1
          (continuousOn_nonlinearityTerm hf.1 hf.2.2.1 hp_ico),
        ODE.derivWithin_mixedBvpGreenOp_zero hf.2.2.1
          (continuousOn_nonlinearityTerm hf.1 hf.2.2.1 hp₀_ico), sub_self]
    have hW_mvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hW_deriv (C := (M_β * M_G + 1) * (η / C_op))
      (fun s hs ↦ by
        rw [Real.norm_eq_abs]
        have hU_sub : |U s - U₀ s| ≤ M_G * (η / C_op) := by
          have h := hu_diff_le s hs
          rwa [c1Fun_nonlinearOp_eq_of_mem_Ico hf hp_ico hs,
            c1Fun_nonlinearOp_eq_of_mem_Ico hf hp₀_ico hs] at h
        calc |β s * (U s - U₀ s) -
              (nonlinearityTerm f β ε hε p s - nonlinearityTerm f β ε hε p₀ s)|
            ≤ |β s * (U s - U₀ s)| +
              |nonlinearityTerm f β ε hε p s - nonlinearityTerm f β ε hε p₀ s| := abs_sub _ _
          _ = |β s| * |U s - U₀ s| +
              |nonlinearityTerm f β ε hε p s - nonlinearityTerm f β ε hε p₀ s| := by rw [abs_mul]
          _ ≤ M_β * (M_G * (η / C_op)) + η / C_op :=
              add_le_add (mul_le_mul (hM_β s hs) hU_sub (abs_nonneg _) hM_β0) (hterm_diff s hs)
          _ = (M_β * M_G + 1) * (η / C_op) := by ring)
      (left_mem_Icc.2 zero_le_one) ht
    rw [hW0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hW_mvt
    rw [c1DerivFun_nonlinearOp_eq_of_mem_Ico hf hp_ico ht,
      c1DerivFun_nonlinearOp_eq_of_mem_Ico hf hp₀_ico ht]
    calc |W t| ≤ (M_β * M_G + 1) * (η / C_op) * |t - 0| := hW_mvt
      _ ≤ (M_β * M_G + 1) * (η / C_op) * 1 :=
          mul_le_mul_of_nonneg_left (by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2)
            (by positivity)
      _ = (M_β * M_G + 1) * (η / C_op) := mul_one _
  rw [dist_eq_norm, norm_scaledC1_eq]
  have hval_norm : ‖c1Val (nonlinearOp f β ε hε p - nonlinearOp f β ε hε p₀)‖ ≤
      M_G * (η / C_op) := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    rw [Real.norm_eq_abs, c1Val_sub, ContinuousMap.sub_apply,
      ← c1Fun_of_mem _ t.2, ← c1Fun_of_mem _ t.2]
    exact hu_diff_le t.1 t.2
  have hderiv_norm : ‖c1ScaledDeriv (nonlinearOp f β ε hε p - nonlinearOp f β ε hε p₀)‖ ≤
      ε * ((M_β * M_G + 1) * (η / C_op)) := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    rw [Real.norm_eq_abs, c1ScaledDeriv_sub, ContinuousMap.sub_apply]
    have hsub : c1ScaledDeriv (nonlinearOp f β ε hε p) t -
        c1ScaledDeriv (nonlinearOp f β ε hε p₀) t =
        ε * (c1DerivFun (nonlinearOp f β ε hε p) t.1 -
          c1DerivFun (nonlinearOp f β ε hε p₀) t.1) := by
      rw [c1DerivFun_of_mem _ t.2, c1DerivFun_of_mem _ t.2]
      field_simp [hε.ne']
    rw [hsub, abs_mul, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left (hw_diff_le t.1 t.2) hε.le
  have hmax_lt : max (M_G * (η / C_op)) (ε * ((M_β * M_G + 1) * (η / C_op))) < η := by
    have hcancel : C_op * (η / C_op) = η := mul_div_cancel₀ η hC_op_pos.ne'
    have h1 : M_G * (η / C_op) < C_op * (η / C_op) :=
      mul_lt_mul_of_pos_right
        (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)) (div_pos hη hC_op_pos)
    have h2 : ε * ((M_β * M_G + 1) * (η / C_op)) < C_op * (η / C_op) := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right
        (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)) (div_pos hη hC_op_pos)
    exact max_lt (h1.trans_eq hcancel) (h2.trans_eq hcancel)
  exact lt_of_le_of_lt (max_le_max hval_norm hderiv_norm) hmax_lt

/-- Complete continuity (relative compactness of image of bounded cone subsets) of
`nonlinearOp f β ε hε` on `coneTruncatedBall (positiveCone β ε hε) R` for `0 ≤ R < 1`. -/
theorem isCompact_closure_image_nonlinearOp {f : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hf : IsSemipositoneNonlinearity f β) (ε : ℝ) (hε : 0 < ε)
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    IsCompact (closure (nonlinearOp f β ε hε '' coneTruncatedBall (positiveCone β ε hε) R)) := by
  let S := coneTruncatedBall (positiveCone β ε hε) R
  obtain ⟨⟨M_G, hM_G0, hM_G⟩, ⟨M_β, hM_β0, hM_β⟩, ⟨M_f, hM_f0, hM_f⟩⟩ :=
    exists_green_and_weight_bounds hf hR0 hR1
  let M_g : ℝ := M_f + M_β * R
  have hM_g0 : 0 ≤ M_g := add_nonneg hM_f0 (mul_nonneg hM_β0 hR0)
  let M_u : ℝ := M_G * M_g
  have hM_u0 : 0 ≤ M_u := mul_nonneg hM_G0 hM_g0
  let M_w : ℝ := M_β * M_u + M_g
  have hM_w0 : 0 ≤ M_w := add_nonneg (mul_nonneg hM_β0 hM_u0) hM_g0
  have hg_bound : ∀ p ∈ S, ∀ s ∈ I01, |nonlinearityTerm f β ε hε p s| ≤ M_g := by
    intro p hp s hs
    have hu_mem : c1Fun p s ∈ Icc (0 : ℝ) R :=
      ⟨(c1Fun_mem_Ico_of_mem_coneTruncatedBall hf.2.2.1 hf.2.2.2.1 hR1 hp hs).1,
        (c1Fun_le_norm_c1Val p s).trans ((norm_c1Val_le_norm p).trans hp.2)⟩
    have hh_abs : |minkowskiAuxH (c1DerivFun p s)| ≤ 1 := by
      rw [abs_of_nonneg (minkowskiAuxH_nonneg _)]; exact minkowskiAuxH_le_one _
    rw [nonlinearityTerm_apply]
    calc |f s (c1Fun p s) * minkowskiAuxH (c1DerivFun p s) + β s * c1Fun p s|
        ≤ |f s (c1Fun p s)| * |minkowskiAuxH (c1DerivFun p s)| + |β s| * |c1Fun p s| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ M_f * 1 + M_β * R := add_le_add
          (mul_le_mul (hM_f s hs (c1Fun p s) hu_mem) hh_abs (abs_nonneg _) hM_f0)
          (mul_le_mul (hM_β s hs) (abs_le.2 ⟨by linarith [hu_mem.1], hu_mem.2⟩)
            (abs_nonneg _) hM_β0)
      _ = M_g := by simp only [M_g]; ring
  have hu_bound : ∀ p ∈ S, ∀ t ∈ I01, |c1Fun (nonlinearOp f β ε hε p) t| ≤ M_u := by
    intro p hp t ht
    have hp_ico : ∀ s ∈ I01, c1Fun p s ∈ Ico 0 1 := fun _ hs ↦
      c1Fun_mem_Ico_of_mem_coneTruncatedBall hf.2.2.1 hf.2.2.2.1 hR1 hp hs
    rw [c1Fun_nonlinearOp_eq_of_mem_Ico hf hp_ico ht, ODE.mixedBvpGreenOp_apply, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (E := ℝ) (a := 0) (b := 1)
      (C := M_u) fun s hs ↦ ?_).trans_eq (by simp)
    rw [uIoc_of_le zero_le_one] at hs
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM_G t ht s (Ioc_subset_Icc_self hs))
      (hg_bound p hp s (Ioc_subset_Icc_self hs)) (abs_nonneg _) hM_G0
  have hw_lip : ∀ p ∈ S, ∀ t₁ ∈ I01, ∀ t₂ ∈ I01,
      |c1DerivFun (nonlinearOp f β ε hε p) t₁ - c1DerivFun (nonlinearOp f β ε hε p) t₂| ≤
        M_w * |t₁ - t₂| := by
    intro p hp t₁ ht₁ t₂ ht₂
    have hp_ico : ∀ s ∈ I01, c1Fun p s ∈ Ico 0 1 := fun _ hs ↦
      c1Fun_mem_Ico_of_mem_coneTruncatedBall hf.2.2.1 hf.2.2.2.1 hR1 hp hs
    let U := ODE.mixedBvpGreenOp β (nonlinearityTerm f β ε hε p)
    have hU'_c1 : ContDiffOn ℝ 1 (derivWithin U I01) I01 := by
      have h := contDiffOn_two_mixedBvpGreenOp_nonlinearityTerm hf hp_ico
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl,
        contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)] at h
      exact h.2.2
    have hU'_deriv : ∀ s ∈ I01,
        HasDerivWithinAt (derivWithin U I01)
          (β s * U s - nonlinearityTerm f β ε hε p s) I01 s := by
      intro s hs
      have hode := ODE.mixedBvpGreenOp_ode hf.2.2.1 hf.2.2.2.1
        (continuousOn_nonlinearityTerm hf.1 hf.2.2.1 hp_ico) hs
      refine (hU'_c1.differentiableOn one_ne_zero s hs).hasDerivWithinAt.congr_deriv ?_
      dsimp only [U] at hode ⊢
      linarith
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hU'_deriv (C := M_w)
      (fun s hs ↦ by
        rw [Real.norm_eq_abs]
        have hUs : |U s| ≤ M_u := by
          have h := hu_bound p hp s hs
          rwa [c1Fun_nonlinearOp_eq_of_mem_Ico hf hp_ico hs] at h
        calc |β s * U s - nonlinearityTerm f β ε hε p s|
            ≤ |β s| * |U s| + |nonlinearityTerm f β ε hε p s| := by
              rw [← abs_mul]; exact abs_sub _ _
          _ ≤ M_β * M_u + M_g :=
              add_le_add (mul_le_mul (hM_β s hs) hUs (abs_nonneg _) hM_β0) (hg_bound p hp s hs)
          _ = M_w := rfl)
      ht₂ ht₁
    rw [c1DerivFun_nonlinearOp_eq_of_mem_Ico hf hp_ico ht₁,
      c1DerivFun_nonlinearOp_eq_of_mem_Ico hf hp_ico ht₂]
    simpa only [Real.norm_eq_abs] using hmvt
  have hw_bound : ∀ p ∈ S, ∀ t ∈ I01, |c1DerivFun (nonlinearOp f β ε hε p) t| ≤ M_w := by
    intro p hp t ht
    have hp_ico : ∀ s ∈ I01, c1Fun p s ∈ Ico 0 1 := fun _ hs ↦
      c1Fun_mem_Ico_of_mem_coneTruncatedBall hf.2.2.1 hf.2.2.2.1 hR1 hp hs
    have hw0 : c1DerivFun (nonlinearOp f β ε hε p) 0 = 0 := by
      rw [c1DerivFun_nonlinearOp_eq_of_mem_Ico hf hp_ico (left_mem_Icc.2 zero_le_one),
        ODE.derivWithin_mixedBvpGreenOp_zero hf.2.2.1
          (continuousOn_nonlinearityTerm hf.1 hf.2.2.1 hp_ico)]
    have hlip := hw_lip p hp t ht 0 (left_mem_Icc.2 zero_le_one)
    rw [hw0, sub_zero, sub_zero, abs_of_nonneg ht.1] at hlip
    exact hlip.trans (mul_le_of_le_one_right hM_w0 ht.2)
  have hu_lip : ∀ p ∈ S, ∀ t₁ ∈ I01, ∀ t₂ ∈ I01,
      |c1Fun (nonlinearOp f β ε hε p) t₁ - c1Fun (nonlinearOp f β ε hε p) t₂| ≤
        M_w * |t₁ - t₂| := by
    intro p hp t₁ ht₁ t₂ ht₂
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun _ hs ↦ hasDerivWithinAt_c1Fun (nonlinearOp f β ε hε p) hs) (C := M_w)
        (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hw_bound p hp s hs) ht₂ ht₁
  let f₁ : S → C0 := fun p ↦ c1Val (nonlinearOp f β ε hε p.1)
  let f₂ : S → C0 := fun p ↦ c1ScaledDeriv (nonlinearOp f β ε hε p.1)
  have hf₁_eq : Equicontinuous fun p : S ↦ ⇑(f₁ p) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro η hη
    refine ⟨η / (M_w + 1), by positivity, fun y hy p ↦ ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] at hy
    rw [Real.dist_eq, show f₁ p x = c1Fun (nonlinearOp f β ε hε p.1) x.1 from
        (c1Fun_of_mem _ x.2).symm,
      show f₁ p y = c1Fun (nonlinearOp f β ε hε p.1) y.1 from (c1Fun_of_mem _ y.2).symm]
    calc |c1Fun (nonlinearOp f β ε hε p.1) x.1 - c1Fun (nonlinearOp f β ε hε p.1) y.1|
        ≤ M_w * |x.1 - y.1| := hu_lip p.1 p.2 x.1 x.2 y.1 y.2
      _ ≤ M_w * (η / (M_w + 1)) := mul_le_mul_of_nonneg_left hy.le hM_w0
      _ < (M_w + 1) * (η / (M_w + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one M_w) (div_pos hη (by positivity))
      _ = η := mul_div_cancel₀ η (by positivity)
  have hf₂_eq : Equicontinuous fun p : S ↦ ⇑(f₂ p) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro η hη
    refine ⟨η / (ε * (M_w + 1)), by positivity, fun y hy p ↦ ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] at hy
    have h1 : f₂ p x = ε * c1DerivFun (nonlinearOp f β ε hε p.1) x.1 := by
      rw [c1DerivFun_of_mem _ x.2, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
    have h2 : f₂ p y = ε * c1DerivFun (nonlinearOp f β ε hε p.1) y.1 := by
      rw [c1DerivFun_of_mem _ y.2, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
    rw [Real.dist_eq, h1, h2, ← mul_sub, abs_mul, abs_of_pos hε]
    calc ε * |c1DerivFun (nonlinearOp f β ε hε p.1) x.1 -
            c1DerivFun (nonlinearOp f β ε hε p.1) y.1|
        ≤ ε * (M_w * |x.1 - y.1|) :=
          mul_le_mul_of_nonneg_left (hw_lip p.1 p.2 x.1 x.2 y.1 y.2) hε.le
      _ ≤ ε * (M_w * (η / (ε * (M_w + 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy.le hM_w0) hε.le
      _ < (ε * (M_w + 1)) * (η / (ε * (M_w + 1))) := by
          rw [← mul_assoc]
          exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (lt_add_one M_w) hε)
            (div_pos hη (by positivity))
      _ = η := mul_div_cancel₀ η (by positivity)
  have hK₁ : IsCompact (closure (range f₁)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hf₁_eq fun x ↦
      ⟨Icc (-M_u) M_u, isCompact_Icc, fun p ↦ abs_le.1 <| by
        rw [show f₁ p x = c1Fun (nonlinearOp f β ε hε p.1) x.1 from (c1Fun_of_mem _ x.2).symm]
        exact hu_bound p.1 p.2 x.1 x.2⟩
  have hK₂ : IsCompact (closure (range f₂)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hf₂_eq fun x ↦
      ⟨Icc (-(ε * M_w)) (ε * M_w), isCompact_Icc, fun p ↦ abs_le.1 <| by
        have h : f₂ p x = ε * c1DerivFun (nonlinearOp f β ε hε p.1) x.1 := by
          rw [c1DerivFun_of_mem _ x.2, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
        rw [h, abs_mul, abs_of_pos hε]
        exact mul_le_mul_of_nonneg_left (hw_bound p.1 p.2 x.1 x.2) hε.le⟩
  have hprod_comp : IsCompact (Subtype.val ⁻¹' (closure (range f₁) ×ˢ closure (range f₂)) :
      Set (ScaledC1 ε hε)) :=
    Topology.IsClosedEmbedding.isCompact_preimage
      (isClosed_scaledC1Submodule ε hε).isClosedEmbedding_subtypeVal (hK₁.prod hK₂)
  refine hprod_comp.of_isClosed_subset isClosed_closure
    (closure_minimal ?_ hprod_comp.isClosed)
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨subset_closure ⟨⟨p, hp⟩, rfl⟩, subset_closure ⟨⟨p, hp⟩, rfl⟩⟩

/-- Every nonzero fixed point `p ∈ K` of `nonlinearOp f β ε hε` with `‖c1Val p‖ < 1` yields a
positive classical solution `c1Fun p` of the Minkowski mixed boundary value problem. -/
theorem isPositiveMinkowskiMixedSol_of_fixedPoint_nonlinearOp {f : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hf : IsSemipositoneNonlinearity f β) {ε : ℝ} {hε : 0 < ε} {p : ScaledC1 ε hε}
    (hp_cone : p ∈ positiveCone β ε hε) (hp_pos : 0 < ‖p‖) (hp_lt : ‖c1Val p‖ < 1)
    (hp_fix : nonlinearOp f β ε hε p = p) :
    IsPositiveMinkowskiMixedSol f (c1Fun p) := by
  have hp_ico : ∀ s ∈ I01, c1Fun p s ∈ Ico 0 1 := fun s hs ↦
    ⟨c1Fun_nonneg_of_mem_positiveCone hf.2.2.1 hf.2.2.2.1 hp_cone hs,
      (c1Fun_le_norm_c1Val p s).trans_lt hp_lt⟩
  have hval_pos : 0 < ‖c1Val p‖ := by
    by_contra! hle
    rw [eq_zero_of_c1Val_eq_zero (norm_le_zero_iff.1 hle), norm_zero] at hp_pos
    exact lt_irrefl 0 hp_pos
  rw [isPositiveMinkowskiMixedSol_iff_isPositiveAuxMixedSol hf]
  refine ⟨⟨contDiffOn_one_c1Fun p, ?_, hp_ico, ?_, ?_, ?_⟩,
    fun t ht ↦ c1Fun_pos_of_mem_positiveCone hf.2.2.1 hf.2.2.2.1 hp_cone hval_pos ht⟩
  · rw [← hp_fix]
    exact (contDiffOn_two_c1Fun_nonlinearOp_of_mem_Ico hf hp_ico).mono Ioo_subset_Icc_self
  · intro t ht
    have hode := c1Fun_nonlinearOp_ode_Ioo_of_mem_Ico hf hp_ico ht
    rw [hp_fix, nonlinearityTerm_apply, ← deriv_c1Fun_eq p ht] at hode
    linarith
  · rw [← hp_fix]
    exact derivWithin_c1Fun_nonlinearOp_zero_of_mem_Ico hf hp_ico
  · rw [← hp_fix]
    exact c1Fun_nonlinearOp_one_of_mem_Ico hf hp_ico

/-- One-to-one correspondence between positive classical solutions of the Minkowski mixed BVP and
nontrivial fixed points of `nonlinearOp f β ε hε` in `positiveCone β ε hε` with `‖c1Val p‖ < 1`. -/
theorem isPositiveMinkowskiMixedSol_iff_fixedPoint_nonlinearOp {f : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hf : IsSemipositoneNonlinearity f β) (ε : ℝ) (hε : 0 < ε) (u : ℝ → ℝ) :
    IsPositiveMinkowskiMixedSol f u ↔
      ∃ p ∈ positiveCone β ε hε, 0 < ‖c1Val p‖ ∧ ‖c1Val p‖ < 1 ∧
        nonlinearOp f β ε hε p = p ∧ EqOn u (c1Fun p) I01 := by
  constructor
  · intro hu
    have hu_aux : IsPositiveAuxMixedSol f u :=
      (isPositiveMinkowskiMixedSol_iff_isPositiveAuxMixedSol hf).1 hu
    let p : ScaledC1 ε hε := mkScaledC1 (hε := hε) hu_aux.1.1
    have hp_eq : EqOn u (c1Fun p) I01 := fun _ ht ↦ (c1Fun_mkScaledC1 hu_aux.1.1 ht).symm
    have hp_ico : ∀ s ∈ I01, c1Fun p s ∈ Ico 0 1 := fun s hs ↦ by
      rw [← hp_eq hs]; exact hu_aux.1.2.2.1 s hs
    have hnorm_lt : ‖c1Val p‖ < 1 := by
      obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn
        ⟨0, left_mem_Icc.2 zero_le_one⟩ hu_aux.1.1.continuousOn
      have hmax_nonneg : 0 ≤ u t_max :=
        (hu_aux.1.2.2.1 (0 : ℝ) (left_mem_Icc.2 zero_le_one)).1.trans
          (hmax (left_mem_Icc.2 zero_le_one))
      have hnorm_le : ‖c1Val p‖ ≤ u t_max := by
        rw [ContinuousMap.norm_le (c1Val p) hmax_nonneg]
        intro t
        rw [Real.norm_eq_abs, ← c1Fun_of_mem p t.2, ← hp_eq t.2,
          abs_of_nonneg (hu_aux.1.2.2.1 t.1 t.2).1]
        exact hmax t.2
      exact hnorm_le.trans_lt (hu_aux.1.2.2.1 t_max ht_max).2
    have hnorm_pos : 0 < ‖c1Val p‖ := by
      have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hhalf_Icc : (1 / 2 : ℝ) ∈ I01 := Ioo_subset_Icc_self hhalf
      have hle := ContinuousMap.norm_coe_le_norm (c1Val p) ⟨1 / 2, hhalf_Icc⟩
      rw [Real.norm_eq_abs, ← c1Fun_of_mem p hhalf_Icc, ← hp_eq hhalf_Icc,
        abs_of_pos (hu_aux.2 (1 / 2) hhalf)] at hle
      exact (hu_aux.2 (1 / 2) hhalf).trans_le hle
    let w : ℝ → ℝ := ODE.mixedBvpGreenOp β (nonlinearityTerm f β ε hε p)
    have hw_c2 : ContDiffOn ℝ 2 w I01 :=
      contDiffOn_two_mixedBvpGreenOp_nonlinearityTerm hf hp_ico
    have hu_eq_w : EqOn u w I01 := by
      let d : ℝ → ℝ := fun t ↦ u t - w t
      have hd_c1 : ContDiffOn ℝ 1 d I01 := hu_aux.1.1.sub (hw_c2.of_le one_le_two)
      have hd_c2_ioo : ContDiffOn ℝ 2 d (Ioo 0 1) :=
        hu_aux.1.2.1.sub (hw_c2.mono Ioo_subset_Icc_self)
      have hud := uniqueDiffOn_Icc zero_lt_one
      let d₁ : ℝ → ℝ := derivWithin d I01
      have hd₁_cont : ContinuousOn d₁ I01 := hd_c1.continuousOn_derivWithin hud le_rfl
      have hd_deriv : ∀ t ∈ I01, HasDerivWithinAt d (d₁ t) I01 t := fun t ht ↦
        (hd_c1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      have hd₁_ioo_eq : EqOn d₁ (deriv d) (Ioo 0 1) := fun t ht ↦
        (((hd_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv).symm
      have hd₁_deriv_ioo : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt d₁ (β t * d t) t := by
        intro t ht
        have hev : d₁ =ᶠ[𝓝 t] deriv d :=
          Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hd₁_ioo_eq
        have hdiff_d' : DifferentiableAt ℝ (deriv d) t :=
          ((hd_c2_ioo.deriv_of_isOpen (m := 1) isOpen_Ioo (by norm_num)).differentiableOn
            one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds ht)
        refine (hdiff_d'.hasDerivAt.congr_of_eventuallyEq hev).congr_deriv ?_
        have hderiv_sub : deriv d =ᶠ[𝓝 t] fun s ↦ deriv u s - deriv w s := by
          filter_upwards
            [(hu_aux.1.1.differentiableOn one_ne_zero).eventually_differentiableAt
              (Icc_mem_nhds ht.1 ht.2),
             ((hw_c2.of_le one_le_two).differentiableOn one_ne_zero).eventually_differentiableAt
              (Icc_mem_nhds ht.1 ht.2)] with s hsu hsw
          exact deriv_sub hsu hsw
        have hdiff_u' : DifferentiableAt ℝ (deriv u) t :=
          ((hu_aux.1.2.1.deriv_of_isOpen (m := 1) isOpen_Ioo (by norm_num)).differentiableOn
            one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds ht)
        have hdiff_w' : DifferentiableAt ℝ (deriv w) t :=
          (((hw_c2.mono Ioo_subset_Icc_self).deriv_of_isOpen
            (m := 1) isOpen_Ioo (by norm_num)).differentiableOn
            one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds ht)
        rw [hderiv_sub.deriv_eq, deriv_fun_sub hdiff_u' hdiff_w']
        have hu_ode := hu_aux.1.2.2.2.1 t ht
        have hw_ode := ODE.mixedBvpGreenOp_ode_Ioo hf.2.2.1 hf.2.2.2.1
          (continuousOn_nonlinearityTerm hf.1 hf.2.2.1 hp_ico) ht
        have hd_eq_p : deriv u t = c1DerivFun p t := by
          rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
            derivWithin_congr hp_eq (hp_eq (Ioo_subset_Icc_self ht)),
            derivWithin_c1Fun_eq p (Ioo_subset_Icc_self ht)]
        dsimp only [d, w] at hw_ode ⊢
        rw [hd_eq_p] at hu_ode
        rw [nonlinearityTerm_apply, ← hp_eq (Ioo_subset_Icc_self ht)] at hw_ode
        rw [mul_sub]
        linarith
      have hd₁0 : d₁ 0 = 0 := by
        have h0 : (0 : ℝ) ∈ I01 := left_mem_Icc.2 zero_le_one
        have hd_zero : HasDerivWithinAt d (0 - 0) I01 0 :=
          ((hu_aux.1.1.differentiableOn one_ne_zero 0 h0).hasDerivWithinAt.congr_deriv
            hu_aux.1.2.2.2.2.1).sub
            (((hw_c2.of_le one_le_two).differentiableOn one_ne_zero 0
              h0).hasDerivWithinAt.congr_deriv
              (ODE.derivWithin_mixedBvpGreenOp_zero hf.2.2.1
                (continuousOn_nonlinearityTerm hf.1 hf.2.2.1 hp_ico)))
        simpa [d₁] using hd_zero.derivWithin (hud 0 h0)
      have hd1 : d 1 = 0 := by
        dsimp only [d, w]
        rw [hu_aux.1.2.2.2.2.2, ODE.mixedBvpGreenOp_one hf.2.2.1
          (continuousOn_nonlinearityTerm hf.1 hf.2.2.1 hp_ico), sub_self]
      have hF_cont : ContinuousOn (fun s ↦ d s * d₁ s) I01 := hd_c1.continuousOn.mul hd₁_cont
      have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
          HasDerivAt (fun s ↦ d s * d₁ s) (d₁ t ^ 2 + β t * d t ^ 2) t := fun t ht ↦
        (((hd_deriv t (Ioo_subset_Icc_self ht)).fun_mul
          (hd₁_deriv_ioo t ht).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)).congr_deriv (by ring)
      have hint_cont : ContinuousOn (fun t ↦ d₁ t ^ 2 + β t * d t ^ 2) I01 :=
        (hd₁_cont.pow 2).add (hf.2.2.1.mul (hd_c1.continuousOn.pow 2))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        hF_cont hF_deriv (hint_cont.intervalIntegrable_of_Icc zero_le_one)
      rw [hd1, hd₁0, zero_mul, mul_zero, sub_zero] at hftc
      have hae := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
        (by
          rw [Ioc_eq_empty (not_lt.2 zero_le_one), union_empty]
          exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
            add_nonneg (sq_nonneg _) (mul_nonneg (hf.2.2.2.1 t (Ioc_subset_Icc_self ht))
              (sq_nonneg _)))
        (hint_cont.intervalIntegrable_of_Icc zero_le_one)).1 hftc
      rw [Ioc_eq_empty (not_lt.2 zero_le_one), union_empty] at hae
      have hd₁_ioo_zero : EqOn d₁ (fun _ ↦ 0) (Ioo 0 1) := by
        intro t ht
        by_contra! hne
        have hpos : 0 < d₁ t ^ 2 + β t * d t ^ 2 :=
          add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hne)
            (mul_nonneg (hf.2.2.2.1 t (Ioo_subset_Icc_self ht)) (sq_nonneg _))
        have hev_pos : ∀ᶠ s in 𝓝[Ioc (0 : ℝ) 1] t, 0 < d₁ s ^ 2 + β s * d s ^ 2 :=
          ((hint_cont t (Ioo_subset_Icc_self ht)).mono Ioc_subset_Icc_self).eventually
            (lt_mem_nhds hpos)
        rw [Filter.Eventually, mem_nhdsWithin] at hev_pos
        obtain ⟨U_open, hU_open, htU, hU_sub⟩ := hev_pos
        have hvol_pos : 0 < volume (U_open ∩ Ioo (0 : ℝ) 1) :=
          (hU_open.inter isOpen_Ioo).measure_pos volume ⟨t, htU, ht⟩
        have hle_res : volume.restrict (Ioc (0 : ℝ) 1) (U_open ∩ Ioo (0 : ℝ) 1) ≤ 0 :=
          (ae_iff.1 hae) ▸ measure_mono fun s hs ↦
            ne_of_gt (hU_sub ⟨hs.1, Ioo_subset_Ioc_self hs.2⟩)
        rw [Measure.restrict_apply (hU_open.inter isOpen_Ioo).measurableSet,
          inter_eq_left.2 (inter_subset_right.trans Ioo_subset_Ioc_self)] at hle_res
        exact not_lt.mpr hle_res hvol_pos
      have hd₁_icc_zero : EqOn d₁ (fun _ ↦ 0) I01 :=
        hd₁_ioo_zero.of_subset_closure hd₁_cont continuousOn_const
          Ioo_subset_Icc_self (closure_Ioo zero_ne_one).ge
      intro t ht
      have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hd_deriv s hs).congr_deriv (hd₁_icc_zero hs)) (C := 0)
        (fun _ _ ↦ norm_zero.le) (right_mem_Icc.2 zero_le_one) ht
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hd1] at hmvt
      exact sub_eq_zero.1 hmvt
    have hp_cone : p ∈ positiveCone β ε hε :=
      mem_positiveCone_of_eqOn_mixedBvpGreenOp hf.2.2.1 hf.2.2.2.1
        (continuousOn_nonlinearityTerm hf.1 hf.2.2.1 hp_ico)
        (fun _ hs ↦ nonlinearityTerm_nonneg hf hp_ico hs)
        (fun _ ht ↦ (hp_eq ht).symm.trans (hu_eq_w ht))
    have hp_fix : nonlinearOp f β ε hε p = p := by
      apply Subtype.ext; apply Prod.ext
      · ext t
        rw [← c1Val_apply, ← c1Val_apply, ← c1Fun_of_mem _ t.2,
          c1Fun_nonlinearOp_eq_of_mem_Ico hf hp_ico t.2]
        change w t.1 = (c1Val p) t
        rw [← hu_eq_w t.2, hp_eq t.2, c1Fun_of_mem p t.2]
      · ext t
        have h1 : c1ScaledDeriv (nonlinearOp f β ε hε p) t = ε * derivWithin w I01 t.1 := by
          have hd := c1DerivFun_nonlinearOp_eq_of_mem_Ico hf hp_ico t.2
          rw [c1DerivFun_of_mem _ t.2] at hd
          have h := congrArg (fun x ↦ ε * x) hd
          rwa [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at h
        have h2 : c1ScaledDeriv p t = ε * derivWithin u I01 t.1 := by
          have hd := c1DerivFun_mkScaledC1 (hε := hε) hu_aux.1.1 t.2
          rw [c1DerivFun_of_mem p t.2] at hd
          have h := congrArg (fun x ↦ ε * x) hd
          rwa [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at h
        rw [← c1ScaledDeriv_apply, ← c1ScaledDeriv_apply, h1, h2,
          derivWithin_congr hu_eq_w (hu_eq_w t.2)]
    exact ⟨p, hp_cone, hnorm_pos, hnorm_lt, hp_fix, hp_eq⟩
  · rintro ⟨p, hp_cone, hnorm_pos, hnorm_lt, hp_fix, hp_eq⟩
    have hsol_p := isPositiveMinkowskiMixedSol_of_fixedPoint_nonlinearOp hf hp_cone
      (hnorm_pos.trans_le (norm_c1Val_le_norm p)) hnorm_lt hp_fix
    rw [isPositiveMinkowskiMixedSol_iff_isPositiveAuxMixedSol hf] at hsol_p ⊢
    refine ⟨⟨hsol_p.1.1.congr hp_eq, hsol_p.1.2.1.congr (hp_eq.mono Ioo_subset_Icc_self),
      fun t ht ↦ hp_eq ht ▸ hsol_p.1.2.2.1 t ht, fun t ht ↦ ?_,
      (derivWithin_congr hp_eq (hp_eq (left_mem_Icc.2 zero_le_one))).trans hsol_p.1.2.2.2.2.1,
      (hp_eq (right_mem_Icc.2 zero_le_one)).trans hsol_p.1.2.2.2.2.2⟩,
      fun t ht ↦ hp_eq (Ioo_subset_Icc_self ht) ▸ hsol_p.2 t ht⟩
    have hev : u =ᶠ[𝓝 t] c1Fun p := Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) hp_eq
    rw [hev.deriv.deriv_eq, hev.deriv_eq, hp_eq (Ioo_subset_Icc_self ht)]
    exact hsol_p.1.2.2.2.1 t ht

end Papers.arxiv_2608_05711

end
