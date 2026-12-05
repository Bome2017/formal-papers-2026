module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunan Wang, Jizhou Yan, Chuxiong Hu, Zeyang
   Li, "Reachability-Augmented Dual Dynamic Programming for Optimal Path Parameterization",
   arXiv:2605.19089v2 (2026-10-30), https://arxiv.org/abs/2605.19089v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.DirectionalDerivative
public import PaperLib.Geometry.Convex.Zonotope
public import Papers.arxiv_2605_19089.ConvexityAndReachability
public import Papers.arxiv_2605_19089.GoppDcAndSlater
public import Papers.arxiv_2605_19089.KinematicsAndExamples
public import Papers.arxiv_2605_19089.Opp2AndOpp3

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# COPP2 Control-Bound Derivatives and COPP3 Reachable Polytopes

Formalizes Sections 5.1.2 (`sub2sec:ardp_opp2_subgradient`) and 5.2.1–5.2.2 (`subsec:ardp_copp3`,
Eqs. 25–26, inner/outer polytope sandwich, Remark on two-sided tangent bounds, and residual
triangles) of `arXiv:2605.19089v2` (`2026-10-30`) under standard Lean axioms. Ear-clipping and
local exactness preservation are formalized in `Papers.arxiv_2605_19089.Copp3LocalExactness`.

## Main declarations

- `Papers.arxiv_2605_19089.copp2ControlLow`,
  `Papers.arxiv_2605_19089.copp2ControlUpp`,
  `Papers.arxiv_2605_19089.copp2_admissibleControlSet_eq_Icc`,
  `Papers.arxiv_2605_19089.copp2_affine_controlBounds_eq_sup_inf`,
  `Papers.arxiv_2605_19089.copp2_hasLipschitzControlBounds_of_affine`,
  `Papers.arxiv_2605_19089.hasDerivWithinAt_affine_sup'_Ioi`,
  `Papers.arxiv_2605_19089.hasDerivWithinAt_affine_inf'_Ioi`,
  `Papers.arxiv_2605_19089.copp2_controlLow_hasDerivWithinAt_Ioi`,
  `Papers.arxiv_2605_19089.copp2_controlUpp_hasDerivWithinAt_Ioi`,
  `Papers.arxiv_2605_19089.copp2_controlLow_hasDerivWithinAt_Iio`,
  `Papers.arxiv_2605_19089.copp2_controlUpp_hasDerivWithinAt_Iio`
- `Papers.arxiv_2605_19089.copp3PreProjectionSet`,
  `Papers.arxiv_2605_19089.copp3OneStepExactSet`,
  `Papers.arxiv_2605_19089.copp3OneStepExactSet_backwardReachableSet_eq`,
  `Papers.arxiv_2605_19089.isCompactPolyhedron_copp3OneStepExactSet_of_affine`,
  `Papers.arxiv_2605_19089.isPolytope_copp3OneStepExactSet_of_affine`,
  `Papers.arxiv_2605_19089.copp3_projection_supportingHalfspace`
- `Papers.arxiv_2605_19089.copp3InnerPolytope`,
  `Papers.arxiv_2605_19089.copp3OuterPolytope`,
  `Papers.arxiv_2605_19089.copp3_inner_subset_outer`,
  `Papers.arxiv_2605_19089.copp3_twoSidedTangent_tighter_than_normal`,
  `Papers.arxiv_2605_19089.copp3OuterPolytope_tangent_subset_normal`,
  `Papers.arxiv_2605_19089.residualTriangle`,
  `Papers.arxiv_2605_19089.residualTriangleArea`,
  `Papers.arxiv_2605_19089.outerWedge_diff_chord_subset_residualTriangle`,
  `Papers.arxiv_2605_19089.copp3OuterPolytope_diff_inner_subset_union_residualTriangles`

## Source correspondence

`document.tex` (`arXiv:2605.19089v2`, `2026-10-30`):
- Section 5.1.2 (`\label{sub2sec:ardp_opp2_subgradient}`, lines 728–731): admissible control
  interval `[copp2ControlLow, copp2ControlUpp]`, affine closed-form bounds,
  `HasLipschitzControlBounds`, and active-constraint right and left directional derivatives
- Section 5.2 (`\label{subsec:ardp_copp3}`, lines 736–744) & Section 5.2.1
  (`\label{sub2sec:backward_set_copp3_extend}`, lines 746–779) & Section 5.2.2
  (`\label{sub2sec:backward_set_copp3_clip}`, lines 780–784): pre-projection set
  `\widetilde{\mathcal{B}}_k` Eq. (25) (`eq:reachable_set_copp3_3d_before_projection`, line 756),
  projection-based vertex/halfspace Eq. (26) (`eq:reachable_set_copp3_extend`, line 761),
  inner/outer polytopes `\mathcal{B}_{\text{in}} \subseteq \widehat{\mathcal{B}}_{\text{e}k}
  \subseteq \mathcal{B}_{\text{out}}` (lines 768–771), residual triangles (line 772), and
  two-sided tangent bound remark (lines 774–776)

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Finset Metric
open scoped Topology InnerProductSpace Affine BigOperators

namespace Papers.arxiv_2605_19089

/-! ### 1. Section 5.1.2: COPP2 Admissible Control Bounds & Active-Constraint Derivatives -/

section Copp2ControlBounds

/-- Embed a scalar `r : ℝ` as a 1D COPP2 state vector `WithLp.toLp 2 ![r]`. -/
def opp2State (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![r]

theorem opp2State_def (r : ℝ) : opp2State r = WithLp.toLp 2 ![r] := by rfl

@[simp, grind =] theorem opp2State_apply (r : ℝ) : (opp2State r).ofLp 0 = r := by rfl

private def euclid1CoordCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  ({ toFun := fun v ↦ v.ofLp 0
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ).toContinuousLinearMap

@[simp] private lemma euclid1CoordCLM_apply (v : EuclideanSpace ℝ (Fin 1)) :
    euclid1CoordCLM v = v.ofLp 0 := rfl

/-- Lower admissible control bound `\underline{u}_k(x)` at stage `k` for COPP2 (`d = 1`). -/
def copp2ControlLow {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram 1 N ιf ιh) (k : Fin N) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  sInf (P.admissibleControlSet k x)

theorem copp2ControlLow_def {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram 1 N ιf ιh) (k : Fin N) (x : EuclideanSpace ℝ (Fin 1)) :
    copp2ControlLow P k x = sInf (P.admissibleControlSet k x) := by rfl

/-- Upper admissible control bound `\overline{u}_k(x)` at stage `k` for COPP2 (`d = 1`). -/
def copp2ControlUpp {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram 1 N ιf ιh) (k : Fin N) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  sSup (P.admissibleControlSet k x)

theorem copp2ControlUpp_def {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram 1 N ιf ιh) (k : Fin N) (x : EuclideanSpace ℝ (Fin 1)) :
    copp2ControlUpp P k x = sSup (P.admissibleControlSet k x) := by rfl

/-- For COPP2 (`d = 1`) and `x ∈ \mathcal{B}_k`, `\mathcal{C}_k(x) = [\underline{u}_k(x),
\overline{u}_k(x)]` with `\underline{u}_k(x) ≤ \overline{u}_k(x)`. -/
theorem copp2_admissibleControlSet_eq_Icc {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram 1 N ιf ιh} (hcopp : IsCOPP P) {k : Fin N}
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ P.backwardReachableSet k.castSucc) :
    copp2ControlLow P k x ≤ copp2ControlUpp P k x ∧
      P.admissibleControlSet k x = Set.Icc (copp2ControlLow P k x) (copp2ControlUpp P k x) := by
  simpa only [copp2ControlLow_def, copp2ControlUpp_def] using
    admissibleControlSet_eq_Icc_sInf_sSup hcopp hx

/-- Affine lower-bound component `α_i x + β_i` for `u` at `i : Unit ⊕ {j : ι // b j < 0}`:
`Sum.inl ()` gives `(lowNext - x) / Δ` and `Sum.inr j` gives `(-a j / b j) * x - c j / b j`. -/
def copp2LowAffineVal {ι : Type*} (a b c : ι → ℝ) (lowNext Δ : ℝ)
    (i : Unit ⊕ { j : ι // b j < 0 }) (x : ℝ) : ℝ :=
  match i with
  | Sum.inl () => (-1 / Δ) * x + lowNext / Δ
  | Sum.inr j => (-a j.1 / b j.1) * x + (-c j.1 / b j.1)

theorem copp2LowAffineVal_def {ι : Type*} (a b c : ι → ℝ) (lowNext Δ : ℝ)
    (i : Unit ⊕ { j : ι // b j < 0 }) :
    copp2LowAffineVal a b c lowNext Δ i = fun x ↦
      match i with
      | Sum.inl () => (-1 / Δ) * x + lowNext / Δ
      | Sum.inr j => (-a j.1 / b j.1) * x + (-c j.1 / b j.1) := by
  ext x; cases i <;> rfl

/-- Slope `α_i` of `copp2LowAffineVal`. -/
def copp2LowAffineSlope {ι : Type*} (a b : ι → ℝ) (Δ : ℝ)
    (i : Unit ⊕ { j : ι // b j < 0 }) : ℝ :=
  match i with
  | Sum.inl () => -1 / Δ
  | Sum.inr j => -a j.1 / b j.1

theorem copp2LowAffineSlope_def {ι : Type*} (a b : ι → ℝ) (Δ : ℝ)
    (i : Unit ⊕ { j : ι // b j < 0 }) :
    copp2LowAffineSlope a b Δ i =
      match i with
      | Sum.inl () => -1 / Δ
      | Sum.inr j => -a j.1 / b j.1 := by rfl

/-- Affine upper-bound component `α_i x + β_i` for `u` at `i : Unit ⊕ {j : ι // 0 < b j}`:
`Sum.inl ()` gives `(uppNext - x) / Δ` and `Sum.inr j` gives `(-a j / b j) * x - c j / b j`. -/
def copp2UppAffineVal {ι : Type*} (a b c : ι → ℝ) (uppNext Δ : ℝ)
    (i : Unit ⊕ { j : ι // 0 < b j }) (x : ℝ) : ℝ :=
  match i with
  | Sum.inl () => (-1 / Δ) * x + uppNext / Δ
  | Sum.inr j => (-a j.1 / b j.1) * x + (-c j.1 / b j.1)

theorem copp2UppAffineVal_def {ι : Type*} (a b c : ι → ℝ) (uppNext Δ : ℝ)
    (i : Unit ⊕ { j : ι // 0 < b j }) :
    copp2UppAffineVal a b c uppNext Δ i = fun x ↦
      match i with
      | Sum.inl () => (-1 / Δ) * x + uppNext / Δ
      | Sum.inr j => (-a j.1 / b j.1) * x + (-c j.1 / b j.1) := by
  ext x; cases i <;> rfl

/-- Slope `α_i` of `copp2UppAffineVal`. -/
def copp2UppAffineSlope {ι : Type*} (a b : ι → ℝ) (Δ : ℝ)
    (i : Unit ⊕ { j : ι // 0 < b j }) : ℝ :=
  match i with
  | Sum.inl () => -1 / Δ
  | Sum.inr j => -a j.1 / b j.1

theorem copp2UppAffineSlope_def {ι : Type*} (a b : ι → ℝ) (Δ : ℝ)
    (i : Unit ⊕ { j : ι // 0 < b j }) :
    copp2UppAffineSlope a b Δ i =
      match i with
      | Sum.inl () => -1 / Δ
      | Sum.inr j => -a j.1 / b j.1 := by rfl

private lemma copp2_mem_admissibleControlSet_affine_iff {N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram 1 N ιf ιh} (hcopp : IsCOPP P)
    (k : Fin N) [Finite (ιh k)] (Δk : ℝ) (hΔ : 0 < Δk)
    (hdynMat : P.dynMat k = chainIntegratorCLM 1 Δk)
    (hdynVec : P.dynVec k = chainIntegratorVec 1 Δk)
    (a b c : ιh k → ℝ)
    (hmix : ∀ x u j, P.mixCon k x u j = a j * x.ofLp 0 + b j * u + c j)
    {x : EuclideanSpace ℝ (Fin 1)} (hx0_feas : ∀ j, b j = 0 → a j * x.ofLp 0 + c j ≤ 0)
    (u : ℝ) :
    let _ : Fintype { j : ιh k // b j < 0 } := Fintype.ofFinite _
    let _ : Fintype { j : ιh k // 0 < b j } := Fintype.ofFinite _
    u ∈ P.admissibleControlSet k x ↔
      (Finset.univ.sup' Finset.univ_nonempty
        (fun i : Unit ⊕ { j : ιh k // b j < 0 } ↦
          copp2LowAffineVal a b c (copp2BackwardLow P k.succ) Δk i (x.ofLp 0)) ≤ u) ∧
      (u ≤ Finset.univ.inf' Finset.univ_nonempty
        (fun i : Unit ⊕ { j : ιh k // 0 < b j } ↦
          copp2UppAffineVal a b c (copp2BackwardUpp P k.succ) Δk i (x.ofLp 0))) := by
  let _ : Fintype { j : ιh k // b j < 0 } := Fintype.ofFinite _
  let _ : Fintype { j : ιh k // 0 < b j } := Fintype.ofFinite _
  have hnext := (copp2_mem_backwardReachableSet_iff_Icc hcopp k.succ).2.2
    (P.dynMat k x + u • P.dynVec k)
  have hupd : (P.dynMat k x + u • P.dynVec k).ofLp 0 = x.ofLp 0 + u * Δk := by
    rw [hdynMat, hdynVec, chainIntegrator_opp2_update]
  rw [P.mem_admissibleControlSet_iff, hnext, hupd]
  simp only [Set.mem_Icc, Finset.sup'_le_iff, Finset.le_inf'_iff, Finset.mem_univ,
    forall_true_left, Sum.forall, Subtype.forall]
  have hlow_step : copp2LowAffineVal a b c (copp2BackwardLow P k.succ) Δk (Sum.inl ()) (x.ofLp 0) ≤
      u ↔ copp2BackwardLow P k.succ ≤ x.ofLp 0 + u * Δk := by
    rw [copp2LowAffineVal_def]; dsimp only
    rw [show (-1 / Δk) * x.ofLp 0 + copp2BackwardLow P k.succ / Δk =
        (copp2BackwardLow P k.succ - x.ofLp 0) / Δk by ring, div_le_iff₀ hΔ]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hupp_step : u ≤
      copp2UppAffineVal a b c (copp2BackwardUpp P k.succ) Δk (Sum.inl ()) (x.ofLp 0) ↔
      x.ofLp 0 + u * Δk ≤ copp2BackwardUpp P k.succ := by
    rw [copp2UppAffineVal_def]; dsimp only
    rw [show (-1 / Δk) * x.ofLp 0 + copp2BackwardUpp P k.succ / Δk =
        (copp2BackwardUpp P k.succ - x.ofLp 0) / Δk by ring, le_div_iff₀ hΔ]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hlow_mix : ∀ j (hj : b j < 0),
      copp2LowAffineVal a b c (copp2BackwardLow P k.succ) Δk (Sum.inr ⟨j, hj⟩) (x.ofLp 0) ≤ u ↔
        a j * x.ofLp 0 + b j * u + c j ≤ 0 := fun j hj ↦ by
    rw [copp2LowAffineVal_def]; dsimp only
    rw [show -a j / b j * x.ofLp 0 + -c j / b j = (a j * x.ofLp 0 + c j) / (-b j) by
      field_simp [hj.ne]; ring, div_le_iff₀ (neg_pos.2 hj)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hupp_mix : ∀ j (hj : 0 < b j),
      u ≤ copp2UppAffineVal a b c (copp2BackwardUpp P k.succ) Δk (Sum.inr ⟨j, hj⟩) (x.ofLp 0) ↔
        a j * x.ofLp 0 + b j * u + c j ≤ 0 := fun j hj ↦ by
    rw [copp2UppAffineVal_def]; dsimp only
    rw [show -a j / b j * x.ofLp 0 + -c j / b j = (-(a j * x.ofLp 0 + c j)) / b j by
      field_simp [hj.ne']; ring, le_div_iff₀ hj]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  constructor
  · rintro ⟨hm, hlo, hhi⟩
    exact ⟨⟨fun _ ↦ hlow_step.2 hlo,
        fun j hj ↦ (hlow_mix j hj).2 (by simpa [hmix] using hm j)⟩,
      ⟨fun _ ↦ hupp_step.2 hhi, fun j hj ↦ (hupp_mix j hj).2 (by simpa [hmix] using hm j)⟩⟩
  · rintro ⟨⟨hlo, hlm⟩, ⟨hhi, hum⟩⟩
    refine ⟨fun j ↦ ?_, hlow_step.1 (hlo ()), hupp_step.1 (hhi ())⟩
    rw [hmix]; rcases lt_trichotomy (b j) 0 with hj | hj | hj
    · exact (hlow_mix j hj).1 (hlm j hj)
    · simpa [hj] using hx0_feas j hj
    · exact (hupp_mix j hj).1 (hum j hj)

/-- **Closed-form max/min representation of COPP2 admissible control bounds (Section 5.1.2)**:
for affine mixed constraints `h_k(x, u, j) = a_j x + b_j u + c_j` and step size `Δ_k > 0`,
on `\mathcal{B}_k`, `\underline{u}_k(x)` is the finite `sup'` of affine lower bounds and
`\overline{u}_k(x)` is the finite `inf'` of affine upper bounds. -/
theorem copp2_affine_controlBounds_eq_sup_inf {N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram 1 N ιf ιh} (hcopp : IsCOPP P)
    (k : Fin N) [Finite (ιh k)] (Δk : ℝ) (hΔ : 0 < Δk)
    (hdynMat : P.dynMat k = chainIntegratorCLM 1 Δk)
    (hdynVec : P.dynVec k = chainIntegratorVec 1 Δk)
    (a b c : ιh k → ℝ)
    (hmix : ∀ x u j, P.mixCon k x u j = a j * x.ofLp 0 + b j * u + c j)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ P.backwardReachableSet k.castSucc) :
    let _ : Fintype { j : ιh k // b j < 0 } := Fintype.ofFinite _
    let _ : Fintype { j : ιh k // 0 < b j } := Fintype.ofFinite _
    copp2ControlLow P k x = Finset.univ.sup' Finset.univ_nonempty
        (fun i : Unit ⊕ { j : ιh k // b j < 0 } ↦
          copp2LowAffineVal a b c (copp2BackwardLow P k.succ) Δk i (x.ofLp 0)) ∧
      copp2ControlUpp P k x = Finset.univ.inf' Finset.univ_nonempty
        (fun i : Unit ⊕ { j : ιh k // 0 < b j } ↦
          copp2UppAffineVal a b c (copp2BackwardUpp P k.succ) Δk i (x.ofLp 0)) := by
  let _ : Fintype { j : ιh k // b j < 0 } := Fintype.ofFinite _
  let _ : Fintype { j : ιh k // 0 < b j } := Fintype.ofFinite _
  rcases (P.mem_backwardReachableSet_castSucc_iff k x).1 hx with ⟨_, u₀, hu₀⟩
  have hx0_feas : ∀ j, b j = 0 → a j * x.ofLp 0 + c j ≤ 0 := fun j hbj ↦ by
    simpa [hmix, hbj] using (P.mem_admissibleControlSet_iff.1 hu₀).1 j
  have hiff := fun u ↦ copp2_mem_admissibleControlSet_affine_iff hcopp k Δk hΔ hdynMat hdynVec
    a b c hmix hx0_feas u
  set L := Finset.univ.sup' Finset.univ_nonempty (fun i : Unit ⊕ { j : ιh k // b j < 0 } ↦
    copp2LowAffineVal a b c (copp2BackwardLow P k.succ) Δk i (x.ofLp 0))
  set U := Finset.univ.inf' Finset.univ_nonempty (fun i : Unit ⊕ { j : ιh k // 0 < b j } ↦
    copp2UppAffineVal a b c (copp2BackwardUpp P k.succ) Δk i (x.ofLp 0))
  have hset : P.admissibleControlSet k x = Set.Icc L U := by ext u; exact hiff u
  have hLU : L ≤ U := let hlu := (hiff u₀).1 hu₀; hlu.1.trans hlu.2
  rw [copp2ControlLow_def, copp2ControlUpp_def, hset, csInf_Icc hLU, csSup_Icc hLU]
  exact ⟨rfl, rfl⟩

/-- Global Lipschitz bound on a finite `sup'` of 1D affine functions. -/
private lemma abs_sup'_affine_sub_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ → ℝ) (α : ι → ℝ) (hf : ∀ i t, f i t = α i * t + (f i 0)) (t₁ t₂ : ℝ) :
    |Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i t₁) -
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i t₂)| ≤
      (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |α i|)) * |t₁ - t₂| := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |α i|)
  have hstep : ∀ s₁ s₂, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i s₁) -
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i s₂) ≤ M * |s₁ - s₂| := fun s₁ s₂ ↦ by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ f i s₁)
    have h1 := Finset.le_sup' (fun i ↦ f i s₂) (Finset.mem_univ i₀)
    have hdiff : f i₀ s₁ - f i₀ s₂ = α i₀ * (s₁ - s₂) := by rw [hf i₀ s₁, hf i₀ s₂]; ring
    have hbd : α i₀ * (s₁ - s₂) ≤ M * |s₁ - s₂| := (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun i ↦ |α i|) (Finset.mem_univ i₀)) (abs_nonneg _))
    linarith
  rw [abs_le]
  exact ⟨by have h := hstep t₂ t₁; rw [abs_sub_comm] at h; linarith, hstep t₁ t₂⟩

/-- Global Lipschitz bound on a finite `inf'` of 1D affine functions. -/
private lemma abs_inf'_affine_sub_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ → ℝ) (α : ι → ℝ) (hf : ∀ i t, f i t = α i * t + (f i 0)) (t₁ t₂ : ℝ) :
    |Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f i t₁) -
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f i t₂)| ≤
      (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |α i|)) * |t₁ - t₂| := by
  have hneg : ∀ s, Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f i s) =
      -Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -f i s) := fun s ↦ le_antisymm
    (by rw [le_neg, Finset.sup'_le_iff]; intro i _
        exact neg_le_neg (Finset.inf'_le (fun j ↦ f j s) (Finset.mem_univ i)))
    (by rw [Finset.le_inf'_iff]; intro i _; rw [neg_le]
        exact Finset.le_sup' (fun j ↦ -f j s) (Finset.mem_univ i))
  rw [hneg t₁, hneg t₂, show -Finset.univ.sup' _ _ - -Finset.univ.sup' _ _ =
      -(Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -f i t₁) -
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -f i t₂)) by ring, abs_neg]
  simpa only [abs_neg] using abs_sup'_affine_sub_le (fun i t ↦ -f i t) (fun i ↦ -α i)
    (fun i t ↦ by rw [hf i t]; ring) t₁ t₂

/-- Convexity of finite `sup'` of affine functions on `ℝ`. -/
private lemma convexOn_sup'_affine_real {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ → ℝ) (α : ι → ℝ) (hf : ∀ i t, f i t = α i * t + f i 0) (S : Set ℝ)
    (hS : Convex ℝ S) :
    ConvexOn ℝ S (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i t)) := by
  refine ⟨hS, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.sup'_le_iff]
  intro i _
  have hi_aff : f i (a * x + b * y) = a * f i x + b * f i y := by
    rw [hf i (a * x + b * y), hf i x, hf i y]
    calc α i * (a * x + b * y) + f i 0
        = α i * (a * x + b * y) + (a + b) * f i 0 := by rw [hab, one_mul]
      _ = a * (α i * x + f i 0) + b * (α i * y + f i 0) := by ring
  rw [hi_aff]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ f j x) (Finset.mem_univ i)) ha)
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ f j y) (Finset.mem_univ i)) hb)

/-- Concavity of finite `inf'` (convexity of `-inf'`) of affine functions on `ℝ`. -/
private lemma convexOn_neg_inf'_affine_real {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ → ℝ) (α : ι → ℝ) (hf : ∀ i t, f i t = α i * t + f i 0) (S : Set ℝ)
    (hS : Convex ℝ S) :
    ConvexOn ℝ S (fun t ↦ -Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f i t)) := by
  have hEq : (fun t ↦ -Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f i t)) =
      fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -f i t) := by
    ext t; apply le_antisymm
    · rw [neg_le, Finset.le_inf'_iff]; intro i _
      exact neg_le.1 (Finset.le_sup' (fun j ↦ -f j t) (Finset.mem_univ i))
    · rw [Finset.sup'_le_iff]; intro i _
      exact neg_le_neg (Finset.inf'_le (fun j ↦ f j t) (Finset.mem_univ i))
  rw [hEq]
  exact convexOn_sup'_affine_real (fun i t ↦ -f i t) (fun i ↦ -α i)
    (fun i t ↦ by rw [hf i t]; ring) S hS

/-- **Convexity and global Lipschitz regularity of COPP2 affine control bounds (Section 5.1.2)**:
for any COPP2 (`d = 1`) program with chain-of-integrator dynamics (`Δ_k > 0`) and finitely many
affine mixed constraints at each stage, `HasLipschitzControlBounds P` holds automatically. -/
theorem copp2_hasLipschitzControlBounds_of_affine {N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} [∀ k, Finite (ιh k)] {P : OppProgram 1 N ιf ιh}
    {Δ : Fin N → ℝ} (hcopp : IsCOPP P) (hΔ : ∀ k, 0 < Δ k)
    (hdynMat : ∀ k, P.dynMat k = chainIntegratorCLM 1 (Δ k))
    (hdynVec : ∀ k, P.dynVec k = chainIntegratorVec 1 (Δ k))
    (haff : ∀ k : Fin N, ∃ a b c : ιh k → ℝ,
      ∀ x u j, P.mixCon k x u j = a j * x.ofLp 0 + b j * u + c j) :
    HasLipschitzControlBounds P := by
  rw [hasLipschitzControlBounds_iff]
  intro k
  rcases haff k with ⟨a, b, c, hmix⟩
  let _ : Fintype { j : ιh k // b j < 0 } := Fintype.ofFinite _
  let _ : Fintype { j : ιh k // 0 < b j } := Fintype.ofFinite _
  let fLow := copp2LowAffineVal a b c (copp2BackwardLow P k.succ) (Δ k)
  let fUpp := copp2UppAffineVal a b c (copp2BackwardUpp P k.succ) (Δ k)
  let uLow : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ fLow i (x.ofLp 0))
  let uUpp : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ fUpp i (x.ofLp 0))
  have hfLow_aff : ∀ i t, fLow i t = copp2LowAffineSlope a b (Δ k) i * t + fLow i 0 := fun i t ↦ by
    cases i <;> simp [fLow, copp2LowAffineVal_def, copp2LowAffineSlope_def]
  have hfUpp_aff : ∀ i t, fUpp i t = copp2UppAffineSlope a b (Δ k) i * t + fUpp i 0 := fun i t ↦ by
    cases i <;> simp [fUpp, copp2UppAffineVal_def, copp2UppAffineSlope_def]
  have hIcc : ∀ x ∈ P.backwardReachableSet k.castSucc,
      P.admissibleControlSet k x = Set.Icc (uLow x) (uUpp x) := fun x hx ↦ by
    have hbounds := copp2_affine_controlBounds_eq_sup_inf hcopp k (Δ k) (hΔ k)
      (hdynMat k) (hdynVec k) a b c hmix hx
    rw [(copp2_admissibleControlSet_eq_Icc hcopp hx).2, hbounds.1, hbounds.2]
  have hconvLow : ConvexOn ℝ (P.backwardReachableSet k.castSucc) uLow :=
    ((convexOn_sup'_affine_real fLow (copp2LowAffineSlope a b (Δ k)) hfLow_aff Set.univ
      convex_univ).comp_linearMap euclid1CoordCLM.toLinearMap).subset (Set.subset_univ _)
      (convex_backwardReachableSet hcopp k.castSucc)
  have hconvUpp : ConvexOn ℝ (P.backwardReachableSet k.castSucc) (fun x ↦ -uUpp x) :=
    ((convexOn_neg_inf'_affine_real fUpp (copp2UppAffineSlope a b (Δ k)) hfUpp_aff Set.univ
      convex_univ).comp_linearMap euclid1CoordCLM.toLinearMap).subset (Set.subset_univ _)
      (convex_backwardReachableSet hcopp k.castSucc)
  let mLow := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |copp2LowAffineSlope a b (Δ k) i|)
  let mUpp := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |copp2UppAffineSlope a b (Δ k) i|)
  let C₀ := max mLow mUpp + 1
  have hmLow_nn : 0 ≤ mLow := le_trans (abs_nonneg (copp2LowAffineSlope a b (Δ k) (Sum.inl ())))
    (Finset.le_sup' (fun i ↦ |copp2LowAffineSlope a b (Δ k) i|) (Finset.mem_univ (Sum.inl ())))
  have hC₀_pos : 0 < C₀ := by linarith [le_max_left mLow mUpp]
  refine ⟨uLow, uUpp, hIcc, hconvLow, hconvUpp, fun x _ ↦ ⟨1, one_pos, C₀, hC₀_pos,
      fun y₁ _ y₂ _ ↦ ?_⟩⟩
  have hdist : |y₁.ofLp 0 - y₂.ofLp 0| ≤ ‖y₁ - y₂‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y₁ - y₂) 0
  have h1 := (abs_sup'_affine_sub_le fLow (copp2LowAffineSlope a b (Δ k)) hfLow_aff
    (y₁.ofLp 0) (y₂.ofLp 0)).trans (mul_le_mul_of_nonneg_right
      ((le_max_left mLow mUpp).trans (by linarith : max mLow mUpp ≤ C₀)) (abs_nonneg _))
  have h2 := (abs_inf'_affine_sub_le fUpp (copp2UppAffineSlope a b (Δ k)) hfUpp_aff
    (y₁.ofLp 0) (y₂.ofLp 0)).trans (mul_le_mul_of_nonneg_right
      ((le_max_right mLow mUpp).trans (by linarith : max mLow mUpp ≤ C₀)) (abs_nonneg _))
  exact ⟨h1.trans (mul_le_mul_of_nonneg_left hdist hC₀_pos.le),
    h2.trans (mul_le_mul_of_nonneg_left hdist hC₀_pos.le)⟩

private lemma eventuallyEq_affine_sup'_oneSided {ι : Type*} [Fintype ι] [Nonempty ι]
    (α β : ι → ℝ) (x₀ : ℝ) (isRight : Bool) (L : ℝ)
    (hi₀_mem : ∃ i₀ ∈ Finset.univ.filter (fun i : ι ↦
      α i * x₀ + β i = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ α j * x₀ + β j)), α i₀ = L)
    (hbound : ∀ j ∈ Finset.univ.filter (fun i : ι ↦
      α i * x₀ + β i = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ α j * x₀ + β j)),
      if isRight then α j ≤ L else L ≤ α j) :
    let M₀ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ α j * x₀ + β j)
    (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ α i * t + β i)) =ᶠ[
      if isRight then 𝓝[≥] x₀ else 𝓝[≤] x₀] fun t ↦ M₀ + L * (t - x₀) := by
  intro M₀
  set act := Finset.univ.filter fun i : ι ↦ α i * x₀ + β i = M₀
  rcases hi₀_mem with ⟨i₀, hi₀, hi₀_slope⟩
  have hi₀_val : α i₀ * x₀ + β i₀ = M₀ := (Finset.mem_filter.1 hi₀).2
  have hupper : ∀ j : ι, ∀ᶠ t in (if isRight then 𝓝[≥] x₀ else 𝓝[≤] x₀),
      α j * t + β j ≤ M₀ + L * (t - x₀) := fun j ↦ by
    by_cases hj : j ∈ act
    · have hj_val : α j * x₀ + β j = M₀ := (Finset.mem_filter.1 hj).2
      have hjb := hbound j hj
      cases isRight
      · filter_upwards [self_mem_nhdsWithin (s := Set.Iic x₀)] with t (ht : t ≤ x₀)
        simp only [Bool.false_eq_true, ↓reduceIte] at hjb
        nlinarith
      · filter_upwards [self_mem_nhdsWithin (s := Set.Ici x₀)] with t (ht : x₀ ≤ t)
        simp only [↓reduceIte] at hjb
        nlinarith
    · have hj_lt : α j * x₀ + β j < M₀ := lt_of_le_of_ne
        (Finset.le_sup' (fun k ↦ α k * x₀ + β k) (Finset.mem_univ j))
        fun heq ↦ hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, heq⟩)
      have hcont : ContinuousAt (fun t : ℝ ↦ (M₀ + L * (t - x₀)) - (α j * t + β j)) x₀ := by
        fun_prop
      have hpos₀ : (0 : ℝ) < (M₀ + L * (x₀ - x₀)) - (α j * x₀ + β j) := by linarith
      have hnhds : ∀ᶠ t in 𝓝 x₀, 0 < (M₀ + L * (t - x₀)) - (α j * t + β j) :=
        hcont.eventually (Ioi_mem_nhds hpos₀)
      cases isRight
      · exact (hnhds.filter_mono nhdsWithin_le_nhds).mono fun t ht ↦ by linarith
      · exact (hnhds.filter_mono nhdsWithin_le_nhds).mono fun t ht ↦ by linarith
  filter_upwards [Filter.eventually_all.2 hupper] with t ht_up
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun j _ ↦ ht_up j
  · have hlower : M₀ + L * (t - x₀) = α i₀ * t + β i₀ := by rw [← hi₀_slope]; linarith [hi₀_val]
    exact hlower ▸ Finset.le_sup' (fun i ↦ α i * t + β i) (Finset.mem_univ i₀)

/-- **Active-constraint right and left derivatives for finite max of 1D affine functions**:
for any finite nonempty family `f i t = α i * t + β i`, `M t = Finset.univ.sup' _ (fun i ↦ f i t)`
has right derivative `act.sup' hact α` (`Set.Ici x₀`, `TauCeti.rightDirDeriv`) and left
derivative `act.inf' hact α` (`Set.Iic x₀`, `TauCeti.leftDirDeriv`). -/
theorem hasDerivWithinAt_affine_sup'_Ioi {ι : Type*} [Fintype ι] [Nonempty ι]
    (α β : ι → ℝ) (x₀ : ℝ)
    (hact : (Finset.univ.filter fun i : ι ↦
      α i * x₀ + β i = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ α j * x₀ + β j)).Nonempty) :
    let act := Finset.univ.filter fun i : ι ↦
      α i * x₀ + β i = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ α j * x₀ + β j)
    HasDerivWithinAt (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ α i * t + β i))
      (act.sup' hact α) (Set.Ici x₀) x₀ ∧
    HasDerivWithinAt (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ α i * t + β i))
      (act.inf' hact α) (Set.Iic x₀) x₀ ∧
    TauCeti.rightDirDeriv
      (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ α i * t + β i)) x₀ 1 =
      act.sup' hact α ∧
    TauCeti.leftDirDeriv
      (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ α i * t + β i)) x₀ 1 =
      act.inf' hact α := by
  intro act
  set M : ℝ → ℝ := fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ α i * t + β i)
  obtain ⟨iR, hiR, hiR_eq⟩ := Finset.exists_mem_eq_sup' hact α
  obtain ⟨iL, hiL, hiL_eq⟩ := Finset.exists_mem_eq_inf' hact α
  have hevR : M =ᶠ[𝓝[≥] x₀] fun t ↦ M x₀ + act.sup' hact α * (t - x₀) :=
    eventuallyEq_affine_sup'_oneSided α β x₀ true (act.sup' hact α) ⟨iR, hiR, hiR_eq.symm⟩
      fun j hj ↦ Finset.le_sup' α hj
  have hevL : M =ᶠ[𝓝[≤] x₀] fun t ↦ M x₀ + act.inf' hact α * (t - x₀) :=
    eventuallyEq_affine_sup'_oneSided α β x₀ false (act.inf' hact α) ⟨iL, hiL, hiL_eq.symm⟩
      fun j hj ↦ Finset.inf'_le α hj
  have hline : ∀ L : ℝ, HasDerivAt (fun t : ℝ ↦ M x₀ + L * (t - x₀)) L x₀ := fun L ↦
    ((((hasDerivAt_id x₀).sub_const x₀).const_mul L).const_add (M x₀)).congr_deriv (mul_one L)
  have hIci : HasDerivWithinAt M (act.sup' hact α) (Set.Ici x₀) x₀ :=
    (hline (act.sup' hact α)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem hevR Set.self_mem_Ici
  have hIic : HasDerivWithinAt M (act.inf' hact α) (Set.Iic x₀) x₀ :=
    (hline (act.inf' hact α)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem hevL Set.self_mem_Iic
  have hconv : ConvexOn ℝ Set.univ M :=
    convexOn_sup'_affine_real (fun i t ↦ α i * t + β i) α (fun i t ↦ by ring) Set.univ convex_univ
  have htendR : Tendsto (fun τ : ℝ ↦ (M (x₀ + τ • 1) - M x₀) / τ) (𝓝[>] 0)
      (𝓝 (act.sup' hact α)) := by
    have hcontR : Continuous (fun τ : ℝ ↦ x₀ + τ * 1) := by fun_prop
    have ht0R : Tendsto (fun τ : ℝ ↦ x₀ + τ * 1) (𝓝 (0 : ℝ)) (𝓝 x₀) := by
      simpa using hcontR.tendsto 0
    have hshift : Tendsto (fun τ : ℝ ↦ x₀ + τ * 1) (𝓝[>] (0 : ℝ)) (𝓝[Set.Ioi x₀ \ {x₀}] x₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨ht0R.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with τ (hτ : 0 < τ)
      exact ⟨by change x₀ < x₀ + τ * 1; linarith, by simp only [mem_singleton_iff]; linarith⟩
    refine ((hasDerivWithinAt_iff_tendsto_slope.1 hIci.Ioi_of_Ici).comp hshift).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with τ _
    simp [slope_def_field, smul_eq_mul]
  have htendL : Tendsto (fun τ : ℝ ↦ (M x₀ - M (x₀ - τ • 1)) / τ) (𝓝[>] 0)
      (𝓝 (act.inf' hact α)) := by
    have hcontL : Continuous (fun τ : ℝ ↦ x₀ - τ * 1) := by fun_prop
    have ht0L : Tendsto (fun τ : ℝ ↦ x₀ - τ * 1) (𝓝 (0 : ℝ)) (𝓝 x₀) := by
      simpa using hcontL.tendsto 0
    have hshift : Tendsto (fun τ : ℝ ↦ x₀ - τ * 1) (𝓝[>] (0 : ℝ)) (𝓝[Set.Iio x₀ \ {x₀}] x₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨ht0L.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with τ (hτ : 0 < τ)
      exact ⟨by change x₀ - τ * 1 < x₀; linarith, by simp only [mem_singleton_iff]; linarith⟩
    refine ((hasDerivWithinAt_iff_tendsto_slope.1 hIic.Iio_of_Iic).comp hshift).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with τ _
    simp only [Function.comp_def, slope_def_field, smul_eq_mul, mul_one, sub_sub_cancel_left]; ring
  exact ⟨hIci, hIic,
    (TauCeti.rightDirDerivOn_univ M x₀ 1).symm.trans (tendsto_nhds_unique
      (TauCeti.tendsto_rightDirDerivOn hconv (mem_univ x₀) ⟨1, zero_lt_one, mem_univ _, mem_univ _⟩)
      htendR),
    (TauCeti.leftDirDerivOn_univ M x₀ 1).symm.trans (tendsto_nhds_unique
      (TauCeti.tendsto_leftDirDerivOn hconv (mem_univ x₀) ⟨1, zero_lt_one, mem_univ _, mem_univ _⟩)
      htendL)⟩

/-- **Active-constraint right and left derivatives for finite min of 1D affine functions**:
for any finite nonempty family `f i t = α i * t + β i`, `m t = Finset.univ.inf' _ (fun i ↦ f i t)`
has right derivative `act.inf' hact α` (`Set.Ici x₀`) and left derivative `act.sup' hact α`
(`Set.Iic x₀`). -/
theorem hasDerivWithinAt_affine_inf'_Ioi {ι : Type*} [Fintype ι] [Nonempty ι]
    (α β : ι → ℝ) (x₀ : ℝ)
    (hact : (Finset.univ.filter fun i : ι ↦
      α i * x₀ + β i = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ α j * x₀ + β j)).Nonempty) :
    let act := Finset.univ.filter fun i : ι ↦
      α i * x₀ + β i = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ α j * x₀ + β j)
    HasDerivWithinAt (fun t ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ α i * t + β i))
      (act.inf' hact α) (Set.Ici x₀) x₀ ∧
    HasDerivWithinAt (fun t ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ α i * t + β i))
      (act.sup' hact α) (Set.Iic x₀) x₀ := by
  intro act
  have hneg_inf : ∀ t, Finset.univ.inf' Finset.univ_nonempty (fun i ↦ α i * t + β i) =
      -Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (-α i) * t + (-β i)) := fun t ↦ le_antisymm
    (by rw [le_neg, Finset.sup'_le_iff]; intro i _
        have := Finset.inf'_le (fun j ↦ α j * t + β j) (Finset.mem_univ i); linarith)
    (by rw [Finset.le_inf'_iff]; intro i _; rw [neg_le]
        have := Finset.le_sup' (fun j ↦ (-α j) * t + (-β j)) (Finset.mem_univ i); linarith)
  have hact_eq : (Finset.univ.filter fun i : ι ↦ (-α i) * x₀ + (-β i) =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (-α j) * x₀ + (-β j))) = act := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, act]
    have h0 := hneg_inf x₀; constructor <;> intro h <;> linarith
  have hact' : (Finset.univ.filter fun i : ι ↦ (-α i) * x₀ + (-β i) =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (-α j) * x₀ + (-β j))).Nonempty :=
    hact_eq.symm ▸ hact
  rcases hasDerivWithinAt_affine_sup'_Ioi (-α) (-β) x₀ hact' with ⟨hsupR, hsupL, _, _⟩
  set act' := Finset.univ.filter fun i : ι ↦ (-α i) * x₀ + (-β i) =
    Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (-α j) * x₀ + (-β j))
  have hR_val : -(act'.sup' hact' (-α)) = act.inf' hact α := le_antisymm
    (Finset.le_inf' hact α fun i hi ↦ by rw [neg_le]; exact Finset.le_sup' (-α) (hact_eq ▸ hi))
    (by rw [le_neg]; exact Finset.sup'_le hact' (-α) fun i hi ↦
      neg_le_neg (Finset.inf'_le α (hact_eq ▸ hi)))
  have hL_val : -(act'.inf' hact' (-α)) = act.sup' hact α := le_antisymm
    (by rw [neg_le]; exact Finset.le_inf' hact' (-α) fun i hi ↦
      neg_le_neg (Finset.le_sup' α (hact_eq ▸ hi)))
    (Finset.sup'_le hact α fun i hi ↦ by rw [le_neg]; exact Finset.inf'_le (-α) (hact_eq ▸ hi))
  rw [show (fun t ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ α i * t + β i)) =
    fun t ↦ -Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (-α i) * t + (-β i)) from
    funext hneg_inf]
  exact ⟨hR_val ▸ hsupR.neg, hL_val ▸ hsupL.neg⟩

/-- **Section 5.1.2 active-constraint directional derivative for `\underline{u}_k`**: on a
right neighborhood inside the 1D backward reachable interval, the right derivative of
`t ↦ copp2ControlLow P k (opp2State t)` at `x₀` is the maximum of active lower-bound slopes
`copp2LowAffineSlope`. -/
theorem copp2_controlLow_hasDerivWithinAt_Ioi {N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} [∀ k, Finite (ιh k)] {P : OppProgram 1 N ιf ιh}
    (hcopp : IsCOPP P) (k : Fin N) (Δk : ℝ) (hΔ : 0 < Δk)
    (hdynMat : P.dynMat k = chainIntegratorCLM 1 Δk)
    (hdynVec : P.dynVec k = chainIntegratorVec 1 Δk)
    (a b c : ιh k → ℝ)
    (hmix : ∀ x u j, P.mixCon k x u j = a j * x.ofLp 0 + b j * u + c j)
    {x₀ : ℝ} (hreach_right : ∀ᶠ t in 𝓝[≥] x₀, opp2State t ∈ P.backwardReachableSet k.castSucc) :
    let _ : Fintype { j : ιh k // b j < 0 } := Fintype.ofFinite _
    let act := Finset.univ.filter fun i : Unit ⊕ { j : ιh k // b j < 0 } ↦
      copp2LowAffineVal a b c (copp2BackwardLow P k.succ) Δk i x₀ =
        Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ copp2LowAffineVal a b c (copp2BackwardLow P k.succ) Δk j x₀)
    ∃ hact : act.Nonempty,
      HasDerivWithinAt (fun t ↦ copp2ControlLow P k (opp2State t))
        (act.sup' hact (copp2LowAffineSlope a b Δk)) (Set.Ici x₀) x₀ ∧
      derivWithin (fun t ↦ copp2ControlLow P k (opp2State t)) (Set.Ioi x₀) x₀ =
        act.sup' hact (copp2LowAffineSlope a b Δk) := by
  let _ : Fintype { j : ιh k // b j < 0 } := Fintype.ofFinite _
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Unit ⊕ { j : ιh k // b j < 0 } ↦
      copp2LowAffineVal a b c (copp2BackwardLow P k.succ) Δk i x₀)
  let β : (Unit ⊕ { j : ιh k // b j < 0 }) → ℝ :=
    Sum.elim (fun _ ↦ copp2BackwardLow P k.succ / Δk) fun j ↦ -c j.1 / b j.1
  have hval_eq : ∀ i t, copp2LowAffineVal a b c (copp2BackwardLow P k.succ) Δk i t =
      copp2LowAffineSlope a b Δk i * t + β i := fun i t ↦ by cases i <;> rfl
  have hact_eq : (Finset.univ.filter fun i : Unit ⊕ { j : ιh k // b j < 0 } ↦
      copp2LowAffineVal a b c (copp2BackwardLow P k.succ) Δk i x₀ =
        Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ copp2LowAffineVal a b c (copp2BackwardLow P k.succ) Δk j x₀)) =
      Finset.univ.filter fun i : Unit ⊕ { j : ιh k // b j < 0 } ↦
        copp2LowAffineSlope a b Δk i * x₀ + β i = Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ copp2LowAffineSlope a b Δk j * x₀ + β j) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval_eq]
  have hact0 : (Finset.univ.filter fun i : Unit ⊕ { j : ιh k // b j < 0 } ↦
      copp2LowAffineVal a b c (copp2BackwardLow P k.succ) Δk i x₀ =
        Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ copp2LowAffineVal a b c (copp2BackwardLow P k.succ) Δk j x₀)).Nonempty :=
    ⟨i₀, Finset.mem_filter.2 ⟨hi₀, hi₀_eq.symm⟩⟩
  have hderiv :=
    hasDerivWithinAt_affine_sup'_Ioi (copp2LowAffineSlope a b Δk) β x₀ (hact_eq ▸ hact0)
  have hev : (fun t ↦ copp2ControlLow P k (opp2State t)) =ᶠ[𝓝[≥] x₀]
      (fun t ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun i : Unit ⊕ { j : ιh k // b j < 0 } ↦
          copp2LowAffineSlope a b Δk i * t + β i)) := by
    filter_upwards [hreach_right] with t ht
    simpa only [opp2State_apply, hval_eq] using
      (copp2_affine_controlBounds_eq_sup_inf hcopp k Δk hΔ hdynMat hdynVec a b c hmix ht).1
  have h1 : HasDerivWithinAt (fun t ↦ copp2ControlLow P k (opp2State t))
      (Finset.sup' _ hact0 (copp2LowAffineSlope a b Δk)) (Set.Ici x₀) x₀ := by
    simpa only [hact_eq] using (hderiv.1).congr_of_eventuallyEq_of_mem hev Set.self_mem_Ici
  exact ⟨hact0, h1, (h1.Ioi_of_Ici).derivWithin (uniqueDiffWithinAt_Ioi x₀)⟩

/-- **Section 5.1.2 active-constraint directional derivative for `\overline{u}_k`**: on a
right neighborhood inside the 1D backward reachable interval, the right derivative of
`t ↦ copp2ControlUpp P k (opp2State t)` at `x₀` is the minimum of active upper-bound slopes
`copp2UppAffineSlope`. -/
theorem copp2_controlUpp_hasDerivWithinAt_Ioi {N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} [∀ k, Finite (ιh k)] {P : OppProgram 1 N ιf ιh}
    (hcopp : IsCOPP P) (k : Fin N) (Δk : ℝ) (hΔ : 0 < Δk)
    (hdynMat : P.dynMat k = chainIntegratorCLM 1 Δk)
    (hdynVec : P.dynVec k = chainIntegratorVec 1 Δk)
    (a b c : ιh k → ℝ)
    (hmix : ∀ x u j, P.mixCon k x u j = a j * x.ofLp 0 + b j * u + c j)
    {x₀ : ℝ} (hreach_right : ∀ᶠ t in 𝓝[≥] x₀, opp2State t ∈ P.backwardReachableSet k.castSucc) :
    let _ : Fintype { j : ιh k // 0 < b j } := Fintype.ofFinite _
    let act := Finset.univ.filter fun i : Unit ⊕ { j : ιh k // 0 < b j } ↦
      copp2UppAffineVal a b c (copp2BackwardUpp P k.succ) Δk i x₀ =
        Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦ copp2UppAffineVal a b c (copp2BackwardUpp P k.succ) Δk j x₀)
    ∃ hact : act.Nonempty,
      HasDerivWithinAt (fun t ↦ copp2ControlUpp P k (opp2State t))
        (act.inf' hact (copp2UppAffineSlope a b Δk)) (Set.Ici x₀) x₀ ∧
      derivWithin (fun t ↦ copp2ControlUpp P k (opp2State t)) (Set.Ioi x₀) x₀ =
        act.inf' hact (copp2UppAffineSlope a b Δk) := by
  let _ : Fintype { j : ιh k // 0 < b j } := Fintype.ofFinite _
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Unit ⊕ { j : ιh k // 0 < b j } ↦
      copp2UppAffineVal a b c (copp2BackwardUpp P k.succ) Δk i x₀)
  let β : (Unit ⊕ { j : ιh k // 0 < b j }) → ℝ :=
    Sum.elim (fun _ ↦ copp2BackwardUpp P k.succ / Δk) fun j ↦ -c j.1 / b j.1
  have hval_eq : ∀ i t, copp2UppAffineVal a b c (copp2BackwardUpp P k.succ) Δk i t =
      copp2UppAffineSlope a b Δk i * t + β i := fun i t ↦ by cases i <;> rfl
  have hact_eq : (Finset.univ.filter fun i : Unit ⊕ { j : ιh k // 0 < b j } ↦
      copp2UppAffineVal a b c (copp2BackwardUpp P k.succ) Δk i x₀ =
        Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦ copp2UppAffineVal a b c (copp2BackwardUpp P k.succ) Δk j x₀)) =
      Finset.univ.filter fun i : Unit ⊕ { j : ιh k // 0 < b j } ↦
        copp2UppAffineSlope a b Δk i * x₀ + β i = Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦ copp2UppAffineSlope a b Δk j * x₀ + β j) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval_eq]
  have hact0 : (Finset.univ.filter fun i : Unit ⊕ { j : ιh k // 0 < b j } ↦
      copp2UppAffineVal a b c (copp2BackwardUpp P k.succ) Δk i x₀ =
        Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦ copp2UppAffineVal a b c (copp2BackwardUpp P k.succ) Δk j x₀)).Nonempty :=
    ⟨i₀, Finset.mem_filter.2 ⟨hi₀, hi₀_eq.symm⟩⟩
  have hderiv :=
    hasDerivWithinAt_affine_inf'_Ioi (copp2UppAffineSlope a b Δk) β x₀ (hact_eq ▸ hact0)
  have hev : (fun t ↦ copp2ControlUpp P k (opp2State t)) =ᶠ[𝓝[≥] x₀]
      (fun t ↦ Finset.univ.inf' Finset.univ_nonempty
        (fun i : Unit ⊕ { j : ιh k // 0 < b j } ↦
          copp2UppAffineSlope a b Δk i * t + β i)) := by
    filter_upwards [hreach_right] with t ht
    simpa only [opp2State_apply, hval_eq] using
      (copp2_affine_controlBounds_eq_sup_inf hcopp k Δk hΔ hdynMat hdynVec a b c hmix ht).2
  have h1 : HasDerivWithinAt (fun t ↦ copp2ControlUpp P k (opp2State t))
      (Finset.inf' _ hact0 (copp2UppAffineSlope a b Δk)) (Set.Ici x₀) x₀ := by
    simpa only [hact_eq] using (hderiv.1).congr_of_eventuallyEq_of_mem hev Set.self_mem_Ici
  exact ⟨hact0, h1, (h1.Ioi_of_Ici).derivWithin (uniqueDiffWithinAt_Ioi x₀)⟩

/-- **Section 5.1.2 active-constraint left derivative for `\underline{u}_k`**: on a left
neighborhood inside the 1D backward reachable interval, the left derivative of
`t ↦ copp2ControlLow P k (opp2State t)` at `x₀` is the minimum of active lower-bound slopes
`copp2LowAffineSlope`. -/
theorem copp2_controlLow_hasDerivWithinAt_Iio {N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} [∀ k, Finite (ιh k)] {P : OppProgram 1 N ιf ιh}
    (hcopp : IsCOPP P) (k : Fin N) (Δk : ℝ) (hΔ : 0 < Δk)
    (hdynMat : P.dynMat k = chainIntegratorCLM 1 Δk)
    (hdynVec : P.dynVec k = chainIntegratorVec 1 Δk)
    (a b c : ιh k → ℝ)
    (hmix : ∀ x u j, P.mixCon k x u j = a j * x.ofLp 0 + b j * u + c j)
    {x₀ : ℝ} (hreach_left : ∀ᶠ t in 𝓝[≤] x₀, opp2State t ∈ P.backwardReachableSet k.castSucc) :
    let _ : Fintype { j : ιh k // b j < 0 } := Fintype.ofFinite _
    let act := Finset.univ.filter fun i : Unit ⊕ { j : ιh k // b j < 0 } ↦
      copp2LowAffineVal a b c (copp2BackwardLow P k.succ) Δk i x₀ =
        Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ copp2LowAffineVal a b c (copp2BackwardLow P k.succ) Δk j x₀)
    ∃ hact : act.Nonempty,
      HasDerivWithinAt (fun t ↦ copp2ControlLow P k (opp2State t))
        (act.inf' hact (copp2LowAffineSlope a b Δk)) (Set.Iic x₀) x₀ ∧
      derivWithin (fun t ↦ copp2ControlLow P k (opp2State t)) (Set.Iio x₀) x₀ =
        act.inf' hact (copp2LowAffineSlope a b Δk) := by
  let _ : Fintype { j : ιh k // b j < 0 } := Fintype.ofFinite _
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Unit ⊕ { j : ιh k // b j < 0 } ↦
      copp2LowAffineVal a b c (copp2BackwardLow P k.succ) Δk i x₀)
  let β : (Unit ⊕ { j : ιh k // b j < 0 }) → ℝ :=
    Sum.elim (fun _ ↦ copp2BackwardLow P k.succ / Δk) fun j ↦ -c j.1 / b j.1
  have hval_eq : ∀ i t, copp2LowAffineVal a b c (copp2BackwardLow P k.succ) Δk i t =
      copp2LowAffineSlope a b Δk i * t + β i := fun i t ↦ by cases i <;> rfl
  have hact_eq : (Finset.univ.filter fun i : Unit ⊕ { j : ιh k // b j < 0 } ↦
      copp2LowAffineVal a b c (copp2BackwardLow P k.succ) Δk i x₀ =
        Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ copp2LowAffineVal a b c (copp2BackwardLow P k.succ) Δk j x₀)) =
      Finset.univ.filter fun i : Unit ⊕ { j : ιh k // b j < 0 } ↦
        copp2LowAffineSlope a b Δk i * x₀ + β i = Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ copp2LowAffineSlope a b Δk j * x₀ + β j) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval_eq]
  have hact0 : (Finset.univ.filter fun i : Unit ⊕ { j : ιh k // b j < 0 } ↦
      copp2LowAffineVal a b c (copp2BackwardLow P k.succ) Δk i x₀ =
        Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ copp2LowAffineVal a b c (copp2BackwardLow P k.succ) Δk j x₀)).Nonempty :=
    ⟨i₀, Finset.mem_filter.2 ⟨hi₀, hi₀_eq.symm⟩⟩
  have hderiv :=
    hasDerivWithinAt_affine_sup'_Ioi (copp2LowAffineSlope a b Δk) β x₀ (hact_eq ▸ hact0)
  have hev : (fun t ↦ copp2ControlLow P k (opp2State t)) =ᶠ[𝓝[≤] x₀]
      (fun t ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun i : Unit ⊕ { j : ιh k // b j < 0 } ↦
          copp2LowAffineSlope a b Δk i * t + β i)) := by
    filter_upwards [hreach_left] with t ht
    simpa only [opp2State_apply, hval_eq] using
      (copp2_affine_controlBounds_eq_sup_inf hcopp k Δk hΔ hdynMat hdynVec a b c hmix ht).1
  have h1 : HasDerivWithinAt (fun t ↦ copp2ControlLow P k (opp2State t))
      (Finset.inf' _ hact0 (copp2LowAffineSlope a b Δk)) (Set.Iic x₀) x₀ := by
    simpa only [hact_eq] using (hderiv.2.1).congr_of_eventuallyEq_of_mem hev Set.self_mem_Iic
  exact ⟨hact0, h1, (h1.Iio_of_Iic).derivWithin (uniqueDiffWithinAt_Iio x₀)⟩

/-- **Section 5.1.2 active-constraint left derivative for `\overline{u}_k`**: on a left
neighborhood inside the 1D backward reachable interval, the left derivative of
`t ↦ copp2ControlUpp P k (opp2State t)` at `x₀` is the maximum of active upper-bound slopes
`copp2UppAffineSlope`. -/
theorem copp2_controlUpp_hasDerivWithinAt_Iio {N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} [∀ k, Finite (ιh k)] {P : OppProgram 1 N ιf ιh}
    (hcopp : IsCOPP P) (k : Fin N) (Δk : ℝ) (hΔ : 0 < Δk)
    (hdynMat : P.dynMat k = chainIntegratorCLM 1 Δk)
    (hdynVec : P.dynVec k = chainIntegratorVec 1 Δk)
    (a b c : ιh k → ℝ)
    (hmix : ∀ x u j, P.mixCon k x u j = a j * x.ofLp 0 + b j * u + c j)
    {x₀ : ℝ} (hreach_left : ∀ᶠ t in 𝓝[≤] x₀, opp2State t ∈ P.backwardReachableSet k.castSucc) :
    let _ : Fintype { j : ιh k // 0 < b j } := Fintype.ofFinite _
    let act := Finset.univ.filter fun i : Unit ⊕ { j : ιh k // 0 < b j } ↦
      copp2UppAffineVal a b c (copp2BackwardUpp P k.succ) Δk i x₀ =
        Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦ copp2UppAffineVal a b c (copp2BackwardUpp P k.succ) Δk j x₀)
    ∃ hact : act.Nonempty,
      HasDerivWithinAt (fun t ↦ copp2ControlUpp P k (opp2State t))
        (act.sup' hact (copp2UppAffineSlope a b Δk)) (Set.Iic x₀) x₀ ∧
      derivWithin (fun t ↦ copp2ControlUpp P k (opp2State t)) (Set.Iio x₀) x₀ =
        act.sup' hact (copp2UppAffineSlope a b Δk) := by
  let _ : Fintype { j : ιh k // 0 < b j } := Fintype.ofFinite _
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Unit ⊕ { j : ιh k // 0 < b j } ↦
      copp2UppAffineVal a b c (copp2BackwardUpp P k.succ) Δk i x₀)
  let β : (Unit ⊕ { j : ιh k // 0 < b j }) → ℝ :=
    Sum.elim (fun _ ↦ copp2BackwardUpp P k.succ / Δk) fun j ↦ -c j.1 / b j.1
  have hval_eq : ∀ i t, copp2UppAffineVal a b c (copp2BackwardUpp P k.succ) Δk i t =
      copp2UppAffineSlope a b Δk i * t + β i := fun i t ↦ by cases i <;> rfl
  have hact_eq : (Finset.univ.filter fun i : Unit ⊕ { j : ιh k // 0 < b j } ↦
      copp2UppAffineVal a b c (copp2BackwardUpp P k.succ) Δk i x₀ =
        Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦ copp2UppAffineVal a b c (copp2BackwardUpp P k.succ) Δk j x₀)) =
      Finset.univ.filter fun i : Unit ⊕ { j : ιh k // 0 < b j } ↦
        copp2UppAffineSlope a b Δk i * x₀ + β i = Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦ copp2UppAffineSlope a b Δk j * x₀ + β j) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval_eq]
  have hact0 : (Finset.univ.filter fun i : Unit ⊕ { j : ιh k // 0 < b j } ↦
      copp2UppAffineVal a b c (copp2BackwardUpp P k.succ) Δk i x₀ =
        Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦ copp2UppAffineVal a b c (copp2BackwardUpp P k.succ) Δk j x₀)).Nonempty :=
    ⟨i₀, Finset.mem_filter.2 ⟨hi₀, hi₀_eq.symm⟩⟩
  have hderiv :=
    hasDerivWithinAt_affine_inf'_Ioi (copp2UppAffineSlope a b Δk) β x₀ (hact_eq ▸ hact0)
  have hev : (fun t ↦ copp2ControlUpp P k (opp2State t)) =ᶠ[𝓝[≤] x₀]
      (fun t ↦ Finset.univ.inf' Finset.univ_nonempty
        (fun i : Unit ⊕ { j : ιh k // 0 < b j } ↦
          copp2UppAffineSlope a b Δk i * t + β i)) := by
    filter_upwards [hreach_left] with t ht
    simpa only [opp2State_apply, hval_eq] using
      (copp2_affine_controlBounds_eq_sup_inf hcopp k Δk hΔ hdynMat hdynVec a b c hmix ht).2
  have h1 : HasDerivWithinAt (fun t ↦ copp2ControlUpp P k (opp2State t))
      (Finset.sup' _ hact0 (copp2UppAffineSlope a b Δk)) (Set.Iic x₀) x₀ := by
    simpa only [hact_eq] using (hderiv.2).congr_of_eventuallyEq_of_mem hev Set.self_mem_Iic
  exact ⟨hact0, h1, (h1.Iio_of_Iic).derivWithin (uniqueDiffWithinAt_Iio x₀)⟩

end Copp2ControlBounds

/-! ### 2. Section 5.2.1: COPP3 Pre-Projection & One-Step Exact Set (Eq. 25) -/

section Copp3PreProjection

/-- Three-dimensional pre-projection set `\widetilde{\mathcal{B}}_k` (Eq. 25,
`eq:reachable_set_copp3_3d_before_projection`, `document.tex:756-759`) at stage `k` given
next-stage conservative target `BNext ⊆ ℝ^2` (`\mathcal{B}_{\text{c}\,k+1}`). -/
def copp3PreProjectionSet {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram 2 N ιf ιh) (BNext : Set (EuclideanSpace ℝ (Fin 2))) (k : Fin N) :
    Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  { p | (∀ i : ιf k, P.stateCon k p.1 i ≤ 0) ∧
    (∀ j : ιh k, P.mixCon k p.1 p.2 j ≤ 0) ∧
    P.dynMat k p.1 + p.2 • P.dynVec k ∈ BNext }

theorem copp3PreProjectionSet_def {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram 2 N ιf ιh) (BNext : Set (EuclideanSpace ℝ (Fin 2))) (k : Fin N) :
    copp3PreProjectionSet P BNext k =
      { p | (∀ i : ιf k, P.stateCon k p.1 i ≤ 0) ∧
        (∀ j : ιh k, P.mixCon k p.1 p.2 j ≤ 0) ∧
        P.dynMat k p.1 + p.2 • P.dynVec k ∈ BNext } := by rfl

@[simp, grind =] theorem mem_copp3PreProjectionSet_iff {N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} (P : OppProgram 2 N ιf ιh) (BNext : Set (EuclideanSpace ℝ (Fin 2)))
    (k : Fin N) {p : EuclideanSpace ℝ (Fin 2) × ℝ} :
    p ∈ copp3PreProjectionSet P BNext k ↔
      (∀ i : ιf k, P.stateCon k p.1 i ≤ 0) ∧
        (∀ j : ιh k, P.mixCon k p.1 p.2 j ≤ 0) ∧
        P.dynMat k p.1 + p.2 • P.dynVec k ∈ BNext := by
  rw [copp3PreProjectionSet_def]; rfl

/-- Coordinate-explicit Eq. (25) membership for third-order chain-of-integrators dynamics
(`document.tex:742, 756-759`): next state is `(x₀ + Δ x₁ + 1/2 Δ^2 u, x₁ + Δ u) ∈ BNext`. -/
theorem mem_copp3PreProjectionSet_opp3_iff {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram 2 N ιf ιh) (BNext : Set (EuclideanSpace ℝ (Fin 2))) (k : Fin N) (Δk : ℝ)
    (hdynMat : P.dynMat k = chainIntegratorCLM 2 Δk)
    (hdynVec : P.dynVec k = chainIntegratorVec 2 Δk)
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} :
    p ∈ copp3PreProjectionSet P BNext k ↔
      (∀ i : ιf k, P.stateCon k p.1 i ≤ 0) ∧
        (∀ j : ιh k, P.mixCon k p.1 p.2 j ≤ 0) ∧
        WithLp.toLp 2
          ![p.1.ofLp 0 + Δk * p.1.ofLp 1 + (1 / 2 : ℝ) * Δk ^ 2 * p.2,
            p.1.ofLp 1 + Δk * p.2] ∈ BNext := by
  rw [mem_copp3PreProjectionSet_iff]
  have hnext : P.dynMat k p.1 + p.2 • P.dynVec k =
      WithLp.toLp 2
        ![p.1.ofLp 0 + Δk * p.1.ofLp 1 + (1 / 2 : ℝ) * Δk ^ 2 * p.2,
          p.1.ofLp 1 + Δk * p.2] := by
    have hupd := chainIntegrator_opp3_update Δk p.1 p.2
    ext i; fin_cases i
    · simpa [hdynMat, hdynVec] using hupd.1
    · simpa [hdynMat, hdynVec] using hupd.2
  rw [hnext]

/-- One-step exact backward reachable set `\widehat{\mathcal{B}}_{\text{e}k}` as the
projection of `\widetilde{\mathcal{B}}_k` (`copp3PreProjectionSet P BNext k`) onto the 2D
state `x_k` (`document.tex:742, 755`). -/
def copp3OneStepExactSet {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram 2 N ιf ιh) (BNext : Set (EuclideanSpace ℝ (Fin 2))) (k : Fin N) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Prod.fst '' copp3PreProjectionSet P BNext k

theorem copp3OneStepExactSet_def {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram 2 N ιf ιh) (BNext : Set (EuclideanSpace ℝ (Fin 2))) (k : Fin N) :
    copp3OneStepExactSet P BNext k = Prod.fst '' copp3PreProjectionSet P BNext k := by rfl

@[simp, grind =] theorem mem_copp3OneStepExactSet_iff {N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} (P : OppProgram 2 N ιf ιh) (BNext : Set (EuclideanSpace ℝ (Fin 2)))
    (k : Fin N) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ copp3OneStepExactSet P BNext k ↔ ∃ u : ℝ, (x, u) ∈ copp3PreProjectionSet P BNext k := by
  rw [copp3OneStepExactSet_def, Set.mem_image, Prod.exists]
  exact ⟨fun ⟨a, u, h, ha⟩ ↦ ⟨u, ha ▸ h⟩, fun ⟨u, h⟩ ↦ ⟨x, u, h, rfl⟩⟩

theorem copp3OneStepExactSet_mono {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram 2 N ιf ιh) {B₁ B₂ : Set (EuclideanSpace ℝ (Fin 2))} (hB : B₁ ⊆ B₂)
    (k : Fin N) :
    copp3OneStepExactSet P B₁ k ⊆ copp3OneStepExactSet P B₂ k := fun _ hx ↦ by
  rw [mem_copp3OneStepExactSet_iff] at hx ⊢
  rcases hx with ⟨u, hs, hm, hnext⟩
  exact ⟨u, hs, hm, hB hnext⟩

/-- When `BNext = P.backwardReachableSet k.succ`, `copp3OneStepExactSet` coincides with
`P.backwardReachableSet k.castSucc`. -/
theorem copp3OneStepExactSet_backwardReachableSet_eq {N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} (P : OppProgram 2 N ιf ιh) (k : Fin N) :
    copp3OneStepExactSet P (P.backwardReachableSet k.succ) k =
      P.backwardReachableSet k.castSucc := by
  ext x
  rw [mem_copp3OneStepExactSet_iff, P.mem_backwardReachableSet_castSucc_iff]
  constructor
  · rintro ⟨u, hs, hm, hnext⟩
    exact ⟨hs, u, P.mem_admissibleControlSet_iff.2 ⟨hm, hnext⟩⟩
  · rintro ⟨hs, u, hu⟩
    rw [P.mem_admissibleControlSet_iff] at hu
    exact ⟨u, hs, hu.1, hu.2⟩

/-- In COPP3 with convex `BNext`, `copp3PreProjectionSet P BNext k` is convex. -/
theorem convex_copp3PreProjectionSet {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram 2 N ιf ιh} (hcopp : IsCOPP P)
    {BNext : Set (EuclideanSpace ℝ (Fin 2))} (hB : Convex ℝ BNext) (k : Fin N) :
    Convex ℝ (copp3PreProjectionSet P BNext k) := by
  let dynMap : (EuclideanSpace ℝ (Fin 2) × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ P.dynMat k p.1 + p.2 • P.dynVec k
      map_add' := fun p q ↦ by simp [map_add, add_smul]; abel
      map_smul' := fun c p ↦ by simp [map_smul, smul_smul, smul_add] }
  rintro p hp q hq a b ha hb hab
  rw [mem_copp3PreProjectionSet_iff] at hp hq ⊢
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · have hcv := (hcopp.stateCon_convex k i).2 (mem_univ p.1) (mem_univ q.1) ha hb hab
    simp only [smul_eq_mul] at hcv
    change P.stateCon k (a • p.1 + b • q.1) i ≤ 0
    linarith [mul_nonpos_of_nonneg_of_nonpos ha (hp.1 i),
      mul_nonpos_of_nonneg_of_nonpos hb (hq.1 i)]
  · have hcv := (hcopp.mixCon_convex k j).2 (mem_univ p) (mem_univ q) ha hb hab
    simp only [smul_eq_mul] at hcv
    change P.mixCon k (a • p + b • q).1 (a • p + b • q).2 j ≤ 0
    linarith [mul_nonpos_of_nonneg_of_nonpos ha (hp.2.1 j),
      mul_nonpos_of_nonneg_of_nonpos hb (hq.2.1 j)]
  · change dynMap (a • p + b • q) ∈ BNext
    rw [map_add, map_smul, map_smul]
    exact hB hp.2.2 hq.2.2 ha hb hab

/-- Under `HasSmoothCompactAssumptions P` and closed `BNext`, `copp3PreProjectionSet` is
compact. -/
theorem isCompact_copp3PreProjectionSet {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram 2 N ιf ιh} (hsm : HasSmoothCompactAssumptions P)
    {BNext : Set (EuclideanSpace ℝ (Fin 2))} (hB : IsClosed BNext) (k : Fin N) :
    IsCompact (copp3PreProjectionSet P BNext k) := by
  have hdynCont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      P.dynMat k p.1 + p.2 • P.dynVec k) :=
    ((P.dynMat k).continuous.comp continuous_fst).add (continuous_snd.smul continuous_const)
  have hsub : copp3PreProjectionSet P BNext k ⊆
      { p : EuclideanSpace ℝ (Fin 2) × ℝ |
        (∀ i : ιf k, P.stateCon k p.1 i ≤ 0) ∧ (∀ j : ιh k, P.mixCon k p.1 p.2 j ≤ 0) } :=
    fun _ hp ↦ ⟨hp.1, hp.2.1⟩
  have hclosed : IsClosed (copp3PreProjectionSet P BNext k) := by
    have heq : copp3PreProjectionSet P BNext k =
        { p : EuclideanSpace ℝ (Fin 2) × ℝ |
          (∀ i : ιf k, P.stateCon k p.1 i ≤ 0) ∧ (∀ j : ιh k, P.mixCon k p.1 p.2 j ≤ 0) } ∩
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ P.dynMat k p.1 + p.2 • P.dynVec k) ⁻¹' BNext := by
      ext p; simp [mem_copp3PreProjectionSet_iff]; tauto
    rw [heq]
    exact (hsm.stageSet_compact k).isClosed.inter (hB.preimage hdynCont)
  exact (hsm.stageSet_compact k).of_isClosed_subset hclosed hsub

theorem convex_copp3OneStepExactSet {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram 2 N ιf ιh} (hcopp : IsCOPP P)
    {BNext : Set (EuclideanSpace ℝ (Fin 2))} (hB : Convex ℝ BNext) (k : Fin N) :
    Convex ℝ (copp3OneStepExactSet P BNext k) :=
  (convex_copp3PreProjectionSet hcopp hB k).linear_image (LinearMap.fst ℝ _ ℝ)

theorem isCompact_copp3OneStepExactSet {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram 2 N ιf ιh} (hsm : HasSmoothCompactAssumptions P)
    {BNext : Set (EuclideanSpace ℝ (Fin 2))} (hB : IsClosed BNext) (k : Fin N) :
    IsCompact (copp3OneStepExactSet P BNext k) :=
  (isCompact_copp3PreProjectionSet hsm hB k).image continuous_fst

/-- When stage constraints are finitely many affine functions and `BNext` is a convex polyhedron
(`TauCeti.IsConvexPolyhedron BNext`), `copp3PreProjectionSet P BNext k` is a convex polyhedron. -/
theorem isConvexPolyhedron_copp3PreProjectionSet_of_affine {N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} (P : OppProgram 2 N ιf ιh)
    {BNext : Set (EuclideanSpace ℝ (Fin 2))} (hB_poly : TauCeti.IsConvexPolyhedron BNext)
    (k : Fin N) [Finite (ιf k)] [Finite (ιh k)]
    (hstate_aff : ∀ i : ιf k, ∃ g : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ, ∀ x, P.stateCon k x i = g x)
    (hmix_aff : ∀ j : ιh k,
      ∃ g : (EuclideanSpace ℝ (Fin 2) × ℝ) →ᴬ[ℝ] ℝ, ∀ x u, P.mixCon k x u j = g (x, u)) :
    TauCeti.IsConvexPolyhedron (copp3PreProjectionSet P BNext k) := by
  choose gf hgf using hstate_aff
  choose gh hgh using hmix_aff
  let Sstate : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    { p | ∀ i : ιf k, ((gf i).comp (ContinuousLinearMap.fst ℝ _ ℝ).toContinuousAffineMap) p ≤ 0 }
  let Smix : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    { p | ∀ j : ιh k, (gh j) p ≤ 0 }
  let dynLin : (EuclideanSpace ℝ (Fin 2) × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ P.dynMat k p.1 + p.2 • P.dynVec k
      map_add' := fun p q ↦ by simp [map_add, add_smul]; abel
      map_smul' := fun c p ↦ by simp [map_smul, smul_smul, smul_add] }
  let dynAff : (EuclideanSpace ℝ (Fin 2) × ℝ) →ᴬ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    dynLin.toContinuousLinearMap.toContinuousAffineMap
  have heq : copp3PreProjectionSet P BNext k = (Sstate ∩ Smix) ∩ (dynAff ⁻¹' BNext) := by
    ext p
    simp only [mem_copp3PreProjectionSet_iff, mem_inter_iff, Set.mem_preimage, mem_ofPred_eq,
      Sstate, Smix, dynAff, dynLin, ContinuousAffineMap.comp_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, hgf, hgh]
    tauto
  rw [heq]
  exact ((TauCeti.isConvexPolyhedron_setOf_forall _).inter
    (TauCeti.isConvexPolyhedron_setOf_forall _)).inter (hB_poly.preimage dynAff)

/-- **Section 5.2.2 polytopic one-step exact set (`sub2sec:backward_set_copp3_clip`,
`document.tex:782-784`)**: for linear COPP3 constraints and polyhedral `BNext`, when
`copp3PreProjectionSet P BNext k` (`\widetilde{\mathcal{B}}_k`) is nonempty,
`copp3OneStepExactSet P BNext k` (`\widehat{\mathcal{B}}_{\text{e}k}`) is a `Convex.IsPolytope`.
-/
theorem isPolytope_copp3OneStepExactSet_of_affine {N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram 2 N ιf ιh} (hsm : HasSmoothCompactAssumptions P)
    {BNext : Set (EuclideanSpace ℝ (Fin 2))} (hB_poly : TauCeti.IsConvexPolyhedron BNext)
    (k : Fin N) [Finite (ιf k)] [Finite (ιh k)]
    (hne : (copp3PreProjectionSet P BNext k).Nonempty)
    (hstate_aff : ∀ i : ιf k, ∃ g : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ, ∀ x, P.stateCon k x i = g x)
    (hmix_aff : ∀ j : ιh k,
      ∃ g : (EuclideanSpace ℝ (Fin 2) × ℝ) →ᴬ[ℝ] ℝ, ∀ x u, P.mixCon k x u j = g (x, u)) :
    Convex.IsPolytope (copp3OneStepExactSet P BNext k) := by
  have hpoly : Convex.IsPolytope (copp3PreProjectionSet P BNext k) :=
    isPolytope_of_isCompact_isConvexPolyhedron hne
      (isCompact_copp3PreProjectionSet hsm hB_poly.isClosed k)
      (isConvexPolyhedron_copp3PreProjectionSet_of_affine P hB_poly k hstate_aff hmix_aff)
  rw [copp3OneStepExactSet_def]
  exact hpoly.image_linearMap (LinearMap.fst ℝ _ ℝ)

/-- Under the hypotheses of `isPolytope_copp3OneStepExactSet_of_affine`,
`copp3OneStepExactSet P BNext k` (`\widehat{\mathcal{B}}_{\text{e}k}`) is a nonempty compact
convex polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem isCompactPolyhedron_copp3OneStepExactSet_of_affine {N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram 2 N ιf ιh} (hsm : HasSmoothCompactAssumptions P)
    {BNext : Set (EuclideanSpace ℝ (Fin 2))} (hB_poly : TauCeti.IsConvexPolyhedron BNext)
    (k : Fin N) [Finite (ιf k)] [Finite (ιh k)]
    (hne : (copp3PreProjectionSet P BNext k).Nonempty)
    (hstate_aff : ∀ i : ιf k, ∃ g : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ, ∀ x, P.stateCon k x i = g x)
    (hmix_aff : ∀ j : ιh k,
      ∃ g : (EuclideanSpace ℝ (Fin 2) × ℝ) →ᴬ[ℝ] ℝ, ∀ x u, P.mixCon k x u j = g (x, u)) :
    (copp3OneStepExactSet P BNext k).Nonempty ∧
      IsCompact (copp3OneStepExactSet P BNext k) ∧
      TauCeti.IsConvexPolyhedron (copp3OneStepExactSet P BNext k) :=
  isPolytope_iff_nonempty_isCompact_isConvexPolyhedron.1
    ⟨hne.image Prod.fst,
      isPolytope_copp3OneStepExactSet_of_affine hsm hB_poly k hne hstate_aff hmix_aff⟩

end Copp3PreProjection

/-! ### 3. Section 5.2.1: Inner/Outer Polytopes, Tangent Bounds & Residual Triangles -/

section Copp3PolytopesAndTriangles

/-- Equation (26) projection property (`eq:reachable_set_copp3_extend`, `document.tex:761-764`):
any maximizer `(xStar, uStar)` of `⟪d, p.1⟫_ℝ` over `\widetilde{\mathcal{B}}_k`
(`copp3PreProjectionSet P BNext k`) yields a maximizer `xStar` of `⟪d, x⟫_ℝ` over
`\widehat{\mathcal{B}}_{\text{e}k}` (`copp3OneStepExactSet P BNext k`), whose supporting
halfspace `{ x | ⟪d, x⟫_ℝ ≤ ⟪d, xStar⟫_ℝ }` contains `\widehat{\mathcal{B}}_{\text{e}k}`. -/
theorem copp3_projection_supportingHalfspace {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram 2 N ιf ιh} {BNext : Set (EuclideanSpace ℝ (Fin 2))} {k : Fin N}
    {d xStar : EuclideanSpace ℝ (Fin 2)} {uStar : ℝ}
    (hmem : (xStar, uStar) ∈ copp3PreProjectionSet P BNext k)
    (hmax : ∀ p ∈ copp3PreProjectionSet P BNext k, ⟪d, p.1⟫_ℝ ≤ ⟪d, xStar⟫_ℝ) :
    xStar ∈ copp3OneStepExactSet P BNext k ∧
      (∀ x ∈ copp3OneStepExactSet P BNext k, ⟪d, x⟫_ℝ ≤ ⟪d, xStar⟫_ℝ) ∧
      copp3OneStepExactSet P BNext k ⊆ { x | ⟪d, x⟫_ℝ ≤ ⟪d, xStar⟫_ℝ } := by
  have hxStar : xStar ∈ copp3OneStepExactSet P BNext k :=
    (mem_copp3OneStepExactSet_iff P BNext k).2 ⟨uStar, hmem⟩
  have hle : ∀ x ∈ copp3OneStepExactSet P BNext k, ⟪d, x⟫_ℝ ≤ ⟪d, xStar⟫_ℝ := by
    rintro x hx
    rcases (mem_copp3OneStepExactSet_iff P BNext k).1 hx with ⟨u, hu⟩
    exact hmax (x, u) hu
  exact ⟨hxStar, hle, fun x hx ↦ hle x hx⟩

/-- Inner polytopic approximation `\mathcal{B}_{\mathrm{in}}` (`document.tex:768-771`): convex
hull of sampled vertices in `ℝ^2`. -/
def copp3InnerPolytope (verts : Finset (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (verts : Set (EuclideanSpace ℝ (Fin 2)))

theorem copp3InnerPolytope_def (verts : Finset (EuclideanSpace ℝ (Fin 2))) :
    copp3InnerPolytope verts = convexHull ℝ (verts : Set (EuclideanSpace ℝ (Fin 2))) := by rfl

@[simp, grind =] theorem mem_copp3InnerPolytope_iff
    (verts : Finset (EuclideanSpace ℝ (Fin 2))) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ copp3InnerPolytope verts ↔ x ∈ convexHull ℝ (verts : Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- Outer polyhedral approximation `\mathcal{B}_{\mathrm{out}}` (`document.tex:768-771`):
intersection of halfspaces `{x | ⟪d, x⟫_ℝ ≤ c}` for `(d, c) ∈ halfs`. -/
def copp3OuterPolytope (halfs : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋂ h ∈ halfs, { x | ⟪h.1, x⟫_ℝ ≤ h.2 }

theorem copp3OuterPolytope_def (halfs : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    copp3OuterPolytope halfs = ⋂ h ∈ halfs, { x | ⟪h.1, x⟫_ℝ ≤ h.2 } := by rfl

@[simp, grind =] theorem mem_copp3OuterPolytope_iff
    (halfs : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ copp3OuterPolytope halfs ↔ ∀ h ∈ halfs, ⟪h.1, x⟫_ℝ ≤ h.2 := by
  rw [copp3OuterPolytope_def, Set.mem_iInter₂]; rfl

theorem isPolytope_copp3InnerPolytope (verts : Finset (EuclideanSpace ℝ (Fin 2))) :
    Convex.IsPolytope (copp3InnerPolytope verts) :=
  ⟨verts, rfl⟩

theorem isConvexPolyhedron_copp3OuterPolytope
    (halfs : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    TauCeti.IsConvexPolyhedron (copp3OuterPolytope halfs) := by
  let g : halfs → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) := fun h ↦
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) h.1.1).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) h.1.2)
  have heq : copp3OuterPolytope halfs = { x | ∀ h : halfs, g h x ≤ 0 } := by
    ext x
    simp only [mem_copp3OuterPolytope_iff, mem_ofPred_eq, Subtype.forall, g,
      ContinuousAffineMap.sub_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
      InnerProductSpace.toDual_apply_apply, ContinuousAffineMap.coe_const,
      Function.const_apply, sub_nonpos]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- **Inner-outer polytope sandwich (`\mathcal{B}_{\mathrm{in}} \subseteq
\widehat{\mathcal{B}}_{\mathrm{e}k} \subseteq \mathcal{B}_{\mathrm{out}}`,
`document.tex:769-771`)**: for any convex `B_e`, if `verts ⊆ B_e` and every halfspace
`(d, c) ∈ halfs` supports `B_e`, then
`copp3InnerPolytope verts ⊆ B_e ⊆ copp3OuterPolytope halfs`. -/
theorem copp3_inner_subset_outer {B_e : Set (EuclideanSpace ℝ (Fin 2))} (hconv : Convex ℝ B_e)
    (verts : Finset (EuclideanSpace ℝ (Fin 2))) (hverts : (verts : Set _) ⊆ B_e)
    (halfs : Finset (EuclideanSpace ℝ (Fin 2) × ℝ))
    (hhalfs : ∀ h ∈ halfs, ∀ x ∈ B_e, ⟪h.1, x⟫_ℝ ≤ h.2) :
    copp3InnerPolytope verts ⊆ B_e ∧ B_e ⊆ copp3OuterPolytope halfs :=
  ⟨convexHull_min hverts hconv, fun x hx ↦
    (mem_copp3OuterPolytope_iff halfs).2 fun h hh ↦ hhalfs h hh x hx⟩

/-- **Remark on two-sided tangent bounds (`document.tex:774-776`)**: at a sampled vertex `x_i`,
the intersection of two supporting tangent halfspaces `{x | ⟪d_L, x⟫ ≤ ⟪d_L, x_i⟫}` and
`{x | ⟪d_R, x⟫ ≤ ⟪d_R, x_i⟫}` is contained in the normal supporting halfspace
`{x | ⟪d, x⟫ ≤ ⟪d, x_i⟫}` whenever `d = a • d_L + b • d_R` with `a, b ≥ 0`; thus the two-sided
tangent outer polytope is always at least as tight as the normal-support outer polytope. -/
theorem copp3_twoSidedTangent_tighter_than_normal
    {x_i d d_L d_R : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcone : d = a • d_L + b • d_R) :
    { x | ⟪d_L, x⟫_ℝ ≤ ⟪d_L, x_i⟫_ℝ } ∩ { x | ⟪d_R, x⟫_ℝ ≤ ⟪d_R, x_i⟫_ℝ } ⊆
      { x | ⟪d, x⟫_ℝ ≤ ⟪d, x_i⟫_ℝ } := by
  rintro x ⟨hL, hR⟩
  change ⟪d, x⟫_ℝ ≤ ⟪d, x_i⟫_ℝ
  rw [hcone, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left]
  exact add_le_add (mul_le_mul_of_nonneg_left hL ha) (mul_le_mul_of_nonneg_left hR hb)

/-- Residual triangle `\mathrm{conv}\{v_1, v_2, \hat{v}\}` between a chord `v_1`–`v_2` of
`\mathcal{B}_{\mathrm{in}}` and the tangent intersection `\hat{v}` (`document.tex:772`). -/
def residualTriangle (v₁ v₂ vHat : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ ({v₁, v₂, vHat} : Set (EuclideanSpace ℝ (Fin 2)))

theorem residualTriangle_def (v₁ v₂ vHat : EuclideanSpace ℝ (Fin 2)) :
    residualTriangle v₁ v₂ vHat =
      convexHull ℝ ({v₁, v₂, vHat} : Set (EuclideanSpace ℝ (Fin 2))) := by rfl

/-- 2D determinant `(u_0 v_1 - u_1 v_0)` of two vectors in `ℝ^2`. -/
def det2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0

theorem det2_def (u v : EuclideanSpace ℝ (Fin 2)) :
    det2 u v = u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0 := by rfl

/-- Area `(1 / 2) * |det2 (v₁ - vHat) (v₂ - vHat)|` of `residualTriangle v₁ v₂ vHat`. -/
def residualTriangleArea (v₁ v₂ vHat : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * |det2 (v₁ - vHat) (v₂ - vHat)|

theorem residualTriangleArea_def (v₁ v₂ vHat : EuclideanSpace ℝ (Fin 2)) :
    residualTriangleArea v₁ v₂ vHat = (1 / 2 : ℝ) * |det2 (v₁ - vHat) (v₂ - vHat)| := by rfl

theorem residualTriangleArea_nonneg (v₁ v₂ vHat : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ residualTriangleArea v₁ v₂ vHat := by
  rw [residualTriangleArea_def]; positivity

private lemma mem_convexHull_triple_of_cone {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {v₁ v₂ vHat z : E} (l : E →L[ℝ] ℝ) {c : ℝ}
    (hl1 : l v₁ = c) (hl2 : l v₂ = c) (hlHat : c < l vHat) (hlz : c ≤ l z)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hcone : z - vHat = α • (v₁ - vHat) + β • (v₂ - vHat)) :
    z ∈ convexHull ℝ ({v₁, v₂, vHat} : Set E) := by
  have hden : 0 < l vHat - c := sub_pos.2 hlHat
  have hl_diff : l z - l vHat = -(α + β) * (l vHat - c) := by
    have hz1 := congrArg l hcone
    rw [map_sub, map_add, map_smul, map_smul, map_sub, map_sub, hl1, hl2, smul_eq_mul,
      smul_eq_mul] at hz1
    linarith
  have hsum_le : α + β ≤ 1 := by
    have hmul : (α + β) * (l vHat - c) ≤ 1 * (l vHat - c) := by linarith
    exact (mul_le_mul_iff_left₀ hden).1 hmul
  have hγ : 0 ≤ 1 - (α + β) := sub_nonneg.2 hsum_le
  have hz_eq : z = α • v₁ + β • v₂ + (1 - (α + β)) • vHat := by
    have hz' : z = vHat + (α • (v₁ - vHat) + β • (v₂ - vHat)) := eq_add_of_sub_eq' hcone
    rw [hz']; module
  have hv₁ : v₁ ∈ ({v₁, v₂, vHat} : Set E) := by simp
  have hv₂ : v₂ ∈ ({v₁, v₂, vHat} : Set E) := by simp
  have hvH : vHat ∈ ({v₁, v₂, vHat} : Set E) := by simp
  have hcomb : α • v₁ + β • v₂ + (1 - (α + β)) • vHat ∈
      convexHull ℝ ({v₁, v₂, vHat} : Set E) := by
    have hsub : α • v₁ + β • v₂ + (1 - (α + β)) • vHat =
        α • v₁ + (β • v₂ + (1 - (α + β)) • vHat) := by abel
    rw [hsub]
    by_cases h1 : β + (1 - (α + β)) = 0
    · have hβ0 : β = 0 := by linarith
      have hα1 : α = 1 := by linarith
      simp only [hβ0, hα1, sub_self, zero_smul, add_zero, one_smul]
      exact subset_convexHull ℝ _ hv₁
    · have h1α : 0 < 1 - α := lt_of_le_of_ne (by linarith) (fun h ↦ h1 (by linarith))
      let p : E := (β / (1 - α)) • v₂ + ((1 - (α + β)) / (1 - α)) • vHat
      have hp_mem : p ∈ convexHull ℝ ({v₁, v₂, vHat} : Set E) :=
        (convex_convexHull ℝ ({v₁, v₂, vHat} : Set E)) (subset_convexHull ℝ _ hv₂)
          (subset_convexHull ℝ _ hvH) (div_nonneg hβ h1α.le) (div_nonneg hγ h1α.le)
          (by field_simp [h1α.ne']; ring)
      have hcomb2 : α • v₁ + (β • v₂ + (1 - (α + β)) • vHat) = α • v₁ + (1 - α) • p := by
        simp only [p, smul_add, smul_smul, mul_div_cancel₀ _ h1α.ne']
      rw [hcomb2]
      exact (convex_convexHull ℝ ({v₁, v₂, vHat} : Set E)) (subset_convexHull ℝ _ hv₁)
        hp_mem hα h1α.le (by ring)
  simpa only [← hz_eq] using hcomb

/-- **Residual triangle containment (`document.tex:772`)**: if a chord functional
`l : ℝ^2 →L[ℝ] ℝ` separates `vHat` (`c < l vHat`) from the edge `{v₁, v₂}` (`l v₁ = c = l v₂`),
and `z` lies in the outer tangent cone `z - vHat = α (v₁ - vHat) + β (v₂ - vHat)` (`α, β ≥ 0`) on
the `vHat` side of the chord (`c ≤ l z`), then `z` belongs to `residualTriangle v₁ v₂ vHat`. -/
theorem outerWedge_diff_chord_subset_residualTriangle
    {v₁ v₂ vHat z : EuclideanSpace ℝ (Fin 2)} (l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) {c : ℝ}
    (hl1 : l v₁ = c) (hl2 : l v₂ = c) (hlHat : c < l vHat) (hlz : c ≤ l z)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hcone : z - vHat = α • (v₁ - vHat) + β • (v₂ - vHat)) :
    z ∈ residualTriangle v₁ v₂ vHat :=
  mem_convexHull_triple_of_cone l hl1 hl2 hlHat hlz hα hβ hcone

/-- **Remark on two-sided tangent bounds (`document.tex:774-776`) integrated with
`copp3OuterPolytope`**: if every normal halfspace in `normalHalfs` comes from a conic combination
`d = a • d_L + b • d_R` (`a, b ≥ 0`) of two tangent halfspaces
`(d_L, ⟪d_L, x_i⟫), (d_R, ⟪d_R, x_i⟫) ∈ tangentHalfs` at a shared sampled vertex `x_i`, then
`copp3OuterPolytope tangentHalfs ⊆ copp3OuterPolytope normalHalfs`. -/
theorem copp3OuterPolytope_tangent_subset_normal
    (tangentHalfs normalHalfs : Finset (EuclideanSpace ℝ (Fin 2) × ℝ))
    (hgen : ∀ hn ∈ normalHalfs, ∃ (x_i d_L d_R : EuclideanSpace ℝ (Fin 2)) (a b : ℝ),
      0 ≤ a ∧ 0 ≤ b ∧ hn.1 = a • d_L + b • d_R ∧ hn.2 = ⟪hn.1, x_i⟫_ℝ ∧
      (d_L, ⟪d_L, x_i⟫_ℝ) ∈ tangentHalfs ∧ (d_R, ⟪d_R, x_i⟫_ℝ) ∈ tangentHalfs) :
    copp3OuterPolytope tangentHalfs ⊆ copp3OuterPolytope normalHalfs := by
  intro x hx
  rw [mem_copp3OuterPolytope_iff] at hx ⊢
  intro hn hhn
  rcases hgen hn hhn with ⟨x_i, d_L, d_R, a, b, ha, hb, hcone, hc, hL, hR⟩
  have hmem := copp3_twoSidedTangent_tighter_than_normal ha hb hcone
    ⟨hx (d_L, ⟪d_L, x_i⟫_ℝ) hL, hx (d_R, ⟪d_R, x_i⟫_ℝ) hR⟩
  simpa only [hc, Set.mem_ofPred_eq] using hmem

/-- **Residual-region decomposition (`document.tex:772`)**: if every point of
`copp3OuterPolytope halfs \ copp3InnerPolytope verts` falls into one of the chord-separated outer
tangent wedges `(v₁ j, v₂ j, vHat j)` (`j : Fin k`), then the difference
`copp3OuterPolytope halfs \ copp3InnerPolytope verts` is covered by the union of the corresponding
`residualTriangle (v₁ j) (v₂ j) (vHat j)`. -/
theorem copp3OuterPolytope_diff_inner_subset_union_residualTriangles {k : ℕ}
    (halfs : Finset (EuclideanSpace ℝ (Fin 2) × ℝ))
    (verts : Finset (EuclideanSpace ℝ (Fin 2)))
    (v₁ v₂ vHat : Fin k → EuclideanSpace ℝ (Fin 2))
    (l : Fin k → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) (c : Fin k → ℝ)
    (hsep : ∀ j : Fin k, l j (v₁ j) = c j ∧ l j (v₂ j) = c j ∧ c j < l j (vHat j))
    (hcover : ∀ z ∈ copp3OuterPolytope halfs \ copp3InnerPolytope verts,
      ∃ j : Fin k, c j ≤ l j z ∧ ∃ α ≥ (0 : ℝ), ∃ β ≥ (0 : ℝ),
        z - vHat j = α • (v₁ j - vHat j) + β • (v₂ j - vHat j)) :
    copp3OuterPolytope halfs \ copp3InnerPolytope verts ⊆
      ⋃ j : Fin k, residualTriangle (v₁ j) (v₂ j) (vHat j) := by
  intro z hz
  rcases hcover z hz with ⟨j, hlz, α, hα, β, hβ, hcone⟩
  rcases hsep j with ⟨hl1, hl2, hlHat⟩
  exact Set.mem_iUnion.2
    ⟨j, outerWedge_diff_chord_subset_residualTriangle (l j) hl1 hl2 hlHat hlz hα hβ hcone⟩

end Copp3PolytopesAndTriangles

end Papers.arxiv_2605_19089

end
