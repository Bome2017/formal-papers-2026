module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiguang Yu, "Optimization Workshop Notes for Mathematical Programming with Equilibrium Constraints
Algorithms: Penalty Interior-Point, Implicit-Programming, and Piecewise SQP", arXiv:2604.15690
(v1, 2026-04-17), https://arxiv.org/abs/2604.15690v1. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.SemismoothCalculus
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality
public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
public import Papers.arxiv_2604_15690.Defs

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Implicit-Programming Descent for VI-Constrained MPECs

Implicit-programming descent theory for variational-inequality-constrained MPECs (`VIMPECProblem`)
from Jiguang Yu's workshop notes (`ch6ed2.tex`, `arXiv:2604.15690`):

1. **Local implicit solution map, chain rule, and Definition 5.1 (Subsections 5.1–5.2)**:
   `VIMPECProblem.IsLocalImplicitSolMap`, coordinate gradients `implicitObjGradX`/`Y`,
   directional chain rule `hasRightDirDerivAt_reducedObj`, `IsImplicitStationary`, and necessity
   at reduced local minimizers (`isImplicitStationary_of_isLocalMinOn`).
2. **Direction-finding subproblem, Proposition 6.3.2, Proof Problem 3, and T/F (v)–(vi)
   (Subsection 5.3)**: `implicitSubproblemObj`, `IsImplicitSubproblemOpt`, existence of globally
   optimal directions (`exists_isImplicitSubproblemOpt_of_posDef`), Proof Problem 3(a)–(b)
   (`isImplicitSubproblemOpt_zero_iff_and_unique`,
   `isImplicitStationary_iff_isImplicitSubproblemOpt_zero`), strict-descent nonstationarity
   (`not_isImplicitStationary_of_implicitSubproblemObj_lt_zero`), nonconvexity counterexample on
   `compProblem3VI`, and Fréchet strict-convexity upgrade.
3. **Equilibrium-path Armijo line search & polyhedral convergence (Subsections 5.4–5.5, Proof
   Problem 4, T/F (ix))**: `implicit_equilibrium_path_feasible_and_armijo`, Lemma 6.3.3
   (`exists_uniform_step_of_mem_posTangentConeAt_polyhedron`), `isClosed_vimpecFeasibleSet`, and
   Theorem 6.3.4 (`implicit_programming_cluster_point_stationary`).
4. **Computational Problem 3 & convergence witness**: `compProblem3VI_subproblem_and_nonstationary`
   and `implicit_programming_convergence_witness`.

## Source correspondence

Anchored to `ch6ed2.tex` (`arXiv:2604.15690v1`):
- Section 5: Subsections 5.1–5.5,
  Definition 5.1, Proposition 6.3.2, Lemma 6.3.3, Theorem 6.3.4.
- Practice T/F (v), (vi), (ix), Computational Problem 3, and Proof Problems 3 & 4.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology NNReal InnerProductSpace

namespace Papers.arxiv_2604_15690

private lemma mul_min_div_le {a c k den : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hk : 0 < k)
    (hden : a ≤ den) (hpos : 0 < den) : min 1 (c / (k * den)) * a ≤ c / k :=
  (mul_le_mul_of_nonneg_right (min_le_right _ _) ha).trans <| by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hk hpos) hk]
    calc c * a * k = k * (c * a) := by ring
      _ ≤ k * (c * den) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden hc) hk.le
      _ = c * (k * den) := by ring

/-! ### 1. Local Implicit Solution Map, Chain Rule & Stationarity -/
namespace VIMPECProblem
section ImplicitMapAndStationarity
variable {n m : ℕ} (P : VIMPECProblem n m)

/-- Local implicit solution mapping `yHat : V ∩ X → ℝ^m` at `(x, y)` with Lipschitz modulus `K` on
`V ∩ P.upperSet`, satisfying `yHat x = y` and `yHat ξ ∈ P.solSet ξ` on `V ∩ P.upperSet`. -/
def IsLocalImplicitSolMap (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (V : Set (EuclideanSpace ℝ (Fin n))) (K : ℝ≥0)
    (yHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  x ∈ P.upperSet ∧ V ∈ 𝓝 x ∧ yHat x = y ∧
    LipschitzOnWith K yHat (V ∩ P.upperSet) ∧ ∀ ξ ∈ V ∩ P.upperSet, yHat ξ ∈ P.solSet ξ
theorem isLocalImplicitSolMap_def (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (V : Set (EuclideanSpace ℝ (Fin n))) (K : ℝ≥0)
    (yHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    P.IsLocalImplicitSolMap x y V K yHat ↔ x ∈ P.upperSet ∧ V ∈ 𝓝 x ∧ yHat x = y ∧
      LipschitzOnWith K yHat (V ∩ P.upperSet) ∧ ∀ ξ ∈ V ∩ P.upperSet, yHat ξ ∈ P.solSet ξ := Iff.rfl
@[simp, grind =] theorem isLocalImplicitSolMap_iff {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {V : Set (EuclideanSpace ℝ (Fin n))} {K : ℝ≥0}
    {yHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    P.IsLocalImplicitSolMap x y V K yHat ↔ x ∈ P.upperSet ∧ V ∈ 𝓝 x ∧ yHat x = y ∧
      LipschitzOnWith K yHat (V ∩ P.upperSet) ∧ ∀ ξ ∈ V ∩ P.upperSet, yHat ξ ∈ P.solSet ξ := Iff.rfl

section ImplicitMapAPI
variable {P} {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
  {V : Set (EuclideanSpace ℝ (Fin n))} {K : ℝ≥0}
  {yHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
theorem IsLocalImplicitSolMap.mem_upperSet (h : P.IsLocalImplicitSolMap x y V K yHat) :
    x ∈ P.upperSet := h.1
theorem IsLocalImplicitSolMap.mem_nhds (h : P.IsLocalImplicitSolMap x y V K yHat) : V ∈ 𝓝 x := h.2.1
theorem IsLocalImplicitSolMap.apply_eq (h : P.IsLocalImplicitSolMap x y V K yHat) :
    yHat x = y := h.2.2.1
theorem IsLocalImplicitSolMap.lipschitzOnWith (h : P.IsLocalImplicitSolMap x y V K yHat) :
    LipschitzOnWith K yHat (V ∩ P.upperSet) := h.2.2.2.1
theorem IsLocalImplicitSolMap.mem_solSet (h : P.IsLocalImplicitSolMap x y V K yHat)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ V ∩ P.upperSet) :
    yHat ξ ∈ P.solSet ξ := h.2.2.2.2 ξ hξ
theorem IsLocalImplicitSolMap.isFeasible (h : P.IsLocalImplicitSolMap x y V K yHat) :
    P.IsFeasible x y := by
  rw [isFeasible_iff_mem_solSet, ← h.apply_eq]
  exact ⟨h.mem_upperSet, h.mem_solSet ⟨mem_of_mem_nhds h.mem_nhds, h.mem_upperSet⟩⟩
end ImplicitMapAPI

/-- Convenience constructor when `yHat` is `K`-Lipschitz on the full neighborhood `V ∈ 𝓝 x`. -/
theorem isLocalImplicitSolMap_of_lipschitzOnWith {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {V : Set (EuclideanSpace ℝ (Fin n))} {K : ℝ≥0}
    {yHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ P.upperSet) (hV : V ∈ 𝓝 x) (hy : yHat x = y) (hlip : LipschitzOnWith K yHat V)
    (hsol : ∀ ξ ∈ V ∩ P.upperSet, yHat ξ ∈ P.solSet ξ) :
    P.IsLocalImplicitSolMap x y V K yHat := ⟨hx, hV, hy, hlip.mono inter_subset_left, hsol⟩

/-- Partial gradient `∇_x f(x, y)` of the objective `P.obj`. -/
noncomputable def implicitObjGradX (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) := gradient (fun x' ↦ P.obj x' y) x
theorem implicitObjGradX_def (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    P.implicitObjGradX x y = gradient (fun x' ↦ P.obj x' y) x := rfl
@[simp, grind =] theorem implicitObjGradX_apply (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) : P.implicitObjGradX x y = gradient (fun x' ↦ P.obj x' y) x :=
  rfl

/-- Partial gradient `∇_y f(x, y)` of the objective `P.obj`. -/
noncomputable def implicitObjGradY (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) := gradient (fun y' ↦ P.obj x y') y
theorem implicitObjGradY_def (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    P.implicitObjGradY x y = gradient (fun y' ↦ P.obj x y') y := rfl
@[simp, grind =] theorem implicitObjGradY_apply (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) : P.implicitObjGradY x y = gradient (fun y' ↦ P.obj x y') y :=
  rfl

/-- When `P.obj` is Fréchet differentiable at `(x, y)`, its Fréchet derivative expands into the
inner products with `P.implicitObjGradX x y` and `P.implicitObjGradY x y`. -/
theorem fderiv_obj_eq_inner_implicitObjGrad {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} (hf : DifferentiableAt ℝ
      (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ P.obj u.1 u.2) (x, y))
    (dx : EuclideanSpace ℝ (Fin n)) (dy : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ P.obj u.1 u.2)
        (x, y) (dx, dy) =
      ⟪P.implicitObjGradX x y, dx⟫_ℝ + ⟪P.implicitObjGradY x y, dy⟫_ℝ := by
  let inl : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0
  let inr : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
    (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)).prod
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
  have hfx : HasFDerivAt (fun x' ↦ P.obj x' y)
      ((fderiv ℝ (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        P.obj u.1 u.2) (x, y)).comp inl) x := by
    have hinl : HasFDerivAt (fun x' ↦ (x', y)) inl x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
    exact hf.hasFDerivAt.comp x hinl
  have hfy : HasFDerivAt (fun y' ↦ P.obj x y')
      ((fderiv ℝ (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        P.obj u.1 u.2) (x, y)).comp inr) y := by
    have hinr : HasFDerivAt (fun y' ↦ (x, y')) inr y :=
      (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
    exact hf.hasFDerivAt.comp y hinr
  have hgx : ⟪P.implicitObjGradX x y, dx⟫_ℝ =
      fderiv ℝ (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ P.obj u.1 u.2)
        (x, y) (dx, 0) := by
    rw [implicitObjGradX_apply, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
      toDual_gradient, hfx.fderiv]; rfl
  have hgy : ⟪P.implicitObjGradY x y, dy⟫_ℝ =
      fderiv ℝ (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ P.obj u.1 u.2)
        (x, y) (0, dy) := by
    rw [implicitObjGradY_apply, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
      toDual_gradient, hfy.fderiv]; rfl
  rw [hgx, hgy, ← map_add]; congr 1; ext <;> simp

/-- Right-hand slope limit for the reduced objective `ξ ↦ P.obj ξ (yHat ξ)` along any ray
`x + t • dx` staying eventually in a domain `S` on which `yHat` is `K`-Lipschitz and admits a
right directional derivative `dy` along `x + t • dx`. -/
theorem tendsto_reducedObj_slope_of_mem {x dx : EuclideanSpace ℝ (Fin n)}
    {yHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {dy : EuclideanSpace ℝ (Fin m)} {K : ℝ≥0} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hf : DifferentiableAt ℝ
      (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ P.obj u.1 u.2) (x, yHat x))
    (hxS : x ∈ S) (hS_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • dx ∈ S)
    (hlip : LipschitzOnWith K yHat S)
    (hdy : Tendsto (fun t : ℝ ↦ t⁻¹ • (yHat (x + t • dx) - yHat x)) (𝓝[>] (0 : ℝ)) (𝓝 dy)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (P.obj (x + t • dx) (yHat (x + t • dx)) - P.obj x (yHat x)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (⟪P.implicitObjGradX x (yHat x), dx⟫_ℝ + ⟪P.implicitObjGradY x (yHat x), dy⟫_ℝ)) := by
  let L := fderiv ℝ
    (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ P.obj u.1 u.2) (x, yHat x)
  have hL_ev : Tendsto (fun t : ℝ ↦ L (dx, t⁻¹ • (yHat (x + t • dx) - yHat x)))
      (𝓝[>] (0 : ℝ)) (𝓝 (L (dx, dy))) :=
    (L.continuous.tendsto (dx, dy)).comp (tendsto_const_nhds.prodMk_nhds hdy)
  have hL_val : L (dx, dy) =
      ⟪P.implicitObjGradX x (yHat x), dx⟫_ℝ + ⟪P.implicitObjGradY x (yHat x), dy⟫_ℝ :=
    P.fderiv_obj_eq_inner_implicitObjGrad hf dx dy
  have hrem : Tendsto (fun t : ℝ ↦
      t⁻¹ * (P.obj (x + t • dx) (yHat (x + t • dx)) - P.obj x (yHat x) -
        L (t • dx, yHat (x + t • dx) - yHat x))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε; let M : ℝ := max ‖dx‖ ((K : ℝ) * ‖dx‖) + 1
    have hM : 0 < M := by positivity
    have hδ : 0 < ε / M := div_pos hε hM
    have ho := Asymptotics.isLittleO_iff.1 hf.hasFDerivAt.isLittleO hδ
    have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hx_tend : Tendsto (fun t : ℝ ↦ x + t • dx) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add (ht0.smul_const dx)
    have hy_tend : Tendsto (fun t : ℝ ↦ yHat (x + t • dx)) (𝓝[>] (0 : ℝ)) (𝓝 (yHat x)) := by
      have h0 : Tendsto (fun t : ℝ ↦ yHat x + t • (t⁻¹ • (yHat (x + t • dx) - yHat x)))
          (𝓝[>] (0 : ℝ)) (𝓝 (yHat x)) := by
        simpa using (tendsto_const_nhds (x := yHat x)).add (ht0.smul hdy)
      refine h0.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel]
    have hpair_tend := hx_tend.prodMk_nhds hy_tend
    filter_upwards [self_mem_nhdsWithin, hS_ev, hpair_tend.eventually ho] with t (ht : 0 < t)
      htS hbound
    have hlip_t : ‖yHat (x + t • dx) - yHat x‖ ≤ (K : ℝ) * (t * ‖dx‖) := by
      have hl := (lipschitzOnWith_iff_dist_le_mul.1 hlip) _ htS _ hxS
      rwa [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.le] at hl
    have hnorm_pair :
        ‖(x + t • dx, yHat (x + t • dx)) - (x, yHat x)‖ ≤ t * max ‖dx‖ ((K : ℝ) * ‖dx‖) := by
      rw [Prod.norm_def]; change max ‖x + t • dx - x‖ ‖yHat (x + t • dx) - yHat x‖ ≤ _
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      exact max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) ht.le)
        ((hlip_t.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.le))
    have hstep : ‖P.obj (x + t • dx) (yHat (x + t • dx)) - P.obj x (yHat x) -
        L (t • dx, yHat (x + t • dx) - yHat x)‖ ≤
        (ε / M) * (t * max ‖dx‖ ((K : ℝ) * ‖dx‖)) := by
      rw [show (t • dx, yHat (x + t • dx) - yHat x) =
          (x + t • dx, yHat (x + t • dx)) - (x, yHat x) by ext <;> simp]
      exact hbound.trans (mul_le_mul_of_nonneg_left hnorm_pair hδ.le)
    have hnorm_eval : ‖t⁻¹ * (P.obj (x + t • dx) (yHat (x + t • dx)) - P.obj x (yHat x) -
          L (t • dx, yHat (x + t • dx) - yHat x))‖ < ε := by
      rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), Real.norm_eq_abs]
      have hle : t⁻¹ * ‖P.obj (x + t • dx) (yHat (x + t • dx)) - P.obj x (yHat x) -
          L (t • dx, yHat (x + t • dx) - yHat x)‖ ≤ (ε / M) * max ‖dx‖ ((K : ℝ) * ‖dx‖) :=
        (mul_le_mul_of_nonneg_left hstep (inv_nonneg.2 ht.le)).trans_eq (by field_simp [ht.ne'])
      exact hle.trans_lt (by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hM]; dsimp only [M]; nlinarith [hε])
    simpa [Real.dist_eq, sub_zero] using hnorm_eval
  have hsum := hrem.add hL_ev; rw [zero_add, hL_val] at hsum; refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [show L (t • dx, yHat (x + t • dx) - yHat x) =
      t * L (dx, t⁻¹ • (yHat (x + t • dx) - yHat x)) by
    rw [show (t • dx, yHat (x + t • dx) - yHat x) =
        t • (dx, t⁻¹ • (yHat (x + t • dx) - yHat x)) by
      ext <;> simp [smul_smul, mul_inv_cancel₀ ht.ne'], L.map_smul, smul_eq_mul]]
  field_simp [ht.ne']; ring

/-- **Directional chain rule (Subsection 5.2)**: if `P.obj` is differentiable at `(x, yHat x)`,
`yHat` is `K`-Lipschitz on a neighborhood `V ∈ 𝓝 x`, and `Optimization.HasRightDirDerivAt yHat D x`,
then `ξ ↦ P.obj ξ (yHat ξ)` has right directional derivative
`dx ↦ ⟪P.implicitObjGradX x (yHat x), dx⟫_ℝ + ⟪P.implicitObjGradY x (yHat x), D dx⟫_ℝ` at `x`. -/
theorem hasRightDirDerivAt_reducedObj {x : EuclideanSpace ℝ (Fin n)}
    {yHat D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {K : ℝ≥0} {V : Set (EuclideanSpace ℝ (Fin n))}
    (hf : DifferentiableAt ℝ
      (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ P.obj u.1 u.2) (x, yHat x))
    (hV : V ∈ 𝓝 x) (hlip : LipschitzOnWith K yHat V)
    (hD : Optimization.HasRightDirDerivAt yHat D x) :
    Optimization.HasRightDirDerivAt (fun ξ ↦ P.obj ξ (yHat ξ))
      (fun dx ↦ ⟪P.implicitObjGradX x (yHat x), dx⟫_ℝ +
        ⟪P.implicitObjGradY x (yHat x), D dx⟫_ℝ) x := by
  intro dx
  have hx_tend : Tendsto (fun t : ℝ ↦ x + t • dx) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := x)).add (ht0.smul_const dx)
  simpa only [smul_eq_mul] using P.tendsto_reducedObj_slope_of_mem hf
    (mem_of_mem_nhds hV) (hx_tend.eventually hV) hlip (hD dx)

/-- **Definition 5.1 (Implicit-programming stationarity)**: `(x, y)` is stationary for `P` with
directional derivative map `D` if `P.IsFeasible x y` and
`0 ≤ ⟪P.implicitObjGradX x y, dx⟫_ℝ + ⟪P.implicitObjGradY x y, D dx⟫_ℝ` for every tangent
direction `dx ∈ posTangentConeAt P.upperSet x`. -/
def IsImplicitStationary (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  P.IsFeasible x y ∧ ∀ dx ∈ posTangentConeAt P.upperSet x,
    0 ≤ ⟪P.implicitObjGradX x y, dx⟫_ℝ + ⟪P.implicitObjGradY x y, D dx⟫_ℝ
theorem isImplicitStationary_def (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    P.IsImplicitStationary x y D ↔ P.IsFeasible x y ∧ ∀ dx ∈ posTangentConeAt P.upperSet x,
      0 ≤ ⟪P.implicitObjGradX x y, dx⟫_ℝ + ⟪P.implicitObjGradY x y, D dx⟫_ℝ := Iff.rfl
@[simp, grind =] theorem isImplicitStationary_iff {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    P.IsImplicitStationary x y D ↔ P.IsFeasible x y ∧ ∀ dx ∈ posTangentConeAt P.upperSet x,
      0 ≤ ⟪P.implicitObjGradX x y, dx⟫_ℝ + ⟪P.implicitObjGradY x y, D dx⟫_ℝ := Iff.rfl

section ImplicitStationaryAPI
variable {P} {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
  {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
theorem IsImplicitStationary.isFeasible (h : P.IsImplicitStationary x y D) :
    P.IsFeasible x y := h.1
theorem IsImplicitStationary.inner_nonneg (h : P.IsImplicitStationary x y D)
    {dx : EuclideanSpace ℝ (Fin n)} (hdx : dx ∈ posTangentConeAt P.upperSet x) :
    0 ≤ ⟪P.implicitObjGradX x y, dx⟫_ℝ + ⟪P.implicitObjGradY x y, D dx⟫_ℝ := h.2 dx hdx
end ImplicitStationaryAPI

/-- First-order necessity of `IsImplicitStationary` at any local minimizer of the reduced
objective `ξ ↦ P.obj ξ (yHat ξ)` over `P.upperSet`. -/
theorem isImplicitStationary_of_isLocalMinOn {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {yHat D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {K : ℝ≥0} {V : Set (EuclideanSpace ℝ (Fin n))}
    (hfeas : P.IsFeasible x y) (hy : yHat x = y)
    (hmin : IsLocalMinOn (fun ξ ↦ P.obj ξ (yHat ξ)) P.upperSet x)
    (hf : DifferentiableAt ℝ
      (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ P.obj u.1 u.2) (x, y))
    (hV : V ∈ 𝓝 x) (hlip : LipschitzOnWith K yHat V)
    (hD : Optimization.HasRightDirDerivAt yHat D x) :
    P.IsImplicitStationary x y D := by
  refine ⟨hfeas, fun dx hdx ↦ ?_⟩
  rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos_eventually.1 hdx with
    ⟨h, w, hhpos, hh₀, hw, hmem⟩
  let gx := P.implicitObjGradX x y; let gy := P.implicitObjGradY x y
  let L := fderiv ℝ
    (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ P.obj u.1 u.2) (x, y)
  have hDlip := hD.lipschitzWith hV hlip
  have hhw0 : Tendsto (fun q ↦ h q • w q) atTop (𝓝 0) := by simpa using hh₀.smul hw
  have hx_tend : Tendsto (fun q ↦ x + h q • w q) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add hhw0
  have hmin_ev : ∀ᶠ q in atTop, P.obj x y ≤ P.obj (x + h q • w q) (yHat (x + h q • w q)) := by
    filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨hx_tend, hmem⟩).eventually hmin] with q hq
    simpa [hy] using hq
  have hL_val : ∀ u v, L (u, v) = ⟪gx, u⟫_ℝ + ⟪gy, v⟫_ℝ :=
    fun u v ↦ P.fderiv_obj_eq_inner_implicitObjGrad hf u v
  by_contra hneg; push Not at hneg
  let c : ℝ := -(⟪gx, dx⟫_ℝ + ⟪gy, D dx⟫_ℝ)
  have hc : 0 < c := neg_pos.2 hneg
  let M : ℝ := max (‖dx‖ + 1) ((K : ℝ) * (‖dx‖ + 1) + 1)
  let η : ℝ := min 1 (c / (2 * (‖gx‖ + ‖gy‖ * (‖dx‖ + 1) + ‖gy‖ * (K : ℝ) + M + 1)))
  have hη : 0 < η := lt_min one_pos (div_pos hc (by positivity))
  have hshap := hD.eventually_norm_sub_le hV hlip hη
  have hobj_o := Asymptotics.isLittleO_iff.1 (by simpa [hy] using hf.hasFDerivAt.isLittleO) hη
  have hy_tend : Tendsto (fun q ↦ yHat (x + h q • w q)) atTop (𝓝 y) := by
    rw [← hy, tendsto_iff_norm_sub_tendsto_zero]
    have hnorm0 : Tendsto (fun q ↦ (K : ℝ) * ‖h q • w q‖) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_zero_iff_norm_tendsto_zero.1 hhw0)
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hnorm0
    filter_upwards [hx_tend.eventually hV] with q hq
    have hl := (lipschitzOnWith_iff_dist_le_mul.1 hlip) _ hq _ (mem_of_mem_nhds hV)
    simpa [dist_eq_norm] using hl
  have hpair_tend :
      Tendsto (fun q ↦ (x + h q • w q, yHat (x + h q • w q))) atTop (𝓝 (x, y)) :=
    hx_tend.prodMk_nhds hy_tend
  have hclose_w : ∀ᶠ q in atTop, ‖w q - dx‖ ≤ η :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hw).eventually (gt_mem_nhds hη) |>.mono fun _ h ↦ h.le
  have hnorm_w : ∀ᶠ q in atTop, ‖w q‖ ≤ ‖dx‖ + 1 :=
    hw.norm.eventually (gt_mem_nhds (lt_add_one ‖dx‖)) |>.mono fun _ h ↦ h.le
  obtain ⟨q, hmin_q, hV_q, hshap_q, hobj_q, hclose_q, hnorm_q⟩ :=
    (hmin_ev.and ((hx_tend.eventually hV).and ((hhw0.eventually hshap).and
      ((hpair_tend.eventually hobj_o).and (hclose_w.and hnorm_w))))).exists
  have hpos := hhpos q
  have hlip_q : ‖yHat (x + h q • w q) - y‖ ≤ (K : ℝ) * (h q * (‖dx‖ + 1)) := by
    have hl := (lipschitzOnWith_iff_dist_le_mul.1 hlip) _ hV_q _ (mem_of_mem_nhds hV)
    rw [dist_eq_norm, dist_eq_norm, hy, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hpos.le] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_q hpos.le)
      K.coe_nonneg)
  have hnorm_pair : ‖(x + h q • w q, yHat (x + h q • w q)) - (x, y)‖ ≤ h q * M := by
    rw [Prod.norm_def]; change max ‖x + h q • w q - x‖ ‖yHat (x + h q • w q) - y‖ ≤ _
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hpos.le]
    exact max_le ((mul_le_mul_of_nonneg_left hnorm_q hpos.le).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hpos.le))
      ((hlip_q.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)) hpos.le))
  have hrem_q : |P.obj (x + h q • w q) (yHat (x + h q • w q)) - P.obj x y -
      (h q * ⟪gx, w q⟫_ℝ + ⟪gy, yHat (x + h q • w q) - y⟫_ℝ)| ≤ η * (h q * M) := by
    have h1 := hobj_q.trans (mul_le_mul_of_nonneg_left hnorm_pair hη.le)
    rw [← map_sub, show (x + h q • w q, yHat (x + h q • w q)) - (x, y) =
        (h q • w q, yHat (x + h q • w q) - y) by ext <;> simp, hL_val, real_inner_smul_right] at h1
    simpa [Real.norm_eq_abs] using h1
  have e1 : |h q * ⟪gx, w q - dx⟫_ℝ| ≤ η * (h q * ‖gx‖) := by
    rw [abs_mul, abs_of_pos hpos]
    exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hclose_q (norm_nonneg _))) hpos.le).trans_eq (by ring)
  have e2 : |⟪gy, yHat (x + h q • w q) - y - D (h q • w q)⟫_ℝ| ≤
      η * (h q * (‖gy‖ * (‖dx‖ + 1))) := by
    have hs : ‖yHat (x + h q • w q) - y - D (h q • w q)‖ ≤ η * (h q * (‖dx‖ + 1)) := by
      rw [← hy]; exact hshap_q.trans (mul_le_mul_of_nonneg_left (by
        rw [norm_smul, Real.norm_of_nonneg hpos.le]
        exact mul_le_mul_of_nonneg_left hnorm_q hpos.le) hη.le)
    exact ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hs (norm_nonneg _))).trans_eq (by ring)
  have e3 : |h q * ⟪gy, D (w q) - D dx⟫_ℝ| ≤ η * (h q * (‖gy‖ * (K : ℝ))) := by
    have hdl : ‖D (w q) - D dx‖ ≤ (K : ℝ) * η := by
      have hl := lipschitzWith_iff_dist_le_mul.1 hDlip (w q) dx
      rw [dist_eq_norm, dist_eq_norm] at hl
      exact hl.trans (mul_le_mul_of_nonneg_left hclose_q K.coe_nonneg)
    rw [abs_mul, abs_of_pos hpos]
    exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hdl (norm_nonneg _))) hpos.le).trans_eq (by ring)
  have hsplit : h q * ⟪gx, w q⟫_ℝ + ⟪gy, yHat (x + h q • w q) - y⟫_ℝ =
      -(h q * c) + h q * ⟪gx, w q - dx⟫_ℝ +
        ⟪gy, yHat (x + h q • w q) - y - D (h q • w q)⟫_ℝ + h q * ⟪gy, D (w q) - D dx⟫_ℝ := by
    have hD_sm : D (h q • w q) = h q • D (w q) := hD.map_smul_nonneg hpos.le (w q)
    have hx_in : ⟪gx, w q⟫_ℝ = ⟪gx, dx⟫_ℝ + ⟪gx, w q - dx⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    have hy_in : ⟪gy, yHat (x + h q • w q) - y⟫_ℝ =
        ⟪gy, yHat (x + h q • w q) - y - D (h q • w q)⟫_ℝ + h q * ⟪gy, D (w q)⟫_ℝ := by
      rw [← real_inner_smul_right, ← hD_sm, ← inner_add_right, sub_add_cancel]
    have hy_d : ⟪gy, D (w q)⟫_ℝ = ⟪gy, D dx⟫_ℝ + ⟪gy, D (w q) - D dx⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    rw [hx_in, hy_in, hy_d]; dsimp only [c]; ring
  have hη_le : η * (‖gx‖ + ‖gy‖ * (‖dx‖ + 1) + ‖gy‖ * (K : ℝ) + M) ≤ c / 2 :=
    mul_min_div_le (by positivity) hc.le two_pos
      (le_add_of_nonneg_right zero_le_one) (by positivity)
  have hsum_err : η * (h q * M) + η * (h q * ‖gx‖) + η * (h q * (‖gy‖ * (‖dx‖ + 1))) +
      η * (h q * (‖gy‖ * (K : ℝ))) ≤ h q * (c / 2) := by
    rw [show η * (h q * M) + η * (h q * ‖gx‖) + η * (h q * (‖gy‖ * (‖dx‖ + 1))) +
        η * (h q * (‖gy‖ * (K : ℝ))) =
        h q * (η * (‖gx‖ + ‖gy‖ * (‖dx‖ + 1) + ‖gy‖ * (K : ℝ) + M)) by ring]
    exact mul_le_mul_of_nonneg_left hη_le hpos.le
  have hcpos : 0 < h q * (c / 2) := mul_pos hpos (half_pos hc)
  rw [abs_le] at hrem_q e1 e2 e3; linarith [hmin_q]
end ImplicitMapAndStationarity

/-! ### 2. Direction-Finding Subproblem, Proposition 6.3.2 & Proof Problem 3 -/

section DirectionSubproblem

variable {n m : ℕ} (P : VIMPECProblem n m)

/-- Objective of the implicit-programming direction-finding subproblem (Equation 6.3.2):
`dx ↦ ⟪∇_x f(x, y), dx⟫ + ⟪∇_y f(x, y), D dx⟫ + (1 / 2) * dx^T Q dx`. -/
noncomputable def implicitSubproblemObj (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Q : Matrix (Fin n) (Fin n) ℝ) (dx : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪P.implicitObjGradX x y, dx⟫_ℝ + ⟪P.implicitObjGradY x y, D dx⟫_ℝ +
    (1 / 2 : ℝ) * (dx.ofLp ⬝ᵥ (Q *ᵥ dx.ofLp))
theorem implicitSubproblemObj_def (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (dx : EuclideanSpace ℝ (Fin n)) : P.implicitSubproblemObj x y D Q dx =
      ⟪P.implicitObjGradX x y, dx⟫_ℝ + ⟪P.implicitObjGradY x y, D dx⟫_ℝ +
        (1 / 2 : ℝ) * (dx.ofLp ⬝ᵥ (Q *ᵥ dx.ofLp)) := rfl
@[simp] theorem implicitSubproblemObj_zero (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hD0 : D 0 = 0) (Q : Matrix (Fin n) (Fin n) ℝ) :
    P.implicitSubproblemObj x y D Q 0 = 0 := by simp [implicitSubproblemObj_def, hD0]

/-- Scaling identity for `implicitSubproblemObj` under positively homogeneous `D`. -/
theorem implicitSubproblemObj_smul_nonneg (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (Q : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ} (dx : EuclideanSpace ℝ (Fin n))
    (hD_hom : D (τ • dx) = τ • D dx) :
    P.implicitSubproblemObj x y D Q (τ • dx) =
      τ * (⟪P.implicitObjGradX x y, dx⟫_ℝ + ⟪P.implicitObjGradY x y, D dx⟫_ℝ) +
        (1 / 2 : ℝ) * τ ^ 2 * (dx.ofLp ⬝ᵥ (Q *ᵥ dx.ofLp)) := by
  rw [implicitSubproblemObj_def, hD_hom, real_inner_smul_right, real_inner_smul_right]
  have hq : (τ • dx).ofLp ⬝ᵥ (Q *ᵥ (τ • dx).ofLp) = τ ^ 2 * (dx.ofLp ⬝ᵥ (Q *ᵥ dx.ofLp)) := by
    change (τ • dx.ofLp) ⬝ᵥ (Q *ᵥ (τ • dx.ofLp)) = _
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul]; simp only [smul_eq_mul]; ring
  rw [hq]; ring

/-- Global optimality predicate for the direction-finding subproblem over `x + dx ∈ P.upperSet`. -/
def IsImplicitSubproblemOpt (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Q : Matrix (Fin n) (Fin n) ℝ) (dxStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  x + dxStar ∈ P.upperSet ∧ ∀ dx, x + dx ∈ P.upperSet →
    P.implicitSubproblemObj x y D Q dxStar ≤ P.implicitSubproblemObj x y D Q dx
theorem isImplicitSubproblemOpt_def (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (dxStar : EuclideanSpace ℝ (Fin n)) : P.IsImplicitSubproblemOpt x y D Q dxStar ↔
      x + dxStar ∈ P.upperSet ∧ ∀ dx, x + dx ∈ P.upperSet →
        P.implicitSubproblemObj x y D Q dxStar ≤ P.implicitSubproblemObj x y D Q dx := Iff.rfl
@[simp, grind =] theorem isImplicitSubproblemOpt_iff {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Q : Matrix (Fin n) (Fin n) ℝ} {dxStar : EuclideanSpace ℝ (Fin n)} :
    P.IsImplicitSubproblemOpt x y D Q dxStar ↔ x + dxStar ∈ P.upperSet ∧
      ∀ dx, x + dx ∈ P.upperSet →
        P.implicitSubproblemObj x y D Q dxStar ≤ P.implicitSubproblemObj x y D Q dx := Iff.rfl

section SubproblemOptAPI
variable {P} {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
  {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {Q : Matrix (Fin n) (Fin n) ℝ} {dxStar dx : EuclideanSpace ℝ (Fin n)}
theorem IsImplicitSubproblemOpt.mem_upperSet (h : P.IsImplicitSubproblemOpt x y D Q dxStar) :
    x + dxStar ∈ P.upperSet := h.1
theorem IsImplicitSubproblemOpt.le_of_mem (h : P.IsImplicitSubproblemOpt x y D Q dxStar)
    (hdx : x + dx ∈ P.upperSet) :
    P.implicitSubproblemObj x y D Q dxStar ≤ P.implicitSubproblemObj x y D Q dx := h.2 dx hdx
end SubproblemOptAPI

/-- Existence of a globally optimal search direction for the direction-finding subproblem whenever
`P.upperSet` is closed with `x ∈ P.upperSet`, `Q.PosDef`, and `D` is globally `K`-Lipschitz
with `D 0 = 0`. -/
theorem exists_isImplicitSubproblemOpt_of_posDef {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Q : Matrix (Fin n) (Fin n) ℝ} {K : ℝ≥0} (hx : x ∈ P.upperSet)
    (hclosed : IsClosed P.upperSet) (hQ : Q.PosDef) (hD_lip : LipschitzWith K D)
    (hD0 : D 0 = 0) :
    ∃ dxStar, P.IsImplicitSubproblemOpt x y D Q dxStar := by
  let gx := P.implicitObjGradX x y; let gy := P.implicitObjGradY x y
  have hcont_q : Continuous fun dx : EuclideanSpace ℝ (Fin n) ↦ dx.ofLp ⬝ᵥ (Q *ᵥ dx.ofLp) := by
    change Continuous fun dx : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, dx i * ∑ j : Fin n, Q i j * dx j
    exact continuous_finsetSum _ fun i _ ↦ (PiLp.continuous_apply 2 _ i).mul
      (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (PiLp.continuous_apply 2 _ j))
  have hcont : Continuous (P.implicitSubproblemObj x y D Q) :=
    ((continuous_const.inner continuous_id).add
      (continuous_const.inner hD_lip.continuous)).add (continuous_const.mul hcont_q)
  obtain ⟨μ, hμ, hray⟩ := Optimization.exists_pos_le_dotProduct_mulVec_of_posDef hQ
  let R : ℝ := 2 * (‖gx‖ + (K : ℝ) * ‖gy‖) / μ + 1
  have hR : 0 ≤ R := by positivity
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {dx | x + dx ∈ P.upperSet} ∩ {dx | P.implicitSubproblemObj x y D Q dx ≤ 0}
  have hS_sub : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    intro dx ⟨_, hdx0⟩; rw [Metric.mem_closedBall, dist_zero_right]
    have hD_norm : ‖D dx‖ ≤ (K : ℝ) * ‖dx‖ := by
      simpa [hD0, dist_zero_right] using lipschitzWith_iff_dist_le_mul.1 hD_lip dx 0
    have hlin : -(‖gx‖ + (K : ℝ) * ‖gy‖) * ‖dx‖ ≤ ⟪gx, dx⟫_ℝ + ⟪gy, D dx⟫_ℝ := by
      have h1 := abs_real_inner_le_norm gx dx
      have h2 := (abs_real_inner_le_norm gy (D dx)).trans
        (mul_le_mul_of_nonneg_left hD_norm (norm_nonneg _))
      rw [abs_le] at h1 h2; linarith
    have hquad : μ * ‖dx‖ ^ 2 ≤ dx.ofLp ⬝ᵥ (Q *ᵥ dx.ofLp) := by
      have hsq : dx.ofLp ⬝ᵥ dx.ofLp = ‖dx‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq]
      simpa [hsq] using hray dx.ofLp
    have hineq : (μ / 2) * ‖dx‖ ^ 2 ≤ (‖gx‖ + (K : ℝ) * ‖gy‖) * ‖dx‖ := by
      have hobj : P.implicitSubproblemObj x y D Q dx ≤ 0 := hdx0
      rw [implicitSubproblemObj_def] at hobj; nlinarith
    rcases eq_or_lt_of_le (norm_nonneg dx) with h0 | hpos
    · linarith [hR]
    · have h1 : (μ / 2) * ‖dx‖ ≤ ‖gx‖ + (K : ℝ) * ‖gy‖ :=
        le_of_mul_le_mul_right (by nlinarith) hpos
      have h2 : ‖dx‖ ≤ 2 * (‖gx‖ + (K : ℝ) * ‖gy‖) / μ := by rw [le_div_iff₀ hμ]; linarith
      linarith
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).of_isClosed_subset
      ((hclosed.preimage (continuous_const.add continuous_id)).inter
        (isClosed_le hcont continuous_const)) hS_sub
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ S :=
    ⟨by simpa using hx, by simp [implicitSubproblemObj_zero P x y hD0 Q]⟩
  obtain ⟨dxStar, hdxStar_mem, hdxStar_min⟩ :=
    hS_compact.exists_isMinOn ⟨0, h0_mem⟩ hcont.continuousOn
  refine ⟨dxStar, hdxStar_mem.1, fun dx hdx ↦ ?_⟩
  by_cases hle : P.implicitSubproblemObj x y D Q dx ≤ 0
  · exact hdxStar_min ⟨hdx, hle⟩
  · exact hdxStar_mem.2.trans (not_le.1 hle).le

/-- **Proof Problem 3(a)**: for convex `P.upperSet`, `Q.PosDef`, `D 0 = 0`, and positively
homogeneous `D`, the optimal value of the direction-finding subproblem is `0` iff `0` is a global
minimizer, and in that case `0` is the unique global minimizer. -/
theorem isImplicitSubproblemOpt_zero_iff_and_unique {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hx : x ∈ P.upperSet) (hconv : Convex ℝ P.upperSet)
    (hQ : Q.PosDef) (hD0 : D 0 = 0)
    (hD_hom : ∀ (τ : ℝ), 0 < τ → ∀ d, D (τ • d) = τ • D d) :
    ((∀ dx, x + dx ∈ P.upperSet → 0 ≤ P.implicitSubproblemObj x y D Q dx) ↔
        P.IsImplicitSubproblemOpt x y D Q 0) ∧
      (∀ dxStar, P.IsImplicitSubproblemOpt x y D Q 0 →
        P.IsImplicitSubproblemOpt x y D Q dxStar → dxStar = 0) := by
  have hiff : (∀ dx, x + dx ∈ P.upperSet → 0 ≤ P.implicitSubproblemObj x y D Q dx) ↔
      P.IsImplicitSubproblemOpt x y D Q 0 := by
    rw [isImplicitSubproblemOpt_iff, implicitSubproblemObj_zero P x y hD0 Q]
    exact ⟨fun h ↦ ⟨by rw [add_zero]; exact hx, h⟩, fun ⟨_, h⟩ ↦ h⟩
  refine ⟨hiff, fun dxStar h0 hStar ↦ ?_⟩
  by_contra hne
  have hq_pos : 0 < dxStar.ofLp ⬝ᵥ (Q *ᵥ dxStar.ofLp) := by
    simpa using hQ.dotProduct_mulVec_pos fun h ↦ hne (WithLp.ofLp_injective 2 h)
  have hval0 : P.implicitSubproblemObj x y D Q dxStar ≤ 0 := by
    simpa [implicitSubproblemObj_zero P x y hD0 Q] using
      hStar.le_of_mem (dx := 0) (by rw [add_zero]; exact hx)
  let L0 := ⟪P.implicitObjGradX x y, dxStar⟫_ℝ + ⟪P.implicitObjGradY x y, D dxStar⟫_ℝ
  have hlin_neg : L0 < 0 := by rw [implicitSubproblemObj_def] at hval0; dsimp only [L0]; linarith
  let q0 := dxStar.ofLp ⬝ᵥ (Q *ᵥ dxStar.ofLp)
  let τ : ℝ := min (1 / 2) ((-L0) / q0)
  have hτ_pos : 0 < τ := lt_min (by norm_num) (div_pos (neg_pos.2 hlin_neg) hq_pos)
  have hmem_τ : x + τ • dxStar ∈ P.upperSet := by
    have hcomb : (1 - τ) • x + τ • (x + dxStar) = x + τ • dxStar := by
      rw [sub_smul, one_smul, smul_add]; abel
    rw [← hcomb]; exact hconv hx hStar.mem_upperSet
      (sub_nonneg.2 ((min_le_left _ _).trans (by norm_num))) hτ_pos.le (sub_add_cancel 1 τ)
  have hval_τ : P.implicitSubproblemObj x y D Q (τ • dxStar) < 0 := by
    rw [P.implicitSubproblemObj_smul_nonneg x y Q dxStar (hD_hom τ hτ_pos dxStar)]
    have hmul : τ * q0 ≤ -L0 := (le_div_iff₀ hq_pos).1 (min_le_right _ _)
    change τ * L0 + (1 / 2 : ℝ) * τ ^ 2 * q0 < 0; nlinarith
  linarith [show 0 ≤ P.implicitSubproblemObj x y D Q (τ • dxStar) by
    simpa [implicitSubproblemObj_zero P x y hD0 Q] using h0.le_of_mem hmem_τ]

/-- **Proof Problem 3(b) and Proposition 6.3.2**: for convex `P.upperSet` (`x ∈ P.upperSet`,
`P.IsFeasible x y`), `Q.PosDef`, and continuous positively homogeneous `D` (`D 0 = 0`),
`P.IsImplicitStationary x y D ↔ P.IsImplicitSubproblemOpt x y D Q 0`. -/
theorem isImplicitStationary_iff_isImplicitSubproblemOpt_zero
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hfeas : P.IsFeasible x y) (hconv : Convex ℝ P.upperSet)
    (hQ : Q.PosDef) (hD_cont : Continuous D) (hD0 : D 0 = 0)
    (hD_hom : ∀ (τ : ℝ), 0 < τ → ∀ d, D (τ • d) = τ • D d) :
    P.IsImplicitStationary x y D ↔ P.IsImplicitSubproblemOpt x y D Q 0 := by
  have hx := hfeas.mem_upperSet
  rw [isImplicitStationary_iff, isImplicitSubproblemOpt_iff, implicitSubproblemObj_zero P x y hD0 Q]
  constructor
  · rintro ⟨_, hstat⟩; refine ⟨by simpa using hx, fun dx hdx ↦ ?_⟩
    have hlin := hstat dx (by
      simpa [add_sub_cancel_left] using
        VariationalAnalysis.sub_mem_posTangentConeAt_of_convex hconv hx hdx)
    have hq : 0 ≤ dx.ofLp ⬝ᵥ (Q *ᵥ dx.ofLp) := by
      simpa using hQ.posSemidef.dotProduct_mulVec_nonneg dx.ofLp
    rw [implicitSubproblemObj_def]; linarith
  · rintro ⟨_, hopt⟩; refine ⟨hfeas, ?_⟩
    have hray : ∀ z ∈ P.upperSet, ∀ t : ℝ, 0 ≤ t →
        0 ≤ ⟪P.implicitObjGradX x y, t • (z - x)⟫_ℝ +
          ⟪P.implicitObjGradY x y, D (t • (z - x))⟫_ℝ := by
      intro z hz t ht; rcases ht.eq_or_lt with rfl | htpos
      · simp [hD0]
      · have hdir : ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
            0 ≤ ⟪P.implicitObjGradX x y, z - x⟫_ℝ + ⟪P.implicitObjGradY x y, D (z - x)⟫_ℝ +
              (τ / 2) * ((z - x).ofLp ⬝ᵥ (Q *ᵥ (z - x).ofLp)) := by
          intro τ ⟨hτ0, hτ1⟩
          have hmem : x + τ • (z - x) ∈ P.upperSet := by
            have hcomb : (1 - τ) • x + τ • z = x + τ • (z - x) := by
              rw [sub_smul, one_smul, smul_sub]; abel
            rw [← hcomb]; exact hconv hx hz (sub_nonneg.2 hτ1.le) hτ0.le (sub_add_cancel 1 τ)
          have hval := hopt (τ • (z - x)) hmem
          rw [P.implicitSubproblemObj_smul_nonneg x y Q (z - x) (hD_hom τ hτ0 (z - x))] at hval
          exact nonneg_of_mul_nonneg_right (by linarith) hτ0
        have hcont : Continuous (fun τ : ℝ ↦ ⟪P.implicitObjGradX x y, z - x⟫_ℝ +
            ⟪P.implicitObjGradY x y, D (z - x)⟫_ℝ +
            (τ / 2) * ((z - x).ofLp ⬝ᵥ (Q *ᵥ (z - x).ofLp))) :=
          continuous_const.add ((continuous_id.div_const 2).mul continuous_const)
        have hbase : 0 ≤ ⟪P.implicitObjGradX x y, z - x⟫_ℝ +
            ⟪P.implicitObjGradY x y, D (z - x)⟫_ℝ :=
          ge_of_tendsto (by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
            (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hdir)
        rw [hD_hom t htpos (z - x), real_inner_smul_right, real_inner_smul_right]; nlinarith
    have hclos : closure {v : EuclideanSpace ℝ (Fin n) |
          ∃ t : ℝ, 0 ≤ t ∧ ∃ z ∈ P.upperSet, v = t • (z - x)} ⊆
        {dx : EuclideanSpace ℝ (Fin n) |
          0 ≤ ⟪P.implicitObjGradX x y, dx⟫_ℝ + ⟪P.implicitObjGradY x y, D dx⟫_ℝ} :=
      closure_minimal (by rintro _ ⟨t, ht, z, hz, rfl⟩; exact hray z hz t ht)
        (isClosed_le continuous_const
          ((continuous_const.inner continuous_id).add (continuous_const.inner hD_cont)))
    rwa [← VariationalAnalysis.posTangentConeAt_eq_closure_cone_of_convex hconv hx] at hclos

/-- Corollary (Proposition 6.3.2 & Practice T/F (vi)): if any feasible step `x + dx ∈ P.upperSet`
yields a strictly negative subproblem value (`P.implicitSubproblemObj x y D Q dx < 0`) with
`Q.PosDef`, then `dx` is a strict descent direction and `(x, y)` is NOT stationary. -/
theorem not_isImplicitStationary_of_implicitSubproblemObj_lt_zero
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hfeas : P.IsFeasible x y) (hconv : Convex ℝ P.upperSet)
    (hQ : Q.PosDef) (hD_cont : Continuous D) (hD0 : D 0 = 0)
    (hD_hom : ∀ (τ : ℝ), 0 < τ → ∀ d, D (τ • d) = τ • D d)
    {dx : EuclideanSpace ℝ (Fin n)} (hdx : x + dx ∈ P.upperSet)
    (hlt : P.implicitSubproblemObj x y D Q dx < 0) :
    (⟪P.implicitObjGradX x y, dx⟫_ℝ + ⟪P.implicitObjGradY x y, D dx⟫_ℝ < 0) ∧
      ¬ P.IsImplicitStationary x y D := by
  have hq : 0 ≤ dx.ofLp ⬝ᵥ (Q *ᵥ dx.ofLp) := by
    simpa using hQ.posSemidef.dotProduct_mulVec_nonneg dx.ofLp
  have hlin : ⟪P.implicitObjGradX x y, dx⟫_ℝ + ⟪P.implicitObjGradY x y, D dx⟫_ℝ < 0 := by
    rw [implicitSubproblemObj_def] at hlt; linarith
  refine ⟨hlin, fun hstat ↦ ?_⟩
  have hopt0 := (P.isImplicitStationary_iff_isImplicitSubproblemOpt_zero hfeas hconv hQ
    hD_cont hD0 hD_hom).1 hstat
  linarith [show 0 ≤ P.implicitSubproblemObj x y D Q dx by
    simpa [implicitSubproblemObj_zero P x y hD0 Q] using hopt0.le_of_mem hdx]

/-- Fréchet-differentiable upgrade (Practice T/F (v)): when `D = (L : E →L[ℝ] F)` is linear and
`Q.PosDef`, `P.implicitSubproblemObj x y L Q` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_implicitSubproblemObj_of_linear (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    StrictConvexOn ℝ Set.univ (P.implicitSubproblemObj x y L Q) := by
  let gx := P.implicitObjGradX x y; let gy := P.implicitObjGradY x y
  let g_eff : Fin n → ℝ := fun i ↦ gx i + ⟪gy, L (EuclideanSpace.single i (1 : ℝ))⟫_ℝ
  have hqp : ∀ dx : EuclideanSpace ℝ (Fin n),
      P.implicitSubproblemObj x y L Q dx = Optimization.qpObj Q g_eff dx.ofLp := fun dx ↦ by
    rw [implicitSubproblemObj_def, Optimization.qpObj_def]
    have hdx_eq : dx = ∑ i : Fin n, dx i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hlin : ⟪gx, dx⟫_ℝ + ⟪gy, L dx⟫_ℝ = g_eff ⬝ᵥ dx.ofLp := by
      conv_lhs => rw [hdx_eq, inner_sum, map_sum, inner_sum]
      simp only [map_smul, real_inner_smul_right, dotProduct, g_eff]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show ⟪gx, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = gx i by
        simp [EuclideanSpace.inner_single_right]]; ring
    rw [hlin]
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  have hsc := (Optimization.strictConvexOn_qpObj_of_posDef hQ g_eff).2
    (Set.mem_univ u.ofLp) (Set.mem_univ v.ofLp) (fun h ↦ huv (WithLp.ofLp_injective 2 h)) ha hb hab
  simpa [hqp, smul_eq_mul] using hsc
end DirectionSubproblem
end VIMPECProblem

private lemma compProblem3_gradX_zero : compProblem3VI.implicitObjGradX 0 0 = 0 := by
  rw [VIMPECProblem.implicitObjGradX_apply]
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hfd : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 1) ↦ (x' 0) ^ 2)
      ((2 • p0 0 ^ (2 - 1)) • p0) 0 := p0.hasFDerivAt.pow 2
  have hfd0 : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 1) ↦ compProblem3VI.obj x' 0)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) 0) 0 := by
    have heq : (fun x' : EuclideanSpace ℝ (Fin 1) ↦ compProblem3VI.obj x' 0) =
        fun x' : EuclideanSpace ℝ (Fin 1) ↦ (x' 0) ^ 2 := by
      ext x'; change (x' 0) ^ 2 - (0 : ℝ) = _; rw [sub_zero]
    rw [heq]; convert hfd using 1; ext z; simp [p0]
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd0).gradient

private lemma compProblem3_gradY_neg_one :
    compProblem3VI.implicitObjGradY 0 0 = WithLp.toLp 2 ![-1] := by
  rw [VIMPECProblem.implicitObjGradY_apply]
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hfd : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 1) ↦ compProblem3VI.obj 0 y')
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 ![-1])) 0 := by
    have heq : (fun y' : EuclideanSpace ℝ (Fin 1) ↦ compProblem3VI.obj 0 y') =
        fun y' : EuclideanSpace ℝ (Fin 1) ↦ -(y' 0) := by
      ext y'; change ((0 : EuclideanSpace ℝ (Fin 1)) 0) ^ 2 - y' 0 = _; simp
    rw [heq]; refine (-p0).hasFDerivAt.congr_fderiv ?_
    ext z; simp [p0, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

private lemma compProblem3_subproblemObj_eq (dx : EuclideanSpace ℝ (Fin 1)) :
    compProblem3VI.implicitSubproblemObj 0 0
      (fun d ↦ WithLp.toLp 2 ![max (d 0) 0]) (Matrix.of ![![2]]) dx =
      -max 0 (dx 0) + (dx 0) ^ 2 := by
  rw [VIMPECProblem.implicitSubproblemObj_def, compProblem3_gradX_zero,
    compProblem3_gradY_neg_one, inner_zero_left, zero_add, PiLp.inner_apply, Fin.sum_univ_one]
  simp only [dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
    RCLike.inner_apply, conj_trivial]
  change max (dx 0) 0 * (-1) + (1 / 2 : ℝ) * (dx 0 * (2 * dx 0)) = -max 0 (dx 0) + (dx 0) ^ 2
  rw [max_comm]; ring

/-- **Practice T/F (v) counterexample**: on `compProblem3VI` at `(0, 0)` with `Q = ![![2]]` and
directional derivative `D dx = ![max (dx 0) 0]`, `implicitSubproblemObj` is NOT convex on
`{dx | 0 + dx ∈ compProblem3VI.upperSet}` (violating Jensen at `(-1/4, 1/4)`). -/
theorem not_convexOn_implicitSubproblemObj_compProblem3VI :
    let D : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun dx ↦ WithLp.toLp 2 ![max (dx 0) 0]
    let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    ¬ ConvexOn ℝ {dx : EuclideanSpace ℝ (Fin 1) |
        (0 : EuclideanSpace ℝ (Fin 1)) + dx ∈ compProblem3VI.upperSet}
      (compProblem3VI.implicitSubproblemObj 0 0 D Q) := by
  intro D Q hconv
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1 / 4]
  let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 4]
  have hu_mem : u ∈ {dx : EuclideanSpace ℝ (Fin 1) |
      (0 : EuclideanSpace ℝ (Fin 1)) + dx ∈ compProblem3VI.upperSet} := by
    change (((0 : EuclideanSpace ℝ (Fin 1)) + u) 0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num [u]
  have hv_mem : v ∈ {dx : EuclideanSpace ℝ (Fin 1) |
      (0 : EuclideanSpace ℝ (Fin 1)) + dx ∈ compProblem3VI.upperSet} := by
    change (((0 : EuclideanSpace ℝ (Fin 1)) + v) 0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num [v]
  have hj := hconv.2 hu_mem hv_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = 0 by ext i; fin_cases i; simp [u, v]; norm_num,
    compProblem3_subproblemObj_eq 0, compProblem3_subproblemObj_eq u,
    compProblem3_subproblemObj_eq v] at hj
  simp only [PiLp.zero_apply, smul_eq_mul, u, v] at hj
  norm_num [max_eq_left, max_eq_right] at hj

namespace VIMPECProblem

/-! ### 3. Equilibrium-Path Armijo Line Search (Subsection 5.4) -/
section ArmijoLineSearch
variable {n m : ℕ} (P : VIMPECProblem n m)

/-- **Subsection 5.4 (Equilibrium-path Armijo line search)**: along
`(x + r • dx, yHat (x + r • dx))`, if `x, x + dx ∈ P.upperSet` (`Convex ℝ P.upperSet`), `yHat` maps
`V ∩ P.upperSet` into `P.solSet`, `HasRightDirDerivAt yHat D x`, `P.obj` is differentiable at
`(x, yHat x)`, `Q.PosSemidef`, and `P.implicitSubproblemObj x (yHat x) D Q dx < 0`, there exists
`m_arm : ℕ` (`r = β_step ^ m_arm`) preserving `P.IsFeasible` and satisfying Armijo decrease. -/
theorem implicit_equilibrium_path_feasible_and_armijo
    {x dx : EuclideanSpace ℝ (Fin n)} {yHat D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {K : ℝ≥0} {V : Set (EuclideanSpace ℝ (Fin n))} {Q : Matrix (Fin n) (Fin n) ℝ} {σ_arm β_step : ℝ}
    (hx : x ∈ P.upperSet) (hconv : Convex ℝ P.upperSet) (hdx : x + dx ∈ P.upperSet)
    (hV : V ∈ 𝓝 x) (hlip : LipschitzOnWith K yHat V)
    (hsol : ∀ ξ ∈ V ∩ P.upperSet, yHat ξ ∈ P.solSet ξ)
    (hD : Optimization.HasRightDirDerivAt yHat D x)
    (hf : DifferentiableAt ℝ
      (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ P.obj u.1 u.2) (x, yHat x))
    (hQ : Q.PosSemidef) (hdesc : P.implicitSubproblemObj x (yHat x) D Q dx < 0)
    (hσ : σ_arm ∈ Set.Ioo (0 : ℝ) 1) (hβ : β_step ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ m_arm : ℕ, let r := β_step ^ m_arm
      r ∈ Set.Ioc (0 : ℝ) 1 ∧ (x + r • dx ∈ V ∩ P.upperSet) ∧
        P.IsFeasible (x + r • dx) (yHat (x + r • dx)) ∧
        P.obj (x + r • dx) (yHat (x + r • dx)) ≤ P.obj x (yHat x) + σ_arm * r *
          (⟪P.implicitObjGradX x (yHat x), dx⟫_ℝ + ⟪P.implicitObjGradY x (yHat x), D dx⟫_ℝ) ∧
        P.obj (x + r • dx) (yHat (x + r • dx)) < P.obj x (yHat x) := by
  have hq : 0 ≤ dx.ofLp ⬝ᵥ (Q *ᵥ dx.ofLp) := by simpa using hQ.dotProduct_mulVec_nonneg dx.ofLp
  let gdir := ⟪P.implicitObjGradX x (yHat x), dx⟫_ℝ + ⟪P.implicitObjGradY x (yHat x), D dx⟫_ℝ
  have hgdir : gdir < 0 := by rw [implicitSubproblemObj_def] at hdesc; dsimp only [gdir]; linarith
  have hslope : Tendsto (fun t : ℝ ↦
      t⁻¹ * (P.obj (x + t • dx) (yHat (x + t • dx)) - P.obj x (yHat x)))
      (𝓝[>] (0 : ℝ)) (𝓝 gdir) := by
    simpa [smul_eq_mul, gdir] using P.hasRightDirDerivAt_reducedObj hf hV hlip hD dx
  have hpow0 : Tendsto (fun m : ℕ ↦ β_step ^ m) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hβ.1.le hβ.2,
      .of_forall fun m ↦ pow_pos hβ.1 m⟩
  have hline : Tendsto (fun t : ℝ ↦ x + t • dx) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := x)).add (ht0.smul_const dx)
  have hV_ev : ∀ᶠ m : ℕ in atTop, x + (β_step ^ m) • dx ∈ V := (hline.comp hpow0).eventually hV
  have harm_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ * (P.obj (x + t • dx) (yHat (x + t • dx)) - P.obj x (yHat x)) < σ_arm * gdir :=
    hslope.eventually (gt_mem_nhds (by nlinarith [hσ.2, hgdir]))
  obtain ⟨m_arm, hm_V, hm_arm⟩ := (hV_ev.and (hpow0.eventually harm_ev)).exists
  let r := β_step ^ m_arm; have hr_pos : 0 < r := pow_pos hβ.1 m_arm
  have hr_le : r ≤ 1 := pow_le_one₀ hβ.1.le hβ.2.le
  have hr_up : x + r • dx ∈ P.upperSet := by
    rw [show x + r • dx = (1 - r) • x + r • (x + dx) by rw [sub_smul, one_smul, smul_add]; abel]
    exact hconv hx hdx (sub_nonneg.2 hr_le) hr_pos.le (sub_add_cancel 1 r)
  have hm_lt : P.obj (x + r • dx) (yHat (x + r • dx)) - P.obj x (yHat x) < σ_arm * r * gdir := by
    rw [show P.obj (x + r • dx) (yHat (x + r • dx)) - P.obj x (yHat x) =
      r * (r⁻¹ * (P.obj (x + r • dx) (yHat (x + r • dx)) - P.obj x (yHat x))) by
      field_simp [hr_pos.ne']]
    nlinarith [mul_lt_mul_of_pos_left hm_arm hr_pos]
  exact ⟨m_arm, ⟨hr_pos, hr_le⟩, ⟨hm_V, hr_up⟩, P.isFeasible_iff_mem_solSet.2
    ⟨hr_up, hsol _ ⟨hm_V, hr_up⟩⟩, by linarith,
    by linarith [mul_neg_of_pos_of_neg (mul_pos hσ.1 hr_pos) hgdir]⟩
end ArmijoLineSearch
end VIMPECProblem

/-! ### 4. Polyhedral Uniform Step Lemma (Lemma 6.3.3) and Convergence (Theorem 6.3.4) -/
section ConvergenceTheory

/-- **Lemma 6.3.3 / Proof Problem 4(a) / Practice T/F (ix)**: if `X` is a convex polyhedron in a
real normed space `E`, `xBar ∈ X`, and `d ∈ posTangentConeAt X xBar`, there exist `εBar > 0` and
`δ > 0` such that `y + ε • d ∈ X` for all `ε ∈ [0, εBar]` and `y ∈ X` with `‖y - xBar‖ ≤ δ`. -/
theorem exists_uniform_step_of_mem_posTangentConeAt_polyhedron
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hX : TauCeti.IsConvexPolyhedron X) {xBar d : E}
    (hxBar : xBar ∈ X) (hd : d ∈ posTangentConeAt X xBar) :
    ∃ εBar > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ ε ∈ Set.Icc (0 : ℝ) εBar, ∀ y ∈ X, ‖y - xBar‖ ≤ δ → y + ε • d ∈ X := by
  classical
  obtain ⟨k, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.1 hX
  rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos_eventually.1 hd with
    ⟨h, w, hhpos, _, hw, hmem⟩
  have hlin : ∀ (i : Fin k) (y : E) (t : ℝ), g i (y + t • d) = g i y + t * (g i).contLinear d :=
    fun i y t ↦ by
      have hv := (g i).contLinear_apply_vsub (y + t • d) y
      rw [vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left, map_smul, smul_eq_mul] at hv; linarith
  have hd_active : ∀ i : Fin k, g i xBar = 0 → (g i).contLinear d ≤ 0 := fun i hi ↦ by
    refine le_of_tendsto (f := fun q ↦ (g i).contLinear (w q))
      ((g i).contLinear.continuous.continuousAt.tendsto.comp hw) ?_
    filter_upwards [hmem] with q hq; have hqi := hq i
    have hv := (g i).contLinear_apply_vsub (xBar + h q • w q) xBar
    rw [vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left, map_smul, smul_eq_mul, hi, sub_zero] at hv
    exact nonpos_of_mul_nonpos_right (by linarith) (hhpos q)
  have hinact : ∀ i : Fin k, g i xBar ≠ 0 → ∃ (εi : ℝ) (δi : ℝ), 0 < εi ∧ 0 < δi ∧
      ∀ (ε : ℝ), ε ∈ Set.Icc (0 : ℝ) εi → ∀ y ∈ {z | ∀ j, g j z ≤ 0},
        ‖y - xBar‖ ≤ δi → g i (y + ε • d) ≤ 0 := fun i hi ↦ by
    let ci : ℝ := -(g i xBar) / 2
    have hci : 0 < ci := by dsimp only [ci]; linarith [lt_of_le_of_ne (hxBar i) hi]
    obtain ⟨δi, hδi, hball⟩ := Metric.eventually_nhds_iff.1 <|
      (g i).continuous.continuousAt.eventually
        (gt_mem_nhds (by dsimp only [ci]; linarith [lt_of_le_of_ne (hxBar i) hi] : g i xBar < -ci))
    let εi : ℝ := if 0 < (g i).contLinear d then ci / (g i).contLinear d else 1
    refine ⟨εi, δi / 2,
      by dsimp only [εi]; split_ifs with h <;> [exact div_pos hci h; exact one_pos],
      half_pos hδi, fun ε ⟨hε0, hεle⟩ y _ hy_dist ↦ ?_⟩
    have hy_le : g i y ≤ -ci :=
      (hball (by rw [dist_eq_norm]; exact hy_dist.trans_lt (half_lt_self hδi))).le
    rw [hlin i y ε]; dsimp only [εi] at hεle
    split_ifs at hεle with hpos
    · linarith [(le_div_iff₀ hpos).1 hεle]
    · linarith [mul_nonpos_of_nonneg_of_nonpos hε0 (not_lt.1 hpos)]
  choose εi δi hεi_pos hδi_pos hstep_inact using hinact
  let εf : Fin k → ℝ := fun i ↦ if hi : g i xBar = 0 then 1 else εi i hi
  let δf : Fin k → ℝ := fun i ↦ if hi : g i xBar = 0 then 1 else δi i hi
  let εBar : ℝ := if hne : (Finset.univ : Finset (Fin k)).Nonempty then
    Finset.univ.inf' hne εf else 1
  let δ : ℝ := if hne : (Finset.univ : Finset (Fin k)).Nonempty then Finset.univ.inf' hne δf else 1
  have hεBar_pos : 0 < εBar := by
    dsimp only [εBar]; split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).2 fun i _ ↦ by
        dsimp only [εf]; split_ifs with hi <;> [exact one_pos; exact hεi_pos i hi]
    · exact one_pos
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).2 fun i _ ↦ by
        dsimp only [δf]; split_ifs with hi <;> [exact one_pos; exact hδi_pos i hi]
    · exact one_pos
  refine ⟨εBar, hεBar_pos, δ, hδ_pos, fun ε ⟨hε0, hεle⟩ y hy hy_dist i ↦ ?_⟩
  by_cases hi : g i xBar = 0
  · rw [hlin i y ε]; linarith [mul_nonpos_of_nonneg_of_nonpos hε0 (hd_active i hi), hy i]
  · have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i, Finset.mem_univ i⟩
    have h1 : εBar ≤ εf i := by
      dsimp only [εBar]; split_ifs; exact Finset.inf'_le εf (Finset.mem_univ i)
    have h2 : εf i = εi i hi := by dsimp only [εf]; split_ifs; rfl
    have h3 : δ ≤ δf i := by dsimp only [δ]; split_ifs; exact Finset.inf'_le δf (Finset.mem_univ i)
    have h4 : δf i = δi i hi := by dsimp only [δf]; split_ifs; rfl
    exact hstep_inact i hi ε ⟨hε0, by linarith⟩ y hy (hy_dist.trans (by linarith))
end ConvergenceTheory

namespace VIMPECProblem
section Convergence
variable {n m : ℕ} (P : VIMPECProblem n m)

/-- Closedness of `P.feasibleSet` when `P.upperSet` and `P.lowerSet` are closed and `P.lowerOp`
is continuous. -/
theorem isClosed_vimpecFeasibleSet (hup : IsClosed P.upperSet) (hlow : IsClosed P.lowerSet)
    (hop : Continuous fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.lowerOp u.1 u.2) : IsClosed P.feasibleSet := by
  have heq : P.feasibleSet = (P.upperSet ×ˢ P.lowerSet) ∩
      ⋂ z ∈ P.lowerSet, {u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
        0 ≤ ⟪P.lowerOp u.1 u.2, z - u.2⟫_ℝ} := by
    ext u
    simp only [mem_feasibleSet_iff, isFeasible_iff, GameTheory.isVariationalInequalitySol_iff,
      mem_inter_iff, mem_prod, mem_iInter, mem_ofPred_eq]; tauto
  rw [heq]
  exact (hup.prod hlow).inter (isClosed_biInter fun z _ ↦
    isClosed_le continuous_const (hop.inner (continuous_const.sub continuous_snd)))

private lemma hasStrictFDerivAt_reducedObj {x : EuclideanSpace ℝ (Fin n)}
    {yStarMap : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {Fstar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    (hf : HasStrictFDerivAt
      (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ P.obj u.1 u.2)
      Fstar (x, yStarMap x)) (hy : HasStrictFDerivAt yStarMap L x) :
    HasStrictFDerivAt (fun ξ ↦ P.obj ξ (yStarMap ξ))
      (Fstar.comp ((ContinuousLinearMap.id ℝ _).prod L)) x :=
  hf.comp x ((hasStrictFDerivAt_id x).prodMk hy)

private lemma eventually_norm_dirDeriv_sub_le_of_hasStrictFDerivAt
    {yStarMap : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)} (hy : HasStrictFDerivAt yStarMap L xStar) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ x in 𝓝 xStar, ∀ D, Optimization.HasRightDirDerivAt yStarMap D x →
      ∀ v, ‖D v - L v‖ ≤ η * ‖v‖ := by
  have ho := Asymptotics.isLittleO_iff.1 hy.isLittleO hη
  rw [nhds_prod_eq] at ho; obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.1 ho
  refine Filter.mem_of_superset (interior_mem_nhds.2 (Filter.inter_mem hU hV)) fun x hx D hD v ↦ ?_
  have hxV : x ∈ V := (interior_subset hx).2
  have hline : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := x)).add (ht0.smul_const v)
  have hU_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • v ∈ U :=
    hline.eventually (mem_of_superset (isOpen_interior.mem_nhds hx)
      (interior_subset.trans inter_subset_left))
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ‖t⁻¹ • (yStarMap (x + t • v) - yStarMap x) - L v‖ ≤ η * ‖v‖ := by
    filter_upwards [self_mem_nhdsWithin, hU_ev] with t (ht : 0 < t) htU
    have hp := hUV (Set.mk_mem_prod htU hxV); dsimp only [Set.mem_ofPred_eq] at hp
    rw [add_sub_cancel_left] at hp
    have hsm : t⁻¹ • (yStarMap (x + t • v) - yStarMap x) - L v =
        t⁻¹ • (yStarMap (x + t • v) - yStarMap x - L (t • v)) := by
      rw [show L v = t⁻¹ • L (t • v) by
        rw [L.map_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul], ← smul_sub]
    rw [hsm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
    exact (mul_le_mul_of_nonneg_left hp (inv_nonneg.2 ht.le)).trans_eq (by
      rw [norm_smul, Real.norm_of_nonneg ht.le]; field_simp [ht.ne'])
  exact le_of_tendsto ((hD v).sub tendsto_const_nhds).norm hbound

private lemma exists_neg_subproblem_bound
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {ySeq : ℕ → EuclideanSpace ℝ (Fin m)}
    {DSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {QSeq : ℕ → Matrix (Fin n) (Fin n) ℝ} {dxSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {yStar : EuclideanSpace ℝ (Fin m)}
    {yStarMap : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {φ : ℕ → ℕ} {mQ MQ : ℝ} {d : EuclideanSpace ℝ (Fin n)}
    (hX : TauCeti.IsConvexPolyhedron P.upperSet) (hx_lim : Tendsto (xSeq ∘ φ) atTop (𝓝 xStar))
    (hy_lim : Tendsto (ySeq ∘ φ) atTop (𝓝 yStar)) (hfeas_seq : ∀ ν, P.IsFeasible (xSeq ν) (ySeq ν))
    (hxStar_up : xStar ∈ P.upperSet) (hd_cone : d ∈ posTangentConeAt P.upperSet xStar)
    (hd_neg : ⟪P.implicitObjGradX xStar yStar, d⟫_ℝ + ⟪P.implicitObjGradY xStar yStar, L d⟫_ℝ < 0)
    (hD_sub : ∀ᶠ k in atTop, Optimization.HasRightDirDerivAt yStarMap (DSeq (φ k)) (xSeq (φ k)))
    (hmQ : 0 < mQ)
    (hQ_lb : ∀ ν (v : EuclideanSpace ℝ (Fin n)), mQ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (QSeq ν *ᵥ v.ofLp))
    (hQ_ub : ∀ ν (v : EuclideanSpace ℝ (Fin n)), v.ofLp ⬝ᵥ (QSeq ν *ᵥ v.ofLp) ≤ MQ * ‖v‖ ^ 2)
    (hopt : ∀ ν, P.IsImplicitSubproblemOpt (xSeq ν) (ySeq ν) (DSeq ν) (QSeq ν) (dxSeq ν))
    (hy_strict : HasStrictFDerivAt yStarMap L xStar)
    (hgradX_cont : ContinuousAt (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.implicitObjGradX u.1 u.2) (xStar, yStar))
    (hgradY_cont : ContinuousAt (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.implicitObjGradY u.1 u.2) (xStar, yStar)) :
    ∃ (γ0 Bdx : ℝ), 0 < γ0 ∧ 0 < Bdx ∧ (∀ᶠ k in atTop,
        ⟪P.implicitObjGradX (xSeq (φ k)) (ySeq (φ k)), dxSeq (φ k)⟫_ℝ +
          ⟪P.implicitObjGradY (xSeq (φ k)) (ySeq (φ k)), DSeq (φ k) (dxSeq (φ k))⟫_ℝ ≤ -γ0) ∧
      (∀ᶠ k in atTop, ‖dxSeq (φ k)‖ ≤ Bdx) := by
  let gxStar := P.implicitObjGradX xStar yStar; let gyStar := P.implicitObjGradY xStar yStar
  let c0 : ℝ := -(⟪gxStar, d⟫_ℝ + ⟪gyStar, L d⟫_ℝ); have hc0 : 0 < c0 := neg_pos.2 hd_neg
  have hMQ_nn : 0 ≤ MQ := nonneg_of_mul_nonneg_left (by nlinarith [hQ_lb 0 d, hQ_ub 0 d, hmQ])
    (sq_pos_of_pos (norm_pos_iff.2 fun h0 ↦ by simp [h0] at hd_neg))
  obtain ⟨εBar, hεBar, δ_poly, hδ_poly, hpoly⟩ :=
    exists_uniform_step_of_mem_posTangentConeAt_polyhedron hX hxStar_up hd_cone
  let ε : ℝ := min εBar (c0 / (2 * (MQ * ‖d‖ ^ 2 + 1)))
  have hε : 0 < ε := lt_min hεBar (div_pos hc0 (by positivity))
  have hgradX_lim := hgradX_cont.tendsto.comp (hx_lim.prodMk_nhds hy_lim)
  have hgradY_lim := hgradY_cont.tendsto.comp (hx_lim.prodMk_nhds hy_lim)
  let η0 : ℝ := min 1 (c0 / (8 * (‖d‖ + ‖gyStar‖ * ‖d‖ + 1)))
  have hη0 : 0 < η0 := lt_min one_pos (div_pos hc0 (by positivity))
  have hD_unif0 := eventually_norm_dirDeriv_sub_le_of_hasStrictFDerivAt hy_strict hη0
  have hD_unif1 := eventually_norm_dirDeriv_sub_le_of_hasStrictFDerivAt hy_strict one_pos
  have hgx_close := (tendsto_iff_norm_sub_tendsto_zero.1 hgradX_lim).eventually
    (gt_mem_nhds hη0) |>.mono fun _ h ↦ h.le
  have hgy_close : ∀ᶠ k in atTop, ‖P.implicitObjGradY (xSeq (φ k)) (ySeq (φ k)) - gyStar‖ ≤
      min 1 (c0 / (8 * ((‖L‖ + 1) * ‖d‖ + 1))) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hgradY_lim).eventually
      (gt_mem_nhds (lt_min one_pos (div_pos hc0 (by positivity)))) |>.mono fun _ h ↦ h.le
  have hx_poly := (tendsto_iff_norm_sub_tendsto_zero.1 hx_lim).eventually
    (gt_mem_nhds hδ_poly) |>.mono fun _ h ↦ h.le
  let γ0 : ℝ := ε * (c0 / 4); have hγ0 : 0 < γ0 := mul_pos hε (by positivity)
  have hsub_ev : ∀ᶠ k in atTop, P.implicitSubproblemObj (xSeq (φ k)) (ySeq (φ k))
      (DSeq (φ k)) (QSeq (φ k)) (dxSeq (φ k)) ≤ -γ0 := by
    filter_upwards [hx_poly, hD_sub, hx_lim.eventually hD_unif0, hx_lim.eventually hD_unif1,
      hgx_close, hgy_close] with k hk_poly hk_D hk_u0 hk_u1 hk_gx hk_gy
    have hopt_k := (hopt (φ k)).le_of_mem
      (hpoly ε ⟨hε.le, min_le_left _ _⟩ (xSeq (φ k)) (hfeas_seq (φ k)).mem_upperSet hk_poly)
    rw [P.implicitSubproblemObj_smul_nonneg _ _ _ d (hk_D.map_smul_nonneg hε.le d)] at hopt_k
    have hD_err : ‖DSeq (φ k) d - L d‖ ≤ η0 * ‖d‖ := hk_u0 (DSeq (φ k)) hk_D d
    have hD_bd : ‖DSeq (φ k) d‖ ≤ (‖L‖ + 1) * ‖d‖ := by
      calc ‖DSeq (φ k) d‖ = ‖(DSeq (φ k) d - L d) + L d‖ := by abel_nf
        _ ≤ ‖DSeq (φ k) d - L d‖ + ‖L d‖ := norm_add_le _ _
        _ ≤ 1 * ‖d‖ + ‖L‖ * ‖d‖ := add_le_add (hk_u1 (DSeq (φ k)) hk_D d) (L.le_opNorm d)
        _ = (‖L‖ + 1) * ‖d‖ := by ring
    have hlin_k : ⟪P.implicitObjGradX (xSeq (φ k)) (ySeq (φ k)), d⟫_ℝ +
        ⟪P.implicitObjGradY (xSeq (φ k)) (ySeq (φ k)), DSeq (φ k) d⟫_ℝ ≤ -(c0 / 2) := by
      have hx_e := (abs_real_inner_le_norm (P.implicitObjGradX (xSeq (φ k)) (ySeq (φ k)) - gxStar)
        d).trans <| (mul_le_mul_of_nonneg_right hk_gx (norm_nonneg _)).trans <|
          mul_min_div_le (norm_nonneg d) hc0.le (by norm_num)
            (by linarith [mul_nonneg (norm_nonneg gyStar) (norm_nonneg d)] :
              ‖d‖ ≤ ‖d‖ + ‖gyStar‖ * ‖d‖ + 1) (by positivity)
      have hy_e1 := (abs_real_inner_le_norm (P.implicitObjGradY (xSeq (φ k)) (ySeq (φ k)) - gyStar)
        (DSeq (φ k) d)).trans <| (mul_le_mul hk_gy hD_bd (norm_nonneg _)
          (by positivity)).trans <| mul_min_div_le (by positivity) hc0.le (by norm_num)
            (le_add_of_nonneg_right zero_le_one) (by positivity)
      have hy_e2 : |⟪gyStar, DSeq (φ k) d - L d⟫_ℝ| ≤ c0 / 8 := by
        refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hD_err
          (norm_nonneg _)).trans ?_)
        rw [← mul_assoc, mul_comm ‖gyStar‖ η0, mul_assoc]
        exact mul_min_div_le (mul_nonneg (norm_nonneg gyStar) (norm_nonneg d)) hc0.le (by norm_num)
          (by linarith [norm_nonneg d] : ‖gyStar‖ * ‖d‖ ≤ ‖d‖ + ‖gyStar‖ * ‖d‖ + 1)
          (by positivity)
      have hsplit : ⟪P.implicitObjGradX (xSeq (φ k)) (ySeq (φ k)), d⟫_ℝ +
          ⟪P.implicitObjGradY (xSeq (φ k)) (ySeq (φ k)), DSeq (φ k) d⟫_ℝ =
          -c0 + ⟪P.implicitObjGradX (xSeq (φ k)) (ySeq (φ k)) - gxStar, d⟫_ℝ +
            ⟪P.implicitObjGradY (xSeq (φ k)) (ySeq (φ k)) - gyStar, DSeq (φ k) d⟫_ℝ +
            ⟪gyStar, DSeq (φ k) d - L d⟫_ℝ := by
        rw [inner_sub_left, inner_sub_left, inner_sub_right]; dsimp only [c0]; ring
      rw [abs_le] at hx_e hy_e1 hy_e2; linarith
    have hq_k : (1 / 2 : ℝ) * ε ^ 2 * (d.ofLp ⬝ᵥ (QSeq (φ k) *ᵥ d.ofLp)) ≤ ε * (c0 / 4) := by
      have hq2 : ε * (MQ * ‖d‖ ^ 2) ≤ c0 / 2 := by
        have h2 := mul_le_mul_of_nonneg_left (min_le_right εBar (c0 / (2 * (MQ * ‖d‖ ^ 2 + 1))))
          (by positivity : 0 ≤ MQ * ‖d‖ ^ 2)
        have h3 : (MQ * ‖d‖ ^ 2) * (c0 / (2 * (MQ * ‖d‖ ^ 2 + 1))) ≤ c0 / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith [hc0]
        rw [mul_comm]; exact h2.trans h3
      have h_inner : (1 / 2 : ℝ) * ε * (d.ofLp ⬝ᵥ (QSeq (φ k) *ᵥ d.ofLp)) ≤ c0 / 4 := by
        nlinarith [mul_le_mul_of_nonneg_left (hQ_ub (φ k) d) hε.le]
      nlinarith [mul_le_mul_of_nonneg_left h_inner hε.le]
    dsimp only [γ0]; nlinarith [mul_le_mul_of_nonneg_left hlin_k hε.le]
  have hlin_neg_ev : ∀ᶠ k in atTop,
      ⟪P.implicitObjGradX (xSeq (φ k)) (ySeq (φ k)), dxSeq (φ k)⟫_ℝ +
        ⟪P.implicitObjGradY (xSeq (φ k)) (ySeq (φ k)), DSeq (φ k) (dxSeq (φ k))⟫_ℝ ≤ -γ0 := by
    filter_upwards [hsub_ev] with k hk
    have hq : 0 ≤ (dxSeq (φ k)).ofLp ⬝ᵥ (QSeq (φ k) *ᵥ (dxSeq (φ k)).ofLp) :=
      (by positivity : 0 ≤ mQ * ‖dxSeq (φ k)‖ ^ 2).trans (hQ_lb (φ k) (dxSeq (φ k)))
    rw [implicitSubproblemObj_def] at hk; linarith
  let Bdx : ℝ := 2 * (‖gxStar‖ + 1 + (‖gyStar‖ + 1) * (‖L‖ + 1)) / mQ + 1
  have hBdx : 0 < Bdx := by positivity
  have hdx_bd : ∀ᶠ k in atTop, ‖dxSeq (φ k)‖ ≤ Bdx := by
    have hgx_b := hgradX_lim.norm.eventually (gt_mem_nhds (lt_add_one _)) |>.mono fun _ h ↦ h.le
    have hgy_b := hgradY_lim.norm.eventually (gt_mem_nhds (lt_add_one _)) |>.mono fun _ h ↦ h.le
    filter_upwards [hsub_ev, hD_sub, hx_lim.eventually hD_unif1, hgx_b, hgy_b]
      with k hk hk_D hk_u1 hgx_k hgy_k
    have hD_dx : ‖DSeq (φ k) (dxSeq (φ k))‖ ≤ (‖L‖ + 1) * ‖dxSeq (φ k)‖ := by
      calc ‖DSeq (φ k) (dxSeq (φ k))‖ = ‖(DSeq (φ k) (dxSeq (φ k)) - L (dxSeq (φ k))) +
            L (dxSeq (φ k))‖ := by abel_nf
        _ ≤ ‖DSeq (φ k) (dxSeq (φ k)) - L (dxSeq (φ k))‖ + ‖L (dxSeq (φ k))‖ := norm_add_le _ _
        _ ≤ 1 * ‖dxSeq (φ k)‖ + ‖L‖ * ‖dxSeq (φ k)‖ :=
            add_le_add (hk_u1 (DSeq (φ k)) hk_D (dxSeq (φ k))) (L.le_opNorm _)
        _ = (‖L‖ + 1) * ‖dxSeq (φ k)‖ := by ring
    have hlin_lb : -(‖gxStar‖ + 1 + (‖gyStar‖ + 1) * (‖L‖ + 1)) * ‖dxSeq (φ k)‖ ≤
        ⟪P.implicitObjGradX (xSeq (φ k)) (ySeq (φ k)), dxSeq (φ k)⟫_ℝ +
          ⟪P.implicitObjGradY (xSeq (φ k)) (ySeq (φ k)), DSeq (φ k) (dxSeq (φ k))⟫_ℝ := by
      have h1 := (abs_real_inner_le_norm (P.implicitObjGradX (xSeq (φ k)) (ySeq (φ k)))
        (dxSeq (φ k))).trans (mul_le_mul_of_nonneg_right hgx_k (norm_nonneg _))
      have h2 := (abs_real_inner_le_norm (P.implicitObjGradY (xSeq (φ k)) (ySeq (φ k)))
        (DSeq (φ k) (dxSeq (φ k)))).trans (mul_le_mul hgy_k hD_dx (norm_nonneg _) (by positivity))
      rw [abs_le] at h1 h2; linarith
    have hq_lb : mQ * ‖dxSeq (φ k)‖ ^ 2 ≤
        (dxSeq (φ k)).ofLp ⬝ᵥ (QSeq (φ k) *ᵥ (dxSeq (φ k)).ofLp) := by
      have hsq : (dxSeq (φ k)).ofLp ⬝ᵥ (dxSeq (φ k)).ofLp = ‖dxSeq (φ k)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq]
      simpa [hsq] using hQ_lb (φ k) (dxSeq (φ k))
    have hineq : (mQ / 2) * ‖dxSeq (φ k)‖ ^ 2 ≤
        (‖gxStar‖ + 1 + (‖gyStar‖ + 1) * (‖L‖ + 1)) * ‖dxSeq (φ k)‖ := by
      rw [implicitSubproblemObj_def] at hk; nlinarith [hγ0]
    rcases eq_or_lt_of_le (norm_nonneg (dxSeq (φ k))) with h0 | hpos
    · linarith [hBdx]
    · have h1 := le_of_mul_le_mul_right (by nlinarith : (mQ / 2) * ‖dxSeq (φ k)‖ * ‖dxSeq (φ k)‖ ≤
          (‖gxStar‖ + 1 + (‖gyStar‖ + 1) * (‖L‖ + 1)) * ‖dxSeq (φ k)‖) hpos
      have h2 : ‖dxSeq (φ k)‖ ≤ 2 * (‖gxStar‖ + 1 + (‖gyStar‖ + 1) * (‖L‖ + 1)) / mQ := by
        rw [le_div_iff₀ hmQ]; linarith
      dsimp only [Bdx]; linarith
  exact ⟨γ0, Bdx, hγ0, hBdx, hlin_neg_ev, hdx_bd⟩

/-- **Theorem 6.3.4 / Subsection 5.5 (Convergence of implicit-programming descent)**:
under `(i)` polyhedrality of `P.upperSet`, `(ii)` feasibility and closedness at `(xStar, yStar)`,
`(iii)` uniform positive definiteness and boundedness of `QSeq ν`, `(iv)` subproblem optimality,
Armijo descent with lower-bounded `P.obj`, and Armijo rejection when `rSeq (φ k) < 1`, and
`(v)` strong Fréchet differentiability of `yStarMap` at `xStar` with `C^1` regularity of `P.obj`,
the cluster point `(xStar, yStar)` is stationary: `P.IsImplicitStationary xStar yStar L`. -/
theorem implicit_programming_cluster_point_stationary
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {ySeq : ℕ → EuclideanSpace ℝ (Fin m)}
    {DSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {QSeq : ℕ → Matrix (Fin n) (Fin n) ℝ} {dxSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {rSeq : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)} {yStar : EuclideanSpace ℝ (Fin m)}
    {yStarMap : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)} {φ : ℕ → ℕ}
    {mQ MQ σ_arm β_step : ℝ} (hX : TauCeti.IsConvexPolyhedron P.upperSet) (hφ : StrictMono φ)
    (hx_lim : Tendsto (xSeq ∘ φ) atTop (𝓝 xStar)) (hy_lim : Tendsto (ySeq ∘ φ) atTop (𝓝 yStar))
    (hfeas_seq : ∀ ν, P.IsFeasible (xSeq ν) (ySeq ν)) (hfeas_star : P.IsFeasible xStar yStar)
    (hyMap_eq : yStarMap xStar = yStar)
    (hy_sub : ∀ᶠ k in atTop, ySeq (φ k) = yStarMap (xSeq (φ k)))
    (hD_sub : ∀ᶠ k in atTop, Optimization.HasRightDirDerivAt yStarMap (DSeq (φ k)) (xSeq (φ k)))
    (hmQ : 0 < mQ)
    (hQ_lb : ∀ ν (v : EuclideanSpace ℝ (Fin n)), mQ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (QSeq ν *ᵥ v.ofLp))
    (hQ_ub : ∀ ν (v : EuclideanSpace ℝ (Fin n)), v.ofLp ⬝ᵥ (QSeq ν *ᵥ v.ofLp) ≤ MQ * ‖v‖ ^ 2)
    (hopt : ∀ ν, P.IsImplicitSubproblemOpt (xSeq ν) (ySeq ν) (DSeq ν) (QSeq ν) (dxSeq ν))
    (hr_mem : ∀ ν, rSeq ν ∈ Set.Ioc (0 : ℝ) 1)
    (hσ : σ_arm ∈ Set.Ioo (0 : ℝ) 1) (hβ : β_step ∈ Set.Ioo (0 : ℝ) 1)
    (hdesc_seq : ∀ ν, P.obj (xSeq (ν + 1)) (ySeq (ν + 1)) ≤ P.obj (xSeq ν) (ySeq ν))
    (harm_acc : ∀ ν, P.obj (xSeq (ν + 1)) (ySeq (ν + 1)) ≤ P.obj (xSeq ν) (ySeq ν) +
      σ_arm * rSeq ν * (⟪P.implicitObjGradX (xSeq ν) (ySeq ν), dxSeq ν⟫_ℝ +
        ⟪P.implicitObjGradY (xSeq ν) (ySeq ν), DSeq ν (dxSeq ν)⟫_ℝ))
    (harm_rej : ∀ᶠ k in atTop, rSeq (φ k) < 1 →
      P.obj (xSeq (φ k)) (ySeq (φ k)) + σ_arm * (rSeq (φ k) / β_step) *
        (⟪P.implicitObjGradX (xSeq (φ k)) (ySeq (φ k)), dxSeq (φ k)⟫_ℝ +
          ⟪P.implicitObjGradY (xSeq (φ k)) (ySeq (φ k)), DSeq (φ k) (dxSeq (φ k))⟫_ℝ) <
        P.obj (xSeq (φ k) + (rSeq (φ k) / β_step) • dxSeq (φ k))
          (yStarMap (xSeq (φ k) + (rSeq (φ k) / β_step) • dxSeq (φ k))))
    (hobj_lb : ∃ f_lb : ℝ, ∀ ν, f_lb ≤ P.obj (xSeq ν) (ySeq ν))
    (hy_strict : HasStrictFDerivAt yStarMap L xStar)
    (hf_strict : HasStrictFDerivAt
      (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ P.obj u.1 u.2)
      (fderiv ℝ (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ P.obj u.1 u.2)
        (xStar, yStar)) (xStar, yStar))
    (hgradX_cont : ContinuousAt (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.implicitObjGradX u.1 u.2) (xStar, yStar))
    (hgradY_cont : ContinuousAt (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.implicitObjGradY u.1 u.2) (xStar, yStar)) : P.IsImplicitStationary xStar yStar L := by
  by_contra hnot; rw [isImplicitStationary_iff] at hnot; push Not at hnot
  obtain ⟨d, hd_cone, hd_neg⟩ := hnot hfeas_star
  let gxStar := P.implicitObjGradX xStar yStar; let gyStar := P.implicitObjGradY xStar yStar
  obtain ⟨γ0, Bdx, hγ0, hBdx, hlin_neg_ev, hdx_bd⟩ := P.exists_neg_subproblem_bound hX hx_lim
    hy_lim hfeas_seq hfeas_star.mem_upperSet hd_cone hd_neg hD_sub hmQ hQ_lb hQ_ub hopt hy_strict
    hgradX_cont hgradY_cont
  have hobj_diff0 : Tendsto (fun ν : ℕ ↦ P.obj (xSeq ν) (ySeq ν) -
      P.obj (xSeq (ν + 1)) (ySeq (ν + 1))) atTop (𝓝 0) := by
    obtain ⟨f_lb, hf_lb⟩ := hobj_lb; let a : ℕ → ℝ := fun ν ↦ P.obj (xSeq ν) (ySeq ν)
    have hconv_a : Tendsto a atTop (𝓝 (⨅ ν, a ν)) := tendsto_atTop_ciInf
      (antitone_nat_of_succ_le hdesc_seq) ⟨f_lb, by rintro _ ⟨ν, rfl⟩; exact hf_lb ν⟩
    simpa [a] using hconv_a.sub (hconv_a.comp (tendsto_add_atTop_nat 1))
  have hr_lim : Tendsto (fun k ↦ rSeq (φ k)) atTop (𝓝 0) := by
    have hsqz : Tendsto (fun k ↦ σ_arm * γ0 * rSeq (φ k)) atTop (𝓝 0) := by
      refine squeeze_zero' (.of_forall fun k ↦ mul_nonneg (mul_nonneg hσ.1.le hγ0.le)
        (hr_mem (φ k)).1.le) ?_ (hobj_diff0.comp hφ.tendsto_atTop)
      filter_upwards [hlin_neg_ev] with k hk
      dsimp only [Function.comp_def]; nlinarith [harm_acc (φ k), mul_pos hσ.1 (hr_mem (φ k)).1]
    simpa [mul_assoc] using (hsqz.const_mul (σ_arm * γ0)⁻¹).congr
      fun k ↦ by field_simp [hσ.1.ne', hγ0.ne']
  let η1 : ℝ := min 1 (((1 - σ_arm) * γ0) / (4 * (Bdx * (‖gyStar‖ + 2) + 1)))
  have hη1 : 0 < η1 := lt_min one_pos (div_pos (mul_pos (sub_pos.2 hσ.2) hγ0) (by positivity))
  let Fstar := fderiv ℝ
    (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ P.obj u.1 u.2) (xStar, yStar)
  have hf_strict' : HasStrictFDerivAt
      (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ P.obj u.1 u.2)
      Fstar (xStar, yStarMap xStar) := by rwa [hyMap_eq]
  have hφ_o := Asymptotics.isLittleO_iff.1
    (P.hasStrictFDerivAt_reducedObj hf_strict' hy_strict).isLittleO hη1
  rw [nhds_prod_eq] at hφ_o; obtain ⟨U1, hU1, V1, hV1, hUV1⟩ := Filter.mem_prod_iff.1 hφ_o
  have hr'_lim : Tendsto (fun k ↦ (rSeq (φ k) / β_step) • dxSeq (φ k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (hr_lim.div_const β_step).mul (tendsto_const_nhds (x := Bdx)))
    filter_upwards [hdx_bd] with k hdx_k
    have hr'_nn : 0 ≤ rSeq (φ k) / β_step := div_nonneg (hr_mem (φ k)).1.le hβ.1.le
    rw [norm_smul, Real.norm_of_nonneg hr'_nn]; exact mul_le_mul_of_nonneg_left hdx_k hr'_nn
  have hx_step_lim : Tendsto (fun k ↦ xSeq (φ k) + (rSeq (φ k) / β_step) • dxSeq (φ k))
      atTop (𝓝 xStar) := by simpa using hx_lim.add hr'_lim
  have hgradX_lim := hgradX_cont.tendsto.comp (hx_lim.prodMk_nhds hy_lim)
  have hgradY_lim := hgradY_cont.tendsto.comp (hx_lim.prodMk_nhds hy_lim)
  have hD_unif_η1 := eventually_norm_dirDeriv_sub_le_of_hasStrictFDerivAt hy_strict hη1
  have hgx_η1 := (tendsto_iff_norm_sub_tendsto_zero.1 hgradX_lim).eventually
    (gt_mem_nhds hη1) |>.mono fun _ h ↦ h.le
  let c_gy : ℝ := ((1 - σ_arm) * γ0) / (4 * ((‖L‖ + 1) * Bdx + 1))
  have hc_gy_pos : 0 < c_gy := div_pos (mul_pos (sub_pos.2 hσ.2) hγ0) (by positivity)
  have hgy_η1 : ∀ᶠ k in atTop, ‖P.implicitObjGradY (xSeq (φ k)) (ySeq (φ k)) - gyStar‖ ≤
      min 1 c_gy :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hgradY_lim).eventually
      (gt_mem_nhds (lt_min one_pos hc_gy_pos)) |>.mono fun _ h ↦ h.le
  obtain ⟨k, hk_r1, hk_U1, hk_V1, hk_hy, hk_D, hk_u1, hk_rej, hk_lin, hk_bd, hk_gx, hk_gy⟩ :=
    ((hr_lim.eventually (gt_mem_nhds one_pos)).and
      ((hx_step_lim.eventually hU1).and ((hx_lim.eventually hV1).and (hy_sub.and (hD_sub.and
      ((hx_lim.eventually hD_unif_η1).and (harm_rej.and (hlin_neg_ev.and (hdx_bd.and
      (hgx_η1.and hgy_η1)))))))))).exists
  let rk' : ℝ := rSeq (φ k) / β_step; have hrk'_pos : 0 < rk' := div_pos (hr_mem (φ k)).1 hβ.1
  have hderiv_at_star : (Fstar.comp ((ContinuousLinearMap.id ℝ _).prod L)) (rk' • dxSeq (φ k)) =
      rk' * (⟪gxStar, dxSeq (φ k)⟫_ℝ + ⟪gyStar, L (dxSeq (φ k))⟫_ℝ) := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, map_smul, Fstar, P.fderiv_obj_eq_inner_implicitObjGrad
      hf_strict.differentiableAt, smul_eq_mul]; ring
  have hφ_err :
      |P.obj (xSeq (φ k) + rk' • dxSeq (φ k)) (yStarMap (xSeq (φ k) + rk' • dxSeq (φ k))) -
        P.obj (xSeq (φ k)) (ySeq (φ k)) -
        rk' * (⟪gxStar, dxSeq (φ k)⟫_ℝ + ⟪gyStar, L (dxSeq (φ k))⟫_ℝ)| ≤
      η1 * (rk' * ‖dxSeq (φ k)‖) := by
    have hpair_o := hUV1 (Set.mk_mem_prod hk_U1 hk_V1)
    dsimp only [Set.mem_ofPred_eq, Function.comp_def] at hpair_o
    change ‖P.obj (xSeq (φ k) + rk' • dxSeq (φ k)) (yStarMap (xSeq (φ k) + rk' • dxSeq (φ k))) -
        P.obj (xSeq (φ k)) (yStarMap (xSeq (φ k))) -
        (Fstar.comp ((ContinuousLinearMap.id ℝ _).prod L))
          (xSeq (φ k) + rk' • dxSeq (φ k) - xSeq (φ k))‖ ≤
      η1 * ‖xSeq (φ k) + rk' • dxSeq (φ k) - xSeq (φ k)‖ at hpair_o
    rw [← hk_hy, add_sub_cancel_left, hderiv_at_star, norm_smul,
      Real.norm_of_nonneg hrk'_pos.le] at hpair_o
    simpa [Real.norm_eq_abs] using hpair_o
  have hgrad_err : |(⟪P.implicitObjGradX (xSeq (φ k)) (ySeq (φ k)), dxSeq (φ k)⟫_ℝ +
        ⟪P.implicitObjGradY (xSeq (φ k)) (ySeq (φ k)), DSeq (φ k) (dxSeq (φ k))⟫_ℝ) -
      (⟪gxStar, dxSeq (φ k)⟫_ℝ + ⟪gyStar, L (dxSeq (φ k))⟫_ℝ)| ≤ (1 - σ_arm) * γ0 / 2 := by
    have hD_err := hk_u1 (DSeq (φ k)) hk_D (dxSeq (φ k))
    have hD_bd : ‖DSeq (φ k) (dxSeq (φ k))‖ ≤ (‖L‖ + 1) * Bdx := by
      calc ‖DSeq (φ k) (dxSeq (φ k))‖
          = ‖(DSeq (φ k) (dxSeq (φ k)) - L (dxSeq (φ k))) + L (dxSeq (φ k))‖ := by abel_nf
        _ ≤ ‖DSeq (φ k) (dxSeq (φ k)) - L (dxSeq (φ k))‖ + ‖L (dxSeq (φ k))‖ := norm_add_le _ _
        _ ≤ 1 * ‖dxSeq (φ k)‖ + ‖L‖ * ‖dxSeq (φ k)‖ :=
            add_le_add (hD_err.trans (mul_le_mul_of_nonneg_right (min_le_left _ _ : η1 ≤ 1)
              (norm_nonneg _))) (L.le_opNorm _)
        _ = (‖L‖ + 1) * ‖dxSeq (φ k)‖ := by ring
        _ ≤ (‖L‖ + 1) * Bdx := mul_le_mul_of_nonneg_left hk_bd (by positivity)
    have h1 := (abs_real_inner_le_norm (P.implicitObjGradX (xSeq (φ k)) (ySeq (φ k)) - gxStar)
      (dxSeq (φ k))).trans (mul_le_mul hk_gx hk_bd (norm_nonneg _) hη1.le)
    have h2 := (abs_real_inner_le_norm (P.implicitObjGradY (xSeq (φ k)) (ySeq (φ k)) - gyStar)
      (DSeq (φ k) (dxSeq (φ k)))).trans
        (mul_le_mul hk_gy hD_bd (norm_nonneg _) (le_min zero_le_one hc_gy_pos.le))
    have h3 := (abs_real_inner_le_norm gyStar (DSeq (φ k) (dxSeq (φ k)) - L (dxSeq (φ k)))).trans
      (mul_le_mul_of_nonneg_left (hD_err.trans (mul_le_mul_of_nonneg_left hk_bd hη1.le))
        (norm_nonneg _))
    have hη1_bd : η1 * Bdx + ‖gyStar‖ * (η1 * Bdx) ≤ (1 - σ_arm) * γ0 / 4 := by
      rw [show η1 * Bdx + ‖gyStar‖ * (η1 * Bdx) = η1 * (Bdx * (‖gyStar‖ + 1)) by ring]
      exact mul_min_div_le (by positivity) (mul_pos (sub_pos.2 hσ.2) hγ0).le (by norm_num)
        (by nlinarith [hBdx, norm_nonneg gyStar] : Bdx * (‖gyStar‖ + 1) ≤ Bdx * (‖gyStar‖ + 2) + 1)
        (by positivity)
    have h2_bd : min 1 c_gy * ((‖L‖ + 1) * Bdx) ≤ (1 - σ_arm) * γ0 / 4 :=
      mul_min_div_le (by positivity) (mul_pos (sub_pos.2 hσ.2) hγ0).le (by norm_num)
        (le_add_of_nonneg_right zero_le_one) (by positivity)
    have hsplit_e : (⟪P.implicitObjGradX (xSeq (φ k)) (ySeq (φ k)), dxSeq (φ k)⟫_ℝ +
          ⟪P.implicitObjGradY (xSeq (φ k)) (ySeq (φ k)), DSeq (φ k) (dxSeq (φ k))⟫_ℝ) -
        (⟪gxStar, dxSeq (φ k)⟫_ℝ + ⟪gyStar, L (dxSeq (φ k))⟫_ℝ) =
        ⟪P.implicitObjGradX (xSeq (φ k)) (ySeq (φ k)) - gxStar, dxSeq (φ k)⟫_ℝ +
          ⟪P.implicitObjGradY (xSeq (φ k)) (ySeq (φ k)) - gyStar, DSeq (φ k) (dxSeq (φ k))⟫_ℝ +
          ⟪gyStar, DSeq (φ k) (dxSeq (φ k)) - L (dxSeq (φ k))⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left, inner_sub_right]; ring
    rw [hsplit_e]; rw [abs_le] at h1 h2 h3 ⊢; constructor <;> linarith
  have hη1_bd2 : η1 * ‖dxSeq (φ k)‖ ≤ (1 - σ_arm) * γ0 / 4 :=
    (mul_le_mul_of_nonneg_left hk_bd hη1.le).trans <|
      mul_min_div_le hBdx.le (mul_pos (sub_pos.2 hσ.2) hγ0).le (by norm_num)
        (by nlinarith [hBdx, norm_nonneg gyStar] : Bdx ≤ Bdx * (‖gyStar‖ + 2) + 1) (by positivity)
  rw [abs_le] at hφ_err hgrad_err
  have hupper : -(⟪gxStar, dxSeq (φ k)⟫_ℝ + ⟪gyStar, L (dxSeq (φ k))⟫_ℝ) +
      σ_arm * (⟪P.implicitObjGradX (xSeq (φ k)) (ySeq (φ k)), dxSeq (φ k)⟫_ℝ +
        ⟪P.implicitObjGradY (xSeq (φ k)) (ySeq (φ k)), DSeq (φ k) (dxSeq (φ k))⟫_ℝ) <
      (1 - σ_arm) * γ0 / 4 := lt_of_mul_lt_mul_left
    (by nlinarith [mul_le_mul_of_nonneg_left hη1_bd2 hrk'_pos.le, hk_rej hk_r1]) hrk'_pos.le
  have hlower : (1 - σ_arm) * γ0 / 2 ≤ -(⟪gxStar, dxSeq (φ k)⟫_ℝ + ⟪gyStar, L (dxSeq (φ k))⟫_ℝ) +
      σ_arm * (⟪P.implicitObjGradX (xSeq (φ k)) (ySeq (φ k)), dxSeq (φ k)⟫_ℝ +
        ⟪P.implicitObjGradY (xSeq (φ k)) (ySeq (φ k)), DSeq (φ k) (dxSeq (φ k))⟫_ℝ) := by
    have h1 : (1 - σ_arm) * γ0 ≤ -(1 - σ_arm) *
        (⟪P.implicitObjGradX (xSeq (φ k)) (ySeq (φ k)), dxSeq (φ k)⟫_ℝ +
          ⟪P.implicitObjGradY (xSeq (φ k)) (ySeq (φ k)), DSeq (φ k) (dxSeq (φ k))⟫_ℝ) := by
      nlinarith [hk_lin, hσ.2]
    linarith [hgrad_err.2]
  linarith [mul_pos (sub_pos.2 hσ.2) hγ0]
end Convergence
end VIMPECProblem

/-! ### 5. Computational Problem 3 and Convergence Witness -/
section Witnesses

/-- Complete solution of **Computational Problem 3** (`compProblem3VI` at `(0, 0)` with `Q = [2]`):
- `(a)` `yHat3 x = ![max (x 0) 0]` has right directional derivative `D3 dx = ![max (dx 0) 0]` at
  `0` (`¬ DifferentiableAt`);
- `(b)` `implicitSubproblemObj 0 0 D3 ![![2]] dx = -max 0 (dx 0) + (dx 0)^2` on `dx 0 ∈ [-1, 1]`;
- `(c)` `dxStar = ![1 / 2]` is the unique global minimizer with value `-1 / 4`
  (`¬ IsImplicitStationary`). -/
theorem compProblem3VI_subproblem_and_nonstationary :
    let yHat3 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 ![max (x 0) 0]
    let D3 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun dx ↦ WithLp.toLp 2 ![max (dx 0) 0]
    let Q3 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let dxStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    (Optimization.HasRightDirDerivAt yHat3 D3 0 ∧ ¬ DifferentiableAt ℝ yHat3 0) ∧
      ((∀ dx, compProblem3VI.implicitSubproblemObj 0 0 D3 Q3 dx =
          -max 0 (dx 0) + (dx 0) ^ 2) ∧
        (∀ dx, (0 : EuclideanSpace ℝ (Fin 1)) + dx ∈ compProblem3VI.upperSet ↔
          dx 0 ∈ Set.Icc (-1 : ℝ) 1)) ∧
      (compProblem3VI.IsImplicitSubproblemOpt 0 0 D3 Q3 dxStar ∧
        (∀ dx, compProblem3VI.IsImplicitSubproblemOpt 0 0 D3 Q3 dx → dx = dxStar) ∧
        compProblem3VI.implicitSubproblemObj 0 0 D3 Q3 dxStar = -1 / 4 ∧
        ¬ compProblem3VI.IsImplicitStationary 0 0 D3) := by
  intro yHat3 D3 Q3 dxStar
  have hD3 : Optimization.HasRightDirDerivAt yHat3 D3 0 := by
    intro dx; refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    simp only [yHat3, D3, zero_add, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul]
    rcases le_total (dx 0) 0 with hdx | hdx
    · rw [max_eq_right hdx, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht.le hdx)]; simp
    · rw [max_eq_left hdx, max_eq_left (mul_nonneg ht.le hdx)]
      simp only [Matrix.cons_val_zero, max_self, sub_zero]; field_simp [ht.ne']
  have hndiff : ¬ DifferentiableAt ℝ yHat3 0 := fun hd ↦ by
    have heq := hD3.unique hd.hasFDerivAt.hasRightDirDerivAt
    let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (congrFun heq e1)
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (congrFun heq (-e1))
    simp only [D3, e1, map_neg, PiLp.neg_apply] at h1 h2
    norm_num [max_eq_left, max_eq_right] at h1 h2; linarith
  have heval : ∀ dx : EuclideanSpace ℝ (Fin 1),
      compProblem3VI.implicitSubproblemObj 0 0 D3 Q3 dx = -max 0 (dx 0) + (dx 0) ^ 2 :=
    compProblem3_subproblemObj_eq
  have hfeas_iff : ∀ dx : EuclideanSpace ℝ (Fin 1),
      (0 : EuclideanSpace ℝ (Fin 1)) + dx ∈ compProblem3VI.upperSet ↔
        dx 0 ∈ Set.Icc (-1 : ℝ) 1 := fun dx ↦ by
    change ((0 : EuclideanSpace ℝ (Fin 1)) + dx) 0 ∈ Set.Icc (-1 : ℝ) 1 ↔ _; simp
  have hval_star : compProblem3VI.implicitSubproblemObj 0 0 D3 Q3 dxStar = -1 / 4 := by
    rw [heval]; norm_num [dxStar, max_eq_right]
  have hopt_star : compProblem3VI.IsImplicitSubproblemOpt 0 0 D3 Q3 dxStar := by
    refine ⟨(hfeas_iff dxStar).2 (by norm_num [dxStar]), fun dx _ ↦ ?_⟩
    rw [hval_star, heval dx]; rcases le_total (dx 0) 0 with hdx | hdx
    · rw [max_eq_left hdx]; nlinarith [sq_nonneg (dx 0)]
    · rw [max_eq_right hdx]; nlinarith [sq_nonneg (dx 0 - 1 / 2)]
  have huniq : ∀ dx, compProblem3VI.IsImplicitSubproblemOpt 0 0 D3 Q3 dx → dx = dxStar := by
    intro dx hdx
    have hle1 : compProblem3VI.implicitSubproblemObj 0 0 D3 Q3 dx ≤ -1 / 4 :=
      hval_star ▸ hdx.le_of_mem hopt_star.mem_upperSet
    rw [heval] at hle1
    have hcoord : dx 0 = 1 / 2 := by
      rcases le_total (dx 0) 0 with h0 | h0
      · rw [max_eq_left h0] at hle1; linarith [sq_nonneg (dx 0)]
      · rw [max_eq_right h0] at hle1; nlinarith [sq_nonneg (dx 0 - 1 / 2)]
    ext i; fin_cases i; simpa [dxStar] using hcoord
  have hQ_pd : Q3.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i; fin_cases j; rfl) fun v hv ↦ by
      have hv0 : v 0 ≠ 0 := fun h ↦ hv (by ext i; fin_cases i; exact h)
      simp only [Q3, star_trivial, dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_zero]; nlinarith [sq_pos_of_ne_zero hv0]
  have hD3_cont : Continuous D3 := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp <|
    continuous_pi fun i ↦ by fin_cases i; exact (PiLp.continuous_apply 2 _ 0).max continuous_const
  have hnot_stat : ¬ compProblem3VI.IsImplicitStationary 0 0 D3 :=
    (compProblem3VI.not_isImplicitStationary_of_implicitSubproblemObj_lt_zero
      compProblem3VI_witness.2.1 (fun _ hu _ hv _ _ ha hb hab ↦
        convex_Icc (-1 : ℝ) 1 hu hv ha hb hab)
      hQ_pd hD3_cont (by ext i; fin_cases i; simp [D3])
      (fun τ hτ d ↦ by ext i; fin_cases i; simp [D3, mul_max_of_nonneg _ _ hτ.le])
      hopt_star.mem_upperSet (by rw [hval_star]; norm_num)).2
  exact ⟨⟨hD3, hndiff⟩, ⟨heval, hfeas_iff⟩, ⟨hopt_star, huniq, hval_star, hnot_stat⟩⟩

/-- Concrete non-degenerate **Theorem 6.3.4** convergence witness on
`P.obj x y = (x 0)^2 + (y 0)^2`, `P.upperSet = {x | 0 ≤ x 0}`, `P.lowerSet = Set.univ`,
`P.lowerOp x y = y - x`, with `xSeq ν = (1 / 2)^ν`, `dxSeq ν = -(1 / 2)^(ν+1)`, `QSeq ν = [8]`,
`rSeq ν = 1`, converging to the stationary cluster point `(0, 0)`. -/
theorem implicit_programming_convergence_witness :
    let P : VIMPECProblem 1 1 :=
      { obj := fun x y ↦ (x 0) ^ 2 + (y 0) ^ 2, upperSet := {x | 0 ≤ x 0}
        lowerSet := Set.univ, lowerOp := fun x y ↦ y - x }
    TauCeti.IsConvexPolyhedron P.upperSet ∧ IsClosed P.feasibleSet ∧
      P.IsImplicitStationary 0 0 (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) := by
  intro P
  have hpoly : TauCeti.IsConvexPolyhedron P.upperSet := by
    let g0 : EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ :=
      (innerSL ℝ (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).toContinuousAffineMap
    rw [show P.upperSet = {x | ∀ i : Fin 1, (fun _ : Fin 1 ↦ g0) i x ≤ 0} by
      ext x; simp [P, g0, innerSL_apply_apply, EuclideanSpace.inner_single_left]]
    exact TauCeti.isConvexPolyhedron_setOf_forall _
  have hclosed : IsClosed P.feasibleSet :=
    P.isClosed_vimpecFeasibleSet hpoly.isClosed isClosed_univ (continuous_snd.sub continuous_fst)
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun ν ↦ WithLp.toLp 2 ![(1 / 2 : ℝ) ^ ν]
  let dxSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun ν ↦ WithLp.toLp 2 ![-(1 / 2 : ℝ) ^ (ν + 1)]
  let Q8 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![8]]
  let idCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := ContinuousLinearMap.id ℝ _
  have hlim : Tendsto xSeq atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ν ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [xSeq]
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hp0 : ∀ v : EuclideanSpace ℝ (Fin 1), p0 v = v.ofLp 0 := fun _ ↦ rfl
  have hgradX : ∀ x y : EuclideanSpace ℝ (Fin 1),
      P.implicitObjGradX x y = WithLp.toLp 2 ![2 * x 0] := fun x y ↦ by
    rw [VIMPECProblem.implicitObjGradX_apply]
    have hfd : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 1) ↦ P.obj x' y)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 ![2 * x 0])) x := by
      refine ((p0.hasFDerivAt (x := x)).pow 2).add_const ((y 0) ^ 2) |>.congr_fderiv ?_
      ext z; simp only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_apply, hp0,
        smul_eq_mul, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Finset.sum_singleton]; ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hgradY : ∀ x y : EuclideanSpace ℝ (Fin 1),
      P.implicitObjGradY x y = WithLp.toLp 2 ![2 * y 0] := fun x y ↦ by
    rw [VIMPECProblem.implicitObjGradY_apply]
    have hfd : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 1) ↦ P.obj x y')
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 ![2 * y 0])) y := by
      refine ((p0.hasFDerivAt (x := y)).pow 2).const_add ((x 0) ^ 2) |>.congr_fderiv ?_
      ext z; simp only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_apply, hp0,
        smul_eq_mul, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Finset.sum_singleton]; ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hQ_eq : ∀ v : EuclideanSpace ℝ (Fin 1), v.ofLp ⬝ᵥ (Q8 *ᵥ v.ofLp) = 8 * ‖v‖ ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [Q8, dotProduct, mulVec, Real.norm_eq_abs]; ring
  have hsub_eval : ∀ ν (dx : EuclideanSpace ℝ (Fin 1)),
      P.implicitSubproblemObj (xSeq ν) (xSeq ν) idCLM Q8 dx =
        4 * ((1 / 2 : ℝ) ^ ν) * dx 0 + 4 * (dx 0) ^ 2 := fun ν dx ↦ by
    rw [VIMPECProblem.implicitSubproblemObj_def, hgradX, hgradY, PiLp.inner_apply,
      PiLp.inner_apply, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [idCLM, ContinuousLinearMap.id_apply, xSeq, RCLike.inner_apply, conj_trivial]
    have hq := hQ_eq dx; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at hq
    simp only [Real.norm_eq_abs, sq_abs] at hq
    rw [hq]; change dx 0 * (2 * (1 / 2 : ℝ) ^ ν) + dx 0 * (2 * (1 / 2 : ℝ) ^ ν) + _ = _; ring
  have hf_strict : HasStrictFDerivAt
      (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ P.obj u.1 u.2)
      (fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ P.obj u.1 u.2)
        (0, 0)) (0, 0) := by
    let p1 := p0.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1)))
    let p2 := p0.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1)))
    have hfd : HasStrictFDerivAt
        (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ P.obj u.1 u.2) _ (0, 0) :=
      ((p1.hasStrictFDerivAt (x := (0, 0))).pow 2).fun_add
        ((p2.hasStrictFDerivAt (x := (0, 0))).pow 2)
    rw [hfd.hasFDerivAt.fderiv]; exact hfd
  have hgradX_cont : ContinuousAt (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      P.implicitObjGradX u.1 u.2) (0, 0) := by
    simp_rw [hgradX]; exact ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi
      fun i ↦ by fin_cases i; exact continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp
        continuous_fst))).continuousAt
  have hgradY_cont : ContinuousAt (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      P.implicitObjGradY u.1 u.2) (0, 0) := by
    simp_rw [hgradY]; exact ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi
      fun i ↦ by fin_cases i; exact continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp
        continuous_snd))).continuousAt
  refine ⟨hpoly, hclosed, P.implicit_programming_cluster_point_stationary (xSeq := xSeq)
    (ySeq := xSeq) (DSeq := fun _ ↦ idCLM) (QSeq := fun _ ↦ Q8) (dxSeq := dxSeq)
    (rSeq := fun _ ↦ 1) (yStarMap := id) (L := idCLM) (φ := id) (mQ := 8) (MQ := 8)
    (σ_arm := 1 / 4) (β_step := 1 / 2) hpoly strictMono_id hlim hlim
    (fun ν ↦ ⟨by change 0 ≤ (1 / 2 : ℝ) ^ ν; positivity, Set.mem_univ _, fun _ _ ↦ by simp [P]⟩)
    ⟨by norm_num [P], Set.mem_univ _, fun _ _ ↦ by simp [P]⟩ rfl (.of_forall fun _ ↦ rfl)
    (.of_forall fun _ ↦ idCLM.hasFDerivAt.hasRightDirDerivAt) (by norm_num)
    (fun _ v ↦ by rw [hQ_eq]) (fun _ v ↦ by rw [hQ_eq])
    (fun ν ↦ ⟨by change 0 ≤ (1 / 2 : ℝ) ^ ν + -(1 / 2 : ℝ) ^ (ν + 1); rw [pow_succ]
                 nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) ν], fun dx _ ↦ by
      rw [hsub_eval, hsub_eval, show (dxSeq ν).ofLp 0 = -(1 / 2 : ℝ) ^ (ν + 1) from rfl,
        show (1 / 2 : ℝ) ^ (ν + 1) = (1 / 2 : ℝ) ^ ν / 2 from by rw [pow_succ]; ring]
      nlinarith [sq_nonneg (dx.ofLp 0 + (1 / 2 : ℝ) ^ ν / 2)]⟩)
    (fun _ ↦ ⟨one_pos, le_rfl⟩) (by norm_num) (by norm_num) (fun ν ↦ by
      change ((1 / 2 : ℝ) ^ (ν + 1)) ^ 2 + ((1 / 2 : ℝ) ^ (ν + 1)) ^ 2 ≤
        ((1 / 2 : ℝ) ^ ν) ^ 2 + ((1 / 2 : ℝ) ^ ν) ^ 2
      rw [show (1 / 2 : ℝ) ^ (ν + 1) = (1 / 2 : ℝ) ^ ν / 2 from by rw [pow_succ]; ring]
      nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ ν)]) (fun ν ↦ by
      rw [hgradX, hgradY, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [idCLM, ContinuousLinearMap.id_apply, xSeq, dxSeq, RCLike.inner_apply, conj_trivial]
      change ((1 / 2 : ℝ) ^ (ν + 1)) ^ 2 + ((1 / 2 : ℝ) ^ (ν + 1)) ^ 2 ≤
        ((1 / 2 : ℝ) ^ ν) ^ 2 + ((1 / 2 : ℝ) ^ ν) ^ 2 + (1 / 4 : ℝ) * 1 *
          ((-(1 / 2 : ℝ) ^ (ν + 1)) * (2 * (1 / 2 : ℝ) ^ ν) +
            (-(1 / 2 : ℝ) ^ (ν + 1)) * (2 * (1 / 2 : ℝ) ^ ν))
      rw [show (1 / 2 : ℝ) ^ (ν + 1) = (1 / 2 : ℝ) ^ ν / 2 from by rw [pow_succ]; ring]
      nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ ν)]) (.of_forall fun _ h ↦ absurd h (lt_irrefl 1))
    ⟨0, fun ν ↦ by change 0 ≤ ((xSeq ν) 0) ^ 2 + ((xSeq ν) 0) ^ 2; positivity⟩
    idCLM.hasStrictFDerivAt hf_strict hgradX_cont hgradY_cont⟩
end Witnesses
end Papers.arxiv_2604_15690
