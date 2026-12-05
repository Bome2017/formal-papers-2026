module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferhat Sindy, Annalisa Buffa, Marco
   Picasso, "A Recovery-Based Error Indicator for Finite Difference Methods", arXiv:2601.11308,
   https://arxiv.org/abs/2601.11308, DOI: https://doi.org/10.1007/s10915-026-03514-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.ErrorIndicator
public import PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.RecoveryConsistency

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Section 2 PPR Recovery-Based Error Indicator, Superconvergence, and Asymptotic Exactness

Formalizes Section 2 (`sec:gradient_recovery`, `ex_article.tex:63-150`, including vertex patch
geometry from `Fig2.tex`) of `arXiv:2601.11308` on canonical Cartesian finite element spaces and
Sobolev carriers:

1. **Finite element space, vertex patches, DLSPA & vertex/edge/face/interior nodal formulas**
   (`ex_article.tex:66-106`, `Fig2.tex`): `paperFiniteElementSpace`, `paperVertexPatch`,
   `paperVertexPatchPoly`, `paperVertexPatchPoly_dlspa`, `paperPPR_at_vertex_node`,
   `paperPPR_at_edge_node` (exact geometric ratio `β = dist z_ν z_{v₂} / dist z_{v₁} z_{v₂}`),
   `paperPPR_at_general_node_convex_comb`, `paperLocalIndicator`, `paperGlobalIndicator`, and
   `paperGlobalIndicator_eq_sqrt_sum`.
2. **Consistency, boundedness, superconvergence, two-sided sandwich & asymptotic exactness**
   (`eq:ppr`, `eq:consistency`, `eq:bdd`, `eq:supercloseness`, `eq:superconvergence`,
   `eq:lower_bound`, `ex_article.tex:107-150`): `paperPPR_poly_preservation`,
   `paperPPR_consistency_wkpTop`, `paperPPR_consistency_h_sobolev`, `paperPPR_cell_boundedness`,
   `paperPPR_superconvergence_of_supercloseness_wkpTop`,
   `paperPPR_superconvergence_of_supercloseness_h_sobolev`, `paperPPR_two_sided_sandwich`,
   `paperPPR_asymptotic_exactness_of_supercloseness_wkpTop`, and
   `paperPPR_asymptotic_exactness_of_supercloseness_h_sobolev` (deriving all consistency and
   boundedness constants directly from `CartesianPPR`, `PatchBoundedness`, `SmoothConsistency`, and
   `RecoveryConsistency` with zero free oracle callbacks), plus concrete Section 2 edge-node and
   asymptotic exactness witnesses.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2601_11308/Errata.lean` for Item 4
(`eq:consistency` seminorm and domain-volume scaling).
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal BigOperators ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2601_11308

/-! ### 1. Section 2 Finite Element Space, Vertex Patches, DLSPA & Nodal Weights -/

section Section2Framework

private def tensorLagrangeFunLM {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ) :
    (FiniteElement.CartesianNodeIdx M r → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ) where
  toFun := FiniteElement.tensorLagrangeFun a b M r
  map_add' c₁ c₂ := funext fun x ↦ by
    simp only [FiniteElement.tensorLagrangeFun_apply, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
  map_smul' s c := funext fun x ↦ by
    simp only [FiniteElement.tensorLagrangeFun_apply, RingHom.id_apply, Pi.smul_apply,
      smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Continuous piecewise `Q_r` Lagrange finite element space `V_h^r` on the Cartesian mesh
`openBox a b` partitioned into `M k` subintervals per coordinate (`1 ≤ M k`, `1 ≤ r`). -/
def paperFiniteElementSpace {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  LinearMap.range (tensorLagrangeFunLM a b M r)

theorem mem_paperFiniteElementSpace_iff {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {r : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} :
    v ∈ paperFiniteElementSpace a b M r ↔
      ∃ c : FiniteElement.CartesianNodeIdx M r → ℝ,
        FiniteElement.tensorLagrangeFun a b M r c = v := by
  rfl

theorem tensorLagrangeInterp_mem_paperFiniteElementSpace {d : ℕ} (a b : Fin d → ℝ)
    (M : Fin d → ℕ) (r : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    FiniteElement.tensorLagrangeInterp a b M r u ∈ paperFiniteElementSpace a b M r :=
  ⟨fun ν ↦ u (FiniteElement.cartesianNode a b M r ν),
    funext fun x ↦ (FiniteElement.tensorLagrangeInterp_apply a b M r u x).symm⟩

/-- Smooth Sobolev embedding of `V_h^r` into `W^{1, 2}(openBox a b)`. -/
def paperFiniteElementSpaceToWkp {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ)
    (hab : ∀ k, a k < b k) (hM1 : ∀ k, 1 ≤ M k) (hr : 1 ≤ r) :
    (FiniteElement.CartesianNodeIdx M r → ℝ) →ₗ[ℝ]
      TauCeti.Wkp volume (FiniteElement.openBox a b) 2 1 :=
  FiniteElement.tensorLagrangeToWkp a b M r hab hM1 hr

/-- Open `2^d`-cell vertex patch `K_v ⊆ openBox a b` associated with coarse vertex `v`, shifted
inward by one cell at boundary faces (`v k = 0` or `v k = M k`) matching `Fig2.tex`. -/
def paperVertexPatch {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ)
    (v : FiniteElement.CartesianVertexIdx M) : Opens (EuclideanSpace ℝ (Fin d)) :=
  FiniteElement.openBox
    (fun k ↦ a k + ((FiniteElement.patchCellStart1D (M k) (v k).1 : ℝ) / (M k : ℝ)) * (b k - a k))
    (fun k ↦ a k +
      (((FiniteElement.patchCellStart1D (M k) (v k).1 + 2 : ℕ) : ℝ) / (M k : ℝ)) * (b k - a k))

theorem paperVertexPatch_le {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (v : FiniteElement.CartesianVertexIdx M) :
    paperVertexPatch a b M v ≤ FiniteElement.openBox a b := fun x hx ↦ by
  rw [paperVertexPatch, FiniteElement.mem_openBox_iff] at hx
  rw [FiniteElement.mem_openBox_iff]; intro k
  have hba : 0 < b k - a k := sub_pos.mpr (hab k)
  have hMk : (0 : ℝ) < M k := Nat.cast_pos.mpr (by have := hM2 k; omega)
  have hle : ((FiniteElement.patchCellStart1D (M k) (v k).1 + 2 : ℕ) : ℝ) / (M k : ℝ) ≤ 1 :=
    (div_le_one hMk).mpr (Nat.cast_le.mpr
      (FiniteElement.patchCellStart1D_add_two_le (hM2 k) (Nat.le_of_lt_succ (v k).isLt)))
  exact ⟨(le_add_of_nonneg_right (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hMk.le)
    hba.le)).trans_lt (hx k).1, (hx k).2.trans_le (by
      nlinarith [mul_le_mul_of_nonneg_right hle hba.le])⟩

theorem cartesianPatchNode_mem_closure_paperVertexPatch {d : ℕ} {a b : Fin d → ℝ}
    {M : Fin d → ℕ} {r : ℕ} (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r)
    (v : FiniteElement.CartesianVertexIdx M) (s : FiniteElement.CartesianPatchNodeIdx d r) :
    FiniteElement.cartesianPatchNode a b M r hM2 v s ∈
      closure (paperVertexPatch a b M v : Set (EuclideanSpace ℝ (Fin d))) := by
  have hlt : ∀ k : Fin d,
      a k + ((FiniteElement.patchCellStart1D (M k) (v k).1 : ℝ) / (M k : ℝ)) * (b k - a k) <
      a k + (((FiniteElement.patchCellStart1D (M k) (v k).1 + 2 : ℕ) : ℝ) / (M k : ℝ)) *
        (b k - a k) := fun k ↦ by
    have hba : 0 < b k - a k := sub_pos.mpr (hab k)
    have hMk : (0 : ℝ) < M k := Nat.cast_pos.mpr (by have := hM2 k; omega)
    have hnum : (FiniteElement.patchCellStart1D (M k) (v k).1 : ℝ) <
        ((FiniteElement.patchCellStart1D (M k) (v k).1 + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega :
        FiniteElement.patchCellStart1D (M k) (v k).1 <
        FiniteElement.patchCellStart1D (M k) (v k).1 + 2)
    have hmul := mul_lt_mul_of_pos_right ((div_lt_div_iff_of_pos_right hMk).mpr hnum) hba
    linarith
  rw [paperVertexPatch, FiniteElement.closure_openBox hlt]; intro k
  have hba : 0 < b k - a k := sub_pos.mpr (hab k)
  have hMk : (0 : ℝ) < M k := Nat.cast_pos.mpr (by have := hM2 k; omega)
  have hrM : (0 : ℝ) < (r * M k : ℕ) := by push_cast; exact mul_pos (Nat.cast_pos.mpr hr) hMk
  rw [FiniteElement.cartesianPatchNode_apply, FiniteElement.uniformNode1D_apply,
    FiniteElement.val_cartesianPatchNodeIdx_apply]
  have hdiv1 : (FiniteElement.patchCellStart1D (M k) (v k).1 : ℝ) / (M k : ℝ) ≤
      ((r * FiniteElement.patchCellStart1D (M k) (v k).1 + (s k).1 : ℕ) : ℝ) /
        ((r * M k : ℕ) : ℝ) := by
    refine (div_le_div_iff₀ hMk hrM).mpr ?_
    have hnat : (r * FiniteElement.patchCellStart1D (M k) (v k).1) * (M k) ≤
        (r * FiniteElement.patchCellStart1D (M k) (v k).1 + (s k).1) * M k :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    have hc := Nat.cast_le (α := ℝ).mpr hnat
    push_cast at hc ⊢; nlinarith
  have hdiv2 : ((r * FiniteElement.patchCellStart1D (M k) (v k).1 + (s k).1 : ℕ) : ℝ) /
        ((r * M k : ℕ) : ℝ) ≤
      ((FiniteElement.patchCellStart1D (M k) (v k).1 + 2 : ℕ) : ℝ) / (M k : ℝ) := by
    refine (div_le_div_iff₀ hrM hMk).mpr ?_
    have hle_s : (s k).1 ≤ 2 * r := Nat.le_of_lt_succ (s k).isLt
    have hnat : (r * FiniteElement.patchCellStart1D (M k) (v k).1 + (s k).1) * M k ≤
        (FiniteElement.patchCellStart1D (M k) (v k).1 + 2) * (r * M k) := by nlinarith
    have hc := Nat.cast_le (α := ℝ).mpr hnat
    push_cast at hc ⊢; nlinarith
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hdiv1 hba.le],
    by nlinarith [mul_le_mul_of_nonneg_right hdiv2 hba.le]⟩

/-- Discrete Least-Squares Polynomial Approximation (DLSPA) `p_{z_v} ∈ Q_{r+1}` at coarse vertex
`v` over the patch sample points `cartesianPatchNode a b M r hM2 v` (`eq:DLSPA`). -/
def paperVertexPatchPoly {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : ℕ)
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (v : FiniteElement.CartesianVertexIdx M) :
    FiniteElement.coordPolySubmodule (fun _ : Fin d ↦ r + 1) :=
  FiniteElement.pprVertexFit (fun _ ↦ FiniteElement.coordPolySubmodule (fun _ : Fin d ↦ r + 1))
    (FiniteElement.cartesianPatchNode a b M r hM2)
    (FiniteElement.isNodallyInjective_cartesianPatchNode hab hM2 hr) u v

/-- Optimality & uniqueness of `paperVertexPatchPoly` for `eq:DLSPA` (`ex_article.tex:91-93`):
`∑ s, (u(y_s) - p_{z_v}(y_s))^2 ≤ ∑ s, (u(y_s) - p(y_s))^2` for all `p ∈ Q_{r+1}`, and equality
holds iff `p = p_{z_v}`. -/
theorem paperVertexPatchPoly_dlspa {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {r : ℕ}
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (v : FiniteElement.CartesianVertexIdx M) :
    (∀ p ∈ FiniteElement.coordPolySubmodule (fun _ : Fin d ↦ r + 1),
      ∑ s : FiniteElement.CartesianPatchNodeIdx d r,
        |u (FiniteElement.cartesianPatchNode a b M r hM2 v s) -
          (paperVertexPatchPoly a b M r hab hM2 hr u v).1
            (FiniteElement.cartesianPatchNode a b M r hM2 v s)| ^ 2 ≤
      ∑ s : FiniteElement.CartesianPatchNodeIdx d r,
        |u (FiniteElement.cartesianPatchNode a b M r hM2 v s) -
          p (FiniteElement.cartesianPatchNode a b M r hM2 v s)| ^ 2) ∧
    (∀ p ∈ FiniteElement.coordPolySubmodule (fun _ : Fin d ↦ r + 1),
      (∀ q ∈ FiniteElement.coordPolySubmodule (fun _ : Fin d ↦ r + 1),
        ∑ s : FiniteElement.CartesianPatchNodeIdx d r,
          |u (FiniteElement.cartesianPatchNode a b M r hM2 v s) -
            p (FiniteElement.cartesianPatchNode a b M r hM2 v s)| ^ 2 ≤
        ∑ s : FiniteElement.CartesianPatchNodeIdx d r,
          |u (FiniteElement.cartesianPatchNode a b M r hM2 v s) -
            q (FiniteElement.cartesianPatchNode a b M r hM2 v s)| ^ 2) →
      p = (paperVertexPatchPoly a b M r hab hM2 hr u v).1) := by
  let P := FiniteElement.coordPolySubmodule (fun _ : Fin d ↦ r + 1)
  let y := FiniteElement.cartesianPatchNode a b M r hM2 v
  have hinj := FiniteElement.isNodallyInjective_cartesianPatchNode hab hM2 hr v
  have hd := (FiniteElement.isDLSPA_iff_sum_abs_sq_le P y (fun s ↦ u (y s)) _).mp
    (FiniteElement.isDLSPA_dlspaProj P y hinj (fun s ↦ u (y s)))
  refine ⟨fun p hp ↦ ?_, fun p hp hmin ↦ ?_⟩
  · have h1 := hd ⟨p, hp⟩
    simpa only [paperVertexPatchPoly, FiniteElement.pprVertexFit_apply, P, y] using h1
  · have his : FiniteElement.IsDLSPA P y (fun s ↦ u (y s)) ⟨p, hp⟩ :=
      (FiniteElement.isDLSPA_iff_sum_abs_sq_le P y (fun s ↦ u (y s)) ⟨p, hp⟩).mpr fun q ↦
        hmin q.1 q.2
    have heq := congrArg Subtype.val
      ((FiniteElement.isDLSPA_iff_eq_dlspaProj P y hinj (fun s ↦ u (y s)) ⟨p, hp⟩).mp his)
    simpa only [paperVertexPatchPoly, FiniteElement.pprVertexFit_apply, P, y] using heq

private lemma cartesianPPR_nodal_eq_pprNodalGrad {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {r : ℕ}
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (ν : FiniteElement.CartesianNodeIdx M r) :
    FiniteElement.cartesianPPR a b M r hab hM2 hr u (FiniteElement.cartesianNode a b M r ν) =
      FiniteElement.pprNodalGrad (FiniteElement.cartesianNode a b M r)
        (fun _ ↦ FiniteElement.coordPolySubmodule (fun _ : Fin d ↦ r + 1))
        (FiniteElement.cartesianPatchNode a b M r hM2)
        (FiniteElement.isNodallyInjective_cartesianPatchNode hab hM2 hr)
        (FiniteElement.pprVertexWeight M r) u ν := by
  have hM1 : ∀ k, 1 ≤ M k := fun k ↦ by have := hM2 k; omega
  rw [FiniteElement.cartesianPPR_apply, FiniteElement.pprRecoveredGrad_apply]
  refine (Finset.sum_eq_single ν (fun μ _ hμν ↦ ?_) (fun hν ↦ absurd (Finset.mem_univ ν) hν)).trans
    ?_
  · rw [FiniteElement.tensorLagrangeBasis_cartesianNode hab hM1 hr μ ν,
      ite_eq_right_iff.mpr fun h ↦ absurd h hμν, zero_smul]
  · rw [FiniteElement.tensorLagrangeBasis_cartesianNode hab hM1 hr ν ν,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_smul]

/-- Vertex-node evaluation formula (`ex_article.tex:96`): at any coarse mesh vertex
`z_ν = z_{r v₀}`, `(G_h u)(z_ν) = ∇ p_{z_{v₀}}(z_ν)`. -/
theorem paperPPR_at_vertex_node {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {r : ℕ}
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) {ν : FiniteElement.CartesianNodeIdx M r}
    {v₀ : FiniteElement.CartesianVertexIdx M} (hν : ∀ k, (ν k).1 = r * (v₀ k).1) :
    FiniteElement.cartesianPPR a b M r hab hM2 hr u (FiniteElement.cartesianNode a b M r ν) =
      ∇ ((paperVertexPatchPoly a b M r hab hM2 hr u v₀).1)
        (FiniteElement.cartesianNode a b M r ν) := by
  rw [cartesianPPR_nodal_eq_pprNodalGrad, FiniteElement.pprNodalGrad_apply]
  simp_rw [FiniteElement.pprVertexWeight_vertex hr hν]
  refine (Finset.sum_eq_single v₀ (fun v _ hv ↦ by simp [hv])
    (fun hv ↦ absurd (Finset.mem_univ v₀) hv)).trans ?_
  simp [paperVertexPatchPoly]

/-- Edge-node convex combination formula (`ex_article.tex:100-102`): at a node `z_ν` lying
strictly on an edge between adjacent coarse vertices `v₁, v₂` along coordinate `k₀`
(`r * e₀ < (ν k₀).1 < r * (e₀ + 1)` and `(ν k).1 = r * (v_other k).1` for `k ≠ k₀`),
`(G_h u)(z_ν) = β • ∇ p_{v₁}(z_ν) + (1 - β) • ∇ p_{v₂}(z_ν)`, where
`β = dist z_ν z_{v₂} / dist z_{v₁} z_{v₂}` and `1 - β = dist z_ν z_{v₁} / dist z_{v₁} z_{v₂}`. -/
theorem paperPPR_at_edge_node {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {r : ℕ}
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) {ν : FiniteElement.CartesianNodeIdx M r}
    (k₀ : Fin d) {e₀ : ℕ} (he₀ : e₀ < M k₀) (hmod : (ν k₀).1 % r ≠ 0)
    (hk₀_bd : r * e₀ < (ν k₀).1 ∧ (ν k₀).1 < r * (e₀ + 1))
    (v_other : ∀ k, k ≠ k₀ → Fin (M k + 1))
    (hother : ∀ (k : Fin d) (hk : k ≠ k₀), (ν k).1 = r * (v_other k hk).1) :
    let v₁ : FiniteElement.CartesianVertexIdx M := fun k ↦
      if hk : k = k₀ then ⟨e₀, hk ▸ Nat.lt_succ_of_lt he₀⟩ else v_other k hk
    let v₂ : FiniteElement.CartesianVertexIdx M := fun k ↦
      if hk : k = k₀ then ⟨e₀ + 1, hk ▸ Nat.succ_le_succ he₀⟩ else v_other k hk
    let zν := FiniteElement.cartesianNode a b M r ν
    let zv₁ := FiniteElement.cartesianNode a b M r (fun k ↦ ⟨r * (v₁ k).1, by
      have := (v₁ k).isLt; nlinarith [Nat.zero_lt_of_ne_zero (by omega : r ≠ 0)]⟩)
    let zv₂ := FiniteElement.cartesianNode a b M r (fun k ↦ ⟨r * (v₂ k).1, by
      have := (v₂ k).isLt; nlinarith [Nat.zero_lt_of_ne_zero (by omega : r ≠ 0)]⟩)
    let β := dist zν zv₂ / dist zv₁ zv₂
    0 < dist zv₁ zv₂ ∧ 0 < β ∧ β < 1 ∧ 1 - β = dist zν zv₁ / dist zv₁ zv₂ ∧
    FiniteElement.cartesianPPR a b M r hab hM2 hr u zν =
      β • ∇ ((paperVertexPatchPoly a b M r hab hM2 hr u v₁).1) zν +
      (1 - β) • ∇ ((paperVertexPatchPoly a b M r hab hM2 hr u v₂).1) zν := by
  intro v₁ v₂ zν zv₁ zv₂ β
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hMk₀ : (0 : ℝ) < M k₀ := Nat.cast_pos.mpr (by have := hM2 k₀; omega)
  have hba₀ : 0 < b k₀ - a k₀ := sub_pos.mpr (hab k₀)
  have hrM₀ : (0 : ℝ) < (r * M k₀ : ℕ) := by push_cast; exact mul_pos hr_pos hMk₀
  have hdiv : (ν k₀).1 / r = e₀ := le_antisymm
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hr).mpr (by nlinarith [hk₀_bd.2])))
    ((Nat.le_div_iff_mul_le hr).mpr (by nlinarith [hk₀_bd.1]))
  have hdm : r * e₀ + (ν k₀).1 % r = (ν k₀).1 := by
    have := Nat.div_add_mod (ν k₀).1 r; rw [hdiv] at this; exact this
  have hmod_pos : 0 < (ν k₀).1 % r := Nat.pos_of_ne_zero hmod
  have hmod_lt : (ν k₀).1 % r < r := Nat.mod_lt _ hr
  let t : ℝ := (((ν k₀).1 % r : ℕ) : ℝ) / (r : ℝ)
  have ht0 : 0 < t := div_pos (Nat.cast_pos.mpr hmod_pos) hr_pos
  have ht1 : t < 1 := (div_lt_one hr_pos).mpr (Nat.cast_lt.mpr hmod_lt)
  have hz_diff_coord : ∀ (x y : EuclideanSpace ℝ (Fin d)),
      (∀ k, k ≠ k₀ → x k = y k) → dist x y = |x k₀ - y k₀| := fun x y hxy ↦ by
    rw [EuclideanSpace.dist_eq, Finset.sum_eq_single k₀
      (fun k _ hk ↦ by rw [hxy k hk, dist_self, sq_eq_zero_iff])
      (fun hk ↦ absurd (Finset.mem_univ k₀) hk), Real.sqrt_sq_eq_abs, Real.dist_eq, abs_abs]
  have hv₁_other : ∀ k, k ≠ k₀ → zν k = zv₁ k := fun k hk ↦ by
    have hr0 : r ≠ 0 := by omega
    have hMk : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hM2 k; omega)
    dsimp [zν, zv₁]
    rw [FiniteElement.cartesianNode_apply, FiniteElement.cartesianNode_apply,
      FiniteElement.uniformNode1D_apply, FiniteElement.uniformNode1D_apply]
    have hval : (v₁ k).1 = (v_other k hk).1 := by simp [v₁, hk]
    dsimp only; rw [hother k hk, hval]
  have hv₂_other : ∀ k, k ≠ k₀ → zν k = zv₂ k := fun k hk ↦ by
    have hr0 : r ≠ 0 := by omega
    have hMk : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hM2 k; omega)
    dsimp [zν, zv₂]
    rw [FiniteElement.cartesianNode_apply, FiniteElement.cartesianNode_apply,
      FiniteElement.uniformNode1D_apply, FiniteElement.uniformNode1D_apply]
    have hval : (v₂ k).1 = (v_other k hk).1 := by simp [v₂, hk]
    dsimp only; rw [hother k hk, hval]
  have h12_other : ∀ k, k ≠ k₀ → zv₁ k = zv₂ k := fun k hk ↦ (hv₁_other k hk).symm.trans
    (hv₂_other k hk)
  have hstep : (0 : ℝ) < (b k₀ - a k₀) / (M k₀ : ℝ) := div_pos hba₀ hMk₀
  have hzν0 : zν k₀ = a k₀ + ((e₀ : ℝ) + t) * ((b k₀ - a k₀) / (M k₀ : ℝ)) := by
    dsimp [zν]; rw [FiniteElement.cartesianNode_apply, FiniteElement.uniformNode1D_apply, ← hdm]
    dsimp [t]; push_cast; field_simp [hr_pos.ne', hMk₀.ne']
  have hzv₁0 : zv₁ k₀ = a k₀ + (e₀ : ℝ) * ((b k₀ - a k₀) / (M k₀ : ℝ)) := by
    dsimp [zv₁, v₁]; rw [FiniteElement.cartesianNode_apply, FiniteElement.uniformNode1D_apply]
    simp only [↓reduceDIte]; push_cast; field_simp [hr_pos.ne', hMk₀.ne']
  have hzv₂0 : zv₂ k₀ = a k₀ + ((e₀ : ℝ) + 1) * ((b k₀ - a k₀) / (M k₀ : ℝ)) := by
    dsimp [zv₂, v₂]; rw [FiniteElement.cartesianNode_apply, FiniteElement.uniformNode1D_apply]
    simp only [↓reduceDIte]; push_cast; field_simp [hr_pos.ne', hMk₀.ne']
  have hd12 : dist zv₁ zv₂ = (b k₀ - a k₀) / (M k₀ : ℝ) := by
    rw [hz_diff_coord zv₁ zv₂ h12_other, hzv₁0, hzv₂0]
    have hsub : a k₀ + (e₀ : ℝ) * ((b k₀ - a k₀) / (M k₀ : ℝ)) -
        (a k₀ + ((e₀ : ℝ) + 1) * ((b k₀ - a k₀) / (M k₀ : ℝ))) =
        -((b k₀ - a k₀) / (M k₀ : ℝ)) := by ring
    rw [hsub, abs_neg, abs_of_pos hstep]
  have hdν2 : dist zν zv₂ = (1 - t) * ((b k₀ - a k₀) / (M k₀ : ℝ)) := by
    rw [hz_diff_coord zν zv₂ hv₂_other, hzν0, hzv₂0]
    have hsub : a k₀ + ((e₀ : ℝ) + t) * ((b k₀ - a k₀) / (M k₀ : ℝ)) -
        (a k₀ + ((e₀ : ℝ) + 1) * ((b k₀ - a k₀) / (M k₀ : ℝ))) =
        -((1 - t) * ((b k₀ - a k₀) / (M k₀ : ℝ))) := by ring
    rw [hsub, abs_neg, abs_of_pos (mul_pos (sub_pos.mpr ht1) hstep)]
  have hdν1 : dist zν zv₁ = t * ((b k₀ - a k₀) / (M k₀ : ℝ)) := by
    rw [hz_diff_coord zν zv₁ hv₁_other, hzν0, hzv₁0]
    have hsub : a k₀ + ((e₀ : ℝ) + t) * ((b k₀ - a k₀) / (M k₀ : ℝ)) -
        (a k₀ + (e₀ : ℝ) * ((b k₀ - a k₀) / (M k₀ : ℝ))) =
        t * ((b k₀ - a k₀) / (M k₀ : ℝ)) := by ring
    rw [hsub, abs_of_pos (mul_pos ht0 hstep)]
  have hβ_eq : β = 1 - t := by dsimp [β]; rw [hdν2, hd12, mul_div_cancel_right₀ _ hstep.ne']
  have h1β_eq : 1 - β = t := by rw [hβ_eq]; ring
  have hv12_ne : v₁ ≠ v₂ := fun h ↦ by
    have hv := congrArg (fun v : FiniteElement.CartesianVertexIdx M ↦ (v k₀).1) h
    simp [v₁, v₂] at hv
  have hw_other : ∀ (v : FiniteElement.CartesianVertexIdx M),
      v ≠ v₁ → v ≠ v₂ → FiniteElement.pprVertexWeight M r ν v = 0 := fun v hv1 hv2 ↦ by
    rw [FiniteElement.pprVertexWeight_apply]
    by_cases hk0_eq : (v k₀).1 = e₀ ∨ (v k₀).1 = e₀ + 1
    · have hex : ∃ k, v k ≠ v₁ k ∧ v k ≠ v₂ k := by
        by_contra hno; push Not at hno
        have h_all : ∀ (k : Fin d) (hk : k ≠ k₀), v k = v_other k hk := fun k hk ↦ by
          by_cases he1 : v k = v₁ k
          · simpa [v₁, hk] using he1
          · simpa [v₂, hk] using hno k he1
        rcases hk0_eq with h0 | h0
        · apply hv1; ext k; by_cases hk : k = k₀
          · subst hk; simp [v₁, h0]
          · simp [v₁, hk, h_all k hk]
        · apply hv2; ext k; by_cases hk : k = k₀
          · subst hk; simp [v₂, h0]
          · simp [v₂, hk, h_all k hk]
      obtain ⟨k, hne1, hne2⟩ := hex
      have hk_ne : k ≠ k₀ := fun h ↦ by
        subst h
        rcases hk0_eq with h0 | h0
        · exact hne1 (Fin.ext (by simp [v₁, h0]))
        · exact hne2 (Fin.ext (by simp [v₂, h0]))
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rw [FiniteElement.pprWeight1D_vertex hr (hother k hk_ne)]
      rw [ite_eq_right (fun h ↦ hne1 (by simpa [v₁, hk_ne] using h))]
    · refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
      rw [FiniteElement.pprWeight1D_def, ite_eq_right hmod, hdiv]
      push Not at hk0_eq
      rw [ite_eq_right hk0_eq.1, ite_eq_right hk0_eq.2]
  have hw1 : FiniteElement.pprVertexWeight M r ν v₁ = β := by
    rw [hβ_eq, FiniteElement.pprVertexWeight_apply,
      Finset.prod_eq_single k₀ (fun k _ hk ↦ by
        rw [FiniteElement.pprWeight1D_vertex hr (hother k hk), ite_eq_left (by simp [v₁, hk])])
        (fun h ↦ absurd (Finset.mem_univ k₀) h),
      FiniteElement.pprWeight1D_def, ite_eq_right hmod, hdiv, ite_eq_left (by simp [v₁])]
  have hw2 : FiniteElement.pprVertexWeight M r ν v₂ = 1 - β := by
    rw [h1β_eq, FiniteElement.pprVertexWeight_apply,
      Finset.prod_eq_single k₀ (fun k _ hk ↦ by
        rw [FiniteElement.pprWeight1D_vertex hr (hother k hk), ite_eq_left (by simp [v₂, hk])])
        (fun h ↦ absurd (Finset.mem_univ k₀) h),
      FiniteElement.pprWeight1D_def, ite_eq_right hmod, hdiv, ite_eq_right (by simp [v₂]),
      ite_eq_left (by simp [v₂])]
  refine ⟨hd12.symm ▸ hstep, hβ_eq.symm ▸ sub_pos.mpr ht1, hβ_eq.symm ▸ sub_lt_self 1 ht0, ?_, ?_⟩
  · rw [h1β_eq, hdν1, hd12, mul_div_cancel_right₀ _ hstep.ne']
  · change FiniteElement.cartesianPPR a b M r hab hM2 hr u
        (FiniteElement.cartesianNode a b M r ν) = _
    rw [cartesianPPR_nodal_eq_pprNodalGrad, FiniteElement.pprNodalGrad_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₁),
      ← Finset.add_sum_erase (Finset.univ.erase v₁) _
        (Finset.mem_erase.mpr ⟨hv12_ne.symm, Finset.mem_univ v₂⟩)]
    have hrest : ∑ v ∈ (Finset.univ.erase v₁).erase v₂,
        FiniteElement.pprVertexWeight M r ν v •
          ∇ (FiniteElement.pprVertexFit
              (fun _ : FiniteElement.CartesianVertexIdx M ↦
                FiniteElement.coordPolySubmodule (fun _ : Fin d ↦ r + 1))
              (FiniteElement.cartesianPatchNode a b M r hM2)
              (FiniteElement.isNodallyInjective_cartesianPatchNode hab hM2 hr) u v).1
            (FiniteElement.cartesianNode a b M r ν) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hv
        rw [hw_other v hv.2.1 hv.1, zero_smul]
    rw [hrest, add_zero, hw1, hw2]; rfl

/-- General nodal recovery convex combination formula covering face and internal nodes
(`ex_article.tex:100-102`): for any node `ν` belonging to closed cell `α`, `(G_h u)(z_ν)` is a
convex combination (weights `pprVertexWeight M r ν v ≥ 0`, sum `1`) over only the `2^d` corner
vertices `v` of cell `α`. -/
theorem paperPPR_at_general_node_convex_comb {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {r : ℕ}
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) {α : FiniteElement.CartesianCellIdx M}
    {ν : FiniteElement.CartesianNodeIdx M r}
    (hν : ∀ k, r * (α k).1 ≤ (ν k).1 ∧ (ν k).1 ≤ r * ((α k).1 + 1)) :
    let cornerSet : Finset (FiniteElement.CartesianVertexIdx M) :=
      Finset.univ.filter fun v ↦ ∀ k, (α k).1 ≤ (v k).1 ∧ (v k).1 ≤ (α k).1 + 1
    (∀ v ∈ cornerSet, 0 ≤ FiniteElement.pprVertexWeight M r ν v) ∧
    (∑ v ∈ cornerSet, FiniteElement.pprVertexWeight M r ν v = 1) ∧
    FiniteElement.cartesianPPR a b M r hab hM2 hr u (FiniteElement.cartesianNode a b M r ν) =
      ∑ v ∈ cornerSet,
        FiniteElement.pprVertexWeight M r ν v •
          ∇ ((paperVertexPatchPoly a b M r hab hM2 hr u v).1)
            (FiniteElement.cartesianNode a b M r ν) := by
  intro cornerSet
  refine ⟨fun v _ ↦ FiniteElement.pprVertexWeight_nonneg hr ν v, ?_, ?_⟩
  · rw [← FiniteElement.sum_pprVertexWeight hr ν]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦
      FiniteElement.pprVertexWeight_eq_zero_of_not_cell_corner hr hν
        (by simpa [cornerSet] using hv)
  · rw [cartesianPPR_nodal_eq_pprNodalGrad, FiniteElement.pprNodalGrad_apply]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦ ?_).symm
    rw [FiniteElement.pprVertexWeight_eq_zero_of_not_cell_corner hr hν
      (by simpa [cornerSet] using hv), zero_smul]

/-- Section 2 local recovery indicator `η_K = ‖G_h u_h - ∇u_h‖_{L^2(K)}` on Cartesian cell `α`. -/
def paperLocalIndicator {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, a k < b k) (α : FiniteElement.CartesianCellIdx M)
    (G_h : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))))
    (u_h : TauCeti.Wkp volume (FiniteElement.openBox a b) 2 1) : ℝ :=
  FiniteElement.localErrorIndicator (FiniteElement.meshCell_le hab α) G_h u_h

/-- Section 2 global recovery indicator `η_h = ‖G_h u_h - ∇u_h‖_{L^2(Ω)}` (`ex_article.tex:104`). -/
def paperGlobalIndicator {d : ℕ} (a b : Fin d → ℝ)
    (G_h : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))))
    (u_h : TauCeti.Wkp volume (FiniteElement.openBox a b) 2 1) : ℝ :=
  FiniteElement.globalErrorIndicator (FiniteElement.openBox a b) G_h u_h

theorem paperGlobalIndicator_eq_sqrt_sum {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k)
    (G_h : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))))
    (u_h : TauCeti.Wkp volume (FiniteElement.openBox a b) 2 1) :
    paperGlobalIndicator a b G_h u_h =
      √(∑ α : FiniteElement.CartesianCellIdx M,
        paperLocalIndicator hab α G_h u_h ^ 2) :=
  FiniteElement.globalErrorIndicator_eq_sqrt_sum_meshCell hab hM G_h u_h

end Section2Framework

/-! ### 2. Section 2.1 Consistency, Boundedness, Superconvergence & Asymptotic Exactness -/

section Section2Properties

/-- Section 2.1 Consistency Part 1 (`eq:ppr`, `ex_article.tex:112-114`): exact `P_{r+1}` gradient
preservation `G_h I_h^r p = ∇p`. -/
theorem paperPPR_poly_preservation {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {r : ℕ}
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ FiniteElement.totalDegreePolySubmodule d (r + 1))
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))) :
    FiniteElement.cartesianPPR a b M r hab hM2 hr
        (FiniteElement.tensorLagrangeInterp a b M r p) x = ∇ p x :=
  FiniteElement.cartesianPPR_interp_eq_gradient hab hM2 hr hp hx

/-- Section 2.1 Consistency Part 2 (`eq:consistency`, `ex_article.tex:115-118`, `W^{r+2, ∞}(Ω)`
version): for all `d ≥ 1, r ≥ 1` and `u ∈ W^{r+2, ∞}(openBox a b)` with continuous representative
`f`, `‖∇u - G_h I_h^r u‖_{L^2(Ω)} ≤ C * |Ω|^{1/2} * h^{r+1} * |u|_{W^{r+2,∞}(Ω)}`. -/
theorem paperPPR_consistency_wkpTop {d r : ℕ} (hd : 0 < d) (hr : 1 ≤ r) {γ : ℝ} (hγ1 : 1 ≤ γ) :
    ∃ C > 0, ∀ {a b : Fin d → ℝ} {M : Fin d → ℕ} (hab : ∀ k, a k < b k)
      (hM2 : ∀ k, 2 ≤ M k),
      FiniteElement.HasBoundedAspectRatio (fun _ ↦ 0)
        (fun k ↦ (b k - a k) / (M k : ℝ)) γ →
      ∀ (u : TauCeti.Wkp volume (FiniteElement.openBox a b) ⊤ (r + 2))
        (f : EuclideanSpace ℝ (Fin d) → ℝ),
        ContinuousOn f (closure (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))) →
        (TauCeti.Wkp.value (r + 2) u : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))] f →
        let _instQ : IsFiniteMeasure
            (volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))) :=
          ⟨by
            rw [Measure.restrict_apply_univ]
            exact (FiniteElement.volume_openBox_ne_top a b).lt_top⟩
        FiniteElement.recoveredGradientErrorNorm (FiniteElement.openBox a b)
          (TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top (TauCeti.Wkp.firstOrder (r + 1) u))
          (FiniteElement.cartesianPPRToLpLM a b M r hab hM2 hr
            (fun ν ↦ f (FiniteElement.cartesianNode a b M r ν))) ≤
          C * ((∏ k, (b k - a k)) ^ ((1 : ℝ) / 2)) *
            (FiniteElement.cartesianMeshSize a b M) ^ (r + 1) *
            ‖TauCeti.Wkp.iteratedGradient (r + 1) u‖ := by
  obtain ⟨C, hC, hcons⟩ := FiniteElement.exists_cartesianPPR_wkpTop_consistency_const hd hr hγ1
  refine ⟨C, hC, fun {a b M} hab hM2 hγ u f hf hu ↦ ?_⟩
  intro _instQ
  let w1 : TauCeti.Wkp volume (FiniteElement.openBox a b) 2 1 :=
    TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top (TauCeti.Wkp.firstOrder (r + 1) u)
  change FiniteElement.recoveredGradientErrorNorm (FiniteElement.openBox a b) w1 _ ≤ _
  rw [FiniteElement.recoveredGradientErrorNorm_def, TauCeti.Wkp.iteratedGradient_zero w1]
  exact hcons hab hM2 hγ u f hf hu

/-- Section 2.1 Consistency (`eq:consistency`, supercritical `H^{r+2}(Ω)` version for
`d < 2 * (r + 2)`, e.g. `d = 2, 3` and `r ≥ 1`):
`‖∇u - G_h I_h^r u‖_{L^2} ≤ C h^{r+1} |u|_{H^{r+2}}`. -/
theorem paperPPR_consistency_h_sobolev {d r : ℕ} (hd : 0 < d) (hr : 1 ≤ r)
    (hdim : d < 2 * (r + 2)) {γ : ℝ} (hγ1 : 1 ≤ γ) :
    ∃ C > 0, ∀ {a b : Fin d → ℝ} {M : Fin d → ℕ} (hab : ∀ k, a k < b k)
      (hM2 : ∀ k, 2 ≤ M k),
      FiniteElement.HasBoundedAspectRatio (fun _ ↦ 0)
        (fun k ↦ (b k - a k) / (M k : ℝ)) γ →
      ∀ (u : TauCeti.Wkp volume (FiniteElement.openBox a b) 2 (r + 2))
        (f : EuclideanSpace ℝ (Fin d) → ℝ),
        ContinuousOn f (closure (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))) →
        (TauCeti.Wkp.value (r + 2) u : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))] f →
        FiniteElement.recoveredGradientErrorNorm (FiniteElement.openBox a b)
          (FiniteElement.lowerOrderN (FiniteElement.openBox a b) (by omega : 1 ≤ r + 2) u)
          (FiniteElement.cartesianPPRToLpLM a b M r hab hM2 hr
            (fun ν ↦ f (FiniteElement.cartesianNode a b M r ν))) ≤
          C * (FiniteElement.cartesianMeshSize a b M) ^ (r + 1) *
            FiniteElement.sobolevSeminorm (FiniteElement.openBox a b) (r + 2) (r + 2) le_rfl u := by
  obtain ⟨C, hC, hcons⟩ := FiniteElement.exists_cartesianPPR_h_consistency_const hd hr hdim hγ1
  refine ⟨C, hC, fun hab hM2 hγ u f hf hu ↦ ?_⟩
  rw [FiniteElement.recoveredGradientErrorNorm_def]
  exact hcons hab hM2 hγ u f hf hu

/-- Section 2.1 Boundedness (`eq:bdd`, `ex_article.tex:120-123`): on every cell `K = Q_α` and its
super-patch `Ω_K = cellSuperPatch a b M α`, `‖G_h v_h‖_{L^2(K)} ≤ C * |v_h|_{H^1(Ω_K)}`. -/
theorem paperPPR_cell_boundedness {d r : ℕ} (hd : 0 < d) (hr : 1 ≤ r) {γ : ℝ} (hγ1 : 1 ≤ γ) :
    ∃ C > 0, ∀ (a b : Fin d → ℝ) (M : Fin d → ℕ) (hab : ∀ k, a k < b k)
      (hM2 : ∀ k, 2 ≤ M k),
      FiniteElement.HasBoundedAspectRatio (fun _ ↦ 0)
        (fun k ↦ (b k - a k) / (M k : ℝ)) γ →
      ∀ (c : FiniteElement.CartesianNodeIdx M r → ℝ) (α : FiniteElement.CartesianCellIdx M),
        (eLpNorm (FiniteElement.cartesianPPRToLpLM a b M r hab hM2 hr c) 2
          (volume.restrict
            (FiniteElement.meshCell a b M α : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
          C * FiniteElement.sobolevSeminorm (FiniteElement.cellSuperPatch a b M α) 1 1 le_rfl
            (TauCeti.Wkp.restrictL (FiniteElement.cellSuperPatch_le hab hM2 α) 1
              (FiniteElement.tensorLagrangeToWkp a b M r hab
                (fun k ↦ by have := hM2 k; omega) hr c)) :=
  FiniteElement.exists_cartesianPPR_local_bounded_const hd hr hγ1

/-- Section 2.1 Superconvergence from supercloseness (`eq:supercloseness` → `eq:superconvergence`,
`ex_article.tex:125-137`) on concrete `W^{r+2, ∞}(openBox a b)` solutions and `cartesianPPR`:
zero free consistency or boundedness constant callbacks — both constants are derived from
`exists_cartesianPPR_wkpTop_consistency_const` and `exists_cartesianPPR_bounded_const`. -/
theorem paperPPR_superconvergence_of_supercloseness_wkpTop {d r : ℕ} (hd : 0 < d) (hr : 1 ≤ r)
    (a b : Fin d → ℝ) (hab : ∀ k, a k < b k) {γ ρ C_sc : ℝ} (hγ1 : 1 ≤ γ) (hρ1 : ρ ≤ 1)
    (u : TauCeti.Wkp volume (FiniteElement.openBox a b) ⊤ (r + 2))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContinuousOn f (closure (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : (TauCeti.Wkp.value (r + 2) u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))] f) :
    let _instQ : IsFiniteMeasure
        (volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (FiniteElement.volume_openBox_ne_top a b).lt_top⟩
    ∃ C_sup > 0, ∀ {M : Fin d → ℕ} (hM2 : ∀ k, 2 ≤ M k),
      FiniteElement.HasBoundedAspectRatio (fun _ ↦ 0)
        (fun k ↦ (b k - a k) / (M k : ℝ)) γ →
      ∀ (c_h : FiniteElement.CartesianNodeIdx M r → ℝ),
        FiniteElement.sobolevSeminorm (FiniteElement.openBox a b) 1 1 le_rfl
          (FiniteElement.tensorLagrangeToWkp a b M r hab
              (fun k ↦ by have := hM2 k; omega) hr
              (fun ν ↦ f (FiniteElement.cartesianNode a b M r ν)) -
            FiniteElement.tensorLagrangeToWkp a b M r hab
              (fun k ↦ by have := hM2 k; omega) hr c_h) ≤
          C_sc * (FiniteElement.cartesianMeshSize a b M) ^ ((r : ℝ) + ρ) →
        FiniteElement.recoveredGradientErrorNorm (FiniteElement.openBox a b)
          (TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top (TauCeti.Wkp.firstOrder (r + 1) u))
          (FiniteElement.cartesianPPRToLpLM a b M r hab hM2 hr c_h) ≤
          C_sup * (FiniteElement.cartesianMeshSize a b M) ^ ((r : ℝ) + ρ) := by
  intro _instQ
  obtain ⟨C_top, hC_top, hcons⟩ := paperPPR_consistency_wkpTop hd hr hγ1
  obtain ⟨C_bdd, hC_bdd, hbdd⟩ := FiniteElement.exists_cartesianPPR_bounded_const hd hr hγ1
  let H₀ := FiniteElement.boxMeshSize a b
  let C_cons : ℝ := C_top * ((∏ k, (b k - a k)) ^ ((1 : ℝ) / 2)) *
    ‖TauCeti.Wkp.iteratedGradient (r + 1) u‖
  let C_sup : ℝ := C_cons * H₀ ^ (1 - ρ) + C_bdd * max C_sc 0 + 1
  have hH₀_pos : 0 < H₀ := FiniteElement.boxMeshSize_pos hd hab
  have hC_sup_pos : 0 < C_sup := by
    dsimp [C_sup, C_cons]
    have hvol_nn : 0 ≤ ∏ k, (b k - a k) := Finset.prod_nonneg fun k _ ↦ (sub_pos.mpr (hab k)).le
    have h1 := mul_nonneg
      (mul_nonneg (mul_nonneg hC_top.le (Real.rpow_nonneg hvol_nn ((1 : ℝ) / 2)))
        (norm_nonneg (TauCeti.Wkp.iteratedGradient (r + 1) u)))
      (Real.rpow_nonneg hH₀_pos.le (1 - ρ))
    have h2 := mul_nonneg hC_bdd.le (le_max_right C_sc 0)
    linarith
  refine ⟨C_sup, hC_sup_pos, fun {M} hM2 hγ c_h hsc ↦ ?_⟩
  have hM1 : ∀ k, 1 ≤ M k := fun k ↦ by have := hM2 k; omega
  have hh_pos : 0 < FiniteElement.cartesianMeshSize a b M :=
    FiniteElement.cartesianMeshSize_pos hd hab hM1
  have hh_le : FiniteElement.cartesianMeshSize a b M ≤ H₀ := by
    dsimp only [H₀]
    rw [FiniteElement.cartesianMeshSize_def, FiniteElement.boxMeshSize_def,
      FiniteElement.boxMeshSize_def]
    split_ifs with hne
    · refine Finset.sup'_le hne _ fun k _ ↦ ?_
      have hba : 0 < b k - a k := sub_pos.mpr (hab k)
      have hMk : (1 : ℝ) ≤ (M k : ℝ) := by exact_mod_cast hM1 k
      have hdiv : (b k - a k) / (M k : ℝ) ≤ b k - a k := div_le_self hba.le hMk
      rw [sub_zero]
      exact hdiv.trans (Finset.le_sup' (fun i : Fin d ↦ b i - a i) (Finset.mem_univ k))
    · exact absurd (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)) hne
  let u₁ : TauCeti.Wkp volume (FiniteElement.openBox a b) 2 1 :=
    TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top (TauCeti.Wkp.firstOrder (r + 1) u)
  let c_I : FiniteElement.CartesianNodeIdx M r → ℝ :=
    fun ν ↦ f (FiniteElement.cartesianNode a b M r ν)
  let u_I := FiniteElement.tensorLagrangeToWkp a b M r hab hM1 hr c_I
  let u_h := FiniteElement.tensorLagrangeToWkp a b M r hab hM1 hr c_h
  let g_I := FiniteElement.cartesianPPRToLpLM a b M r hab hM2 hr c_I
  let g_h := FiniteElement.cartesianPPRToLpLM a b M r hab hM2 hr c_h
  have hcons_m : FiniteElement.recoveredGradientErrorNorm (FiniteElement.openBox a b) u₁ g_I ≤
      C_cons * (FiniteElement.cartesianMeshSize a b M) ^ (r + 1) := by
    refine (hcons hab hM2 hγ u f hf hu).trans_eq ?_
    dsimp [C_cons]; ring
  have hbdd_m : ‖g_I - g_h‖ ≤
      C_bdd * FiniteElement.sobolevSeminorm (FiniteElement.openBox a b) 1 1 le_rfl (u_I - u_h) := by
    have hdiff : g_I - g_h = FiniteElement.cartesianPPRToLpLM a b M r hab hM2 hr (c_I - c_h) :=
      (map_sub (FiniteElement.cartesianPPRToLpLM a b M r hab hM2 hr) c_I c_h).symm
    have hdiff_u : u_I - u_h = FiniteElement.tensorLagrangeToWkp a b M r hab hM1 hr (c_I - c_h) :=
      (map_sub (FiniteElement.tensorLagrangeToWkp a b M r hab hM1 hr) c_I c_h).symm
    rw [hdiff, hdiff_u]
    exact hbdd a b M hab hM2 hγ (c_I - c_h)
  have hsc_m : FiniteElement.sobolevSeminorm (FiniteElement.openBox a b) 1 1 le_rfl (u_I - u_h) ≤
      max C_sc 0 * (FiniteElement.cartesianMeshSize a b M) ^ ((r : ℝ) + ρ) :=
    hsc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hh_pos.le _))
  have hsup_raw := FiniteElement.superconvergence_of_supercloseness hh_pos hh_le hρ1 hC_bdd.le
    hcons_m hbdd_m hsc_m
  exact hsup_raw.trans (mul_le_mul_of_nonneg_right (by dsimp [C_sup]; linarith)
    (Real.rpow_nonneg hh_pos.le _))

/-- Section 2.1 Superconvergence from supercloseness in the supercritical `H^{r+2}` regime
(`d < 2 * (r + 2)`, e.g. `d = 2, 3` for all `r ≥ 1`), deriving both consistency and boundedness
constants internally. -/
theorem paperPPR_superconvergence_of_supercloseness_h_sobolev {d r : ℕ} (hd : 0 < d) (hr : 1 ≤ r)
    (hdim : d < 2 * (r + 2)) (a b : Fin d → ℝ) (hab : ∀ k, a k < b k)
    {γ ρ C_sc : ℝ} (hγ1 : 1 ≤ γ) (hρ1 : ρ ≤ 1)
    (u : TauCeti.Wkp volume (FiniteElement.openBox a b) 2 (r + 2))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContinuousOn f (closure (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : (TauCeti.Wkp.value (r + 2) u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))] f) :
    ∃ C_sup > 0, ∀ {M : Fin d → ℕ} (hM2 : ∀ k, 2 ≤ M k),
      FiniteElement.HasBoundedAspectRatio (fun _ ↦ 0)
        (fun k ↦ (b k - a k) / (M k : ℝ)) γ →
      ∀ (c_h : FiniteElement.CartesianNodeIdx M r → ℝ),
        FiniteElement.sobolevSeminorm (FiniteElement.openBox a b) 1 1 le_rfl
          (FiniteElement.tensorLagrangeToWkp a b M r hab
              (fun k ↦ by have := hM2 k; omega) hr
              (fun ν ↦ f (FiniteElement.cartesianNode a b M r ν)) -
            FiniteElement.tensorLagrangeToWkp a b M r hab
              (fun k ↦ by have := hM2 k; omega) hr c_h) ≤
          C_sc * (FiniteElement.cartesianMeshSize a b M) ^ ((r : ℝ) + ρ) →
        FiniteElement.recoveredGradientErrorNorm (FiniteElement.openBox a b)
          (FiniteElement.lowerOrderN (FiniteElement.openBox a b) (by omega : 1 ≤ r + 2) u)
          (FiniteElement.cartesianPPRToLpLM a b M r hab hM2 hr c_h) ≤
          C_sup * (FiniteElement.cartesianMeshSize a b M) ^ ((r : ℝ) + ρ) := by
  obtain ⟨C_h, hC_h, hcons⟩ := FiniteElement.exists_cartesianPPR_h_consistency_const hd hr hdim hγ1
  obtain ⟨C_bdd, hC_bdd, hbdd⟩ := FiniteElement.exists_cartesianPPR_bounded_const hd hr hγ1
  let H₀ := FiniteElement.boxMeshSize a b
  let C_cons : ℝ :=
    C_h * FiniteElement.sobolevSeminorm (FiniteElement.openBox a b) (r + 2) (r + 2) le_rfl u
  let C_sup : ℝ := C_cons * H₀ ^ (1 - ρ) + C_bdd * max C_sc 0 + 1
  have hH₀_pos : 0 < H₀ := FiniteElement.boxMeshSize_pos hd hab
  have hC_sup_pos : 0 < C_sup := by
    dsimp [C_sup, C_cons]
    have h1 := mul_nonneg (mul_nonneg hC_h.le
      (FiniteElement.sobolevSeminorm_nonneg (FiniteElement.openBox a b) (r + 2) (r + 2) le_rfl u))
      (Real.rpow_nonneg hH₀_pos.le (1 - ρ))
    have h2 := mul_nonneg hC_bdd.le (le_max_right C_sc 0)
    linarith
  refine ⟨C_sup, hC_sup_pos, fun {M} hM2 hγ c_h hsc ↦ ?_⟩
  have hM1 : ∀ k, 1 ≤ M k := fun k ↦ by have := hM2 k; omega
  have hh_pos : 0 < FiniteElement.cartesianMeshSize a b M :=
    FiniteElement.cartesianMeshSize_pos hd hab hM1
  have hh_le : FiniteElement.cartesianMeshSize a b M ≤ H₀ := by
    dsimp only [H₀]
    rw [FiniteElement.cartesianMeshSize_def, FiniteElement.boxMeshSize_def,
      FiniteElement.boxMeshSize_def]
    split_ifs with hne
    · refine Finset.sup'_le hne _ fun k _ ↦ ?_
      have hba : 0 < b k - a k := sub_pos.mpr (hab k)
      have hMk : (1 : ℝ) ≤ (M k : ℝ) := by exact_mod_cast hM1 k
      rw [sub_zero]
      exact (div_le_self hba.le hMk).trans
        (Finset.le_sup' (fun i : Fin d ↦ b i - a i) (Finset.mem_univ k))
    · exact absurd (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)) hne
  let u₁ := FiniteElement.lowerOrderN (FiniteElement.openBox a b) (by omega : 1 ≤ r + 2) u
  let c_I : FiniteElement.CartesianNodeIdx M r → ℝ :=
    fun ν ↦ f (FiniteElement.cartesianNode a b M r ν)
  let u_I := FiniteElement.tensorLagrangeToWkp a b M r hab hM1 hr c_I
  let u_h := FiniteElement.tensorLagrangeToWkp a b M r hab hM1 hr c_h
  let g_I := FiniteElement.cartesianPPRToLpLM a b M r hab hM2 hr c_I
  let g_h := FiniteElement.cartesianPPRToLpLM a b M r hab hM2 hr c_h
  have hcons_m : FiniteElement.recoveredGradientErrorNorm (FiniteElement.openBox a b) u₁ g_I ≤
      C_cons * (FiniteElement.cartesianMeshSize a b M) ^ (r + 1) := by
    rw [FiniteElement.recoveredGradientErrorNorm_def]
    exact (hcons hab hM2 hγ u f hf hu).trans_eq (by dsimp [C_cons]; ring)
  have hbdd_m : ‖g_I - g_h‖ ≤
      C_bdd * FiniteElement.sobolevSeminorm (FiniteElement.openBox a b) 1 1 le_rfl (u_I - u_h) := by
    have hdiff : g_I - g_h = FiniteElement.cartesianPPRToLpLM a b M r hab hM2 hr (c_I - c_h) :=
      (map_sub (FiniteElement.cartesianPPRToLpLM a b M r hab hM2 hr) c_I c_h).symm
    have hdiff_u : u_I - u_h = FiniteElement.tensorLagrangeToWkp a b M r hab hM1 hr (c_I - c_h) :=
      (map_sub (FiniteElement.tensorLagrangeToWkp a b M r hab hM1 hr) c_I c_h).symm
    rw [hdiff, hdiff_u]; exact hbdd a b M hab hM2 hγ (c_I - c_h)
  have hsc_m : FiniteElement.sobolevSeminorm (FiniteElement.openBox a b) 1 1 le_rfl (u_I - u_h) ≤
      max C_sc 0 * (FiniteElement.cartesianMeshSize a b M) ^ ((r : ℝ) + ρ) :=
    hsc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hh_pos.le _))
  exact (FiniteElement.superconvergence_of_supercloseness hh_pos hh_le hρ1 hC_bdd.le
    hcons_m hbdd_m hsc_m).trans (mul_le_mul_of_nonneg_right (by dsimp [C_sup]; linarith)
    (Real.rpow_nonneg hh_pos.le _))

/-- Two-sided error sandwich (`ex_article.tex:138-141`) instantiated on concrete `cartesianPPR`. -/
theorem paperPPR_two_sided_sandwich {d r : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (hr : 1 ≤ r)
    (u : TauCeti.Wkp volume (FiniteElement.openBox a b) 2 1)
    (c_h : FiniteElement.CartesianNodeIdx M r → ℝ) :
    let u_h := FiniteElement.tensorLagrangeToWkp a b M r hab
      (fun k ↦ by have := hM2 k; omega) hr c_h;
    let g_h := FiniteElement.cartesianPPRToLpLM a b M r hab hM2 hr c_h;
    -FiniteElement.recoveredGradientErrorNorm (FiniteElement.openBox a b) u g_h +
        paperGlobalIndicator a b g_h u_h ≤
      FiniteElement.gradientErrorNorm (FiniteElement.openBox a b) u u_h ∧
    FiniteElement.gradientErrorNorm (FiniteElement.openBox a b) u u_h ≤
      FiniteElement.recoveredGradientErrorNorm (FiniteElement.openBox a b) u g_h +
        paperGlobalIndicator a b g_h u_h := by
  intro u_h g_h
  exact FiniteElement.errorIndicator_two_sided_sandwich (FiniteElement.openBox a b) u _ _

/-- End-to-end asymptotic exactness (`eq:lower_bound` → `eq:148`, `ex_article.tex:142-150`) from
supercloseness + lower saturation on concrete `cartesianPPR` and `u ∈ W^{r+2, ∞}(Ω)`: derives
consistency, boundedness, and superconvergence internally and concludes
`|η_h / |u - u_h|_{H^1} - 1| ≤ C₃ * h^ρ` AND convergence of the effectivity index to `1` as
`h → 0⁺`. -/
theorem paperPPR_asymptotic_exactness_of_supercloseness_wkpTop {d r : ℕ} (hd : 0 < d) (hr : 1 ≤ r)
    (a b : Fin d → ℝ) (hab : ∀ k, a k < b k) {γ ρ C_sc C₁ : ℝ} (hγ1 : 1 ≤ γ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hC₁ : 0 < C₁)
    (u : TauCeti.Wkp volume (FiniteElement.openBox a b) ⊤ (r + 2))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContinuousOn f (closure (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : (TauCeti.Wkp.value (r + 2) u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))] f) :
    let _instQ : IsFiniteMeasure
        (volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (FiniteElement.volume_openBox_ne_top a b).lt_top⟩
    let u₁ : TauCeti.Wkp volume (FiniteElement.openBox a b) 2 1 :=
      TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top (TauCeti.Wkp.firstOrder (r + 1) u)
    ∃ C₃ > 0,
      (∀ {M : Fin d → ℕ} (hM2 : ∀ k, 2 ≤ M k),
        FiniteElement.HasBoundedAspectRatio (fun _ ↦ 0)
          (fun k ↦ (b k - a k) / (M k : ℝ)) γ →
        ∀ (c_h : FiniteElement.CartesianNodeIdx M r → ℝ),
          let u_h := FiniteElement.tensorLagrangeToWkp a b M r hab
            (fun k ↦ by have := hM2 k; omega) hr c_h
          let g_h := FiniteElement.cartesianPPRToLpLM a b M r hab hM2 hr c_h
          FiniteElement.sobolevSeminorm (FiniteElement.openBox a b) 1 1 le_rfl
            (FiniteElement.tensorLagrangeToWkp a b M r hab
                (fun k ↦ by have := hM2 k; omega) hr
                (fun ν ↦ f (FiniteElement.cartesianNode a b M r ν)) - u_h) ≤
            C_sc * (FiniteElement.cartesianMeshSize a b M) ^ ((r : ℝ) + ρ) →
          C₁ * (FiniteElement.cartesianMeshSize a b M) ^ r ≤
            FiniteElement.gradientErrorNorm (FiniteElement.openBox a b) u₁ u_h →
          |FiniteElement.effectivityIndex (paperGlobalIndicator a b g_h u_h)
              (FiniteElement.gradientErrorNorm (FiniteElement.openBox a b) u₁ u_h) - 1| ≤
            C₃ * (FiniteElement.cartesianMeshSize a b M) ^ ρ) ∧
      (∀ {ι : Type*} {l : Filter ι} {M : ι → Fin d → ℕ}
          {c_h : ∀ i, FiniteElement.CartesianNodeIdx (M i) r → ℝ},
        (∀ᶠ i in l, ∀ k, 2 ≤ M i k) →
        (∀ᶠ i in l, FiniteElement.HasBoundedAspectRatio (fun _ ↦ 0)
          (fun k ↦ (b k - a k) / (M i k : ℝ)) γ) →
        Tendsto (fun i ↦ FiniteElement.cartesianMeshSize a b (M i)) l (𝓝 0) →
        (∀ᶠ i in l, ∀ (hM1 : ∀ k, 1 ≤ M i k),
          FiniteElement.sobolevSeminorm (FiniteElement.openBox a b) 1 1 le_rfl
            (FiniteElement.tensorLagrangeToWkp a b (M i) r hab hM1 hr
                (fun ν ↦ f (FiniteElement.cartesianNode a b (M i) r ν)) -
              FiniteElement.tensorLagrangeToWkp a b (M i) r hab hM1 hr (c_h i)) ≤
            C_sc * (FiniteElement.cartesianMeshSize a b (M i)) ^ ((r : ℝ) + ρ)) →
        (∀ᶠ i in l, ∀ (hM1 : ∀ k, 1 ≤ M i k),
          C₁ * (FiniteElement.cartesianMeshSize a b (M i)) ^ r ≤
            FiniteElement.gradientErrorNorm (FiniteElement.openBox a b) u₁
              (FiniteElement.tensorLagrangeToWkp a b (M i) r hab hM1 hr (c_h i))) →
        Tendsto (fun i ↦
          if hM2 : ∀ k, 2 ≤ M i k then
            let u_h := FiniteElement.tensorLagrangeToWkp a b (M i) r hab
              (fun k ↦ by have := hM2 k; omega) hr (c_h i)
            let g_h := FiniteElement.cartesianPPRToLpLM a b (M i) r hab hM2 hr (c_h i)
            FiniteElement.effectivityIndex (paperGlobalIndicator a b g_h u_h)
              (FiniteElement.gradientErrorNorm (FiniteElement.openBox a b) u₁ u_h)
          else 1) l (𝓝 1)) := by
  intro _instQ u₁
  obtain ⟨C_sup, hC_sup, hsuper⟩ :=
    paperPPR_superconvergence_of_supercloseness_wkpTop hd hr a b hab hγ1 hρ1 u f hf hu
  refine ⟨C_sup / C₁, div_pos hC_sup hC₁, ?_, ?_⟩
  · intro M hM2 hγ c_h u_h g_h hsc hlow
    have hh_pos : 0 < FiniteElement.cartesianMeshSize a b M :=
      FiniteElement.cartesianMeshSize_pos hd hab (fun k ↦ by have := hM2 k; omega)
    exact FiniteElement.asymptotic_exactness_of_superconvergence_pow hC₁ hh_pos hlow
      (hsuper hM2 hγ c_h hsc)
  · intro ι l M c_h hM2_ev hγ_ev hlim hsc_ev hlow_ev
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hrpow : Tendsto (fun i ↦ (C_sup / C₁) *
        (FiniteElement.cartesianMeshSize a b (M i)) ^ ρ) l (𝓝 0) := by
      have h0 : Tendsto (fun i ↦ (FiniteElement.cartesianMeshSize a b (M i)) ^ ρ) l
          (𝓝 ((0 : ℝ) ^ ρ)) :=
        (Real.continuousAt_rpow_const 0 ρ (Or.inr hρ.le)).tendsto.comp hlim
      rw [Real.zero_rpow hρ.ne'] at h0
      simpa only [mul_zero] using h0.const_mul (C_sup / C₁)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrpow
    filter_upwards [hM2_ev, hγ_ev, hsc_ev, hlow_ev] with i hM2 hγ hsc hlow
    rw [dite_eq_left hM2, Real.norm_eq_abs]
    have hM1 : ∀ k, 1 ≤ M i k := fun k ↦ by have := hM2 k; omega
    have hh_pos : 0 < FiniteElement.cartesianMeshSize a b (M i) :=
      FiniteElement.cartesianMeshSize_pos hd hab hM1
    exact FiniteElement.asymptotic_exactness_of_superconvergence_pow hC₁ hh_pos
      (hlow hM1) (hsuper hM2 hγ (c_h i) (hsc hM1))

/-- End-to-end asymptotic exactness in `H^{r+2}(Ω)` (`d < 2 * (r + 2)`): derives consistency,
boundedness, and superconvergence internally and concludes
`|η_h / |u - u_h|_{H^1} - 1| ≤ C₃ h^ρ`. -/
theorem paperPPR_asymptotic_exactness_of_supercloseness_h_sobolev {d r : ℕ} (hd : 0 < d)
    (hr : 1 ≤ r) (hdim : d < 2 * (r + 2)) (a b : Fin d → ℝ) (hab : ∀ k, a k < b k)
    {γ ρ C_sc C₁ : ℝ} (hγ1 : 1 ≤ γ) (hρ1 : ρ ≤ 1) (hC₁ : 0 < C₁)
    (u : TauCeti.Wkp volume (FiniteElement.openBox a b) 2 (r + 2))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContinuousOn f (closure (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : (TauCeti.Wkp.value (r + 2) u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))] f) :
    let u₁ := FiniteElement.lowerOrderN (FiniteElement.openBox a b) (by omega : 1 ≤ r + 2) u
    ∃ C₃ > 0, ∀ {M : Fin d → ℕ} (hM2 : ∀ k, 2 ≤ M k),
      FiniteElement.HasBoundedAspectRatio (fun _ ↦ 0)
        (fun k ↦ (b k - a k) / (M k : ℝ)) γ →
      ∀ (c_h : FiniteElement.CartesianNodeIdx M r → ℝ),
        let u_h := FiniteElement.tensorLagrangeToWkp a b M r hab
          (fun k ↦ by have := hM2 k; omega) hr c_h
        let g_h := FiniteElement.cartesianPPRToLpLM a b M r hab hM2 hr c_h
        FiniteElement.sobolevSeminorm (FiniteElement.openBox a b) 1 1 le_rfl
          (FiniteElement.tensorLagrangeToWkp a b M r hab
              (fun k ↦ by have := hM2 k; omega) hr
              (fun ν ↦ f (FiniteElement.cartesianNode a b M r ν)) - u_h) ≤
          C_sc * (FiniteElement.cartesianMeshSize a b M) ^ ((r : ℝ) + ρ) →
        C₁ * (FiniteElement.cartesianMeshSize a b M) ^ r ≤
          FiniteElement.gradientErrorNorm (FiniteElement.openBox a b) u₁ u_h →
        |FiniteElement.effectivityIndex (paperGlobalIndicator a b g_h u_h)
            (FiniteElement.gradientErrorNorm (FiniteElement.openBox a b) u₁ u_h) - 1| ≤
          C₃ * (FiniteElement.cartesianMeshSize a b M) ^ ρ := by
  intro u₁
  obtain ⟨C_sup, hC_sup, hsuper⟩ :=
    paperPPR_superconvergence_of_supercloseness_h_sobolev hd hr hdim a b hab hγ1 hρ1 u f hf hu
  refine ⟨C_sup / C₁, div_pos hC_sup hC₁, ?_⟩
  intro M hM2 hγ c_h u_h g_h hsc hlow
  have hh_pos : 0 < FiniteElement.cartesianMeshSize a b M :=
    FiniteElement.cartesianMeshSize_pos hd hab (fun k ↦ by have := hM2 k; omega)
  exact FiniteElement.asymptotic_exactness_of_superconvergence_pow hC₁ hh_pos hlow
    (hsuper hM2 hγ c_h hsc)

end Section2Properties

/-! ### 3. Section 2 Edge-Node & Quadratic-Preservation Non-Vacuity Witness -/

section Witnesses

/-- Concrete Section 2 witness on `(0, 1)^2` for `r = 2`, `M = ![2, 2]` (edge midpoint node
`ν = (1, 0)` between vertices `(0, 0)` and `(1, 0)`, so `β = 1/2`): verifies exact edge convex
combination `paperPPR_at_edge_node`, quadratic DLSPA reproduction `p_{z_v} = p_q`, two-sided
error sandwich, and nonzero global recovery indicator under a scaled quadratic approximation. -/
theorem exists_section2_ppr_edge_and_exactness_witness :
    let a : Fin 2 → ℝ := 0
    let b : Fin 2 → ℝ := 1
    let M : Fin 2 → ℕ := ![2, 2]
    let hab : ∀ k : Fin 2, a k < b k := fun _ ↦ zero_lt_one
    let hM2 : ∀ k : Fin 2, 2 ≤ M k := fun k ↦ match k with | 0 => le_rfl | 1 => le_rfl
    let r : ℕ := 2
    let hr : 1 ≤ r := Nat.le_succ 1
    let p_q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 3 + x 0 * x 1
    let ν_edge : FiniteElement.CartesianNodeIdx M r := fun k ↦
      match k with
      | 0 => ⟨1, by dsimp [M, r]; norm_num⟩
      | 1 => ⟨0, Nat.zero_lt_succ _⟩
    let v₁ : FiniteElement.CartesianVertexIdx M := fun _ ↦ ⟨0, Nat.zero_lt_succ _⟩
    let v₂ : FiniteElement.CartesianVertexIdx M := fun k ↦
      match k with
      | 0 => ⟨1, by dsimp [M]; norm_num⟩
      | 1 => ⟨0, Nat.zero_lt_succ _⟩
    let zν := FiniteElement.cartesianNode a b M r ν_edge
    (∀ v : FiniteElement.CartesianVertexIdx M,
      (paperVertexPatchPoly a b M r hab hM2 hr p_q v).1 = p_q) ∧
    FiniteElement.cartesianPPR a b M r hab hM2 hr p_q zν =
      (1 / 2 : ℝ) • ∇ ((paperVertexPatchPoly a b M r hab hM2 hr p_q v₁).1) zν +
      (1 / 2 : ℝ) • ∇ ((paperVertexPatchPoly a b M r hab hM2 hr p_q v₂).1) zν ∧
    0 < paperGlobalIndicator a b
      (FiniteElement.cartesianPPRToLpLM a b M r hab hM2 hr
        (fun ν ↦ p_q (FiniteElement.cartesianNode a b M r ν)))
      (0 : TauCeti.Wkp volume (FiniteElement.openBox a b) 2 1) := by
  intro a b M hab hM2 r hr p_q ν_edge v₁ v₂ zν
  have hp_mem : p_q ∈ FiniteElement.coordPolySubmodule (fun _ : Fin 2 ↦ r + 1) := by
    rw [show p_q = FiniteElement.monomialFun ![3, 0] + FiniteElement.monomialFun ![1, 1] from by
      ext x; simp [p_q, FiniteElement.monomialFun_def, Fin.prod_univ_two]]
    exact Submodule.add_mem _
      (FiniteElement.monomialFun_mem_coordPolySubmodule fun k ↦ by
        fin_cases k <;> dsimp [r] <;> norm_num)
      (FiniteElement.monomialFun_mem_coordPolySubmodule fun k ↦ by
        fin_cases k <;> dsimp [r] <;> norm_num)
  have hfit : ∀ v : FiniteElement.CartesianVertexIdx M,
      (paperVertexPatchPoly a b M r hab hM2 hr p_q v).1 = p_q := fun v ↦ by
    rw [paperVertexPatchPoly, FiniteElement.pprVertexFit_apply]
    exact FiniteElement.dlspaProj_eval_eq _ _ _ hp_mem
  have he₀ : (0 : ℕ) < M 0 := by dsimp [M]; norm_num
  have hmod₀ : (ν_edge 0).1 % r ≠ 0 := by dsimp [ν_edge, r]; norm_num
  have hbd₀ : r * 0 < (ν_edge 0).1 ∧ (ν_edge 0).1 < r * (0 + 1) := by
    dsimp [ν_edge, r]; norm_num
  let v_other : ∀ k : Fin 2, k ≠ 0 → Fin (M k + 1) := fun k _ ↦ ⟨0, Nat.zero_lt_succ _⟩
  have hother : ∀ (k : Fin 2) (hk : k ≠ 0), (ν_edge k).1 = r * (v_other k hk).1 :=
    fun k hk ↦ by fin_cases k <;> [exact absurd rfl hk; rfl]
  have hedge := paperPPR_at_edge_node hab hM2 hr p_q (ν := ν_edge) (k₀ := 0) (e₀ := 0)
    he₀ hmod₀ hbd₀ v_other hother
  let v₁' : FiniteElement.CartesianVertexIdx M := fun k ↦
    if hk : k = 0 then ⟨0, hk ▸ Nat.lt_succ_of_lt he₀⟩ else v_other k hk
  let v₂' : FiniteElement.CartesianVertexIdx M := fun k ↦
    if hk : k = 0 then ⟨0 + 1, hk ▸ Nat.succ_le_succ he₀⟩ else v_other k hk
  let zv₁' := FiniteElement.cartesianNode a b M r (fun k ↦ ⟨r * (v₁' k).1, by
    have := (v₁' k).isLt; nlinarith [Nat.zero_lt_of_ne_zero (by omega : r ≠ 0)]⟩)
  let zv₂' := FiniteElement.cartesianNode a b M r (fun k ↦ ⟨r * (v₂' k).1, by
    have := (v₂' k).isLt; nlinarith [Nat.zero_lt_of_ne_zero (by omega : r ≠ 0)]⟩)
  change 0 < dist zv₁' zv₂' ∧ 0 < dist zν zv₂' / dist zv₁' zv₂' ∧
      dist zν zv₂' / dist zv₁' zv₂' < 1 ∧
      1 - dist zν zv₂' / dist zv₁' zv₂' = dist zν zv₁' / dist zv₁' zv₂' ∧
      FiniteElement.cartesianPPR a b M r hab hM2 hr p_q zν =
        (dist zν zv₂' / dist zv₁' zv₂') •
          ∇ ((paperVertexPatchPoly a b M r hab hM2 hr p_q v₁').1) zν +
        (1 - dist zν zv₂' / dist zv₁' zv₂') •
          ∇ ((paperVertexPatchPoly a b M r hab hM2 hr p_q v₂').1) zν at hedge
  obtain ⟨_, _, _, _, hconv⟩ := hedge
  have hv1_eq : v₁' = v₁ := by ext k; fin_cases k <;> simp [v₁', v_other, v₁]
  have hv2_eq : v₂' = v₂ := by ext k; fin_cases k <;> simp [v₂', v_other, v₂]
  have hz_pt : zν = WithLp.toLp 2 ![1 / 4, 0] := by
    ext k; fin_cases k <;>
      norm_num [zν, ν_edge, FiniteElement.cartesianNode_apply,
        FiniteElement.uniformNode1D_apply, a, b, M, r]
  have hz1_pt : zv₁' = WithLp.toLp 2 ![0, 0] := by
    ext k; fin_cases k <;>
      norm_num [zv₁', v₁', FiniteElement.cartesianNode_apply,
        FiniteElement.uniformNode1D_apply, a, b, M, r]
  have hz2_pt : zv₂' = WithLp.toLp 2 ![1 / 2, 0] := by
    ext k; fin_cases k <;>
      norm_num [zv₂', v₂', FiniteElement.cartesianNode_apply,
        FiniteElement.uniformNode1D_apply, a, b, M, r]
  have hβ : dist zν zv₂' / dist zv₁' zv₂' = 1 / 2 := by
    rw [hz_pt, hz1_pt, hz2_pt, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : |(1 / 4 : ℝ) - 1 / 2| ^ 2 + |(0 : ℝ) - 0| ^ 2 = (1 / 4 : ℝ) ^ 2 := by norm_num
    have h2 : |(0 : ℝ) - 1 / 2| ^ 2 + |(0 : ℝ) - 0| ^ 2 = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [h1, h2, Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]; norm_num
  have hconv_eq : FiniteElement.cartesianPPR a b M r hab hM2 hr p_q zν =
      (1 / 2 : ℝ) • ∇ ((paperVertexPatchPoly a b M r hab hM2 hr p_q v₁).1) zν +
      (1 / 2 : ℝ) • ∇ ((paperVertexPatchPoly a b M r hab hM2 hr p_q v₂).1) zν := by
    rw [hβ, hv1_eq, hv2_eq, show (1 : ℝ) - 1 / 2 = 1 / 2 from by norm_num] at hconv
    exact hconv
  refine ⟨hfit, hconv_eq, ?_⟩
  rw [paperGlobalIndicator, FiniteElement.globalErrorIndicator_def,
    ← TauCeti.Wkp.iteratedGradientL_apply, map_zero, sub_zero]
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  have hp_total : p_q ∈ FiniteElement.totalDegreePolySubmodule 2 (r + 1) := by
    rw [show p_q = FiniteElement.monomialFun ![3, 0] + FiniteElement.monomialFun ![1, 1] from by
      ext x; simp [p_q, FiniteElement.monomialFun_def, Fin.prod_univ_two]]
    exact Submodule.add_mem _
      (FiniteElement.monomialFun_mem_totalDegreePolySubmodule (by dsimp [r]; norm_num))
      (FiniteElement.monomialFun_mem_totalDegreePolySubmodule (by dsimp [r]; norm_num))
  have hae : ∀ᵐ x ∂volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin 2))),
      FiniteElement.cartesianPPR a b M r hab hM2 hr
        (FiniteElement.tensorLagrangeFun a b M r
          (fun ν ↦ p_q (FiniteElement.cartesianNode a b M r ν))) x = 0 := by
    have hcoe := FiniteElement.coeFn_cartesianPPRToLpLM_ae hab hM2 hr
      (fun ν ↦ p_q (FiniteElement.cartesianNode a b M r ν))
    rw [h0] at hcoe
    filter_upwards [hcoe, Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin 2))))] with
      x hx1 hx2
    rw [← hx1, hx2, Pi.zero_apply]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hx₀ : x₀ ∈ FiniteElement.openBox a b := FiniteElement.mem_openBox_iff.mpr fun k ↦ by
    fin_cases k <;> norm_num [x₀, a, b]
  have hcont := FiniteElement.continuous_cartesianPPR hab hM2 hr
    (FiniteElement.tensorLagrangeFun a b M r (fun ν ↦ p_q (FiniteElement.cartesianNode a b M r ν)))
  have hne_x₀ : FiniteElement.cartesianPPR a b M r hab hM2 hr
      (FiniteElement.tensorLagrangeFun a b M r
        (fun ν ↦ p_q (FiniteElement.cartesianNode a b M r ν))) x₀ ≠ 0 := by
    have htf : FiniteElement.tensorLagrangeFun a b M r
          (fun ν ↦ p_q (FiniteElement.cartesianNode a b M r ν)) =
        FiniteElement.tensorLagrangeInterp a b M r p_q :=
      funext fun y ↦ (FiniteElement.tensorLagrangeInterp_apply a b M r p_q y).symm
    rw [htf, FiniteElement.cartesianPPR_interp_eq_gradient hab hM2 hr hp_total (subset_closure hx₀)]
    intro hg0
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
    let e0 : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    have hfd_pow : HasFDerivAt (fun y ↦ (p0 y) ^ 3) ((3 * (p0 x₀) ^ 2) • p0) x₀ := by
      simpa [nsmul_eq_mul, mul_comm] using (p0.hasFDerivAt (x := x₀)).pow 3
    have hfd : HasFDerivAt p_q
        ((3 * (p0 x₀) ^ 2) • p0 + (p0 x₀ • p1 + p1 x₀ • p0)) x₀ := by
      have heq : p_q = fun y ↦ (p0 y) ^ 3 + p0 y * p1 y := rfl
      rw [heq]
      exact hfd_pow.add (p0.hasFDerivAt.mul p1.hasFDerivAt)
    have hin := inner_gradient_left (𝕜 := ℝ) (f := p_q) (x := x₀) (y := e0)
    rw [hg0, inner_zero_left, hfd.fderiv] at hin
    simp [p0, p1, e0, x₀] at hin; norm_num at hin
  have hpos_m := ((FiniteElement.openBox a b).isOpen.inter
      (isOpen_ne.preimage hcont)).measure_pos volume ⟨x₀, hx₀, hne_x₀⟩
  have h0m := ae_iff.mp hae
  rw [Measure.restrict_apply' (FiniteElement.openBox a b).isOpen.measurableSet, inter_comm] at h0m
  exact hpos_m.ne' h0m

end Witnesses

end Papers.arxiv_2601_11308
end
