module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Cao, Houshan Fu, "Characteristic
   quasi-polynomials of truncated arrangements", arXiv:2601.02912,
   https://arxiv.org/abs/2601.02912v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02912.FlowApplications

import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Combinatorics.SimpleGraph.Basic
import TauCeti.Combinatorics.Graph.Connectivity.Component
import TauCeti.Combinatorics.Graph.Orientation.Basic

/-!
# Concrete Graph Non-Vacuity Witnesses (`K_3` and the 3-Edge Banana Multigraph)

Provides intended-domain joint-satisfiability witnesses for Corollary 4.1 (`k3_coloring_witness`)
and Corollary 4.2 (`theta_flow_witness`) of Ying Cao and Houshan Fu, *Characteristic
quasi-polynomials of truncated arrangements* (`arXiv:2601.02912v1`), inside
`namespace Papers.arxiv_2601_02912`, under standard Lean axioms.

## Main declarations

* `k3Graph`, `k3_coloring_witness`: triangle graph `K_3` jointly satisfying the hypotheses and
  conclusions of Corollary 4.1.
* `thetaGraph`, `theta_flow_witness`: 3-edge banana multigraph `Θ` jointly satisfying the
  hypotheses and conclusions of Corollary 4.2.

## Source correspondence

Supports non-vacuity of Section 4 (`\label{Sec4}`, Corollaries 4.1 and 4.2, `Manuscript.tex`,
lines 1043--1150).

## Formalization Notes

None.
-/

public section

open Finset Matrix Polynomial
open scoped Graph Matrix

namespace Papers.arxiv_2601_02912

section GraphWitnesses

/-- Triangle graph `K_3` represented as
`Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3))`. -/
def k3Graph : Graph (Fin 3) (Sym2 (Fin 3)) :=
  Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3))

/-- The three-edge banana multigraph `Θ` between vertices `0` and `1` in `Fin 2`. -/
def thetaGraph : Graph (Fin 2) (Fin 3) :=
  Graph.banana (0 : Fin 2) 1 ({0, 1, 2} : Set (Fin 3))

/-- Finite vertex type of `k3Graph`. -/
noncomputable local instance instFintypeVk3 : Fintype V(k3Graph) :=
  @Subtype.fintype (Fin 3) (· ∈ V(k3Graph)) (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Finite edge type of `k3Graph`. -/
noncomputable local instance instFintypeEk3 : Fintype E(k3Graph) :=
  @Subtype.fintype (Sym2 (Fin 3)) (· ∈ E(k3Graph)) (fun _ ↦ Classical.propDecidable _)
    inferInstance

/-- Finite vertex type of `thetaGraph`. -/
noncomputable local instance instFintypeVTheta : Fintype V(thetaGraph) :=
  @Subtype.fintype (Fin 2) (· ∈ V(thetaGraph)) (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Finite edge type of `thetaGraph`. -/
noncomputable local instance instFintypeETheta : Fintype E(thetaGraph) :=
  @Subtype.fintype (Fin 3) (· ∈ E(thetaGraph)) (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Non-vacuity witness for Corollary 4.1 on `K_3`: `K_3` is finite,
loopless (`∀ e, o.tail e ≠ o.head e`), admits a proper `(ZMod 3, 0)`-coloring (`Fin.val`), and
its modular chromatic polynomial at `wZ` matches `charPolyAffine` and satisfies the modular
counting comparison. -/
theorem k3_coloring_witness (wZ : E(k3Graph) → ℤ) :
    let o := Graph.Orientation.ofEdgeEnds k3Graph
    k3Graph.Loopless ∧
      (∀ e : E(k3Graph), o.tail e ≠ o.head e) ∧
      IsGroupColoring o (0 : E(k3Graph) → ZMod 3)
        (fun v : V(k3Graph) ↦ ((v.1 : ℕ) : ZMod 3)) ∧
      modularChromaticPoly o wZ =
        HyperplaneArrangement.charPolyAffine
          (truncAffineArr (0 : Matrix (Fin 0) (Fin (Fintype.card V(k3Graph))) ℤ)
            (signedIncidenceFinMatrix o)ᵀ (edgeFunEquivFin k3Graph ℤ wZ) 0) ∧
      ∀ {p q : ℕ}, 0 < p → 0 < q →
        Nat.card (groupColoringSet o (fun e : E(k3Graph) ↦ (wZ e : ZMod q))) ≤
          Nat.card (groupColoringSet o (fun e : E(k3Graph) ↦ (wZ e : ZMod (p * q)))) := by
  intro o
  have hloopless : k3Graph.Loopless := by
    rw [Graph.loopless_iff_forall_ne_of_adj]
    intro u v huv
    rw [k3Graph, Graph.ofSimpleGraph_adj_iff] at huv
    exact huv
  have hnonloop : ∀ e : E(k3Graph), o.tail e ≠ o.head e := fun e he ↦ by
    have hl : k3Graph.IsLoopAt e.1 (o.tail e).1 :=
      (o.tail_eq_head_iff_isLoopAt e).mp he
    exact hloopless.not_isLoopAt e.1 (o.tail e).1 hl
  have hcol : IsGroupColoring o (0 : E(k3Graph) → ZMod 3)
      (fun v : V(k3Graph) ↦ ((v.1 : ℕ) : ZMod 3)) := by
    rw [isGroupColoring_zero_iff]
    intro e hval
    have hne := hnonloop e
    have hv : (o.head e).1 ≠ (o.tail e).1 := fun h ↦ hne (Subtype.ext h.symm)
    have hfin : (o.head e).1 = (o.tail e).1 := by
      have ha : (o.head e).1 = 0 ∨ (o.head e).1 = 1 ∨ (o.head e).1 = 2 := by omega
      have hb : (o.tail e).1 = 0 ∨ (o.tail e).1 = 1 ∨ (o.tail e).1 = 2 := by omega
      rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
      · exact ha.trans hb.symm
      · rw [ha, hb] at hval; exact absurd hval (by decide)
      · rw [ha, hb] at hval; exact absurd hval (by decide)
      · rw [ha, hb] at hval; exact absurd hval (by decide)
      · exact ha.trans hb.symm
      · rw [ha, hb] at hval; exact absurd hval (by decide)
      · rw [ha, hb] at hval; exact absurd hval (by decide)
      · rw [ha, hb] at hval; exact absurd hval (by decide)
      · exact ha.trans hb.symm
    exact hv hfin
  refine ⟨hloopless, hnonloop, hcol,
    modularChromaticPoly_eq_charPolyAffine o wZ fun e he ↦ False.elim (hnonloop e he),
    fun hp hq ↦ natCard_groupColoringSet_le_mul hp hq o _ _ wZ
      (fun _ ↦ rfl) (fun _ ↦ rfl)⟩

/-- Non-vacuity witness for Corollary 4.2 on the 3-edge banana multigraph
`thetaGraph` (`1` component, `3` nonloop edges between vertices `0` and `1`): a concrete real
solution `x₀` satisfies `V(M_Θ, bZ)` with no coordinate hyperplane equal to `V(M_Θ, bZ)`, so both
the affine `charPolyAffine` formula and the modular counting comparison hold jointly. -/
theorem theta_flow_witness :
    let o := Graph.Orientation.ofEdgeEnds thetaGraph
    thetaGraph.componentCount = 1 ∧
      ∃ (bZ : V(thetaGraph) → ℤ) (x₀ : Fin (Fintype.card E(thetaGraph)) → ℝ),
        x₀ ∈ realSolSet (signedIncidenceFinMatrix o) (vertexFunEquivFin thetaGraph ℤ bZ) ∧
        (∀ j : Fin (Fintype.card E(thetaGraph)),
          HyperplaneArrangement.affineHyperplaneSet
            (truncAffineArr (signedIncidenceFinMatrix o)
              (1 : Matrix (Fin (Fintype.card E(thetaGraph)))
                (Fin (Fintype.card E(thetaGraph))) ℤ) 0 x₀ j) ≠ Set.univ) ∧
        modularFlowPoly o bZ =
          HyperplaneArrangement.charPolyAffine
            (truncAffineArr (signedIncidenceFinMatrix o)
              (1 : Matrix (Fin (Fintype.card E(thetaGraph)))
                (Fin (Fintype.card E(thetaGraph))) ℤ) 0 x₀) ∧
        (∀ {p q : ℕ}, 0 < p → 0 < q →
          Nat.card (nowhereZeroFlowSet o (fun v : V(thetaGraph) ↦ (bZ v : ZMod q))) ≤
            Nat.card (nowhereZeroFlowSet o (fun v : V(thetaGraph) ↦ (bZ v : ZMod (p * q))))) := by
  classical
  intro o
  have hcomp : thetaGraph.componentCount = 1 :=
    Graph.componentCount_banana ⟨0, by simp⟩
  let bZ : V(thetaGraph) → ℤ := fun _ ↦ 0
  let x₀ : Fin (Fintype.card E(thetaGraph)) → ℝ := 0
  have hx₀ : x₀ ∈ realSolSet (signedIncidenceFinMatrix o) (vertexFunEquivFin thetaGraph ℤ bZ) := by
    rw [mem_realSolSet_iff]; ext i; simp [x₀, bZ, vertexFunEquivFin_apply]
  let e0 : E(thetaGraph) := ⟨0,
    ((Graph.banana_isNonloopAt.mpr ⟨by simp, Or.inl rfl, by decide⟩ :
      thetaGraph.IsNonloopAt 0 0)).inc.edge_mem⟩
  let e1 : E(thetaGraph) := ⟨1,
    ((Graph.banana_isNonloopAt.mpr ⟨by simp, Or.inl rfl, by decide⟩ :
      thetaGraph.IsNonloopAt 1 0)).inc.edge_mem⟩
  have hdiff_ends : ∀ e : E(thetaGraph), o.tail e ≠ o.head e := fun e hth ↦ by
    have hl : thetaGraph.IsLoopAt e.1 (o.tail e).1 :=
      (o.tail_eq_head_iff_isLoopAt e).mp hth
    have hl' := Graph.banana_isLoopAt.mp hl
    exact absurd hl'.2.2 (by decide)
  have hnonzero_ker : ∀ j : Fin (Fintype.card E(thetaGraph)),
      ∃ v : Fin (Fintype.card E(thetaGraph)) → ℝ,
        (signedIncidenceFinMatrix o).map (Int.cast : ℤ → ℝ) *ᵥ v = 0 ∧ v j ≠ 0 := by
    intro j
    let e := (equivFinEdge thetaGraph).symm j
    have he01 : ∃ e' : E(thetaGraph), e ≠ e' := by
      by_cases he : e = e0
      · exact ⟨e1, fun h ↦ by
          have : (e0 : Fin 3) = (e1 : Fin 3) := congrArg Subtype.val (he.symm.trans h)
          exact absurd this (by decide)⟩
      · exact ⟨e0, he⟩
    obtain ⟨e', hee'⟩ := he01
    let sgn : ℝ := if o.tail e' = o.tail e then -1 else 1
    let g : E(thetaGraph) → ℝ := fun f ↦ if f = e then 1 else if f = e' then sgn else 0
    let v : Fin (Fintype.card E(thetaGraph)) → ℝ := edgeFunEquivFin thetaGraph ℝ g
    refine ⟨v, ?_, ?_⟩
    · ext i
      rw [Pi.zero_apply, signedIncidenceFinMatrix_mulVec_eq]
      have hsymm : (edgeFunEquivFin thetaGraph ℝ).symm v = g :=
        (edgeFunEquivFin thetaGraph ℝ).symm_apply_apply g
      rw [hsymm, signedIncidenceMatrix_mulVec_apply, o.boundary_eq_sum]
      have hboth : ∀ f : E(thetaGraph), (o.tail f = o.tail e ∧ o.head f = o.head e) ∨
          (o.tail f = o.head e ∧ o.head f = o.tail e) := fun f ↦ by
        have hinc_ft := Graph.banana_inc.mp (o.isLink f).inc_left
        have hinc_fh := Graph.banana_inc.mp (o.isLink f).inc_right
        have hinc_et := Graph.banana_inc.mp (o.isLink e).inc_left
        have hinc_eh := Graph.banana_inc.mp (o.isLink e).inc_right
        have hft_ne : (o.tail f).1 ≠ (o.head f).1 := fun h ↦ hdiff_ends f (Subtype.ext h)
        have het_ne : (o.tail e).1 ≠ (o.head e).1 := fun h ↦ hdiff_ends e (Subtype.ext h)
        rcases hinc_ft.2 with hft0 | hft1 <;> rcases hinc_fh.2 with hfh0 | hfh1 <;>
        rcases hinc_et.2 with het0 | het1 <;> rcases hinc_eh.2 with heh0 | heh1
        · exact absurd (hft0.trans hfh0.symm) hft_ne
        · exact absurd (hft0.trans hfh0.symm) hft_ne
        · exact absurd (hft0.trans hfh0.symm) hft_ne
        · exact absurd (hft0.trans hfh0.symm) hft_ne
        · exact absurd (het0.trans heh0.symm) het_ne
        · exact Or.inl ⟨Subtype.ext (hft0.trans het0.symm), Subtype.ext (hfh1.trans heh1.symm)⟩
        · exact Or.inr ⟨Subtype.ext (hft0.trans heh0.symm), Subtype.ext (hfh1.trans het1.symm)⟩
        · exact absurd (het1.trans heh1.symm) het_ne
        · exact absurd (het0.trans heh0.symm) het_ne
        · exact Or.inr ⟨Subtype.ext (hft1.trans heh1.symm), Subtype.ext (hfh0.trans het0.symm)⟩
        · exact Or.inl ⟨Subtype.ext (hft1.trans het1.symm), Subtype.ext (hfh0.trans heh0.symm)⟩
        · exact absurd (het1.trans heh1.symm) het_ne
        · exact absurd (hft1.trans hfh1.symm) hft_ne
        · exact absurd (hft1.trans hfh1.symm) hft_ne
        · exact absurd (hft1.trans hfh1.symm) hft_ne
        · exact absurd (hft1.trans hfh1.symm) hft_ne
      have hdiff_v := hdiff_ends e
      set w := ((equivFinVertex thetaGraph).symm i)
      rcases hboth e' with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · have hsgn : sgn = -1 := ite_eq_left ht
        have hsum_h : (∑ f : E(thetaGraph) with o.head f = w, g f) =
            (if o.head e = w then (1 : ℝ) else 0) + (if o.head e = w then -1 else 0) := by
          rw [Finset.sum_filter, Fintype.sum_eq_add e e' hee']
          · simp [g, hsgn, hh, hee'.symm]
          · intro f hf; simp [g, hf.1, hf.2]
        have hsum_t : (∑ f : E(thetaGraph) with o.tail f = w, g f) =
            (if o.tail e = w then (1 : ℝ) else 0) + (if o.tail e = w then -1 else 0) := by
          rw [Finset.sum_filter, Fintype.sum_eq_add e e' hee']
          · simp [g, hsgn, ht, hee'.symm]
          · intro f hf; simp [g, hf.1, hf.2]
        rw [hsum_h, hsum_t]
        split_ifs <;> ring
      · have hne_t : o.tail e' ≠ o.tail e := fun h ↦ hdiff_v (h.symm.trans ht)
        have hsgn : sgn = 1 := ite_eq_right hne_t
        have hsum_h : (∑ f : E(thetaGraph) with o.head f = w, g f) =
            (if o.head e = w then (1 : ℝ) else 0) + (if o.tail e = w then 1 else 0) := by
          rw [Finset.sum_filter, Fintype.sum_eq_add e e' hee']
          · simp [g, hsgn, hh, hee'.symm]
          · intro f hf; simp [g, hf.1, hf.2]
        have hsum_t : (∑ f : E(thetaGraph) with o.tail f = w, g f) =
            (if o.tail e = w then (1 : ℝ) else 0) + (if o.head e = w then 1 else 0) := by
          rw [Finset.sum_filter, Fintype.sum_eq_add e e' hee']
          · simp [g, hsgn, ht, hee'.symm]
          · intro f hf; simp [g, hf.1, hf.2]
        rw [hsum_h, hsum_t]
        split_ifs <;> ring
    · simp only [v, edgeFunEquivFin_apply, g, e, ↓reduceIte, ne_eq, one_ne_zero,
        not_false_eq_true]
  have hne_univ : ∀ j : Fin (Fintype.card E(thetaGraph)),
      HyperplaneArrangement.affineHyperplaneSet
        (truncAffineArr (signedIncidenceFinMatrix o)
          (1 : Matrix (Fin (Fintype.card E(thetaGraph)))
            (Fin (Fintype.card E(thetaGraph))) ℤ) 0 x₀ j) ≠ Set.univ := by
    intro j huniv
    obtain ⟨v, hvB, hvj⟩ := hnonzero_ker j
    have hvker : v ∈ LinearMap.ker
        (((signedIncidenceFinMatrix o).map (Int.cast : ℤ → ℝ)).mulVecLin) := by
      rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hmem : (⟨v, hvker⟩ :
        LinearMap.ker (((signedIncidenceFinMatrix o).map (Int.cast : ℤ → ℝ)).mulVecLin)) ∈
        HyperplaneArrangement.affineHyperplaneSet
          (truncAffineArr (signedIncidenceFinMatrix o)
            (1 : Matrix (Fin (Fintype.card E(thetaGraph)))
              (Fin (Fintype.card E(thetaGraph))) ℤ) 0 x₀ j) := by
      rw [huniv]; trivial
    rw [mem_affineHyperplaneSet_truncAffineArr_iff] at hmem
    dsimp only at hmem
    simp only [x₀, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, Int.cast_zero,
      Matrix.one_apply, Int.cast_ite, Int.cast_one, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hmem
    exact hvj hmem
  refine ⟨hcomp, bZ, x₀, hx₀, hne_univ,
    modularFlowPoly_eq_charPolyAffine o bZ hx₀ hne_univ,
    fun hp hq ↦ natCard_nowhereZeroFlowSet_le_mul hp hq o _ _ bZ (fun _ ↦ rfl) (fun _ ↦ rfl)
      ⟨0, by simp [bZ, isNonhomogFlow_def]⟩⟩

end GraphWitnesses

end Papers.arxiv_2601_02912
