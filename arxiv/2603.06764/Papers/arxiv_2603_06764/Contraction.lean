module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kuyanov, Aleks Kissinger, "Efficient
   Classical Simulation of Low-Rank-Width Quantum Circuits Using ZX-Calculus", arXiv:2603.06764,
   https://arxiv.org/abs/2603.06764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Carving.Decompositions
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2603_06764.Convolution
public import Papers.arxiv_2603_06764.RankDecomposition
public import Papers.arxiv_2603_06764.ZXCalculus

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Low-Rank-Width ZX-Diagram Contraction Algorithm

Formalization of Section 4.1 (`\label{main-algo-subsection}`, Proposition `sim-proposition`,
Steps 1–6, Corollary `general-decomp-corollary`, and Corollary `linear-decomp-corollary`,
`main.tex:223-328`) of Fedor Kuyanov and Aleks Kissinger,
*Efficient Classical Simulation of Low-Rank-Width Quantum Circuits Using ZX-Calculus*
(`arXiv:2603.06764`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2603_06764.paddedCutMatrix`, `Papers.arxiv_2603_06764.paddedCrossMatrix`:
  zero-padded cut and cross biadjacency matrices over `ZMod 2`.
* `Papers.arxiv_2603_06764.SubtreeState`, `Papers.arxiv_2603_06764.contractSubtree`:
  recursive Steps 1–6 contraction procedure on any binary partition tree `BinTree (Fin n)`.
* `Papers.arxiv_2603_06764.ContractionResult`, `Papers.arxiv_2603_06764.contractTree`,
  `Papers.arxiv_2603_06764.contractDiagram`: top-level closed diagram contraction algorithms.

## Main results

* `Papers.arxiv_2603_06764.contractSubtree_inv`,
  `Papers.arxiv_2603_06764.contractSubtree_ops_le`: exact cross-cut tensor invariant and
  `O((n + 1)^3 · treeFlops)` operation count of Steps 1–6.
* `Papers.arxiv_2603_06764.contractTree_value_eq_evalClosed`,
  `Papers.arxiv_2603_06764.contractTree_ops_le`: exact scalar contraction on any rooted binary
  partition tree.
* `Papers.arxiv_2603_06764.sim_proposition`: Proposition `sim-proposition` (`main.tex:226-236`).
* `Papers.arxiv_2603_06764.general_decomp_corollary`: Corollary `general-decomp-corollary`
  (`main.tex:311-318`).
* `Papers.arxiv_2603_06764.linear_decomp_corollary`: Corollary `linear-decomp-corollary`
  (`main.tex:320-327`).
-/

public section

namespace Papers.arxiv_2603_06764

open Cslib.Circuits.Frontier.Carving GraphLikeZX Matrix Submodule

/-! ### Recursive Subtree Contraction Algorithm (Steps 1–6, `main.tex:260-292`) -/

/-- Padded cut biadjacency matrix `A_S : Matrix (Fin n) (Fin n) (ZMod 2)` supported on
`S × Sᶜ`: `A_S i j = 1` iff `i ∈ S`, `j ∉ S`, and `G.Adj i j`. -/
def paddedCutMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => if i ∈ S ∧ j ∉ S ∧ G.Adj i j then 1 else 0

/-- Padded cross-biadjacency matrix `B_{S, T} : Matrix (Fin n) (Fin n) (ZMod 2)` supported on
`S × T`: `B_{S, T} i j = 1` iff `i ∈ S`, `j ∈ T`, and `G.Adj i j`. -/
def paddedCrossMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S T : Finset (Fin n)) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => if i ∈ S ∧ j ∈ T ∧ G.Adj i j then 1 else 0

/-- The rank of `paddedCutMatrix G S` equals `G.cutRank (S : Set (Fin n))`. -/
theorem rank_paddedCutMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    (paddedCutMatrix G S).rank = G.cutRank (S : Set (Fin n)) := by
  classical
  rw [Matrix.rank_eq_finrank_span_row, SimpleGraph.cutRank_def,
    SimpleGraph.cutRankOver_eq_matrix_rank, Matrix.rank_eq_finrank_span_row]
  let W := Submodule.span (ZMod 2) (Set.range (paddedCutMatrix G S).row)
  let π : (Fin n → ZMod 2) →ₗ[ZMod 2] (↑((S : Set (Fin n))ᶜ) → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) Subtype.val
  have hzero_on_S : ∀ v ∈ W, ∀ c ∈ S, v c = 0 := by
    let Z : Submodule (ZMod 2) (Fin n → ZMod 2) :=
      { carrier := {v | ∀ c ∈ S, v c = 0}
        add_mem' := fun ha hb c hc => by simp [ha c hc, hb c hc]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun _ _ hv c hc => by simp [hv c hc] }
    have hle : W ≤ Z := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩ c hc
      simp [paddedCutMatrix, hc]
    exact fun v hv => hle hv
  have hinj : Function.Injective (π.domRestrict W) := by
    intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
    apply Subtype.ext; ext c; dsimp only
    by_cases hc : c ∈ S
    · rw [hzero_on_S v₁ hv₁ c hc, hzero_on_S v₂ hv₂ c hc]
    · exact congrFun h ⟨c, hc⟩
  have hmap : Submodule.map π W =
      Submodule.span (ZMod 2) (Set.range (G.cutMatrix (ZMod 2) (S : Set (Fin n))).row) := by
    rw [Submodule.map_span, ← Set.range_comp]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      dsimp only [Function.comp_apply]
      by_cases hi : i ∈ S
      · refine Submodule.subset_span ⟨⟨i, hi⟩, ?_⟩
        ext ⟨c, hc⟩
        have hc' : c ∉ S := hc
        simp [π, paddedCutMatrix, SimpleGraph.cutMatrix_apply, hi, hc']
      · have h0 : π ((paddedCutMatrix G S).row i) = 0 := by
          ext ⟨c, _⟩; simp [π, paddedCutMatrix, hi]
        rw [h0]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      refine Submodule.subset_span ⟨i, ?_⟩
      dsimp only [Function.comp_apply]
      ext ⟨c, hc⟩
      have hi' : i ∈ S := hi
      have hc' : c ∉ S := hc
      simp [π, paddedCutMatrix, SimpleGraph.cutMatrix_apply, hi', hc']
  have hrange : LinearMap.range (π.domRestrict W) = Submodule.map π W := by
    ext y; simp [Submodule.mem_map]
  rw [← hmap, ← hrange, LinearMap.finrank_range_of_inj hinj]

/-- Leaf finset of a `BinTree (Fin n)`. -/
def binTreeFinset {n : ℕ} : BinTree (Fin n) → Finset (Fin n)
  | .leaf v => {v}
  | .node l r => binTreeFinset l ∪ binTreeFinset r

theorem coe_binTreeFinset {n : ℕ} :
    ∀ t : BinTree (Fin n), (binTreeFinset t : Set (Fin n)) = t.leafSet
  | .leaf v => by simp [binTreeFinset, BinTree.leafSet_leaf]
  | .node l r => by
    simp only [binTreeFinset, Finset.coe_union, BinTree.leafSet_node, coe_binTreeFinset]

/-- State returned by the recursive subtree contraction routine (Figure `sim-conventions-figure`,
`main.tex:241-250`): cut rank `r`, `r`-qubit state vector `Ψ`, `r × n` parity matrix `M` supported
on `S_u`, and exact arithmetic operation count `ops`. -/
structure SubtreeState (n : ℕ) where
  /-- Cut rank `r_u = ρ_G(S_u)`. -/
  r : ℕ
  /-- `r_u`-qubit state tensor `Ψ_u : (Fin r_u → ZMod 2) → ℂ`. -/
  psi : (Fin r → ZMod 2) → ℂ
  /-- Parity matrix `M_u` of size `r_u × n` (supported on `S_u`). -/
  M : Matrix (Fin r) (Fin n) (ZMod 2)
  /-- Cumulative arithmetic operation count for contracting the subtree. -/
  ops : ℕ

/-- The **recursive contraction procedure** of Proposition `sim-proposition` (leaf base case
Figure `sim-leaf-figure` + Steps 1–6 Figure `sim-general-figure`, `main.tex:260-292`) on a binary
partition tree `t : BinTree (Fin n)`. -/
noncomputable def contractSubtree {n : ℕ} (D : GraphLikeZX (Fin n)) [DecidableRel D.graph.Adj] :
    BinTree (Fin n) → SubtreeState n
  | .leaf v₀ =>
    let A := paddedCutMatrix D.graph {v₀}
    let ps := rankProjectorSplit A
    if h1 : ps.r = 1 then
      -- Vertex `v₀` has at least one neighbor: `Ψ_u(b) = e^{i α_{v₀} b}`, `M_u = e_{v₀}ᵀ`.
      { r := ps.r
        psi := fun z => phaseFactor (D.phase v₀) (z ⟨0, by omega⟩)
        M := Matrix.of fun _ j => if j = v₀ then 1 else 0
        ops := n ^ 3 + 2 }
    else
      -- Isolated leaf (`r_u = 0`): `Ψ_u = 1 + e^{i α_{v₀}}`, empty `M_u`.
      { r := ps.r
        psi := fun _ => 1 + phaseFactor (D.phase v₀) 1
        M := ps.V
        ops := n ^ 3 + 2 }
  | .node l r =>
    -- Step 1: subsets `S_v`, `S_w`, `S_u = S_v ∪ S_w`, and biadjacency matrices `A`, `B`.
    let Sv := binTreeFinset l
    let Sw := binTreeFinset r
    let Su := Sv ∪ Sw
    let A := paddedCutMatrix D.graph Su
    let B := paddedCrossMatrix D.graph Sv Sw
    -- Step 2: recursively simulate `D|_{S_v}` and `D|_{S_w}`.
    let stV := contractSubtree D l
    let stW := contractSubtree D r
    -- Step 3: shift `B` through `M_v ⊕ M_w`: `E_{vw} := M_v B M_wᵀ`.
    let Evw := stV.M * B * stW.Mᵀ
    -- Step 4: projector split `A = U V A`, `V U = I_{r_u}` via `TauCeti.rowReduce`.
    let ps := rankProjectorSplit A
    -- Step 5: compose parity maps `E_{vu} := M_v U_v = M_v U`, `E_{wu} := M_w U_w = M_w U`.
    let Evu := stV.M * ps.U
    let Ewu := stW.M * ps.U
    -- Step 6: tripartite convolution using the cheapest of the three methods, setting `M_u := V`.
    let conv := convOptimal stV.psi stW.psi Evw Evu Ewu
    { r := ps.r
      psi := conv.1
      M := ps.V
      ops := stV.ops + stW.ops + 4 * (n + 1) ^ 3 + conv.2 }

/-- Exact cross-cut representation invariant (Figure `sim-conventions-figure`, `main.tex:241-250`)
for a subtree state `st` on leaf set `S`. -/
def SubtreeInv {n : ℕ} (D : GraphLikeZX (Fin n)) [DecidableRel D.graph.Adj]
    (S : Finset (Fin n)) (st : SubtreeState n) : Prop :=
  st.r = D.graph.cutRank (S : Set (Fin n)) ∧
  (∀ i j, j ∉ S → st.M i j = 0) ∧
  (∀ y : Fin n → ZMod 2,
    (∑ z : Fin st.r → ZMod 2,
      st.psi z * bitSign (z ⬝ᵥ ((st.M * paddedCutMatrix D.graph S) *ᵥ y))) =
    D.cutFunctional S fun w => y w.1)

private lemma cutFunctional_singleton {n : ℕ} (D : GraphLikeZX (Fin n)) [DecidableRel D.graph.Adj]
    (v₀ : Fin n) (y : Fin n → ZMod 2) :
    D.cutFunctional {v₀} (fun w => y w.1) =
      ∑ b : ZMod 2, phaseFactor (D.phase v₀) b *
        bitSign (b * (paddedCutMatrix D.graph {v₀} *ᵥ y) v₀) := by
  rw [D.cutFunctional_eq_sum]
  let e1 : ({v // v ∈ ({v₀} : Finset (Fin n))} → ZMod 2) ≃ ZMod 2 :=
    { toFun := fun x => x ⟨v₀, Finset.mem_singleton_self v₀⟩
      invFun := fun b _ => b
      left_inv := fun x => by
        ext ⟨v, hv⟩
        have hv' : v = v₀ := Finset.mem_singleton.mp hv
        subst hv'
        rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_equiv e1.symm _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hw : D.subdiagramWeight {v₀} (fun v => if h : v ∈ ({v₀} : Finset (Fin n))
      then e1.symm b ⟨v, h⟩ else 0) = phaseFactor (D.phase v₀) b := by
    rw [D.subdiagramWeight_eq, edgePhase_eq]
    have hemp : ∀ e ∈ D.graph.edgeFinset, ¬ ∀ v ∈ e, v ∈ ({v₀} : Finset (Fin n)) :=
      fun e he hall => by
        induction e using Sym2.ind with
        | _ a c =>
          have hadj : D.graph.Adj a c := SimpleGraph.mem_edgeFinset.mp he
          exact hadj.ne ((Finset.mem_singleton.mp (hall a (Sym2.mem_mk_left a c))).trans
            (Finset.mem_singleton.mp (hall c (Sym2.mem_mk_right a c))).symm)
    have hprod_empty : ∀ (p : Sym2 (Fin n) → Prop) {inst : DecidablePred p} (f : Sym2 (Fin n) → ℂ),
        (∀ e ∈ D.graph.edgeFinset, ¬ p e) →
          (∏ e ∈ @Finset.filter _ p inst D.graph.edgeFinset, f e) = 1 :=
      fun _ _ _ hp => Finset.prod_eq_one fun e he =>
        absurd (Finset.mem_filter.mp he).2 (hp e (Finset.mem_filter.mp he).1)
    rw [Finset.prod_singleton]
    trans phaseFactor (D.phase v₀) b * 1
    · congr 1
      · simp [e1]
      · exact hprod_empty _ _ hemp
    · exact mul_one _
  rw [hw]
  congr 2
  have hsum_v0 :
      (∑ u : {v // v ∈ ({v₀} : Finset (Fin n))}, ∑ w : {v // v ∈ ({v₀} : Finset (Fin n))ᶜ},
        e1.symm b u * biadjMatrix D.graph {v₀} ({v₀} : Finset (Fin n))ᶜ u w * y w.1) =
      b * (paddedCutMatrix D.graph {v₀} *ᵥ y) v₀ := by
    let eU : {v // v ∈ ({v₀} : Finset (Fin n))} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨v₀, Finset.mem_singleton_self v₀⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (Finset.mem_singleton.mp hv).symm
        right_inv := fun _ => rfl }
    rw [← Fintype.sum_equiv eU.symm _ _ (fun _ => rfl), Finset.univ_unique, Finset.sum_singleton]
    simp only [eU, e1, Equiv.coe_fn_symm_mk, Matrix.mulVec, dotProduct, paddedCutMatrix,
      Matrix.of_apply, Finset.mem_singleton, true_and, Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin n => j ∈ ({v₀} : Finset (Fin n))ᶜ)]
    have hzero : (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j ∈ ({v₀} : Finset (Fin n))ᶜ),
        b * ((if j ≠ v₀ ∧ D.graph.Adj v₀ j then (1 : ZMod 2) else 0) * y j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjeq : j = v₀ := by simpa using (Finset.mem_filter.mp hj).2
      simp [hjeq]
    rw [hzero, add_zero]
    rw [← Finset.sum_coe_sort (Finset.univ.filter fun j : Fin n => j ∈ ({v₀} : Finset (Fin n))ᶜ)]
    let eC : {j // j ∈ Finset.univ.filter fun j : Fin n => j ∈ ({v₀} : Finset (Fin n))ᶜ} ≃
        {w // w ∈ ({v₀} : Finset (Fin n))ᶜ} :=
      { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun w => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.sum_equiv eC.symm _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hwne : w.1 ≠ v₀ := Finset.notMem_singleton.mp (Finset.mem_compl.mp w.2)
    simp only [eC, Equiv.coe_fn_symm_mk, biadjMatrix_apply, hwne, not_false_eq_true, true_and]
    split_ifs <;> simp
  exact hsum_v0

private lemma cutFunctional_union_disjoint {n : ℕ} (D : GraphLikeZX (Fin n))
    [DecidableRel D.graph.Adj] {Sv Sw : Finset (Fin n)} (hdisj : Disjoint Sv Sw)
    (y : Fin n → ZMod 2) :
    D.cutFunctional (Sv ∪ Sw) (fun w => y w.1) =
      ∑ xw : {v // v ∈ Sw} → ZMod 2,
        D.subdiagramWeight Sw (fun v => if h : v ∈ Sw then xw ⟨v, h⟩ else 0) *
          bitSign (∑ w : {v // v ∈ Sw},
            xw w * (paddedCutMatrix D.graph (Sv ∪ Sw) *ᵥ y) w.1) *
          D.cutFunctional Sv (fun u =>
            if h : u.1 ∈ Sw then xw ⟨u.1, h⟩
            else if u.1 ∉ Sv ∪ Sw then y u.1 else 0) := by
  classical
  let Su := Sv ∪ Sw
  rw [D.cutFunctional_eq_sum]
  let eSplit : ({v // v ∈ Su} → ZMod 2) ≃ ({v // v ∈ Sv} → ZMod 2) × ({v // v ∈ Sw} → ZMod 2) :=
    { toFun := fun x => (fun v => x ⟨v.1, Finset.mem_union_left Sw v.2⟩,
        fun w => x ⟨w.1, Finset.mem_union_right Sv w.2⟩)
      invFun := fun p u =>
        if hv : u.1 ∈ Sv then p.1 ⟨u.1, hv⟩
        else p.2 ⟨u.1, (Finset.mem_union.mp u.2).resolve_left hv⟩
      left_inv := fun x => by
        ext ⟨u, hu⟩
        by_cases hv : u ∈ Sv
        · simp [hv]
        · simp [hv]
      right_inv := fun ⟨xv, xw⟩ => by
        ext ⟨v, hv⟩
        · simp [hv]
        · have hnot : v ∉ Sv := Finset.disjoint_right.mp hdisj hv
          simp [hnot] }
  rw [← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun xw _ => ?_
  rw [D.cutFunctional_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun xv _ => ?_
  let xfull : Fin n → ZMod 2 := fun v => if h : v ∈ Su then eSplit.symm (xv, xw) ⟨v, h⟩ else 0
  have hwt : D.subdiagramWeight Su xfull =
      D.subdiagramWeight Sv (fun v => if h : v ∈ Sv then xv ⟨v, h⟩ else 0) *
        D.subdiagramWeight Sw (fun v => if h : v ∈ Sw then xw ⟨v, h⟩ else 0) *
        bitSign (∑ u : {v // v ∈ Sv}, ∑ w : {v // v ∈ Sw},
          xv u * biadjMatrix D.graph Sv Sw u w * xw w) := by
    rw [D.subdiagramWeight_union_disjoint hdisj]
    have hV : D.subdiagramWeight Sv xfull =
        D.subdiagramWeight Sv (fun v => if h : v ∈ Sv then xv ⟨v, h⟩ else 0) :=
      D.subdiagramWeight_congr Sv fun v hv => by
        simp [xfull, Su, hv, eSplit]
    have hW : D.subdiagramWeight Sw xfull =
        D.subdiagramWeight Sw (fun v => if h : v ∈ Sw then xw ⟨v, h⟩ else 0) :=
      D.subdiagramWeight_congr Sw fun w hw => by
        have hnot : w ∉ Sv := Finset.disjoint_right.mp hdisj hw
        simp [xfull, Su, hw, hnot, eSplit]
    rw [hV, hW]
    congr 2
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    have hnot : w.1 ∉ Sv := Finset.disjoint_right.mp hdisj w.2
    simp [xfull, Su, u.2, w.2, hnot, eSplit]
  change D.subdiagramWeight Su xfull * _ = _
  rw [hwt]
  have hcross_u :
      (∑ u : {v // v ∈ Su}, ∑ c : {v // v ∈ Suᶜ},
        eSplit.symm (xv, xw) u * biadjMatrix D.graph Su Suᶜ u c * y c.1) =
      (∑ u : {v // v ∈ Sv}, xv u * (paddedCutMatrix D.graph Su *ᵥ y) u.1) +
        (∑ w : {v // v ∈ Sw}, xw w * (paddedCutMatrix D.graph Su *ᵥ y) w.1) := by
    let eU : {v // v ∈ Su} ≃ {v // v ∈ Sv} ⊕ {v // v ∈ Sw} :=
      { toFun := fun u =>
          if hv : u.1 ∈ Sv then Sum.inl ⟨u.1, hv⟩
          else Sum.inr ⟨u.1, (Finset.mem_union.mp u.2).resolve_left hv⟩
        invFun := Sum.elim (fun v => ⟨v.1, Finset.mem_union_left Sw v.2⟩)
          (fun w => ⟨w.1, Finset.mem_union_right Sv w.2⟩)
        left_inv := fun ⟨u, hu⟩ => by by_cases hv : u ∈ Sv <;> simp [hv]
        right_inv := fun s => by
          rcases s with ⟨v, hv⟩ | ⟨w, hw⟩
          · simp [hv]
          · have hnot : w ∉ Sv := Finset.disjoint_right.mp hdisj hw
            simp [hnot] }
    rw [← Fintype.sum_equiv eU.symm _ _ (fun _ => rfl), Fintype.sum_sum_type]
    have hrow : ∀ (a : Fin n) (ha : a ∈ Su) (val : ZMod 2),
        (∑ c : {v // v ∈ Suᶜ}, val * biadjMatrix D.graph Su Suᶜ ⟨a, ha⟩ c * y c.1) =
        val * (paddedCutMatrix D.graph Su *ᵥ y) a := fun a ha val => by
      simp only [Matrix.mulVec, dotProduct, paddedCutMatrix, Matrix.of_apply, ha, true_and,
        Finset.mul_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j ∈ Suᶜ)]
      have hz : (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j ∈ Suᶜ),
          val * ((if j ∉ Su ∧ D.graph.Adj a j then (1 : ZMod 2) else 0) * y j)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjS : j ∈ Su := by simpa using (Finset.mem_filter.mp hj).2
        simp [hjS]
      rw [hz, add_zero, ← Finset.sum_coe_sort (Finset.univ.filter fun j : Fin n => j ∈ Suᶜ)]
      let eC : {j // j ∈ Finset.univ.filter fun j : Fin n => j ∈ Suᶜ} ≃ {c // c ∈ Suᶜ} :=
        { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun c => ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.sum_equiv eC.symm _ _ (fun _ => rfl)]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hc : c.1 ∉ Su := Finset.mem_compl.mp c.2
      simp only [eC, Equiv.coe_fn_symm_mk, biadjMatrix_apply, hc, not_false_eq_true, true_and]
      split_ifs <;> simp
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_
      simp only [eU, Equiv.coe_fn_symm_mk, Sum.elim_inl, eSplit, v.2, ↓reduceDIte]
      exact hrow v.1 (Finset.mem_union_left Sw v.2) (xv v)
    · refine Finset.sum_congr rfl fun w _ => ?_
      have hnot : w.1 ∉ Sv := Finset.disjoint_right.mp hdisj w.2
      simp only [eU, Equiv.coe_fn_symm_mk, Sum.elim_inr, eSplit, hnot, ↓reduceDIte]
      exact hrow w.1 (Finset.mem_union_right Sv w.2) (xw w)
  have hcross_v :
      (∑ u : {v // v ∈ Sv}, ∑ c : {v // v ∈ Svᶜ},
        xv u * biadjMatrix D.graph Sv Svᶜ u c *
          (if h : c.1 ∈ Sw then xw ⟨c.1, h⟩ else if c.1 ∉ Su then y c.1 else 0)) =
      (∑ u : {v // v ∈ Sv}, ∑ w : {v // v ∈ Sw}, xv u * biadjMatrix D.graph Sv Sw u w * xw w) +
        (∑ u : {v // v ∈ Sv}, xv u * (paddedCutMatrix D.graph Su *ᵥ y) u.1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    let eC : {c // c ∈ Svᶜ} ≃ {w // w ∈ Sw} ⊕ {c // c ∈ Suᶜ} :=
      { toFun := fun c =>
          if hw : c.1 ∈ Sw then Sum.inl ⟨c.1, hw⟩
          else Sum.inr ⟨c.1, Finset.mem_compl.mpr fun hmem =>
            (Finset.mem_union.mp hmem).elim (Finset.mem_compl.mp c.2) hw⟩
        invFun := Sum.elim
          (fun w => ⟨w.1, Finset.mem_compl.mpr (Finset.disjoint_right.mp hdisj w.2)⟩)
          (fun c => ⟨c.1, Finset.mem_compl.mpr fun hv =>
            Finset.mem_compl.mp c.2 (Finset.mem_union_left Sw hv)⟩)
        left_inv := fun ⟨c, hc⟩ => by by_cases hw : c ∈ Sw <;> simp [hw]
        right_inv := fun s => by
          rcases s with ⟨w, hw⟩ | ⟨c, hc⟩
          · simp [hw]
          · have hnot : c ∉ Sw := fun hw => Finset.mem_compl.mp hc (Finset.mem_union_right Sv hw)
            simp [hnot] }
    rw [← Fintype.sum_equiv eC.symm _ _ (fun _ => rfl), Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun w _ => ?_
      simp [eC, w.2, biadjMatrix_apply]
    · simp only [Matrix.mulVec, dotProduct, paddedCutMatrix, Matrix.of_apply, Su,
        Finset.mem_union_left Sw u.2, true_and, Finset.mul_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j ∈ Suᶜ)]
      have hz : (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j ∈ Suᶜ),
          xv u * ((if j ∉ Su ∧ D.graph.Adj u.1 j then (1 : ZMod 2) else 0) * y j)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjS : j ∈ Su := by simpa using (Finset.mem_filter.mp hj).2
        simp [hjS]
      rw [hz, add_zero, ← Finset.sum_coe_sort (Finset.univ.filter fun j : Fin n => j ∈ Suᶜ)]
      let eC' : {j // j ∈ Finset.univ.filter fun j : Fin n => j ∈ Suᶜ} ≃ {c // c ∈ Suᶜ} :=
        { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun c => ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.sum_equiv eC'.symm _ _ (fun _ => rfl)]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hc : c.1 ∉ Su := Finset.mem_compl.mp c.2
      have hnotv : c.1 ∉ Sv := fun hv => hc (Finset.mem_union_left Sw hv)
      have hnotw : c.1 ∉ Sw := fun hw => hc (Finset.mem_union_right Sv hw)
      simp only [eC, eC', Equiv.coe_fn_symm_mk, Sum.elim_inr, hnotw, ↓reduceDIte,
        Finset.mem_union, hnotv, or_self, not_false_eq_true, ↓reduceIte, true_and,
        biadjMatrix_apply]
      split_ifs <;> simp
  rw [hcross_u, hcross_v, bitSign_add, bitSign_add]
  ring

/-- **Main correctness invariant of `contractSubtree`** (Figure `sim-conventions-figure` and Steps
1–6, `main.tex:241-292`): for every disjoint binary partition tree `t` on `Fin n`,
`contractSubtree D t` satisfies `SubtreeInv D (binTreeFinset t)`. -/
theorem contractSubtree_inv {n : ℕ} (D : GraphLikeZX (Fin n)) [DecidableRel D.graph.Adj] :
    ∀ t : BinTree (Fin n), IsDisjointTree t →
      SubtreeInv D (binTreeFinset t) (contractSubtree D t)
  | .leaf v₀, _ => by
    unfold contractSubtree binTreeFinset
    dsimp only
    have hr_eq : (rankProjectorSplit (paddedCutMatrix D.graph {v₀})).r =
        D.graph.cutRank ({v₀} : Set (Fin n)) := by
      rw [rankProjectorSplit_r, rank_paddedCutMatrix, Finset.coe_singleton]
    have hr_le1 : D.graph.cutRank ({v₀} : Set (Fin n)) ≤ 1 :=
      (D.graph.cutRank_le_ncard _).trans (by simp)
    split_ifs with h1
    · refine ⟨by simpa [Finset.coe_singleton] using hr_eq,
        fun _ j hj => by
          have hjne : j ≠ v₀ := fun h => hj (Finset.mem_singleton.mpr h)
          simp [hjne],
        fun y => ?_⟩
      rw [cutFunctional_singleton]
      let e1 : (Fin (rankProjectorSplit (paddedCutMatrix D.graph {v₀})).r → ZMod 2) ≃ ZMod 2 :=
        { toFun := fun z => z ⟨0, by omega⟩
          invFun := fun b _ => b
          left_inv := fun z => by
            ext ⟨i, hi⟩
            exact congrArg z (Fin.ext (by omega))
          right_inv := fun _ => rfl }
      rw [← Fintype.sum_equiv e1.symm _ _ (fun _ => rfl)]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 2
      have hMmul : ∀ j : Fin n,
          ((Matrix.of fun (_ : Fin (rankProjectorSplit (paddedCutMatrix D.graph {v₀})).r)
              (k : Fin n) => if k = v₀ then (1 : ZMod 2) else 0) *
            paddedCutMatrix D.graph {v₀}) ⟨0, by omega⟩ j =
          paddedCutMatrix D.graph {v₀} v₀ j := fun j => by
        rw [Matrix.mul_apply]
        change (∑ k : Fin n,
            (if k = v₀ then (1 : ZMod 2) else 0) * paddedCutMatrix D.graph {v₀} k j) = _
        rw [Finset.sum_eq_single v₀]
        · simp
        · intro k _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [e1, Equiv.coe_fn_symm_mk, dotProduct]
      rw [Fintype.sum_eq_single (⟨0, by omega⟩ : Fin _)]
      · simp only [Matrix.mulVec, dotProduct, hMmul]
      · intro i hi
        have hi2 := i.2
        exact absurd (Fin.ext (by omega)) hi
    · have hr0 : (rankProjectorSplit (paddedCutMatrix D.graph {v₀})).r = 0 := by omega
      have hA0 : paddedCutMatrix D.graph {v₀} = 0 := by
        have hcr0 : D.graph.cutRank ({v₀} : Set (Fin n)) = 0 := by omega
        ext i j
        simp only [paddedCutMatrix, Matrix.of_apply, Matrix.zero_apply, Finset.mem_singleton,
          ite_eq_right_iff, one_ne_zero, imp_false, not_and]
        intro hi hj hadj
        subst hi
        exact (D.graph.cutRank_eq_zero_iff.mp hcr0) i rfl j hj hadj
      refine ⟨by simpa [Finset.coe_singleton] using hr_eq,
        fun i j hj => rankProjectorSplit_V_zero_of_notMem (paddedCutMatrix D.graph {v₀}) {v₀}
          (fun r hr c => by
            have hr' : r ≠ v₀ := Finset.notMem_singleton.mp hr
            simp [paddedCutMatrix, hr']) i hj,
        fun y => ?_⟩
      rw [cutFunctional_singleton]
      have hAy : (paddedCutMatrix D.graph {v₀} *ᵥ y) v₀ = 0 := by
        rw [hA0, Matrix.zero_mulVec]; rfl
      simp only [hAy, mul_zero, bitSign_zero, mul_one, sum_zmod2, phaseFactor_zero]
      have huniq : Unique (Fin (rankProjectorSplit (paddedCutMatrix D.graph {v₀})).r → ZMod 2) :=
        { default := fun i => absurd i.2 (by omega)
          uniq := fun z => funext fun i => absurd i.2 (by omega) }
      rw [Fintype.sum_eq_single huniq.default (fun z hz => absurd (huniq.uniq z) hz)]
      have hdot0 : huniq.default ⬝ᵥ
          (((rankProjectorSplit (paddedCutMatrix D.graph {v₀})).V *
            paddedCutMatrix D.graph {v₀}) *ᵥ y) = 0 :=
        Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
      rw [hdot0, bitSign_zero, mul_one]
  | .node l r, .node hdl hdr hdisj_set => by
    let Sv := binTreeFinset l
    let Sw := binTreeFinset r
    let Su := Sv ∪ Sw
    have hdisj : Disjoint Sv Sw := by
      rw [← Finset.disjoint_coe, coe_binTreeFinset, coe_binTreeFinset]
      exact hdisj_set
    have ihL := contractSubtree_inv D l hdl
    have ihR := contractSubtree_inv D r hdr
    let A := paddedCutMatrix D.graph Su
    let B := paddedCrossMatrix D.graph Sv Sw
    let stV := contractSubtree D l
    let stW := contractSubtree D r
    let ps := rankProjectorSplit A
    have hsupp_V : ∀ i j, j ∉ Sv → stV.M i j = 0 := ihL.2.1
    have hsupp_W : ∀ i j, j ∉ Sw → stW.M i j = 0 := ihR.2.1
    have hsupp_M : ∀ i j, j ∉ Su → ps.V i j = 0 :=
      rankProjectorSplit_V_zero_of_notMem A Su (fun row hr _ => by simp [A, paddedCutMatrix, hr])
    refine ⟨?_, hsupp_M, fun y => ?_⟩
    · dsimp only [contractSubtree, binTreeFinset]
      rw [rankProjectorSplit_r, rank_paddedCutMatrix]
    · dsimp only [contractSubtree, binTreeFinset]
      rw [convOptimal_fst_eq]
      -- Expand LHS using `convSpec` and `ps.U * ps.V * A = A`.
      have hLHS :
          (∑ zu : Fin ps.r → ZMod 2,
            convSpec stV.psi stW.psi (stV.M * B * stW.Mᵀ) (stV.M * ps.U) (stW.M * ps.U) zu *
              bitSign (zu ⬝ᵥ ((ps.V * A) *ᵥ y))) =
          ∑ zv : Fin stV.r → ZMod 2, ∑ zw : Fin stW.r → ZMod 2,
            stV.psi zv * stW.psi zw *
              bitSign (zv ⬝ᵥ ((stV.M * B * stW.Mᵀ) *ᵥ zw) +
                zv ⬝ᵥ ((stV.M * A) *ᵥ y) + zw ⬝ᵥ ((stW.M * A) *ᵥ y)) := by
        rw [← fwht_eq_sum, fwht_convSpec]
        refine Finset.sum_congr rfl fun zv _ => Finset.sum_congr rfl fun zw _ => ?_
        have hVU_v : (stV.M * ps.U) *ᵥ ((ps.V * A) *ᵥ y) = (stV.M * A) *ᵥ y := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc ps.U ps.V A,
            rankProjectorSplit_UVA A]
        have hVU_w : (stW.M * ps.U) *ᵥ ((ps.V * A) *ᵥ y) = (stW.M * A) *ᵥ y := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc ps.U ps.V A,
            rankProjectorSplit_UVA A]
        rw [hVU_v, hVU_w]
      change (∑ zu : Fin ps.r → ZMod 2,
          convSpec stV.psi stW.psi (stV.M * B * stW.Mᵀ) (stV.M * ps.U) (stW.M * ps.U) zu *
            bitSign (zu ⬝ᵥ ((ps.V * A) *ᵥ y))) = _
      rw [hLHS, cutFunctional_union_disjoint D hdisj y]
      -- Apply `ihL` inside the `xw`-sum.
      have hstepV : ∀ xw : {v // v ∈ Sw} → ZMod 2,
          D.cutFunctional Sv (fun u =>
            if h : u.1 ∈ Sw then xw ⟨u.1, h⟩ else if u.1 ∉ Sv ∪ Sw then y u.1 else 0) =
          ∑ zv : Fin stV.r → ZMod 2,
            stV.psi zv * bitSign (zv ⬝ᵥ ((stV.M * A) *ᵥ y)) *
              bitSign (∑ w : {v // v ∈ Sw}, xw w * ((Bᵀ * stV.Mᵀ) *ᵥ zv) w.1) := fun xw => by
        let yv : Fin n → ZMod 2 := fun j =>
          if h : j ∈ Sw then xw ⟨j, h⟩ else if j ∉ Sv ∪ Sw then y j else 0
        rw [← ihL.2.2 yv]
        refine Finset.sum_congr rfl fun zv _ => ?_
        rw [mul_assoc, ← bitSign_add]
        congr 2
        have hAv : (stV.M * paddedCutMatrix D.graph Sv) *ᵥ yv =
            (stV.M * A) *ᵥ y +
              (stV.M * B) *ᵥ (fun j => if h : j ∈ Sw then xw ⟨j, h⟩ else 0) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_add]
          ext i
          simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k ∈ Sv
          · have hku : k ∈ Su := Finset.mem_union_left Sw hk
            congr 1
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hjw : j ∈ Sw
            · have hjv : j ∉ Sv := Finset.disjoint_right.mp hdisj hjw
              have hju : j ∈ Su := Finset.mem_union_right Sv hjw
              simp [paddedCutMatrix, paddedCrossMatrix, A, B, yv, hk, hku, hjw, hjv, hju]
            · by_cases hju : j ∈ Su
              · have hjv : j ∈ Sv := (Finset.mem_union.mp hju).resolve_right hjw
                simp [paddedCutMatrix, paddedCrossMatrix, A, B, yv, hk, hku, hjw, hjv, hju]
              · have hjv : j ∉ Sv := fun h => hju (Finset.mem_union_left Sw h)
                simp [paddedCutMatrix, paddedCrossMatrix, A, B, yv, hk, hku, hjw, hjv, hju]
          · simp [hsupp_V i k hk]
        rw [hAv, dotProduct_add]
        congr 1
        rw [← dotProduct_transpose_mulVec, Matrix.transpose_mul, dotProduct_comm]
        simp only [dotProduct]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j ∈ Sw)]
        have hz : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ Sw),
            (if h : j ∈ Sw then xw ⟨j, h⟩ else 0) * ((Bᵀ * stV.Mᵀ) *ᵥ zv) j) = 0 :=
          Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
        rw [hz, add_zero, ← Finset.sum_coe_sort (Finset.univ.filter fun j : Fin n => j ∈ Sw)]
        let eW : {j // j ∈ Finset.univ.filter fun j : Fin n => j ∈ Sw} ≃ {w // w ∈ Sw} :=
          { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
            invFun := fun w => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Fintype.sum_equiv eW.symm _ _ (fun _ => rfl)]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [eW, Equiv.coe_fn_symm_mk, w.2, ↓reduceDIte]
      simp_rw [hstepV, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun zv _ => ?_
      -- Apply `ihR` with `yw := stV.Mᵀ *ᵥ zv` on `Sv` and `y` outside `Su`.
      let yw : Fin n → ZMod 2 := fun j =>
        if j ∈ Sv then (stV.Mᵀ *ᵥ zv) j else if j ∉ Su then y j else 0
      have hW_match :
          (∑ xw : {v // v ∈ Sw} → ZMod 2,
            D.subdiagramWeight Sw (fun v => if h : v ∈ Sw then xw ⟨v, h⟩ else 0) *
              bitSign (∑ w : {v // v ∈ Sw}, xw w * (A *ᵥ y) w.1) *
              (stV.psi zv * bitSign (zv ⬝ᵥ ((stV.M * A) *ᵥ y)) *
                bitSign (∑ w : {v // v ∈ Sw}, xw w * ((Bᵀ * stV.Mᵀ) *ᵥ zv) w.1))) =
          stV.psi zv * bitSign (zv ⬝ᵥ ((stV.M * A) *ᵥ y)) *
            D.cutFunctional Sw (fun u => yw u.1) := by
        rw [D.cutFunctional_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun xw _ => ?_
        have hdotW :
            (∑ u : {v // v ∈ Sw}, ∑ c : {v // v ∈ Swᶜ},
              xw u * biadjMatrix D.graph Sw Swᶜ u c * yw c.1) =
            (∑ w : {v // v ∈ Sw}, xw w * (A *ᵥ y) w.1) +
              (∑ w : {v // v ∈ Sw}, xw w * ((Bᵀ * stV.Mᵀ) *ᵥ zv) w.1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← mul_add]
          have hrowW :
              (∑ c : {v // v ∈ Swᶜ}, xw u * biadjMatrix D.graph Sw Swᶜ u c * yw c.1) =
              xw u * ∑ c : {v // v ∈ Swᶜ}, biadjMatrix D.graph Sw Swᶜ u c * yw c.1 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
          rw [hrowW]
          congr 1
          let eC : {c // c ∈ Swᶜ} ≃ {v // v ∈ Sv} ⊕ {c // c ∈ Suᶜ} :=
            { toFun := fun c =>
                if hv : c.1 ∈ Sv then Sum.inl ⟨c.1, hv⟩
                else Sum.inr ⟨c.1, Finset.mem_compl.mpr fun hmem =>
                  (Finset.mem_union.mp hmem).elim hv (Finset.mem_compl.mp c.2)⟩
              invFun := Sum.elim
                (fun v => ⟨v.1, Finset.mem_compl.mpr (Finset.disjoint_left.mp hdisj v.2)⟩)
                (fun c => ⟨c.1, Finset.mem_compl.mpr fun hw =>
                  Finset.mem_compl.mp c.2 (Finset.mem_union_right Sv hw)⟩)
              left_inv := fun ⟨c, hc⟩ => by by_cases hv : c ∈ Sv <;> simp [hv]
              right_inv := fun s => by
                rcases s with ⟨v, hv⟩ | ⟨c, hc⟩
                · simp [hv]
                · have hnot : c ∉ Sv := fun hv =>
                    Finset.mem_compl.mp hc (Finset.mem_union_left Sw hv)
                  simp [hnot] }
          rw [← Fintype.sum_equiv eC.symm _ _ (fun _ => rfl), Fintype.sum_sum_type, add_comm]
          congr 1
          · have huu : u.1 ∈ Su := Finset.mem_union_right Sv u.2
            simp only [Matrix.mulVec, dotProduct, paddedCutMatrix, A, Matrix.of_apply, huu,
              true_and]
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j ∈ Suᶜ)]
            have hz : (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j ∈ Suᶜ),
                (if j ∉ Su ∧ D.graph.Adj u.1 j then (1 : ZMod 2) else 0) * y j) = 0 :=
              Finset.sum_eq_zero fun j hj => by
                have hjS : j ∈ Su := by simpa using (Finset.mem_filter.mp hj).2
                simp [hjS]
            rw [hz, add_zero, ← Finset.sum_coe_sort (Finset.univ.filter fun j : Fin n => j ∈ Suᶜ)]
            let eC' : {j // j ∈ Finset.univ.filter fun j : Fin n => j ∈ Suᶜ} ≃ {c // c ∈ Suᶜ} :=
              { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
                invFun := fun c => ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            rw [← Fintype.sum_equiv eC'.symm _ _ (fun _ => rfl)]
            refine Finset.sum_congr rfl fun c _ => ?_
            have hc : c.1 ∉ Su := Finset.mem_compl.mp c.2
            have hnotv : c.1 ∉ Sv := fun hv => hc (Finset.mem_union_left Sw hv)
            simp only [eC, eC', Equiv.coe_fn_symm_mk, Sum.elim_inr, yw, hnotv, ↓reduceIte, hc,
              not_false_eq_true, true_and, biadjMatrix_apply]
          · rw [← Matrix.mulVec_mulVec]
            change _ = ∑ j : Fin n, Bᵀ u.1 j * (stV.Mᵀ *ᵥ zv) j
            simp only [Matrix.transpose_apply, paddedCrossMatrix, B, Matrix.of_apply]
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j ∈ Sv)]
            have hz : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ Sv),
                (if j ∈ Sv ∧ u.1 ∈ Sw ∧ D.graph.Adj j u.1 then (1 : ZMod 2) else 0) *
                  (stV.Mᵀ *ᵥ zv) j) = 0 :=
              Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
            rw [hz, add_zero, ← Finset.sum_coe_sort (Finset.univ.filter fun j : Fin n => j ∈ Sv)]
            let eV : {j // j ∈ Finset.univ.filter fun j : Fin n => j ∈ Sv} ≃ {v // v ∈ Sv} :=
              { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
                invFun := fun v => ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            rw [← Fintype.sum_equiv eV.symm _ _ (fun _ => rfl)]
            refine Finset.sum_congr rfl fun v _ => ?_
            simp only [eC, eV, Equiv.coe_fn_symm_mk, Sum.elim_inl, yw, v.2, u.2, ↓reduceIte,
              true_and, biadjMatrix_apply, D.graph.adj_comm]
        rw [hdotW, bitSign_add]
        ring
      rw [hW_match, ← ihR.2.2 yw, Finset.mul_sum]
      refine Finset.sum_congr rfl fun zw _ => ?_
      have hAw : (stW.M * paddedCutMatrix D.graph Sw) *ᵥ yw =
          (stW.M * A) *ᵥ y + (stW.M * Bᵀ * stV.Mᵀ) *ᵥ zv := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mul_assoc stW.M Bᵀ stV.Mᵀ,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]
        ext i
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ Sw
        · have hku : k ∈ Su := Finset.mem_union_right Sv hk
          congr 1
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hjv : j ∈ Sv
          · have hjw : j ∉ Sw := Finset.disjoint_left.mp hdisj hjv
            have hju : j ∈ Su := Finset.mem_union_left Sw hjv
            simp [paddedCutMatrix, paddedCrossMatrix, A, B, yw, hk, hku, hjv, hjw, hju,
              D.graph.adj_comm, Matrix.mulVec, dotProduct]
          · by_cases hju : j ∈ Su
            · have hjw : j ∈ Sw := (Finset.mem_union.mp hju).resolve_left hjv
              simp [paddedCutMatrix, paddedCrossMatrix, A, B, yw, hk, hku, hjv, hjw, hju]
            · have hjw : j ∉ Sw := fun h => hju (Finset.mem_union_right Sv h)
              simp [paddedCutMatrix, paddedCrossMatrix, A, B, yw, hk, hku, hjv, hjw, hju]
        · simp [hsupp_W i k hk]
      rw [hAw, dotProduct_add]
      have hsymm :
          zw ⬝ᵥ ((stW.M * Bᵀ * stV.Mᵀ) *ᵥ zv) = zv ⬝ᵥ ((stV.M * B * stW.Mᵀ) *ᵥ zw) := by
        rw [← dotProduct_transpose_mulVec, dotProduct_comm]
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hsymm]
      have hcomb : bitSign (zv ⬝ᵥ ((stV.M * A) *ᵥ y)) *
          bitSign (zw ⬝ᵥ ((stW.M * A) *ᵥ y) + zv ⬝ᵥ ((stV.M * B * stW.Mᵀ) *ᵥ zw)) =
          bitSign (zv ⬝ᵥ ((stV.M * B * stW.Mᵀ) *ᵥ zw) +
            zv ⬝ᵥ ((stV.M * A) *ᵥ y) + zw ⬝ᵥ ((stW.M * A) *ᵥ y)) := by
        rw [← bitSign_add]; congr 1; ring
      symm
      calc stV.psi zv * bitSign (zv ⬝ᵥ ((stV.M * A) *ᵥ y)) *
              (stW.psi zw * bitSign (zw ⬝ᵥ ((stW.M * A) *ᵥ y) +
                zv ⬝ᵥ ((stV.M * B * stW.Mᵀ) *ᵥ zw)))
          = stV.psi zv * stW.psi zw * (bitSign (zv ⬝ᵥ ((stV.M * A) *ᵥ y)) *
              bitSign (zw ⬝ᵥ ((stW.M * A) *ᵥ y) +
                zv ⬝ᵥ ((stV.M * B * stW.Mᵀ) *ᵥ zw))) := by ring
        _ = stV.psi zv * stW.psi zw *
              bitSign (zv ⬝ᵥ ((stV.M * B * stW.Mᵀ) *ᵥ zw) +
                zv ⬝ᵥ ((stV.M * A) *ᵥ y) + zw ⬝ᵥ ((stW.M * A) *ᵥ y)) := by rw [hcomb]

/-- **Operation count bound of `contractSubtree`** (`main.tex:292`): for every disjoint binary
partition tree `t` on `Fin n`,
`(contractSubtree D t).ops ≤ 12 * (n + 1)^3 * treeFlops D.graph t`. -/
theorem contractSubtree_ops_le {n : ℕ} (D : GraphLikeZX (Fin n)) [DecidableRel D.graph.Adj] :
    ∀ t : BinTree (Fin n), IsDisjointTree t →
      (contractSubtree D t).ops ≤ 12 * (n + 1) ^ 3 * treeFlops D.graph t
  | .leaf v₀, _ => by
    rw [treeFlops_leaf]
    unfold contractSubtree
    dsimp only
    have hcube : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
    split_ifs <;> dsimp only <;> omega
  | .node l r, .node hdl hdr hdisj_set => by
    have ihL := contractSubtree_ops_le D l hdl
    have ihR := contractSubtree_ops_le D r hdr
    have invL := contractSubtree_inv D l hdl
    have invR := contractSubtree_inv D r hdr
    let Sv := binTreeFinset l
    let Sw := binTreeFinset r
    let Su := Sv ∪ Sw
    let stV := contractSubtree D l
    let stW := contractSubtree D r
    let ps := rankProjectorSplit (paddedCutMatrix D.graph Su)
    have hru_eq : ps.r = D.graph.cutRank (BinTree.node l r).leafSet := by
      rw [rankProjectorSplit_r, rank_paddedCutMatrix, Finset.coe_union, coe_binTreeFinset,
        coe_binTreeFinset, BinTree.leafSet_node]
    have hrv_eq : stV.r = D.graph.cutRank l.leafSet := by
      rw [invL.1, coe_binTreeFinset]
    have hrw_eq : stW.r = D.graph.cutRank r.leafSet := by
      rw [invR.1, coe_binTreeFinset]
    have hle_n : ∀ S : Set (Fin n), D.graph.cutRank S ≤ n := fun S =>
      (D.graph.cutRank_le_ncard S).trans ((Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp))
    have hsub_u : ps.r ≤ stV.r + stW.r := by
      rw [hru_eq, hrv_eq, hrw_eq, BinTree.leafSet_node]
      have h := D.graph.cutRank_union_add_inter_le l.leafSet r.leafSet
      rw [Set.disjoint_iff_inter_eq_empty.mp hdisj_set, D.graph.cutRank_empty, add_zero] at h
      exact h
    have hsub_w : stW.r ≤ ps.r + stV.r := by
      rw [hru_eq, hrv_eq, hrw_eq, ← D.graph.cutRank_compl_set r.leafSet,
        ← D.graph.cutRank_compl_set (BinTree.node l r).leafSet]
      have hEq : (BinTree.node l r).leafSetᶜ ∪ l.leafSet = r.leafSetᶜ := by
        ext x
        simp only [BinTree.leafSet_node, Set.mem_union, Set.mem_compl_iff]
        constructor
        · rintro (h | h) hx
          · exact h (Or.inr hx)
          · exact Set.disjoint_left.mp hdisj_set h hx
        · intro hx
          by_cases hxl : x ∈ l.leafSet
          · exact Or.inr hxl
          · exact Or.inl (not_or.mpr ⟨hxl, hx⟩)
      have hdisj' : Disjoint (BinTree.node l r).leafSetᶜ l.leafSet := by
        rw [Set.disjoint_left]
        intro x hx hxl
        exact hx (by rw [BinTree.leafSet_node]; exact Or.inl hxl)
      have h := D.graph.cutRank_union_add_inter_le (BinTree.node l r).leafSetᶜ l.leafSet
      rw [Set.disjoint_iff_inter_eq_empty.mp hdisj', D.graph.cutRank_empty, add_zero, hEq] at h
      exact h
    have hsub_v : stV.r ≤ ps.r + stW.r := by
      rw [hru_eq, hrv_eq, hrw_eq, ← D.graph.cutRank_compl_set l.leafSet,
        ← D.graph.cutRank_compl_set (BinTree.node l r).leafSet]
      have hEq : (BinTree.node l r).leafSetᶜ ∪ r.leafSet = l.leafSetᶜ := by
        ext x
        simp only [BinTree.leafSet_node, Set.mem_union, Set.mem_compl_iff]
        constructor
        · rintro (h | h) hx
          · exact h (Or.inl hx)
          · exact Set.disjoint_right.mp hdisj_set h hx
        · intro hx
          by_cases hxr : x ∈ r.leafSet
          · exact Or.inr hxr
          · exact Or.inl (not_or.mpr ⟨hx, hxr⟩)
      have hdisj' : Disjoint (BinTree.node l r).leafSetᶜ r.leafSet := by
        rw [Set.disjoint_left]
        intro x hx hxr
        exact hx (by rw [BinTree.leafSet_node]; exact Or.inr hxr)
      have h := D.graph.cutRank_union_add_inter_le (BinTree.node l r).leafSetᶜ r.leafSet
      rw [Set.disjoint_iff_inter_eq_empty.mp hdisj', D.graph.cutRank_empty, add_zero, hEq] at h
      exact h
    have hconv := convOptimal_ops_le stV.psi stW.psi
      (stV.M * paddedCrossMatrix D.graph Sv Sw * stW.Mᵀ) (stV.M * ps.U) (stW.M * ps.U)
      (hru_eq ▸ hle_n _) (hrv_eq ▸ hle_n _) (hrw_eq ▸ hle_n _) hsub_u hsub_w hsub_v
    have hmin_eq : min (stV.r + stW.r) (min (ps.r + stV.r) (ps.r + stW.r)) =
        treeNodeWeight D.graph (.node l r) := by
      rw [treeNodeWeight_node, hru_eq, hrv_eq, hrw_eq]
    rw [hmin_eq] at hconv
    have h1pow : 1 ≤ 2 ^ treeNodeWeight D.graph (.node l r) := Nat.one_le_two_pow
    have hpoly : 4 * (n + 1) ^ 3 + 8 * (n + 1) ^ 2 * 2 ^ treeNodeWeight D.graph (.node l r) ≤
        12 * (n + 1) ^ 3 * 2 ^ treeNodeWeight D.graph (.node l r) := by
      have hsq : (n + 1) ^ 2 ≤ (n + 1) ^ 3 :=
        Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 3)
      nlinarith
    rw [treeFlops_node]
    change stV.ops + stW.ops + 4 * (n + 1) ^ 3 +
        (convOptimal stV.psi stW.psi (stV.M * paddedCrossMatrix D.graph Sv Sw * stW.Mᵀ)
          (stV.M * ps.U) (stW.M * ps.U)).2 ≤ _
    linarith

/-! ### Top-level Diagram Contraction, Proposition `sim-proposition`, and Corollaries -/

/-- Output of contracting a closed graph-like ZX-diagram `D`: exact complex scalar evaluation
`D.evalClosed` together with the total arithmetic operation count. -/
structure ContractionResult where
  /-- Exact complex scalar amplitude computed by the contraction algorithm. -/
  value : ℂ
  /-- Total arithmetic operation count executed during contraction. -/
  ops : ℕ

/-- Contract a closed graph-like ZX-diagram `D` on `Fin n` along a rooted binary partition tree
`t : BinTree (Fin n)` of `Set.univ` (Steps 1–6 + root scalar extraction + `2^{-|E|/2}`
normalization, `main.tex:239-292`). -/
noncomputable def contractTree {n : ℕ} (D : GraphLikeZX (Fin n)) [DecidableRel D.graph.Adj]
    (t : BinTree (Fin n)) : ContractionResult :=
  let st := contractSubtree D t
  let raw : ℂ := if h : st.r = 0 then st.psi (fun i => absurd i.2 (by omega)) else 0
  { value := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ D.graph.edgeFinset.card * raw
    ops := st.ops + n ^ 2 + 1 }

/-- Exact scalar correctness of `contractTree` on any disjoint binary partition tree `t` of
`Set.univ`. -/
theorem contractTree_value_eq_evalClosed {n : ℕ} (D : GraphLikeZX (Fin n))
    [DecidableRel D.graph.Adj] {t : BinTree (Fin n)} (hd : IsDisjointTree t)
    (hleaf : t.leafSet = Set.univ) :
    (contractTree D t).value = D.evalClosed := by
  have hinv := contractSubtree_inv D t hd
  have hSu : binTreeFinset t = Finset.univ := by
    ext v
    have h := Set.ext_iff.mp ((coe_binTreeFinset t).trans hleaf) v
    simpa using h
  have hr0 : (contractSubtree D t).r = 0 := by
    rw [hinv.1, coe_binTreeFinset, hleaf, D.graph.cutRank_univ]
  have hraw : ∀ z : Fin (contractSubtree D t).r → ZMod 2,
      (contractSubtree D t).psi z = D.evalUnnorm := fun z => by
    have heval := hinv.2.2 0
    have huniq : Unique (Fin (contractSubtree D t).r → ZMod 2) :=
      { default := fun i => absurd i.2 (by omega)
        uniq := fun f => funext fun i => absurd i.2 (by omega) }
    rw [Fintype.sum_eq_single huniq.default (fun f hf => absurd (huniq.uniq f) hf)] at heval
    have hdot0 : huniq.default ⬝ᵥ
        (((contractSubtree D t).M * paddedCutMatrix D.graph (binTreeFinset t)) *ᵥ 0) = 0 := by
      simp [dotProduct, Matrix.mulVec_zero]
    rw [hdot0, bitSign_zero, mul_one] at heval
    rw [huniq.uniq z, heval]
    change D.cutFunctional (binTreeFinset t) (fun _ => 0) = D.evalUnnorm
    generalize binTreeFinset t = S at hSu ⊢
    subst hSu
    exact D.cutFunctional_univ (fun _ => 0)
  unfold contractTree
  dsimp only
  simp only [hr0, ↓reduceDIte]
  rw [hraw, D.evalClosed_eq]

/-- Operation-count bound of `contractTree`: `≤ 13 * (n + 1)^3 * treeFlops D.graph t`. -/
theorem contractTree_ops_le {n : ℕ} (D : GraphLikeZX (Fin n)) [DecidableRel D.graph.Adj]
    {t : BinTree (Fin n)} (hd : IsDisjointTree t) :
    (contractTree D t).ops ≤ 13 * (n + 1) ^ 3 * treeFlops D.graph t := by
  have hops := contractSubtree_ops_le D t hd
  have hpos := treeFlops_pos D.graph t
  have hcube : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
  have hsq : n ^ 2 + 1 ≤ (n + 1) ^ 3 := by omega
  unfold contractTree
  dsimp only
  nlinarith

/-- Reindexing a `GraphLikeZX` along a vertex bijection `e : V ≃ W`. -/
def GraphLikeZX.reindex {V W : Type*} (D : GraphLikeZX V) (e : V ≃ W) : GraphLikeZX W where
  graph :=
    { Adj := fun a b => D.graph.Adj (e.symm a) (e.symm b)
      symm := ⟨fun _ _ h => D.graph.symm.symm _ _ h⟩
      loopless := ⟨fun a => D.graph.loopless.irrefl (e.symm a)⟩ }
  phase a := D.phase (e.symm a)

/-- Adjacency in a reindexed diagram `D.reindex e`. -/
theorem GraphLikeZX.reindex_adj_iff {V W : Type*} (D : GraphLikeZX V) (e : V ≃ W) (a b : W) :
    (D.reindex e).graph.Adj a b ↔ D.graph.Adj (e.symm a) (e.symm b) := by
  exact Iff.rfl

/-- Phase in a reindexed diagram `D.reindex e`. -/
theorem GraphLikeZX.reindex_phase {V W : Type*} (D : GraphLikeZX V) (e : V ≃ W) (a : W) :
    (D.reindex e).phase a = D.phase (e.symm a) := by
  exact rfl

/-- Mapping leaves of a `BinTree` along a function `f : V → W`. -/
def binTreeMap {V W : Type*} (f : V → W) : BinTree V → BinTree W
  | .leaf v => .leaf (f v)
  | .node l r => .node (binTreeMap f l) (binTreeMap f r)

/-- Leaf set of a mapped `BinTree`. -/
theorem binTreeMap_leafSet {V W : Type*} (f : V → W) :
    ∀ t : BinTree V, (binTreeMap f t).leafSet = f '' t.leafSet
  | .leaf v => by simp [binTreeMap, BinTree.leafSet_leaf]
  | .node l r => by
    simp only [binTreeMap, BinTree.leafSet_node, binTreeMap_leafSet, Set.image_union]

/-- Mapping a disjoint tree along a bijection preserves `IsDisjointTree`. -/
theorem binTreeMap_isDisjointTree {V W : Type*} {e : V ≃ W} :
    ∀ {t : BinTree V}, IsDisjointTree t → IsDisjointTree (binTreeMap e t)
  | .leaf v, _ => .leaf (e v)
  | .node l r, .node hdl hdr hd =>
    .node (binTreeMap_isDisjointTree hdl) (binTreeMap_isDisjointTree hdr) (by
      rw [binTreeMap_leafSet, binTreeMap_leafSet]
      exact Set.disjoint_image_of_injective e.injective hd)

/-- Reindexing along a bijection preserves `SimpleGraph.cutRank`. -/
theorem cutRank_reindex {V W : Type*} [Finite V] (G : SimpleGraph V) (e : V ≃ W)
    (S : Set V) :
    (GraphLikeZX.reindex ⟨G, fun _ => 0⟩ e).graph.cutRank (e '' S) = G.cutRank S := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofEquiv V e
  let G' := (GraphLikeZX.reindex ⟨G, fun _ => 0⟩ e).graph
  rw [SimpleGraph.cutRank_def, SimpleGraph.cutRankOver_eq_matrix_rank,
    SimpleGraph.cutRank_def, SimpleGraph.cutRankOver_eq_matrix_rank]
  let er : ↑(e '' S) ≃ ↑S :=
    { toFun := fun x => ⟨e.symm x.1, by rcases x.2 with ⟨a, ha, h⟩; rwa [← h, e.symm_apply_apply]⟩
      invFun := fun x => ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (e.apply_symm_apply x)
      right_inv := fun ⟨x, _⟩ => Subtype.ext (e.symm_apply_apply x) }
  let ec : ↑((e '' S)ᶜ) ≃ ↑(Sᶜ) :=
    { toFun := fun x => ⟨e.symm x.1, fun h => x.2 ⟨e.symm x.1, h, e.apply_symm_apply x.1⟩⟩
      invFun := fun x => ⟨e x.1, fun ⟨a, ha, h⟩ => x.2 (e.injective h ▸ ha)⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (e.apply_symm_apply x)
      right_inv := fun ⟨x, _⟩ => Subtype.ext (e.symm_apply_apply x) }
  have hsub : (G'.cutMatrix (ZMod 2) (e '' S)).submatrix er.symm ec.symm =
      G.cutMatrix (ZMod 2) S := by
    ext r c
    simp [G', GraphLikeZX.reindex, SimpleGraph.cutMatrix_apply, er, ec]
  rw [← hsub, Matrix.rank_submatrix]

/-- Reindexing preserves `treeFlops`. -/
theorem treeFlops_binTreeMap {V W : Type*} [Finite V] (D : GraphLikeZX V) (e : V ≃ W) :
    ∀ t : BinTree V, treeFlops (D.reindex e).graph (binTreeMap e t) = treeFlops D.graph t
  | .leaf _ => by simp only [binTreeMap, treeFlops_leaf]
  | .node l r => by
    have hcr : ∀ S : Set V, (D.reindex e).graph.cutRank (e '' S) = D.graph.cutRank S := fun S =>
      cutRank_reindex D.graph e S
    simp only [binTreeMap, treeFlops_node, treeNodeWeight_node, binTreeMap_leafSet,
      BinTree.leafSet_node, ← Set.image_union, hcr, treeFlops_binTreeMap]

/-- Reindexing preserves `evalUnnorm`. -/
theorem evalUnnorm_reindex {V W : Type*} [Fintype V] [Fintype W]
    (D : GraphLikeZX V) (e : V ≃ W) :
    (D.reindex e).evalUnnorm = D.evalUnnorm := by
  classical
  rw [GraphLikeZX.evalUnnorm_eq_sum, GraphLikeZX.evalUnnorm_eq_sum]
  let eX : (W → ZMod 2) ≃ (V → ZMod 2) :=
    { toFun := fun x v => x (e v)
      invFun := fun y w => y (e.symm w)
      left_inv := fun x => by ext w; simp
      right_inv := fun y => by ext v; simp }
  rw [← Fintype.sum_equiv eX.symm _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [GraphLikeZX.subdiagramWeight_eq, GraphLikeZX.subdiagramWeight_eq,
    GraphLikeZX.edgePhase_eq, GraphLikeZX.edgePhase_eq]
  congr 1
  · rw [← Fintype.prod_equiv e.symm (fun w => phaseFactor ((D.reindex e).phase w) (eX.symm y w))
      (fun v => phaseFactor (D.phase v) (y v))]
    intro w; rfl
  · refine Finset.prod_bij (fun ed _ => Sym2.map e.symm ed)
      (fun ed hed => ?_)
      (fun ed₁ _ ed₂ _ h => Sym2.map.injective e.symm.injective h)
      (fun ed hed => ?_) (fun ed _ => ?_)
    · induction ed using Sym2.ind with
      | _ a b =>
        simp only [Finset.mem_filter, Finset.mem_univ, implies_true, and_true,
          SimpleGraph.mem_edgeFinset, Sym2.map_mk, SimpleGraph.mem_edgeSet] at hed ⊢
        exact hed
    · induction ed using Sym2.ind with
      | _ a b =>
        simp only [Finset.mem_filter, Finset.mem_univ, implies_true, and_true,
          SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hed
        refine ⟨s(e a, e b), ?_, by simp [Sym2.map_mk]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, implies_true, and_true,
          SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        simpa [GraphLikeZX.reindex] using hed
    · induction ed using Sym2.ind with
      | _ a b => simp [Sym2.map_mk, Sym2.lift_mk, eX]

/-- Reindexing preserves `evalClosed`. -/
theorem evalClosed_reindex {V W : Type*} [Fintype V] [Fintype W]
    (D : GraphLikeZX V) (e : V ≃ W) :
    (D.reindex e).evalClosed = D.evalClosed := by
  classical
  rw [GraphLikeZX.evalClosed_eq, GraphLikeZX.evalClosed_eq, evalUnnorm_reindex]
  have hcard : (D.reindex e).graph.edgeFinset.card = D.graph.edgeFinset.card := by
    refine Finset.card_bij (fun ed _ => Sym2.map e.symm ed)
      (fun ed hed => ?_)
      (fun ed₁ _ ed₂ _ h => Sym2.map.injective e.symm.injective h)
      (fun ed hed => ?_)
    · induction ed using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hed
        rw [SimpleGraph.mem_edgeFinset, Sym2.map_mk, SimpleGraph.mem_edgeSet]
        exact hed
    · induction ed using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hed
        refine ⟨s(e a, e b), ?_, by simp [Sym2.map_mk]⟩
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        simpa [GraphLikeZX.reindex] using hed
  rw [hcard]

/-- Full contraction algorithm of Proposition `sim-proposition` (`main.tex:226-292`) on any finite
nonempty vertex type `V`, rooting a rank-decomposition `T` via
`RankDecomposition.exists_rootedBinTree` and running Steps 1–6 via `contractTree`. -/
noncomputable def contractDiagram {V I : Type*} [Fintype V] [Nonempty V] [Fintype I]
    (D : GraphLikeZX V) (T : RankDecomposition D.graph I) : ContractionResult :=
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let _ : DecidableRel (D.reindex e).graph.Adj := Classical.decRel _
  let t : BinTree V := Classical.choose T.exists_rootedBinTree
  contractTree (D.reindex e) (binTreeMap e t)

/-- **Proposition `sim-proposition`** (`\label{sim-proposition}`, `main.tex:226-236`):
given any closed graph-like ZX-diagram `D = (G, α)` on a nonempty finite vertex set `V` and any
rank-decomposition `T` of `G`, `contractDiagram D T` computes the exact scalar evaluation
`D.evalClosed` in `O(|V|^3 · flops(T)) = \tilde O(flops(T))` operations. -/
theorem sim_proposition {V I : Type*} [Fintype V] [Nonempty V] [Fintype I]
    (D : GraphLikeZX V) (T : RankDecomposition D.graph I) :
    (contractDiagram D T).value = D.evalClosed ∧
      (contractDiagram D T).ops ≤ 26 * (Fintype.card V + 1) ^ 3 * T.flops := by
  classical
  unfold contractDiagram
  dsimp only
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let t : BinTree V := Classical.choose T.exists_rootedBinTree
  have ht := Classical.choose_spec T.exists_rootedBinTree
  have hdisj_e : IsDisjointTree (binTreeMap e t) := binTreeMap_isDisjointTree ht.1
  have hleaf_e : (binTreeMap e t).leafSet = Set.univ := by
    rw [binTreeMap_leafSet, ht.2.1.2, Set.image_univ, e.range_eq_univ]
  constructor
  · rw [contractTree_value_eq_evalClosed (D.reindex e) hdisj_e hleaf_e, evalClosed_reindex]
  · have h1 := contractTree_ops_le (D.reindex e) hdisj_e
    rw [treeFlops_binTreeMap] at h1
    have h2 := ht.2.2.2
    calc (contractTree (D.reindex e) (binTreeMap e t)).ops
        ≤ 13 * (Fintype.card V + 1) ^ 3 * treeFlops D.graph t := h1
      _ ≤ 13 * (Fintype.card V + 1) ^ 3 * (2 * T.flops) := Nat.mul_le_mul_left _ h2
      _ = 26 * (Fintype.card V + 1) ^ 3 * T.flops := by ring

/-- **Corollary `general-decomp-corollary`** (`\label{general-decomp-corollary}`,
`main.tex:311-318`): contracting `D` along any rank-decomposition `T` of width `R = T.width`
takes `O(|V|^4 · 4^R) = \tilde O(4^R)` operations. -/
theorem general_decomp_corollary {V I : Type*} [Fintype V] [Nonempty V] [Fintype I]
    (D : GraphLikeZX V) (T : RankDecomposition D.graph I) :
    (contractDiagram D T).value = D.evalClosed ∧
      (contractDiagram D T).ops ≤ 52 * (Fintype.card V + 1) ^ 4 * 4 ^ T.width := by
  obtain ⟨hval, hops⟩ := sim_proposition D T
  refine ⟨hval, ?_⟩
  have hfl := T.flops_le_general
  have hle : Fintype.card V ≤ Fintype.card V + 1 := Nat.le_succ _
  calc (contractDiagram D T).ops
      ≤ 26 * (Fintype.card V + 1) ^ 3 * T.flops := hops
    _ ≤ 26 * (Fintype.card V + 1) ^ 3 * ((2 * Fintype.card V) * 4 ^ T.width) :=
        Nat.mul_le_mul_left _ hfl
    _ ≤ 26 * (Fintype.card V + 1) ^ 3 * ((2 * (Fintype.card V + 1)) * 4 ^ T.width) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hle))
    _ = 52 * (Fintype.card V + 1) ^ 4 * 4 ^ T.width := by ring

/-- **Corollary `linear-decomp-corollary`** (`\label{linear-decomp-corollary}`,
`main.tex:320-327`): contracting `D` along any linear rank-decomposition `T` of width `R = T.width`
takes `O(|V|^4 · 2^R) = \tilde O(2^R)` operations. -/
theorem linear_decomp_corollary {V I : Type*} [Fintype V] [Nonempty V] [Fintype I]
    (D : GraphLikeZX V) (T : RankDecomposition D.graph I) (hlin : T.IsLinear) :
    (contractDiagram D T).value = D.evalClosed ∧
      (contractDiagram D T).ops ≤ 104 * (Fintype.card V + 1) ^ 4 * 2 ^ T.width := by
  obtain ⟨hval, hops⟩ := sim_proposition D T
  refine ⟨hval, ?_⟩
  have hfl := hlin.flops_le_linear
  have hle : Fintype.card V ≤ Fintype.card V + 1 := Nat.le_succ _
  calc (contractDiagram D T).ops
      ≤ 26 * (Fintype.card V + 1) ^ 3 * T.flops := hops
    _ ≤ 26 * (Fintype.card V + 1) ^ 3 * (4 * Fintype.card V * 2 ^ T.width) :=
        Nat.mul_le_mul_left _ hfl
    _ ≤ 26 * (Fintype.card V + 1) ^ 3 * (4 * (Fintype.card V + 1) * 2 ^ T.width) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hle))
    _ = 104 * (Fintype.card V + 1) ^ 4 * 2 ^ T.width := by ring

end Papers.arxiv_2603_06764
