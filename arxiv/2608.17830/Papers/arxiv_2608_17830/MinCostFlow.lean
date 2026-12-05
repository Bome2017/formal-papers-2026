module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Oliver Stein, Alain
   Zemkoho, "A single loop method for quadratic minmax optimization", arXiv:2608.17830,
   https://arxiv.org/abs/2608.17830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17830.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Min-Cost Flow Adversarial Attack Recast

Formalization of Section 4.4 and Appendix E of Stefano Cipolla, Oliver Stein, and Alain Zemkoho,
*A single loop method for quadratic minmax optimization* (`arXiv:2608.17830`,
`MinMax.tex:2029-2120, 2613-2648`):

- **Directed flow network & incidence matrices (`\label{eq:incidence}`, `(4.2)`)**:
  - `DirectedFlowNetwork`, `DirectedFlowNetwork.incidenceMat`,
    `DirectedFlowNetwork.reducedIncidenceMat`, `DirectedFlowNetwork.sinkInVec`,
    `DirectedFlowNetwork.sum_incidenceMat_col_eq_zero`.
- **Matrix recast & feasibility (`(4.1)`–`(4.2)`)**:
  - Block Hessian, coupling, linear, and constraint matrices `flowQ11`, `flowQ12Unpadded`,
    `flowQ12`, `flowQ22Unpadded`, `flowQ22`, `harmonizedQ12Unpadded`, `harmonizedQ12`,
    `harmonizedQ22Unpadded`, `harmonizedQ22`, `flowCx`, `flowCyUnpadded`, `flowCy`, `flowAO`,
    `flowbO`, `flowAI`, `flowBIUnpadded`, `flowBI`, `flowbI`.
  - Unconditional positive semidefiniteness `flowQ11_posSemidef`, `flowQ22_posSemidef`,
    `harmonizedQ22_posSemidef`, dimension checks `one_lt_E_add_E`, `unpadded_row_count_gt_E`, and
    `flowRowCount_lt_E_add_V` (padding inner dimension `m = E + V` so `q < m`).
- **Objective comparison, harmonized match, & structural obstructions**:
  - `flowObj41` (`(4.1)`), `flowObjE` (`(E)`), `recastObj`, `harmonizedObj`,
    `flowObjE_eq_neg_flowObj41`, `recastObj_sub_flowObj41_eq`, `recastObj_eq_packYPad`,
    `minCostFlow_obj_eq_harmonized`, `harmonizedObj_eq_packYPad`.
  - `outerFeas_iff_packXZ`, `innerFeas_iff_packYPad`, `minCostFlow_factorTwo_mismatch_witness`,
    `minCostFlow_nonempty_S_obstruction`, `not_nonempty_S_of_nonneg_budget`, and
    `not_exists_quadraticMinMaxProblem_of_nonneg_budget` (proving that `(4.2)` violates `(1.5)`
    for every network with `0 ≤ a_b`, so no `QuadraticMinMaxProblem` instance exists without
    modifying the constraints).

## Source notes

- In `MinMax.tex:2059-2098`, the stated matrices `Q_{12} = [-1/2 diag(w); 0]` and
  `Q_{22} = diag(w)` yield `(1/2)` coefficients on `yᵀ diag(w) x` and `yᵀ diag(w) y` in
  `QuadraticMinMaxProblem.obj` rather than the unit coefficients of `(4.1)`
  (`recastObj_sub_flowObj41_eq`, `minCostFlow_factorTwo_mismatch_witness`); replacing them with
  `[-diag(w); 0]` and `2 diag(w)` restores exact equality (`minCostFlow_obj_eq_harmonized`).
- In `MinMax.tex:2065-2085`, the unpadded inner constraint block `B_I` has
  `q = (V - 2) + 1 + E > E` rows when `V ≥ 2` (`unpadded_row_count_gt_E`), and `z ≥ 0` is
  unconstrained above in `X`, leaving `Y(x, z) = ∅` whenever `z > p` (`0 ≤ a_b`,
  `minCostFlow_nonempty_S_obstruction`), so `(4.2)` admits no `QuadraticMinMaxProblem` instance
  satisfying `(1.5)` for any `a_b ≥ 0`.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2608_17830

/-! ### 1. Directed Flow Network and Incidence Matrices (Appendix E) -/

/-- Directed flow network for the min-cost flow adversarial attack formulation (`§4.4` and
`App. E`, `MinMax.tex:2058-2099, 2613-2647`). -/
structure DirectedFlowNetwork (V E : ℕ) where
  /-- At least two vertices (distinct source and sink). -/
  two_le_V : 2 ≤ V
  /-- At least one directed edge. -/
  one_le_E : 1 ≤ E
  /-- Distinguished source vertex `s`. -/
  src : Fin V
  /-- Distinguished sink vertex `t`. -/
  snk : Fin V
  /-- Distinctness of source and sink `s ≠ t`. -/
  src_ne_snk : src ≠ snk
  /-- Tail vertex of each directed edge `e`. -/
  tail : Fin E → Fin V
  /-- Head vertex of each directed edge `e`. -/
  head : Fin E → Fin V
  /-- Nonnegative edge congestion weight `w_e ≥ 0`. -/
  w : Fin E → ℝ
  w_nonneg : ∀ e, 0 ≤ w e
  /-- Edge capacity vector `p`. -/
  cap : Fin E → ℝ
  /-- Attacker total budget `a_b`. -/
  budget : ℝ
  /-- Required sink demand `r_t`. -/
  demand : ℝ
  /-- Positive outer regularization parameter `η > 0`. -/
  eta : ℝ
  eta_pos : 0 < eta

namespace DirectedFlowNetwork

section NetworkDefs

variable {V E : ℕ} (N : DirectedFlowNetwork V E)

/-- Vertex-edge incidence matrix `P ∈ ℝ^{V × E}` from `(E.1)` (`MinMax.tex:2615-2621`):
`P_{v, e} = +1` if `head e = v` and `-1` if `tail e = v` (net `0` on any self-loop). -/
def incidenceMat : Matrix (Fin V) (Fin E) ℝ :=
  Matrix.of fun v e ↦ (if N.head e = v then 1 else 0) - (if N.tail e = v then 1 else 0)

theorem incidenceMat_apply (v : Fin V) (e : Fin E) :
    N.incidenceMat v e = (if N.head e = v then 1 else 0) - (if N.tail e = v then 1 else 0) :=
  rfl

theorem incidenceMat_apply_of_ne {v : Fin V} {e : Fin E} (hno : N.tail e ≠ N.head e) :
    N.incidenceMat v e =
      if N.head e = v then 1 else if N.tail e = v then -1 else 0 := by
  rw [incidenceMat_apply]
  by_cases hh : N.head e = v
  · have ht : N.tail e ≠ v := hh ▸ hno
    simp [hh, ht]
  · by_cases ht : N.tail e = v <;> simp [hh, ht]

theorem sum_incidenceMat_col_eq_zero (e : Fin E) :
    ∑ v : Fin V, N.incidenceMat v e = 0 := by
  simp only [incidenceMat_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, sub_self]

/-- Reduced incidence matrix `P^{s, t}` obtained by deleting the source `s` and sink `t` rows
(`MinMax.tex:2062, 2638`). -/
def reducedIncidenceMat : Matrix {v : Fin V // v ≠ N.src ∧ v ≠ N.snk} (Fin E) ℝ :=
  Matrix.of fun v e ↦ N.incidenceMat v.1 e

theorem reducedIncidenceMat_apply (v : {v : Fin V // v ≠ N.src ∧ v ≠ N.snk}) (e : Fin E) :
    N.reducedIncidenceMat v e = N.incidenceMat v.1 e := rfl

/-- Indicator vector `\hat{e}` of edges entering the sink `t` (`MinMax.tex:2061, 2081`). -/
def sinkInVec : Fin E → ℝ := fun e ↦ if N.head e = N.snk then 1 else 0

theorem sinkInVec_apply (e : Fin E) :
    N.sinkInVec e = if N.head e = N.snk then 1 else 0 := rfl

theorem card_nonTerminalVertices :
    Fintype.card {v : Fin V // v ≠ N.src ∧ v ≠ N.snk} = V - 2 := by
  have hsub : ({N.src, N.snk} : Finset (Fin V)) ⊆ Finset.univ := Finset.subset_univ _
  have hpair : ({N.src, N.snk} : Finset (Fin V)).card = 2 :=
    Finset.card_pair N.src_ne_snk
  have hcard_eq : Fintype.card {v : Fin V // v ≠ N.src ∧ v ≠ N.snk} =
      (Finset.univ \ ({N.src, N.snk} : Finset (Fin V))).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext v
    simp [not_or]
  rw [hcard_eq, Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin, hpair]

/-- Total inner constraint row count `q = (V - 2) + (1 + E)` of `(4.2)`. -/
def flowRowCount (N : DirectedFlowNetwork V E) : ℕ :=
  Fintype.card {v : Fin V // v ≠ N.src ∧ v ≠ N.snk} + (1 + E)

theorem flowRowCount_eq : N.flowRowCount = V - 2 + (1 + E) := by
  rw [flowRowCount, N.card_nonTerminalVertices]

/-- Because `2 ≤ V`, the unpadded row count `q = (V - 2) + (1 + E)` exceeds `E`. -/
theorem unpadded_row_count_gt_E : E < N.flowRowCount := by
  rw [N.flowRowCount_eq]
  have hV : 2 ≤ V := N.two_le_V
  omega

/-- Because `2 ≤ V`, padding the inner space to `m = E + V` satisfies `q < m`. -/
theorem flowRowCount_lt_E_add_V : N.flowRowCount < E + V := by
  rw [N.flowRowCount_eq]
  have hV : 2 ≤ V := N.two_le_V
  omega

/-- Outer dimension slack `p = 1 < E + E = n` for `1 ≤ E`. -/
theorem one_lt_E_add_E (N : DirectedFlowNetwork V E) : 1 < E + E := by
  have hE : 1 ≤ E := N.one_le_E
  omega

/-- Equivalence indexing the `q` inner constraint rows of `(4.2)`. -/
noncomputable def flowRowEquiv :
    ({v : Fin V // v ≠ N.src ∧ v ≠ N.snk} ⊕ (Fin 1 ⊕ Fin E)) ≃ Fin N.flowRowCount :=
  ((Fintype.equivFin _).sumCongr finSumFinEquiv).trans finSumFinEquiv

end NetworkDefs

/-! ### 2. Index Packing and Block Matrices `(4.2)` -/

section RecastMatrices

variable {V E : ℕ} (N : DirectedFlowNetwork V E)

/-- Pack outer attack and slack vectors `(x, z) ∈ ℝ^E × ℝ^E` into `Fin (E + E) → ℝ`. -/
def packXZ (x z : Fin E → ℝ) : Fin (E + E) → ℝ := Sum.elim x z ∘ finSumFinEquiv.symm

/-- Extract attacker flow vector `x` from `xz : Fin (E + E) → ℝ`. -/
def unpackX (xz : Fin (E + E) → ℝ) : Fin E → ℝ := xz ∘ Fin.castAdd E

/-- Extract attacker slack vector `z` from `xz : Fin (E + E) → ℝ`. -/
def unpackZ (xz : Fin (E + E) → ℝ) : Fin E → ℝ := xz ∘ Fin.natAdd E

@[simp]
theorem unpackX_packXZ (x z : Fin E → ℝ) : unpackX (packXZ x z) = x := by
  ext e
  simp [unpackX, packXZ, finSumFinEquiv_symm_apply_castAdd]

@[simp]
theorem unpackZ_packXZ (x z : Fin E → ℝ) : unpackZ (packXZ x z) = z := by
  ext e
  change (Sum.elim x z) (finSumFinEquiv.symm (Fin.natAdd E e)) = z e
  rw [finSumFinEquiv_symm_apply_natAdd]; rfl

theorem packXZ_unpack (xz : Fin (E + E) → ℝ) : packXZ (unpackX xz) (unpackZ xz) = xz := by
  ext i
  rcases h : finSumFinEquiv.symm i with e | e
  · have hi : i = Fin.castAdd E e := by
      simpa [finSumFinEquiv_apply_left] using (finSumFinEquiv.apply_symm_apply i).symm.trans
        (congrArg finSumFinEquiv h)
    subst hi
    change (Sum.elim (unpackX xz) (unpackZ xz)) (finSumFinEquiv.symm (Fin.castAdd E e)) = _
    rw [finSumFinEquiv_symm_apply_castAdd]; rfl
  · have hi : i = Fin.natAdd E e := by
      simpa [finSumFinEquiv_apply_right] using (finSumFinEquiv.apply_symm_apply i).symm.trans
        (congrArg finSumFinEquiv h)
    subst hi
    change (Sum.elim (unpackX xz) (unpackZ xz)) (finSumFinEquiv.symm (Fin.natAdd E e)) = _
    rw [finSumFinEquiv_symm_apply_natAdd]; rfl

/-- Pack inner flow vector `y ∈ ℝ^E` with `V` dummy slack variables into `Fin (E + V) → ℝ`. -/
def packYPad (y : Fin E → ℝ) (yDummy : Fin V → ℝ) : Fin (E + V) → ℝ :=
  Sum.elim y yDummy ∘ finSumFinEquiv.symm

/-- Extract network flow vector `y` from padded `yp : Fin (E + V) → ℝ`. -/
def unpackY (yp : Fin (E + V) → ℝ) : Fin E → ℝ := yp ∘ Fin.castAdd V

/-- Extract dummy slack variables from padded `yp : Fin (E + V) → ℝ`. -/
def unpackYDummy (yp : Fin (E + V) → ℝ) : Fin V → ℝ := yp ∘ Fin.natAdd E

@[simp]
theorem unpackY_packYPad (y : Fin E → ℝ) (yDummy : Fin V → ℝ) :
    unpackY (packYPad y yDummy) = y := by
  ext e
  change (Sum.elim y yDummy) (finSumFinEquiv.symm (Fin.castAdd V e)) = y e
  rw [finSumFinEquiv_symm_apply_castAdd]; rfl

@[simp]
theorem unpackYDummy_packYPad (y : Fin E → ℝ) (yDummy : Fin V → ℝ) :
    unpackYDummy (packYPad y yDummy) = yDummy := by
  ext v
  change (Sum.elim y yDummy) (finSumFinEquiv.symm (Fin.natAdd E v)) = yDummy v
  rw [finSumFinEquiv_symm_apply_natAdd]; rfl

theorem packYPad_unpack (yp : Fin (E + V) → ℝ) : packYPad (unpackY yp) (unpackYDummy yp) = yp := by
  ext j
  rcases h : finSumFinEquiv.symm j with e | v
  · have hj : j = Fin.castAdd V e := by
      simpa [finSumFinEquiv_apply_left] using (finSumFinEquiv.apply_symm_apply j).symm.trans
        (congrArg finSumFinEquiv h)
    subst hj
    change (Sum.elim (unpackY yp) (unpackYDummy yp)) (finSumFinEquiv.symm (Fin.castAdd V e)) = _
    rw [finSumFinEquiv_symm_apply_castAdd]; rfl
  · have hj : j = Fin.natAdd E v := by
      simpa [finSumFinEquiv_apply_right] using (finSumFinEquiv.apply_symm_apply j).symm.trans
        (congrArg finSumFinEquiv h)
    subst hj
    change (Sum.elim (unpackY yp) (unpackYDummy yp)) (finSumFinEquiv.symm (Fin.natAdd E v)) = _
    rw [finSumFinEquiv_symm_apply_natAdd]; rfl

/-- Outer quadratic Hessian `Q_{11} = diag(η I_E, η I_E)` (`MinMax.tex:2089-2092`). -/
def flowQ11 : Matrix (Fin (E + E)) (Fin (E + E)) ℝ :=
  Matrix.diagonal (fun _ ↦ N.eta)

theorem flowQ11_eq_fromBlocks :
    N.flowQ11 = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (N.eta • 1) 0 0 (N.eta • 1)) := by
  ext i j
  simp only [flowQ11, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply]
  rcases hi : finSumFinEquiv.symm i with e₁ | e₁ <;>
    rcases hj : finSumFinEquiv.symm j with e₂ | e₂
  · have hij : i = j ↔ e₁ = e₂ := by
      rw [← finSumFinEquiv.symm.apply_eq_iff_eq, hi, hj]; simp
    simp [hij, Matrix.one_apply]
  · have hij : i ≠ j := by
      intro heq; subst heq; rw [hi] at hj; cases hj
    simp [hij]
  · have hij : i ≠ j := by
      intro heq; subst heq; rw [hi] at hj; cases hj
    simp [hij]
  · have hij : i = j ↔ e₁ = e₂ := by
      rw [← finSumFinEquiv.symm.apply_eq_iff_eq, hi, hj]; simp
    simp [hij, Matrix.one_apply]

private lemma posSemidef_diagonal_of_nonneg {ι : Type*} [Finite ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) : (Matrix.diagonal d).PosSemidef := by
  cases nonempty_fintype ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose, Matrix.diagonal_transpose]; simp
  · simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_nonneg fun i _ ↦ by nlinarith [hd i, sq_nonneg (x i)]

theorem flowQ11_posSemidef : N.flowQ11.PosSemidef :=
  posSemidef_diagonal_of_nonneg fun _ ↦ N.eta_pos.le

/-- Paper's unpadded bilinear coupling matrix `Q_{12} = [-(1/2) diag(w); 0]`
(`MinMax.tex:2092-2095`). -/
noncomputable def flowQ12Unpadded : Matrix (Fin (E + E)) (Fin E) ℝ :=
  Matrix.reindex finSumFinEquiv (Equiv.refl _)
    (Matrix.fromRows (-(1 / 2 : ℝ) • Matrix.diagonal N.w) 0)

/-- Padded bilinear coupling matrix `Q_{12}` extending `flowQ12Unpadded` with zero columns. -/
noncomputable def flowQ12 : Matrix (Fin (E + E)) (Fin (E + V)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (-(1 / 2 : ℝ) • Matrix.diagonal N.w) 0 0 0)

/-- Harmonized unpadded coupling matrix `Q_{12}^{harm} = [-diag(w); 0]` matching `(4.1)`. -/
def harmonizedQ12Unpadded : Matrix (Fin (E + E)) (Fin E) ℝ :=
  Matrix.reindex finSumFinEquiv (Equiv.refl _)
    (Matrix.fromRows (-Matrix.diagonal N.w) 0)

/-- Harmonized padded coupling matrix `Q_{12}^{harm}`. -/
def harmonizedQ12 : Matrix (Fin (E + E)) (Fin (E + V)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (-Matrix.diagonal N.w) 0 0 0)

/-- Paper's unpadded inner Hessian `Q_{22} = diag(w)` (`MinMax.tex:2095-2096`). -/
def flowQ22Unpadded : Matrix (Fin E) (Fin E) ℝ := Matrix.diagonal N.w

/-- Padded inner Hessian `Q_{22} = diag(w, 0)`. -/
def flowQ22 : Matrix (Fin (E + V)) (Fin (E + V)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (Matrix.diagonal N.w) 0 0 0)

theorem flowQ22_eq_diagonal :
    N.flowQ22 = Matrix.diagonal (Sum.elim N.w 0 ∘ finSumFinEquiv.symm) := by
  ext i j
  simp only [flowQ22, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply,
    Function.comp_apply]
  rcases hi : finSumFinEquiv.symm i with e₁ | v₁ <;>
    rcases hj : finSumFinEquiv.symm j with e₂ | v₂
  · have hij : i = j ↔ e₁ = e₂ := by
      rw [← finSumFinEquiv.symm.apply_eq_iff_eq, hi, hj]; simp
    by_cases h12 : e₁ = e₂ <;> simp [hij, h12]
  · have hij : i ≠ j := fun h ↦ by subst h; rw [hi] at hj; cases hj
    simp [hij]
  · have hij : i ≠ j := fun h ↦ by subst h; rw [hi] at hj; cases hj
    simp [hij]
  · have hij : i = j ↔ v₁ = v₂ := by
      rw [← finSumFinEquiv.symm.apply_eq_iff_eq, hi, hj]; simp
    simp [hij]

theorem flowQ22_posSemidef : N.flowQ22.PosSemidef := by
  rw [N.flowQ22_eq_diagonal]
  refine posSemidef_diagonal_of_nonneg fun k ↦ ?_
  rcases h : finSumFinEquiv.symm k with e | v
  · simp [h, N.w_nonneg e]
  · simp [h]

/-- Harmonized unpadded inner Hessian `Q_{22}^{harm} = 2 diag(w)` matching `(4.1)`. -/
def harmonizedQ22Unpadded : Matrix (Fin E) (Fin E) ℝ := (2 : ℝ) • Matrix.diagonal N.w

/-- Harmonized padded inner Hessian `Q_{22}^{harm} = diag(2 w, 0)`. -/
def harmonizedQ22 : Matrix (Fin (E + V)) (Fin (E + V)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks ((2 : ℝ) • Matrix.diagonal N.w) 0 0 0)

theorem harmonizedQ22_eq_diagonal :
    N.harmonizedQ22 =
      Matrix.diagonal (Sum.elim (fun e ↦ (2 : ℝ) * N.w e) 0 ∘ finSumFinEquiv.symm) := by
  ext i j
  simp only [harmonizedQ22, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply,
    Function.comp_apply]
  rcases hi : finSumFinEquiv.symm i with e₁ | v₁ <;>
    rcases hj : finSumFinEquiv.symm j with e₂ | v₂
  · have hij : i = j ↔ e₁ = e₂ := by
      rw [← finSumFinEquiv.symm.apply_eq_iff_eq, hi, hj]; simp
    by_cases h12 : e₁ = e₂ <;> simp [hij, h12]
  · have hij : i ≠ j := fun h ↦ by subst h; rw [hi] at hj; cases hj
    simp [hij]
  · have hij : i ≠ j := fun h ↦ by subst h; rw [hi] at hj; cases hj
    simp [hij]
  · have hij : i = j ↔ v₁ = v₂ := by
      rw [← finSumFinEquiv.symm.apply_eq_iff_eq, hi, hj]; simp
    simp [hij]

theorem harmonizedQ22_posSemidef : N.harmonizedQ22.PosSemidef := by
  rw [N.harmonizedQ22_eq_diagonal]
  refine posSemidef_diagonal_of_nonneg fun k ↦ ?_
  rcases h : finSumFinEquiv.symm k with e | v
  · simp only [Function.comp_apply, h, Sum.elim_inl]
    exact mul_nonneg (by norm_num) (N.w_nonneg e)
  · simp [h]

/-- Outer linear objective vector `c_x = [0, 0]` (`MinMax.tex:2097`). -/
def flowCx (_N : DirectedFlowNetwork V E) : Fin (E + E) → ℝ := 0

/-- Unpadded inner linear objective vector `c_y = -w` (`MinMax.tex:2097`). -/
def flowCyUnpadded : Fin E → ℝ := -N.w

/-- Padded inner linear objective vector `c_y = (-w, 0)`. -/
def flowCy : Fin (E + V) → ℝ := Sum.elim (-N.w) 0 ∘ finSumFinEquiv.symm

/-- Outer constraint matrix `A_O = [eᵀ, 0]` (`MinMax.tex:2077`). -/
def flowAO (_N : DirectedFlowNetwork V E) : Matrix (Fin 1) (Fin (E + E)) ℝ :=
  Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols (Matrix.of fun _ _ ↦ 1) 0)

/-- Outer constraint RHS `b_O = [a_b]` (`MinMax.tex:2077`). -/
def flowbO : Fin 1 → ℝ := fun _ ↦ N.budget

/-- Inner coupling matrix `A_I = [[0, 0], [0, 0], [I_E, I_E]]` (`MinMax.tex:2077-2078`). -/
noncomputable def flowAI : Matrix (Fin N.flowRowCount) (Fin (E + E)) ℝ :=
  Matrix.reindex N.flowRowEquiv finSumFinEquiv
    (Matrix.fromBlocks (0 : Matrix {v : Fin V // v ≠ N.src ∧ v ≠ N.snk} (Fin E) ℝ) 0
      (Matrix.fromRows (0 : Matrix (Fin 1) (Fin E) ℝ) 1)
      (Matrix.fromRows (0 : Matrix (Fin 1) (Fin E) ℝ) 1))

/-- Paper's unpadded inner constraint matrix `B_I = [P^{s,t}; \hat{e}ᵀ; I_E]`
(`MinMax.tex:2079-2083`). -/
noncomputable def flowBIUnpadded : Matrix (Fin N.flowRowCount) (Fin E) ℝ :=
  Matrix.reindex N.flowRowEquiv (Equiv.refl _)
    (Matrix.fromRows N.reducedIncidenceMat (Matrix.fromRows (Matrix.of fun _ e ↦ N.sinkInVec e) 1))

/-- Padded inner constraint matrix `B_I` with zero columns on the `V` dummy variables. -/
noncomputable def flowBI : Matrix (Fin N.flowRowCount) (Fin (E + V)) ℝ :=
  Matrix.reindex N.flowRowEquiv finSumFinEquiv
    (Matrix.fromBlocks N.reducedIncidenceMat 0
      (Matrix.fromRows (Matrix.of fun _ e ↦ N.sinkInVec e) 1) 0)

/-- Inner constraint RHS `b_I = [0; r_t; p]` (`MinMax.tex:2083-2085`). -/
noncomputable def flowbI : Fin N.flowRowCount → ℝ :=
  Sum.elim 0 (Sum.elim (fun _ ↦ N.demand) N.cap) ∘ N.flowRowEquiv.symm

end RecastMatrices

/-! ### 3. Objective Identities, Factor-2 Witness, and Feasibility Analysis -/

section ObjectiveAndWitnesses

variable {V E : ℕ} (N : DirectedFlowNetwork V E)

private lemma reindex_mulVec {α₁ α₂ β₁ β₂ : Type*} [Fintype α₂] [Fintype β₂]
    (e₁ : α₁ ≃ β₁) (e₂ : α₂ ≃ β₂) (M : Matrix α₁ α₂ ℝ) (v : β₂ → ℝ) :
    Matrix.reindex e₁ e₂ M *ᵥ v = (M *ᵥ (v ∘ e₂)) ∘ e₁.symm := by
  ext i
  simp only [Function.comp_apply, mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e₂.symm (fun j ↦ M (e₁.symm i) (e₂.symm j) * v j)
    (fun k ↦ M (e₁.symm i) k * v (e₂ k)) fun j ↦ by rw [Equiv.apply_symm_apply]

private lemma dotProduct_pack_elim {a b : ℕ} (u₁ u₂ : Fin a → ℝ) (v₁ v₂ : Fin b → ℝ) :
    (Sum.elim u₁ v₁ ∘ finSumFinEquiv.symm) ⬝ᵥ (Sum.elim u₂ v₂ ∘ finSumFinEquiv.symm) =
      u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
  rw [dotProduct, ← Equiv.sum_comp finSumFinEquiv]
  simp [Fintype.sum_sum_type, dotProduct]

private lemma comp_finSumFinEquiv_pack {a b : ℕ} (u : Fin a → ℝ) (v : Fin b → ℝ) :
    (Sum.elim u v ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv = Sum.elim u v := by
  ext k; simp

private lemma flowQ11_mulVec_packXZ (x z : Fin E → ℝ) :
    N.flowQ11 *ᵥ packXZ x z = packXZ (N.eta • x) (N.eta • z) := by
  rw [N.flowQ11_eq_fromBlocks, packXZ, reindex_mulVec, comp_finSumFinEquiv_pack,
    Matrix.fromBlocks_mulVec]
  congr 1; ext (e | e) <;> simp [Matrix.smul_mulVec, Matrix.one_mulVec]

private lemma flowQ12_mulVec_packYPad (y : Fin E → ℝ) (yDummy : Fin V → ℝ) :
    N.flowQ12 *ᵥ packYPad y yDummy =
      packXZ (-(1 / 2 : ℝ) • (Matrix.diagonal N.w *ᵥ y)) 0 := by
  rw [flowQ12, packYPad, reindex_mulVec, comp_finSumFinEquiv_pack, Matrix.fromBlocks_mulVec]
  congr 1; ext (e | e)
  · simp [Matrix.zero_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec]
  · simp [Matrix.zero_mulVec]

private lemma harmonizedQ12_mulVec_packYPad (y : Fin E → ℝ) (yDummy : Fin V → ℝ) :
    N.harmonizedQ12 *ᵥ packYPad y yDummy =
      packXZ (-(Matrix.diagonal N.w *ᵥ y)) 0 := by
  rw [harmonizedQ12, packYPad, reindex_mulVec, comp_finSumFinEquiv_pack, Matrix.fromBlocks_mulVec]
  congr 1; ext (e | e)
  · simp [Matrix.zero_mulVec, Matrix.mulVec_diagonal]
  · simp [Matrix.zero_mulVec]

private lemma flowQ22_mulVec_packYPad (y : Fin E → ℝ) (yDummy : Fin V → ℝ) :
    N.flowQ22 *ᵥ packYPad y yDummy = packYPad (Matrix.diagonal N.w *ᵥ y) 0 := by
  rw [flowQ22, packYPad, reindex_mulVec, comp_finSumFinEquiv_pack, Matrix.fromBlocks_mulVec]
  congr 1; ext (e | v) <;> simp [Matrix.zero_mulVec]

private lemma harmonizedQ22_mulVec_packYPad (y : Fin E → ℝ) (yDummy : Fin V → ℝ) :
    N.harmonizedQ22 *ᵥ packYPad y yDummy = packYPad ((2 : ℝ) • (Matrix.diagonal N.w *ᵥ y)) 0 := by
  rw [harmonizedQ22, packYPad, reindex_mulVec, comp_finSumFinEquiv_pack, Matrix.fromBlocks_mulVec]
  congr 1; ext (e | v) <;> simp [Matrix.zero_mulVec, Matrix.smul_mulVec]

/-- Min-max objective from `(4.1)` (`MinMax.tex:2059`). -/
noncomputable def flowObj41 (x z y : Fin E → ℝ) : ℝ :=
  -(N.w ⬝ᵥ y) - y ⬝ᵥ (Matrix.diagonal N.w *ᵥ y) - y ⬝ᵥ (Matrix.diagonal N.w *ᵥ x) +
    (N.eta / 2 : ℝ) * (x ⬝ᵥ x) + (N.eta / 2 : ℝ) * (z ⬝ᵥ z)

/-- Max-min objective from Appendix E `(E)` (`MinMax.tex:2641`). -/
noncomputable def flowObjE (x z y : Fin E → ℝ) : ℝ :=
  N.w ⬝ᵥ y + y ⬝ᵥ (Matrix.diagonal N.w *ᵥ y) + y ⬝ᵥ (Matrix.diagonal N.w *ᵥ x) -
    (N.eta / 2 : ℝ) * (x ⬝ᵥ x) - (N.eta / 2 : ℝ) * (z ⬝ᵥ z)

theorem flowObjE_eq_neg_flowObj41 (x z y : Fin E → ℝ) :
    N.flowObjE x z y = -N.flowObj41 x z y := by
  simp only [flowObjE, flowObj41]; ring

/-- Quadratic objective produced by the paper's stated matrices `(Q11, Q12, Q22, cx, cy)`
(`MinMax.tex:2089-2098`). -/
noncomputable def recastObj (x z y : Fin E → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (packXZ x z ⬝ᵥ (N.flowQ11 *ᵥ packXZ x z)) +
    packXZ x z ⬝ᵥ (N.flowQ12 *ᵥ packYPad y 0) -
    (1 / 2 : ℝ) * (packYPad y 0 ⬝ᵥ (N.flowQ22 *ᵥ packYPad y 0)) +
    N.flowCx ⬝ᵥ packXZ x z + N.flowCy ⬝ᵥ packYPad y 0

/-- Quadratic objective produced by the harmonized matrices
`(Q11, Q12^{harm}, Q22^{harm}, cx, cy)`. -/
noncomputable def harmonizedObj (x z y : Fin E → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (packXZ x z ⬝ᵥ (N.flowQ11 *ᵥ packXZ x z)) +
    packXZ x z ⬝ᵥ (N.harmonizedQ12 *ᵥ packYPad y 0) -
    (1 / 2 : ℝ) * (packYPad y 0 ⬝ᵥ (N.harmonizedQ22 *ᵥ packYPad y 0)) +
    N.flowCx ⬝ᵥ packXZ x z + N.flowCy ⬝ᵥ packYPad y 0

private lemma dotProduct_diagonal_comm (d x y : Fin E → ℝ) :
    x ⬝ᵥ (Matrix.diagonal d *ᵥ y) = y ⬝ᵥ (Matrix.diagonal d *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, Matrix.diagonal_transpose, dotProduct_comm]

theorem recastObj_eq_formula (x z y : Fin E → ℝ) :
    N.recastObj x z y =
      -(N.w ⬝ᵥ y) - (1 / 2 : ℝ) * (y ⬝ᵥ (Matrix.diagonal N.w *ᵥ y)) -
        (1 / 2 : ℝ) * (y ⬝ᵥ (Matrix.diagonal N.w *ᵥ x)) +
        (N.eta / 2 : ℝ) * (x ⬝ᵥ x) + (N.eta / 2 : ℝ) * (z ⬝ᵥ z) := by
  rw [recastObj, N.flowQ11_mulVec_packXZ, N.flowQ12_mulVec_packYPad, N.flowQ22_mulVec_packYPad]
  simp only [packXZ, packYPad, flowCx, flowCy, zero_dotProduct]
  rw [dotProduct_pack_elim, dotProduct_pack_elim, dotProduct_pack_elim, dotProduct_pack_elim]
  simp only [dotProduct_zero, add_zero, dotProduct_smul, smul_eq_mul, neg_dotProduct,
    dotProduct_diagonal_comm N.w x y]
  ring

/-- Exact factor-2 discrepancy identity comparing the quadratic objective from
`MinMax.tex:2089-2098` against `(4.1)` (`MinMax.tex:2059`). -/
theorem recastObj_sub_flowObj41_eq (x z y : Fin E → ℝ) :
    N.recastObj x z y - N.flowObj41 x z y =
      (1 / 2 : ℝ) * (x ⬝ᵥ (Matrix.diagonal N.w *ᵥ y) + y ⬝ᵥ (Matrix.diagonal N.w *ᵥ y)) := by
  rw [N.recastObj_eq_formula, flowObj41, dotProduct_diagonal_comm N.w x y]
  ring

/-- Matrix-form quadratic objective for `(flowQ11, flowQ12, flowQ22, flowCx, flowCy)` is
independent of the dummy slack vector `yDummy`. -/
theorem recastObj_eq_packYPad (x z y : Fin E → ℝ) (yDummy : Fin V → ℝ) :
    (1 / 2 : ℝ) * (packXZ x z ⬝ᵥ (N.flowQ11 *ᵥ packXZ x z)) +
      packXZ x z ⬝ᵥ (N.flowQ12 *ᵥ packYPad y yDummy) -
      (1 / 2 : ℝ) * (packYPad y yDummy ⬝ᵥ (N.flowQ22 *ᵥ packYPad y yDummy)) +
      N.flowCx ⬝ᵥ packXZ x z + N.flowCy ⬝ᵥ packYPad y yDummy = N.recastObj x z y := by
  rw [recastObj, N.flowQ12_mulVec_packYPad, N.flowQ22_mulVec_packYPad,
    N.flowQ12_mulVec_packYPad, N.flowQ22_mulVec_packYPad]
  simp only [packYPad, flowCy]
  repeat rw [dotProduct_pack_elim]
  simp

/-- Harmonizing `Q_{12} = [-diag(w); 0]` and `Q_{22} = 2 diag(w)` yields exact objective equality
with `(4.1)`. -/
theorem minCostFlow_obj_eq_harmonized (x z y : Fin E → ℝ) :
    N.harmonizedObj x z y = N.flowObj41 x z y := by
  rw [harmonizedObj, N.flowQ11_mulVec_packXZ, N.harmonizedQ12_mulVec_packYPad,
    N.harmonizedQ22_mulVec_packYPad]
  simp only [packXZ, packYPad, flowCx, flowCy, zero_dotProduct]
  rw [dotProduct_pack_elim, dotProduct_pack_elim, dotProduct_pack_elim, dotProduct_pack_elim]
  simp only [dotProduct_zero, add_zero, dotProduct_smul, smul_eq_mul, dotProduct_neg,
    neg_dotProduct, dotProduct_diagonal_comm N.w x y, flowObj41]
  ring

/-- Matrix-form quadratic objective for the harmonized matrices
`(flowQ11, harmonizedQ12, harmonizedQ22, flowCx, flowCy)` equals `(4.1)` identically for every
dummy slack vector `yDummy`. -/
theorem harmonizedObj_eq_packYPad (x z y : Fin E → ℝ) (yDummy : Fin V → ℝ) :
    (1 / 2 : ℝ) * (packXZ x z ⬝ᵥ (N.flowQ11 *ᵥ packXZ x z)) +
      packXZ x z ⬝ᵥ (N.harmonizedQ12 *ᵥ packYPad y yDummy) -
      (1 / 2 : ℝ) * (packYPad y yDummy ⬝ᵥ (N.harmonizedQ22 *ᵥ packYPad y yDummy)) +
      N.flowCx ⬝ᵥ packXZ x z + N.flowCy ⬝ᵥ packYPad y yDummy = N.flowObj41 x z y := by
  rw [← N.minCostFlow_obj_eq_harmonized x z y, harmonizedObj,
    N.harmonizedQ12_mulVec_packYPad, N.harmonizedQ22_mulVec_packYPad,
    N.harmonizedQ12_mulVec_packYPad, N.harmonizedQ22_mulVec_packYPad]
  simp only [packYPad, flowCy]
  repeat rw [dotProduct_pack_elim]
  simp

private lemma flowAO_mulVec_packXZ (x z : Fin E → ℝ) :
    N.flowAO *ᵥ packXZ x z = fun _ ↦ ∑ e : Fin E, x e := by
  rw [flowAO, packXZ, reindex_mulVec, comp_finSumFinEquiv_pack]
  ext i
  simp [mulVec, dotProduct]

private lemma flowAI_mulVec_add_flowBI_mulVec (x z y : Fin E → ℝ) (yDummy : Fin V → ℝ) :
    N.flowAI *ᵥ packXZ x z + N.flowBI *ᵥ packYPad y yDummy =
      Sum.elim (N.reducedIncidenceMat *ᵥ y)
        (Sum.elim (fun _ ↦ N.sinkInVec ⬝ᵥ y) (x + y + z)) ∘ N.flowRowEquiv.symm := by
  rw [flowAI, flowBI, packXZ, packYPad, reindex_mulVec, reindex_mulVec,
    comp_finSumFinEquiv_pack, comp_finSumFinEquiv_pack]
  ext k
  simp only [Pi.add_apply, Function.comp_apply, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
    add_zero, Matrix.fromRows_mulVec, Matrix.one_mulVec]
  rcases N.flowRowEquiv.symm k with v | i | e
  · simp
  · simp [mulVec, dotProduct]
  · simp; ring

theorem outerFeas_iff_packXZ {x z : Fin E → ℝ} :
    (N.flowAO *ᵥ packXZ x z = N.flowbO ∧ ∀ i, 0 ≤ packXZ x z i) ↔
      (∑ e : Fin E, x e = N.budget) ∧ (∀ e, 0 ≤ x e) ∧ (∀ e, 0 ≤ z e) := by
  rw [N.flowAO_mulVec_packXZ]
  constructor
  · rintro ⟨hEq, hnn⟩
    refine ⟨congrFun hEq 0, fun e ↦ ?_, fun e ↦ ?_⟩
    · simpa [packXZ, finSumFinEquiv_symm_apply_castAdd] using hnn (Fin.castAdd E e)
    · have := hnn (Fin.natAdd E e)
      simpa only [packXZ, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd,
        Sum.elim_inr] using this
  · rintro ⟨hSum, hx, hz⟩
    refine ⟨funext fun _ ↦ hSum, fun i ↦ ?_⟩
    rcases h : finSumFinEquiv.symm i with e | e <;> simp [packXZ, h, hx, hz]

theorem innerFeas_iff_packYPad {x z y : Fin E → ℝ} {yDummy : Fin V → ℝ} :
    (N.flowAI *ᵥ packXZ x z + N.flowBI *ᵥ packYPad y yDummy = N.flowbI ∧
        ∀ j, 0 ≤ packYPad y yDummy j) ↔
      (N.reducedIncidenceMat *ᵥ y = 0 ∧ N.sinkInVec ⬝ᵥ y = N.demand ∧ x + y + z = N.cap) ∧
        (∀ e, 0 ≤ y e) ∧ (∀ v, 0 ≤ yDummy v) := by
  rw [N.flowAI_mulVec_add_flowBI_mulVec]
  constructor
  · rintro ⟨hEq, hnn⟩
    refine ⟨⟨funext fun v ↦ ?_, ?_, funext fun e ↦ ?_⟩, fun e ↦ ?_, fun v ↦ ?_⟩
    · simpa [flowbI] using congrFun hEq (N.flowRowEquiv (Sum.inl v))
    · simpa [flowbI] using congrFun hEq (N.flowRowEquiv (Sum.inr (Sum.inl 0)))
    · simpa [flowbI] using congrFun hEq (N.flowRowEquiv (Sum.inr (Sum.inr e)))
    · simpa [packYPad, finSumFinEquiv_symm_apply_castAdd] using hnn (Fin.castAdd V e)
    · have := hnn (Fin.natAdd E v)
      simpa only [packYPad, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd,
        Sum.elim_inr] using this
  · rintro ⟨⟨hP, hS, hC⟩, hy, hyD⟩
    refine ⟨funext fun k ↦ ?_, fun j ↦ ?_⟩
    · rcases h : N.flowRowEquiv.symm k with v | i | e
      · simpa [flowbI, h] using congrFun hP v
      · simpa [flowbI, h] using hS
      · simpa [flowbI, h] using congrFun hC e
    · rcases h : finSumFinEquiv.symm j with e | v <;> simp [packYPad, h, hy, hyD]

/-- Structural feasibility obstruction for `(4.2)`: because `z ≥ 0` is unconstrained above in the
outer set `X = {(x, z) ≥ 0 | eᵀ x = a_b}`, whenever `0 ≤ a_b` choosing `z > p` yields `(x, z) ∈ X`
with empty inner feasible set `Y(x, z) = ∅`. -/
theorem minCostFlow_nonempty_S_obstruction (hBudget : 0 ≤ N.budget) :
    ∃ xz : Fin (E + E) → ℝ, (N.flowAO *ᵥ xz = N.flowbO ∧ ∀ i, 0 ≤ xz i) ∧
      (¬ ∃ yp : Fin (E + V) → ℝ, N.flowAI *ᵥ xz + N.flowBI *ᵥ yp = N.flowbI ∧ ∀ j, 0 ≤ yp j) ∧
      (¬ ∃ y : Fin E → ℝ, N.reducedIncidenceMat *ᵥ y = 0 ∧ N.sinkInVec ⬝ᵥ y = N.demand ∧
        unpackX xz + y + unpackZ xz = N.cap ∧ ∀ e, 0 ≤ y e) := by
  let e₀ : Fin E := ⟨0, N.one_le_E⟩
  let x : Fin E → ℝ := fun e ↦ if e = e₀ then N.budget else 0
  let z : Fin E → ℝ := fun e ↦ max 0 (N.cap e) + 1
  refine ⟨packXZ x z, ?_, ?_, ?_⟩
  · rw [N.outerFeas_iff_packXZ]
    refine ⟨?_, fun e ↦ ?_, fun e ↦ by linarith [le_max_left 0 (N.cap e)]⟩
    · simp [x]
    · by_cases he : e = e₀ <;> simp [x, he, hBudget]
  · rintro ⟨yp, hFeas⟩
    rw [← packYPad_unpack yp, N.innerFeas_iff_packYPad] at hFeas
    have hc := congrFun hFeas.1.2.2 e₀
    have hx0 : 0 ≤ x e₀ := by simp [x, hBudget]
    have hy0 : 0 ≤ unpackY yp e₀ := hFeas.2.1 e₀
    have hz0 : N.cap e₀ + 1 ≤ z e₀ := by dsimp only [z]; linarith [le_max_right 0 (N.cap e₀)]
    simp only [Pi.add_apply] at hc
    linarith
  · rintro ⟨y, _, _, hCap, hy⟩
    have hc := congrFun hCap e₀
    simp only [unpackX_packXZ, unpackZ_packXZ, Pi.add_apply] at hc
    have hx0 : 0 ≤ x e₀ := by simp [x, hBudget]
    have hy0 : 0 ≤ y e₀ := hy e₀
    have hz0 : N.cap e₀ + 1 ≤ z e₀ := by dsimp only [z]; linarith [le_max_right 0 (N.cap e₀)]
    linarith

/-- Whenever `0 ≤ a_b`, no objective choice on the `(4.2)` constraints satisfies the inner
solvability assumption `(1.5)`. -/
theorem not_nonempty_S_of_nonneg_budget (hBudget : 0 ≤ N.budget)
    (Q11 : Matrix (Fin (E + E)) (Fin (E + E)) ℝ)
    (Q22 : Matrix (Fin (E + V)) (Fin (E + V)) ℝ)
    (Q12 : Matrix (Fin (E + E)) (Fin (E + V)) ℝ)
    (cx : Fin (E + E) → ℝ) (cy : Fin (E + V) → ℝ) :
    ¬ (∀ xz : Fin (E + E) → ℝ, (N.flowAO *ᵥ xz = N.flowbO ∧ ∀ i, 0 ≤ xz i) →
      ∃ yp : Fin (E + V) → ℝ, (N.flowAI *ᵥ xz + N.flowBI *ᵥ yp = N.flowbI ∧ ∀ j, 0 ≤ yp j) ∧
        ∀ yp' : Fin (E + V) → ℝ,
          (N.flowAI *ᵥ xz + N.flowBI *ᵥ yp' = N.flowbI ∧ ∀ j, 0 ≤ yp' j) →
          (1 / 2 : ℝ) * (xz ⬝ᵥ (Q11 *ᵥ xz)) + xz ⬝ᵥ (Q12 *ᵥ yp') -
              (1 / 2 : ℝ) * (yp' ⬝ᵥ (Q22 *ᵥ yp')) + cx ⬝ᵥ xz + cy ⬝ᵥ yp' ≤
            (1 / 2 : ℝ) * (xz ⬝ᵥ (Q11 *ᵥ xz)) + xz ⬝ᵥ (Q12 *ᵥ yp) -
              (1 / 2 : ℝ) * (yp ⬝ᵥ (Q22 *ᵥ yp)) + cx ⬝ᵥ xz + cy ⬝ᵥ yp) := by
  intro hS
  rcases N.minCostFlow_nonempty_S_obstruction hBudget with ⟨xz, hX, hNoY, _⟩
  rcases hS xz hX with ⟨yp, hY, _⟩
  exact hNoY ⟨yp, hY⟩

/-- Whenever `0 ≤ a_b`, no `QuadraticMinMaxProblem` instance has the `(4.2)` constraint data
`(flowAO, flowbO, flowAI, flowBI, flowbI)`. -/
theorem not_exists_quadraticMinMaxProblem_of_nonneg_budget (hBudget : 0 ≤ N.budget) :
    ¬ ∃ P : QuadraticMinMaxProblem (E + E) (E + V) 1 N.flowRowCount,
      P.AO = N.flowAO ∧ P.bO = N.flowbO ∧
        P.AI = N.flowAI ∧ P.BI = N.flowBI ∧ P.bI = N.flowbI := by
  rintro ⟨P, hAO, hbO, hAI, hBI, hbI⟩
  refine N.not_nonempty_S_of_nonneg_budget hBudget P.Q11 P.Q22 P.Q12 P.cx P.cy ?_
  intro xz hX
  have hXP : P.AO *ᵥ xz = P.bO ∧ ∀ i, 0 ≤ xz i := by simpa [hAO, hbO] using hX
  rcases P.nonempty_S xz hXP with ⟨yp, hYP, hMax⟩
  exact ⟨yp, by simpa [hAI, hBI, hbI] using hYP,
    fun yp' hY' ↦ hMax yp' (by simpa [hAI, hBI, hbI] using hY')⟩

end ObjectiveAndWitnesses

/-- Concrete 2-vertex, 1-edge `DirectedFlowNetwork` witness (`s = 0, t = 1, w = 1, p = 2, a_b = 1,
r_t = 1, η = 1`) proving that the stated matrices `(Q_{12}, Q_{22})` in `MinMax.tex:2089-2098`
differ from `(4.1)` (`MinMax.tex:2059`) on feasible points `(x, z, y) = (1, 0, 1)`, whereas the
harmonized matrices `([-diag(w); 0], 2 diag(w))` match `(4.1)` identically. -/
theorem minCostFlow_factorTwo_mismatch_witness :
    ∃ (N : DirectedFlowNetwork 2 1) (x z y : Fin 1 → ℝ),
      (N.flowAO *ᵥ packXZ x z = N.flowbO ∧ ∀ i, 0 ≤ packXZ x z i) ∧
      (N.flowAI *ᵥ packXZ x z + N.flowBI *ᵥ packYPad y (0 : Fin 2 → ℝ) = N.flowbI ∧
        ∀ j, 0 ≤ packYPad y (0 : Fin 2 → ℝ) j) ∧
      N.recastObj x z y ≠ N.flowObj41 x z y ∧
      N.harmonizedObj x z y = N.flowObj41 x z y := by
  let N : DirectedFlowNetwork 2 1 :=
    { two_le_V := le_rfl, one_le_E := le_rfl, src := 0, snk := 1, src_ne_snk := by decide,
      tail := fun _ ↦ 0, head := fun _ ↦ 1, w := fun _ ↦ 1, w_nonneg := fun _ ↦ zero_le_one,
      cap := fun _ ↦ 2, budget := 1, demand := 1, eta := 1, eta_pos := zero_lt_one }
  let x : Fin 1 → ℝ := fun _ ↦ 1
  let z : Fin 1 → ℝ := fun _ ↦ 0
  let y : Fin 1 → ℝ := fun _ ↦ 1
  refine ⟨N, x, z, y, ?_, ?_, ?_, N.minCostFlow_obj_eq_harmonized x z y⟩
  · rw [N.outerFeas_iff_packXZ]
    exact ⟨by simp [x, N], fun _ ↦ zero_le_one, fun _ ↦ le_rfl⟩
  · rw [N.innerFeas_iff_packYPad]
    refine ⟨⟨funext fun ⟨v, hv0, hv1⟩ ↦ False.elim (by fin_cases v <;> simp [N] at hv0 hv1),
      ?_, funext fun e ↦ ?_⟩, fun _ ↦ zero_le_one, fun _ ↦ le_rfl⟩
    · simp [sinkInVec, N, y, dotProduct]
    · simp [x, y, z, N]; norm_num
  · have hdiff := N.recastObj_sub_flowObj41_eq x z y
    have hpos : x ⬝ᵥ (Matrix.diagonal N.w *ᵥ y) + y ⬝ᵥ (Matrix.diagonal N.w *ᵥ y) = 2 := by
      simp [x, y, N, dotProduct, mulVec]; norm_num
    rw [hpos] at hdiff
    intro heq
    linarith

end DirectedFlowNetwork

end Papers.arxiv_2608_17830
