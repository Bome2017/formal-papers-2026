module

/- Source paper attribution (adapted work):
Authors: Amin Bahmanian, Anna Johnsen-Yu.
Title: "The Andersen-Hoffman Theorem for Equitable Rectangles",
arXiv:2606.28634v1 (arXiv:2606.28634, v1), https://arxiv.org/abs/2606.28634.
Copyright © 2026 Amin Bahmanian, Anna Johnsen-Yu.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode.
Disclaimer of warranties: provided without warranties per CC BY 4.0 Section 5.
Adaptation: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original authors is implied. -/

public import PaperLib.Combinatorics.EdgeColoring.Detachment
public import Papers.arxiv_2606_28634.Defs

/-!
# Looped Complete-Graph Colorings, Equitable External Symmetry, and Symmetric Sudoku Non-Existence

Graph-coloring reformulations on the looped complete graph $\mathbb{K}_n$ and concluding
symmetry/Sudoku results from *The Andersen-Hoffman Theorem for Equitable Rectangles*
(`arXiv:2606.28634v1`). We establish the bijection between symmetric `n × n` matrices and
edge-colorings of $\mathbb{K}_n$, identify color-subgraph degrees and looped weights with row and
total symbol counts, prove the equivalences between symmetric Latin squares and $1$-factorizations
of $\mathbb{K}_n$ and between symmetric equitable $\boldsymbol{\rho}$-Latin squares and
almost-regular $k$-edge-colorings of $\mathbb{K}_n$ (with partial colorings, extensions, and
loop-tail counts), formalize equitably externally symmetric arrays, and prove non-existence of
symmetric classical Sudoku squares of side $m^2$ for $m \ge 2$.

## Main declarations

All declarations in this file live in `namespace Papers.arxiv_2606_28634`:

- `completeLoopedFin`, `symmMatrixEquivSym2Coloring`,
  `colorSubgraph_completeLoopedFin_degree_eq_rowSymbolCount`,
  `colorSubgraph_completeLoopedFin_weight_eq_symbolCount`,
  `colorSubgraph_completeLoopedFin_loopOneMult`,
  `colorSubgraph_completeLoopedFin_sum_tail_loopOneMult_eq_diagTailCount`.
- `IsOneFactorizationCompleteLooped`, `symmLatinSquareEquivOneFactorization`.
- `IsAlmostRegularColoringCompleteLooped`, `symmEquitableSquareEquivAlmostRegularColoring`,
  `IsPartialColoringCompleteLooped`, `ColoringExtendsCompleteLooped`, `HasLoopTailCounts`,
  `isPartialColoringCompleteLooped_iff_isEquitableRhoLatinRect`,
  `coloringExtendsCompleteLooped_iff_extendsTopLeft`,
  `hasLoopTailCounts_iff_hasDiagonalTail`, `exists_almostRegularColoring_extends_iff`.
- `IsEquitablyExternallySymmetric`,
  `IsExternallySymmetric.isEquitablyExternallySymmetric`,
  `exists_isEquitablyExternallySymmetric_not_isExternallySymmetric`,
  `isEquitableSudokuSquare_const_iff`, `not_exists_isSymm_isEquitableSudokuSquare_const`,
  `not_exists_isSymm_classicalSudoku_nine`.

## Source correspondence

`arXiv_The_Andersen_Hoffman_Theorem_for_Equitable_Rectangles.tex`
(`arXiv:2606.28634v1`):
- Sections 1--3 (lines 64, 144, 193, 204, 250--254): `completeLoopedFin`,
  `symmMatrixEquivSym2Coloring`, `IsOneFactorizationCompleteLooped`,
  `symmLatinSquareEquivOneFactorization`, `IsAlmostRegularColoringCompleteLooped`,
  `symmEquitableSquareEquivAlmostRegularColoring`, `IsPartialColoringCompleteLooped`,
  `ColoringExtendsCompleteLooped`, `HasLoopTailCounts`, `exists_almostRegularColoring_extends_iff`.
- Section 5 (`\eqref{equitablysymdef}`, lines 611--626): `IsEquitablyExternallySymmetric`,
  `IsExternallySymmetric.isEquitablyExternallySymmetric`,
  `exists_isEquitablyExternallySymmetric_not_isExternallySymmetric`,
  `isEquitableSudokuSquare_const_iff`, `not_exists_isSymm_isEquitableSudokuSquare_const`,
  `not_exists_isSymm_classicalSudoku_nine`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_28634

open Matrix

/-! ### 1. Symmetric Matrices and Edge-Colorings of $\mathbb{K}_n$ -/

section CompleteLoopedBridge

/-- The complete looped graph $\mathbb{K}_n$ on `Fin n`, in which every pair of distinct vertices is
joined by a single link and every vertex carries a single $1$-loop. -/
noncomputable def completeLoopedFin (n : ℕ) : LoopedMultigraph (Fin n) (Sym2 (Fin n)) :=
  LoopedMultigraph.completeLooped (Finset.univ : Finset (Fin n))
/-- Definitional unfolding of `completeLoopedFin`. -/
lemma completeLoopedFin_def (n : ℕ) :
    completeLoopedFin n = LoopedMultigraph.completeLooped (Finset.univ : Finset (Fin n)) := rfl
/-- The active vertex set of `completeLoopedFin n` is `Finset.univ`. -/
@[simp, grind =] lemma completeLoopedFin_verts (n : ℕ) :
    (completeLoopedFin n).verts = Finset.univ := rfl
/-- The active edge set of `completeLoopedFin n` is `(Finset.univ : Finset (Fin n)).sym2`. -/
@[simp, grind =] lemma completeLoopedFin_edges (n : ℕ) :
    (completeLoopedFin n).edges = (Finset.univ : Finset (Fin n)).sym2 := rfl

/-- Every vertex of $\mathbb{K}_n$ has degree `n`. -/
@[simp] theorem completeLoopedFin_degree {n : ℕ} (i : Fin n) :
    (completeLoopedFin n).degree i = n := by
  rw [completeLoopedFin_def, LoopedMultigraph.completeLooped_degree (Finset.mem_univ i),
    Finset.card_fin]

/-- Every vertex of $\mathbb{K}_n$ has $1$-loop multiplicity `1`. -/
@[simp] theorem completeLoopedFin_loopOneMult {n : ℕ} (i : Fin n) :
    (completeLoopedFin n).loopOneMult i = 1 :=
  LoopedMultigraph.completeLooped_loopOneMult (Finset.mem_univ i)

/-- Every vertex of $\mathbb{K}_n$ has $2$-loop multiplicity `0`. -/
@[simp] theorem completeLoopedFin_loopTwoMult (n : ℕ) (i : Fin n) :
    (completeLoopedFin n).loopTwoMult i = 0 :=
  LoopedMultigraph.completeLooped_loopTwoMult Finset.univ i

private noncomputable def sym2EndptsAux {V : Type*} (S : Finset V) (z : Sym2 V) : Multiset V := by
  classical exact if z ∈ S.sym2 then z.toFinset.val else 0

private lemma sym2_toFinset_val_congr {V : Type*} (d₁ d₂ : DecidableEq V) (z : Sym2 V) :
    (@Sym2.toFinset V d₁ z).val = (@Sym2.toFinset V d₂ z).val :=
  congrArg Finset.val (Finset.ext fun x ↦ by
    rw [@Sym2.mem_toFinset V d₁, @Sym2.mem_toFinset V d₂])

private lemma mem_completeLoopedFin_edges {n : ℕ} (z : Sym2 (Fin n)) :
    z ∈ (completeLoopedFin n).edges := by
  rw [completeLoopedFin_edges]; induction z with | h i j => simp

private lemma completeLoopedFin_endpts {n : ℕ} (z : Sym2 (Fin n)) :
    (completeLoopedFin n).endpts z = z.toFinset.val := by
  have hz : z ∈ (Finset.univ : Finset (Fin n)).sym2 := by induction z with | h i j => simp
  have hdef : (completeLoopedFin n).endpts z = sym2EndptsAux Finset.univ z := rfl
  unfold sym2EndptsAux at hdef
  split_ifs at hdef
  exact hdef.trans (sym2_toFinset_val_congr _ _ z)

/-- Canonical bijection between symmetric `n × n` matrices over `α` and `α`-edge-colorings of
$\mathbb{K}_n$ (`Sym2 (Fin n) → α`). -/
def symmMatrixEquivSym2Coloring (n : ℕ) (α : Type*) :
    {N : Matrix (Fin n) (Fin n) α // N.IsSymm} ≃ (Sym2 (Fin n) → α) where
  toFun N := Sym2.lift ⟨fun i j ↦ N.1 i j, fun i j ↦ N.2.apply j i⟩
  invFun c := ⟨of fun i j ↦ c s(i, j), IsSymm.ext fun i j ↦ by simp [Sym2.eq_swap]⟩
  left_inv _ := Subtype.ext (Matrix.ext fun _ _ ↦ rfl)
  right_inv c := by funext z; induction z with | h i j => rfl
/-- Evaluating `symmMatrixEquivSym2Coloring n α N` on `s(i, j)` returns `N.1 i j`. -/
@[simp, grind =] lemma symmMatrixEquivSym2Coloring_apply {n : ℕ} {α : Type*}
    (N : {N : Matrix (Fin n) (Fin n) α // N.IsSymm}) (i j : Fin n) :
    symmMatrixEquivSym2Coloring n α N s(i, j) = N.1 i j := rfl
/-- The underlying matrix of `(symmMatrixEquivSym2Coloring n α).symm c` is
`Matrix.of fun i j ↦ c s(i, j)`. -/
@[simp, grind =] lemma symmMatrixEquivSym2Coloring_symm_apply {n : ℕ} {α : Type*}
    (c : Sym2 (Fin n) → α) :
    ((symmMatrixEquivSym2Coloring n α).symm c).1 = of fun i j ↦ c s(i, j) := rfl

/-- Under `N = Matrix.of fun i j ↦ c s(i, j)`, the color-`ℓ` degree of vertex `i` in $\mathbb{K}_n$
equals `rowSymbolCount N i ℓ`. -/
theorem colorSubgraph_completeLoopedFin_degree_eq_rowSymbolCount {n : ℕ} {α : Type*}
    (c : Sym2 (Fin n) → α) (i : Fin n) (ℓ : α) :
    ((completeLoopedFin n).colorSubgraph c ℓ).degree i =
      (rowSymbolCount (of fun u v ↦ c s(u, v))) i ℓ := by
  classical
  rw [LoopedMultigraph.colorSubgraph_degree_eq, rowSymbolCount_def]
  have hcount : ∀ z : Sym2 (Fin n),
      ((completeLoopedFin n).endpts z).count i = if i ∈ z then 1 else 0 := fun z ↦ by
    rw [completeLoopedFin_endpts, Multiset.count_eq_of_nodup z.toFinset.nodup]; simp
  simp_rw [hcount]
  rw [← Finset.card_filter, Finset.filter_filter]
  refine Finset.card_bij (fun z hz ↦ Sym2.Mem.other' (Finset.mem_filter.mp hz).2.2) ?_ ?_ ?_
  · intro z hz
    obtain ⟨_, hc, hiz⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [of_apply, Sym2.other_spec' hiz]; exact hc⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    rw [← Sym2.other_spec' (Finset.mem_filter.mp hz₁).2.2,
      ← Sym2.other_spec' (Finset.mem_filter.mp hz₂).2.2, heq]
  · intro j hj
    have hcj : c s(i, j) = ℓ := by simpa using (Finset.mem_filter.mp hj).2
    have his : i ∈ s(i, j) := Sym2.mem_mk_left i j
    refine ⟨s(i, j), Finset.mem_filter.mpr ⟨mem_completeLoopedFin_edges _, hcj, his⟩, ?_⟩
    rcases Sym2.eq_iff.mp (Sym2.other_spec' his) with ⟨_, h⟩ | ⟨h₁, h₂⟩
    · exact h
    · exact h₂.trans h₁

/-- Under `N = Matrix.of fun i j ↦ c s(i, j)`, the looped edge weight `|E^1| + 2 |E^2|` of color
subgraph $\mathbb{K}_n(\ell)$ equals `symbolCount N ℓ`. -/
theorem colorSubgraph_completeLoopedFin_weight_eq_symbolCount {n : ℕ} {α : Type*}
    (c : Sym2 (Fin n) → α) (ℓ : α) :
    ((completeLoopedFin n).colorSubgraph c ℓ).oneLoops.card +
        2 * ((completeLoopedFin n).colorSubgraph c ℓ).twoEdges.card =
      (symbolCount (of fun u v ↦ c s(u, v))) ℓ := by
  have hhand :=
    ((completeLoopedFin n).colorSubgraph c ℓ).sum_degree_eq_card_oneLoops_add_two_mul_card_twoEdges
  rw [← hhand, LoopedMultigraph.colorSubgraph_verts, completeLoopedFin_verts]
  simp_rw [colorSubgraph_completeLoopedFin_degree_eq_rowSymbolCount]
  exact (sum_rowSymbolCount_eq_symbolCount (of fun u v ↦ c s(u, v))) ℓ

/-- In color subgraph $\mathbb{K}_n(\ell)$, vertex `i` has $1$-loop multiplicity `1` if
`c s(i, i) = ℓ`, and `0` otherwise. -/
theorem colorSubgraph_completeLoopedFin_loopOneMult {n : ℕ} {α : Type*} [DecidableEq α]
    (c : Sym2 (Fin n) → α) (i : Fin n) (ℓ : α) :
    ((completeLoopedFin n).colorSubgraph c ℓ).loopOneMult i = if c s(i, i) = ℓ then 1 else 0 := by
  rw [LoopedMultigraph.loopOneMult_eq_card_filter, LoopedMultigraph.colorSubgraph_edges]
  have hsingleton : ∀ z : Sym2 (Fin n), z.toFinset.val = {i} ↔ z = s(i, i) := fun z ↦ by
    induction z with
    | h x y =>
      rw [Sym2.toFinset_mk_eq]; refine ⟨fun hval ↦ ?_, fun h ↦ ?_⟩
      · have hfin : ({x, y} : Finset (Fin n)) = {i} := Finset.val_inj.mp hval
        have hx : x = i := Finset.mem_singleton.mp (hfin ▸ Finset.mem_insert_self x {y})
        have hy : y = i := Finset.mem_singleton.mp
          (hfin ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        rw [hx, hy]
      · rcases (by simpa [Sym2.eq_iff] using h : x = i ∧ y = i) with ⟨rfl, rfl⟩; simp
  by_cases hc : c s(i, i) = ℓ
  · have hfilt : (((completeLoopedFin n).edges.filter fun z ↦ c z = ℓ).filter fun z ↦
        ((completeLoopedFin n).colorSubgraph c ℓ).endpts z = {i}) = {s(i, i)} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨⟨_, hcz⟩, hend⟩ ↦ ?_, ?_⟩
      · rw [LoopedMultigraph.colorSubgraph_endpts_of_eq hcz, completeLoopedFin_endpts] at hend
        exact (hsingleton z).mp hend
      · rintro rfl; refine ⟨⟨mem_completeLoopedFin_edges _, hc⟩, ?_⟩
        rw [LoopedMultigraph.colorSubgraph_endpts_of_eq hc, completeLoopedFin_endpts]
        exact (hsingleton s(i, i)).mpr rfl
    rw [hfilt, Finset.card_singleton]; simp only [hc, ↓reduceIte]
  · have hempty : (((completeLoopedFin n).edges.filter fun z ↦ c z = ℓ).filter fun z ↦
        ((completeLoopedFin n).colorSubgraph c ℓ).endpts z = {i}) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro z hz hend
      have hcz := (Finset.mem_filter.mp hz).2
      rw [LoopedMultigraph.colorSubgraph_endpts_of_eq hcz, completeLoopedFin_endpts] at hend
      exact hc ((hsingleton z).mp hend ▸ hcz)
    rw [hempty, Finset.card_empty]; simp only [hc, ↓reduceIte]

/-- Summing color-`ℓ` $1$-loop multiplicities over the tail vertices `{i : Fin n | r ≤ i.1}` of
$\mathbb{K}_n$ equals `(of fun u v ↦ c s(u, v)).diagTailCount r ℓ`. -/
theorem colorSubgraph_completeLoopedFin_sum_tail_loopOneMult_eq_diagTailCount
    (r : ℕ) {n : ℕ} {α : Type*} (c : Sym2 (Fin n) → α) (ℓ : α) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1),
        ((completeLoopedFin n).colorSubgraph c ℓ).loopOneMult i =
      (diagTailCount r (of fun u v ↦ c s(u, v))) ℓ := by
  classical
  simp_rw [colorSubgraph_completeLoopedFin_loopOneMult, diagTailCount_def, of_apply]
  rw [← Finset.card_filter, Finset.filter_filter]; congr 1

end CompleteLoopedBridge

/-! ### 2. Symmetric Latin Squares and $1$-Factorizations of $\mathbb{K}_n$ -/

section OneFactorization

/-- An edge-coloring `c : Sym2 (Fin n) → Fin n` of $\mathbb{K}_n$ is a $1$-factorization when every
color subgraph `(completeLoopedFin n).colorSubgraph c ℓ` is spanning $1$-regular. -/
def IsOneFactorizationCompleteLooped (n : ℕ) (c : Sym2 (Fin n) → Fin n) : Prop :=
  ∀ (ℓ i : Fin n), ((completeLoopedFin n).colorSubgraph c ℓ).degree i = 1
/-- Definitional unfolding of `IsOneFactorizationCompleteLooped`. -/
lemma isOneFactorizationCompleteLooped_def (n : ℕ) (c : Sym2 (Fin n) → Fin n) :
    IsOneFactorizationCompleteLooped n c ↔
      ∀ (ℓ i : Fin n), ((completeLoopedFin n).colorSubgraph c ℓ).degree i = 1 := Iff.rfl
/-- Characterization of `IsOneFactorizationCompleteLooped`. -/
@[simp, grind =] lemma isOneFactorizationCompleteLooped_iff (n : ℕ) (c : Sym2 (Fin n) → Fin n) :
    IsOneFactorizationCompleteLooped n c ↔
      ∀ (ℓ i : Fin n), ((completeLoopedFin n).colorSubgraph c ℓ).degree i = 1 := Iff.rfl

private lemma isLatinSquare_iff_rowSymbolCount_eq_one {n : ℕ}
    {N : Matrix (Fin n) (Fin n) (Fin n)} (hSymm : N.IsSymm) :
    IsLatinSquare N ↔ ∀ (ℓ i : Fin n), (rowSymbolCount N) i ℓ = 1 := by
  rw [isLatinSquare_iff (L := N)]
  have hcol_eq : ∀ j : Fin n, (fun i ↦ N i j) = N j := fun j ↦ funext fun i ↦ hSymm.apply j i
  simp_rw [hcol_eq, and_self, Function.bijective_iff_existsUnique, rowSymbolCount_def,
    Finset.card_eq_one]
  refine ⟨fun h ℓ i ↦ ?_, fun h i ℓ ↦ ?_⟩
  · obtain ⟨j, hj, huniq⟩ := h i ℓ
    refine ⟨j, Finset.ext fun j' ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniq j', fun h' ↦ h' ▸ hj⟩
  · obtain ⟨j, hj⟩ := h ℓ i
    have hmem : ∀ j', N i j' = ℓ ↔ j' = j := fun j' ↦ by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using
        Finset.ext_iff.mp hj j'
    exact ⟨j, (hmem j).mpr rfl, fun j' hj' ↦ (hmem j').mp hj'⟩

/-- Explicit equivalence between `n × n` symmetric Latin squares over `Fin n` and
$1$-factorizations of $\mathbb{K}_n$, valid for every `n : ℕ`. -/
def symmLatinSquareEquivOneFactorization (n : ℕ) :
    {N : Matrix (Fin n) (Fin n) (Fin n) // N.IsSymm ∧ IsLatinSquare N} ≃
      {c : Sym2 (Fin n) → Fin n // IsOneFactorizationCompleteLooped n c} where
  toFun N :=
    ⟨symmMatrixEquivSym2Coloring n (Fin n) ⟨N.1, N.2.1⟩, by
      rw [isOneFactorizationCompleteLooped_iff]; intro ℓ i
      have hN : (of fun u v ↦ symmMatrixEquivSym2Coloring n (Fin n) ⟨N.1, N.2.1⟩ s(u, v)) = N.1 :=
        Matrix.ext fun _ _ ↦ rfl
      rw [colorSubgraph_completeLoopedFin_degree_eq_rowSymbolCount, hN]
      exact (isLatinSquare_iff_rowSymbolCount_eq_one N.2.1).mp N.2.2 ℓ i⟩
  invFun c :=
    ⟨((symmMatrixEquivSym2Coloring n (Fin n)).symm c.1).1,
      ((symmMatrixEquivSym2Coloring n (Fin n)).symm c.1).2, by
      rw [isLatinSquare_iff_rowSymbolCount_eq_one
        ((symmMatrixEquivSym2Coloring n (Fin n)).symm c.1).2]; intro ℓ i
      rw [symmMatrixEquivSym2Coloring_symm_apply,
        ← colorSubgraph_completeLoopedFin_degree_eq_rowSymbolCount]; exact c.2 ℓ i⟩
  left_inv _ := Subtype.ext (Matrix.ext fun _ _ ↦ rfl)
  right_inv c := Subtype.ext ((symmMatrixEquivSym2Coloring n (Fin n)).right_inv c.1)
/-- Evaluating `symmLatinSquareEquivOneFactorization n N` on `s(i, j)` returns `N.1 i j`. -/
@[simp, grind =] lemma symmLatinSquareEquivOneFactorization_apply {n : ℕ}
    (N : {N : Matrix (Fin n) (Fin n) (Fin n) // N.IsSymm ∧ IsLatinSquare N}) (i j : Fin n) :
    (symmLatinSquareEquivOneFactorization n N).1 s(i, j) = N.1 i j := rfl
/-- The underlying matrix of `(symmLatinSquareEquivOneFactorization n).symm c` is
`Matrix.of fun i j ↦ c.1 s(i, j)`. -/
@[simp, grind =] lemma symmLatinSquareEquivOneFactorization_symm_apply {n : ℕ}
    (c : {c : Sym2 (Fin n) → Fin n // IsOneFactorizationCompleteLooped n c}) :
    ((symmLatinSquareEquivOneFactorization n).symm c).1 = of fun i j ↦ c.1 s(i, j) := rfl

end OneFactorization

/-! ### 3. Equitable $\boldsymbol{\rho}$-Latin Squares and Almost-Regular Colorings of
$\mathbb{K}_n$ -/

section AlmostRegularColoring

/-- A `k`-edge-coloring `c : Sym2 (Fin n) → Fin k` of $\mathbb{K}_n$ is almost regular with budget
`ρ : Fin k → ℕ` when each color subgraph $\mathbb{K}_n(\ell)$ has looped edge weight
`|E^1| + 2 |E^2| = ρ ℓ` and every vertex `i` has color-`ℓ` degree nearly equal to
`(ρ ℓ : ℚ) / n`. -/
def IsAlmostRegularColoringCompleteLooped (n : ℕ) {k : ℕ} (ρ : Fin k → ℕ)
    (c : Sym2 (Fin n) → Fin k) : Prop :=
  (∀ ℓ : Fin k,
    ((completeLoopedFin n).colorSubgraph c ℓ).oneLoops.card +
      2 * ((completeLoopedFin n).colorSubgraph c ℓ).twoEdges.card = ρ ℓ) ∧
  ∀ (i : Fin n) (ℓ : Fin k),
    FloorRing.ApproxEq ((((completeLoopedFin n).colorSubgraph c ℓ).degree i : ℤ) : ℚ)
      ((ρ ℓ : ℚ) / (n : ℚ))
/-- Definitional unfolding of `IsAlmostRegularColoringCompleteLooped`. -/
lemma isAlmostRegularColoringCompleteLooped_def (n : ℕ) {k : ℕ} (ρ : Fin k → ℕ)
    (c : Sym2 (Fin n) → Fin k) :
    IsAlmostRegularColoringCompleteLooped n ρ c ↔
      (∀ ℓ : Fin k, ((completeLoopedFin n).colorSubgraph c ℓ).oneLoops.card +
          2 * ((completeLoopedFin n).colorSubgraph c ℓ).twoEdges.card = ρ ℓ) ∧
      ∀ (i : Fin n) (ℓ : Fin k),
        FloorRing.ApproxEq ((((completeLoopedFin n).colorSubgraph c ℓ).degree i : ℤ) : ℚ)
          ((ρ ℓ : ℚ) / (n : ℚ)) := Iff.rfl
/-- Characterization of `IsAlmostRegularColoringCompleteLooped`. -/
@[simp, grind =] lemma isAlmostRegularColoringCompleteLooped_iff (n : ℕ) {k : ℕ} (ρ : Fin k → ℕ)
    (c : Sym2 (Fin n) → Fin k) :
    IsAlmostRegularColoringCompleteLooped n ρ c ↔
      (∀ ℓ : Fin k, ((completeLoopedFin n).colorSubgraph c ℓ).oneLoops.card +
          2 * ((completeLoopedFin n).colorSubgraph c ℓ).twoEdges.card = ρ ℓ) ∧
      ∀ (i : Fin n) (ℓ : Fin k),
        FloorRing.ApproxEq ((((completeLoopedFin n).colorSubgraph c ℓ).degree i : ℤ) : ℚ)
          ((ρ ℓ : ℚ) / (n : ℚ)) := Iff.rfl

/-- Explicit equivalence between `n × n` symmetric equitable `ρ`-Latin squares over `Fin k` and
almost-regular `k`-edge-colorings of $\mathbb{K}_n$ with budget `ρ`. -/
def symmEquitableSquareEquivAlmostRegularColoring {n k : ℕ} (ρ : Fin k → ℕ) :
    {N : Matrix (Fin n) (Fin n) (Fin k) // N.IsSymm ∧ (IsEquitableRhoLatinSquare ρ N)} ≃
      {c : Sym2 (Fin n) → Fin k // IsAlmostRegularColoringCompleteLooped n ρ c} where
  toFun N :=
    ⟨symmMatrixEquivSym2Coloring n (Fin k) ⟨N.1, N.2.1⟩, by
      rw [isAlmostRegularColoringCompleteLooped_iff]
      have hN : (of fun u v ↦ symmMatrixEquivSym2Coloring n (Fin k) ⟨N.1, N.2.1⟩ s(u, v)) = N.1 :=
        Matrix.ext fun _ _ ↦ rfl
      obtain ⟨htot, hrow, _⟩ := (isEquitableRhoLatinSquare_iff ρ N.1).mp N.2.2
      refine ⟨fun ℓ ↦ ?_, fun i ℓ ↦ ?_⟩
      · rw [colorSubgraph_completeLoopedFin_weight_eq_symbolCount, hN]; exact htot ℓ
      · rw [colorSubgraph_completeLoopedFin_degree_eq_rowSymbolCount, hN,
          FloorRing.intCast_approxEq_iff]; exact hrow i ℓ⟩
  invFun c :=
    ⟨((symmMatrixEquivSym2Coloring n (Fin k)).symm c.1).1,
      ((symmMatrixEquivSym2Coloring n (Fin k)).symm c.1).2, by
      rw [isEquitableRhoLatinSquare_iff, symmMatrixEquivSym2Coloring_symm_apply]
      obtain ⟨hw, hdeg⟩ := (isAlmostRegularColoringCompleteLooped_iff n ρ c.1).mp c.2
      have hsymm : (of fun i j : Fin n ↦ c.1 s(i, j)).IsSymm :=
        ((symmMatrixEquivSym2Coloring n (Fin k)).symm c.1).2
      have hext := (isExternallySymmetric_iff _).mp (IsSymm.isExternallySymmetric hsymm)
      have hrow : ∀ (i : Fin n) (ℓ : Fin k),
          ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ ≤ ((rowSymbolCount (of fun u v ↦ c.1 s(u, v))) i ℓ : ℤ) ∧
            ((rowSymbolCount (of fun u v ↦ c.1 s(u, v))) i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ := by
        intro i ℓ
        rw [← colorSubgraph_completeLoopedFin_degree_eq_rowSymbolCount,
          ← FloorRing.intCast_approxEq_iff]; exact hdeg i ℓ
      exact ⟨fun ℓ ↦ by rw [← colorSubgraph_completeLoopedFin_weight_eq_symbolCount]; exact hw ℓ,
        hrow, fun j ℓ ↦ by rw [← hext j ℓ]; exact hrow j ℓ⟩⟩
  left_inv _ := Subtype.ext (Matrix.ext fun _ _ ↦ rfl)
  right_inv c := Subtype.ext ((symmMatrixEquivSym2Coloring n (Fin k)).right_inv c.1)
/-- Evaluating `symmEquitableSquareEquivAlmostRegularColoring ρ N` at `s(i, j)` gives `N.1 i j`. -/
@[simp, grind =] lemma symmEquitableSquareEquivAlmostRegularColoring_apply {n k : ℕ}
    (ρ : Fin k → ℕ)
    (N : {N : Matrix (Fin n) (Fin n) (Fin k) // N.IsSymm ∧ (IsEquitableRhoLatinSquare ρ N)})
    (i j : Fin n) :
    (symmEquitableSquareEquivAlmostRegularColoring ρ N).1 s(i, j) = N.1 i j := rfl
/-- The underlying matrix of `(symmEquitableSquareEquivAlmostRegularColoring ρ).symm c` is
`Matrix.of fun i j ↦ c.1 s(i, j)`. -/
@[simp, grind =] lemma symmEquitableSquareEquivAlmostRegularColoring_symm_apply {n k : ℕ}
    (ρ : Fin k → ℕ)
    (c : {c : Sym2 (Fin n) → Fin k // IsAlmostRegularColoringCompleteLooped n ρ c}) :
    ((symmEquitableSquareEquivAlmostRegularColoring ρ).symm c).1 = of fun i j ↦ c.1 s(i, j) := rfl

/-- A `k`-edge-coloring `c₀ : Sym2 (Fin r) → Fin k` of $\mathbb{K}_r$ is a partial coloring for
target order `n` and budget `ρ` when each color subgraph $\mathbb{K}_r(\ell)$ has looped edge weight
at most `ρ ℓ` and vertex degree at most `⌈(ρ ℓ : ℚ) / n⌉` at every vertex of $\mathbb{K}_r$. -/
def IsPartialColoringCompleteLooped (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (c₀ : Sym2 (Fin r) → Fin k) : Prop :=
  (∀ ℓ : Fin k,
    ((completeLoopedFin r).colorSubgraph c₀ ℓ).oneLoops.card +
      2 * ((completeLoopedFin r).colorSubgraph c₀ ℓ).twoEdges.card ≤ ρ ℓ) ∧
  ∀ (i : Fin r) (ℓ : Fin k),
    (((completeLoopedFin r).colorSubgraph c₀ ℓ).degree i : ℤ) ≤ ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉
/-- Definitional unfolding of `IsPartialColoringCompleteLooped`. -/
lemma isPartialColoringCompleteLooped_def (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (c₀ : Sym2 (Fin r) → Fin k) :
    IsPartialColoringCompleteLooped n ρ c₀ ↔
      (∀ ℓ : Fin k, ((completeLoopedFin r).colorSubgraph c₀ ℓ).oneLoops.card +
          2 * ((completeLoopedFin r).colorSubgraph c₀ ℓ).twoEdges.card ≤ ρ ℓ) ∧
      ∀ (i : Fin r) (ℓ : Fin k),
        (((completeLoopedFin r).colorSubgraph c₀ ℓ).degree i : ℤ) ≤ ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ := Iff.rfl
/-- Characterization of `IsPartialColoringCompleteLooped`. -/
@[simp, grind =] lemma isPartialColoringCompleteLooped_iff (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (c₀ : Sym2 (Fin r) → Fin k) :
    IsPartialColoringCompleteLooped n ρ c₀ ↔
      (∀ ℓ : Fin k, ((completeLoopedFin r).colorSubgraph c₀ ℓ).oneLoops.card +
          2 * ((completeLoopedFin r).colorSubgraph c₀ ℓ).twoEdges.card ≤ ρ ℓ) ∧
      ∀ (i : Fin r) (ℓ : Fin k),
        (((completeLoopedFin r).colorSubgraph c₀ ℓ).degree i : ℤ) ≤ ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ := Iff.rfl

/-- An edge-coloring `c : Sym2 (Fin n) → α` of $\mathbb{K}_n$ extends `c₀ : Sym2 (Fin r) → α` on
$\mathbb{K}_r$ (`r ≤ n`) when `c` agrees with `c₀` along `Sym2.map (Fin.castLE hr)`. -/
def ColoringExtendsCompleteLooped {r n : ℕ} (hr : r ≤ n) {α : Type*}
    (c₀ : Sym2 (Fin r) → α) (c : Sym2 (Fin n) → α) : Prop :=
  ∀ z : Sym2 (Fin r), c (Sym2.map (Fin.castLE hr) z) = c₀ z
/-- Definitional unfolding of `ColoringExtendsCompleteLooped`. -/
lemma coloringExtendsCompleteLooped_def {r n : ℕ} (hr : r ≤ n) {α : Type*}
    (c₀ : Sym2 (Fin r) → α) (c : Sym2 (Fin n) → α) :
    ColoringExtendsCompleteLooped hr c₀ c ↔
      ∀ z : Sym2 (Fin r), c (Sym2.map (Fin.castLE hr) z) = c₀ z := Iff.rfl
/-- Characterization of `ColoringExtendsCompleteLooped`. -/
@[simp, grind =] lemma coloringExtendsCompleteLooped_iff {r n : ℕ} (hr : r ≤ n) {α : Type*}
    (c₀ : Sym2 (Fin r) → α) (c : Sym2 (Fin n) → α) :
    ColoringExtendsCompleteLooped hr c₀ c ↔
      ∀ z : Sym2 (Fin r), c (Sym2.map (Fin.castLE hr) z) = c₀ z := Iff.rfl

/-- An edge-coloring `c : Sym2 (Fin n) → Fin k` of $\mathbb{K}_n$ realizes loop-tail counts `d`
outside the first `r` vertices when each color `ℓ` appears on at least `d ℓ` of the tail $1$-loops
(`r ≤ i.1`). -/
def HasLoopTailCounts (r : ℕ) {n k : ℕ} (d : Fin k → ℕ) (c : Sym2 (Fin n) → Fin k) : Prop :=
  ∀ ℓ : Fin k,
    d ℓ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1),
      ((completeLoopedFin n).colorSubgraph c ℓ).loopOneMult i
/-- Definitional unfolding of `HasLoopTailCounts`. -/
lemma hasLoopTailCounts_def (r : ℕ) {n k : ℕ} (d : Fin k → ℕ) (c : Sym2 (Fin n) → Fin k) :
    HasLoopTailCounts r d c ↔
      ∀ ℓ : Fin k, d ℓ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1),
        ((completeLoopedFin n).colorSubgraph c ℓ).loopOneMult i := Iff.rfl
/-- Characterization of `HasLoopTailCounts`. -/
@[simp, grind =] lemma hasLoopTailCounts_iff (r : ℕ) {n k : ℕ} (d : Fin k → ℕ)
    (c : Sym2 (Fin n) → Fin k) :
    HasLoopTailCounts r d c ↔
      ∀ ℓ : Fin k, d ℓ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1),
        ((completeLoopedFin n).colorSubgraph c ℓ).loopOneMult i := Iff.rfl

/-- `IsPartialColoringCompleteLooped n ρ c₀` holds if and only if the corresponding symmetric
`r × r` matrix `((symmMatrixEquivSym2Coloring r (Fin k)).symm c₀).1` is an equitable `ρ`-Latin
rectangle of order `n`. -/
theorem isPartialColoringCompleteLooped_iff_isEquitableRhoLatinRect (n : ℕ) {r k : ℕ}
    (ρ : Fin k → ℕ) (c₀ : Sym2 (Fin r) → Fin k) :
    IsPartialColoringCompleteLooped n ρ c₀ ↔
      IsEquitableRhoLatinRect n ρ ((symmMatrixEquivSym2Coloring r (Fin k)).symm c₀).1 := by
  have hsymm := ((symmMatrixEquivSym2Coloring r (Fin k)).symm c₀).2
  have hext := (isExternallySymmetric_iff _).mp (IsSymm.isExternallySymmetric hsymm)
  rw [isPartialColoringCompleteLooped_iff, isEquitableRhoLatinRect_iff,
    symmMatrixEquivSym2Coloring_symm_apply]
  simp_rw [colorSubgraph_completeLoopedFin_weight_eq_symbolCount,
    colorSubgraph_completeLoopedFin_degree_eq_rowSymbolCount]
  refine ⟨fun ⟨hw, hdeg⟩ ↦ ⟨hw, hdeg, fun j ℓ ↦ ?_⟩, fun ⟨hw, hdeg, _⟩ ↦ ⟨hw, hdeg⟩⟩
  rw [symmMatrixEquivSym2Coloring_symm_apply] at hext; rw [← hext j ℓ]; exact hdeg j ℓ

/-- Forward bridge from symmetric `r × r` matrices to `IsPartialColoringCompleteLooped`. -/
theorem isPartialColoringCompleteLooped_symmMatrixEquivSym2Coloring_iff (n : ℕ) {r k : ℕ}
    (ρ : Fin k → ℕ) (M : {M : Matrix (Fin r) (Fin r) (Fin k) // M.IsSymm}) :
    IsPartialColoringCompleteLooped n ρ (symmMatrixEquivSym2Coloring r (Fin k) M) ↔
      (IsEquitableRhoLatinRect n ρ M.1) := by
  rw [isPartialColoringCompleteLooped_iff_isEquitableRhoLatinRect,
    (symmMatrixEquivSym2Coloring r (Fin k)).symm_apply_apply]

/-- `ColoringExtendsCompleteLooped hr c₀ c` holds if and only if the symmetric matrix of `c`
extends the symmetric matrix of `c₀` in the top-left `r × r` corner. -/
theorem coloringExtendsCompleteLooped_iff_extendsTopLeft {r n : ℕ} (hr : r ≤ n) {α : Type*}
    (c₀ : Sym2 (Fin r) → α) (c : Sym2 (Fin n) → α) :
    ColoringExtendsCompleteLooped hr c₀ c ↔
      ExtendsTopLeft hr ((symmMatrixEquivSym2Coloring r α).symm c₀).1
        ((symmMatrixEquivSym2Coloring n α).symm c).1 := by
  rw [coloringExtendsCompleteLooped_iff, extendsTopLeft_iff,
    symmMatrixEquivSym2Coloring_symm_apply, symmMatrixEquivSym2Coloring_symm_apply]
  exact ⟨fun h i j ↦ by simpa using h s(i, j),
    fun h z ↦ by induction z with | h i j => simpa using h i j⟩

/-- Forward bridge from symmetric matrices to `ColoringExtendsCompleteLooped`. -/
theorem coloringExtendsCompleteLooped_symmMatrixEquivSym2Coloring_iff {r n : ℕ} (hr : r ≤ n)
    {α : Type*} (M : {M : Matrix (Fin r) (Fin r) α // M.IsSymm})
    (N : {N : Matrix (Fin n) (Fin n) α // N.IsSymm}) :
    ColoringExtendsCompleteLooped hr (symmMatrixEquivSym2Coloring r α M)
        (symmMatrixEquivSym2Coloring n α N) ↔
      ExtendsTopLeft hr M.1 N.1 := by
  rw [coloringExtendsCompleteLooped_iff_extendsTopLeft,
    (symmMatrixEquivSym2Coloring r α).symm_apply_apply,
    (symmMatrixEquivSym2Coloring n α).symm_apply_apply]

/-- `HasLoopTailCounts r d c` holds if and only if the symmetric matrix of `c` satisfies
`HasDiagonalTail r d`. -/
theorem hasLoopTailCounts_iff_hasDiagonalTail (r : ℕ) {n k : ℕ} (d : Fin k → ℕ)
    (c : Sym2 (Fin n) → Fin k) :
    HasLoopTailCounts r d c ↔
      HasDiagonalTail r d ((symmMatrixEquivSym2Coloring n (Fin k)).symm c).1 := by
  rw [hasLoopTailCounts_iff, hasDiagonalTail_iff, symmMatrixEquivSym2Coloring_symm_apply]
  simp_rw [colorSubgraph_completeLoopedFin_sum_tail_loopOneMult_eq_diagTailCount]

/-- Forward bridge from symmetric matrices to `HasLoopTailCounts`. -/
theorem hasLoopTailCounts_symmMatrixEquivSym2Coloring_iff (r : ℕ) {n k : ℕ} (d : Fin k → ℕ)
    (N : {N : Matrix (Fin n) (Fin n) (Fin k) // N.IsSymm}) :
    HasLoopTailCounts r d (symmMatrixEquivSym2Coloring n (Fin k) N) ↔ (HasDiagonalTail r d N.1) :=
      by
  rw [hasLoopTailCounts_iff_hasDiagonalTail,
    (symmMatrixEquivSym2Coloring n (Fin k)).symm_apply_apply]

/-- Extending an edge-coloring `c₀` of $\mathbb{K}_r$ (`r ≤ n`) to an almost-regular edge-coloring
of $\mathbb{K}_n$ with budget `ρ` and loop-tail counts `d` is equivalent to extending the
corresponding symmetric `r × r` matrix to a symmetric `n × n` equitable `ρ`-Latin square with
prescribed diagonal tail `d`. -/
theorem exists_almostRegularColoring_extends_iff {r n k : ℕ} (hr : r ≤ n) (ρ d : Fin k → ℕ)
    (c₀ : Sym2 (Fin r) → Fin k) :
    (∃ c : Sym2 (Fin n) → Fin k,
      ColoringExtendsCompleteLooped hr c₀ c ∧
        IsAlmostRegularColoringCompleteLooped n ρ c ∧ HasLoopTailCounts r d c) ↔
    ∃ N : Matrix (Fin n) (Fin n) (Fin k),
      N.IsSymm ∧ ExtendsTopLeft hr ((symmMatrixEquivSym2Coloring r (Fin k)).symm c₀).1 N ∧
        (IsEquitableRhoLatinSquare ρ N) ∧ (HasDiagonalTail r d N) := by
  constructor
  · rintro ⟨c, hext, hreg, htail⟩
    let Nc := (symmEquitableSquareEquivAlmostRegularColoring ρ).symm ⟨c, hreg⟩
    have hNc : Nc.1 = ((symmMatrixEquivSym2Coloring n (Fin k)).symm c).1 := rfl
    exact ⟨Nc.1, Nc.2.1, hNc ▸ (coloringExtendsCompleteLooped_iff_extendsTopLeft hr c₀ c).mp hext,
      Nc.2.2, hNc ▸ (hasLoopTailCounts_iff_hasDiagonalTail r d c).mp htail⟩
  · rintro ⟨N, hSymm, hext, hEq, htail⟩
    let cN := symmEquitableSquareEquivAlmostRegularColoring ρ ⟨N, hSymm, hEq⟩
    have hcN : cN.1 = symmMatrixEquivSym2Coloring n (Fin k) ⟨N, hSymm⟩ := rfl
    refine ⟨cN.1, ?_, cN.2,
      hcN ▸ (hasLoopTailCounts_symmMatrixEquivSym2Coloring_iff r d ⟨N, hSymm⟩).mpr htail⟩
    have hc₀ : c₀ = symmMatrixEquivSym2Coloring r (Fin k)
        ((symmMatrixEquivSym2Coloring r (Fin k)).symm c₀) :=
      ((symmMatrixEquivSym2Coloring r (Fin k)).apply_symm_apply c₀).symm
    rw [hcN, hc₀]
    exact (coloringExtendsCompleteLooped_symmMatrixEquivSym2Coloring_iff hr
      ((symmMatrixEquivSym2Coloring r (Fin k)).symm c₀) ⟨N, hSymm⟩).mpr hext

end AlmostRegularColoring

/-! ### 4. Equitably Externally Symmetric Arrays and Symmetric Sudoku Non-Existence -/

section EquitableExternalSymmetryAndSudoku

/-- An `r × r` array `M` is *equitably externally symmetric* when, for every index `i : Fin r` and
every symbol `ℓ`, the counts of `ℓ` in row `i` and in column `i` differ by at most `1`. -/
def IsEquitablyExternallySymmetric {r : ℕ} {α : Type*} (M : Matrix (Fin r) (Fin r) α) : Prop :=
  ∀ (i : Fin r) (ℓ : α), |((rowSymbolCount M) i ℓ : ℤ) - ((colSymbolCount M) i ℓ : ℤ)| ≤ 1
/-- Definitional unfolding of `IsEquitablyExternallySymmetric`. -/
lemma isEquitablyExternallySymmetric_def {r : ℕ} {α : Type*} (M : Matrix (Fin r) (Fin r) α) :
    (IsEquitablyExternallySymmetric M) ↔
      ∀ (i : Fin r) (ℓ : α), |((rowSymbolCount M) i ℓ : ℤ) - ((colSymbolCount M) i ℓ : ℤ)| ≤ 1 :=
  Iff.rfl
/-- Characterization of `IsEquitablyExternallySymmetric`. -/
@[simp, grind =] lemma isEquitablyExternallySymmetric_iff {r : ℕ} {α : Type*}
    (M : Matrix (Fin r) (Fin r) α) :
    (IsEquitablyExternallySymmetric M) ↔
      ∀ (i : Fin r) (ℓ : α), |((rowSymbolCount M) i ℓ : ℤ) - ((colSymbolCount M) i ℓ : ℤ)| ≤ 1 :=
  Iff.rfl

/-- Every externally symmetric square array is equitably externally symmetric. -/
theorem IsExternallySymmetric.isEquitablyExternallySymmetric {r : ℕ} {α : Type*}
    {M : Matrix (Fin r) (Fin r) α} (hM : (IsExternallySymmetric M)) :
    (IsEquitablyExternallySymmetric M) := by
  rw [isEquitablyExternallySymmetric_iff]; intro i ℓ
  rw [(isExternallySymmetric_iff M).mp hM i ℓ, sub_self, abs_zero]; exact zero_le_one

/-- Equitable external symmetry is strictly weaker than external symmetry: on `Fin 2`, the `2 × 2`
array with `(0, 1)`-entry `1` and all other entries `0` is equitably externally symmetric, yet not
externally symmetric. -/
theorem exists_isEquitablyExternallySymmetric_not_isExternallySymmetric :
    ∃ M : Matrix (Fin 2) (Fin 2) (Fin 2),
      (IsEquitablyExternallySymmetric M) ∧ ¬ (IsExternallySymmetric M) := by
  let M : Matrix (Fin 2) (Fin 2) (Fin 2) := of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  refine ⟨M, ?_, ?_⟩
  · rw [isEquitablyExternallySymmetric_iff]; intro i ℓ
    rw [rowSymbolCount_def, colSymbolCount_def]; fin_cases i <;> fin_cases ℓ <;> decide
  · rw [isExternallySymmetric_iff]; intro h
    have h00 := h 0 0; rw [rowSymbolCount_def, colSymbolCount_def] at h00; revert h00; decide

/-- For `1 ≤ m`, an `(m ^ 2) × (m ^ 2)` matrix `N` over `Fin (m ^ 2)` is an equitable
`(m ^ 2, ..., m ^ 2)`-Sudoku square if and only if `N` is a Latin square in which every `m × m`
sub-square contains each symbol exactly once. -/
theorem isEquitableSudokuSquare_const_iff {m : ℕ} (hm : 1 ≤ m)
    (N : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2))) :
    (IsEquitableSudokuSquare m (fun _ : Fin (m ^ 2) ↦ m ^ 2) N) ↔
      IsLatinSquare N ∧
        ∀ (bi bj : Fin m) (ℓ : Fin (m ^ 2)), (sudokuSubsquareCount m N) bi bj ℓ = 1 := by
  have hm2 : 1 ≤ m ^ 2 := by nlinarith
  have hdiv : ((m ^ 2 : ℕ) : ℚ) / ((m ^ 2 : ℕ) : ℚ) = 1 :=
    div_self (by exact_mod_cast (show m ^ 2 ≠ 0 by omega))
  have hfl : ⌊((m ^ 2 : ℕ) : ℚ) / ((m ^ 2 : ℕ) : ℚ)⌋ = 1 := by rw [hdiv, Int.floor_one]
  have hcl : ⌈((m ^ 2 : ℕ) : ℚ) / ((m ^ 2 : ℕ) : ℚ)⌉ = 1 := by rw [hdiv, Int.ceil_one]
  rw [isEquitableSudokuSquare_iff, isEquitableRhoLatinSquare_const_iff_isLatinSquare hm2]
  refine and_congr_right' (forall_congr' fun bi ↦ forall_congr' fun bj ↦ forall_congr' fun ℓ ↦ ?_)
  rw [hfl, hcl]; omega

/-- For every `m ≥ 2`, there is no symmetric `(m ^ 2) × (m ^ 2)` equitable
`(m ^ 2, ..., m ^ 2)`-Sudoku square over `Fin (m ^ 2)`: symmetry forces cells `(0, 1)` and `(1, 0)`
inside the top-left `m × m` sub-square to carry the same symbol. -/
theorem not_exists_isSymm_isEquitableSudokuSquare_const {m : ℕ} (hm : 2 ≤ m) :
    ¬ ∃ N : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2)),
      N.IsSymm ∧ (IsEquitableSudokuSquare m (fun _ ↦ m ^ 2) N) := by
  rintro ⟨N, hSymm, hSud⟩
  obtain ⟨_, hsub⟩ := (isEquitableSudokuSquare_const_iff (by omega) N).mp hSud
  let b0 : Fin m := ⟨0, by omega⟩
  let p01 : Fin m × Fin m := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let p10 : Fin m × Fin m := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let i0 : Fin (m ^ 2) := ⟨0, by nlinarith⟩
  let i1 : Fin (m ^ 2) := ⟨1, by nlinarith⟩
  let ℓ₀ : Fin (m ^ 2) := N i0 i1
  let subFilter : Finset (Fin m × Fin m) := Finset.univ.filter fun p : Fin m × Fin m ↦
    N ⟨b0.1 * m + p.1.1, by nlinarith [b0.2, p.1.2]⟩
      ⟨b0.1 * m + p.2.1, by nlinarith [b0.2, p.2.2]⟩ = ℓ₀
  have hcnt1 : subFilter.card = 1 := by rw [← sudokuSubsquareCount_def]; exact hsub b0 b0 ℓ₀
  have hp01 : p01 ∈ subFilter := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    congr 1 <;> exact Fin.ext (by simp [b0, p01, i0, i1])
  have hp10 : p10 ∈ subFilter := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    have hidx : N ⟨b0.1 * m + p10.1.1, by nlinarith [b0.2, p10.1.2]⟩
        ⟨b0.1 * m + p10.2.1, by nlinarith [b0.2, p10.2.2]⟩ = N i1 i0 := by
      congr 1 <;> exact Fin.ext (by simp [b0, p10, i0, i1])
    exact hidx.trans (hSymm.apply i0 i1)
  have hp_ne : p01 ≠ p10 := fun h ↦ by
    have hfst := congrArg (fun p : Fin m × Fin m ↦ p.1.1) h; dsimp [p01, p10] at hfst; omega
  have hgt : 1 < subFilter.card := Finset.one_lt_card_iff.mpr ⟨p01, p10, hp01, hp10, hp_ne⟩
  omega

/-- Classical `9 × 9` specialization (`m = 3`): there is no symmetric `9 × 9` Sudoku square (a
symmetric Latin square on `Fin (3 ^ 2)` in which every `3 × 3` sub-square contains each symbol
once). -/
theorem not_exists_isSymm_classicalSudoku_nine :
    ¬ ∃ N : Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Fin (3 ^ 2)),
      N.IsSymm ∧ IsLatinSquare N ∧
        ∀ (bi bj : Fin 3) (ℓ : Fin (3 ^ 2)), (sudokuSubsquareCount 3 N) bi bj ℓ = 1 := by
  rintro ⟨N, hSymm, hLS, hsub⟩
  exact not_exists_isSymm_isEquitableSudokuSquare_const (m := 3) (by omega)
    ⟨N, hSymm, (isEquitableSudokuSquare_const_iff (by omega) N).mpr ⟨hLS, hsub⟩⟩

end EquitableExternalSymmetryAndSudoku

end Papers.arxiv_2606_28634
