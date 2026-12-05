module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Agnijo Banerjee and Lawrence Hollom,
"Uniformly balanced $H$-factors in multicoloured complete graphs", arXiv:2601.18789 (v1),
https://arxiv.org/abs/2601.18789. Original paper copyright (c) 2026 Agnijo Banerjee and
Lawrence Hollom, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.HFactor
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Papers.arxiv_2601_18789.SwapSpace

/-!
# Edge Weights, Vertex Swaps, and Contradictory Swap Criterion (`arXiv:2601.18789v1`)

This module formalizes the clique-factor weight functional, the vertex-swap operation
$F_{u \leftrightarrow v}$, the contradictory swap criterion, and the swap color-count encoding from
Section 3 (, , and
) of Agnijo Banerjee and Lawrence Hollom,
*Uniformly balanced $H$-factors in multicoloured complete graphs* (`arXiv:2601.18789v1`). All
theorems are proved under standard Lean axioms.

## Main declarations

- `edgeColorOrZero`, `factorSumVec`, `norm_factorSumVec_le_card_edgeFinset`,
  `norm_factorSumVec_le_ncard_edgeSet`: zero-extended edge colors and color-sum norm bounds.
- `colorWeight`, `edgeWeight`, `edgeFinsetWeight`, `edgeSetWeight`, `factorWeight`,
  `factorWeight_eq_norm_sq`, `exists_min_factorWeight_isHFactor`: subgraph weights
  $w_F(F) = \|w\|^2$ and existence of minimum-weight $H$-factors.
- `swapFactor`, `isHFactor_swapFactor`, `IsContradictorySwap`,
  `not_isContradictorySwap_of_min_factorWeight`, `removedSwapEdges`, `addedSwapEdges`,
  `card_removedSwapEdges_eq`, `card_addedSwapEdges_eq`, `factorWeight_sub_swapFactorWeight_eq`,
  `isContradictorySwap_of_weight_diff_gt`: vertex swaps and the $8(r - 1)^2$ criterion.
- `edgeCountVec`, `swapDiffOfVertices`, `swapDiffOfVertices_mem_swapDiffSet`,
  `swapWeightDiff_eq_inner_swapVec`, `isContradictorySwap_of_isIncreasingSwap`,
  `isContradictorySwap_of_isDecreasingSwap_neg`: encoding swaps in $Y$ and $X$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.18789v1`):
- Lines 305–322: `factorSumVec`, `colorWeight`, `edgeWeight`, `factorWeight_eq_norm_sq`,
  `exists_min_factorWeight_isHFactor`.
-  (lines 334–340): `swapFactor`, `isHFactor_swapFactor`, `IsContradictorySwap`.
-  (lines 345–373): `card_removedSwapEdges_eq`,
  `card_addedSwapEdges_eq`, `factorWeight_sub_swapFactorWeight_eq`,
  `isContradictorySwap_of_weight_diff_gt`.
- Lines 382–415: `edgeCountVec`, `swapDiffOfVertices`, `swapWeightDiff_eq_inner_swapVec`,
  `isContradictorySwap_of_isIncreasingSwap`, `isContradictorySwap_of_isDecreasingSwap_neg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_18789

open SimpleGraph
open scoped InnerProductSpace

section Weights

/-- Extend an edge coloring `c : TopEdgeLabeling V E` on `⊤` to `Sym2 V` by `0` on diagonals. -/
noncomputable def edgeColorOrZero {V E : Type*} [Zero E] (c : TopEdgeLabeling V E)
    (e : Sym2 V) : E := by
  classical exact if h : e ∈ (⊤ : SimpleGraph V).edgeSet then c ⟨e, h⟩ else 0

/-- Definitional expansion of `edgeColorOrZero`. -/
theorem edgeColorOrZero_def {V E : Type*} [Zero E] (c : TopEdgeLabeling V E) (e : Sym2 V) :
    edgeColorOrZero c e = by
      classical exact if h : e ∈ (⊤ : SimpleGraph V).edgeSet then c ⟨e, h⟩ else 0 := by rfl

/-- Evaluating `edgeColorOrZero` on a non-diagonal pair `e ∈ (⊤ : SimpleGraph V).edgeSet`. -/
theorem edgeColorOrZero_of_mem {V E : Type*} [Zero E] (c : TopEdgeLabeling V E) {e : Sym2 V}
    (he : e ∈ (⊤ : SimpleGraph V).edgeSet) : edgeColorOrZero c e = c ⟨e, he⟩ := by
  classical rw [edgeColorOrZero_def]; split_ifs; rfl

/-- Evaluating `edgeColorOrZero` on a diagonal pair `s(v, v)` yields `0`. -/
@[simp]
theorem edgeColorOrZero_diag {V E : Type*} [Zero E] (c : TopEdgeLabeling V E) (v : V) :
    edgeColorOrZero c s(v, v) = 0 := by
  classical have : s(v, v) ∉ (⊤ : SimpleGraph V).edgeSet := by simp
  rw [edgeColorOrZero_def]; split_ifs; rfl

/-- Evaluating `edgeColorOrZero` on an edge `e ∈ F.edgeSet` of any simple graph `F`. -/
theorem edgeColorOrZero_of_mem_edgeSet {V E : Type*} [Zero E] (c : TopEdgeLabeling V E)
    {F : SimpleGraph V} {e : Sym2 V} (he : e ∈ F.edgeSet) :
    edgeColorOrZero c e = c ⟨e, edgeSet_mono (le_top : F ≤ ⊤) he⟩ :=
  edgeColorOrZero_of_mem c (edgeSet_mono (le_top : F ≤ ⊤) he)

/-- Evaluating `edgeColorOrZero c s(u, v)` for distinct vertices `u ≠ v`. -/
theorem edgeColorOrZero_mk {V E : Type*} [Zero E] (c : TopEdgeLabeling V E) {u v : V}
    (huv : u ≠ v) : edgeColorOrZero c s(u, v) = c.get u v huv := by
  rw [edgeColorOrZero_of_mem c (by simp [huv]), EdgeLabeling.get_eq]

/-- If every edge color has norm at most `1`, then `‖edgeColorOrZero c e‖ ≤ 1` for all `e`. -/
theorem norm_edgeColorOrZero_le {V E : Type*} [SeminormedAddCommGroup E]
    (c : TopEdgeLabeling V E) (hc : ∀ e, ‖c e‖ ≤ 1) (e : Sym2 V) : ‖edgeColorOrZero c e‖ ≤ 1 := by
  by_cases he : e ∈ (⊤ : SimpleGraph V).edgeSet
  · rw [edgeColorOrZero_of_mem c he]; exact hc _
  · classical rw [edgeColorOrZero_def]; split_ifs; simp

private lemma norm_sum_edgeColorOrZero_le_card {V E : Type*} [SeminormedAddCommGroup E]
    (c : TopEdgeLabeling V E) (hc : ∀ e, ‖c e‖ ≤ 1) (A : Finset (Sym2 V)) :
    ‖∑ e ∈ A, edgeColorOrZero c e‖ ≤ (A.card : ℝ) :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum fun e _ ↦ norm_edgeColorOrZero_le c hc e).trans_eq
    (by simp))

/-- Summing `edgeColorOrZero c` over `F.edgeFinset` gives the color vector sum of `F`. -/
noncomputable def factorSumVec {V E : Type*} [Fintype V] [AddCommMonoid E]
    (c : TopEdgeLabeling V E) (F : SimpleGraph V) : E := by
  classical exact ∑ e ∈ F.edgeFinset, edgeColorOrZero c e

/-- Definitional expansion of `factorSumVec`. -/
theorem factorSumVec_def {V E : Type*} [Fintype V] [AddCommMonoid E]
    (c : TopEdgeLabeling V E) (F : SimpleGraph V) :
    factorSumVec c F = by classical exact ∑ e ∈ F.edgeFinset, edgeColorOrZero c e := by rfl

/-- `factorSumVec c F` equals the sum over `F.edgeFinset` using an ambient `Fintype F.edgeSet`. -/
theorem factorSumVec_eq_sum {V E : Type*} [Fintype V] [AddCommMonoid E]
    (c : TopEdgeLabeling V E) (F : SimpleGraph V) [Fintype F.edgeSet] :
    factorSumVec c F = ∑ e ∈ F.edgeFinset, edgeColorOrZero c e := by
  classical rw [factorSumVec_def]; exact Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl

/-- Bound `‖factorSumVec c F‖ ≤ F.edgeFinset.card` when all edge colors have norm at most `1`. -/
theorem norm_factorSumVec_le_card_edgeFinset {V E : Type*} [Fintype V] [SeminormedAddCommGroup E]
    (c : TopEdgeLabeling V E) (hc : ∀ e, ‖c e‖ ≤ 1) (F : SimpleGraph V) [Fintype F.edgeSet] :
    ‖factorSumVec c F‖ ≤ (F.edgeFinset.card : ℝ) := by
  rw [factorSumVec_eq_sum]; exact norm_sum_edgeColorOrZero_le_card c hc F.edgeFinset

/-- Bound `‖factorSumVec c F‖ ≤ F.edgeSet.ncard` when all edge colors have norm at most `1`. -/
theorem norm_factorSumVec_le_ncard_edgeSet {V E : Type*} [Fintype V] [SeminormedAddCommGroup E]
    (c : TopEdgeLabeling V E) (hc : ∀ e, ‖c e‖ ≤ 1) (F : SimpleGraph V) :
    ‖factorSumVec c F‖ ≤ (F.edgeSet.ncard : ℝ) := by
  classical
  rw [← coe_edgeFinset (G := F), Set.ncard_coe_finset]
  exact norm_factorSumVec_le_card_edgeFinset c hc F

variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weight of a color vector `s : E` with respect to `F`: $w_F(s) = \langle s, w \rangle$. -/
noncomputable def colorWeight (c : TopEdgeLabeling V E) (F : SimpleGraph V) (s : E) : ℝ :=
  ⟪s, factorSumVec c F⟫_ℝ

/-- Definitional expansion of `colorWeight`. -/
theorem colorWeight_def (c : TopEdgeLabeling V E) (F : SimpleGraph V) (s : E) :
    colorWeight c F s = ⟪s, factorSumVec c F⟫_ℝ := by rfl

/-- Weight of a vertex pair `e : Sym2 V` with respect to `F`: $w_F(e) = w_F(c(e))$. -/
noncomputable def edgeWeight (c : TopEdgeLabeling V E) (F : SimpleGraph V) (e : Sym2 V) : ℝ :=
  colorWeight c F (edgeColorOrZero c e)

/-- Definitional expansion of `edgeWeight`. -/
theorem edgeWeight_def (c : TopEdgeLabeling V E) (F : SimpleGraph V) (e : Sym2 V) :
    edgeWeight c F e = colorWeight c F (edgeColorOrZero c e) := by rfl

/-- Weight of a finite set of edges `A : Finset (Sym2 V)`: $w_F(A) = \sum_{e \in A} w_F(e)$. -/
noncomputable def edgeFinsetWeight (c : TopEdgeLabeling V E) (F : SimpleGraph V)
    (A : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ A, edgeWeight c F e

/-- Definitional expansion of `edgeFinsetWeight`. -/
theorem edgeFinsetWeight_def (c : TopEdgeLabeling V E) (F : SimpleGraph V) (A : Finset (Sym2 V)) :
    edgeFinsetWeight c F A = ∑ e ∈ A, edgeWeight c F e := by rfl

/-- Weight of a `Set (Sym2 V)` with respect to a subgraph on finite vertices. -/
noncomputable def edgeSetWeight (c : TopEdgeLabeling V E) (F : SimpleGraph V)
    (A : Set (Sym2 V)) : ℝ := by
  classical exact edgeFinsetWeight c F (Set.toFinite A).toFinset

/-- Definitional expansion of `edgeSetWeight`. -/
theorem edgeSetWeight_def (c : TopEdgeLabeling V E) (F : SimpleGraph V) (A : Set (Sym2 V)) :
    edgeSetWeight c F A = by classical exact edgeFinsetWeight c F (Set.toFinite A).toFinset := by
  rfl

/-- Total weight $w_F(F) = \sum_{e \in E(F)} w_F(e)$ of a subgraph $F$. -/
noncomputable def factorWeight (c : TopEdgeLabeling V E) (F : SimpleGraph V) : ℝ := by
  classical exact edgeFinsetWeight c F F.edgeFinset

/-- Definitional expansion of `factorWeight`. -/
theorem factorWeight_def (c : TopEdgeLabeling V E) (F : SimpleGraph V) :
    factorWeight c F = by classical exact edgeFinsetWeight c F F.edgeFinset := by rfl

/-- `edgeSetWeight` matches `edgeFinsetWeight` on any `Finset (Sym2 V)`. -/
theorem edgeSetWeight_coe (c : TopEdgeLabeling V E) (F : SimpleGraph V) (A : Finset (Sym2 V)) :
    edgeSetWeight c F (A : Set (Sym2 V)) = edgeFinsetWeight c F A := by
  classical rw [edgeSetWeight_def]; congr 1; ext e; simp

/-- Key identity: $w_F(F) = \|\sum_{e \in E(F)} c(e)\|^2 = \|w\|^2$. -/
theorem factorWeight_eq_norm_sq (c : TopEdgeLabeling V E) (F : SimpleGraph V) :
    factorWeight c F = ‖factorSumVec c F‖ ^ 2 := by
  classical
  rw [factorWeight_def, edgeFinsetWeight_def]
  simp only [edgeWeight_def, colorWeight_def]
  rw [← sum_inner, factorSumVec_eq_sum c F, real_inner_self_eq_norm_sq]

/-- `edgeFinsetWeight` equals `⟪∑ e ∈ A, edgeColorOrZero c e, factorSumVec c F⟫_ℝ`. -/
theorem edgeFinsetWeight_eq_inner (c : TopEdgeLabeling V E) (F : SimpleGraph V)
    (A : Finset (Sym2 V)) :
    edgeFinsetWeight c F A = ⟪∑ e ∈ A, edgeColorOrZero c e, factorSumVec c F⟫_ℝ := by
  rw [edgeFinsetWeight_def]; simp_rw [edgeWeight_def, colorWeight_def]; rw [← sum_inner]

/-- Whenever the complete graph on a finite vertex type `V` admits an `H`-factor, there exists an
`H`-factor `F` minimizing `factorWeight c F`. -/
theorem exists_min_factorWeight_isHFactor {W : Type*}
    (c : TopEdgeLabeling V E) {H : SimpleGraph W} (hH : (⊤ : SimpleGraph V).HasHFactor H) :
    ∃ F : SimpleGraph V, (⊤ : SimpleGraph V).IsSpanningHFactor F H ∧
      ∀ F' : SimpleGraph V, (⊤ : SimpleGraph V).IsSpanningHFactor F' H →
        factorWeight c F ≤ factorWeight c F' := by
  classical
  let A : Finset (SimpleGraph V) :=
    Finset.univ.filter fun F : SimpleGraph V ↦ (⊤ : SimpleGraph V).IsSpanningHFactor F H
  obtain ⟨F₀, hF₀⟩ := hasHFactor_iff.mp hH
  obtain ⟨F, hFA, hmin⟩ :=
    Finset.exists_min_image A (factorWeight c) ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₀⟩⟩
  exact ⟨F, (Finset.mem_filter.mp hFA).2,
    fun F' hF' ↦ hmin F' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF'⟩)⟩

end Weights

/-- Inner product with an arbitrary vector `v` summed over `A : Finset (Sym2 V)`. -/
theorem sum_inner_edgeFinset {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : TopEdgeLabeling V E) (A : Finset (Sym2 V)) (v : E) :
    ∑ e ∈ A, ⟪edgeColorOrZero c e, v⟫_ℝ = ⟪∑ e ∈ A, edgeColorOrZero c e, v⟫_ℝ :=
  (sum_inner A (fun e ↦ edgeColorOrZero c e) v).symm

section SwapOperation

variable {V : Type*} [DecidableEq V]

/-- The vertex-swap subgraph $F_{u \leftrightarrow v} = F.\mathrm{map}\,(\mathrm{Equiv.swap}\,u\,v)$
obtained by exchanging vertices $u$ and $v$ in $F$. -/
def swapFactor (F : SimpleGraph V) (u v : V) : SimpleGraph V :=
  F.map (Equiv.swap u v).toEmbedding

/-- Definitional expansion of `swapFactor`. -/
theorem swapFactor_def (F : SimpleGraph V) (u v : V) :
    swapFactor F u v = F.map (Equiv.swap u v).toEmbedding := by rfl

/-- Symmetry `swapFactor F u v = swapFactor F v u`. -/
theorem swapFactor_symm (F : SimpleGraph V) (u v : V) : swapFactor F u v = swapFactor F v u := by
  simp [swapFactor_def, Equiv.swap_comm]

/-- Swapping a vertex with itself leaves `F` unchanged. -/
@[simp]
theorem swapFactor_self (F : SimpleGraph V) (u : V) : swapFactor F u u = F := by
  ext x y; simp [swapFactor_def]

/-- Adjacency characterization for `swapFactor F u v`. -/
@[simp]
theorem swapFactor_adj (F : SimpleGraph V) (u v x y : V) :
    (swapFactor F u v).Adj x y ↔ F.Adj (Equiv.swap u v x) (Equiv.swap u v y) := by
  rw [swapFactor_def, map_adj]
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩; simpa [Equiv.swap_apply_self] using hab
  · exact fun hxy ↦ ⟨Equiv.swap u v x, Equiv.swap u v y, hxy, Equiv.swap_apply_self u v x,
      Equiv.swap_apply_self u v y⟩

/-- Edge-set characterization for `swapFactor F u v`. -/
theorem mem_swapFactor_edgeSet_iff (F : SimpleGraph V) (u v : V) (e : Sym2 V) :
    e ∈ (swapFactor F u v).edgeSet ↔ Sym2.map (Equiv.swap u v) e ∈ F.edgeSet := by
  induction e using Sym2.ind with | _ x y; simp [swapFactor_adj]

/-- Edge-finset characterization for `swapFactor F u v`. -/
theorem mem_swapFactor_edgeFinset_iff (F : SimpleGraph V) (u v : V)
    [Fintype F.edgeSet] [Fintype (swapFactor F u v).edgeSet] (e : Sym2 V) :
    e ∈ (swapFactor F u v).edgeFinset ↔ Sym2.map (Equiv.swap u v) e ∈ F.edgeFinset := by
  simp [mem_edgeFinset, mem_swapFactor_edgeSet_iff]

/-- Swapping two vertices preserves any $H$-factor of the complete graph `⊤`. -/
theorem isHFactor_swapFactor {W : Type*} {F : SimpleGraph V} {H : SimpleGraph W}
    (hF : (⊤ : SimpleGraph V).IsSpanningHFactor F H) (u v : V) :
    (⊤ : SimpleGraph V).IsSpanningHFactor (swapFactor F u v) H := by
  rw [swapFactor_def]; exact hF.map_swap u v

section Contradictory

variable [Fintype V] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A pair `(u, v)` defines a **contradictory swap** of `F` with respect to coloring `c` if
$w_{F_{u \leftrightarrow v}}(F_{u \leftrightarrow v}) < w_F(F)$. -/
noncomputable def IsContradictorySwap (c : TopEdgeLabeling V E) (F : SimpleGraph V) (u v : V) :
    Prop :=
  factorWeight c (swapFactor F u v) < factorWeight c F

/-- Definitional expansion of `IsContradictorySwap`. -/
theorem isContradictorySwap_def (c : TopEdgeLabeling V E) (F : SimpleGraph V) (u v : V) :
    IsContradictorySwap c F u v = (factorWeight c (swapFactor F u v) < factorWeight c F) := by rfl

/-- Logical characterization of `IsContradictorySwap`. -/
@[simp, grind =]
theorem isContradictorySwap_iff (c : TopEdgeLabeling V E) (F : SimpleGraph V) (u v : V) :
    IsContradictorySwap c F u v ↔ factorWeight c (swapFactor F u v) < factorWeight c F := by rfl

/-- Contradictory swap condition in terms of Euclidean norms:
`‖factorSumVec c (swapFactor F u v)‖ < ‖factorSumVec c F‖`. -/
theorem isContradictorySwap_iff_norm_lt (c : TopEdgeLabeling V E) (F : SimpleGraph V) (u v : V) :
    IsContradictorySwap c F u v ↔
      ‖factorSumVec c (swapFactor F u v)‖ < ‖factorSumVec c F‖ := by
  rw [isContradictorySwap_iff, factorWeight_eq_norm_sq, factorWeight_eq_norm_sq]
  exact sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)

/-- An `H`-factor minimizing `factorWeight c` admits no contradictory swaps. -/
theorem not_isContradictorySwap_of_min_factorWeight {W : Type*}
    (c : TopEdgeLabeling V E) {F : SimpleGraph V} {H : SimpleGraph W}
    (hF : (⊤ : SimpleGraph V).IsSpanningHFactor F H)
    (hmin : ∀ F' : SimpleGraph V, (⊤ : SimpleGraph V).IsSpanningHFactor F' H →
      factorWeight c F ≤ factorWeight c F')
    (u v : V) : ¬ IsContradictorySwap c F u v := by
  rw [isContradictorySwap_iff]
  exact not_lt_of_ge (hmin (swapFactor F u v) (isHFactor_swapFactor hF u v))

end Contradictory

end SwapOperation

section ContradictoryCriterion

variable {V : Type*}

private lemma mem_map_swap_or [DecidableEq V] {u v : V} {e : Sym2 V} (h : u ∈ e ∨ v ∈ e) :
    u ∈ Sym2.map (Equiv.swap u v) e ∨ v ∈ Sym2.map (Equiv.swap u v) e := by
  induction e using Sym2.ind with | _ a b
  rw [Sym2.map_mk]
  rcases h with hu | hv <;> { rw [Sym2.mem_iff] at *; rcases ‹_› with rfl | rfl <;> simp }

private lemma map_swap_eq_self_of_not_mem [DecidableEq V] {u v : V} {e : Sym2 V}
    (hu : u ∉ e) (hv : v ∉ e) : Sym2.map (Equiv.swap u v) e = e := by
  induction e using Sym2.ind with | _ a b
  rw [Sym2.mem_iff, not_or] at hu hv
  rw [Sym2.map_mk, Equiv.swap_apply_of_ne_of_ne (Ne.symm hu.1) (Ne.symm hv.1),
    Equiv.swap_apply_of_ne_of_ne (Ne.symm hu.2) (Ne.symm hv.2)]

private lemma not_adj_swap_of_not_reachable [DecidableEq V] {F : SimpleGraph V} {u v b : V}
    (huv : ¬ F.Reachable u v) (hadj : F.Adj u b) :
    ¬ F.Adj (Equiv.swap u v u) (Equiv.swap u v b) := by
  intro hadj'
  have hbv : b ≠ v := fun h ↦ huv (h ▸ hadj.reachable)
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hadj.ne.symm hbv] at hadj'
  exact huv (hadj.reachable.trans hadj'.symm.reachable)

private lemma one_le_of_isHFactor_top_fin {r : ℕ} {F : SimpleGraph V}
    (hF : (⊤ : SimpleGraph V).IsSpanningHFactor F (⊤ : SimpleGraph (Fin r))) (u : V) : 1 ≤ r := by
  obtain ⟨-, S, -, hcov, -⟩ := isSpanningHFactor_iff.mp hF
  obtain ⟨_, -, x, -⟩ := Set.mem_iUnion₂.mp (hcov.symm ▸ Set.mem_univ u)
  exact Nat.succ_le_of_lt x.pos

private lemma card_star_copy_eq [DecidableEq V] {r : ℕ}
    (f : (⊤ : SimpleGraph (Fin r)).Copy (⊤ : SimpleGraph V)) (x : Fin r) :
    ((Finset.univ.erase x).image fun t ↦ s(f x, f t)).card = r - 1 := by
  have hinj : Set.InjOn (fun t ↦ s(f x, f t)) (Finset.univ.erase x : Set (Fin r)) := by
    intro t₁ _ t₂ ht₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact f.injective h2
    · exact absurd (f.injective h1).symm (Finset.mem_erase.mp ht₂).1
  rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_fin]

private lemma mem_star_copy_of_incident [DecidableEq V] {r : ℕ}
    {S : Finset ((⊤ : SimpleGraph (Fin r)).Copy (⊤ : SimpleGraph V))}
    (hpair : (S : Set ((⊤ : SimpleGraph (Fin r)).Copy (⊤ : SimpleGraph V))).Pairwise
      (fun f₁ f₂ ↦ Disjoint (Set.range f₁) (Set.range f₂)))
    {fu f : (⊤ : SimpleGraph (Fin r)).Copy (⊤ : SimpleGraph V)}
    (hfuS : fu ∈ S) (hfS : f ∈ S) {x ta tb : Fin r}
    (hab : f ta ≠ f tb) (hu : fu x ∈ s(f ta, f tb)) :
    s(f ta, f tb) ∈ (Finset.univ.erase x).image fun t ↦ s(fu x, fu t) := by
  have hfx : fu x ∈ Set.range f := by
    rcases Sym2.mem_iff.mp hu with h | h <;> [exact ⟨ta, h.symm⟩; exact ⟨tb, h.symm⟩]
  have hff : fu = f := by
    by_contra hne; exact Set.disjoint_left.mp (hpair hfuS hfS hne) ⟨x, rfl⟩ hfx
  subst hff; rw [Finset.mem_image]
  rcases Sym2.mem_iff.mp hu with h | h
  · have hx : ta = x := fu.injective h.symm; subst hx
    exact ⟨tb, Finset.mem_erase.mpr ⟨fun ht ↦ hab (congrArg fu ht.symm), Finset.mem_univ _⟩, rfl⟩
  · have hx : tb = x := fu.injective h.symm; subst hx
    exact ⟨ta, Finset.mem_erase.mpr ⟨fun ht ↦ hab (congrArg fu ht), Finset.mem_univ _⟩,
      Sym2.eq_swap⟩

section FiniteCriterion

variable [Fintype V] [DecidableEq V]

/-- The finset $E_1$ of edges in $F$ incident to $u$ or $v$. -/
noncomputable def removedSwapEdges (F : SimpleGraph V) (u v : V) : Finset (Sym2 V) := by
  classical exact F.edgeFinset.filter fun e ↦ u ∈ e ∨ v ∈ e

/-- Definitional expansion of `removedSwapEdges`. -/
theorem removedSwapEdges_def (F : SimpleGraph V) (u v : V) :
    removedSwapEdges F u v = by classical exact F.edgeFinset.filter fun e ↦ u ∈ e ∨ v ∈ e := by rfl

/-- The finset $E_2$ of edges in $F_{u \leftrightarrow v}$ incident to $u$ or $v$. -/
noncomputable def addedSwapEdges (F : SimpleGraph V) (u v : V) : Finset (Sym2 V) :=
  removedSwapEdges (swapFactor F u v) u v

/-- Definitional expansion of `addedSwapEdges`. -/
theorem addedSwapEdges_def (F : SimpleGraph V) (u v : V) :
    addedSwapEdges F u v = removedSwapEdges (swapFactor F u v) u v := by rfl

/-- Membership characterization for `removedSwapEdges`. -/
@[simp, grind =]
theorem mem_removedSwapEdges_iff {F : SimpleGraph V} {u v : V} {e : Sym2 V} :
    e ∈ removedSwapEdges F u v ↔ e ∈ F.edgeSet ∧ (u ∈ e ∨ v ∈ e) := by
  classical rw [removedSwapEdges_def, Finset.mem_filter, mem_edgeFinset]

/-- Membership characterization for `addedSwapEdges`. -/
@[simp, grind =]
theorem mem_addedSwapEdges_iff {F : SimpleGraph V} {u v : V} {e : Sym2 V} :
    e ∈ addedSwapEdges F u v ↔ e ∈ (swapFactor F u v).edgeSet ∧ (u ∈ e ∨ v ∈ e) := by
  rw [addedSwapEdges_def, mem_removedSwapEdges_iff]

/-- Symmetry of `removedSwapEdges` in the swapped vertices `u` and `v`. -/
theorem removedSwapEdges_symm (F : SimpleGraph V) (u v : V) :
    removedSwapEdges F v u = removedSwapEdges F u v := by
  ext e; simp only [mem_removedSwapEdges_iff, or_comm]

/-- Symmetry of `addedSwapEdges` in the swapped vertices `u` and `v`. -/
theorem addedSwapEdges_symm (F : SimpleGraph V) (u v : V) :
    addedSwapEdges F v u = addedSwapEdges F u v := by
  ext e; simp only [mem_addedSwapEdges_iff, swapFactor_symm, or_comm]

/-- Symmetrization by `Equiv.swap u v` maps `removedSwapEdges F u v` onto `addedSwapEdges F u v`. -/
theorem addedSwapEdges_eq_image_removedSwapEdges (F : SimpleGraph V) (u v : V) :
    addedSwapEdges F u v = (removedSwapEdges F u v).image (Sym2.map (Equiv.swap u v)) := by
  ext e; rw [mem_addedSwapEdges_iff, Finset.mem_image]
  constructor
  · rintro ⟨he, huv⟩
    refine ⟨Sym2.map (Equiv.swap u v) e,
      mem_removedSwapEdges_iff.mpr ⟨(mem_swapFactor_edgeSet_iff F u v e).mp he,
        mem_map_swap_or huv⟩, ?_⟩
    rw [Sym2.map_map]; simp [Equiv.swap_apply_self]
  · rintro ⟨e₀, he₀, rfl⟩
    rw [mem_removedSwapEdges_iff] at he₀
    refine ⟨?_, mem_map_swap_or he₀.2⟩
    rw [mem_swapFactor_edgeSet_iff, Sym2.map_map]; simpa [Equiv.swap_apply_self] using he₀.1

/-- Edges incident to neither `u` nor `v` agree in `F` and `swapFactor F u v`. -/
theorem sdiff_removedSwapEdges_eq_sdiff_addedSwapEdges (F : SimpleGraph V) (u v : V)
    [Fintype F.edgeSet] [Fintype (swapFactor F u v).edgeSet] :
    F.edgeFinset \ removedSwapEdges F u v =
      (swapFactor F u v).edgeFinset \ addedSwapEdges F u v := by
  ext e
  simp only [Finset.mem_sdiff, mem_edgeFinset, mem_removedSwapEdges_iff, mem_addedSwapEdges_iff,
    not_and, not_or, mem_swapFactor_edgeSet_iff]
  refine ⟨fun ⟨he, h⟩ ↦ ?_, fun ⟨he, h⟩ ↦ ?_⟩
  · obtain ⟨hu, hv⟩ := h he; exact ⟨by rwa [map_swap_eq_self_of_not_mem hu hv], fun _ ↦ ⟨hu, hv⟩⟩
  · obtain ⟨hu, hv⟩ := h he
    exact ⟨by rwa [map_swap_eq_self_of_not_mem hu hv] at he, fun _ ↦ ⟨hu, hv⟩⟩

/-- In any graph `F`, two vertices `u, v` in distinct components satisfy
`Disjoint (removedSwapEdges F u v) (addedSwapEdges F u v)`. -/
theorem disjoint_removedSwapEdges_addedSwapEdges {F : SimpleGraph V} {u v : V}
    (huv : ¬ F.Reachable u v) : Disjoint (removedSwapEdges F u v) (addedSwapEdges F u v) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rw [mem_removedSwapEdges_iff] at he₁; rw [mem_addedSwapEdges_iff] at he₂
  induction e using Sym2.ind with | _ a b
  have hadj : F.Adj a b := he₁.1
  have hadj' : F.Adj (Equiv.swap u v a) (Equiv.swap u v b) := (swapFactor_adj F u v a b).mp he₂.1
  rcases he₁.2 with hu | hv
  · rcases Sym2.mem_iff.mp hu with rfl | rfl
    · exact not_adj_swap_of_not_reachable huv hadj hadj'
    · exact not_adj_swap_of_not_reachable huv hadj.symm hadj'.symm
  · have hvu : ¬ F.Reachable v u := fun h ↦ huv h.symm
    rw [Equiv.swap_comm] at hadj'
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact not_adj_swap_of_not_reachable hvu hadj hadj'
    · exact not_adj_swap_of_not_reachable hvu hadj.symm hadj'.symm

/-- Exact cardinality `#(removedSwapEdges F u v) = 2 * (r - 1)` when `u` and `v` lie in distinct
components of a $K_r$-factor `F` of `⊤`. -/
theorem card_removedSwapEdges_eq {r : ℕ}
    {F : SimpleGraph V} (hF : (⊤ : SimpleGraph V).IsSpanningHFactor F (⊤ : SimpleGraph (Fin r)))
    {u v : V} (huv : ¬ F.Reachable u v) : (removedSwapEdges F u v).card = 2 * (r - 1) := by
  obtain ⟨S, hpair, hcov', hFeq⟩ := hF.exists_finset_copies
  have hcov : ∀ x : V, ∃ f ∈ S, x ∈ Set.range f := fun x ↦ (hcov' x).exists
  obtain ⟨fu, hfuS, x, rfl⟩ := hcov u; obtain ⟨fv, hfvS, y, rfl⟩ := hcov v
  have hufv : fu ≠ fv := fun heq ↦ by
    subst heq
    exact huv ((reachable_iff_of_top_hFactor_witness hpair hcov hFeq).mpr
      ⟨fu, hfuS, ⟨x, rfl⟩, ⟨y, rfl⟩⟩)
  let Su : Finset (Sym2 V) := (Finset.univ.erase x).image fun t ↦ s(fu x, fu t)
  let Sv : Finset (Sym2 V) := (Finset.univ.erase y).image fun t ↦ s(fv y, fv t)
  have hdisj : Disjoint Su Sv := by
    rw [Finset.disjoint_left]; intro e heu hev
    obtain ⟨t₁, -, rfl⟩ := Finset.mem_image.mp heu; obtain ⟨t₂, -, heq⟩ := Finset.mem_image.mp hev
    have hmem : fu x ∈ s(fv y, fv t₂) := heq ▸ Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hmem with h | h
    · exact Set.disjoint_left.mp (hpair hfuS hfvS hufv) ⟨x, rfl⟩ ⟨y, h.symm⟩
    · exact Set.disjoint_left.mp (hpair hfuS hfvS hufv) ⟨x, rfl⟩ ⟨t₂, h.symm⟩
  have hset : removedSwapEdges F (fu x) (fv y) = Su ∪ Sv := by
    ext e; rw [mem_removedSwapEdges_iff, Finset.mem_union]
    constructor
    · induction e using Sym2.ind with | _ a b
      rw [mem_edgeSet, adj_iff_of_top_hFactor_witness hFeq]
      rintro ⟨⟨hab, f, hfS, ⟨ta, rfl⟩, ⟨tb, rfl⟩⟩, hu | hv⟩
      · exact Or.inl (mem_star_copy_of_incident hpair hfuS hfS hab hu)
      · exact Or.inr (mem_star_copy_of_incident hpair hfvS hfS hab hv)
    · rintro (he | he)
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
        rw [mem_edgeSet, adj_iff_of_top_hFactor_witness hFeq]
        exact ⟨⟨fu.injective.ne (Finset.mem_erase.mp ht).1.symm, fu, hfuS, ⟨x, rfl⟩, ⟨t, rfl⟩⟩,
          Or.inl (Sym2.mem_mk_left _ _)⟩
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
        rw [mem_edgeSet, adj_iff_of_top_hFactor_witness hFeq]
        exact ⟨⟨fv.injective.ne (Finset.mem_erase.mp ht).1.symm, fv, hfvS, ⟨y, rfl⟩, ⟨t, rfl⟩⟩,
          Or.inr (Sym2.mem_mk_left _ _)⟩
  rw [hset, Finset.card_union_of_disjoint hdisj, card_star_copy_eq fu x, card_star_copy_eq fv y,
    two_mul]

/-- Exact cardinality `#(addedSwapEdges F u v) = 2 * (r - 1)` when `u` and `v` lie in distinct
components of a $K_r$-factor `F` of `⊤`. -/
theorem card_addedSwapEdges_eq {r : ℕ}
    {F : SimpleGraph V} (hF : (⊤ : SimpleGraph V).IsSpanningHFactor F (⊤ : SimpleGraph (Fin r)))
    {u v : V} (huv : ¬ F.Reachable u v) : (addedSwapEdges F u v).card = 2 * (r - 1) := by
  rw [addedSwapEdges_eq_image_removedSwapEdges, Finset.card_image_of_injective _
    (Sym2.map.injective (Equiv.swap u v).injective)]
  exact card_removedSwapEdges_eq hF huv

/-- Exact quadratic difference identity for `factorWeight`:
`w_F(F) - w_{F'}(F') = 2 * (w_F(E₁) - w_F(E₂)) - ‖∑_{e ∈ E₁} c(e) - ∑_{e ∈ E₂} c(e)‖²`. -/
theorem factorWeight_sub_swapFactorWeight_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : TopEdgeLabeling V E) (F : SimpleGraph V) (u v : V) :
    factorWeight c F - factorWeight c (swapFactor F u v) =
      2 * (edgeFinsetWeight c F (removedSwapEdges F u v) -
        edgeFinsetWeight c F (addedSwapEdges F u v)) -
        ‖∑ e ∈ removedSwapEdges F u v, edgeColorOrZero c e -
          ∑ e ∈ addedSwapEdges F u v, edgeColorOrZero c e‖ ^ 2 := by
  classical
  let E₁ := removedSwapEdges F u v; let E₂ := addedSwapEdges F u v; let E₀ := F.edgeFinset \ E₁
  have hE₀' : E₀ = (swapFactor F u v).edgeFinset \ E₂ :=
    sdiff_removedSwapEdges_eq_sdiff_addedSwapEdges F u v
  have hF_part : F.edgeFinset = E₀ ∪ E₁ :=
    (Finset.sdiff_union_of_subset (Finset.filter_subset _ _)).symm
  have hF'_part : (swapFactor F u v).edgeFinset = E₀ ∪ E₂ :=
    hE₀'.symm ▸ (Finset.sdiff_union_of_subset (Finset.filter_subset _ _)).symm
  let w₀ : E := ∑ e ∈ E₀, edgeColorOrZero c e
  let w₁ : E := ∑ e ∈ E₁, edgeColorOrZero c e
  let w₂ : E := ∑ e ∈ E₂, edgeColorOrZero c e
  have hwF : factorSumVec c F = w₀ + w₁ := by
    rw [factorSumVec_eq_sum, hF_part, Finset.sum_union disjoint_sdiff_self_left]
  have hwF' : factorSumVec c (swapFactor F u v) = w₀ + w₂ := by
    rw [factorSumVec_eq_sum, hF'_part, Finset.sum_union (hE₀' ▸ disjoint_sdiff_self_left)]
  rw [factorWeight_eq_norm_sq, factorWeight_eq_norm_sq, edgeFinsetWeight_eq_inner,
    edgeFinsetWeight_eq_inner, hwF, hwF']
  change ‖w₀ + w₁‖ ^ 2 - ‖w₀ + w₂‖ ^ 2 =
    2 * (⟪w₁, w₀ + w₁⟫_ℝ - ⟪w₂, w₀ + w₁⟫_ℝ) - ‖w₁ - w₂‖ ^ 2
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_comm w₁ w₀, real_inner_comm w₂ w₀, real_inner_comm w₂ w₁]
  ring

/-- Contradictory swap criterion: if `u, v` lie in distinct components of a $K_r$-factor `F` of
`⊤`, all edge colors have norm at most `1`, and $w_F(E_1) - w_F(E_2) > 8(r - 1)^2$, then `u ↔ v`
is a contradictory swap. -/
theorem isContradictorySwap_of_weight_diff_gt {r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : TopEdgeLabeling V E) (hc_norm : ∀ e, ‖c e‖ ≤ 1)
    {F : SimpleGraph V} (hF : (⊤ : SimpleGraph V).IsSpanningHFactor F (⊤ : SimpleGraph (Fin r)))
    {u v : V} (huv : ¬ F.Reachable u v)
    (hgt : 8 * ((r : ℝ) - 1) ^ 2 <
      edgeFinsetWeight c F (removedSwapEdges F u v) -
        edgeFinsetWeight c F (addedSwapEdges F u v)) :
    IsContradictorySwap c F u v := by
  have hr : 1 ≤ r := one_le_of_isHFactor_top_fin hF u
  have hcast : ((2 * (r - 1) : ℕ) : ℝ) = 2 * ((r : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hr, Nat.cast_ofNat, Nat.cast_one]
  have h1 : ‖∑ e ∈ removedSwapEdges F u v, edgeColorOrZero c e‖ ≤ 2 * ((r : ℝ) - 1) :=
    (norm_sum_edgeColorOrZero_le_card c hc_norm _).trans_eq
      (by rw [card_removedSwapEdges_eq hF huv, hcast])
  have h2 : ‖∑ e ∈ addedSwapEdges F u v, edgeColorOrZero c e‖ ≤ 2 * ((r : ℝ) - 1) :=
    (norm_sum_edgeColorOrZero_le_card c hc_norm _).trans_eq
      (by rw [card_addedSwapEdges_eq hF huv, hcast])
  have htri := norm_sub_le (∑ e ∈ removedSwapEdges F u v, edgeColorOrZero c e)
    (∑ e ∈ addedSwapEdges F u v, edgeColorOrZero c e)
  have hnn := norm_nonneg (∑ e ∈ removedSwapEdges F u v, edgeColorOrZero c e -
    ∑ e ∈ addedSwapEdges F u v, edgeColorOrZero c e)
  have hsq : ‖∑ e ∈ removedSwapEdges F u v, edgeColorOrZero c e -
      ∑ e ∈ addedSwapEdges F u v, edgeColorOrZero c e‖ ^ 2 ≤ 16 * ((r : ℝ) - 1) ^ 2 := by nlinarith
  have hdiff := factorWeight_sub_swapFactorWeight_eq c F u v
  rw [isContradictorySwap_iff]; linarith

end FiniteCriterion

end ContradictoryCriterion

section SwapEncoding

variable {V E : Type*} {k : ℕ}

/-- Color-count vector `y ∈ swapCountSet k r` of an edge finset `A` under `col : Sym2 V → Fin k`. -/
noncomputable def edgeCountVec (col : Sym2 V → Fin k) (A : Finset (Sym2 V)) : Fin k → ℤ := by
  classical exact fun i ↦ ((A.filter fun e ↦ col e = i).card : ℤ)

/-- Definitional expansion of `edgeCountVec`. -/
theorem edgeCountVec_def (col : Sym2 V → Fin k) (A : Finset (Sym2 V)) :
    edgeCountVec col A = by classical exact fun i ↦ ((A.filter fun e ↦ col e = i).card : ℤ) := by
  rfl

/-- Coordinatewise evaluation of `edgeCountVec`. -/
@[simp]
theorem edgeCountVec_apply (col : Sym2 V → Fin k) (A : Finset (Sym2 V)) (i : Fin k) :
    edgeCountVec col A i = by classical exact ((A.filter fun e ↦ col e = i).card : ℤ) := by rfl

private lemma pairwise_disjoint_filter_col (col : Sym2 V → Fin k) (A : Finset (Sym2 V)) :
    ((Finset.univ : Finset (Fin k)) : Set (Fin k)).Pairwise
      (fun i j ↦ Disjoint (A.filter fun e ↦ col e = i) (A.filter fun e ↦ col e = j)) := by
  intro i _ j _ hij; rw [Finset.disjoint_left]
  exact fun e hi hj ↦ hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

private lemma biUnion_filter_col [DecidableEq (Sym2 V)]
    (col : Sym2 V → Fin k) (A : Finset (Sym2 V)) :
    (Finset.univ : Finset (Fin k)).biUnion (fun i ↦ A.filter fun e ↦ col e = i) = A := by
  ext e; simp

/-- Sum of coordinates of `edgeCountVec col A` equals `A.card`. -/
theorem sum_edgeCountVec (col : Sym2 V → Fin k) (A : Finset (Sym2 V)) :
    ∑ i : Fin k, edgeCountVec col A i = (A.card : ℤ) := by
  classical
  simp_rw [edgeCountVec_apply]
  rw [← Nat.cast_sum, ← Finset.card_biUnion (pairwise_disjoint_filter_col col A),
    biUnion_filter_col]

/-- Whenever `#A = 2 * (r - 1)` and `1 ≤ r`, `edgeCountVec col A` belongs to `swapCountSet k r`. -/
theorem edgeCountVec_mem_swapCountSet {r : ℕ} (hr : 1 ≤ r)
    (col : Sym2 V → Fin k) {A : Finset (Sym2 V)} (hcard : A.card = 2 * (r - 1)) :
    edgeCountVec col A ∈ swapCountSet k r := by
  rw [mem_swapCountSet_iff]
  refine ⟨fun i ↦ ⟨?_, ?_⟩, by rw [sum_edgeCountVec, hcard]; omega⟩
  · classical rw [edgeCountVec_apply]; exact Int.natCast_nonneg _
  · classical
    rw [edgeCountVec_apply]
    have hle := (Finset.card_filter_le A (fun e ↦ col e = i)).trans_eq hcard; omega

/-- Linear color-sum identity: `∑ i, (edgeCountVec col A i : ℝ) • s i = ∑ e ∈ A, s (col e)`. -/
theorem swapVec_edgeCountVec [AddCommMonoid E] [Module ℝ E]
    (col : Sym2 V → Fin k) (s : Fin k → E) (A : Finset (Sym2 V)) :
    swapVec s (edgeCountVec col A) = ∑ e ∈ A, s (col e) := by
  classical
  rw [swapVec_def]
  have hterm : ∀ i : Fin k, (edgeCountVec col A i : ℝ) • s i =
      ∑ e ∈ A.filter (fun e ↦ col e = i), s (col e) := fun i ↦ by
    rw [edgeCountVec_apply, Finset.sum_congr rfl fun e he ↦
      show s (col e) = s i by rw [(Finset.mem_filter.mp he).2],
      Finset.sum_const, Int.cast_natCast, Nat.cast_smul_eq_nsmul]
  simp_rw [hterm]
  rw [← Finset.sum_biUnion (pairwise_disjoint_filter_col col A), biUnion_filter_col]

section VertexSwapVec

variable [Fintype V] [DecidableEq V]

/-- Color-count vector of `removedSwapEdges F u v` lies in `swapCountSet k r` for `u, v` in
distinct components of a $K_r$-factor `F` of `⊤`. -/
theorem edgeCountVec_removedSwapEdges_mem_swapCountSet {r : ℕ} (col : Sym2 V → Fin k)
    {F : SimpleGraph V} (hF : (⊤ : SimpleGraph V).IsSpanningHFactor F (⊤ : SimpleGraph (Fin r)))
    {u v : V} (huv : ¬ F.Reachable u v) :
    edgeCountVec col (removedSwapEdges F u v) ∈ swapCountSet k r :=
  edgeCountVec_mem_swapCountSet (one_le_of_isHFactor_top_fin hF u) col
    (card_removedSwapEdges_eq hF huv)

/-- Color-count vector of `addedSwapEdges F u v` lies in `swapCountSet k r` for `u, v` in
distinct components of a $K_r$-factor `F` of `⊤`. -/
theorem edgeCountVec_addedSwapEdges_mem_swapCountSet {r : ℕ} (col : Sym2 V → Fin k)
    {F : SimpleGraph V} (hF : (⊤ : SimpleGraph V).IsSpanningHFactor F (⊤ : SimpleGraph (Fin r)))
    {u v : V} (huv : ¬ F.Reachable u v) :
    edgeCountVec col (addedSwapEdges F u v) ∈ swapCountSet k r :=
  edgeCountVec_mem_swapCountSet (one_le_of_isHFactor_top_fin hF u) col
    (card_addedSwapEdges_eq hF huv)

/-- The swap difference vector $x(u, v) = y(E_1) - y(E_2) \in X$ encoding the swap `u ↔ v`. -/
noncomputable def swapDiffOfVertices (col : Sym2 V → Fin k) (F : SimpleGraph V) (u v : V) :
    Fin k → ℤ :=
  edgeCountVec col (removedSwapEdges F u v) - edgeCountVec col (addedSwapEdges F u v)

/-- Definitional expansion of `swapDiffOfVertices`. -/
theorem swapDiffOfVertices_def (col : Sym2 V → Fin k) (F : SimpleGraph V) (u v : V) :
    swapDiffOfVertices col F u v =
      edgeCountVec col (removedSwapEdges F u v) - edgeCountVec col (addedSwapEdges F u v) := by rfl

/-- Symmetry `swapDiffOfVertices col F v u = swapDiffOfVertices col F u v`. -/
theorem swapDiffOfVertices_symm (col : Sym2 V → Fin k) (F : SimpleGraph V) (u v : V) :
    swapDiffOfVertices col F v u = swapDiffOfVertices col F u v := by
  rw [swapDiffOfVertices_def, swapDiffOfVertices_def, removedSwapEdges_symm, addedSwapEdges_symm]

/-- `swapDiffOfVertices col F u v` lies in `swapDiffSet k r` whenever `u, v` lie in distinct
components of a $K_r$-factor `F` of `⊤`. -/
theorem swapDiffOfVertices_mem_swapDiffSet {r : ℕ} (col : Sym2 V → Fin k)
    {F : SimpleGraph V} (hF : (⊤ : SimpleGraph V).IsSpanningHFactor F (⊤ : SimpleGraph (Fin r)))
    {u v : V} (huv : ¬ F.Reachable u v) :
    swapDiffOfVertices col F u v ∈ swapDiffSet k r := by
  rw [swapDiffOfVertices_def]
  exact sub_mem_swapDiffSet (edgeCountVec_removedSwapEdges_mem_swapCountSet col hF huv)
    (edgeCountVec_addedSwapEdges_mem_swapCountSet col hF huv)

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `swapVec s (swapDiffOfVertices col F u v)` equals the vector sum over `E₁` minus `E₂`. -/
theorem swapVec_swapDiffOfVertices (c : TopEdgeLabeling V E) (col : Sym2 V → Fin k) (s : Fin k → E)
    (hcol : ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, edgeColorOrZero c e = s (col e))
    (F : SimpleGraph V) (u v : V) :
    swapVec s (swapDiffOfVertices col F u v) =
      ∑ e ∈ removedSwapEdges F u v, edgeColorOrZero c e -
        ∑ e ∈ addedSwapEdges F u v, edgeColorOrZero c e := by
  rw [swapDiffOfVertices_def, swapVec_sub, swapVec_edgeCountVec, swapVec_edgeCountVec]; congr 1
  · exact Finset.sum_congr rfl fun e he ↦
      (hcol e (edgeSet_mono le_top (mem_removedSwapEdges_iff.mp he).1)).symm
  · exact Finset.sum_congr rfl fun e he ↦
      (hcol e (edgeSet_mono le_top (mem_addedSwapEdges_iff.mp he).1)).symm

/-- Weight difference identity $w_F(E_1) - w_F(E_2) = \langle g(x(u, v)), w \rangle$. -/
theorem swapWeightDiff_eq_inner_swapVec (c : TopEdgeLabeling V E) (col : Sym2 V → Fin k)
    (s : Fin k → E) (hcol : ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, edgeColorOrZero c e = s (col e))
    (F : SimpleGraph V) (u v : V) :
    edgeFinsetWeight c F (removedSwapEdges F u v) -
        edgeFinsetWeight c F (addedSwapEdges F u v) =
      ⟪swapVec s (swapDiffOfVertices col F u v), factorSumVec c F⟫_ℝ := by
  rw [swapVec_swapDiffOfVertices c col s hcol F u v, inner_sub_left,
    edgeFinsetWeight_eq_inner, edgeFinsetWeight_eq_inner]

/-- Any distinct-component vertex pair `(u, v)` whose difference vector `swapDiffOfVertices`
satisfies `IsIncreasingSwap` defines a contradictory swap. -/
theorem isContradictorySwap_of_isIncreasingSwap {r : ℕ} (c : TopEdgeLabeling V E)
    (hc_norm : ∀ e, ‖c e‖ ≤ 1) (col : Sym2 V → Fin k) (s : Fin k → E)
    (hcol : ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, edgeColorOrZero c e = s (col e))
    {F : SimpleGraph V} (hF : (⊤ : SimpleGraph V).IsSpanningHFactor F (⊤ : SimpleGraph (Fin r)))
    {u v : V} (huv : ¬ F.Reachable u v)
    (hinc : IsIncreasingSwap r s (factorSumVec c F) (swapDiffOfVertices col F u v)) :
    IsContradictorySwap c F u v := by
  refine isContradictorySwap_of_weight_diff_gt c hc_norm hF huv ?_
  rw [swapWeightDiff_eq_inner_swapVec c col s hcol F u v, real_inner_comm]
  exact ((isIncreasingSwap_iff r s (factorSumVec c F) _).mp hinc).2

/-- Any distinct-component vertex pair `(u, v)` whose step vector `-swapDiffOfVertices col F u v`
satisfies `IsDecreasingSwap` defines a contradictory swap. -/
theorem isContradictorySwap_of_isDecreasingSwap_neg {r : ℕ} (c : TopEdgeLabeling V E)
    (hc_norm : ∀ e, ‖c e‖ ≤ 1) (col : Sym2 V → Fin k) (s : Fin k → E)
    (hcol : ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, edgeColorOrZero c e = s (col e))
    {F : SimpleGraph V} (hF : (⊤ : SimpleGraph V).IsSpanningHFactor F (⊤ : SimpleGraph (Fin r)))
    {u v : V} (huv : ¬ F.Reachable u v)
    (hdec : IsDecreasingSwap r s (factorSumVec c F) (-swapDiffOfVertices col F u v)) :
    IsContradictorySwap c F u v :=
  isContradictorySwap_of_isIncreasingSwap c hc_norm col s hcol hF huv
    ((isDecreasingSwap_neg_iff r s (factorSumVec c F) _).mp hdec)

end VertexSwapVec

end SwapEncoding

end Papers.arxiv_2601_18789
