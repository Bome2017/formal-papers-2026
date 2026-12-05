module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András London, "Edge partitions into
   induced-$2K_2$-free bipartite graphs", arXiv:2603.00593 (v1),
   https://arxiv.org/abs/2603.00593v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2603_00593.Bounds

import PaperLib.Algebra.Order.FloorDiv

/-!
# Induced Matchings, Neighborhood Width, and Ferrers Partitions of Ladder Graphs

Formalizes Section 5.3 (*Ladders*) of András London,
*Edge partitions into induced-$2K_2$-free bipartite graphs* (`arXiv:2603.00593v1`), strictly inside
`namespace Papers.arxiv_2603_00593` and under standard Lean axioms.

## Main declarations

- **Ladder graph & bipartition**: `ladderGraph`, `ladderGraph_def`, `ladderGraph_adj`,
  `ladderLeft`, `ladderRight`, `ladderLeft_union_ladderRight`, `isBipartiteWith_ladderGraph`,
  `isBipartite_ladderGraph`, `ladderLeft_ncard`, `ladderRight_ncard`.
- **Induced matching number (`thm:nuind-ladder`)**: `ladderEdgeStartCol`,
  `inducedMatchingNumber_ladderGraph`, `inducedMatchingNumber_ladderGraph_ceil`,
  `inducedMatchingNumber_ladderGraph_ceilDiv`.
- **Dilworth width of the neighborhood poset**: `neighborhoodWidth_ladderLeft_le`,
  `neighborhoodWidth_ladderRight_le`, `neighborhoodWidth_ladderRight_eq_ladderLeft`,
  `neighborhoodWidth_ladderLeft_one`, `neighborhoodWidth_ladderLeft_two`,
  `neighborhoodWidth_ladderLeft_three`, `neighborhoodWidth_ladderLeft_of_four_le`,
  `neighborhoodWidth_ladderLeft`, `neighborhoodWidth_ladderRight`,
  `neighborhoodWidth_ladderLeft_lt`, `neighborhoodWidth_ladderRight_lt`.
- **Bounds (`cor:fp-ladder-lb`)**: `ferrersPartitionNum_ladderGraph_bounds`,
  `ferrersPartitionNum_ladderGraph_bounds_ceil`, `ferrersPartitionNum_ladderGraph_bounds_ceilDiv`.
- **Exact Ferrers partition number & two-"P" decomposition (Remark 13)**:
  `isChainGraph_ladderGraph_one`, `isChainGraph_ladderGraph_two`,
  `hasFerrersPartition_ladderGraph`, `ferrersPartitionNum_ladderGraph`,
  `ferrersPartitionNum_ladderGraph_ceil`, `ferrersPartitionNum_ladderGraph_ceilDiv`,
  `ladderFourPPlus`, `ladderFourPMinus`, `ladderFourPPlusIsoPMinus`,
  `isChainGraph_ladderFourPPlus`, `isChainGraph_ladderFourPMinus`,
  `disjoint_edgeSet_ladderFourPPlus_ladderFourPMinus`, `ladderFourPPlus_sup_ladderFourPMinus`,
  `hasFerrersPartition_ladderGraph_four_twoP`, `ferrersPartitionNum_ladderGraph_four`.

## Source correspondence

- `2K2free_LA_ars_revised_v2__1_.tex` (lines 275--332):
  Section 5.3 (`thm:nuind-ladder`, `cor:fp-ladder-lb`, and Remark 13 on
  $\mathrm{fp}(L_n) = \lceil n / 2 \rceil$ and the two-"P"-graph partition of $L_4$).

## Formalization notes

In `arXiv:2603.00593v1`, the proof of `cor:fp-ladder-lb` (lines 325--326) claims that the
Dilworth width of the neighborhood poset of $L_n$ equals $n$. In fact, for $n \ge 1$, both sides
have width `1` ($n = 1, 2$), `2` ($n = 3$), and `n - 2` ($n \ge 4$), strictly less than $n$ for
all $n \ge 2$ (`neighborhoodWidth_ladderLeft`, `neighborhoodWidth_ladderLeft_lt`). The bound
$\mathrm{fp}(L_n) \le n$ still holds via `thm:upper` + `neighborhoodWidth_ladderLeft_le`, and
$\mathrm{fp}(L_n) = \lceil n / 2 \rceil$ holds for all $n \ge 1$.
-/

@[expose] public section

namespace Papers.arxiv_2603_00593

open SimpleGraph

private lemma ceil_div_two_eq (n : ℕ) : ⌈(n : ℝ) / 2⌉₊ = (n + 1) / 2 := by
  have h := Nat.ceil_div_eq_add_sub_one_div (K := ℝ) n 2; norm_num at h; exact h

private lemma ceilDiv_two_eq (n : ℕ) : n ⌈/⌉ 2 = (n + 1) / 2 := by
  rw [Nat.ceilDiv_eq_add_pred_div]; omega

/-! ### 1. Ladder Graph and Bipartition -/

section LadderBasic

/-- The ladder graph `L_n = P_n □ P_2` on `Fin n × Fin 2`, with `n` rungs and two rails. -/
def ladderGraph (n : ℕ) : SimpleGraph (Fin n × Fin 2) := pathGraph n □ pathGraph 2

/-- Definitional expansion of `ladderGraph`. -/
lemma ladderGraph_def (n : ℕ) : ladderGraph n = pathGraph n □ pathGraph 2 := rfl

/-- Explicit coordinate characterization of adjacency in `ladderGraph n`. -/
@[simp, grind =]
lemma ladderGraph_adj {n : ℕ} {u v : Fin n × Fin 2} :
    (ladderGraph n).Adj u v ↔
      ((u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1) ∧ u.2 = v.2) ∨ (u.2 ≠ v.2 ∧ u.1 = v.1) := by
  simp [ladderGraph_def, boxProd_adj, pathGraph_adj, pathGraph_two_eq_top]

/-- The even-parity bipartition class `{(i, r) | (i + r) % 2 = 0}` of `ladderGraph n`. -/
def ladderLeft (n : ℕ) : Set (Fin n × Fin 2) := {p | (p.1.1 + p.2.1) % 2 = 0}

/-- The odd-parity bipartition class `{(i, r) | (i + r) % 2 = 1}` of `ladderGraph n`. -/
def ladderRight (n : ℕ) : Set (Fin n × Fin 2) := {p | (p.1.1 + p.2.1) % 2 = 1}

lemma ladderLeft_def (n : ℕ) : ladderLeft n = {p | (p.1.1 + p.2.1) % 2 = 0} := rfl
lemma ladderRight_def (n : ℕ) : ladderRight n = {p | (p.1.1 + p.2.1) % 2 = 1} := rfl

@[simp, grind =] lemma mem_ladderLeft {n : ℕ} {p : Fin n × Fin 2} :
    p ∈ ladderLeft n ↔ (p.1.1 + p.2.1) % 2 = 0 := Iff.rfl
@[simp, grind =] lemma mem_ladderRight {n : ℕ} {p : Fin n × Fin 2} :
    p ∈ ladderRight n ↔ (p.1.1 + p.2.1) % 2 = 1 := Iff.rfl

/-- The parity classes `ladderLeft n` and `ladderRight n` cover all vertices of `ladderGraph n`. -/
theorem ladderLeft_union_ladderRight (n : ℕ) : ladderLeft n ∪ ladderRight n = Set.univ := by
  ext p; simp only [Set.mem_union, mem_ladderLeft, mem_ladderRight, Set.mem_univ, iff_true]; omega

/-- `ladderGraph n` is bipartite with respect to `(ladderLeft n, ladderRight n)`. -/
theorem isBipartiteWith_ladderGraph (n : ℕ) :
    (ladderGraph n).IsBipartiteWith (ladderLeft n) (ladderRight n) := by
  refine ⟨Set.disjoint_left.mpr fun p h₁ h₂ ↦ ?_, fun u v hadj ↦ ?_⟩
  · simp only [mem_ladderLeft, mem_ladderRight] at h₁ h₂; omega
  · rw [ladderGraph_adj] at hadj; simp only [mem_ladderLeft, mem_ladderRight]
    rcases hadj with ⟨hcol, hrow⟩ | ⟨hrow, hcol⟩
    · have : u.2.1 = v.2.1 := congrArg Fin.val hrow; omega
    · have : u.1.1 = v.1.1 := congrArg Fin.val hcol
      have : u.2.1 ≠ v.2.1 := fun h ↦ hrow (Fin.ext h)
      have := u.2.2; have := v.2.2; omega

/-- Every ladder graph `ladderGraph n` is bipartite. -/
theorem isBipartite_ladderGraph (n : ℕ) : (ladderGraph n).IsBipartite :=
  isBipartite_iff_exists_isBipartiteWith.mpr
    ⟨ladderLeft n, ladderRight n, isBipartiteWith_ladderGraph n⟩

private def ladderLeftVert {n : ℕ} (i : Fin n) : Fin n × Fin 2 := (i, ⟨i.1 % 2, by omega⟩)
private def ladderRightVert {n : ℕ} (i : Fin n) : Fin n × Fin 2 := (i, ⟨(i.1 + 1) % 2, by omega⟩)
private lemma ladderLeftVert_mem {n : ℕ} (i : Fin n) : ladderLeftVert i ∈ ladderLeft n := by
  simp only [ladderLeftVert, mem_ladderLeft]; omega
private lemma ladderRightVert_mem {n : ℕ} (i : Fin n) : ladderRightVert i ∈ ladderRight n := by
  simp only [ladderRightVert, mem_ladderRight]; omega
private lemma eq_ladderLeftVert_of_mem {n : ℕ} {p : Fin n × Fin 2} (hp : p ∈ ladderLeft n) :
    p = ladderLeftVert p.1 := by
  simp only [mem_ladderLeft] at hp; have := p.2.2
  exact Prod.ext rfl (Fin.ext (by simp only [ladderLeftVert]; omega))
private lemma eq_ladderRightVert_of_mem {n : ℕ} {p : Fin n × Fin 2} (hp : p ∈ ladderRight n) :
    p = ladderRightVert p.1 := by
  simp only [mem_ladderRight] at hp; have := p.2.2
  exact Prod.ext rfl (Fin.ext (by simp only [ladderRightVert]; omega))

private lemma ladderGraph_adj_leftVert_rightVert {n : ℕ} (i j : Fin n) :
    (ladderGraph n).Adj (ladderLeftVert i) (ladderRightVert j) ↔
      i.1 ≤ j.1 + 1 ∧ j.1 ≤ i.1 + 1 := by
  rw [ladderGraph_adj]; simp only [ladderLeftVert, ladderRightVert, Fin.ext_iff, ne_eq]
  refine ⟨fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  by_cases heq : i.1 = j.1
  · exact Or.inr ⟨by omega, heq⟩
  · exact Or.inl ⟨by omega, by omega⟩

private lemma ladderGraph_adj_iff_col_of_mem {n : ℕ} {p q : Fin n × Fin 2}
    (hp : p ∈ ladderLeft n) (hq : q ∈ ladderRight n) :
    (ladderGraph n).Adj p q ↔ p.1.1 ≤ q.1.1 + 1 ∧ q.1.1 ≤ p.1.1 + 1 := by
  conv_lhs => rw [eq_ladderLeftVert_of_mem hp, eq_ladderRightVert_of_mem hq]
  exact ladderGraph_adj_leftVert_rightVert p.1 q.1

/-- The even-parity bipartition class `ladderLeft n` has cardinality `n`. -/
theorem ladderLeft_ncard (n : ℕ) : (ladderLeft n).ncard = n := by
  let e : Fin n ≃ ladderLeft n := ⟨fun i ↦ ⟨ladderLeftVert i, ladderLeftVert_mem i⟩, (·.1.1),
    fun _ ↦ rfl, fun p ↦ Subtype.ext (eq_ladderLeftVert_of_mem p.2).symm⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_fin]

/-- The odd-parity bipartition class `ladderRight n` has cardinality `n`. -/
theorem ladderRight_ncard (n : ℕ) : (ladderRight n).ncard = n := by
  let e : Fin n ≃ ladderRight n := ⟨fun i ↦ ⟨ladderRightVert i, ladderRightVert_mem i⟩, (·.1.1),
    fun _ ↦ rfl, fun p ↦ Subtype.ext (eq_ladderRightVert_of_mem p.2).symm⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_fin]

/-- For `1 ≤ n`, `ladderLeft n` is nonempty. -/
theorem ladderLeft_nonempty {n : ℕ} (hn : 1 ≤ n) : (ladderLeft n).Nonempty :=
  ⟨ladderLeftVert ⟨0, hn⟩, ladderLeftVert_mem _⟩

/-- For `1 ≤ n`, `ladderRight n` is nonempty. -/
theorem ladderRight_nonempty {n : ℕ} (hn : 1 ≤ n) : (ladderRight n).Nonempty :=
  ⟨ladderRightVert ⟨0, hn⟩, ladderRightVert_mem _⟩

private def ladderRowSwapIso (n : ℕ) : ladderGraph n ≃g ladderGraph n where
  toEquiv := ⟨fun p ↦ (p.1, p.2.rev), fun p ↦ (p.1, p.2.rev),
    fun p ↦ Prod.ext rfl (Fin.rev_rev p.2), fun p ↦ Prod.ext rfl (Fin.rev_rev p.2)⟩
  map_rel_iff' := by simp only [Equiv.coe_fn_mk, ladderGraph_adj, ne_eq, Fin.rev_inj]; tauto

private lemma ladderRowSwapIso_mem_right_iff {n : ℕ} (p : Fin n × Fin 2) :
    ladderRowSwapIso n p ∈ ladderRight n ↔ p ∈ ladderLeft n := by
  simp only [ladderRowSwapIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, mem_ladderRight, mem_ladderLeft,
    Fin.val_rev]; have := p.2.2; omega

private lemma ladderRowSwapIso_mem_left_iff {n : ℕ} (p : Fin n × Fin 2) :
    ladderRowSwapIso n p ∈ ladderLeft n ↔ p ∈ ladderRight n := by
  simp only [ladderRowSwapIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, mem_ladderRight, mem_ladderLeft,
    Fin.val_rev]; have := p.2.2; omega

end LadderBasic

/-! ### 2. Induced Matching Number (`thm:nuind-ladder`) -/

section InducedMatching

/-- The start column `s(e) = min u.1 v.1` of an edge `e = s(u, v)` in `ladderGraph n`. -/
def ladderEdgeStartCol {n : ℕ} (e : Sym2 (Fin n × Fin 2)) : ℕ :=
  Sym2.lift ⟨fun u v ↦ min u.1.1 v.1.1, fun _ _ ↦ min_comm _ _⟩ e

@[simp, grind =]
lemma ladderEdgeStartCol_mk {n : ℕ} (u v : Fin n × Fin 2) :
    ladderEdgeStartCol s(u, v) = min u.1.1 v.1.1 := rfl

private lemma ladderEdgeStartCol_lt {n : ℕ} (e : Sym2 (Fin n × Fin 2)) :
    ladderEdgeStartCol e < n := by
  induction e using Sym2.ind with | _ u v => exact (min_le_left _ _).trans_lt u.1.2

private lemma exists_mem_startCol {n : ℕ} (u v : Fin n × Fin 2) :
    ∃ r : Fin 2, (⟨min u.1.1 v.1.1, (min_le_left _ _).trans_lt u.1.2⟩, r) ∈ s(u, v) := by
  by_cases h : u.1.1 ≤ v.1.1
  · refine ⟨u.2, ?_⟩
    convert Sym2.mem_mk_left u v using 1; exact Prod.ext (Fin.ext (min_eq_left h)) rfl
  · refine ⟨v.2, ?_⟩
    convert Sym2.mem_mk_right u v using 1
    exact Prod.ext (Fin.ext (min_eq_right (le_of_not_ge h))) rfl

private lemma not_mem_same_col {n : ℕ} {M : Set (Sym2 (Fin n × Fin 2))}
    (hM : (ladderGraph n).IsInducedMatching M) {e₁ e₂ : Sym2 (Fin n × Fin 2)}
    (he₁ : e₁ ∈ M) (he₂ : e₂ ∈ M) (hne : e₁ ≠ e₂) {c : Fin n} {r₁ r₂ : Fin 2}
    (h₁ : (c, r₁) ∈ e₁) (h₂ : (c, r₂) ∈ e₂) : False := by
  by_cases hrr : r₁ = r₂
  · subst hrr; exact hM.not_mem_of_ne he₁ he₂ hne h₁ h₂
  · exact hM.not_adj he₁ he₂ hne h₁ h₂ (ladderGraph_adj.mpr (Or.inr ⟨hrr, rfl⟩))

private lemma ladderEdgeStartCol_ne_and_ne_succ {n : ℕ} {M : Set (Sym2 (Fin n × Fin 2))}
    (hM : (ladderGraph n).IsInducedMatching M) {e₁ e₂ : Sym2 (Fin n × Fin 2)}
    (he₁ : e₁ ∈ M) (he₂ : e₂ ∈ M) (hne : e₁ ≠ e₂) :
    ladderEdgeStartCol e₁ ≠ ladderEdgeStartCol e₂ ∧
      ladderEdgeStartCol e₁ + 1 ≠ ladderEdgeStartCol e₂ := by
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    have hadj₁ : (ladderGraph n).Adj u₁ v₁ := hM.subset_edgeSet he₁
    simp only [ladderEdgeStartCol_mk]
    have hlt₁ : min u₁.1.1 v₁.1.1 < n := (min_le_left _ _).trans_lt u₁.1.2
    have hlt₂ : min u₂.1.1 v₂.1.1 < n := (min_le_left _ _).trans_lt u₂.1.2
    constructor
    · intro heq
      obtain ⟨r₁, hr₁⟩ := exists_mem_startCol u₁ v₁
      obtain ⟨r₂, hr₂⟩ := exists_mem_startCol u₂ v₂
      have hr₂' : (⟨min u₁.1.1 v₁.1.1, hlt₁⟩, r₂) ∈ s(u₂, v₂) := by
        convert hr₂ using 2; exact Fin.ext heq
      exact not_mem_same_col hM he₁ he₂ hne hr₁ hr₂'
    · intro hsucc
      have hlt₁' : min u₁.1.1 v₁.1.1 + 1 < n := hsucc.symm ▸ hlt₂
      obtain ⟨r₂, hr₂⟩ := exists_mem_startCol u₂ v₂
      have hr₂' : (⟨min u₁.1.1 v₁.1.1 + 1, hlt₁'⟩, r₂) ∈ s(u₂, v₂) := by
        convert hr₂ using 2; exact Fin.ext hsucc
      rw [ladderGraph_adj] at hadj₁
      rcases hadj₁ with ⟨hcol, hrow⟩ | ⟨hrow, hcol⟩
      · have hmem₁ : (⟨min u₁.1.1 v₁.1.1 + 1, hlt₁'⟩, u₁.2) ∈ s(u₁, v₁) := by
          rcases hcol with hlt | hgt
          · convert Sym2.mem_mk_right u₁ v₁ using 1
            exact Prod.ext (Fin.ext (by dsimp only; omega)) hrow
          · convert Sym2.mem_mk_left u₁ v₁ using 1
            exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
        exact not_mem_same_col hM he₁ he₂ hne hmem₁ hr₂'
      · have hmem₁ : (⟨min u₁.1.1 v₁.1.1, hlt₁⟩, r₂) ∈ s(u₁, v₁) := by
          have := u₁.2.2; have := v₁.2.2; have := r₂.2
          have : u₁.2.1 ≠ v₁.2.1 := fun h ↦ hrow (Fin.ext h)
          have : u₁.1.1 = v₁.1.1 := congrArg Fin.val hcol
          by_cases hu : u₁.2 = r₂
          · convert Sym2.mem_mk_left u₁ v₁ using 1
            exact Prod.ext (Fin.ext (by dsimp only; omega)) hu.symm
          · have hv : v₁.2 = r₂ := Fin.ext (by
              have : u₁.2.1 ≠ r₂.1 := fun h ↦ hu (Fin.ext h); omega)
            convert Sym2.mem_mk_right u₁ v₁ using 1
            exact Prod.ext (Fin.ext (by dsimp only; omega)) hv.symm
        exact hM.not_adj he₁ he₂ hne hmem₁ hr₂' (ladderGraph_adj.mpr (Or.inl ⟨Or.inl rfl, rfl⟩))

/-- For all `n ≥ 1`, the induced matching number of `ladderGraph n` equals `(n + 1) / 2`
(i.e., `⌈n / 2⌉`). -/
theorem inducedMatchingNumber_ladderGraph {n : ℕ} (hn : 1 ≤ n) :
    (ladderGraph n).inducedMatchingNumber = (n + 1) / 2 := by
  classical
  rcases n with _ | m
  · omega
  · refine le_antisymm ?_ ?_
    · rw [inducedMatchingNumber_le_iff_finset]
      intro M hM
      let f : M → Fin ((m + 1 + 1) / 2) := fun e ↦
        ⟨ladderEdgeStartCol e.1 / 2, by have := ladderEdgeStartCol_lt e.1; omega⟩
      have hinj : Function.Injective f := by
        intro e₁ e₂ heq; by_contra hne
        have hne' : e₁.1 ≠ e₂.1 := fun h ↦ hne (Subtype.ext h)
        have hdiv : ladderEdgeStartCol e₁.1 / 2 = ladderEdgeStartCol e₂.1 / 2 :=
          congrArg Fin.val heq
        have h12 := ladderEdgeStartCol_ne_and_ne_succ hM e₁.2 e₂.2 hne'
        have h21 := ladderEdgeStartCol_ne_and_ne_succ hM e₂.2 e₁.2 hne'.symm
        omega
      simpa using Fintype.card_le_of_injective f hinj
    · let rung : Fin ((m + 1 + 1) / 2) → Sym2 (Fin (m + 1) × Fin 2) := fun j ↦
        s((⟨2 * j.1, by omega⟩, (0 : Fin 2)), (⟨2 * j.1, by omega⟩, (1 : Fin 2)))
      have hrung_inj : Function.Injective rung := by
        intro j₁ j₂ heq
        rcases Sym2.eq_iff.mp heq with ⟨h₁, _⟩ | ⟨h₁, _⟩
        · have : 2 * j₁.1 = 2 * j₂.1 := congrArg (·.1.1) h₁; exact Fin.ext (by omega)
        · simp only [Prod.mk.injEq] at h₁; exact absurd h₁.2 (by decide)
      let M : Finset (Sym2 (Fin (m + 1) × Fin 2)) := Finset.univ.image rung
      have hM_card : M.card = (m + 1 + 1) / 2 := by
        rw [Finset.card_image_of_injective _ hrung_inj, Finset.card_univ, Fintype.card_fin]
      have hM_ind : (ladderGraph (m + 1)).IsInducedMatching (M : Set _) := by
        rw [isInducedMatching_iff]
        refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne u hu v hv ↦ ?_⟩
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
          exact ladderGraph_adj.mpr (Or.inr ⟨by simp, rfl⟩)
        · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
          obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
          have hjne : j₁.1 ≠ j₂.1 := fun h ↦ hne (congrArg rung (Fin.ext h))
          have hu1 : u.1.1 = 2 * j₁.1 := by rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rfl
          have hv1 : v.1.1 = 2 * j₂.1 := by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> rfl
          refine ⟨fun heq ↦ hjne (by have := congrArg (·.1.1) heq; omega), fun hadj ↦ ?_⟩
          rw [ladderGraph_adj] at hadj
          rcases hadj with ⟨_, _⟩ | ⟨_, hcol⟩
          · omega
          · have : u.1.1 = v.1.1 := congrArg Fin.val hcol; omega
      exact hM_card ▸ hM_ind.card_le_inducedMatchingNumber

/-- Real ceiling form: for `1 ≤ n`, `(ladderGraph n).inducedMatchingNumber = ⌈(n : ℝ) / 2⌉₊`. -/
theorem inducedMatchingNumber_ladderGraph_ceil {n : ℕ} (hn : 1 ≤ n) :
    (ladderGraph n).inducedMatchingNumber = ⌈(n : ℝ) / 2⌉₊ := by
  rw [inducedMatchingNumber_ladderGraph hn, ceil_div_two_eq]

/-- Ceiling-division form: for `1 ≤ n`, `(ladderGraph n).inducedMatchingNumber = n ⌈/⌉ 2`. -/
theorem inducedMatchingNumber_ladderGraph_ceilDiv {n : ℕ} (hn : 1 ≤ n) :
    (ladderGraph n).inducedMatchingNumber = n ⌈/⌉ 2 := by
  rw [inducedMatchingNumber_ladderGraph hn, ceilDiv_two_eq]

end InducedMatching

/-! ### 3. Dilworth Width of the Neighborhood Poset -/

section DilworthWidth

/-- The Dilworth width of the neighborhood poset on `ladderLeft n` is at most `n`. -/
theorem neighborhoodWidth_ladderLeft_le (n : ℕ) :
    neighborhoodWidth (ladderGraph n) (ladderLeft n) ≤ n :=
  (neighborhoodWidth_le_ncard (ladderGraph n) (ladderLeft n)).trans_eq (ladderLeft_ncard n)

/-- The Dilworth width of the neighborhood poset on `ladderRight n` is at most `n`. -/
theorem neighborhoodWidth_ladderRight_le (n : ℕ) :
    neighborhoodWidth (ladderGraph n) (ladderRight n) ≤ n :=
  (neighborhoodWidth_le_ncard (ladderGraph n) (ladderRight n)).trans_eq (ladderRight_ncard n)

private lemma antichain_image_rowSwap {n : ℕ} {S T : Set (Fin n × Fin 2)}
    (hmap : ∀ p, p ∈ S → ladderRowSwapIso n p ∈ T) {A : Finset (Fin n × Fin 2)}
    (hAS : (A : Set (Fin n × Fin 2)) ⊆ S)
    (hanti : IsAntichain (fun u v ↦ (ladderGraph n).neighborSet u ⊆ (ladderGraph n).neighborSet v)
      (A : Set (Fin n × Fin 2))) :
    ∃ B : Finset (Fin n × Fin 2), (B : Set (Fin n × Fin 2)) ⊆ T ∧
      IsAntichain (fun u v ↦ (ladderGraph n).neighborSet u ⊆ (ladderGraph n).neighborSet v)
        (B : Set (Fin n × Fin 2)) ∧ B.card = A.card := by
  classical
  let φ := ladderRowSwapIso n
  refine ⟨A.image φ, fun x hx ↦ ?_, fun x hx y hy hxy hsub ↦ ?_,
    Finset.card_image_of_injective A φ.injective⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact hmap a (hAS ha)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact hanti ha hb (fun h ↦ hxy (congrArg φ h)) fun z hz ↦
      φ.map_rel_iff.mp (hsub (φ.map_rel_iff.mpr hz))

/-- Row-swap symmetry gives equal neighborhood-poset width on both sides of `ladderGraph n`. -/
theorem neighborhoodWidth_ladderRight_eq_ladderLeft (n : ℕ) :
    neighborhoodWidth (ladderGraph n) (ladderRight n) =
      neighborhoodWidth (ladderGraph n) (ladderLeft n) := by
  rw [neighborhoodWidth_eq_vertexAntichainWidth, neighborhoodWidth_eq_vertexAntichainWidth]
  congr 1; ext m; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨A, hAR, hA, hcard⟩ ↦ hcard ▸
      antichain_image_rowSwap (fun p hp ↦ (ladderRowSwapIso_mem_left_iff p).mpr hp) hAR hA,
    fun ⟨A, hAL, hA, hcard⟩ ↦ hcard ▸
      antichain_image_rowSwap (fun p hp ↦ (ladderRowSwapIso_mem_right_iff p).mpr hp) hAL hA⟩

private lemma col_ne_of_mem_ladderLeft_ne {n : ℕ} {p q : Fin n × Fin 2}
    (hp : p ∈ ladderLeft n) (hq : q ∈ ladderLeft n) (hne : p ≠ q) : p.1.1 ≠ q.1.1 :=
  fun h ↦ hne (by rw [eq_ladderLeftVert_of_mem hp, eq_ladderLeftVert_of_mem hq, Fin.ext h])

private lemma neighborSet_subset_of_col_zero_one {n : ℕ} {p q : Fin n × Fin 2}
    (hp : p ∈ ladderLeft n) (hq : q ∈ ladderLeft n) (hp0 : p.1.1 = 0) (hq1 : q.1.1 = 1) :
    (ladderGraph n).neighborSet p ⊆ (ladderGraph n).neighborSet q := by
  intro z hz
  have hzR := (isBipartiteWith_ladderGraph n).mem_of_mem_adj hp hz
  rw [mem_neighborSet, ladderGraph_adj_iff_col_of_mem hp hzR] at hz
  rw [mem_neighborSet, ladderGraph_adj_iff_col_of_mem hq hzR]; omega

private lemma neighborSet_subset_of_col_last_pred {n : ℕ} {p q : Fin n × Fin 2}
    (hp : p ∈ ladderLeft n) (hq : q ∈ ladderLeft n)
    (hpl : p.1.1 = n - 1) (hqp : q.1.1 = n - 2) :
    (ladderGraph n).neighborSet p ⊆ (ladderGraph n).neighborSet q := by
  intro z hz
  have hzR := (isBipartiteWith_ladderGraph n).mem_of_mem_adj hp hz
  rw [mem_neighborSet, ladderGraph_adj_iff_col_of_mem hp hzR] at hz
  rw [mem_neighborSet, ladderGraph_adj_iff_col_of_mem hq hzR]; have := z.1.2; omega

private lemma not_neighborSet_ladderLeftVert_subset_of_interior {n : ℕ} {i j : Fin n}
    (hi₁ : 1 ≤ i.1) (hi₂ : i.1 + 1 < n) (hij : i ≠ j) :
    ¬ (ladderGraph n).neighborSet (ladderLeftVert i) ⊆
      (ladderGraph n).neighborSet (ladderLeftVert j) := by
  intro hsub
  have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  by_cases hlt : i.1 < j.1
  · have hkj := hsub (a := ladderRightVert ⟨i.1 - 1, by omega⟩) (by
      rw [mem_neighborSet, ladderGraph_adj_leftVert_rightVert]; dsimp only; omega)
    rw [mem_neighborSet, ladderGraph_adj_leftVert_rightVert] at hkj; dsimp only at hkj; omega
  · have hkj := hsub (a := ladderRightVert ⟨i.1 + 1, hi₂⟩) (by
      rw [mem_neighborSet, ladderGraph_adj_leftVert_rightVert]; dsimp only; omega)
    rw [mem_neighborSet, ladderGraph_adj_leftVert_rightVert] at hkj; dsimp only at hkj; omega

/-- For `n = 1`, `neighborhoodWidth (ladderGraph 1) (ladderLeft 1) = 1`. -/
theorem neighborhoodWidth_ladderLeft_one :
    neighborhoodWidth (ladderGraph 1) (ladderLeft 1) = 1 :=
  le_antisymm (neighborhoodWidth_ladderLeft_le 1)
    (neighborhoodWidth_pos (ladderGraph 1) (ladderLeft_nonempty le_rfl))

/-- For `n = 2`, `neighborhoodWidth (ladderGraph 2) (ladderLeft 2) = 1`. -/
theorem neighborhoodWidth_ladderLeft_two :
    neighborhoodWidth (ladderGraph 2) (ladderLeft 2) = 1 := by
  refine le_antisymm ?_ (neighborhoodWidth_pos (ladderGraph 2) (ladderLeft_nonempty (by omega)))
  rw [neighborhoodWidth_eq_vertexAntichainWidth]
  refine csSup_le ⟨0, ∅, by simp, by simp, rfl⟩ fun _ ⟨A, hAL, hAanti, hcard⟩ ↦ hcard ▸
    Finset.card_le_one.mpr fun p hp q hq ↦ ?_
  by_contra hne
  have hcolne := col_ne_of_mem_ladderLeft_ne (hAL hp) (hAL hq) hne
  wlog hlt : p.1.1 < q.1.1 generalizing p q
  · exact this q hq p hp (Ne.symm hne) (Ne.symm hcolne) (by omega)
  have := p.1.2; have := q.1.2
  exact hAanti hp hq hne
    (neighborSet_subset_of_col_zero_one (hAL hp) (hAL hq) (by omega) (by omega))

/-- For `n = 3`, `neighborhoodWidth (ladderGraph 3) (ladderLeft 3) = 2`. -/
theorem neighborhoodWidth_ladderLeft_three :
    neighborhoodWidth (ladderGraph 3) (ladderLeft 3) = 2 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [neighborhoodWidth_eq_vertexAntichainWidth]
    refine csSup_le ⟨0, ∅, by simp, by simp, rfl⟩ ?_
    rintro _ ⟨A, hAL, hAanti, rfl⟩
    let f : A → Fin 2 := fun p ↦ if p.1.1.1 = 2 then 1 else 0
    have hinj : Function.Injective f := by
      intro p q heq; by_contra hne
      have hne' : p.1 ≠ q.1 := fun h ↦ hne (Subtype.ext h)
      have hcolne := col_ne_of_mem_ladderLeft_ne (hAL p.2) (hAL q.2) hne'
      wlog hlt : p.1.1.1 < q.1.1.1 generalizing p q
      · exact this heq.symm (Ne.symm hne) (Ne.symm hne') (Ne.symm hcolne) (by omega)
      have := p.1.1.2; have := q.1.1.2
      have hval : (f p).1 = (f q).1 := congrArg Fin.val heq
      simp only [f] at hval
      split_ifs at hval
      · omega
      · exact absurd hval (by decide)
      · exact absurd hval (by decide)
      · exact hAanti p.2 q.2 hne'
          (neighborSet_subset_of_col_zero_one (hAL p.2) (hAL q.2) (by omega) (by omega))
    simpa using Fintype.card_le_of_injective f hinj
  · let u0 : Fin 3 × Fin 2 := ladderLeftVert ⟨0, by omega⟩
    let u2 : Fin 3 × Fin 2 := ladderLeftVert ⟨2, by omega⟩
    have hne : u0 ≠ u2 := fun h ↦ by
      have := congrArg (fun p : Fin 3 × Fin 2 ↦ p.1.1) h; simp [u0, u2, ladderLeftVert] at this
    let A : Finset (Fin 3 × Fin 2) := {u0, u2}
    have hAL : (A : Set (Fin 3 × Fin 2)) ⊆ ladderLeft 3 := fun x hx ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx
      · exact ladderLeftVert_mem _
      · rw [Finset.mem_singleton.mp hx]; exact ladderLeftVert_mem _
    have hAanti : IsAntichain (fun u v ↦
        (ladderGraph 3).neighborSet u ⊆ (ladderGraph 3).neighborSet v) (A : Set _) := by
      intro x hx y hy hxy hsub
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy
      · exact hxy rfl
      · rw [Finset.mem_singleton.mp hy] at hsub
        have hw0 := hsub (a := ladderRightVert ⟨0, by omega⟩) (by
          rw [mem_neighborSet, ladderGraph_adj_leftVert_rightVert]; dsimp only; omega)
        rw [mem_neighborSet, ladderGraph_adj_leftVert_rightVert] at hw0; dsimp only at hw0; omega
      · rw [Finset.mem_singleton.mp hx] at hsub
        have hw2 := hsub (a := ladderRightVert ⟨2, by omega⟩) (by
          rw [mem_neighborSet, ladderGraph_adj_leftVert_rightVert]; dsimp only; omega)
        rw [mem_neighborSet, ladderGraph_adj_leftVert_rightVert] at hw2; dsimp only at hw2; omega
      · exact hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)
    have h := card_le_neighborhoodWidth hAL hAanti
    rwa [Finset.card_pair hne] at h

/-- For all `n ≥ 4`, `neighborhoodWidth (ladderGraph n) (ladderLeft n) = n - 2`. -/
theorem neighborhoodWidth_ladderLeft_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    neighborhoodWidth (ladderGraph n) (ladderLeft n) = n - 2 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [neighborhoodWidth_eq_vertexAntichainWidth]
    refine csSup_le ⟨0, ∅, by simp, by simp, rfl⟩ ?_
    rintro _ ⟨A, hAL, hAanti, rfl⟩
    let f : A → Fin (n - 2) := fun p ↦
      if h0 : p.1.1.1 = 0 then ⟨0, by omega⟩
      else if h1 : p.1.1.1 = n - 1 then ⟨n - 3, by omega⟩
      else ⟨p.1.1.1 - 1, by have := p.1.1.2; omega⟩
    have hinj : Function.Injective f := by
      intro p q heq; by_contra hne
      have hne' : p.1 ≠ q.1 := fun h ↦ hne (Subtype.ext h)
      have hcolne := col_ne_of_mem_ladderLeft_ne (hAL p.2) (hAL q.2) hne'
      wlog hlt : p.1.1.1 < q.1.1.1 generalizing p q
      · exact this heq.symm (Ne.symm hne) (Ne.symm hne') (Ne.symm hcolne) (by omega)
      have := p.1.1.2; have := q.1.1.2
      have hval : (f p).1 = (f q).1 := congrArg Fin.val heq
      simp only [f] at hval; split_ifs at hval <;> dsimp only at hval <;> try omega
      · exact hAanti p.2 q.2 hne'
          (neighborSet_subset_of_col_zero_one (hAL p.2) (hAL q.2) (by omega) (by omega))
      · exact hAanti q.2 p.2 (Ne.symm hne')
          (neighborSet_subset_of_col_last_pred (hAL q.2) (hAL p.2) (by omega) (by omega))
    simpa using Fintype.card_le_of_injective f hinj
  · let g : Fin (n - 2) → Fin n × Fin 2 := fun t ↦ ladderLeftVert ⟨t.1 + 1, by omega⟩
    have hg_inj : Function.Injective g := fun t₁ t₂ heq ↦
      Fin.ext (by have : t₁.1 + 1 = t₂.1 + 1 := congrArg (·.1.1) heq; omega)
    let A : Finset (Fin n × Fin 2) := Finset.univ.image g
    have hAcard : A.card = n - 2 := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
    have hAL : (A : Set (Fin n × Fin 2)) ⊆ ladderLeft n := fun x hx ↦ by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact ladderLeftVert_mem _
    have hAanti : IsAntichain (fun u v ↦
        (ladderGraph n).neighborSet u ⊆ (ladderGraph n).neighborSet v) (A : Set _) := by
      intro x hx y hy hxy
      obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact not_neighborSet_ladderLeftVert_subset_of_interior (by dsimp only; omega)
        (by dsimp only; omega) (fun h ↦ hxy (congrArg ladderLeftVert h))
    exact hAcard ▸ card_le_neighborhoodWidth hAL hAanti

/-- Exact formula for the Dilworth width of the neighborhood poset on `ladderLeft n` for `n ≥ 1`:
`1` for `n = 1, 2`, `2` for `n = 3`, and `n - 2` for `n ≥ 4`. -/
theorem neighborhoodWidth_ladderLeft {n : ℕ} (hn : 1 ≤ n) :
    neighborhoodWidth (ladderGraph n) (ladderLeft n) = if n = 3 then 2 else max 1 (n - 2) := by
  by_cases h1 : n = 1
  · subst h1; simpa using neighborhoodWidth_ladderLeft_one
  · by_cases h2 : n = 2
    · subst h2; simpa using neighborhoodWidth_ladderLeft_two
    · by_cases h3 : n = 3
      · subst h3; simpa using neighborhoodWidth_ladderLeft_three
      · rw [neighborhoodWidth_ladderLeft_of_four_le (by omega)]; simp [h3]; omega

/-- Exact formula for the Dilworth width of the neighborhood poset on `ladderRight n` for `n ≥ 1`:
`1` for `n = 1, 2`, `2` for `n = 3`, and `n - 2` for `n ≥ 4`. -/
theorem neighborhoodWidth_ladderRight {n : ℕ} (hn : 1 ≤ n) :
    neighborhoodWidth (ladderGraph n) (ladderRight n) = if n = 3 then 2 else max 1 (n - 2) := by
  rw [neighborhoodWidth_ladderRight_eq_ladderLeft, neighborhoodWidth_ladderLeft hn]

/-- For every `n ≥ 2`, the neighborhood-poset width of `ladderGraph n` on `ladderLeft n` is
strictly less than `n`. -/
theorem neighborhoodWidth_ladderLeft_lt {n : ℕ} (hn : 2 ≤ n) :
    neighborhoodWidth (ladderGraph n) (ladderLeft n) < n := by
  rw [neighborhoodWidth_ladderLeft (by omega)]; split_ifs <;> omega

/-- For every `n ≥ 2`, the neighborhood-poset width of `ladderGraph n` on `ladderRight n` is
strictly less than `n`. -/
theorem neighborhoodWidth_ladderRight_lt {n : ℕ} (hn : 2 ≤ n) :
    neighborhoodWidth (ladderGraph n) (ladderRight n) < n := by
  rw [neighborhoodWidth_ladderRight_eq_ladderLeft]; exact neighborhoodWidth_ladderLeft_lt hn

end DilworthWidth

/-! ### 4. Bounds Corollary (`cor:fp-ladder-lb`) -/

section LadderBounds

/-- For all `n ≥ 1`, `(n + 1) / 2 ≤ ferrersPartitionNum (ladderGraph n) ≤ n`, proved from the
induced-matching lower bound and the neighborhood-poset upper bound via
`neighborhoodWidth_ladderLeft_le`. -/
theorem ferrersPartitionNum_ladderGraph_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n + 1) / 2 ≤ ferrersPartitionNum (ladderGraph n) ∧
      ferrersPartitionNum (ladderGraph n) ≤ n :=
  ⟨(inducedMatchingNumber_ladderGraph hn) ▸
      inducedMatchingNumber_le_ferrersPartitionNum (ladderGraph n),
   (ferrersPartitionNum_le_neighborhoodWidth
      (isBipartiteWith_ladderGraph n) (ladderLeft_union_ladderRight n)
      (ladderLeft_nonempty hn)).trans (neighborhoodWidth_ladderLeft_le n)⟩

/-- Real ceiling form of the ladder bounds: for `1 ≤ n`,
`⌈(n : ℝ) / 2⌉₊ ≤ ferrersPartitionNum (ladderGraph n) ≤ n`. -/
theorem ferrersPartitionNum_ladderGraph_bounds_ceil {n : ℕ} (hn : 1 ≤ n) :
    ⌈(n : ℝ) / 2⌉₊ ≤ ferrersPartitionNum (ladderGraph n) ∧
      ferrersPartitionNum (ladderGraph n) ≤ n := by
  rw [ceil_div_two_eq]; exact ferrersPartitionNum_ladderGraph_bounds hn

/-- Ceiling-division form of the ladder bounds: for `1 ≤ n`,
`n ⌈/⌉ 2 ≤ ferrersPartitionNum (ladderGraph n) ≤ n`. -/
theorem ferrersPartitionNum_ladderGraph_bounds_ceilDiv {n : ℕ} (hn : 1 ≤ n) :
    n ⌈/⌉ 2 ≤ ferrersPartitionNum (ladderGraph n) ∧
      ferrersPartitionNum (ladderGraph n) ≤ n := by
  rw [ceilDiv_two_eq]; exact ferrersPartitionNum_ladderGraph_bounds hn

end LadderBounds

/-! ### 5. Exact Value `fp(L_n) = ⌈n/2⌉` and Two-"P" Decomposition of `L₄` (Remark 13) -/

section ExactFerrersPartition

private def ladderPrefixSubgraph (n : ℕ) : SimpleGraph (Fin (n + 2) × Fin 2) where
  Adj u v := (ladderGraph (n + 2)).Adj u v ∧ (u.1.1 < 2 ∨ v.1.1 < 2)
  symm := ⟨fun _ _ ⟨hadj, hcol⟩ ↦ ⟨hadj.symm, hcol.symm⟩⟩
  loopless := ⟨fun _ ⟨hadj, _⟩ ↦ (ladderGraph (n + 2)).loopless.irrefl _ hadj⟩

private def ladderSuffixSubgraph (n : ℕ) : SimpleGraph (Fin (n + 2) × Fin 2) where
  Adj u v := (ladderGraph (n + 2)).Adj u v ∧ 2 ≤ u.1.1 ∧ 2 ≤ v.1.1
  symm := ⟨fun _ _ ⟨hadj, hu, hv⟩ ↦ ⟨hadj.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hadj, _⟩ ↦ (ladderGraph (n + 2)).loopless.irrefl _ hadj⟩

private lemma isChainGraph_ladderPrefixSubgraph (n : ℕ) :
    (ladderPrefixSubgraph n).IsChainGraph := by
  have hbip : (ladderPrefixSubgraph n).IsBipartiteWith
      (ladderLeft (n + 2)) (ladderRight (n + 2)) :=
    ⟨(isBipartiteWith_ladderGraph (n + 2)).disjoint, fun _ _ h ↦
      (isBipartiteWith_ladderGraph (n + 2)).mem_of_adj h.1⟩
  rw [isChainGraph_iff_nested_left_of_isBipartiteWith hbip (ladderLeft_union_ladderRight (n + 2))]
  let rank : Fin (n + 2) × Fin 2 → ℕ := fun p ↦
    if p.1.1 = 1 then 3 else if p.1.1 = 0 then 2 else if p.1.1 = 2 then 1 else 0
  have hmono : ∀ p q : Fin (n + 2) × Fin 2,
      p ∈ ladderLeft (n + 2) → q ∈ ladderLeft (n + 2) → rank p ≤ rank q →
        (ladderPrefixSubgraph n).neighborSet p ⊆ (ladderPrefixSubgraph n).neighborSet q := by
    intro p q hp hq hr z hz
    have hzR : z ∈ ladderRight (n + 2) := hbip.mem_of_mem_adj hp hz
    rcases hz with ⟨hadj, hcol⟩
    rw [ladderGraph_adj_iff_col_of_mem hp hzR] at hadj
    refine ⟨(ladderGraph_adj_iff_col_of_mem hq hzR).mpr ?_, ?_⟩ <;>
      · simp only [rank] at hr; split_ifs at hr <;> omega
  intro u₁ hu₁ u₂ hu₂
  exact (le_total (rank u₁) (rank u₂)).imp (hmono u₁ u₂ hu₁ hu₂) (hmono u₂ u₁ hu₂ hu₁)

/-- `ladderGraph 1` (a single edge `K₂`) is a chain (Ferrers) graph. -/
theorem isChainGraph_ladderGraph_one : (ladderGraph 1).IsChainGraph := by
  rw [isChainGraph_iff_nested_left_of_isBipartiteWith
    (isBipartiteWith_ladderGraph 1) (ladderLeft_union_ladderRight 1)]
  intro u₁ hu₁ u₂ hu₂
  have hEq : u₁ = u₂ := by
    rw [eq_ladderLeftVert_of_mem hu₁, eq_ladderLeftVert_of_mem hu₂]
    exact congrArg ladderLeftVert (Subsingleton.elim _ _)
  exact Or.inl (hEq ▸ Set.Subset.rfl)

/-- `ladderGraph 2` (`C₄ ≃ K₂,₂`) is a chain (Ferrers) graph. -/
theorem isChainGraph_ladderGraph_two : (ladderGraph 2).IsChainGraph := by
  have hEq : ladderGraph 2 = ladderPrefixSubgraph 0 := by
    ext u v; simp only [ladderPrefixSubgraph, iff_self_and]; exact fun _ ↦ Or.inl u.1.2
  rw [hEq]; exact isChainGraph_ladderPrefixSubgraph 0

/-- `ferrersPartitionNum (ladderGraph 1) = 1`. -/
theorem ferrersPartitionNum_ladderGraph_one : ferrersPartitionNum (ladderGraph 1) = 1 :=
  ferrersPartitionNum_eq_one_iff.mpr isChainGraph_ladderGraph_one

/-- `ferrersPartitionNum (ladderGraph 2) = 1`. -/
theorem ferrersPartitionNum_ladderGraph_two : ferrersPartitionNum (ladderGraph 2) = 1 :=
  ferrersPartitionNum_eq_one_iff.mpr isChainGraph_ladderGraph_two

private def ladderSuffixSubgraphIso (n : ℕ) :
    ladderSuffixSubgraph n ≃g (⊥ : SimpleGraph (Fin 2 × Fin 2)) ⊕g ladderGraph n where
  toEquiv :=
    { toFun := fun p ↦ if h : p.1.1 < 2 then Sum.inl (⟨p.1.1, h⟩, p.2)
        else Sum.inr (⟨p.1.1 - 2, by have := p.1.2; omega⟩, p.2)
      invFun := fun
        | Sum.inl p => (⟨p.1.1, by omega⟩, p.2)
        | Sum.inr p => (⟨p.1.1 + 2, by omega⟩, p.2)
      left_inv := fun p ↦ by
        dsimp only; split_ifs with h
        · exact Prod.ext (Fin.ext rfl) rfl
        · exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
      right_inv := fun
        | Sum.inl p => by dsimp only; simp [p.1.2]
        | Sum.inr p => by
          dsimp only; split_ifs with h
          · omega
          · exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp only; omega)) rfl) }
  map_rel_iff' := fun {u v} ↦ by
    dsimp only [Equiv.coe_fn_mk]
    split_ifs with hu hv hv <;> try (simp [ladderSuffixSubgraph, *]; done)
    simp only [sum_adj_inr, ladderSuffixSubgraph, ladderGraph_adj, Fin.ext_iff]
    exact ⟨fun h ↦ ⟨h.imp (fun ⟨_, r⟩ ↦ ⟨by omega, r⟩) (fun ⟨r, _⟩ ↦ ⟨r, by omega⟩),
        by omega, by omega⟩,
      fun ⟨h, _, _⟩ ↦ h.imp (fun ⟨_, r⟩ ↦ ⟨by omega, r⟩) (fun ⟨r, _⟩ ↦ ⟨r, by omega⟩)⟩

private lemma hasFerrersPartition_bot_sum {A B : Type*} {G : SimpleGraph B} {k : ℕ}
    (hk : HasFerrersPartition G k) :
    HasFerrersPartition ((⊥ : SimpleGraph A) ⊕g G) k := by
  obtain ⟨hk_pos, H, hle, hchain, hdisj, hsup⟩ := hk
  refine hasFerrersPartition_of_edgePartition hk_pos (fun i ↦ (⊥ : SimpleGraph A) ⊕g H i)
    (fun i x y hxy ↦ ?_) (fun i ↦ (isChainGraph_bot_sum_iff A).mpr (hchain i))
    (fun i j hij x y ⟨h1, h2⟩ ↦ ?_) (fun x y hxy ↦ ?_)
  · rcases x with _ | b <;> rcases y with _ | b' <;> simp only [sum_adj, bot_adj] at hxy ⊢
    exact hle i hxy
  · rcases x with _ | b <;> rcases y with _ | b' <;> simp only [sum_adj, bot_adj] at h1 h2
    have hd := Set.disjoint_left.mp (hdisj hij); exact hd (a := s(b, b')) h1 h2
  · rcases x with _ | b <;> rcases y with _ | b' <;> simp only [sum_adj, bot_adj] at hxy ⊢
    rw [← hsup, iSup_adj] at hxy; exact hxy

private lemma hasFerrersPartition_ladderGraph_add_two {n k : ℕ}
    (hk : HasFerrersPartition (ladderGraph n) k) :
    HasFerrersPartition (ladderGraph (n + 2)) (k + 1) := by
  obtain ⟨_, K, hKle, hKchain, hKdisj, hKsup⟩ :=
    (hasFerrersPartition_congr (ladderSuffixSubgraphIso n) k).mpr (hasFerrersPartition_bot_sum hk)
  let P : Fin (k + 1) → SimpleGraph (Fin (n + 2) × Fin 2) := Fin.cases (ladderPrefixSubgraph n) K
  refine hasFerrersPartition_of_edgePartition (Nat.succ_pos k) P
    (Fin.cases (fun _ _ h ↦ h.1) (fun j _ _ h ↦ (hKle j h).1))
    (Fin.cases (isChainGraph_ladderPrefixSubgraph n) hKchain) ?_ ?_
  · intro i j hij u v ⟨h1, h2⟩
    induction i using Fin.cases with
    | zero => induction j using Fin.cases with
      | zero => exact hij rfl
      | succ j' =>
        have h1' : (ladderPrefixSubgraph n).Adj u v := h1
        have h2' : (ladderSuffixSubgraph n).Adj u v := hKle j' h2
        rcases h1'.2 with hu | hv <;> have := h2'.2 <;> omega
    | succ i' => induction j using Fin.cases with
      | zero =>
        have h1' : (ladderSuffixSubgraph n).Adj u v := hKle i' h1
        have h2' : (ladderPrefixSubgraph n).Adj u v := h2
        rcases h2'.2 with hu | hv <;> have := h1'.2 <;> omega
      | succ j' =>
        have hd := Set.disjoint_left.mp (hKdisj fun h ↦ hij (congrArg Fin.succ h))
        exact hd (a := s(u, v)) h1 h2
  · intro u v huv
    by_cases hcol : u.1.1 < 2 ∨ v.1.1 < 2
    · exact ⟨0, huv, hcol⟩
    · have hs : (ladderSuffixSubgraph n).Adj u v := ⟨huv, by omega, by omega⟩
      rw [← hKsup, iSup_adj] at hs; obtain ⟨j, hj⟩ := hs; exact ⟨j.succ, hj⟩

/-- Every ladder graph `ladderGraph n` (`1 ≤ n`) admits an explicit Ferrers partition of size
`(n + 1) / 2`. -/
theorem hasFerrersPartition_ladderGraph {n : ℕ} (hn : 1 ≤ n) :
    HasFerrersPartition (ladderGraph n) ((n + 1) / 2) := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h1 : m = 1
    · subst h1; exact ferrersPartitionNum_le_iff.mp ferrersPartitionNum_ladderGraph_one.le
    · by_cases h2 : m = 2
      · subst h2; exact ferrersPartitionNum_le_iff.mp ferrersPartitionNum_ladderGraph_two.le
      · have hstep := hasFerrersPartition_ladderGraph_add_two (ih (m - 2) (by omega) (by omega))
        have heq1 : m - 2 + 2 = m := by omega
        have heq2 : (m - 2 + 1) / 2 + 1 = (m + 1) / 2 := by omega
        rw [heq1, heq2] at hstep; exact hstep

/-- Exact Ferrers partition number of ladders: for every `n ≥ 1`,
`ferrersPartitionNum (ladderGraph n)` attains the induced-matching lower bound `(n + 1) / 2`. -/
theorem ferrersPartitionNum_ladderGraph {n : ℕ} (hn : 1 ≤ n) :
    ferrersPartitionNum (ladderGraph n) = (n + 1) / 2 :=
  le_antisymm (ferrersPartitionNum_le_iff.mpr (hasFerrersPartition_ladderGraph hn))
    (ferrersPartitionNum_ladderGraph_bounds hn).1

/-- Real ceiling form: for `1 ≤ n`, `ferrersPartitionNum (ladderGraph n) = ⌈(n : ℝ) / 2⌉₊`. -/
theorem ferrersPartitionNum_ladderGraph_ceil {n : ℕ} (hn : 1 ≤ n) :
    ferrersPartitionNum (ladderGraph n) = ⌈(n : ℝ) / 2⌉₊ := by
  rw [ferrersPartitionNum_ladderGraph hn, ceil_div_two_eq]

/-- Ceiling-division form: for `1 ≤ n`, `ferrersPartitionNum (ladderGraph n) = n ⌈/⌉ 2`. -/
theorem ferrersPartitionNum_ladderGraph_ceilDiv {n : ℕ} (hn : 1 ≤ n) :
    ferrersPartitionNum (ladderGraph n) = n ⌈/⌉ 2 := by
  rw [ferrersPartitionNum_ladderGraph hn, ceilDiv_two_eq]

/-- The first letter-"P" subgraph of `ladderGraph 4`: the left 4-cycle on columns `{0, 1}` together
with the top-rail pendant edge `(1, 0) - (2, 0)`. -/
def ladderFourPPlus : SimpleGraph (Fin 4 × Fin 2) where
  Adj u v := (ladderGraph 4).Adj u v ∧
    ((u.1.1 < 2 ∧ v.1.1 < 2) ∨ (u.2 = 0 ∧ v.2 = 0 ∧ (u.1.1 = 1 ∨ v.1.1 = 1)))
  symm := ⟨fun _ _ ⟨h, c⟩ ↦ ⟨h.symm, c.imp (fun ⟨a, b⟩ ↦ ⟨b, a⟩) (fun ⟨a, b, d⟩ ↦ ⟨b, a, d.symm⟩)⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ (ladderGraph 4).loopless.irrefl _ h⟩

/-- The second letter-"P" subgraph of `ladderGraph 4`: the right 4-cycle on columns `{2, 3}`
together with the bottom-rail pendant edge `(1, 1) - (2, 1)`. -/
def ladderFourPMinus : SimpleGraph (Fin 4 × Fin 2) where
  Adj u v := (ladderGraph 4).Adj u v ∧
    ((2 ≤ u.1.1 ∧ 2 ≤ v.1.1) ∨ (u.2 = 1 ∧ v.2 = 1 ∧ (u.1.1 = 2 ∨ v.1.1 = 2)))
  symm := ⟨fun _ _ ⟨h, c⟩ ↦ ⟨h.symm, c.imp (fun ⟨a, b⟩ ↦ ⟨b, a⟩) (fun ⟨a, b, d⟩ ↦ ⟨b, a, d.symm⟩)⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ (ladderGraph 4).loopless.irrefl _ h⟩

@[simp, grind =]
lemma ladderFourPPlus_adj {u v : Fin 4 × Fin 2} :
    ladderFourPPlus.Adj u v ↔ (ladderGraph 4).Adj u v ∧
      ((u.1.1 < 2 ∧ v.1.1 < 2) ∨ (u.2 = 0 ∧ v.2 = 0 ∧ (u.1.1 = 1 ∨ v.1.1 = 1))) := Iff.rfl

@[simp, grind =]
lemma ladderFourPMinus_adj {u v : Fin 4 × Fin 2} :
    ladderFourPMinus.Adj u v ↔ (ladderGraph 4).Adj u v ∧
      ((2 ≤ u.1.1 ∧ 2 ≤ v.1.1) ∨ (u.2 = 1 ∧ v.2 = 1 ∧ (u.1.1 = 2 ∨ v.1.1 = 2))) := Iff.rfl

/-- `ladderFourPPlus` is a spanning subgraph of `ladderGraph 4`. -/
theorem ladderFourPPlus_le : ladderFourPPlus ≤ ladderGraph 4 := fun _ _ h ↦ h.1

/-- `ladderFourPMinus` is a spanning subgraph of `ladderGraph 4`. -/
theorem ladderFourPMinus_le : ladderFourPMinus ≤ ladderGraph 4 := fun _ _ h ↦ h.1

/-- 180° rotational symmetry isomorphism `(i, r) ↦ (i.rev, r.rev)` mapping `ladderFourPPlus` onto
`ladderFourPMinus`. -/
def ladderFourPPlusIsoPMinus : ladderFourPPlus ≃g ladderFourPMinus where
  toEquiv := ⟨fun p ↦ (p.1.rev, p.2.rev), fun p ↦ (p.1.rev, p.2.rev),
    fun p ↦ Prod.ext (Fin.rev_rev p.1) (Fin.rev_rev p.2),
    fun p ↦ Prod.ext (Fin.rev_rev p.1) (Fin.rev_rev p.2)⟩
  map_rel_iff' := fun {u v} ↦ by
    simp only [Equiv.coe_fn_mk, ladderFourPMinus_adj, ladderFourPPlus_adj, ladderGraph_adj,
      Fin.val_rev, Fin.ext_iff, ne_eq]
    have := u.1.2; have := v.1.2; have := u.2.2; have := v.2.2
    have h01 : (0 : Fin 2).1 = 0 := rfl; have h11 : (1 : Fin 2).1 = 1 := rfl
    constructor <;> rintro ⟨hadj, h⟩ <;>
      exact ⟨hadj.imp (fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩) (fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩),
        h.imp (fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩) (fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega, by omega⟩)⟩

/-- The first letter-"P" subgraph `ladderFourPPlus` is a chain (Ferrers) graph. -/
theorem isChainGraph_ladderFourPPlus : ladderFourPPlus.IsChainGraph := by
  have hbip : ladderFourPPlus.IsBipartiteWith (ladderLeft 4) (ladderRight 4) :=
    ⟨(isBipartiteWith_ladderGraph 4).disjoint, fun _ _ h ↦
      (isBipartiteWith_ladderGraph 4).mem_of_adj h.1⟩
  rw [isChainGraph_iff_nested_left_of_isBipartiteWith hbip (ladderLeft_union_ladderRight 4)]
  let rank : Fin 4 × Fin 2 → ℕ := fun p ↦ if p.1.1 < 2 then 2 else if p.1.1 = 2 then 1 else 0
  have hmono : ∀ p q : Fin 4 × Fin 2, p ∈ ladderLeft 4 → q ∈ ladderLeft 4 → rank p ≤ rank q →
      ladderFourPPlus.neighborSet p ⊆ ladderFourPPlus.neighborSet q := by
    intro p q hp hq hr z hz
    have hzR : z ∈ ladderRight 4 := hbip.mem_of_mem_adj hp hz
    rcases hz with ⟨hadj, hcond⟩
    rw [ladderGraph_adj_iff_col_of_mem hp hzR] at hadj
    have hp2 : p.2.1 = p.1.1 % 2 := congrArg (·.2.1) (eq_ladderLeftVert_of_mem hp)
    have hq2 : q.2.1 = q.1.1 % 2 := congrArg (·.2.1) (eq_ladderLeftVert_of_mem hq)
    have hz2 : z.2.1 = (z.1.1 + 1) % 2 := congrArg (·.2.1) (eq_ladderRightVert_of_mem hzR)
    have hcond' : (p.1.1 < 2 ∧ z.1.1 < 2) ∨
        (p.2.1 = 0 ∧ z.2.1 = 0 ∧ (p.1.1 = 1 ∨ z.1.1 = 1)) :=
      hcond.imp id fun ⟨h1, h2, h3⟩ ↦ ⟨congrArg Fin.val h1, congrArg Fin.val h2, h3⟩
    have := p.1.2; have := q.1.2; have := z.1.2
    simp only [rank] at hr
    refine ⟨(ladderGraph_adj_iff_col_of_mem hq hzR).mpr (by split_ifs at hr <;> omega), ?_⟩
    by_cases hqlt : q.1.1 < 2
    · exact Or.inl (by split_ifs at hr <;> omega)
    · have : q.2.1 = 0 ∧ z.2.1 = 0 ∧ (q.1.1 = 1 ∨ z.1.1 = 1) := by split_ifs at hr <;> omega
      exact Or.inr ⟨Fin.ext this.1, Fin.ext this.2.1, this.2.2⟩
  intro u₁ hu₁ u₂ hu₂
  exact (le_total (rank u₁) (rank u₂)).imp (hmono u₁ u₂ hu₁ hu₂) (hmono u₂ u₁ hu₂ hu₁)

/-- The second letter-"P" subgraph `ladderFourPMinus` is a chain (Ferrers) graph. -/
theorem isChainGraph_ladderFourPMinus : ladderFourPMinus.IsChainGraph :=
  ladderFourPPlusIsoPMinus.isChainGraph_iff.mp isChainGraph_ladderFourPPlus

/-- `ladderFourPPlus` and `ladderFourPMinus` are edge-disjoint. -/
theorem disjoint_edgeSet_ladderFourPPlus_ladderFourPMinus :
    Disjoint ladderFourPPlus.edgeSet ladderFourPMinus.edgeSet := by
  refine Set.disjoint_left.mpr fun e h₁ h₂ ↦ ?_
  induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet, ladderFourPPlus_adj] at h₁
    rw [mem_edgeSet, ladderFourPMinus_adj] at h₂
    rcases h₁.2 with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rcases h₂.2 with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega

/-- The two letter-"P" subgraphs cover all edges of `ladderGraph 4`. -/
theorem ladderFourPPlus_sup_ladderFourPMinus :
    ladderFourPPlus ⊔ ladderFourPMinus = ladderGraph 4 := by
  ext u v
  simp only [sup_adj, ladderFourPPlus_adj, ladderFourPMinus_adj]
  refine ⟨fun h ↦ h.elim And.left And.left, fun huv ↦ ?_⟩
  by_cases hlt : u.1.1 < 2 ∧ v.1.1 < 2
  · exact Or.inl ⟨huv, Or.inl hlt⟩
  · by_cases hge : 2 ≤ u.1.1 ∧ 2 ≤ v.1.1
    · exact Or.inr ⟨huv, Or.inl hge⟩
    · have huv' := ladderGraph_adj.mp huv; have := u.2.2
      rcases huv' with ⟨hcol, hrow⟩ | ⟨_, hcol⟩
      · by_cases hr0 : u.2 = 0
        · exact Or.inl ⟨huv, Or.inr ⟨hr0, hrow.symm.trans hr0, by omega⟩⟩
        · have hr1 : u.2 = 1 := Fin.ext (by have : u.2.1 ≠ 0 := fun h ↦ hr0 (Fin.ext h); omega)
          exact Or.inr ⟨huv, Or.inr ⟨hr1, hrow.symm.trans hr1, by omega⟩⟩
      · have : u.1.1 = v.1.1 := congrArg Fin.val hcol; omega

/-- Explicit 2-part Ferrers partition of `ladderGraph 4` into the two letter-"P" subgraphs
`ladderFourPPlus` and `ladderFourPMinus`. -/
theorem hasFerrersPartition_ladderGraph_four_twoP :
    HasFerrersPartition (ladderGraph 4) 2 := by
  let H : Fin 2 → SimpleGraph (Fin 4 × Fin 2) := ![ladderFourPPlus, ladderFourPMinus]
  refine hasFerrersPartition_of_edgePartition (by omega) H
    (fun i ↦ by fin_cases i; exacts [ladderFourPPlus_le, ladderFourPMinus_le])
    (fun i ↦ by fin_cases i; exacts [isChainGraph_ladderFourPPlus, isChainGraph_ladderFourPMinus])
    (fun i j hij u v ⟨h1, h2⟩ ↦ ?_) (fun u v huv ↦ ?_)
  · have hd := Set.disjoint_left.mp disjoint_edgeSet_ladderFourPPlus_ladderFourPMinus
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact hd (a := s(u, v)) h1 h2
    · exact hd (a := s(u, v)) h2 h1
    · exact hij rfl
  · rw [← ladderFourPPlus_sup_ladderFourPMinus, sup_adj] at huv
    exact huv.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)

/-- Exact Ferrers partition number on the 8-vertex ladder:
`ferrersPartitionNum (ladderGraph 4) = 2`. -/
theorem ferrersPartitionNum_ladderGraph_four : ferrersPartitionNum (ladderGraph 4) = 2 :=
  le_antisymm (ferrersPartitionNum_le_iff.mpr hasFerrersPartition_ladderGraph_four_twoP)
    (by have hlb := (ferrersPartitionNum_ladderGraph_bounds (n := 4) (by omega)).1; omega)

end ExactFerrersPartition

end Papers.arxiv_2603_00593
