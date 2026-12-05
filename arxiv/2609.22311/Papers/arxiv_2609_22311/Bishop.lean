module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Artem Pyatkin, "On the
   representation number of chessboard graphs", arXiv:2609.22311,
   https://arxiv.org/abs/2609.22311. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22311.Defs

import PaperLib.Combinatorics.WordRepresentable.Characterization
import PaperLib.Combinatorics.WordRepresentable.Orientation
import PaperLib.Combinatorics.WordRepresentable.Uniformization

/-!
# Bishop Graphs: Word-Representability and Representation Numbers

This module formalizes the bishop-graph results of Kitaev and Pyatkin,
*On the representation number of chessboard graphs* (`arXiv:2609.22311`):

- Parity color-class decomposition of $\mathrm{Bishop}_{m,n}$ (`bishopEvenSet`,
  `bishopGraph_no_edge_between_parity`) and induced embeddings of each color component into
  $\mathrm{Rook}_{n,n}$ for $m \le n$ (`bishopToRookCell`, `bishopEvenEmbeddingRook`,
  `bishopOddEmbeddingRook`), establishing word-representability and finiteness of
  $\mathcal{R}(\mathrm{Bishop}_{m,n})$ for all $m, n \ge 0$
  (`bishopGraph_rectBoard_isWordRepresentable`, `repNumENat_bishopGraph_ne_top`).
- Lower and upper rook-graph bounds on $\mathcal{R}(\mathrm{Bishop}_{m,n})$ for $2 \le m \le n$
  (`bishopLowerLeftEmbedding`, `bishopLowerRightEmbedding`, `bishop_bounds_lower_left`,
  `bishop_bounds_lower_right`, `bishop_bounds_upper`, `bishop_bounds`), together with a
  counterexample showing that $\mathrm{Bishop}_{2,2}$ itself does not embed as an induced subgraph
  of $\mathrm{Rook}_{2,2}$ (`bishopGraph_two_two_not_embedding_rookGraph_two_two`).
- Exact small values $\mathcal{R}(\mathrm{Bishop}_{1,1}) = 1$ (`repNumENat_bishopGraph_one_one`),
  $\mathcal{R}(\mathrm{Bishop}_{1,n}) = \mathcal{R}(\mathrm{Bishop}_{n,1}) = 2$ ($n \ge 2$,
  `isKWordRepresentable_two_bishopGraph_one_n`, `repNumENat_bishopGraph_one_n`,
  `repNumENat_bishopGraph_m_one`), and $\mathcal{R}(\mathrm{Bishop}_{2,n}) =
  \mathcal{R}(\mathrm{Bishop}_{n,2}) = 2$ ($n \ge 2$, `bishopEvenIsoPathGraph`,
  `bishopOddIsoPathGraph`, `isKWordRepresentable_two_bishopGraph_two_n`,
  `repNumENat_bishopGraph_two_n`, `repNumENat_bishopGraph_m_two`).
- Recursive two-step insertion proof that $\mathrm{Bishop}_{3,n}$ is $2$-word-representable for
  all $n \ge 3$ (`bishop_3n_isKWordRepresentable_two`), giving
  $\mathcal{R}(\mathrm{Bishop}_{3,n}) = \mathcal{R}(\mathrm{Bishop}_{n,3}) = 2$ for all $n \ge 1$
  (`repNumENat_bishopGraph_three_n`, `repNumENat_bishopGraph_n_three`).
- Non-$2$-word-representability of $\mathrm{Bishop}_{4,4}$ via an induced triangular prism
  (`not_isKWordRepresentable_two_bishopGraph_four_four`,
  `not_isKWordRepresentable_two_bishopGraph`),
  giving $\mathcal{R}(\mathrm{Bishop}_{m,n}) \ge 3$ for all $m, n \ge 4$
  (`three_le_repNumENat_bishopGraph`).
-/

public section

namespace Papers.arxiv_2609_22311

open Combinatorics.Chessboard SimpleGraph

/-! ### Parity color classes and rook-graph embeddings -/

/-- Even-parity (light-square) color class `{u | (u.1.1 + u.1.2) % 2 = 0}` of `rectBoard m n`. -/
def bishopEvenSet (m n : ℕ) : Set (rectBoard m n) :=
  {u | (u.1.1 + u.1.2) % 2 = 0}

/-- No bishop edge crosses between the two parity color classes of `rectBoard m n`. -/
theorem bishopGraph_no_edge_between_parity (m n : ℕ) :
    ∀ u ∈ bishopEvenSet m n, ∀ v ∉ bishopEvenSet m n,
      ¬ (bishopGraph (rectBoard m n)).Adj u v := by
  intro u hu v hv hadj
  have hu' : (u.1.1 + u.1.2) % 2 = 0 := hu
  have hv' : (v.1.1 + v.1.2) % 2 ≠ 0 := hv
  rw [bishopGraph_adj, bishopAdj_iff_sub_or_add] at hadj
  omega

/-- Diagonal-coordinate map sending a square `(i, j)` of `rectBoard m n` (`m ≤ n`) to
`((i + j) / 2, (i - j + n + 1) / 2)` in `rectBoard n n`. -/
def bishopToRookCell {m n : ℕ} (hmn : m ≤ n) (u : rectBoard m n) : rectBoard n n :=
  ⟨((u.1.1 + u.1.2) / 2, (u.1.1 - u.1.2 + (n : ℤ) + 1) / 2), by
    have hu := mem_rectBoard_iff.mp u.2
    rw [mem_rectBoard_iff]
    omega⟩

@[simp] lemma bishopToRookCell_apply {m n : ℕ} (hmn : m ≤ n) (u : rectBoard m n) :
    (bishopToRookCell hmn u : ℤ × ℤ) =
      ((u.1.1 + u.1.2) / 2, (u.1.1 - u.1.2 + (n : ℤ) + 1) / 2) := by
  rfl

private lemma bishopToRookCell_inj_of_same_parity {m n : ℕ} (hmn : m ≤ n)
    {u v : rectBoard m n} (hp : (u.1.1 + u.1.2) % 2 = (v.1.1 + v.1.2) % 2)
    (heq : bishopToRookCell hmn u = bishopToRookCell hmn v) : u = v := by
  have hval := congrArg Subtype.val heq
  simp only [bishopToRookCell_apply, Prod.mk.injEq] at hval
  apply Subtype.ext
  ext <;> omega

private lemma bishopToRookCell_adj_iff_of_same_parity {m n : ℕ} (hmn : m ≤ n)
    {u v : rectBoard m n} (hp : (u.1.1 + u.1.2) % 2 = (v.1.1 + v.1.2) % 2) :
    (rookGraph (rectBoard n n)).Adj (bishopToRookCell hmn u) (bishopToRookCell hmn v) ↔
      (bishopGraph (rectBoard m n)).Adj u v := by
  rw [rookGraph_adj, rookAdj_def, bishopGraph_adj, bishopAdj_iff_sub_or_add]
  simp only [bishopToRookCell_apply, ne_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨hne, h1 | h2⟩
    · refine ⟨fun h ↦ hne ?_, Or.inr (by omega)⟩
      rw [h]
      exact ⟨rfl, rfl⟩
    · refine ⟨fun h ↦ hne ?_, Or.inl (by omega)⟩
      rw [h]
      exact ⟨rfl, rfl⟩
  · rintro ⟨hne, h1 | h2⟩
    · refine ⟨fun h ↦ hne (Prod.ext (by omega) (by omega)), Or.inr (by omega)⟩
    · refine ⟨fun h ↦ hne (Prod.ext (by omega) (by omega)), Or.inl (by omega)⟩

/-- Induced graph embedding of the even-parity component of $\mathrm{Bishop}_{m,n}$ into
$\mathrm{Rook}_{n,n}$ when $m \le n$. -/
def bishopEvenEmbeddingRook {m n : ℕ} (hmn : m ≤ n) :
    (bishopGraph (rectBoard m n)).induce (bishopEvenSet m n) ↪g rookGraph (rectBoard n n) where
  toFun u := bishopToRookCell hmn u.1
  inj' u v h := Subtype.ext (bishopToRookCell_inj_of_same_parity hmn
    (by have hu : (u.1.1.1 + u.1.1.2) % 2 = 0 := u.2
        have hv : (v.1.1.1 + v.1.1.2) % 2 = 0 := v.2
        omega)
    h)
  map_rel_iff' {u v} := by
    rw [comap_adj]
    exact bishopToRookCell_adj_iff_of_same_parity hmn
      (by have hu : (u.1.1.1 + u.1.1.2) % 2 = 0 := u.2
          have hv : (v.1.1.1 + v.1.1.2) % 2 = 0 := v.2
          omega)

/-- Induced graph embedding of the odd-parity component of $\mathrm{Bishop}_{m,n}$ into
$\mathrm{Rook}_{n,n}$ when $m \le n$. -/
def bishopOddEmbeddingRook {m n : ℕ} (hmn : m ≤ n) :
    (bishopGraph (rectBoard m n)).induce (bishopEvenSet m n)ᶜ ↪g rookGraph (rectBoard n n) where
  toFun u := bishopToRookCell hmn u.1
  inj' u v h := Subtype.ext (bishopToRookCell_inj_of_same_parity hmn
    (by have hu : (u.1.1.1 + u.1.1.2) % 2 ≠ 0 := u.2
        have hv : (v.1.1.1 + v.1.1.2) % 2 ≠ 0 := v.2
        omega)
    h)
  map_rel_iff' {u v} := by
    rw [comap_adj]
    exact bishopToRookCell_adj_iff_of_same_parity hmn
      (by have hu : (u.1.1.1 + u.1.1.2) % 2 ≠ 0 := u.2
          have hv : (v.1.1.1 + v.1.1.2) % 2 ≠ 0 := v.2
          omega)

private lemma rookGraph_square_isWordRepresentable (n : ℕ) :
    (rookGraph (rectBoard n n)).IsWordRepresentable := by
  have e : rookGraph (rectBoard n n) ≃g (completeBipartiteGraph (Fin n) (Fin n)).lineGraph :=
    (rookGraphRectIso n n).trans (completeBipartiteGraphLineGraphIso (Fin n) (Fin n)).symm
  exact e.isWordRepresentable_iff.mpr (completeBipartiteGraph_lineGraph_isWordRepresentable _ _)

/-- Every rectangular bishop graph $\mathrm{Bishop}_{m,n}$ is word-representable. -/
theorem bishopGraph_rectBoard_isWordRepresentable (m n : ℕ) :
    (bishopGraph (rectBoard m n)).IsWordRepresentable := by
  let N := max m n
  obtain ⟨k, hk⟩ := rookGraph_square_isWordRepresentable N
  have hk2 : (rookGraph (rectBoard N N)).IsKWordRepresentable (max k 2) :=
    hk.mono (Nat.le_max_left k 2)
  have heven : ((bishopGraph (rectBoard N N)).induce (bishopEvenSet N N)).IsKWordRepresentable
      (max k 2) :=
    hk2.of_embedding (bishopEvenEmbeddingRook le_rfl)
  have hodd : ((bishopGraph (rectBoard N N)).induce (bishopEvenSet N N)ᶜ).IsKWordRepresentable
      (max k 2) :=
    hk2.of_embedding (bishopOddEmbeddingRook le_rfl)
  have hNN : (bishopGraph (rectBoard N N)).IsKWordRepresentable (max k 2) :=
    SimpleGraph.IsKWordRepresentable.of_partition (bishopEvenSet N N)
      (bishopGraph_no_edge_between_parity N N) (Nat.le_max_right k 2) heven hodd
  exact ⟨max k 2, hNN.of_embedding
    (bishopGraphRectBoardEmbedding (Nat.le_max_left m n) (Nat.le_max_right m n))⟩

/-- For all $m, n \ge 0$, the representation number $\mathcal{R}(\mathrm{Bishop}_{m,n})$ is finite.
-/
theorem repNumENat_bishopGraph_ne_top (m n : ℕ) :
    (bishopGraph (rectBoard m n)).repNumENat ≠ ⊤ :=
  (bishopGraph_rectBoard_isWordRepresentable m n).repNumENat_ne_top

/-! ### Rook-graph bounds and proof erratum counterexample -/

/-- Induced embedding of $\mathrm{Rook}_{\lfloor m/2 \rfloor, \lfloor (m+1)/2 \rfloor + 1}$ into
$\mathrm{Bishop}_{m,n}$ for $2 \le m \le n$, sending `(a, b)` to `(a + b - 1, b - a + m / 2)`. -/
def bishopLowerLeftEmbedding {m n : ℕ} (_hm : 2 ≤ m) (hmn : m ≤ n) :
    rookGraph (rectBoard (m / 2) ((m + 1) / 2 + 1)) ↪g bishopGraph (rectBoard m n) where
  toFun u := ⟨(u.1.1 + u.1.2 - 1, u.1.2 - u.1.1 + ((m / 2 : ℕ) : ℤ)), by
    have hu := mem_rectBoard_iff.mp u.2
    rw [mem_rectBoard_iff]
    omega⟩
  inj' u v h := by
    have hval := congrArg Subtype.val h
    simp only [Prod.mk.injEq] at hval
    apply Subtype.ext
    ext <;> omega
  map_rel_iff' {u v} := by
    change bishopAdj (u.1.1 + u.1.2 - 1, u.1.2 - u.1.1 + ((m / 2 : ℕ) : ℤ))
        (v.1.1 + v.1.2 - 1, v.1.2 - v.1.1 + ((m / 2 : ℕ) : ℤ)) ↔ rookAdj u.1 v.1
    rw [bishopAdj_iff_sub_or_add, rookAdj_def]
    simp only [ne_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, h1 | h2⟩
      · refine ⟨fun h ↦ hne ⟨by rw [h], by rw [h]⟩, Or.inl (by omega)⟩
      · refine ⟨fun h ↦ hne ⟨by rw [h], by rw [h]⟩, Or.inr (by omega)⟩
    · rintro ⟨hne, h1 | h2⟩
      · refine ⟨fun ⟨ha, hb⟩ ↦ hne (Prod.ext (by omega) (by omega)), Or.inl (by omega)⟩
      · refine ⟨fun ⟨ha, hb⟩ ↦ hne (Prod.ext (by omega) (by omega)), Or.inr (by omega)⟩

/-- Induced embedding of $\mathrm{Rook}_{\lfloor (m+1)/2 \rfloor, \lfloor (m+1)/2 \rfloor}$ into
$\mathrm{Bishop}_{m,n}$ for $2 \le m \le n$, sending `(a, b)` to
`(a + b - 1, a - b + (m + 1) / 2)`. -/
def bishopLowerRightEmbedding {m n : ℕ} (_hm : 2 ≤ m) (hmn : m ≤ n) :
    rookGraph (rectBoard ((m + 1) / 2) ((m + 1) / 2)) ↪g bishopGraph (rectBoard m n) where
  toFun u := ⟨(u.1.1 + u.1.2 - 1, u.1.1 - u.1.2 + (((m + 1) / 2 : ℕ) : ℤ)), by
    have hu := mem_rectBoard_iff.mp u.2
    rw [mem_rectBoard_iff]
    omega⟩
  inj' u v h := by
    have hval := congrArg Subtype.val h
    simp only [Prod.mk.injEq] at hval
    apply Subtype.ext
    ext <;> omega
  map_rel_iff' {u v} := by
    change bishopAdj (u.1.1 + u.1.2 - 1, u.1.1 - u.1.2 + (((m + 1) / 2 : ℕ) : ℤ))
        (v.1.1 + v.1.2 - 1, v.1.1 - v.1.2 + (((m + 1) / 2 : ℕ) : ℤ)) ↔ rookAdj u.1 v.1
    rw [bishopAdj_iff_sub_or_add, rookAdj_def]
    simp only [ne_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, h1 | h2⟩
      · refine ⟨fun h ↦ hne ⟨by rw [h], by rw [h]⟩, Or.inr (by omega)⟩
      · refine ⟨fun h ↦ hne ⟨by rw [h], by rw [h]⟩, Or.inl (by omega)⟩
    · rintro ⟨hne, h1 | h2⟩
      · refine ⟨fun ⟨ha, hb⟩ ↦ hne (Prod.ext (by omega) (by omega)), Or.inr (by omega)⟩
      · refine ⟨fun ⟨ha, hb⟩ ↦ hne (Prod.ext (by omega) (by omega)), Or.inl (by omega)⟩

/-- First rook-graph lower bound on $\mathcal{R}(\mathrm{Bishop}_{m,n})$ for $2 \le m \le n$. -/
theorem bishop_bounds_lower_left {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (rookGraph (rectBoard (m / 2) ((m + 1) / 2 + 1))).repNumENat ≤
      (bishopGraph (rectBoard m n)).repNumENat :=
  repNumENat_le_of_embedding (bishopLowerLeftEmbedding hm hmn)

/-- Second rook-graph lower bound on $\mathcal{R}(\mathrm{Bishop}_{m,n})$ for $2 \le m \le n$. -/
theorem bishop_bounds_lower_right {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (rookGraph (rectBoard ((m + 1) / 2) ((m + 1) / 2))).repNumENat ≤
      (bishopGraph (rectBoard m n)).repNumENat :=
  repNumENat_le_of_embedding (bishopLowerRightEmbedding hm hmn)

/-- Rook-graph upper bound $\mathcal{R}(\mathrm{Bishop}_{m,n}) \le \mathcal{R}(\mathrm{Rook}_{n,n})$
for $2 \le m \le n$. -/
theorem bishop_bounds_upper {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (bishopGraph (rectBoard m n)).repNumENat ≤ (rookGraph (rectBoard n n)).repNumENat := by
  have hpart := SimpleGraph.repNumENat_le_max_of_partition (bishopEvenSet m n)
    (bishopGraph_no_edge_between_parity m n)
  have heven : ((bishopGraph (rectBoard m n)).induce (bishopEvenSet m n)).repNumENat ≤
      (rookGraph (rectBoard n n)).repNumENat :=
    repNumENat_le_of_embedding (bishopEvenEmbeddingRook hmn)
  have hodd : ((bishopGraph (rectBoard m n)).induce (bishopEvenSet m n)ᶜ).repNumENat ≤
      (rookGraph (rectBoard n n)).repNumENat :=
    repNumENat_le_of_embedding (bishopOddEmbeddingRook hmn)
  let u : rectBoard n n := ⟨(1, 1), by rw [mem_rectBoard_iff]; omega⟩
  let v : rectBoard n n := ⟨(2, 2), by rw [mem_rectBoard_iff]; omega⟩
  have htwo : (2 : ℕ∞) ≤ (rookGraph (rectBoard n n)).repNumENat := by
    refine SimpleGraph.two_le_repNumENat_of_not_adj (u := u) (v := v) ?_ ?_
    · intro h
      have := congrArg Subtype.val h
      simp [u, v] at this
    · rw [rookGraph_adj, rookAdj_def]
      simp [u, v]
  exact hpart.trans (max_le htwo (max_le heven hodd))

/-- Combined lower and upper rook-graph bounds on $\mathcal{R}(\mathrm{Bishop}_{m,n})$ for
$2 \le m \le n$. -/
theorem bishop_bounds {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    max (rookGraph (rectBoard (m / 2) ((m + 1) / 2 + 1))).repNumENat
        (rookGraph (rectBoard ((m + 1) / 2) ((m + 1) / 2))).repNumENat ≤
      (bishopGraph (rectBoard m n)).repNumENat ∧
    (bishopGraph (rectBoard m n)).repNumENat ≤ (rookGraph (rectBoard n n)).repNumENat :=
  ⟨max_le (bishop_bounds_lower_left hm hmn) (bishop_bounds_lower_right hm hmn),
    bishop_bounds_upper hm hmn⟩

/-- Counterexample to the proof claim (`chessboard_graphs_final.tex:787`) that
$\mathrm{Bishop}_{m,n}$ is itself an induced subgraph of $\mathrm{Rook}_{n,n}$ for $m \le n$:
for $m = n = 2$, no induced graph embedding $\mathrm{Bishop}_{2,2} \hookrightarrow_g
\mathrm{Rook}_{2,2}$ exists. -/
theorem bishopGraph_two_two_not_embedding_rookGraph_two_two :
    IsEmpty (bishopGraph (rectBoard 2 2) ↪g rookGraph (rectBoard 2 2)) := by
  refine ⟨fun f ↦ ?_⟩
  let u11 : rectBoard 2 2 := ⟨(1, 1), by rw [mem_rectBoard_iff]; omega⟩
  let u12 : rectBoard 2 2 := ⟨(1, 2), by rw [mem_rectBoard_iff]; omega⟩
  let u21 : rectBoard 2 2 := ⟨(2, 1), by rw [mem_rectBoard_iff]; omega⟩
  have h12_ne : u11 ≠ u12 := by
    intro h; have := congrArg Subtype.val h; simp [u11, u12] at this
  have h21_ne : u11 ≠ u21 := by
    intro h; have := congrArg Subtype.val h; simp [u11, u21] at this
  have h12_21_ne : u12 ≠ u21 := by
    intro h; have := congrArg Subtype.val h; simp [u12, u21] at this
  have hn12 : ¬ (rookGraph (rectBoard 2 2)).Adj (f u11) (f u12) := by
    rw [f.map_rel_iff, bishopGraph_adj, bishopAdj_def]
    simp [u11, u12]
  have hn21 : ¬ (rookGraph (rectBoard 2 2)).Adj (f u11) (f u21) := by
    rw [f.map_rel_iff, bishopGraph_adj, bishopAdj_def]
    simp [u11, u21]
  rw [rookGraph_adj, rookAdj_def, not_and_or, not_or] at hn12 hn21
  have hf11 := mem_rectBoard_iff.mp (f u11).2
  have hf12 := mem_rectBoard_iff.mp (f u12).2
  have hf21 := mem_rectBoard_iff.mp (f u21).2
  have hne_f12 : (f u11 : ℤ × ℤ) ≠ (f u12 : ℤ × ℤ) :=
    fun h ↦ h12_ne (f.injective (Subtype.ext h))
  have hne_f21 : (f u11 : ℤ × ℤ) ≠ (f u21 : ℤ × ℤ) :=
    fun h ↦ h21_ne (f.injective (Subtype.ext h))
  rcases hn12 with h | ⟨h12_1, h12_2⟩
  · exact (h hne_f12).elim
  rcases hn21 with h | ⟨h21_1, h21_2⟩
  · exact (h hne_f21).elim
  have hval_eq : (f u12).1 = (f u21).1 := by
    ext <;> omega
  exact h12_21_ne (f.injective (Subtype.ext hval_eq))

/-! ### Exact representation numbers for $m \in \{1, 2\}$ -/

/-- $\mathcal{R}(\mathrm{Bishop}_{1,1}) = 1$. -/
theorem repNumENat_bishopGraph_one_one :
    (bishopGraph (rectBoard 1 1)).repNumENat = 1 := by
  rw [SimpleGraph.repNumENat_eq_one_iff]
  refine ⟨inferInstance, ?_⟩
  ext u v
  rw [bishopGraph_adj, bishopAdj_def, top_adj]
  have hu := mem_rectBoard_iff.mp u.2
  have hv := mem_rectBoard_iff.mp v.2
  constructor
  · exact fun h heq ↦ h.1 (congrArg Subtype.val heq)
  · intro hne
    exfalso
    apply hne
    apply Subtype.ext
    ext <;> omega

/-- $\mathrm{Bishop}_{1,n}$ is an empty graph and hence $2$-word-representable for all $n$. -/
theorem isKWordRepresentable_two_bishopGraph_one_n (n : ℕ) :
    (bishopGraph (rectBoard 1 n)).IsKWordRepresentable 2 := by
  have hbot : bishopGraph (rectBoard 1 n) = ⊥ := by
    ext u v
    rw [bishopGraph_adj, bishopAdj_def, bot_adj]
    have hu := mem_rectBoard_iff.mp u.2
    have hv := mem_rectBoard_iff.mp v.2
    simp only [iff_false, not_and, not_or]
    intro hne
    have hne' : u.1.1 ≠ v.1.1 ∨ u.1.2 ≠ v.1.2 := by
      by_contra h
      push Not at h
      exact hne (Prod.ext h.1 h.2)
    refine ⟨?_, ?_⟩ <;> omega
  rw [hbot]
  exact SimpleGraph.isKWordRepresentable_bot_two

/-- $\mathcal{R}(\mathrm{Bishop}_{1,n}) = 2$ for all $n \ge 2$. -/
theorem repNumENat_bishopGraph_one_n {n : ℕ} (hn : 2 ≤ n) :
    (bishopGraph (rectBoard 1 n)).repNumENat = 2 := by
  let u : rectBoard 1 n := ⟨(1, 1), by rw [mem_rectBoard_iff]; omega⟩
  let v : rectBoard 1 n := ⟨(1, 2), by rw [mem_rectBoard_iff]; omega⟩
  refine SimpleGraph.repNumENat_eq_two_of_isKWordRepresentable_two
    (isKWordRepresentable_two_bishopGraph_one_n n) (u := u) (v := v) ?_ ?_
  · intro h; have := congrArg Subtype.val h; simp [u, v] at this
  · rw [bishopGraph_adj, bishopAdj_def]; simp [u, v]

/-- $\mathcal{R}(\mathrm{Bishop}_{m,1}) = 2$ for all $m \ge 2$. -/
theorem repNumENat_bishopGraph_m_one {m : ℕ} (hm : 2 ≤ m) :
    (bishopGraph (rectBoard m 1)).repNumENat = 2 :=
  (repNumENat_bishopGraph_comm m 1).trans (repNumENat_bishopGraph_one_n hm)

/-- Isomorphism between the even-parity component of $\mathrm{Bishop}_{2,n}$ and `pathGraph n`. -/
def bishopEvenIsoPathGraph (n : ℕ) :
    (bishopGraph (rectBoard 2 n)).induce (bishopEvenSet 2 n) ≃g pathGraph n where
  toFun u := ⟨(u.1.1.2 - 1).toNat, by
    have hu := mem_rectBoard_iff.mp u.1.2
    omega⟩
  invFun k := ⟨⟨(if (k : ℕ) % 2 = 0 then 1 else 2, (k : ℤ) + 1), by
    rw [mem_rectBoard_iff]
    split_ifs <;> omega⟩, by
    dsimp only [bishopEvenSet, Set.mem_ofPred_eq]
    split_ifs <;> omega⟩
  left_inv u := by
    have hu := mem_rectBoard_iff.mp u.1.2
    have hp : (u.1.1.1 + u.1.1.2) % 2 = 0 := u.2
    apply Subtype.ext
    apply Subtype.ext
    ext
    · dsimp only
      split_ifs <;> omega
    · dsimp only
      omega
  right_inv k := by
    ext
    dsimp only
    omega
  map_rel_iff' {u v} := by
    have hu := mem_rectBoard_iff.mp u.1.2
    have hv := mem_rectBoard_iff.mp v.1.2
    have hpu : (u.1.1.1 + u.1.1.2) % 2 = 0 := u.2
    have hpv : (v.1.1.1 + v.1.1.2) % 2 = 0 := v.2
    change (pathGraph n).Adj ⟨(u.1.1.2 - 1).toNat, _⟩ ⟨(v.1.1.2 - 1).toNat, _⟩ ↔
      bishopAdj u.1.1 v.1.1
    rw [pathGraph_adj, bishopAdj_def]
    simp only [ne_eq, Prod.ext_iff]
    omega

/-- Isomorphism between the odd-parity component of $\mathrm{Bishop}_{2,n}$ and `pathGraph n`. -/
def bishopOddIsoPathGraph (n : ℕ) :
    (bishopGraph (rectBoard 2 n)).induce (bishopEvenSet 2 n)ᶜ ≃g pathGraph n where
  toFun u := ⟨(u.1.1.2 - 1).toNat, by
    have hu := mem_rectBoard_iff.mp u.1.2
    omega⟩
  invFun k := ⟨⟨(if (k : ℕ) % 2 = 0 then 2 else 1, (k : ℤ) + 1), by
    rw [mem_rectBoard_iff]
    split_ifs <;> omega⟩, by
    change ((if (k : ℕ) % 2 = 0 then (2 : ℤ) else 1) + ((k : ℤ) + 1)) % 2 ≠ 0
    split_ifs <;> omega⟩
  left_inv u := by
    have hu := mem_rectBoard_iff.mp u.1.2
    have hp : (u.1.1.1 + u.1.1.2) % 2 ≠ 0 := u.2
    apply Subtype.ext
    apply Subtype.ext
    ext
    · dsimp only
      split_ifs <;> omega
    · dsimp only
      omega
  right_inv k := by
    ext
    dsimp only
    omega
  map_rel_iff' {u v} := by
    have hu := mem_rectBoard_iff.mp u.1.2
    have hv := mem_rectBoard_iff.mp v.1.2
    have hpu : (u.1.1.1 + u.1.1.2) % 2 ≠ 0 := u.2
    have hpv : (v.1.1.1 + v.1.1.2) % 2 ≠ 0 := v.2
    change (pathGraph n).Adj ⟨(u.1.1.2 - 1).toNat, _⟩ ⟨(v.1.1.2 - 1).toNat, _⟩ ↔
      bishopAdj u.1.1 v.1.1
    rw [pathGraph_adj, bishopAdj_def]
    simp only [ne_eq, Prod.ext_iff]
    omega

/-- $\mathrm{Bishop}_{2,n}$ is $2$-word-representable for all $n$. -/
theorem isKWordRepresentable_two_bishopGraph_two_n (n : ℕ) :
    (bishopGraph (rectBoard 2 n)).IsKWordRepresentable 2 :=
  SimpleGraph.IsKWordRepresentable.of_partition (bishopEvenSet 2 n)
    (bishopGraph_no_edge_between_parity 2 n) le_rfl
    ((bishopEvenIsoPathGraph n).isKWordRepresentable_iff 2 |>.mpr
      (SimpleGraph.isKWordRepresentable_pathGraph_two n))
    ((bishopOddIsoPathGraph n).isKWordRepresentable_iff 2 |>.mpr
      (SimpleGraph.isKWordRepresentable_pathGraph_two n))

/-- $\mathcal{R}(\mathrm{Bishop}_{2,n}) = 2$ for all $n \ge 2$. -/
theorem repNumENat_bishopGraph_two_n {n : ℕ} (hn : 2 ≤ n) :
    (bishopGraph (rectBoard 2 n)).repNumENat = 2 := by
  let u : rectBoard 2 n := ⟨(1, 1), by rw [mem_rectBoard_iff]; omega⟩
  let v : rectBoard 2 n := ⟨(1, 2), by rw [mem_rectBoard_iff]; omega⟩
  refine SimpleGraph.repNumENat_eq_two_of_isKWordRepresentable_two
    (isKWordRepresentable_two_bishopGraph_two_n n) (u := u) (v := v) ?_ ?_
  · intro h; have := congrArg Subtype.val h; simp [u, v] at this
  · rw [bishopGraph_adj, bishopAdj_def]; simp [u, v]

/-- $\mathcal{R}(\mathrm{Bishop}_{m,2}) = 2$ for all $m \ge 2$. -/
theorem repNumENat_bishopGraph_m_two {m : ℕ} (hm : 2 ≤ m) :
    (bishopGraph (rectBoard m 2)).repNumENat = 2 :=
  (repNumENat_bishopGraph_comm m 2).trans (repNumENat_bishopGraph_two_n hm)

/-! ### 2-word-representability of $\mathrm{Bishop}_{3,n}$ -/

private structure ThreeColState where
  l : List (ℤ × ℤ)
  p : ℤ × ℤ
  q : ℤ × ℤ
  r : List (ℤ × ℤ)

private def ThreeColState.word (s : ThreeColState) : List (ℤ × ℤ) :=
  s.l ++ [s.p, s.q] ++ s.r

private def threeColCells (j par : ℕ) : Set (ℤ × ℤ) :=
  {x | 1 ≤ x.1 ∧ x.1 ≤ 3 ∧ 1 ≤ x.2 ∧ x.2 ≤ (j : ℤ) ∧ (x.1 + x.2) % 2 = (par : ℤ)}

private def ThreeColValidWord (w : List (ℤ × ℤ)) (A : Set (ℤ × ℤ)) : Prop :=
  (∀ x ∈ w, x ∈ A) ∧
  (∀ x ∈ A, w.count x = 2) ∧
  (∀ x ∈ A, ∀ y ∈ A, x ≠ y → (bishopAdj x y ↔ w.AlternatesIn x y))

private lemma threeColValidWord_insert_pair {l r : List (ℤ × ℤ)} {p q z : ℤ × ℤ}
    {A : Set (ℤ × ℤ)}
    (hw : ThreeColValidWord (l ++ [p, q] ++ r) A)
    (hzA : z ∉ A) (hpA : p ∈ A) (hqA : q ∈ A) (hpq : p ≠ q)
    (hadj_z : ∀ x ∈ A, bishopAdj z x ↔ x = p ∨ x = q) :
    ThreeColValidWord (l ++ [z, p, q, z] ++ r) (insert z A) := by
  have hz_not_mem : z ∉ l ++ [p, q] ++ r := fun hmem ↦ hzA (hw.1 z hmem)
  have hcp : (l ++ [p, q] ++ r).count p = 2 := hw.2.1 p hpA
  have hcq : (l ++ [p, q] ++ r).count q = 2 := hw.2.1 q hqA
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hl | h1 | h2 | h3 | h4) | hr
    · exact Set.mem_insert_of_mem z (hw.1 x (List.mem_append_left _ (List.mem_append_left _ hl)))
    · rw [h1]; exact Set.mem_insert z A
    · subst h2; exact Set.mem_insert_of_mem z hpA
    · subst h3; exact Set.mem_insert_of_mem z hqA
    · rw [h4]; exact Set.mem_insert z A
    · exact Set.mem_insert_of_mem z (hw.1 x (List.mem_append_right _ hr))
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hxA
    · exact List.count_insert_pair_self hz_not_mem
    · have hxz : x ≠ z := fun h ↦ hzA (h ▸ hxA)
      rw [List.count_insert_pair_ne l r hxz]
      exact hw.2.1 x hxA
  · intro x hx y hy hxy
    rcases Set.mem_insert_iff.mp hx with rfl | hxA <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hyA
    · exact (hxy rfl).elim
    · rw [List.alternatesIn_insert_pair hz_not_mem hpq hcp hcq]
      exact hadj_z y hyA
    · rw [bishopAdj_comm, List.alternatesIn_comm,
        List.alternatesIn_insert_pair hz_not_mem hpq hcp hcq]
      exact hadj_z x hxA
    · have hxz : x ≠ z := fun h ↦ hzA (h ▸ hxA)
      have hyz : y ≠ z := fun h ↦ hzA (h ▸ hyA)
      rw [List.alternatesIn_insert_pair_of_ne l r hxz hyz]
      exact hw.2.2 x hxA y hyA hxy

private def ThreeColState.Valid (s : ThreeColState) (j par : ℕ) : Prop :=
  1 ≤ j ∧ (1 + (j : ℤ)) % 2 = (par : ℤ) ∧
  ((s.p = (3, (j : ℤ)) ∧ s.q = (1, (j : ℤ))) ∨ (s.p = (1, (j : ℤ)) ∧ s.q = (3, (j : ℤ)))) ∧
  ThreeColValidWord s.word (threeColCells j par)

private lemma threeColState_cap_one {s : ThreeColState} {j par : ℕ}
    (hs : s.Valid j par) :
    ThreeColValidWord (s.l ++ [(2, (j : ℤ) + 1), s.p, s.q, (2, (j : ℤ) + 1)] ++ s.r)
      (threeColCells (j + 1) par) := by
  obtain ⟨hj, hpar, hpq_cases, hw⟩ := hs
  let z₁ : ℤ × ℤ := (2, (j : ℤ) + 1)
  have hcells_eq : insert z₁ (threeColCells j par) = threeColCells (j + 1) par := by
    ext x
    simp only [Set.mem_insert_iff, threeColCells, Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one, z₁]
    constructor
    · rintro (rfl | hx) <;> omega
    · intro hx
      by_cases hcol : x.2 = (j : ℤ) + 1
      · left; ext <;> omega
      · right; omega
  rw [← hcells_eq]
  rcases hpq_cases with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · refine threeColValidWord_insert_pair hw ?_ ?_ ?_ ?_ ?_
    · change ¬(1 ≤ (2 : ℤ) ∧ (2 : ℤ) ≤ 3 ∧ 1 ≤ (j : ℤ) + 1 ∧ (j : ℤ) + 1 ≤ (j : ℤ) ∧
        ((2 : ℤ) + ((j : ℤ) + 1)) % 2 = (par : ℤ)); omega
    · simp only [hp, threeColCells, Set.mem_ofPred_eq]; omega
    · simp only [hq, threeColCells, Set.mem_ofPred_eq]; omega
    · rw [hp, hq]; intro h; simp at h
    · intro x hx
      have hx' : 1 ≤ x.1 ∧ x.1 ≤ 3 ∧ 1 ≤ x.2 ∧ x.2 ≤ (j : ℤ) ∧
          (x.1 + x.2) % 2 = (par : ℤ) := hx
      rw [hp, hq, bishopAdj_iff_sub_or_add]
      simp only [ne_eq]
      constructor
      · rintro ⟨hne, h1 | h2⟩
        · by_cases hrow : x.1 = 1
          · right; ext <;> omega
          · left; ext <;> omega
        · by_cases hrow : x.1 = 1
          · right; ext <;> omega
          · left; ext <;> omega
      · rintro (rfl | rfl) <;> refine ⟨by intro h; simp at h, ?_⟩ <;> omega
  · refine threeColValidWord_insert_pair hw ?_ ?_ ?_ ?_ ?_
    · change ¬(1 ≤ (2 : ℤ) ∧ (2 : ℤ) ≤ 3 ∧ 1 ≤ (j : ℤ) + 1 ∧ (j : ℤ) + 1 ≤ (j : ℤ) ∧
        ((2 : ℤ) + ((j : ℤ) + 1)) % 2 = (par : ℤ)); omega
    · simp only [hp, threeColCells, Set.mem_ofPred_eq]; omega
    · simp only [hq, threeColCells, Set.mem_ofPred_eq]; omega
    · rw [hp, hq]; intro h; simp at h
    · intro x hx
      have hx' : 1 ≤ x.1 ∧ x.1 ≤ 3 ∧ 1 ≤ x.2 ∧ x.2 ≤ (j : ℤ) ∧
          (x.1 + x.2) % 2 = (par : ℤ) := hx
      rw [hp, hq, bishopAdj_iff_sub_or_add]
      simp only [ne_eq]
      constructor
      · rintro ⟨hne, h1 | h2⟩
        · by_cases hrow : x.1 = 1
          · left; ext <;> omega
          · right; ext <;> omega
        · by_cases hrow : x.1 = 1
          · left; ext <;> omega
          · right; ext <;> omega
      · rintro (rfl | rfl) <;> refine ⟨by intro h; simp at h, ?_⟩ <;> omega

private lemma threeColState_step_two_caseA {l r : List (ℤ × ℤ)} {j par : ℕ}
    (hj : 1 ≤ j) (hpar : (1 + (j : ℤ)) % 2 = (par : ℤ))
    (hw : ThreeColValidWord (l ++ [(3, (j : ℤ)), (1, (j : ℤ))] ++ r) (threeColCells j par)) :
    ∃ s' : ThreeColState, s'.Valid (j + 2) par := by
  let z₁ : ℤ × ℤ := (2, (j : ℤ) + 1)
  let z₂ : ℤ × ℤ := (1, (j : ℤ) + 2)
  let z₃ : ℤ × ℤ := (3, (j : ℤ) + 2)
  have hw1 : ThreeColValidWord (l ++ [z₁, (3, (j : ℤ)), (1, (j : ℤ)), z₁] ++ r)
      (threeColCells (j + 1) par) :=
    threeColState_cap_one (s := ⟨l, (3, (j : ℤ)), (1, (j : ℤ)), r⟩)
      ⟨hj, hpar, Or.inl ⟨rfl, rfl⟩, hw⟩
  have hw1_split : l ++ [z₁, (3, (j : ℤ)), (1, (j : ℤ)), z₁] ++ r =
      l ++ [z₁, (3, (j : ℤ))] ++ ([(1, (j : ℤ)), z₁] ++ r) := by
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [hw1_split] at hw1
  have hw2 : ThreeColValidWord
      (l ++ [z₂, z₁, (3, (j : ℤ)), z₂] ++ ([(1, (j : ℤ)), z₁] ++ r))
      (insert z₂ (threeColCells (j + 1) par)) := by
    refine threeColValidWord_insert_pair hw1 ?_ ?_ ?_ ?_ ?_
    · change ¬(1 ≤ (1 : ℤ) ∧ (1 : ℤ) ≤ 3 ∧ 1 ≤ (j : ℤ) + 2 ∧ (j : ℤ) + 2 ≤ (j + 1 : ℕ) ∧
        ((1 : ℤ) + ((j : ℤ) + 2)) % 2 = (par : ℤ)); omega
    · change 1 ≤ (2 : ℤ) ∧ (2 : ℤ) ≤ 3 ∧ 1 ≤ (j : ℤ) + 1 ∧ (j : ℤ) + 1 ≤ (j + 1 : ℕ) ∧
        ((2 : ℤ) + ((j : ℤ) + 1)) % 2 = (par : ℤ); omega
    · change 1 ≤ (3 : ℤ) ∧ (3 : ℤ) ≤ 3 ∧ 1 ≤ (j : ℤ) ∧ (j : ℤ) ≤ (j + 1 : ℕ) ∧
        ((3 : ℤ) + (j : ℤ)) % 2 = (par : ℤ); omega
    · simp only [z₁, ne_eq, Prod.mk.injEq]; omega
    · intro x hx
      have hx' : 1 ≤ x.1 ∧ x.1 ≤ 3 ∧ 1 ≤ x.2 ∧ x.2 ≤ (j + 1 : ℕ) ∧
          (x.1 + x.2) % 2 = (par : ℤ) := hx
      rw [bishopAdj_iff_sub_or_add]
      simp only [z₁, z₂, ne_eq]
      constructor
      · rintro ⟨hne, h1 | h2⟩
        · by_cases hrow : x.1 = 2
          · left; ext <;> omega
          · right; ext <;> omega
        · by_cases hrow : x.1 = 2
          · left; ext <;> omega
          · right; ext <;> omega
      · rintro (rfl | rfl) <;> refine ⟨by intro h; simp at h, ?_⟩ <;> omega
  have hw2_split : l ++ [z₂, z₁, (3, (j : ℤ)), z₂] ++ ([(1, (j : ℤ)), z₁] ++ r) =
      (l ++ [z₂, z₁, (3, (j : ℤ)), z₂]) ++ [(1, (j : ℤ)), z₁] ++ r := by
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [hw2_split] at hw2
  have hw3 : ThreeColValidWord
      ((l ++ [z₂, z₁, (3, (j : ℤ)), z₂]) ++ [z₃, (1, (j : ℤ)), z₁, z₃] ++ r)
      (insert z₃ (insert z₂ (threeColCells (j + 1) par))) := by
    refine threeColValidWord_insert_pair hw2 ?_ ?_ ?_ ?_ ?_
    · rw [Set.mem_insert_iff, not_or]
      refine ⟨by dsimp only [z₂, z₃]; intro h; simp at h, ?_⟩
      change ¬(1 ≤ (3 : ℤ) ∧ (3 : ℤ) ≤ 3 ∧ 1 ≤ (j : ℤ) + 2 ∧ (j : ℤ) + 2 ≤ (j + 1 : ℕ) ∧
        ((3 : ℤ) + ((j : ℤ) + 2)) % 2 = (par : ℤ)); omega
    · refine Set.mem_insert_of_mem z₂ ?_
      change 1 ≤ (1 : ℤ) ∧ (1 : ℤ) ≤ 3 ∧ 1 ≤ (j : ℤ) ∧ (j : ℤ) ≤ (j + 1 : ℕ) ∧
        ((1 : ℤ) + (j : ℤ)) % 2 = (par : ℤ); omega
    · refine Set.mem_insert_of_mem z₂ ?_
      change 1 ≤ (2 : ℤ) ∧ (2 : ℤ) ≤ 3 ∧ 1 ≤ (j : ℤ) + 1 ∧ (j : ℤ) + 1 ≤ (j + 1 : ℕ) ∧
        ((2 : ℤ) + ((j : ℤ) + 1)) % 2 = (par : ℤ); omega
    · simp only [z₁, ne_eq, Prod.mk.injEq]; omega
    · intro x hx
      rw [Set.mem_insert_iff] at hx
      rw [bishopAdj_iff_sub_or_add]
      simp only [z₁, z₃, ne_eq]
      rcases hx with rfl | hx
      · dsimp only [z₂]
        constructor
        · rintro ⟨_, h1 | h2⟩ <;> omega
        · rintro (h | h) <;> simp at h
      · have hx' : 1 ≤ x.1 ∧ x.1 ≤ 3 ∧ 1 ≤ x.2 ∧ x.2 ≤ (j + 1 : ℕ) ∧
            (x.1 + x.2) % 2 = (par : ℤ) := hx
        constructor
        · rintro ⟨hne, h1 | h2⟩
          · by_cases hrow : x.1 = 1
            · left; ext <;> omega
            · right; ext <;> omega
          · by_cases hrow : x.1 = 1
            · left; ext <;> omega
            · right; ext <;> omega
        · rintro (rfl | rfl) <;> refine ⟨by intro h; simp at h, ?_⟩ <;> omega
  let s' : ThreeColState :=
    ⟨l ++ [z₂, z₁, (3, (j : ℤ))], z₂, z₃, [(1, (j : ℤ)), z₁, z₃] ++ r⟩
  have hword_eq : (l ++ [z₂, z₁, (3, (j : ℤ)), z₂]) ++ [z₃, (1, (j : ℤ)), z₁, z₃] ++ r =
      s'.word := by
    simp only [s', ThreeColState.word, List.cons_append, List.nil_append, List.append_assoc]
  have hcells_eq : insert z₃ (insert z₂ (threeColCells (j + 1) par)) =
      threeColCells (j + 2) par := by
    ext x
    simp only [Set.mem_insert_iff, threeColCells, Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat, z₂, z₃]
    constructor
    · rintro (rfl | rfl | hx) <;> omega
    · intro hx
      by_cases hcol : x.2 = (j : ℤ) + 2
      · by_cases hrow : x.1 = 1
        · right; left; ext <;> omega
        · left; ext <;> omega
      · right; right; omega
  rw [hword_eq, hcells_eq] at hw3
  exact ⟨s', by omega, by omega, Or.inr ⟨rfl, rfl⟩, hw3⟩

private lemma threeColState_step_two_caseB {l r : List (ℤ × ℤ)} {j par : ℕ}
    (hj : 1 ≤ j) (hpar : (1 + (j : ℤ)) % 2 = (par : ℤ))
    (hw : ThreeColValidWord (l ++ [(1, (j : ℤ)), (3, (j : ℤ))] ++ r) (threeColCells j par)) :
    ∃ s' : ThreeColState, s'.Valid (j + 2) par := by
  let z₁ : ℤ × ℤ := (2, (j : ℤ) + 1)
  let z₂ : ℤ × ℤ := (3, (j : ℤ) + 2)
  let z₃ : ℤ × ℤ := (1, (j : ℤ) + 2)
  have hw1 : ThreeColValidWord (l ++ [z₁, (1, (j : ℤ)), (3, (j : ℤ)), z₁] ++ r)
      (threeColCells (j + 1) par) :=
    threeColState_cap_one (s := ⟨l, (1, (j : ℤ)), (3, (j : ℤ)), r⟩)
      ⟨hj, hpar, Or.inr ⟨rfl, rfl⟩, hw⟩
  have hw1_split : l ++ [z₁, (1, (j : ℤ)), (3, (j : ℤ)), z₁] ++ r =
      l ++ [z₁, (1, (j : ℤ))] ++ ([(3, (j : ℤ)), z₁] ++ r) := by
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [hw1_split] at hw1
  have hw2 : ThreeColValidWord
      (l ++ [z₂, z₁, (1, (j : ℤ)), z₂] ++ ([(3, (j : ℤ)), z₁] ++ r))
      (insert z₂ (threeColCells (j + 1) par)) := by
    refine threeColValidWord_insert_pair hw1 ?_ ?_ ?_ ?_ ?_
    · change ¬(1 ≤ (3 : ℤ) ∧ (3 : ℤ) ≤ 3 ∧ 1 ≤ (j : ℤ) + 2 ∧ (j : ℤ) + 2 ≤ (j + 1 : ℕ) ∧
        ((3 : ℤ) + ((j : ℤ) + 2)) % 2 = (par : ℤ)); omega
    · change 1 ≤ (2 : ℤ) ∧ (2 : ℤ) ≤ 3 ∧ 1 ≤ (j : ℤ) + 1 ∧ (j : ℤ) + 1 ≤ (j + 1 : ℕ) ∧
        ((2 : ℤ) + ((j : ℤ) + 1)) % 2 = (par : ℤ); omega
    · change 1 ≤ (1 : ℤ) ∧ (1 : ℤ) ≤ 3 ∧ 1 ≤ (j : ℤ) ∧ (j : ℤ) ≤ (j + 1 : ℕ) ∧
        ((1 : ℤ) + (j : ℤ)) % 2 = (par : ℤ); omega
    · simp only [z₁, ne_eq, Prod.mk.injEq]; omega
    · intro x hx
      have hx' : 1 ≤ x.1 ∧ x.1 ≤ 3 ∧ 1 ≤ x.2 ∧ x.2 ≤ (j + 1 : ℕ) ∧
          (x.1 + x.2) % 2 = (par : ℤ) := hx
      rw [bishopAdj_iff_sub_or_add]
      simp only [z₁, z₂, ne_eq]
      constructor
      · rintro ⟨hne, h1 | h2⟩
        · by_cases hrow : x.1 = 2
          · left; ext <;> omega
          · right; ext <;> omega
        · by_cases hrow : x.1 = 2
          · left; ext <;> omega
          · right; ext <;> omega
      · rintro (rfl | rfl) <;> refine ⟨by intro h; simp at h, ?_⟩ <;> omega
  have hw2_split : l ++ [z₂, z₁, (1, (j : ℤ)), z₂] ++ ([(3, (j : ℤ)), z₁] ++ r) =
      (l ++ [z₂, z₁, (1, (j : ℤ)), z₂]) ++ [(3, (j : ℤ)), z₁] ++ r := by
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [hw2_split] at hw2
  have hw3 : ThreeColValidWord
      ((l ++ [z₂, z₁, (1, (j : ℤ)), z₂]) ++ [z₃, (3, (j : ℤ)), z₁, z₃] ++ r)
      (insert z₃ (insert z₂ (threeColCells (j + 1) par))) := by
    refine threeColValidWord_insert_pair hw2 ?_ ?_ ?_ ?_ ?_
    · rw [Set.mem_insert_iff, not_or]
      refine ⟨by dsimp only [z₂, z₃]; intro h; simp at h, ?_⟩
      change ¬(1 ≤ (1 : ℤ) ∧ (1 : ℤ) ≤ 3 ∧ 1 ≤ (j : ℤ) + 2 ∧ (j : ℤ) + 2 ≤ (j + 1 : ℕ) ∧
        ((1 : ℤ) + ((j : ℤ) + 2)) % 2 = (par : ℤ)); omega
    · refine Set.mem_insert_of_mem z₂ ?_
      change 1 ≤ (3 : ℤ) ∧ (3 : ℤ) ≤ 3 ∧ 1 ≤ (j : ℤ) ∧ (j : ℤ) ≤ (j + 1 : ℕ) ∧
        ((3 : ℤ) + (j : ℤ)) % 2 = (par : ℤ); omega
    · refine Set.mem_insert_of_mem z₂ ?_
      change 1 ≤ (2 : ℤ) ∧ (2 : ℤ) ≤ 3 ∧ 1 ≤ (j : ℤ) + 1 ∧ (j : ℤ) + 1 ≤ (j + 1 : ℕ) ∧
        ((2 : ℤ) + ((j : ℤ) + 1)) % 2 = (par : ℤ); omega
    · simp only [z₁, ne_eq, Prod.mk.injEq]; omega
    · intro x hx
      rw [Set.mem_insert_iff] at hx
      rw [bishopAdj_iff_sub_or_add]
      simp only [z₁, z₃, ne_eq]
      rcases hx with rfl | hx
      · dsimp only [z₂]
        constructor
        · rintro ⟨_, h1 | h2⟩ <;> omega
        · rintro (h | h) <;> simp at h
      · have hx' : 1 ≤ x.1 ∧ x.1 ≤ 3 ∧ 1 ≤ x.2 ∧ x.2 ≤ (j + 1 : ℕ) ∧
            (x.1 + x.2) % 2 = (par : ℤ) := hx
        constructor
        · rintro ⟨hne, h1 | h2⟩
          · by_cases hrow : x.1 = 3
            · left; ext <;> omega
            · right; ext <;> omega
          · by_cases hrow : x.1 = 3
            · left; ext <;> omega
            · right; ext <;> omega
        · rintro (rfl | rfl) <;> refine ⟨by intro h; simp at h, ?_⟩ <;> omega
  let s' : ThreeColState :=
    ⟨l ++ [z₂, z₁, (1, (j : ℤ))], z₂, z₃, [(3, (j : ℤ)), z₁, z₃] ++ r⟩
  have hword_eq : (l ++ [z₂, z₁, (1, (j : ℤ)), z₂]) ++ [z₃, (3, (j : ℤ)), z₁, z₃] ++ r =
      s'.word := by
    simp only [s', ThreeColState.word, List.cons_append, List.nil_append, List.append_assoc]
  have hcells_eq : insert z₃ (insert z₂ (threeColCells (j + 1) par)) =
      threeColCells (j + 2) par := by
    ext x
    simp only [Set.mem_insert_iff, threeColCells, Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat, z₂, z₃]
    constructor
    · rintro (rfl | rfl | hx) <;> omega
    · intro hx
      by_cases hcol : x.2 = (j : ℤ) + 2
      · by_cases hrow : x.1 = 1
        · left; ext <;> omega
        · right; left; ext <;> omega
      · right; right; omega
  rw [hword_eq, hcells_eq] at hw3
  exact ⟨s', by omega, by omega, Or.inl ⟨rfl, rfl⟩, hw3⟩

private lemma threeColState_step_two {s : ThreeColState} {j par : ℕ}
    (hs : s.Valid j par) : ∃ s' : ThreeColState, s'.Valid (j + 2) par := by
  obtain ⟨hj, hpar, hpq_cases, hw⟩ := hs
  rcases hpq_cases with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · rw [ThreeColState.word, hp, hq] at hw
    exact threeColState_step_two_caseA hj hpar hw
  · rw [ThreeColState.word, hp, hq] at hw
    exact threeColState_step_two_caseB hj hpar hw

private def evenBaseState : ThreeColState :=
  ⟨[(1, 1), (3, 1)], (3, 1), (1, 1), []⟩

private lemma mem_threeColCells_one_zero {x : ℤ × ℤ} (hx : x ∈ threeColCells 1 0) :
    x = (1, 1) ∨ x = (3, 1) := by
  have hx' : 1 ≤ x.1 ∧ x.1 ≤ 3 ∧ 1 ≤ x.2 ∧ x.2 ≤ 1 ∧ (x.1 + x.2) % 2 = 0 := hx
  rcases x with ⟨a, b⟩
  have hb : b = 1 := by omega
  subst hb
  have ha : a = 1 ∨ a = 3 := by omega
  rcases ha with rfl | rfl
  · left; rfl
  · right; rfl

private lemma evenBaseState_valid : evenBaseState.Valid 1 0 := by
  refine ⟨le_rfl, by omega, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro x hx
    simp only [evenBaseState, ThreeColState.word, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    change 1 ≤ x.1 ∧ x.1 ≤ 3 ∧ 1 ≤ x.2 ∧ x.2 ≤ 1 ∧ (x.1 + x.2) % 2 = 0
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  · intro x hx
    rcases mem_threeColCells_one_zero hx with rfl | rfl <;> decide
  · intro x hx y hy hxy
    rcases mem_threeColCells_one_zero hx with rfl | rfl <;>
      rcases mem_threeColCells_one_zero hy with rfl | rfl
    · exact (hxy rfl).elim
    · decide
    · decide
    · exact (hxy rfl).elim

private def oddBaseState : ThreeColState :=
  ⟨[(1, 2), (2, 1)], (1, 2), (3, 2), [(2, 1), (3, 2)]⟩

private lemma mem_threeColCells_two_one {x : ℤ × ℤ} (hx : x ∈ threeColCells 2 1) :
    x = (2, 1) ∨ x = (1, 2) ∨ x = (3, 2) := by
  have hx' : 1 ≤ x.1 ∧ x.1 ≤ 3 ∧ 1 ≤ x.2 ∧ x.2 ≤ 2 ∧ (x.1 + x.2) % 2 = 1 := hx
  rcases x with ⟨a, b⟩
  have hb : b = 1 ∨ b = 2 := by omega
  rcases hb with rfl | rfl
  · have ha : a = 2 := by omega
    subst ha; left; rfl
  · have ha : a = 1 ∨ a = 3 := by omega
    rcases ha with rfl | rfl
    · right; left; rfl
    · right; right; rfl

private lemma oddBaseState_valid : oddBaseState.Valid 2 1 := by
  refine ⟨by omega, by omega, Or.inr ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro x hx
    simp only [oddBaseState, ThreeColState.word, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    change 1 ≤ x.1 ∧ x.1 ≤ 3 ∧ 1 ≤ x.2 ∧ x.2 ≤ 2 ∧ (x.1 + x.2) % 2 = 1
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro x hx
    rcases mem_threeColCells_two_one hx with rfl | rfl | rfl <;> decide
  · intro x hx y hy hxy
    rcases mem_threeColCells_two_one hx with rfl | rfl | rfl <;>
      rcases mem_threeColCells_two_one hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · decide
    · decide
    · decide
    · exact (hxy rfl).elim
    · decide
    · decide
    · decide
    · exact (hxy rfl).elim

private lemma exists_evenState (t : ℕ) : ∃ s : ThreeColState, s.Valid (1 + 2 * t) 0 := by
  induction t with
  | zero => exact ⟨evenBaseState, evenBaseState_valid⟩
  | succ t ih =>
    obtain ⟨s, hs⟩ := ih
    have heq : 1 + 2 * (t + 1) = (1 + 2 * t) + 2 := by omega
    rw [heq]
    exact threeColState_step_two hs

private lemma exists_oddState (t : ℕ) : ∃ s : ThreeColState, s.Valid (2 + 2 * t) 1 := by
  induction t with
  | zero => exact ⟨oddBaseState, oddBaseState_valid⟩
  | succ t ih =>
    obtain ⟨s, hs⟩ := ih
    have heq : 2 + 2 * (t + 1) = (2 + 2 * t) + 2 := by omega
    rw [heq]
    exact threeColState_step_two hs

private lemma exists_threeColValidWord {n par : ℕ} (hn : 2 ≤ n) (hpar : par < 2) :
    ∃ w : List (ℤ × ℤ), ThreeColValidWord w (threeColCells n par) := by
  interval_cases par
  · by_cases hodd : n % 2 = 1
    · obtain ⟨s, hs⟩ := exists_evenState ((n - 1) / 2)
      have heq : 1 + 2 * ((n - 1) / 2) = n := by omega
      rw [heq] at hs
      exact ⟨s.word, hs.2.2.2⟩
    · obtain ⟨s, hs⟩ := exists_evenState ((n - 2) / 2)
      have heq : (1 + 2 * ((n - 2) / 2)) + 1 = n := by omega
      have hcap := threeColState_cap_one hs
      rw [heq] at hcap
      exact ⟨_, hcap⟩
  · by_cases heven : n % 2 = 0
    · obtain ⟨s, hs⟩ := exists_oddState ((n - 2) / 2)
      have heq : 2 + 2 * ((n - 2) / 2) = n := by omega
      rw [heq] at hs
      exact ⟨s.word, hs.2.2.2⟩
    · obtain ⟨s, hs⟩ := exists_oddState ((n - 3) / 2)
      have heq : (2 + 2 * ((n - 3) / 2)) + 1 = n := by omega
      have hcap := threeColState_cap_one hs
      rw [heq] at hcap
      exact ⟨_, hcap⟩

private lemma count_eq_count_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    (l : List α) (f : α → β) (hf : Function.Injective f) (x : α) :
    l.count x = (l.map f).count (f x) := by
  rw [List.count_eq_countP, List.count_eq_countP, List.countP_map]
  congr 1
  ext y
  simp [hf.eq_iff]

private lemma bishop_3n_even_isKWordRepresentable_two {n : ℕ} (hn : 2 ≤ n) :
    ((bishopGraph (rectBoard 3 n)).induce (bishopEvenSet 3 n)).IsKWordRepresentable 2 := by
  obtain ⟨w, hw⟩ := exists_threeColValidWord (n := n) (par := 0) hn (by omega)
  let lift : ∀ x ∈ threeColCells n 0, bishopEvenSet 3 n := fun x hx ↦
    ⟨⟨x, by
        have hx' : 1 ≤ x.1 ∧ x.1 ≤ 3 ∧ 1 ≤ x.2 ∧ x.2 ≤ (n : ℤ) ∧
            (x.1 + x.2) % 2 = 0 := hx
        rw [mem_rectBoard_iff]; omega⟩,
      by
        have hx' : 1 ≤ x.1 ∧ x.1 ≤ 3 ∧ 1 ≤ x.2 ∧ x.2 ≤ (n : ℤ) ∧
            (x.1 + x.2) % 2 = 0 := hx
        exact hx'.2.2.2.2⟩
  let w' : List (bishopEvenSet 3 n) := w.pmap lift hw.1
  have hmap : w'.map (fun u ↦ (u.1 : ℤ × ℤ)) = w := by
    simp only [w', List.map_pmap, lift]
    exact List.pmap_eq_self.mpr (fun _ _ ↦ rfl)
  have hinj : Function.Injective (fun u : bishopEvenSet 3 n ↦ (u.1 : ℤ × ℤ)) :=
    fun u v h ↦ Subtype.ext (Subtype.ext h)
  have hmem_cells : ∀ u : bishopEvenSet 3 n, (u.1 : ℤ × ℤ) ∈ threeColCells n 0 := by
    intro u
    have hu := mem_rectBoard_iff.mp u.1.2
    have hp : (u.1.1.1 + u.1.1.2) % 2 = 0 := u.2
    change 1 ≤ u.1.1.1 ∧ u.1.1.1 ≤ 3 ∧ 1 ≤ u.1.1.2 ∧ u.1.1.2 ≤ (n : ℤ) ∧
      (u.1.1.1 + u.1.1.2) % 2 = 0
    omega
  refine ⟨by omega, w', ?_, ?_⟩
  · rw [List.isKUniform_iff_count]
    intro u
    rw [count_eq_count_map_of_injective w' (fun u ↦ (u.1 : ℤ × ℤ)) hinj u, hmap]
    exact hw.2.1 u.1.1 (hmem_cells u)
  · rw [SimpleGraph.wordRepresents_iff]
    refine ⟨?_, ?_⟩
    · intro u
      have hmem : (u.1 : ℤ × ℤ) ∈ w := by
        have hcnt := hw.2.1 u.1.1 (hmem_cells u)
        exact List.count_pos_iff.mp (by omega)
      rw [← hmap, List.mem_map] at hmem
      obtain ⟨v, hv, hveq⟩ := hmem
      exact hinj hveq ▸ hv
    · intro u v huv
      rw [comap_adj, bishopGraph_adj, ← List.alternatesIn_map_iff_of_injective hinj u v w', hmap]
      exact hw.2.2 u.1.1 (hmem_cells u) v.1.1 (hmem_cells v) (fun h ↦ huv (hinj h))

private lemma bishop_3n_odd_isKWordRepresentable_two {n : ℕ} (hn : 2 ≤ n) :
    ((bishopGraph (rectBoard 3 n)).induce (bishopEvenSet 3 n)ᶜ).IsKWordRepresentable 2 := by
  obtain ⟨w, hw⟩ := exists_threeColValidWord (n := n) (par := 1) hn (by omega)
  let lift : ∀ x ∈ threeColCells n 1, ((bishopEvenSet 3 n)ᶜ : Set (rectBoard 3 n)) := fun x hx ↦
    ⟨⟨x, by
        have hx' : 1 ≤ x.1 ∧ x.1 ≤ 3 ∧ 1 ≤ x.2 ∧ x.2 ≤ (n : ℤ) ∧
            (x.1 + x.2) % 2 = 1 := hx
        rw [mem_rectBoard_iff]; omega⟩,
      by
        have hx' : 1 ≤ x.1 ∧ x.1 ≤ 3 ∧ 1 ≤ x.2 ∧ x.2 ≤ (n : ℤ) ∧
            (x.1 + x.2) % 2 = 1 := hx
        change (x.1 + x.2) % 2 ≠ 0
        omega⟩
  let w' : List ((bishopEvenSet 3 n)ᶜ : Set (rectBoard 3 n)) := w.pmap lift hw.1
  have hmap : w'.map (fun u ↦ (u.1 : ℤ × ℤ)) = w := by
    simp only [w', List.map_pmap, lift]
    exact List.pmap_eq_self.mpr (fun _ _ ↦ rfl)
  have hinj : Function.Injective
      (fun u : ((bishopEvenSet 3 n)ᶜ : Set (rectBoard 3 n)) ↦ (u.1 : ℤ × ℤ)) :=
    fun u v h ↦ Subtype.ext (Subtype.ext h)
  have hmem_cells : ∀ u : ((bishopEvenSet 3 n)ᶜ : Set (rectBoard 3 n)),
      (u.1 : ℤ × ℤ) ∈ threeColCells n 1 := by
    intro u
    have hu := mem_rectBoard_iff.mp u.1.2
    have hp : (u.1.1.1 + u.1.1.2) % 2 ≠ 0 := u.2
    change 1 ≤ u.1.1.1 ∧ u.1.1.1 ≤ 3 ∧ 1 ≤ u.1.1.2 ∧ u.1.1.2 ≤ (n : ℤ) ∧
      (u.1.1.1 + u.1.1.2) % 2 = 1
    omega
  refine ⟨by omega, w', ?_, ?_⟩
  · rw [List.isKUniform_iff_count]
    intro u
    rw [count_eq_count_map_of_injective w' (fun u ↦ (u.1 : ℤ × ℤ)) hinj u, hmap]
    exact hw.2.1 u.1.1 (hmem_cells u)
  · rw [SimpleGraph.wordRepresents_iff]
    refine ⟨?_, ?_⟩
    · intro u
      have hmem : (u.1 : ℤ × ℤ) ∈ w := by
        have hcnt := hw.2.1 u.1.1 (hmem_cells u)
        exact List.count_pos_iff.mp (by omega)
      rw [← hmap, List.mem_map] at hmem
      obtain ⟨v, hv, hveq⟩ := hmem
      exact hinj hveq ▸ hv
    · intro u v huv
      rw [comap_adj, bishopGraph_adj, ← List.alternatesIn_map_iff_of_injective hinj u v w', hmap]
      exact hw.2.2 u.1.1 (hmem_cells u) v.1.1 (hmem_cells v) (fun h ↦ huv (hinj h))

/-- $\mathrm{Bishop}_{3,n}$ is $2$-word-representable for all $n \ge 3$. -/
theorem bishop_3n_isKWordRepresentable_two {n : ℕ} (hn : 3 ≤ n) :
    (bishopGraph (rectBoard 3 n)).IsKWordRepresentable 2 :=
  SimpleGraph.IsKWordRepresentable.of_partition (bishopEvenSet 3 n)
    (bishopGraph_no_edge_between_parity 3 n) le_rfl
    (bishop_3n_even_isKWordRepresentable_two (by omega))
    (bishop_3n_odd_isKWordRepresentable_two (by omega))

/-- $\mathcal{R}(\mathrm{Bishop}_{3,n}) = 2$ for all $n \ge 1$. -/
theorem repNumENat_bishopGraph_three_n {n : ℕ} (hn : 1 ≤ n) :
    (bishopGraph (rectBoard 3 n)).repNumENat = 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact repNumENat_bishopGraph_m_one (by omega)
  have hn2' : 2 ≤ n := hn2
  rcases eq_or_lt_of_le hn2' with rfl | hn3
  · exact repNumENat_bishopGraph_m_two (by omega)
  let u : rectBoard 3 n := ⟨(1, 1), by rw [mem_rectBoard_iff]; omega⟩
  let v : rectBoard 3 n := ⟨(1, 2), by rw [mem_rectBoard_iff]; omega⟩
  refine SimpleGraph.repNumENat_eq_two_of_isKWordRepresentable_two
    (bishop_3n_isKWordRepresentable_two hn3) (u := u) (v := v) ?_ ?_
  · intro h; have := congrArg Subtype.val h; simp [u, v] at this
  · rw [bishopGraph_adj, bishopAdj_def]; simp [u, v]

/-- $\mathcal{R}(\mathrm{Bishop}_{n,3}) = 2$ for all $n \ge 1$. -/
theorem repNumENat_bishopGraph_n_three {n : ℕ} (hn : 1 ≤ n) :
    (bishopGraph (rectBoard n 3)).repNumENat = 2 :=
  (repNumENat_bishopGraph_comm n 3).trans (repNumENat_bishopGraph_three_n hn)

/-! ### Non-2-word-representability for $m, n \ge 4$ -/

/-- $\mathrm{Bishop}_{4,4}$ contains an induced triangular prism $K_2 \mathbin{\square} K_3$ and is
therefore not $2$-word-representable. -/
theorem not_isKWordRepresentable_two_bishopGraph_four_four :
    ¬ (bishopGraph (rectBoard 4 4)).IsKWordRepresentable 2 := by
  intro h
  have emb : ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))) ↪g
      bishopGraph (rectBoard 4 4) :=
    (rookGraphRectIso 2 3).symm.toEmbedding.trans
      (bishopLowerLeftEmbedding (m := 4) (n := 4) (by omega) le_rfl)
  exact SimpleGraph.not_isKWordRepresentable_two_triangularPrism (h.of_embedding emb)

/-- $\mathrm{Bishop}_{m,n}$ is not $2$-word-representable for any $m, n \ge 4$. -/
theorem not_isKWordRepresentable_two_bishopGraph {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    ¬ (bishopGraph (rectBoard m n)).IsKWordRepresentable 2 :=
  fun h ↦ not_isKWordRepresentable_two_bishopGraph_four_four
    (h.of_embedding (bishopGraphRectBoardEmbedding hm hn))

/-- $\mathcal{R}(\mathrm{Bishop}_{m,n}) \ge 3$ for all $m, n \ge 4$. -/
theorem three_le_repNumENat_bishopGraph {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    3 ≤ (bishopGraph (rectBoard m n)).repNumENat :=
  SimpleGraph.three_le_repNumENat_of_not_isKWordRepresentable_two
    (not_isKWordRepresentable_two_bishopGraph hm hn)

end Papers.arxiv_2609_22311
