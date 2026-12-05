module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanfang Chen, Jianfeng Hou, Xizhi Liu,
   Yixiao Zhang, Hongbin Zhao, "Turán numbers of $4$-uniform tight even cycles minus one edge",
   arXiv:2606.22828, https://arxiv.org/abs/2606.22828. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22828.BlowupAndRemoval

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Six-Vertex Local-to-Global Odd-Bipartite Structure and Removal Stability

This module formalizes Section 3.1 of Chen–Hou–Liu–Zhang–Zhao (`arXiv:2606.22828`), establishing
that any $4$-uniform hypergraph on at least $6$ vertices whose $6$-vertex induced subhypergraphs
all belong to the complete odd-bipartite types $Q_0, Q_1, Q_2, Q_3$ is globally complete
odd-bipartite, and deriving the general six-vertex removal stability theorem that eliminates the
exceptional types $Q_4$ and $Q_5$ via the $5$-vertex $3$-edge configuration $T_3$, proved in Lean
with standard axioms.

## Main declarations

- `Papers.arxiv_2606_22828.card_edges_induceSubtype_eq_card_filter_subset`: edge count of
  `H.induceSubtype S` as `#(H.edges.filter (· ⊆ S))`.
- `Papers.arxiv_2606_22828.isCompleteOddBipartite_of_induceSubtype_six`,
  `Papers.arxiv_2606_22828.isCompleteOddBipartite_of_six_vertex_types`: local-to-global
  characterization of complete odd-bipartite $4$-graphs from induced $6$-vertex subhypergraphs.
- `Papers.arxiv_2606_22828.fiveGraphT3`,
  `Papers.arxiv_2606_22828.isIso_fiveGraphT3_iff_card_edges_eq_three`: the $5$-vertex $3$-edge
  $4$-graph $T_3$ and its uniqueness up to isomorphism.
- `Papers.arxiv_2606_22828.indCount_fiveGraphT3_sixGraphQ_pos_iff`: among $Q_0, \dots, Q_5$,
  induced copies of $T_3$ occur precisely in $Q_4$ and $Q_5$.
- `Papers.arxiv_2606_22828.eq_of_induceSubtype_insert_isIso_fiveGraphT3`: uniqueness of
  $1$-vertex extensions of an edge $X$ to an induced copy of $T_3$ when all $6$-subsets lie in
  $\{Q_0, \dots, Q_5\}$.
- `Papers.arxiv_2606_22828.structure_from_six_vertex`: edit-distance stability to complete
  odd-bipartite $4$-graphs once all $6$-vertex types outside $\{Q_0, \dots, Q_5\}$ have $o(n^6)$
  induced copies.

## Source correspondence

All labels below refer to `main.tex`:

- `\label{LEM:final_structure}` (`\label{EQ:six_relation}`, L719–773):
  `isCompleteOddBipartite_of_induceSubtype_six`, `isCompleteOddBipartite_of_six_vertex_types`.
- `\label{CLM:T3_facts}` (L783–793): `fiveGraphT3`, `isIso_fiveGraphT3_iff_card_edges_eq_three`,
  `indCount_fiveGraphT3_sixGraphQ_pos_iff`.
- `\label{CLM:T3_unique}` (L795–817): `eq_of_induceSubtype_insert_isIso_fiveGraphT3`.
- `\label{PROP:structure_from_six_vertex}` (L713–715, L819–836):
  `three_mul_indCount_fiveGraphT3_le_card_edges`, `indCount_sixGraphQ_four_add_five_le`,
  `structure_from_six_vertex`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2606_22828

open TauCeti TauCeti.UniformHypergraph

/-! ### 1. Induced edge/degree counting and combinatorial swap helpers -/

private lemma subtype_map_of_subset {α : Type*} {s t : Finset α} [DecidablePred (· ∈ t)]
    (h : s ⊆ t) : (s.subtype (· ∈ t)).map (Function.Embedding.subtype _) = s := by
  ext x
  simp only [mem_map, Function.Embedding.coe_subtype, Subtype.exists, mem_subtype]
  exact ⟨fun ⟨_, _, hx, rfl⟩ ↦ hx, fun hx ↦ ⟨x, h hx, hx, rfl⟩⟩

/-- The number of hyperedges of the induced subhypergraph `H.induceSubtype S` equals the number of
hyperedges of `H` contained in `S`. -/
theorem card_edges_induceSubtype_eq_card_filter_subset {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (S : Finset V) :
    #(H.induceSubtype S).edges = #(H.edges.filter (· ⊆ S)) := by
  refine card_bij (fun e _ ↦ e.map (Function.Embedding.subtype _)) ?_
    (fun _ _ _ _ h ↦ (Finset.mapEmbedding (Function.Embedding.subtype _)).injective h) ?_
  · intro e he
    refine mem_filter.mpr ⟨mem_edges_induceSubtype_iff.mp he, fun v hv ↦ ?_⟩
    rcases mem_map.mp hv with ⟨x, _, rfl⟩
    exact x.2
  · intro f hf
    rcases mem_filter.mp hf with ⟨hfH, hfS⟩
    refine ⟨f.subtype (· ∈ S), ?_, subtype_map_of_subset hfS⟩
    rw [mem_edges_induceSubtype_iff, subtype_map_of_subset hfS]
    exact hfH

private lemma degree_induceSubtype_eq_card_filter {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (S : Finset V) (v : S) :
    (H.induceSubtype S).degree v = #(H.edges.filter fun e ↦ e ⊆ S ∧ v.1 ∈ e) := by
  rw [degree_def]
  refine card_bij (fun e _ ↦ e.map (Function.Embedding.subtype _)) ?_
    (fun _ _ _ _ h ↦ (Finset.mapEmbedding (Function.Embedding.subtype _)).injective h) ?_
  · intro e he
    rcases mem_incEdges_iff.mp he with ⟨heS, hv⟩
    refine mem_filter.mpr ⟨mem_edges_induceSubtype_iff.mp heS, ?_, mem_map_of_mem _ hv⟩
    intro x hx
    rcases mem_map.mp hx with ⟨u, _, rfl⟩
    exact u.2
  · intro f hf
    rcases mem_filter.mp hf with ⟨hfH, hfS, hvf⟩
    refine ⟨f.subtype (· ∈ S), mem_incEdges_iff.mpr ⟨?_, mem_subtype.mpr hvf⟩,
      subtype_map_of_subset hfS⟩
    rw [mem_edges_induceSubtype_iff, subtype_map_of_subset hfS]
    exact hfH

private lemma zmod_two_add_self (z : ZMod 2) : z + z = 0 := by
  fin_cases z <;> decide

private lemma zmod_two_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b h; decide

private lemma ite_one_zero_zmod_two_eq_iff {P : Prop} [Decidable P] {z : ZMod 2} :
    (if P then (1 : ZMod 2) else 0) = z ↔ (P ↔ z = 1) := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte, true_iff]
    revert z; decide
  · simp only [hP, ↓reduceIte, false_iff]
    revert z; decide

/-- If a function `g` on `m`-element subsets of `Ω` is invariant under single-element replacements
`insert p A ↦ insert q A`, then `g` is constant on all `m`-element subsets of `Ω`. -/
private lemma eq_of_one_swap_on_powersetCard {α β : Type*} [DecidableEq α] {Ω : Finset α} {m : ℕ}
    (g : Finset α → β)
    (hswap : ∀ (A : Finset α) (p q : α), A ⊆ Ω → #A = m - 1 →
      p ∈ Ω \ A → q ∈ Ω \ A → p ≠ q → g (insert p A) = g (insert q A)) :
    ∀ ⦃R R' : Finset α⦄, R ⊆ Ω → R' ⊆ Ω → #R = m → #R' = m → g R = g R' := by
  suffices hind : ∀ (d : ℕ) ⦃R R' : Finset α⦄, #(R \ R') = d →
      R ⊆ Ω → R' ⊆ Ω → #R = m → #R' = m → g R = g R' from
    fun R R' hR hR' hcR hcR' ↦ hind #(R \ R') rfl hR hR' hcR hcR'
  intro d
  induction d with
  | zero =>
    intro R R' hd _ _ hcR hcR'
    have hsub : R ⊆ R' := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hd)
    rw [eq_of_subset_of_card_le hsub (hcR'.trans_le hcR.symm.le)]
  | succ d' ih =>
    intro R R' hd hR hR' hcR hcR'
    rcases card_pos.mp (by omega : 0 < #(R \ R')) with ⟨p, hp⟩
    rcases mem_sdiff.mp hp with ⟨hpR, hpNotR'⟩
    have hd_symm : #(R' \ R) = d' + 1 := by
      have h1 := card_sdiff_add_card_inter R R'
      have h2 := card_sdiff_add_card_inter R' R
      rw [inter_comm] at h2
      omega
    rcases card_pos.mp (by omega : 0 < #(R' \ R)) with ⟨q, hq⟩
    rcases mem_sdiff.mp hq with ⟨hqR', hqNotR⟩
    have hpq : p ≠ q := fun h ↦ hqNotR (h ▸ hpR)
    let A : Finset α := R.erase p
    have hA_sub : A ⊆ Ω := (erase_subset p R).trans hR
    have hA_card : #A = m - 1 := by rw [card_erase_of_mem hpR, hcR]
    have hpA : p ∈ Ω \ A := mem_sdiff.mpr ⟨hR hpR, notMem_erase p R⟩
    have hqA : q ∈ Ω \ A := mem_sdiff.mpr ⟨hR' hqR', fun h ↦ hqNotR (mem_of_mem_erase h)⟩
    have hins_p : insert p A = R := insert_erase hpR
    let R₁ : Finset α := insert q A
    have hstep : g R = g R₁ := by
      rw [← hins_p]
      exact hswap A p q hA_sub hA_card hpA hqA hpq
    have hR₁_sub : R₁ ⊆ Ω := insert_subset_iff.mpr ⟨hR' hqR', hA_sub⟩
    have hR₁_card : #R₁ = m := by
      have hm_pos : 1 ≤ m := hcR ▸ card_pos.mpr ⟨p, hpR⟩
      rw [card_insert_of_notMem (fun h ↦ hqNotR (mem_of_mem_erase h)), hA_card]
      omega
    have hR₁_sdiff : R₁ \ R' = (R \ R').erase p := by
      ext x
      simp only [R₁, A, mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hxp, hxR⟩, hxNotR'⟩
        · exact absurd hqR' hxNotR'
        · exact ⟨hxp, hxR, hxNotR'⟩
      · rintro ⟨hxp, hxR, hxNotR'⟩
        exact ⟨Or.inr ⟨hxp, hxR⟩, hxNotR'⟩
    have hd₁ : #(R₁ \ R') = d' := by
      rw [hR₁_sdiff, card_erase_of_mem hp, hd]
      rfl
    exact hstep.trans (ih hd₁ hR₁_sub hR' hR₁_card hcR')

/-! ### 2. Local-to-global odd-bipartite characterization -/

private lemma exists_local_parity_sum_eq {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 4 V} {S : Finset V} (hS : IsCompleteOddBipartite (G.induceSubtype S)) :
    ∃ χ : V → ZMod 2, ∀ U : Finset V, U ⊆ S → #U = 4 →
      (if U ∈ G.edges then (1 : ZMod 2) else 0) = ∑ u ∈ U, χ u := by
  rcases isCompleteOddBipartite_iff_parityLabeling.mp hS with ⟨χ₀, hχ₀⟩
  let χ : V → ZMod 2 := fun v ↦ if hv : v ∈ S then χ₀ ⟨v, hv⟩ else 0
  refine ⟨χ, fun U hUS hU4 ↦ ?_⟩
  let e : Finset S := U.subtype (· ∈ S)
  have he_map : e.map (Function.Embedding.subtype _) = U := subtype_map_of_subset hUS
  have he_card : #e = 4 := by rw [← card_map (Function.Embedding.subtype _), he_map, hU4]
  have hmem : U ∈ G.edges ↔ ∑ x ∈ e, χ₀ x = 1 := by
    rw [← he_map, ← mem_edges_induceSubtype_iff, hχ₀ e he_card]
  have hsum : ∑ x ∈ e, χ₀ x = ∑ u ∈ U, χ u := by
    rw [← he_map, sum_map]
    refine sum_congr rfl fun x _ ↦ ?_
    simp [χ, x.2]
  rw [← hsum]
  exact ite_one_zero_zmod_two_eq_iff.mpr hmem

private lemma six_relation_of_local_parity {V : Type*} [DecidableEq V]
    {f : Finset V → ZMod 2} {S : Finset V} (hS6 : #S = 6) {χ : V → ZMod 2}
    (hχ : ∀ U : Finset V, U ⊆ S → #U = 4 → f U = ∑ u ∈ U, χ u)
    {a b c d : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    f (S \ {a, c}) + f (S \ {a, d}) + f (S \ {b, c}) + f (S \ {b, d}) = 0 := by
  have hterm : ∀ {x y : V}, x ∈ S → y ∈ S → x ≠ y →
      f (S \ {x, y}) = (∑ s ∈ S, χ s) + χ x + χ y := by
    intro x y hx hy hxy
    have hsub : ({x, y} : Finset V) ⊆ S := insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
    have hc4 : #(S \ {x, y}) = 4 := by rw [card_sdiff_of_subset hsub, hS6, card_pair hxy]
    rw [hχ (S \ {x, y}) sdiff_subset hc4]
    have hsplit : ∑ s ∈ S, χ s = (∑ u ∈ S \ {x, y}, χ u) + (χ x + χ y) := by
      rw [← sum_sdiff hsub, sum_pair hxy, add_comm]
    rw [hsplit]
    have hring : (∑ u ∈ S \ {x, y}, χ u + (χ x + χ y)) + χ x + χ y =
        (∑ u ∈ S \ {x, y}, χ u) + (χ x + χ x) + (χ y + χ y) := by ring
    simp only [hring, zmod_two_add_self, add_zero]
  rw [hterm ha hc hac, hterm ha hd had, hterm hb hc hbc, hterm hb hd hbd]
  set σ : ZMod 2 := ∑ s ∈ S, χ s
  have hring : (σ + χ a + χ c) + (σ + χ a + χ d) + (σ + χ b + χ c) + (σ + χ b + χ d) =
      (σ + σ) + (σ + σ) + (χ a + χ a) + (χ b + χ b) + (χ c + χ c) + (χ d + χ d) := by ring
  simp only [hring, zmod_two_add_self, add_zero]

private lemma sdiff_pair_of_four_insert {V : Type*} [DecidableEq V] {A : Finset V} {u v w t : V}
    (hvA : v ∉ A) (htA : t ∉ A) (huv : u ≠ v) (hut : u ≠ t) (hwv : w ≠ v) (hwt : w ≠ t) :
    insert u (insert v (insert w (insert t A))) \ {v, t} = insert u (insert w A) := by
  ext z
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl | hzA, hzv, hzt⟩
    · exact Or.inl rfl
    · exact absurd rfl hzv
    · exact Or.inr (Or.inl rfl)
    · exact absurd rfl hzt
    · exact Or.inr (Or.inr hzA)
  · rintro (rfl | rfl | hzA)
    · exact ⟨Or.inl rfl, huv, hut⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hwv, hwt⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr hzA))),
        fun h ↦ hvA (h ▸ hzA), fun h ↦ htA (h ▸ hzA)⟩

/-- If `G` is a $4$-uniform hypergraph on at least $6$ vertices whose induced subhypergraph on
every $6$-element vertex subset is complete odd-bipartite, then `G` is complete odd-bipartite. -/
theorem isCompleteOddBipartite_of_induceSubtype_six {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 4 V} (hV : 6 ≤ Fintype.card V)
    (hS_odd : ∀ S : Finset V, #S = 6 → IsCompleteOddBipartite (G.induceSubtype S)) :
    IsCompleteOddBipartite G := by
  classical
  let f : Finset V → ZMod 2 := fun e ↦ if e ∈ G.edges then 1 else 0
  have hsix_rel : ∀ {S : Finset V}, #S = 6 → ∀ {a b c d : V},
      a ∈ S → b ∈ S → c ∈ S → d ∈ S → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      f (S \ {a, c}) + f (S \ {a, d}) + f (S \ {b, c}) + f (S \ {b, d}) = 0 := by
    intro S hS6 a b c d ha hb hc hd hac had hbc hbd
    rcases exists_local_parity_sum_eq (hS_odd S hS6) with ⟨χ, hχ⟩
    exact six_relation_of_local_parity hS6 hχ ha hb hc hd hac had hbc hbd
  -- For distinct `x ≠ y`, `f (insert x R) + f (insert y R)` is independent of `R ∈ (univ \ {x,y})`
  have hy_indep : ∀ {x y : V}, x ≠ y → ∀ ⦃R R' : Finset V⦄,
      R ⊆ univ \ {x, y} → R' ⊆ univ \ {x, y} → #R = 3 → #R' = 3 →
      f (insert x R) + f (insert y R) = f (insert x R') + f (insert y R') := by
    intro x y hxy
    refine eq_of_one_swap_on_powersetCard (Ω := univ \ {x, y}) (m := 3)
      (fun R ↦ f (insert x R) + f (insert y R)) ?_
    intro A p q hA_sub hA_card hp hq hpq
    rcases mem_sdiff.mp hp with ⟨hp_xy, hpNotA⟩
    rcases mem_sdiff.mp hq with ⟨hq_xy, hqNotA⟩
    have hpxy : p ≠ x ∧ p ≠ y := by simpa [not_or] using hp_xy
    have hqxy : q ≠ x ∧ q ≠ y := by simpa [not_or] using hq_xy
    have hxNotA : x ∉ A := fun hxA ↦ by simpa using hA_sub hxA
    have hyNotA : y ∉ A := fun hyA ↦ by simpa using hA_sub hyA
    let S : Finset V := insert x (insert y (insert p (insert q A)))
    have hS6 : #S = 6 := by
      dsimp only [S]
      rw [card_insert_of_notMem (by simp [hxy, hpxy.1.symm, hqxy.1.symm, hxNotA]),
        card_insert_of_notMem (by simp [hpxy.2.symm, hqxy.2.symm, hyNotA]),
        card_insert_of_notMem (by simp [hpq, hpNotA]),
        card_insert_of_notMem hqNotA, hA_card]
    have hperm1 : S = insert x (insert q (insert p (insert y A))) := by
      dsimp only [S]; rw [insert_comm p q, insert_comm y q, insert_comm y p]
    have hperm2 : S = insert y (insert q (insert p (insert x A))) := by
      dsimp only [S]; rw [insert_comm x y, insert_comm p q, insert_comm x q, insert_comm x p]
    have hperm3 : S = insert x (insert p (insert q (insert y A))) := by
      dsimp only [S]; rw [insert_comm y p, insert_comm y q]
    have hperm4 : S = insert y (insert p (insert q (insert x A))) := by
      dsimp only [S]; rw [insert_comm x y, insert_comm x p, insert_comm x q]
    have hS_qy : S \ {q, y} = insert x (insert p A) := by
      rw [hperm1]
      exact sdiff_pair_of_four_insert hqNotA hyNotA hqxy.1.symm hxy hpq hpxy.2
    have hS_qx : S \ {q, x} = insert y (insert p A) := by
      rw [hperm2]
      exact sdiff_pair_of_four_insert hqNotA hxNotA hqxy.2.symm hxy.symm hpq hpxy.1
    have hS_py : S \ {p, y} = insert x (insert q A) := by
      rw [hperm3]
      exact sdiff_pair_of_four_insert hpNotA hyNotA hpxy.1.symm hxy hpq.symm hqxy.2
    have hS_px : S \ {p, x} = insert y (insert q A) := by
      rw [hperm4]
      exact sdiff_pair_of_four_insert hpNotA hxNotA hpxy.2.symm hxy.symm hpq.symm hqxy.1
    have hrel := hsix_rel hS6
      (a := q) (b := p) (c := y) (d := x)
      (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
      hqxy.2 hqxy.1 hpxy.2 hpxy.1
    rw [hS_qy, hS_qx, hS_py, hS_px,
      add_assoc (f (insert x (insert p A)) + f (insert y (insert p A)))] at hrel
    exact zmod_two_eq_of_add_eq_zero hrel
  -- Define `yVal x y hxy` using any `3`-subset of `univ \ {x, y}`
  have hex_R2 : ∀ x y : V, x ≠ y → ∃ R : Finset V, R ⊆ univ \ {x, y} ∧ #R = 3 := by
    intro x y hxy
    refine exists_subset_card_eq ?_
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair hxy]
    omega
  let yVal (x y : V) (hxy : x ≠ y) : ZMod 2 :=
    f (insert x (hex_R2 x y hxy).choose) + f (insert y (hex_R2 x y hxy).choose)
  have hyVal_eq : ∀ {x y : V} (hxy : x ≠ y) {R : Finset V},
      R ⊆ univ \ {x, y} → #R = 3 → yVal x y hxy = f (insert x R) + f (insert y R) := by
    intro x y hxy R hR hcR
    have hch := (hex_R2 x y hxy).choose_spec
    exact hy_indep hxy hch.1 hR hch.2 hcR
  have hyVal_symm : ∀ {x y : V} (hxy : x ≠ y), yVal x y hxy = yVal y x hxy.symm := by
    intro x y hxy
    rcases hex_R2 x y hxy with ⟨R, hR, hcR⟩
    have hR' : R ⊆ univ \ {y, x} := by rwa [pair_comm]
    rw [hyVal_eq hxy hR hcR, hyVal_eq hxy.symm hR' hcR, add_comm]
  have hyVal_tri : ∀ {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z),
      yVal x y hxy + yVal y z hyz + yVal x z hxz = 0 := by
    intro x y z hxy hyz hxz
    have hc_compl : 3 ≤ #(univ \ ({x, y, z} : Finset V)) := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ,
        card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
      omega
    rcases exists_subset_card_eq hc_compl with ⟨R, hR, hcR⟩
    have hR_xy : R ⊆ univ \ {x, y} :=
      hR.trans (sdiff_subset_sdiff Subset.rfl fun w hw ↦ by
        rcases mem_insert.mp hw with rfl | hw'
        · simp
        · simp [mem_singleton.mp hw'])
    have hR_yz : R ⊆ univ \ {y, z} :=
      hR.trans (sdiff_subset_sdiff Subset.rfl (subset_insert x {y, z}))
    have hR_xz : R ⊆ univ \ {x, z} :=
      hR.trans (sdiff_subset_sdiff Subset.rfl fun w hw ↦ by
        rcases mem_insert.mp hw with rfl | hw'
        · simp
        · simp [mem_singleton.mp hw'])
    rw [hyVal_eq hxy hR_xy hcR, hyVal_eq hyz hR_yz hcR, hyVal_eq hxz hR_xz hcR]
    have hring : (f (insert x R) + f (insert y R)) + (f (insert y R) + f (insert z R)) +
        (f (insert x R) + f (insert z R)) =
        (f (insert x R) + f (insert x R)) + (f (insert y R) + f (insert y R)) +
          (f (insert z R) + f (insert z R)) := by ring
    simp only [hring, zmod_two_add_self, add_zero]
  -- Fix `v₀ : V` and define global vertex labels `lam : V → ZMod 2`
  have hV_pos : 0 < Fintype.card V := by omega
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hV_pos
  let lam : V → ZMod 2 := fun v ↦ if hv : v = v₀ then 0 else yVal v₀ v (Ne.symm hv)
  have hyVal_lam : ∀ {x y : V} (hxy : x ≠ y), yVal x y hxy = lam x + lam y := by
    intro x y hxy
    by_cases hx : x = v₀
    · subst hx
      simp [lam, hxy.symm]
    · by_cases hy : y = v₀
      · subst hy
        simp only [lam, hx, ↓reduceDIte, add_zero]
        exact hyVal_symm hxy
      · have htri := hyVal_tri (Ne.symm hx) hxy (Ne.symm hy)
        have heq : yVal x y hxy + (yVal v₀ x (Ne.symm hx) + yVal v₀ y (Ne.symm hy)) = 0 := by
          calc yVal x y hxy + (yVal v₀ x (Ne.symm hx) + yVal v₀ y (Ne.symm hy))
              = yVal v₀ x (Ne.symm hx) + yVal x y hxy + yVal v₀ y (Ne.symm hy) := by ring
            _ = 0 := htri
        simp only [lam, hx, hy, ↓reduceDIte]
        exact zmod_two_eq_of_add_eq_zero heq
  -- Show `h U := f U + ∑ u ∈ U, lam u` is constant on all `4`-subsets of `V`
  let h : Finset V → ZMod 2 := fun U ↦ f U + ∑ u ∈ U, lam u
  have hh_const : ∀ ⦃U W : Finset V⦄, #U = 4 → #W = 4 → h U = h W := by
    intro U W hU hW
    refine eq_of_one_swap_on_powersetCard (Ω := univ) (m := 4) h ?_
      (subset_univ U) (subset_univ W) hU hW
    intro A x y _ hA3 hx hy hxy
    have hxNotA : x ∉ A := (mem_sdiff.mp hx).2
    have hyNotA : y ∉ A := (mem_sdiff.mp hy).2
    have hA_xy : A ⊆ univ \ {x, y} := fun a ha ↦ mem_sdiff.mpr ⟨mem_univ a, by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun hax ↦ hxNotA (hax ▸ ha), fun hay ↦ hyNotA (hay ▸ ha)⟩⟩
    have hsum : h (insert x A) + h (insert y A) = 0 := by
      dsimp only [h]
      rw [sum_insert hxNotA, sum_insert hyNotA]
      have hring : (f (insert x A) + (lam x + ∑ a ∈ A, lam a)) +
          (f (insert y A) + (lam y + ∑ a ∈ A, lam a)) =
          (f (insert x A) + f (insert y A)) + (lam x + lam y) +
            ((∑ a ∈ A, lam a) + ∑ a ∈ A, lam a) := by ring
      rw [hring, ← hyVal_eq hxy hA_xy hA3, ← hyVal_lam hxy]
      simp only [zmod_two_add_self, add_zero]
    exact zmod_two_eq_of_add_eq_zero hsum
  -- Prove the constant value `c` on a `6`-subset `S` equals `0`
  rcases exists_subset_card_eq (s := (univ : Finset V))
    (by simpa using hV : 6 ≤ #(univ : Finset V)) with ⟨S, _, hS6⟩
  rcases exists_subset_card_eq (s := S) (by omega : 4 ≤ #S) with ⟨U₀, hU₀S, hU₀4⟩
  rcases exists_local_parity_sum_eq (hS_odd S hS6) with ⟨χS, hχS⟩
  let τ : V → ZMod 2 := fun v ↦ χS v + lam v
  have hτ_sum : ∀ {U : Finset V}, U ⊆ S → #U = 4 → ∑ u ∈ U, τ u = h U₀ := by
    intro U hUS hU4
    calc ∑ u ∈ U, τ u
        = (∑ u ∈ U, χS u) + ∑ u ∈ U, lam u := sum_add_distrib
      _ = f U + ∑ u ∈ U, lam u := by rw [← hχS U hUS hU4]
      _ = h U := rfl
      _ = h U₀ := hh_const hU4 hU₀4
  have hτ_const : ∀ {x y : V}, x ∈ S → y ∈ S → τ x = τ y := by
    intro x y hx hy
    by_cases hxy : x = y
    · rw [hxy]
    · have hsub_xy : ({x, y} : Finset V) ⊆ S :=
        insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
      have hc_rem : 3 ≤ #(S \ {x, y}) := by
        rw [card_sdiff_of_subset hsub_xy, hS6, card_pair hxy]
        decide
      rcases exists_subset_card_eq hc_rem with ⟨R, hRS, hcR⟩
      have hxNotR : x ∉ R := fun hxR ↦ by simpa using (mem_sdiff.mp (hRS hxR)).2
      have hyNotR : y ∉ R := fun hyR ↦ by simpa using (mem_sdiff.mp (hRS hyR)).2
      have hRS_sub : R ⊆ S := hRS.trans sdiff_subset
      have h1 := hτ_sum (insert_subset_iff.mpr ⟨hx, hRS_sub⟩)
        (by rw [card_insert_of_notMem hxNotR, hcR])
      have h2 := hτ_sum (insert_subset_iff.mpr ⟨hy, hRS_sub⟩)
        (by rw [card_insert_of_notMem hyNotR, hcR])
      rw [sum_insert hxNotR] at h1
      rw [sum_insert hyNotR] at h2
      have hadd : τ x + τ y = 0 := by
        have h3 : (τ x + ∑ r ∈ R, τ r) + (τ y + ∑ r ∈ R, τ r) = h U₀ + h U₀ :=
          congrArg₂ (· + ·) h1 h2
        have hring : (τ x + ∑ r ∈ R, τ r) + (τ y + ∑ r ∈ R, τ r) =
            (τ x + τ y) + ((∑ r ∈ R, τ r) + ∑ r ∈ R, τ r) := by ring
        simp only [hring, zmod_two_add_self, add_zero] at h3
        exact h3
      exact zmod_two_eq_of_add_eq_zero hadd
  rcases card_pos.mp (by omega : 0 < #U₀) with ⟨s₀, hs₀U₀⟩
  have hs₀S : s₀ ∈ S := hU₀S hs₀U₀
  have hhU₀_zero : h U₀ = 0 := by
    rw [← hτ_sum hU₀S hU₀4,
      sum_congr rfl fun u hu ↦ hτ_const (hU₀S hu) hs₀S,
      sum_const, hU₀4, nsmul_eq_mul]
    have h4 : ((4 : ℕ) : ZMod 2) = 0 := by decide
    rw [h4, zero_mul]
  refine isCompleteOddBipartite_iff_parityLabeling.mpr ⟨lam, fun e he4 ↦ ?_⟩
  have hfe : f e = ∑ x ∈ e, lam x :=
    zmod_two_eq_of_add_eq_zero ((hh_const he4 hU₀4).trans hhU₀_zero)
  exact ite_one_zero_zmod_two_eq_iff.mp hfe

/-- If `G` is a $4$-uniform hypergraph on at least $6$ vertices such that every induced $6$-vertex
subhypergraph is isomorphic to one of `sixGraphQ 0`, `sixGraphQ 1`, `sixGraphQ 2`, `sixGraphQ 3`,
then `G` is complete odd-bipartite. -/
theorem isCompleteOddBipartite_of_six_vertex_types {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 4 V} (hV : 6 ≤ Fintype.card V)
    (hS : ∀ S : Finset V, #S = 6 →
      ∃ i : Fin 4, (G.induceSubtype S).IsIso (sixGraphQ ⟨i.1, by omega⟩)) :
    IsCompleteOddBipartite G :=
  isCompleteOddBipartite_of_induceSubtype_six hV fun S hS6 ↦
    (isCompleteOddBipartite_iff_isIso_sixGraphQ (by simpa [Fintype.card_coe] using hS6)).mpr
      (hS S hS6)

/-! ### 3. The $5$-vertex $3$-edge $4$-graph $T_3$ and Claims 3.4 & 3.5 -/

/-- The representative $5$-vertex $4$-uniform hypergraph $T_3$ on `Fin 5` with edge set
`{0123, 0124, 0234}` (`3` hyperedges). -/
@[expose]
def fiveGraphT3 : UniformHypergraph 4 (Fin 5) where
  edges := { {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 2, 3, 4} }
  edge_card := by decide

/-- Definitional unfolding of `fiveGraphT3.edges`. -/
lemma fiveGraphT3_edges_def :
    fiveGraphT3.edges = { {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 2, 3, 4} } := rfl

/-- `fiveGraphT3` has `3` hyperedges. -/
@[simp]
theorem card_edges_fiveGraphT3 : #fiveGraphT3.edges = 3 := by decide

private lemma univ_sdiff_singleton_mem_fiveGraphT3_iff (j : Fin 5) :
    univ \ {j} ∈ fiveGraphT3.edges ↔ j ∈ ({1, 3, 4} : Finset (Fin 5)) := by
  fin_cases j <;> decide

/-- Up to isomorphism, `fiveGraphT3` is the unique $4$-uniform hypergraph on $5$ vertices with
exactly $3$ hyperedges. -/
theorem isIso_fiveGraphT3_iff_card_edges_eq_three {W : Type*} [Fintype W]
    {K : UniformHypergraph 4 W} (hW : Fintype.card W = 5) :
    K.IsIso fiveGraphT3 ↔ #K.edges = 3 := by
  classical
  refine ⟨fun hiso ↦ ?_, fun hcard ↦ ?_⟩
  · rcases isIso_iff.mp hiso with ⟨φ⟩
    rw [φ.card_edges_eq, card_edges_fiveGraphT3]
  · let C : Finset W := univ.filter fun w : W ↦ univ \ {w} ∈ K.edges
    have hC_card : #C = 3 := by
      rw [← hcard]
      refine card_bij (fun w _ ↦ univ \ {w}) (fun w hw ↦ (mem_filter.mp hw).2) ?_ ?_
      · intro w₁ _ w₂ _ hEq
        have hs : ({w₁} : Finset W) = {w₂} := by
          have h1 : univ \ (univ \ ({w₁} : Finset W)) = {w₁} := by ext z; simp
          have h2 : univ \ (univ \ ({w₂} : Finset W)) = {w₂} := by ext z; simp
          rw [← h1, ← h2, hEq]
        exact singleton_injective hs
      · intro e he
        have he4 : #e = 4 := K.edge_card e he
        have hc1 : #(univ \ e) = 1 := by
          rw [card_sdiff_of_subset (subset_univ e), card_univ, hW, he4]
        rcases card_eq_one.mp hc1 with ⟨w, hw⟩
        have he_eq : univ \ {w} = e := by rw [← hw]; ext z; simp
        exact ⟨w, mem_filter.mpr ⟨mem_univ w, he_eq.symm ▸ he⟩, he_eq⟩
    let C₀ : Finset (Fin 5) := {1, 3, 4}
    have hC₀_card : #C₀ = 3 := by decide
    have hcompl_card : #(univ \ C) = #(univ \ C₀) := by
      rw [card_sdiff_of_subset (subset_univ C), card_sdiff_of_subset (subset_univ C₀),
        card_univ, card_univ, hW, Fintype.card_fin, hC_card, hC₀_card]
    let e₁ : C ≃ C₀ := Fintype.equivOfCardEq (by simp [Fintype.card_coe, hC_card, hC₀_card])
    let e₂ : ↑(univ \ C) ≃ ↑(univ \ C₀) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcompl_card])
    let φ : W ≃ Fin 5 :=
      { toFun := fun w ↦
          if hw : w ∈ C then (e₁ ⟨w, hw⟩).1 else (e₂ ⟨w, mem_sdiff.mpr ⟨mem_univ w, hw⟩⟩).1
        invFun := fun j ↦
          if hj : j ∈ C₀ then (e₁.symm ⟨j, hj⟩).1
          else (e₂.symm ⟨j, mem_sdiff.mpr ⟨mem_univ j, hj⟩⟩).1
        left_inv := fun w ↦ by
          by_cases hw : w ∈ C
          · simp [hw, (e₁ ⟨w, hw⟩).2]
          · have hnot : (e₂ ⟨w, mem_sdiff.mpr ⟨mem_univ w, hw⟩⟩).1 ∉ C₀ :=
              (mem_sdiff.mp (e₂ ⟨w, mem_sdiff.mpr ⟨mem_univ w, hw⟩⟩).2).2
            simp [hw, hnot]
        right_inv := fun j ↦ by
          by_cases hj : j ∈ C₀
          · simp [hj, (e₁.symm ⟨j, hj⟩).2]
          · have hnot : (e₂.symm ⟨j, mem_sdiff.mpr ⟨mem_univ j, hj⟩⟩).1 ∉ C :=
              (mem_sdiff.mp (e₂.symm ⟨j, mem_sdiff.mpr ⟨mem_univ j, hj⟩⟩).2).2
            simp [hj, hnot] }
    have hφC : ∀ w : W, φ w ∈ C₀ ↔ w ∈ C := fun w ↦ by
      dsimp only [φ, Equiv.coe_fn_mk]
      split_ifs with hw
      · exact ⟨fun _ ↦ hw, fun _ ↦ (e₁ ⟨w, hw⟩).2⟩
      · have hnot : (e₂ ⟨w, mem_sdiff.mpr ⟨mem_univ w, hw⟩⟩).1 ∉ C₀ :=
          (mem_sdiff.mp (e₂ ⟨w, mem_sdiff.mpr ⟨mem_univ w, hw⟩⟩).2).2
        exact ⟨fun h ↦ absurd h hnot, fun h ↦ absurd h hw⟩
    refine isIso_iff.mpr ⟨⟨φ, fun e he4 ↦ ?_⟩⟩
    have hc1 : #(univ \ e) = 1 := by
      rw [card_sdiff_of_subset (subset_univ e), card_univ, hW, he4]
    rcases card_eq_one.mp hc1 with ⟨w, hw⟩
    have he_eq : e = univ \ {w} := by rw [← hw]; ext z; simp
    have hmap_eq : (univ \ {w}).map φ.toEmbedding = univ \ {φ w} := by
      ext j
      simp only [mem_map, Equiv.coe_toEmbedding, mem_sdiff, mem_univ, mem_singleton, true_and]
      refine ⟨?_, fun hjw ↦ ⟨φ.symm j, fun hEq ↦ hjw (by rw [← hEq, φ.apply_symm_apply]),
        φ.apply_symm_apply j⟩⟩
      rintro ⟨u, huw, rfl⟩
      exact φ.injective.ne huw
    rw [he_eq, hmap_eq, univ_sdiff_singleton_mem_fiveGraphT3_iff, hφC]
    exact ⟨fun h ↦ mem_filter.mpr ⟨mem_univ w, h⟩, fun h ↦ (mem_filter.mp h).2⟩

private lemma b4PartCount_five_ne_three_fin : ∀ j : Fin 6, b4PartCount 5 j.1 ≠ 3 := by
  intro j; rw [b4PartCount_def]; fin_cases j <;> decide

private lemma b4PartCount_five_ne_three (a : ℕ) (ha : a ≤ 5) : b4PartCount 5 a ≠ 3 :=
  b4PartCount_five_ne_three_fin ⟨a, by omega⟩

/-- Among the six $6$-vertex $4$-graphs `sixGraphQ 0, ..., sixGraphQ 5`, an induced copy of
`fiveGraphT3` occurs if and only if the index is `4` or `5`. -/
theorem indCount_fiveGraphT3_sixGraphQ_pos_iff (i : Fin 6) :
    0 < indCount fiveGraphT3 (sixGraphQ i) ↔ i = 4 ∨ i = 5 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, indCount_eq_zero_iff, Fintype.card_fin]
  push Not
  constructor
  · rintro ⟨S, hS5, hiso⟩
    by_contra hnot
    push Not at hnot
    have hi4 : i.1 < 4 := by fin_cases i <;> simp_all
    have hodd : IsCompleteOddBipartite ((sixGraphQ ⟨i.1, by omega⟩).induceSubtype S) :=
      isCompleteOddBipartite_induceSubtype
        (isCompleteOddBipartite_sixGraphQ_of_lt_four ⟨i.1, hi4⟩) S
    have heq_i : (⟨i.1, by omega⟩ : Fin 6) = i := Fin.ext rfl
    rw [heq_i] at hodd
    rcases isCompleteOddBipartite_iff.mp hodd with ⟨X, Y, hdisj, hunion, hEq⟩
    have hcard3 : #((sixGraphQ i).induceSubtype S).edges = 3 :=
      (isIso_fiveGraphT3_iff_card_edges_eq_three (by rw [Fintype.card_coe]; exact hS5)).mp hiso
    have hsum : #X + #Y = 5 := by
      rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_coe, hS5]
    have hb4 : b4PartCount 5 #X = 3 := by
      rw [b4PartCount_def, show 5 - #X = #Y by omega, ← card_edges_oddBipartite_two hdisj,
        ← hEq, hcard3]
    exact b4PartCount_five_ne_three #X (by omega) hb4
  · rintro (rfl | rfl)
    · let S : Finset (Fin 6) := {0, 1, 2, 3, 4}
      have hS5 : #S = 5 := by decide
      refine ⟨S, hS5,
        (isIso_fiveGraphT3_iff_card_edges_eq_three (by rw [Fintype.card_coe]; exact hS5)).mpr ?_⟩
      rw [card_edges_induceSubtype_eq_card_filter_subset]
      decide
    · let S : Finset (Fin 6) := {0, 2, 3, 4, 5}
      have hS5 : #S = 5 := by decide
      refine ⟨S, hS5,
        (isIso_fiveGraphT3_iff_card_edges_eq_three (by rw [Fintype.card_coe]; exact hS5)).mpr ?_⟩
      rw [card_edges_induceSubtype_eq_card_filter_subset]
      decide

private lemma degree_sixGraphQ_five_zero : (sixGraphQ 5).degree 0 = 9 := by
  rw [degree_def, incEdges_def]; decide

private lemma degree_sixGraphQ_four_eq_four_iff (v : Fin 6) :
    (sixGraphQ 4).degree v = 4 ↔ v = 2 ∨ v = 5 := by
  rw [degree_def, incEdges_def]
  fin_cases v <;> decide

private lemma card_edges_sixGraphQ_four_containing_two_five :
    #((sixGraphQ 4).edges.filter fun e ↦ (2 : Fin 6) ∈ e ∧ (5 : Fin 6) ∈ e) = 1 := by decide

/-- If every induced $6$-vertex subhypergraph of `G` is isomorphic to one of `sixGraphQ 0..5`, then
each hyperedge `X ∈ G.edges` admits at most one vertex `u ∈ univ \ X` such that
`G.induceSubtype (insert u X)` is isomorphic to `fiveGraphT3`. -/
theorem eq_of_induceSubtype_insert_isIso_fiveGraphT3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 4 V}
    (hG : ∀ S : Finset V, #S = 6 → ∃ i : Fin 6, (G.induceSubtype S).IsIso (sixGraphQ i))
    {X : Finset V} (hX : X ∈ G.edges) {u₁ u₂ : V} (hu₁ : u₁ ∈ univ \ X) (hu₂ : u₂ ∈ univ \ X)
    (hT₁ : (G.induceSubtype (insert u₁ X)).IsIso fiveGraphT3)
    (hT₂ : (G.induceSubtype (insert u₂ X)).IsIso fiveGraphT3) :
    u₁ = u₂ := by
  by_contra h12
  have hu₁X : u₁ ∉ X := (mem_sdiff.mp hu₁).2
  have hu₂X : u₂ ∉ X := (mem_sdiff.mp hu₂).2
  have hX4 : #X = 4 := G.edge_card X hX
  have hcY₁ : #(insert u₁ X) = 5 := by rw [card_insert_of_notMem hu₁X, hX4]
  have hcY₂ : #(insert u₂ X) = 5 := by rw [card_insert_of_notMem hu₂X, hX4]
  let S : Finset V := insert u₂ (insert u₁ X)
  have hu₂NotY₁ : u₂ ∉ insert u₁ X := by simp [Ne.symm h12, hu₂X]
  have hS6 : #S = 6 := by rw [card_insert_of_notMem hu₂NotY₁, hcY₁]
  let Q : UniformHypergraph 4 S := G.induceSubtype S
  rcases hG S hS6 with ⟨i, hiso⟩
  -- First show `Q` contains an induced copy of `fiveGraphT3`, forcing `i = 4 ∨ i = 5`
  have hpos_Q : 0 < indCount fiveGraphT3 Q := by
    rw [Nat.pos_iff_ne_zero, ne_eq, indCount_eq_zero_iff, Fintype.card_fin]
    push Not
    let T₁ : Finset S := (insert u₁ X).subtype (· ∈ S)
    have hY₁S : insert u₁ X ⊆ S := subset_insert u₂ (insert u₁ X)
    have hT₁_card : #T₁ = 5 := by
      rw [← card_map (Function.Embedding.subtype _), subtype_map_of_subset hY₁S, hcY₁]
    refine ⟨T₁, hT₁_card, (isIso_fiveGraphT3_iff_card_edges_eq_three
      (by rw [Fintype.card_coe]; exact hT₁_card)).mpr ?_⟩
    have hc3 : #(G.edges.filter (· ⊆ insert u₁ X)) = 3 := by
      rw [← card_edges_induceSubtype_eq_card_filter_subset]
      exact (isIso_fiveGraphT3_iff_card_edges_eq_three
        (by rw [Fintype.card_coe]; exact hcY₁)).mp hT₁
    rw [card_edges_induceSubtype_eq_card_filter_subset, ← hc3]
    refine card_bij (fun e _ ↦ e.map (Function.Embedding.subtype _)) ?_
      (fun _ _ _ _ h ↦ (Finset.mapEmbedding (Function.Embedding.subtype _)).injective h) ?_
    · intro e he
      rcases mem_filter.mp he with ⟨heQ, heT₁⟩
      refine mem_filter.mpr ⟨mem_edges_induceSubtype_iff.mp heQ, fun v hv ↦ ?_⟩
      rcases mem_map.mp hv with ⟨s, hs, rfl⟩
      exact mem_subtype.mp (heT₁ hs)
    · intro f hf
      rcases mem_filter.mp hf with ⟨hfG, hfY₁⟩
      have hfS : f ⊆ S := hfY₁.trans hY₁S
      refine ⟨f.subtype (· ∈ S), mem_filter.mpr ⟨?_, fun s hs ↦ mem_subtype.mpr
        (hfY₁ (mem_subtype.mp hs))⟩, subtype_map_of_subset hfS⟩
      rw [mem_edges_induceSubtype_iff, subtype_map_of_subset hfS]
      exact hfG
  rw [indCount_congr_right fiveGraphT3 hiso] at hpos_Q
  have hi45 : i = 4 ∨ i = 5 := (indCount_fiveGraphT3_sixGraphQ_pos_iff i).mp hpos_Q
  -- Partition `ES := G.edges.filter (· ⊆ S)` into `E₁ ∪ E₂` and `E₁₂`
  let ES : Finset (Finset V) := G.edges.filter (· ⊆ S)
  let E₁ : Finset (Finset V) := G.edges.filter (· ⊆ insert u₁ X)
  let E₂ : Finset (Finset V) := G.edges.filter (· ⊆ insert u₂ X)
  let E₁₂ : Finset (Finset V) := ES.filter fun e ↦ u₁ ∈ e ∧ u₂ ∈ e
  have hcE₁ : #E₁ = 3 := by
    rw [← card_edges_induceSubtype_eq_card_filter_subset]
    exact (isIso_fiveGraphT3_iff_card_edges_eq_three
      (by rw [Fintype.card_coe]; exact hcY₁)).mp hT₁
  have hcE₂ : #E₂ = 3 := by
    rw [← card_edges_induceSubtype_eq_card_filter_subset]
    exact (isIso_fiveGraphT3_iff_card_edges_eq_three
      (by rw [Fintype.card_coe]; exact hcY₂)).mp hT₂
  have hE_inter : E₁ ∩ E₂ = {X} := by
    ext e
    simp only [E₁, E₂, mem_inter, mem_filter, mem_singleton]
    refine ⟨fun ⟨⟨heG, he₁⟩, ⟨_, he₂⟩⟩ ↦ ?_, fun heEq ↦ ?_⟩
    · have heX : e ⊆ X := fun v hv ↦ by
        rcases mem_insert.mp (he₁ hv) with hv1 | hvX
        · rcases mem_insert.mp (he₂ hv) with hv2 | hvX
          · exact absurd (hv1.symm.trans hv2) h12
          · exact hvX
        · exact hvX
      exact eq_of_subset_of_card_le heX (hX4.trans_le (G.edge_card e heG).symm.le)
    · rw [heEq]
      exact ⟨⟨hX, subset_insert u₁ X⟩, ⟨hX, subset_insert u₂ X⟩⟩
  have hc_union : #(E₁ ∪ E₂) = 5 := by
    have h := card_union_add_card_inter E₁ E₂
    rw [hcE₁, hcE₂, hE_inter, card_singleton] at h
    omega
  have hES_part : E₁ ∪ E₂ = ES.filter fun e ↦ ¬ (u₁ ∈ e ∧ u₂ ∈ e) := by
    ext e
    simp only [ES, E₁, E₂, mem_union, mem_filter]
    constructor
    · rintro (⟨heG, he₁⟩ | ⟨heG, he₂⟩)
      · refine ⟨⟨heG, he₁.trans (subset_insert u₂ _)⟩, fun ⟨_, hu₂e⟩ ↦ hu₂NotY₁ (he₁ hu₂e)⟩
      · refine ⟨⟨heG, fun v hv ↦ ?_⟩, fun ⟨hu₁e, _⟩ ↦ ?_⟩
        · rcases mem_insert.mp (he₂ hv) with hv2 | hvX
          · rw [hv2]; exact mem_insert_self u₂ _
          · exact mem_insert_of_mem (mem_insert_of_mem hvX)
        · rcases mem_insert.mp (he₂ hu₁e) with hEq | hu₁X'
          · exact h12 hEq
          · exact hu₁X hu₁X'
    · rintro ⟨⟨heG, heS⟩, hnot⟩
      by_cases hu₂e : u₂ ∈ e
      · have hu₁Not : u₁ ∉ e := fun hu₁e ↦ hnot ⟨hu₁e, hu₂e⟩
        refine Or.inr ⟨heG, fun v hv ↦ ?_⟩
        rcases mem_insert.mp (heS hv) with hv2 | hv'
        · rw [hv2]; exact mem_insert_self u₂ X
        · rcases mem_insert.mp hv' with hv1 | hvX
          · exact absurd (hv1 ▸ hv) hu₁Not
          · exact mem_insert_of_mem hvX
      · refine Or.inl ⟨heG, fun v hv ↦ ?_⟩
        rcases mem_insert.mp (heS hv) with hv2 | hv'
        · exact absurd (hv2 ▸ hv) hu₂e
        · exact hv'
  have hcES : #Q.edges = 5 + #E₁₂ := by
    rw [card_edges_induceSubtype_eq_card_filter_subset]
    change #ES = 5 + #E₁₂
    have hunion_ES : (E₁ ∪ E₂) ∪ E₁₂ = ES := by
      rw [hES_part, union_comm]
      exact filter_union_filter_not_eq (fun e ↦ u₁ ∈ e ∧ u₂ ∈ e) ES
    have hdisj_ES : Disjoint (E₁ ∪ E₂) E₁₂ := by
      rw [hES_part]
      exact disjoint_filter.mpr fun _ _ hnot hyes ↦ hnot hyes
    rw [← hunion_ES, card_union_of_disjoint hdisj_ES, hc_union]
  -- Count incident edges for `u₁`, `u₂`, and `x ∈ X`
  have hE₁_u₁ : E₁.filter (u₁ ∈ ·) = E₁.erase X := by
    ext e
    simp only [E₁, mem_filter, mem_erase]
    refine ⟨fun ⟨⟨heG, he₁⟩, hu₁e⟩ ↦ ⟨fun hEq ↦ hu₁X (hEq ▸ hu₁e), heG, he₁⟩,
      fun ⟨hne, heG, he₁⟩ ↦ ⟨⟨heG, he₁⟩, ?_⟩⟩
    by_contra hu₁Not
    have heX : e ⊆ X := fun v hv ↦
      (mem_insert.mp (he₁ hv)).resolve_left fun hEq ↦ hu₁Not (hEq ▸ hv)
    exact hne (eq_of_subset_of_card_le heX (hX4.trans_le (G.edge_card e heG).symm.le))
  have hE₂_u₂ : E₂.filter (u₂ ∈ ·) = E₂.erase X := by
    ext e
    simp only [E₂, mem_filter, mem_erase]
    refine ⟨fun ⟨⟨heG, he₂⟩, hu₂e⟩ ↦ ⟨fun hEq ↦ hu₂X (hEq ▸ hu₂e), heG, he₂⟩,
      fun ⟨hne, heG, he₂⟩ ↦ ⟨⟨heG, he₂⟩, ?_⟩⟩
    by_contra hu₂Not
    have heX : e ⊆ X := fun v hv ↦
      (mem_insert.mp (he₂ hv)).resolve_left fun hEq ↦ hu₂Not (hEq ▸ hv)
    exact hne (eq_of_subset_of_card_le heX (hX4.trans_le (G.edge_card e heG).symm.le))
  let s₁ : S := ⟨u₁, mem_insert_of_mem (mem_insert_self u₁ X)⟩
  let s₂ : S := ⟨u₂, mem_insert_self u₂ (insert u₁ X)⟩
  have hdeg_s₁ : Q.degree s₁ = 2 + #E₁₂ := by
    rw [degree_induceSubtype_eq_card_filter]
    have heq_inc : (G.edges.filter fun e ↦ e ⊆ S ∧ u₁ ∈ e) = (E₁.filter (u₁ ∈ ·)) ∪ E₁₂ := by
      ext e
      simp only [ES, E₁, E₁₂, mem_union, mem_filter]
      constructor
      · rintro ⟨heG, heS, hu₁e⟩
        by_cases hu₂e : u₂ ∈ e
        · exact Or.inr ⟨⟨heG, heS⟩, hu₁e, hu₂e⟩
        · refine Or.inl ⟨⟨heG, fun v hv ↦ ?_⟩, hu₁e⟩
          exact (mem_insert.mp (heS hv)).resolve_left fun hEq ↦ hu₂e (hEq ▸ hv)
      · rintro (⟨⟨heG, he₁⟩, hu₁e⟩ | ⟨⟨heG, heS⟩, hu₁e, _⟩)
        · exact ⟨heG, he₁.trans (subset_insert u₂ _), hu₁e⟩
        · exact ⟨heG, heS, hu₁e⟩
    have hdisj : Disjoint (E₁.filter (u₁ ∈ ·)) E₁₂ := by
      rw [disjoint_left]
      intro e he₁ he₁₂
      exact hu₂NotY₁ ((mem_filter.mp (mem_filter.mp he₁).1).2 (mem_filter.mp he₁₂).2.2)
    have hc2 : #(E₁.filter (u₁ ∈ ·)) = 2 := by
      rw [hE₁_u₁, card_erase_of_mem (mem_filter.mpr ⟨hX, subset_insert u₁ X⟩), hcE₁]
    rw [heq_inc, card_union_of_disjoint hdisj, hc2]
  have hdeg_s₂ : Q.degree s₂ = 2 + #E₁₂ := by
    rw [degree_induceSubtype_eq_card_filter]
    have heq_inc : (G.edges.filter fun e ↦ e ⊆ S ∧ u₂ ∈ e) = (E₂.filter (u₂ ∈ ·)) ∪ E₁₂ := by
      ext e
      simp only [ES, E₂, E₁₂, mem_union, mem_filter]
      constructor
      · rintro ⟨heG, heS, hu₂e⟩
        by_cases hu₁e : u₁ ∈ e
        · exact Or.inr ⟨⟨heG, heS⟩, hu₁e, hu₂e⟩
        · refine Or.inl ⟨⟨heG, fun v hv ↦ ?_⟩, hu₂e⟩
          rcases mem_insert.mp (heS hv) with hv2 | hv'
          · rw [hv2]; exact mem_insert_self u₂ X
          · exact mem_insert_of_mem
              ((mem_insert.mp hv').resolve_left fun hEq ↦ hu₁e (hEq ▸ hv))
      · rintro (⟨⟨heG, he₂⟩, hu₂e⟩ | ⟨⟨heG, heS⟩, _, hu₂e⟩)
        · refine ⟨heG, fun v hv ↦ ?_, hu₂e⟩
          rcases mem_insert.mp (he₂ hv) with hv2 | hvX
          · rw [hv2]; exact mem_insert_self u₂ _
          · exact mem_insert_of_mem (mem_insert_of_mem hvX)
        · exact ⟨heG, heS, hu₂e⟩
    have hdisj : Disjoint (E₂.filter (u₂ ∈ ·)) E₁₂ := by
      rw [disjoint_left]
      intro e he₂ he₁₂
      rcases mem_insert.mp ((mem_filter.mp (mem_filter.mp he₂).1).2 (mem_filter.mp he₁₂).2.1) with
        hEq | hu₁X'
      · exact h12 hEq
      · exact hu₁X hu₁X'
    have hc2 : #(E₂.filter (u₂ ∈ ·)) = 2 := by
      rw [hE₂_u₂, card_erase_of_mem (mem_filter.mpr ⟨hX, subset_insert u₂ X⟩), hcE₂]
    rw [heq_inc, card_union_of_disjoint hdisj, hc2]
  -- Split on `i = 4` vs `i = 5`
  rcases hi45 with rfl | rfl
  · -- Case `Q ≅ Q_4`: `#Q.edges = 7` gives `#E₁₂ = 2` and `d_Q(s₁) = d_Q(s₂) = 4`
    rcases isIso_iff.mp hiso with ⟨φ⟩
    have hcQ7 : #Q.edges = 7 := φ.card_edges_eq.trans card_edges_sixGraphQ.2.2.2.2.1
    have hcE₁₂ : #E₁₂ = 2 := by omega
    have hd₁ : (sixGraphQ 4).degree (φ s₁) = 4 := by
      rw [φ.degree_eq]; exact hdeg_s₁.trans (by omega)
    have hd₂ : (sixGraphQ 4).degree (φ s₂) = 4 := by
      rw [φ.degree_eq]; exact hdeg_s₂.trans (by omega)
    have hs12_ne : s₁ ≠ s₂ := fun h ↦ h12 (congrArg Subtype.val h)
    have hφ12_ne : φ s₁ ≠ φ s₂ := EquivLike.injective φ |>.ne hs12_ne
    have hpair_25 : ({φ s₁, φ s₂} : Finset (Fin 6)) = {2, 5} := by
      rcases (degree_sixGraphQ_four_eq_four_iff (φ s₁)).mp hd₁ with h1 | h1 <;>
        rcases (degree_sixGraphQ_four_eq_four_iff (φ s₂)).mp hd₂ with h2 | h2
      · exact absurd (h1.trans h2.symm) hφ12_ne
      · rw [h1, h2]
      · rw [h1, h2, pair_comm]
      · exact absurd (h1.trans h2.symm) hφ12_ne
    have hboth_Q4 : #((sixGraphQ 4).edges.filter fun e ↦ φ s₁ ∈ e ∧ φ s₂ ∈ e) = 1 := by
      have heq_f : ((sixGraphQ 4).edges.filter fun e ↦ φ s₁ ∈ e ∧ φ s₂ ∈ e) =
          (sixGraphQ 4).edges.filter fun e ↦ (2 : Fin 6) ∈ e ∧ (5 : Fin 6) ∈ e := by
        refine filter_congr fun e _ ↦ ?_
        have h1 : φ s₁ ∈ e ∧ φ s₂ ∈ e ↔ ({φ s₁, φ s₂} : Finset (Fin 6)) ⊆ e := by
          simp [insert_subset_iff]
        have h2 : (2 : Fin 6) ∈ e ∧ (5 : Fin 6) ∈ e ↔ ({2, 5} : Finset (Fin 6)) ⊆ e := by
          simp [insert_subset_iff]
        rw [h1, h2, hpair_25]
      rw [heq_f, card_edges_sixGraphQ_four_containing_two_five]
    have hboth_eq : #E₁₂ = #((sixGraphQ 4).edges.filter fun e ↦ φ s₁ ∈ e ∧ φ s₂ ∈ e) := by
      refine card_bij (fun e _ ↦ (e.subtype (· ∈ S)).map φ.toEquiv.toEmbedding) ?_ ?_ ?_
      · intro e he
        rcases mem_filter.mp he with ⟨heES, hu₁e, hu₂e⟩
        rcases mem_filter.mp heES with ⟨heG, heS⟩
        have hmemQ : e.subtype (· ∈ S) ∈ Q.edges := by
          rw [mem_edges_induceSubtype_iff, subtype_map_of_subset heS]
          exact heG
        exact mem_filter.mpr ⟨φ.map_mem_edges_iff.mpr hmemQ,
          mem_map.mpr ⟨s₁, mem_subtype.mpr hu₁e, rfl⟩,
          mem_map.mpr ⟨s₂, mem_subtype.mpr hu₂e, rfl⟩⟩
      · intro e₁ he₁ e₂ he₂ hEq
        have hsub_eq := (Finset.mapEmbedding φ.toEquiv.toEmbedding).injective hEq
        have he₁S : e₁ ⊆ S := (mem_filter.mp (mem_filter.mp he₁).1).2
        have he₂S : e₂ ⊆ S := (mem_filter.mp (mem_filter.mp he₂).1).2
        rw [← subtype_map_of_subset he₁S, ← subtype_map_of_subset he₂S, hsub_eq]
      · intro f hf
        rcases mem_filter.mp hf with ⟨hfQ4, hφ1, hφ2⟩
        let eQ : Finset S := f.map φ.symm.toEquiv.toEmbedding
        have heQ_mem : eQ ∈ Q.edges := φ.symm.map_mem_edges_iff.mpr hfQ4
        let e : Finset V := eQ.map (Function.Embedding.subtype _)
        have heS : e ⊆ S := fun v hv ↦ by rcases mem_map.mp hv with ⟨s, _, rfl⟩; exact s.2
        have he_sub : e.subtype (· ∈ S) = eQ := by ext s; simp [e]
        refine ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_edges_induceSubtype_iff.mp heQ_mem, heS⟩,
          ?_, ?_⟩, ?_⟩
        · have hs₁_eQ : s₁ ∈ eQ := by
            refine mem_map.mpr ⟨φ s₁, hφ1, ?_⟩
            rw [Iso.symm_toEquiv, Equiv.coe_toEmbedding, ← Iso.coe_toEquiv]
            exact φ.toEquiv.symm_apply_apply s₁
          exact mem_map.mpr ⟨s₁, hs₁_eQ, rfl⟩
        · have hs₂_eQ : s₂ ∈ eQ := by
            refine mem_map.mpr ⟨φ s₂, hφ2, ?_⟩
            rw [Iso.symm_toEquiv, Equiv.coe_toEmbedding, ← Iso.coe_toEquiv]
            exact φ.toEquiv.symm_apply_apply s₂
          exact mem_map.mpr ⟨s₂, hs₂_eQ, rfl⟩
        · rw [he_sub]
          ext j; simp [eQ]
    omega
  · -- Case `Q ≅ Q_5`: `#Q.edges = 9` gives `#E₁₂ = 4`, so `Δ(Q) ≤ 8 < 9 = d_{Q_5}(0)`
    rcases isIso_iff.mp hiso with ⟨φ⟩
    have hcQ9 : #Q.edges = 9 := φ.card_edges_eq.trans card_edges_sixGraphQ.2.2.2.2.2
    have hcE₁₂ : #E₁₂ = 4 := by omega
    have hdeg_le8 : ∀ s : S, Q.degree s ≤ 8 := by
      intro s
      rcases mem_insert.mp s.2 with hs2 | hs'
      · have hs_eq : s = s₂ := Subtype.ext hs2
        rw [hs_eq, hdeg_s₂]; omega
      · rcases mem_insert.mp hs' with hs1 | hsX
        · have hs_eq : s = s₁ := Subtype.ext hs1
          rw [hs_eq, hdeg_s₁]; omega
        · rw [degree_induceSubtype_eq_card_filter]
          have hsub_inc : (G.edges.filter fun e ↦ e ⊆ S ∧ s.1 ∈ e) ⊆
              (E₁ ∪ E₂) ∪ (E₁₂.filter (s.1 ∈ ·)) := by
            intro e he
            rcases mem_filter.mp he with ⟨heG, heS, hse⟩
            by_cases hboth : u₁ ∈ e ∧ u₂ ∈ e
            · exact mem_union_right _
                (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨heG, heS⟩, hboth⟩, hse⟩)
            · rw [hES_part]
              exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨heG, heS⟩, hboth⟩)
          have hc_both_s : #(E₁₂.filter (s.1 ∈ ·)) ≤ 3 := by
            have hsub3 : E₁₂.filter (s.1 ∈ ·) ⊆
                (X.erase s.1).image fun y ↦ ({s.1, u₁, u₂, y} : Finset V) := by
              intro e he
              rcases mem_filter.mp he with ⟨he₁₂, hse⟩
              rcases mem_filter.mp he₁₂ with ⟨heES, hu₁e, hu₂e⟩
              rcases mem_filter.mp heES with ⟨heG, heS⟩
              have he4 : #e = 4 := G.edge_card e heG
              have h3_sub : ({s.1, u₁, u₂} : Finset V) ⊆ e := by
                simp [insert_subset_iff, hse, hu₁e, hu₂e]
              have hs_ne1 : s.1 ≠ u₁ := fun h ↦ hu₁X (h ▸ hsX)
              have hs_ne2 : s.1 ≠ u₂ := fun h ↦ hu₂X (h ▸ hsX)
              have hc3_set : #({s.1, u₁, u₂} : Finset V) = 3 := by
                rw [card_insert_of_notMem (by simp [hs_ne1, hs_ne2]), card_pair h12]
              have hc_diff : #(e \ {s.1, u₁, u₂}) = 1 := by
                rw [card_sdiff_of_subset h3_sub, he4, hc3_set]
              rcases card_eq_one.mp hc_diff with ⟨y, hy⟩
              have hy_mem : y ∈ e \ {s.1, u₁, u₂} := by rw [hy]; simp
              rcases mem_sdiff.mp hy_mem with ⟨hye, hyNot⟩
              simp only [mem_insert, mem_singleton, not_or] at hyNot
              have hyX : y ∈ X.erase s.1 := by
                refine mem_erase.mpr ⟨hyNot.1, ?_⟩
                rcases mem_insert.mp (heS hye) with hEq | hy'
                · exact absurd hEq hyNot.2.2
                · exact (mem_insert.mp hy').resolve_left hyNot.2.1
              refine mem_image.mpr ⟨y, hyX, ?_⟩
              have hunion : {s.1, u₁, u₂} ∪ (e \ {s.1, u₁, u₂}) = e :=
                union_sdiff_of_subset h3_sub
              rw [hy] at hunion
              ext z; rw [← hunion]; simp
            exact (card_le_card hsub3).trans
              (card_image_le.trans_eq (by rw [card_erase_of_mem hsX, hX4]))
          calc #(G.edges.filter fun e ↦ e ⊆ S ∧ s.1 ∈ e)
              ≤ #(E₁ ∪ E₂) + #(E₁₂.filter (s.1 ∈ ·)) :=
                (card_le_card hsub_inc).trans (card_union_le _ _)
            _ ≤ 5 + 3 := by omega
            _ = 8 := rfl
    have hd9 : Q.degree (φ.symm 0) = 9 :=
      (φ.symm.degree_eq 0).trans degree_sixGraphQ_five_zero
    have hle := hdeg_le8 (φ.symm 0)
    omega

/-! ### 4. Proposition 3.2 -/

/-- If every induced $6$-vertex subhypergraph of `G` is isomorphic to one of `sixGraphQ 0..5`, then
`3 * indCount fiveGraphT3 G ≤ #G.edges`. -/
theorem three_mul_indCount_fiveGraphT3_le_card_edges {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 4 V}
    (hG : ∀ S : Finset V, #S = 6 → ∃ i : Fin 6, (G.induceSubtype S).IsIso (sixGraphQ i)) :
    3 * indCount fiveGraphT3 G ≤ #G.edges := by
  classical
  let T3Sets : Finset (Finset V) :=
    ((univ : Finset V).powersetCard 5).filter fun Y ↦ (G.induceSubtype Y).IsIso fiveGraphT3
  let Pairs : Finset (Finset V × V) :=
    (G.edges ×ˢ (univ : Finset V)).filter fun p ↦
      p.2 ∉ p.1 ∧ (G.induceSubtype (insert p.2 p.1)).IsIso fiveGraphT3
  have hT3_card : #T3Sets = indCount fiveGraphT3 G := by
    rw [indCount_def, Fintype.card_fin]
  have hPairs_le : #Pairs ≤ #G.edges := by
    refine card_le_card_of_injOn Prod.fst
      (fun p hp ↦ mem_coe.mpr (mem_product.mp (mem_filter.mp hp).1).1) ?_
    intro p₁ hp₁ p₂ hp₂ hfst
    rcases mem_filter.mp (mem_coe.mp hp₁) with ⟨hp₁_prod, hu₁Not, hT₁⟩
    rcases mem_filter.mp (mem_coe.mp hp₂) with ⟨hp₂_prod, hu₂Not, hT₂⟩
    have hX : p₁.1 ∈ G.edges := (mem_product.mp hp₁_prod).1
    rw [← hfst] at hu₂Not hT₂
    exact Prod.ext hfst <|
      eq_of_induceSubtype_insert_isIso_fiveGraphT3 hG hX
        (mem_sdiff.mpr ⟨mem_univ _, hu₁Not⟩) (mem_sdiff.mpr ⟨mem_univ _, hu₂Not⟩) hT₁ hT₂
  have h3_le_Pairs : 3 * #T3Sets ≤ #Pairs := by
    have hmaps : ∀ p ∈ Pairs, insert p.2 p.1 ∈ T3Sets := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hp_prod, huNot, hT⟩
      have hX : p.1 ∈ G.edges := (mem_product.mp hp_prod).1
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
        by rw [card_insert_of_notMem huNot, G.edge_card p.1 hX]⟩, hT⟩
    have hfib_ge : ∀ Y ∈ T3Sets, 3 ≤ #{p ∈ Pairs | insert p.2 p.1 = Y} := by
      intro Y hY
      rcases mem_filter.mp hY with ⟨hYc, hYiso⟩
      have hY5 : #Y = 5 := (mem_powersetCard.mp hYc).2
      rcases card_pos.mp (by omega : 0 < #Y) with ⟨y₀, _⟩
      have hcEY : #(G.edges.filter (· ⊆ Y)) = 3 := by
        rw [← card_edges_induceSubtype_eq_card_filter_subset]
        exact (isIso_fiveGraphT3_iff_card_edges_eq_three
          (by rw [Fintype.card_coe]; exact hY5)).mp hYiso
      let extFn (X : Finset V) : Finset V × V :=
        if h : (Y \ X).Nonempty then (X, h.choose) else (X, y₀)
      rw [← hcEY]
      refine card_le_card_of_injOn extFn (fun X hX ↦ ?_) (fun x₁ _ x₂ _ hEq ↦ by
        have h1 := congrArg Prod.fst hEq
        dsimp only [extFn] at h1
        split_ifs at h1 <;> exact h1)
      rcases mem_filter.mp (mem_coe.mp hX) with ⟨hXG, hXY⟩
      have hc_diff : #(Y \ X) = 1 := by rw [card_sdiff_of_subset hXY, hY5, G.edge_card X hXG]
      have hne : (Y \ X).Nonempty := card_pos.mp (by omega)
      have hch := mem_sdiff.mp hne.choose_spec
      have hins_eq : insert hne.choose X = Y := by
        have hsing : Y \ X = {hne.choose} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr hne.choose_spec)
            (by rw [hc_diff, card_singleton])).symm
        rw [← singleton_union, ← hsing, sdiff_union_of_subset hXY]
      refine mem_coe.mpr (mem_filter.mpr ⟨?_, ?_⟩)
      · simp only [extFn, hne, ↓reduceDIte]
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hXG, mem_univ _⟩, hch.2, hins_eq.symm ▸ hYiso⟩
      · simp only [extFn, hne, ↓reduceDIte]
        exact hins_eq
    calc 3 * #T3Sets
        = ∑ _Y ∈ T3Sets, 3 := by simp [mul_comm]
      _ ≤ ∑ Y ∈ T3Sets, #{p ∈ Pairs | insert p.2 p.1 = Y} := sum_le_sum hfib_ge
      _ = #Pairs := (card_eq_sum_card_fiberwise hmaps).symm
  omega

/-- Combined upper bound on `indCount (sixGraphQ 4) G + indCount (sixGraphQ 5) G` in terms of
`indCount fiveGraphT3 G`. -/
theorem indCount_sixGraphQ_four_add_five_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 4 V) :
    indCount (sixGraphQ 4) G + indCount (sixGraphQ 5) G ≤
      Fintype.card V * indCount fiveGraphT3 G := by
  classical
  let Q4Sets : Finset (Finset V) :=
    ((univ : Finset V).powersetCard 6).filter fun S ↦ (G.induceSubtype S).IsIso (sixGraphQ 4)
  let Q5Sets : Finset (Finset V) :=
    ((univ : Finset V).powersetCard 6).filter fun S ↦ (G.induceSubtype S).IsIso (sixGraphQ 5)
  let T3Sets : Finset (Finset V) :=
    ((univ : Finset V).powersetCard 5).filter fun Y ↦ (G.induceSubtype Y).IsIso fiveGraphT3
  have hdisj : Disjoint Q4Sets Q5Sets := by
    rw [disjoint_left]
    intro S h4 h5
    rcases isIso_iff.mp (mem_filter.mp h4).2 with ⟨φ4⟩
    rcases isIso_iff.mp (mem_filter.mp h5).2 with ⟨φ5⟩
    have hc4 := φ4.card_edges_eq.trans card_edges_sixGraphQ.2.2.2.2.1
    have hc5 := φ5.card_edges_eq.trans card_edges_sixGraphQ.2.2.2.2.2
    omega
  have hsub : Q4Sets ∪ Q5Sets ⊆ T3Sets.biUnion fun Y ↦ (univ : Finset V).image (insert · Y) := by
    intro S hS
    have hpos : 0 < indCount fiveGraphT3 (G.induceSubtype S) := by
      rcases mem_union.mp hS with h4 | h5
      · rw [indCount_congr_right fiveGraphT3 (mem_filter.mp h4).2,
          indCount_fiveGraphT3_sixGraphQ_pos_iff]
        exact Or.inl rfl
      · rw [indCount_congr_right fiveGraphT3 (mem_filter.mp h5).2,
          indCount_fiveGraphT3_sixGraphQ_pos_iff]
        exact Or.inr rfl
    have hS6 : #S = 6 := by
      rcases mem_union.mp hS with h4 | h5
      · exact (mem_powersetCard.mp (mem_filter.mp h4).1).2
      · exact (mem_powersetCard.mp (mem_filter.mp h5).1).2
    rw [Nat.pos_iff_ne_zero, ne_eq, indCount_eq_zero_iff, Fintype.card_fin] at hpos
    push Not at hpos
    rcases hpos with ⟨T, hT5, hTiso⟩
    let Y : Finset V := T.map (Function.Embedding.subtype _)
    have hYS : Y ⊆ S := fun v hv ↦ by rcases mem_map.mp hv with ⟨s, _, rfl⟩; exact s.2
    have hY5 : #Y = 5 := by rw [card_map, hT5]
    have hYiso : (G.induceSubtype Y).IsIso fiveGraphT3 := by
      refine (isIso_fiveGraphT3_iff_card_edges_eq_three
        (by rw [Fintype.card_coe]; exact hY5)).mpr ?_
      have hcT : #((G.induceSubtype S).induceSubtype T).edges = 3 :=
        (isIso_fiveGraphT3_iff_card_edges_eq_three
          (by rw [Fintype.card_coe]; exact hT5)).mp hTiso
      rw [card_edges_induceSubtype_eq_card_filter_subset] at hcT ⊢
      rw [← hcT]
      refine card_bij (fun f _ ↦ f.subtype (· ∈ S)) ?_ ?_ ?_
      · intro f hf
        rcases mem_filter.mp hf with ⟨hfG, hfY⟩
        have hfS : f ⊆ S := hfY.trans hYS
        refine mem_filter.mpr ⟨?_, fun s hs ↦ ?_⟩
        · rw [mem_edges_induceSubtype_iff, subtype_map_of_subset hfS]
          exact hfG
        · rcases mem_map.mp (hfY (mem_subtype.mp hs)) with ⟨t, ht, hEq⟩
          exact (Subtype.ext hEq : t = s) ▸ ht
      · intro f₁ hf₁ f₂ hf₂ hEq
        have hf₁S : f₁ ⊆ S := (mem_filter.mp hf₁).2.trans hYS
        have hf₂S : f₂ ⊆ S := (mem_filter.mp hf₂).2.trans hYS
        rw [← subtype_map_of_subset hf₁S, ← subtype_map_of_subset hf₂S, hEq]
      · intro e he
        rcases mem_filter.mp he with ⟨heS, heT⟩
        refine ⟨e.map (Function.Embedding.subtype _),
          mem_filter.mpr ⟨mem_edges_induceSubtype_iff.mp heS, map_subset_map.mpr heT⟩, ?_⟩
        ext s; simp
    have hc_diff : #(S \ Y) = 1 := by rw [card_sdiff_of_subset hYS, hS6, hY5]
    rcases card_eq_one.mp hc_diff with ⟨v, hv⟩
    have hS_eq : insert v Y = S := by
      rw [← singleton_union, ← hv, sdiff_union_of_subset hYS]
    exact mem_biUnion.mpr ⟨Y, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ Y, hY5⟩, hYiso⟩,
      mem_image.mpr ⟨v, mem_univ v, hS_eq⟩⟩
  have hQ4_card : #Q4Sets = indCount (sixGraphQ 4) G := by rw [indCount_def, Fintype.card_fin]
  have hQ5_card : #Q5Sets = indCount (sixGraphQ 5) G := by rw [indCount_def, Fintype.card_fin]
  have hT3_card : #T3Sets = indCount fiveGraphT3 G := by rw [indCount_def, Fintype.card_fin]
  calc indCount (sixGraphQ 4) G + indCount (sixGraphQ 5) G
      = #(Q4Sets ∪ Q5Sets) := by rw [card_union_of_disjoint hdisj, hQ4_card, hQ5_card]
    _ ≤ ∑ Y ∈ T3Sets, #((univ : Finset V).image (insert · Y)) :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _Y ∈ T3Sets, Fintype.card V :=
        sum_le_sum fun _ _ ↦ card_image_le.trans_eq card_univ
    _ = Fintype.card V * indCount fiveGraphT3 G := by
        rw [sum_const, smul_eq_mul, hT3_card, mul_comm]

/-- For every `0 < δ`, there exist `0 < ε` and `N₀` such that any $4$-uniform hypergraph `H` on
`Fintype.card V ≥ N₀` vertices having at most `ε * |V| ^ 6` induced copies of every $6$-vertex
$4$-graph outside `{sixGraphQ 0, ..., sixGraphQ 5}` is within edit distance `δ * |V| ^ 4` of a
complete odd-bipartite $4$-graph. -/
theorem structure_from_six_vertex.{u} {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph 4 V),
        N₀ ≤ Fintype.card V →
        (∀ Q : UniformHypergraph 4 (Fin 6),
          (∀ i : Fin 6, ¬ Q.IsIso (sixGraphQ i)) →
          (indCount Q H : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 6) →
        ∃ G : UniformHypergraph 4 V,
          IsCompleteOddBipartite G ∧ (H.editDist G : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 4 := by
  let ℱ₁ : Set (UniformHypergraph 4 (Fin 6)) := {Q | ∀ i : Fin 6, ¬ Q.IsIso (sixGraphQ i)}
  let ℱ₂ : Set (UniformHypergraph 4 (Fin 6)) :=
    {Q | ∀ i : Fin 4, ¬ Q.IsIso (sixGraphQ ⟨i.1, by omega⟩)}
  obtain ⟨γ₂, hγ₂, N₂, hrem₂⟩ := induced_removal_fin_set.{u} (by decide : 2 ≤ 4) (half_pos hδ) ℱ₂
  obtain ⟨γ₁, hγ₁, N₁, hrem₁⟩ := induced_removal_fin_set.{u} (by decide : 2 ≤ 4) (half_pos hδ) ℱ₁
  let N : ℕ := ⌈1 / γ₂⌉₊ + 1
  refine ⟨γ₁, hγ₁, max 6 (max N (max N₁ N₂)), fun {V} _ _ H hV hH ↦ ?_⟩
  set n : ℕ := Fintype.card V
  have hn6 : 6 ≤ n := (le_max_left 6 _).trans hV
  have hn_rest : max N (max N₁ N₂) ≤ n := (le_max_right 6 _).trans hV
  have hnN : N ≤ n := (le_max_left N _).trans hn_rest
  have hnN₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_right N _).trans hn_rest)
  have hnN₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_right N _).trans hn_rest)
  -- First removal: eliminate all `6`-vertex types outside `sixGraphQ 0..5`
  obtain ⟨H', hedit₁, hfree₁⟩ := hrem₁ H hnN₁ fun Q hQ ↦ hH Q hQ
  have hH'_six :
      ∀ S : Finset V, #S = 6 → ∃ i : Fin 6, (H'.induceSubtype S).IsIso (sixGraphQ i) := by
    intro S hS6
    let eS : S ≃ Fin 6 :=
      (Fintype.equivFin S).trans (finCongr (by rw [Fintype.card_coe]; exact hS6))
    let QS : UniformHypergraph 4 (Fin 6) := (H'.induceSubtype S).mapEquiv eS
    have hiso_QS : (H'.induceSubtype S).IsIso QS :=
      isIso_iff.mpr ⟨(H'.induceSubtype S).isoMapEquiv eS⟩
    have hnot_ℱ₁ : ¬ ∀ i : Fin 6, ¬ QS.IsIso (sixGraphQ i) := fun hmem ↦
      (indCount_eq_zero_iff.mp (hfree₁ QS hmem)) S (by rw [Fintype.card_fin, hS6]) hiso_QS
    push Not at hnot_ℱ₁
    rcases hnot_ℱ₁ with ⟨i, hi⟩
    exact ⟨i, hiso_QS.trans hi⟩
  -- Bound `indCount (sixGraphQ 4) H'` and `indCount (sixGraphQ 5) H'` via `T_3`
  have hT3_le : indCount fiveGraphT3 H' ≤ n.choose 4 := by
    have h3 := three_mul_indCount_fiveGraphT3_le_card_edges hH'_six
    have hch : #H'.edges ≤ n.choose 4 :=
      (card_le_card (edges_subset_powersetCard H')).trans_eq (by simp [n])
    omega
  have hQ45_nat : indCount (sixGraphQ 4) H' + indCount (sixGraphQ 5) H' ≤ n * n.choose 4 :=
    (indCount_sixGraphQ_four_add_five_le H').trans (Nat.mul_le_mul_left n hT3_le)
  have hn_choose_le_pow : (n : ℝ) * (n.choose 4 : ℝ) ≤ γ₂ * (n : ℝ) ^ 6 := by
    have hch4 : n.choose 4 ≤ n ^ 4 :=
      (Nat.le_mul_of_pos_left _ (Nat.factorial_pos 4)).trans <|
        (Nat.descFactorial_eq_factorial_mul_choose n 4).symm.le.trans (Nat.descFactorial_le_pow n 4)
    have hpow5 : (n : ℝ) * (n.choose 4 : ℝ) ≤ (n : ℝ) ^ 5 := by
      calc (n : ℝ) * (n.choose 4 : ℝ)
          ≤ (n : ℝ) * (n : ℝ) ^ 4 := by gcongr; exact_mod_cast hch4
        _ = (n : ℝ) ^ 5 := by ring
    have h1_le : (1 : ℝ) ≤ γ₂ * (n : ℝ) := by
      have hceil : 1 / γ₂ ≤ (n : ℝ) :=
        (Nat.le_ceil (1 / γ₂)).trans (by exact_mod_cast (Nat.le_succ _).trans hnN)
      exact (div_le_iff₀' hγ₂).mp hceil
    calc (n : ℝ) * (n.choose 4 : ℝ)
        ≤ 1 * (n : ℝ) ^ 5 := by linarith
      _ ≤ (γ₂ * (n : ℝ)) * (n : ℝ) ^ 5 := by gcongr
      _ = γ₂ * (n : ℝ) ^ 6 := by ring
  -- Verify `H'` satisfies the hypothesis of the second removal on `ℱ₂`
  have hH'_ℱ₂ : ∀ Q ∈ ℱ₂, (indCount Q H' : ℝ) ≤ γ₂ * (n : ℝ) ^ 6 := by
    intro Q hQ
    by_cases h4 : Q.IsIso (sixGraphQ 4)
    · rw [indCount_congr_left h4]
      exact (by exact_mod_cast (Nat.le_add_right _ _).trans hQ45_nat :
        (indCount (sixGraphQ 4) H' : ℝ) ≤ (n : ℝ) * (n.choose 4 : ℝ)).trans hn_choose_le_pow
    · by_cases h5 : Q.IsIso (sixGraphQ 5)
      · rw [indCount_congr_left h5]
        exact (by exact_mod_cast (Nat.le_add_left _ _).trans hQ45_nat :
          (indCount (sixGraphQ 5) H' : ℝ) ≤ (n : ℝ) * (n.choose 4 : ℝ)).trans hn_choose_le_pow
      · have hQ₁ : Q ∈ ℱ₁ := fun i ↦ by
          fin_cases i
          · exact hQ 0
          · exact hQ 1
          · exact hQ 2
          · exact hQ 3
          · exact h4
          · exact h5
        rw [hfree₁ Q hQ₁, Nat.cast_zero]
        positivity
  -- Second removal: eliminate `Q_4` and `Q_5`, leaving only `Q_0..Q_3`
  obtain ⟨H'', hedit₂, hfree₂⟩ := hrem₂ H' hnN₂ hH'_ℱ₂
  have hH''_four : ∀ S : Finset V, #S = 6 →
      ∃ i : Fin 4, (H''.induceSubtype S).IsIso (sixGraphQ ⟨i.1, by omega⟩) := by
    intro S hS6
    let eS : S ≃ Fin 6 :=
      (Fintype.equivFin S).trans (finCongr (by rw [Fintype.card_coe]; exact hS6))
    let QS : UniformHypergraph 4 (Fin 6) := (H''.induceSubtype S).mapEquiv eS
    have hiso_QS : (H''.induceSubtype S).IsIso QS :=
      isIso_iff.mpr ⟨(H''.induceSubtype S).isoMapEquiv eS⟩
    have hnot_ℱ₂ : ¬ ∀ i : Fin 4, ¬ QS.IsIso (sixGraphQ ⟨i.1, by omega⟩) := fun hmem ↦
      (indCount_eq_zero_iff.mp (hfree₂ QS hmem)) S (by rw [Fintype.card_fin, hS6]) hiso_QS
    push Not at hnot_ℱ₂
    rcases hnot_ℱ₂ with ⟨i, hi⟩
    exact ⟨i, hiso_QS.trans hi⟩
  refine ⟨H'', isCompleteOddBipartite_of_six_vertex_types hn6 hH''_four, ?_⟩
  have htri : (H.editDist H'' : ℝ) ≤ (H.editDist H' : ℝ) + (H'.editDist H'' : ℝ) := by
    exact_mod_cast H.editDist_triangle H' H''
  linarith

end Papers.arxiv_2606_22828
