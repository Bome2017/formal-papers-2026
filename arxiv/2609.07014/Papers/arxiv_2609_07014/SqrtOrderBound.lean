module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari and Arash Beikmohammadi,
   "Bounds for the Vertex Chromatic Number of Connected Triangle-Free Graphs",
   arXiv:2609.07014 (2026-09-07), https://arxiv.org/abs/2609.07014.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2609_07014.Preliminaries

/-!
# Order-Size-Root Chromatic Number Bounds for Connected Graphs (`arXiv:2609.07014`)

Computer-search-free formalization of the general connected-graph chromatic number upper bounds in
terms of size $m$ and order $n$, together with the sharp threshold $n = 14$ and extremal witnesses.

## Main declarations

- `Papers.arxiv_2609_07014.chromaticNumber_le_ceil_div_sqrt`: every finite connected simple
  graph on $n \ge 5$ vertices satisfies $\chi(G) \le \lceil m / \sqrt{n} \rceil$.
- `Papers.arxiv_2609_07014.chromaticNumber_le_div_sqrt`,
  `Papers.arxiv_2609_07014.chromaticNumber_le_floor_div_sqrt`: every finite connected simple
  graph on $n \ge 14$ vertices satisfies the ceiling-free bound $\chi(G) \le m / \sqrt{n}$, hence
  $\chi(G) \le \lfloor m / \sqrt{n} \rfloor$.
- `Papers.arxiv_2609_07014.k5WithPendants`, `Papers.arxiv_2609_07014.k5WithPendants_def`,
  `Papers.arxiv_2609_07014.instDecidableRelK5WithPendantsAdj`,
  `Papers.arxiv_2609_07014.card_edgeFinset_k5WithPendants`,
  `Papers.arxiv_2609_07014.connected_k5WithPendants`,
  `Papers.arxiv_2609_07014.chromaticNumber_k5WithPendants`: parameterized family $K_5$ with $p$
  pendant vertices attached to vertex `0`.
- `Papers.arxiv_2609_07014.k5WithEightPendants`,
  `Papers.arxiv_2609_07014.k5WithEightPendants_def`,
  `Papers.arxiv_2609_07014.instDecidableRelK5WithEightPendantsAdj`,
  `Papers.arxiv_2609_07014.card_edgeFinset_k5WithEightPendants`,
  `Papers.arxiv_2609_07014.connected_k5WithEightPendants`,
  `Papers.arxiv_2609_07014.chromaticNumber_k5WithEightPendants`,
  `Papers.arxiv_2609_07014.div_sqrt_lt_five_k5WithEightPendants`,
  `Papers.arxiv_2609_07014.exists_connected_card_thirteen_div_sqrt_lt_chromaticNumber`:
  sharpness witness of order $13$ and size $18$ with $\chi = 5 > 18 / \sqrt{13}$.
- `Papers.arxiv_2609_07014.k5WithNinePendants`,
  `Papers.arxiv_2609_07014.k5WithNinePendants_def`,
  `Papers.arxiv_2609_07014.instDecidableRelK5WithNinePendantsAdj`,
  `Papers.arxiv_2609_07014.card_edgeFinset_k5WithNinePendants`,
  `Papers.arxiv_2609_07014.connected_k5WithNinePendants`,
  `Papers.arxiv_2609_07014.chromaticNumber_k5WithNinePendants`,
  `Papers.arxiv_2609_07014.five_le_div_sqrt_k5WithNinePendants`: non-degenerate
  intended-domain sanity witness of order $14$ and size $19$ with $\chi = 5 \le 19 / \sqrt{14}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.07014`):
- Introduction,  (lines 58–61 and 75):
  `Papers.arxiv_2609_07014.chromaticNumber_le_ceil_div_sqrt`.
- Section 3,  (lines 111–140):
  `Papers.arxiv_2609_07014.chromaticNumber_le_div_sqrt`,
  `Papers.arxiv_2609_07014.chromaticNumber_le_floor_div_sqrt`,
  `Papers.arxiv_2609_07014.k5WithEightPendants`,
  `Papers.arxiv_2609_07014.div_sqrt_lt_five_k5WithEightPendants`,
  `Papers.arxiv_2609_07014.exists_connected_card_thirteen_div_sqrt_lt_chromaticNumber`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07014

open SimpleGraph

/-! ### 1. Connected and Critical Lower Bounds -/

section Helpers

private lemma card_sub_one_le_card_edgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) :
    Fintype.card V - 1 ≤ G.edgeFinset.card := by
  classical
  obtain ⟨v₀⟩ := hconn.nonempty
  let H : G.Subgraph := G.singletonSubgraph v₀
  have hne : H.verts.Nonempty := ⟨v₀, Set.mem_singleton v₀⟩
  have hconn_bd := hconn.card_verts_add_card_edgeFinset_subgraph_le H hne
  have hH_card : Fintype.card H.verts = 1 :=
    Fintype.card_eq_one_iff.mpr
      ⟨⟨v₀, Set.mem_singleton v₀⟩, fun x ↦ Subtype.ext (Set.mem_singleton_iff.mp x.2)⟩
  have hH_edges : H.coe.edgeFinset.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeFinset] at he
      have hsub : Subsingleton H.verts :=
        ⟨fun x y ↦ Subtype.ext ((Set.mem_singleton_iff.mp x.2).trans
          (Set.mem_singleton_iff.mp y.2).symm)⟩
      exact H.coe.ne_of_adj he (Subsingleton.elim a b)
  omega

private lemma ne_one_of_connected_of_two_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    G.chromaticNumber ≠ 1 := by
  intro h1
  have hbot : G = ⊥ := (chromaticNumber_eq_one_iff.mp h1).1
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  obtain ⟨w⟩ := hconn u v
  cases w with
  | nil => exact huv rfl
  | cons hadj _ =>
    rw [hbot] at hadj
    exact hadj

private lemma two_mul_card_add_chromatic_mul_le_two_mul_edgeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {k : ℕ}
    (hk3 : 3 ≤ k) (hchi : G.chromaticNumber = k) :
    2 * Fintype.card V + k * (k - 3) ≤ 2 * G.edgeFinset.card := by
  classical
  obtain ⟨H, hH⟩ := exists_subgraph_isChromaticCritical_of_chromaticNumber_eq hchi
  have hk_card : k ≤ Fintype.card H.verts := hH.le_card
  have hbd := two_mul_card_edgeFinset_ge_of_connected_of_isChromaticCritical hconn hk3 hH
  have hmul : (k - 3) * k ≤ (k - 3) * Fintype.card H.verts :=
    Nat.mul_le_mul_left (k - 3) hk_card
  rw [Nat.mul_comm k (k - 3)]
  omega

end Helpers

/-! ### 2. Ceiling and Ceiling-Free Chromatic Bounds -/

section Bounds

/-- Every finite connected simple graph on at least `5` vertices satisfies
`\chi(G) \le \lceil m / \sqrt{n} \rceil`. -/
theorem chromaticNumber_le_ceil_div_sqrt {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 5 ≤ Fintype.card V) :
    G.chromaticNumber ≤
      (Nat.ceil ((G.edgeFinset.card : ℝ) / Real.sqrt (Fintype.card V : ℝ)) : ℕ) := by
  have hne_top : G.chromaticNumber ≠ ⊤ :=
    (G.chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)).ne
  obtain ⟨k, hk_eq⟩ := ENat.ne_top_iff_exists.mp hne_top
  have hk_eq' : G.chromaticNumber = k := hk_eq.symm
  have hk_ne0 : k ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, chromaticNumber_eq_zero_iff] at hk_eq'
    exact hconn.nonempty.elim fun v ↦ hk_eq'.false v
  have hk_ne1 : k ≠ 1 := by
    intro h1
    rw [h1, Nat.cast_one] at hk_eq'
    exact ne_one_of_connected_of_two_le_card hconn (by omega) hk_eq'
  by_contra hle
  rw [hk_eq', Nat.cast_le, not_le] at hle
  have hceil : Nat.ceil ((G.edgeFinset.card : ℝ) / Real.sqrt (Fintype.card V : ℝ)) ≤ k - 1 :=
    Nat.le_pred_of_lt hle
  have hdiv : (G.edgeFinset.card : ℝ) / Real.sqrt (Fintype.card V : ℝ) ≤ ((k - 1 : ℕ) : ℝ) :=
    Nat.ceil_le.mp hceil
  set r : ℝ := Real.sqrt (Fintype.card V : ℝ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hr_sq : r * r = (Fintype.card V : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hm_le : (G.edgeFinset.card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * r := (div_le_iff₀ hr_pos).mp hdiv
  have hn_real : (5 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  rcases Nat.lt_trichotomy k 2 with hk2 | rfl | hk3
  · omega
  · have hm_ge : Fintype.card V - 1 ≤ G.edgeFinset.card := card_sub_one_le_card_edgeFinset hconn
    have hm_ge_real : (Fintype.card V : ℝ) - 1 ≤ (G.edgeFinset.card : ℝ) := by
      have h1 : 1 ≤ Fintype.card V := by omega
      exact_mod_cast hm_ge
    norm_num at hm_le
    have hsq : ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 1) ≤ r * r :=
      mul_self_le_mul_self (by linarith) (by linarith)
    nlinarith
  · have hcrit := two_mul_card_add_chromatic_mul_le_two_mul_edgeFinset hconn hk3 hk_eq'
    rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with rfl | rfl | rfl | hk6
    · have hm_ge_real : (Fintype.card V : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
        exact_mod_cast (by omega : Fintype.card V ≤ G.edgeFinset.card)
      norm_num at hm_le
      have hsq : (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ≤ (2 * r) * (2 * r) :=
        mul_self_le_mul_self (by linarith) (by linarith)
      nlinarith
    · have hm_ge_real : (Fintype.card V : ℝ) + 2 ≤ (G.edgeFinset.card : ℝ) := by
        exact_mod_cast (by omega : Fintype.card V + 2 ≤ G.edgeFinset.card)
      norm_num at hm_le
      have hsq : ((Fintype.card V : ℝ) + 2) * ((Fintype.card V : ℝ) + 2) ≤ (3 * r) * (3 * r) :=
        mul_self_le_mul_self (by linarith) (by linarith)
      nlinarith
    · have hm_ge_real : (Fintype.card V : ℝ) + 5 ≤ (G.edgeFinset.card : ℝ) := by
        exact_mod_cast (by omega : Fintype.card V + 5 ≤ G.edgeFinset.card)
      norm_num at hm_le
      have hsq : ((Fintype.card V : ℝ) + 5) * ((Fintype.card V : ℝ) + 5) ≤ (4 * r) * (4 * r) :=
        mul_self_le_mul_self (by linarith) (by linarith)
      nlinarith [sq_nonneg ((Fintype.card V : ℝ) - 3)]
    · have hcrit_real :
          2 * (Fintype.card V : ℝ) + (k : ℝ) * ((k : ℝ) - 3) ≤ 2 * (G.edgeFinset.card : ℝ) := by
        have hsub3 : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by
          rw [Nat.cast_sub (by omega : 3 ≤ k)]
          norm_num
        rw [← hsub3]
        exact_mod_cast hcrit
      have hk1_real : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]
        norm_num
      rw [hk1_real] at hm_le
      have hk6_real : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
      have hsq_amgm : 0 ≤ (2 * r - ((k : ℝ) - 1)) ^ 2 := sq_nonneg _
      nlinarith

/-- Every finite connected simple graph on at least `14` vertices has finite chromatic number `k`
satisfying `(k : ℝ) ≤ m / \sqrt{n}`. -/
theorem chromaticNumber_le_div_sqrt {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 14 ≤ Fintype.card V) :
    ∃ k : ℕ, G.chromaticNumber = k ∧
      (k : ℝ) ≤ (G.edgeFinset.card : ℝ) / Real.sqrt (Fintype.card V : ℝ) := by
  have hne_top : G.chromaticNumber ≠ ⊤ :=
    (G.chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)).ne
  obtain ⟨k, hk_eq⟩ := ENat.ne_top_iff_exists.mp hne_top
  have hk_eq' : G.chromaticNumber = k := hk_eq.symm
  refine ⟨k, hk_eq', ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  set r : ℝ := Real.sqrt (Fintype.card V : ℝ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hr_sq : r * r = (Fintype.card V : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hm_lt : (G.edgeFinset.card : ℝ) < (k : ℝ) * r := (div_lt_iff₀ hr_pos).mp hlt
  have hn_real : (14 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hk_ne0 : k ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, chromaticNumber_eq_zero_iff] at hk_eq'
    exact hconn.nonempty.elim fun v ↦ hk_eq'.false v
  have hk_ne1 : k ≠ 1 := by
    intro h1
    rw [h1, Nat.cast_one] at hk_eq'
    exact ne_one_of_connected_of_two_le_card hconn (by omega) hk_eq'
  rcases Nat.lt_trichotomy k 2 with hk2 | rfl | hk3
  · omega
  · have hm_ge : Fintype.card V - 1 ≤ G.edgeFinset.card := card_sub_one_le_card_edgeFinset hconn
    have hm_ge_real : (Fintype.card V : ℝ) - 1 ≤ (G.edgeFinset.card : ℝ) := by
      have h1 : 1 ≤ Fintype.card V := by omega
      exact_mod_cast hm_ge
    norm_num at hm_lt
    have hsq : ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 1) < (2 * r) * (2 * r) :=
      mul_self_lt_mul_self (by linarith) (by linarith)
    nlinarith
  · have hcrit := two_mul_card_add_chromatic_mul_le_two_mul_edgeFinset hconn hk3 hk_eq'
    have hcrit_real :
        2 * (Fintype.card V : ℝ) + (k : ℝ) * ((k : ℝ) - 3) ≤ 2 * (G.edgeFinset.card : ℝ) := by
      have hsub3 : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by
        rw [Nat.cast_sub (by omega : 3 ≤ k)]
        norm_num
      rw [← hsub3]
      exact_mod_cast hcrit
    have hsq_amgm : 0 ≤ (2 * r - (k : ℝ)) ^ 2 := sq_nonneg _
    have hk_lt6_real : (k : ℝ) < 6 := by
      by_contra hk6
      rw [not_lt] at hk6
      nlinarith
    have hk_lt6 : k < 6 := by exact_mod_cast hk_lt6_real
    rcases (show k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl
    · have hm_ge_real : (Fintype.card V : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
        exact_mod_cast (by omega : Fintype.card V ≤ G.edgeFinset.card)
      norm_num at hm_lt
      have hsq : (Fintype.card V : ℝ) * (Fintype.card V : ℝ) < (3 * r) * (3 * r) :=
        mul_self_lt_mul_self (by linarith) (by linarith)
      nlinarith
    · have hm_ge_real : (Fintype.card V : ℝ) + 2 ≤ (G.edgeFinset.card : ℝ) := by
        exact_mod_cast (by omega : Fintype.card V + 2 ≤ G.edgeFinset.card)
      norm_num at hm_lt
      have hsq : ((Fintype.card V : ℝ) + 2) * ((Fintype.card V : ℝ) + 2) < (4 * r) * (4 * r) :=
        mul_self_lt_mul_self (by linarith) (by linarith)
      nlinarith
    · have hm_ge_real : (Fintype.card V : ℝ) + 5 ≤ (G.edgeFinset.card : ℝ) := by
        exact_mod_cast (by omega : Fintype.card V + 5 ≤ G.edgeFinset.card)
      norm_num at hm_lt
      have hsq : ((Fintype.card V : ℝ) + 5) * ((Fintype.card V : ℝ) + 5) < (5 * r) * (5 * r) :=
        mul_self_lt_mul_self (by linarith) (by linarith)
      nlinarith

/-- Floor form of `Papers.arxiv_2609_07014.chromaticNumber_le_div_sqrt`: every finite
connected simple graph on at least `14` vertices satisfies `\chi(G) \le \lfloor m / \sqrt{n}
\rfloor`. -/
theorem chromaticNumber_le_floor_div_sqrt {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 14 ≤ Fintype.card V) :
    G.chromaticNumber ≤
      (Nat.floor ((G.edgeFinset.card : ℝ) / Real.sqrt (Fintype.card V : ℝ)) : ℕ) := by
  obtain ⟨k, hk_eq, hk_le⟩ := chromaticNumber_le_div_sqrt hconn hn
  rw [hk_eq, Nat.cast_le]
  exact Nat.le_floor hk_le

end Bounds

/-! ### 3. Sharpness Witness at Order 13 and Non-Vacuity Witness at Order 14 -/

section Witnesses

/-- Complete graph `K₅` with `p` pendant vertices attached to vertex `0 : Fin 5`. -/
def k5WithPendants (p : ℕ) : SimpleGraph (Fin 5 ⊕ Fin p) where
  Adj
    | .inl u, .inl v => u ≠ v
    | .inl u, .inr _ => u = 0
    | .inr _, .inl v => v = 0
    | .inr _, .inr _ => False
  symm := ⟨by rintro (u | i) (v | j) h <;> simp_all [ne_comm]⟩
  loopless := ⟨by rintro (u | i) h <;> simp_all⟩

/-- Definitional expansion of `Papers.arxiv_2609_07014.k5WithPendants` adjacency. -/
theorem k5WithPendants_def (p : ℕ) :
    (k5WithPendants p).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => u ≠ v
      | .inl u, .inr _ => u = 0
      | .inr _, .inl v => v = 0
      | .inr _, .inr _ => False := by
  rfl

section K5WithPendantsAPI

variable {p : ℕ}

/-- Adjacency in `k5WithPendants p` between two `K₅` vertices. -/
@[simp, grind =]
theorem k5WithPendants_adj_inl_inl {u v : Fin 5} :
    (k5WithPendants p).Adj (.inl u) (.inl v) ↔ u ≠ v := by
  rfl

/-- Adjacency in `k5WithPendants p` between a `K₅` vertex and a pendant vertex. -/
@[simp, grind =]
theorem k5WithPendants_adj_inl_inr {u : Fin 5} {j : Fin p} :
    (k5WithPendants p).Adj (.inl u) (.inr j) ↔ u = 0 := by
  rfl

/-- Adjacency in `k5WithPendants p` between a pendant vertex and a `K₅` vertex. -/
@[simp, grind =]
theorem k5WithPendants_adj_inr_inl {j : Fin p} {v : Fin 5} :
    (k5WithPendants p).Adj (.inr j) (.inl v) ↔ v = 0 := by
  rfl

/-- Pendant vertices are pairwise non-adjacent in `k5WithPendants p`. -/
@[simp, grind =]
theorem k5WithPendants_adj_inr_inr {i j : Fin p} :
    (k5WithPendants p).Adj (.inr i) (.inr j) ↔ False := by
  rfl

end K5WithPendantsAPI

/-- Decidable adjacency instance for `Papers.arxiv_2609_07014.k5WithPendants`. -/
instance instDecidableRelK5WithPendantsAdj (p : ℕ) :
    DecidableRel (k5WithPendants p).Adj
  | .inl u, .inl v => decidable_of_iff (u ≠ v) k5WithPendants_adj_inl_inl.symm
  | .inl u, .inr _ => decidable_of_iff (u = 0) k5WithPendants_adj_inl_inr.symm
  | .inr _, .inl v => decidable_of_iff (v = 0) k5WithPendants_adj_inr_inl.symm
  | .inr _, .inr _ => decidable_of_iff False k5WithPendants_adj_inr_inr.symm

private lemma card_k5WithPendants_verts (p : ℕ) : Fintype.card (Fin 5 ⊕ Fin p) = 5 + p := by
  simp

private lemma degree_k5WithPendants_inl_zero (p : ℕ) :
    (k5WithPendants p).degree (.inl 0) = 4 + p := by
  let e : (k5WithPendants p).neighborSet (.inl 0) ≃ {v : Fin 5 // v ≠ 0} ⊕ Fin p :=
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl v => .inl ⟨v, (k5WithPendants_adj_inl_inl.mp
            ((mem_neighborSet (k5WithPendants p) _ _).mp hx)).symm⟩
        | .inr j => .inr j
      invFun := fun
        | .inl ⟨v, hv⟩ => ⟨.inl v, (mem_neighborSet (k5WithPendants p) _ _).mpr
            (k5WithPendants_adj_inl_inl.mpr hv.symm)⟩
        | .inr j => ⟨.inr j, (mem_neighborSet (k5WithPendants p) _ _).mpr
            (k5WithPendants_adj_inl_inr.mpr rfl)⟩
      left_inv := by rintro ⟨v | j, hx⟩ <;> rfl
      right_inv := by rintro (⟨v, hv⟩ | j) <;> rfl }
  rw [← card_neighborSet_eq_degree, Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_subtype_compl (fun v : Fin 5 ↦ v = 0), Fintype.card_subtype_eq,
    Fintype.card_fin]

private lemma degree_k5WithPendants_inl_of_ne_zero (p : ℕ) {u : Fin 5} (hu : u ≠ 0) :
    (k5WithPendants p).degree (.inl u) = 4 := by
  let e : (k5WithPendants p).neighborSet (.inl u) ≃ {v : Fin 5 // v ≠ u} :=
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl v => ⟨v, (k5WithPendants_adj_inl_inl.mp
            ((mem_neighborSet (k5WithPendants p) _ _).mp hx)).symm⟩
        | .inr _ => False.elim (hu (k5WithPendants_adj_inl_inr.mp
            ((mem_neighborSet (k5WithPendants p) _ _).mp hx)))
      invFun := fun ⟨v, hv⟩ ↦
        ⟨.inl v, (mem_neighborSet (k5WithPendants p) _ _).mpr
          (k5WithPendants_adj_inl_inl.mpr hv.symm)⟩
      left_inv := by
        rintro ⟨v | j, hx⟩
        · rfl
        · exact False.elim (hu (k5WithPendants_adj_inl_inr.mp
            ((mem_neighborSet (k5WithPendants p) _ _).mp hx)))
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← card_neighborSet_eq_degree, Fintype.card_congr e,
    Fintype.card_subtype_compl (fun v : Fin 5 ↦ v = u), Fintype.card_subtype_eq,
    Fintype.card_fin]

private lemma degree_k5WithPendants_inr (p : ℕ) (j : Fin p) :
    (k5WithPendants p).degree (.inr j) = 1 := by
  let e : (k5WithPendants p).neighborSet (.inr j) ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨.inl 0, (mem_neighborSet (k5WithPendants p) _ _).mpr
        (k5WithPendants_adj_inr_inl.mpr rfl)⟩
      left_inv := by
        rintro ⟨v | i, hx⟩
        · have hv : v = 0 := k5WithPendants_adj_inr_inl.mp
            ((mem_neighborSet (k5WithPendants p) _ _).mp hx)
          subst hv
          rfl
        · exact False.elim (k5WithPendants_adj_inr_inr.mp
            ((mem_neighborSet (k5WithPendants p) _ _).mp hx))
      right_inv := fun _ ↦ rfl }
  rw [← card_neighborSet_eq_degree, Fintype.card_congr e, Fintype.card_unit]

/-- Edge count of `k5WithPendants p` is `10 + p`. -/
theorem card_edgeFinset_k5WithPendants (p : ℕ) :
    (k5WithPendants p).edgeFinset.card = 10 + p := by
  have hinl : ∑ u : Fin 5, (k5WithPendants p).degree (.inl u) = 20 + p := by
    rw [Fin.sum_univ_five, degree_k5WithPendants_inl_zero,
      degree_k5WithPendants_inl_of_ne_zero p (by decide),
      degree_k5WithPendants_inl_of_ne_zero p (by decide),
      degree_k5WithPendants_inl_of_ne_zero p (by decide),
      degree_k5WithPendants_inl_of_ne_zero p (by decide)]
    omega
  have hinr : ∑ j : Fin p, (k5WithPendants p).degree (.inr j) = p := by
    simp [degree_k5WithPendants_inr]
  have hsum : ∑ x : Fin 5 ⊕ Fin p, (k5WithPendants p).degree x = 2 * (10 + p) := by
    rw [Fintype.sum_sum_type, hinl, hinr]
    omega
  have hhand := (k5WithPendants p).sum_degrees_eq_twice_card_edges
  omega

/-- `k5WithPendants p` is connected for every `p : ℕ`. -/
theorem connected_k5WithPendants (p : ℕ) : (k5WithPendants p).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl 0, ?_⟩
  rintro (u | j)
  · by_cases hu : u = 0
    · subst hu
      exact Reachable.rfl
    · exact Adj.reachable (k5WithPendants_adj_inl_inl.mpr (Ne.symm hu))
  · exact Adj.reachable (k5WithPendants_adj_inl_inr.mpr rfl)

/-- `k5WithPendants p` has chromatic number `5` for every `p : ℕ`. -/
theorem chromaticNumber_k5WithPendants (p : ℕ) : (k5WithPendants p).chromaticNumber = 5 := by
  have hle : (k5WithPendants p).chromaticNumber ≤ 5 := by
    refine Colorable.chromaticNumber_le ⟨Coloring.mk (fun
      | .inl u => u
      | .inr _ => 1) ?_⟩
    rintro (u | i) (v | j) huv
    · simpa using huv
    · simp only [k5WithPendants_adj_inl_inr] at huv
      subst huv
      exact Fin.zero_ne_one
    · simp only [k5WithPendants_adj_inr_inl] at huv
      subst huv
      exact Fin.zero_ne_one.symm
    · exact False.elim (k5WithPendants_adj_inr_inr.mp huv)
  have hge : (5 : ℕ∞) ≤ (k5WithPendants p).chromaticNumber :=
    le_chromaticNumber_of_pairwise_adj (by simp) (Sum.inl : Fin 5 → Fin 5 ⊕ Fin p)
      fun _ _ hij ↦ k5WithPendants_adj_inl_inl.mpr hij
  exact le_antisymm hle hge

/-- Sharpness witness of order `13` and size `18`: `K₅` with `8` pendant vertices attached to
vertex `0`. -/
def k5WithEightPendants : SimpleGraph (Fin 5 ⊕ Fin 8) :=
  k5WithPendants 8

/-- Definitional expansion of `k5WithEightPendants`. -/
theorem k5WithEightPendants_def : k5WithEightPendants = k5WithPendants 8 := by
  rfl

/-- Adjacency in `k5WithEightPendants` between two `K₅` vertices. -/
@[simp, grind =]
theorem k5WithEightPendants_adj_inl_inl {u v : Fin 5} :
    k5WithEightPendants.Adj (.inl u) (.inl v) ↔ u ≠ v := by
  rfl

/-- Adjacency in `k5WithEightPendants` between a `K₅` vertex and a pendant vertex. -/
@[simp, grind =]
theorem k5WithEightPendants_adj_inl_inr {u : Fin 5} {j : Fin 8} :
    k5WithEightPendants.Adj (.inl u) (.inr j) ↔ u = 0 := by
  rfl

/-- Adjacency in `k5WithEightPendants` between a pendant vertex and a `K₅` vertex. -/
@[simp, grind =]
theorem k5WithEightPendants_adj_inr_inl {j : Fin 8} {v : Fin 5} :
    k5WithEightPendants.Adj (.inr j) (.inl v) ↔ v = 0 := by
  rfl

/-- Pendant vertices are pairwise non-adjacent in `k5WithEightPendants`. -/
@[simp, grind =]
theorem k5WithEightPendants_adj_inr_inr {i j : Fin 8} :
    k5WithEightPendants.Adj (.inr i) (.inr j) ↔ False := by
  rfl

/-- Decidable adjacency instance for `k5WithEightPendants`. -/
instance instDecidableRelK5WithEightPendantsAdj : DecidableRel k5WithEightPendants.Adj
  | .inl u, .inl v => decidable_of_iff (u ≠ v) k5WithEightPendants_adj_inl_inl.symm
  | .inl u, .inr _ => decidable_of_iff (u = 0) k5WithEightPendants_adj_inl_inr.symm
  | .inr _, .inl v => decidable_of_iff (v = 0) k5WithEightPendants_adj_inr_inl.symm
  | .inr _, .inr _ => decidable_of_iff False k5WithEightPendants_adj_inr_inr.symm

/-- `k5WithEightPendants` has `18` edges. -/
theorem card_edgeFinset_k5WithEightPendants : k5WithEightPendants.edgeFinset.card = 18 := by
  have h := card_edgeFinset_k5WithPendants 8
  have heq : k5WithEightPendants.edgeFinset = (k5WithPendants 8).edgeFinset := by
    ext e
    simp [mem_edgeFinset, k5WithEightPendants_def]
  rw [heq, h]

/-- `k5WithEightPendants` is connected. -/
theorem connected_k5WithEightPendants : k5WithEightPendants.Connected := by
  simpa only [k5WithEightPendants_def] using connected_k5WithPendants 8

/-- `k5WithEightPendants` has chromatic number `5`. -/
theorem chromaticNumber_k5WithEightPendants : k5WithEightPendants.chromaticNumber = 5 := by
  simpa only [k5WithEightPendants_def] using chromaticNumber_k5WithPendants 8

/-- For `k5WithEightPendants`, `m / \sqrt{n} = 18 / \sqrt{13} < 5 = \chi`. -/
theorem div_sqrt_lt_five_k5WithEightPendants :
    (k5WithEightPendants.edgeFinset.card : ℝ) / Real.sqrt (Fintype.card (Fin 5 ⊕ Fin 8) : ℝ) <
      5 := by
  rw [card_edgeFinset_k5WithEightPendants, card_k5WithPendants_verts]
  norm_num
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num)), ← div_lt_iff₀' (by norm_num : (0 : ℝ) < 5),
    Real.lt_sqrt (by norm_num)]
  norm_num

/-- Sharpness of order threshold `14`: in every universe `u`, there exists a finite connected graph
on `13` vertices whose chromatic number strictly exceeds `m / \sqrt{n}`. -/
theorem exists_connected_card_thirteen_div_sqrt_lt_chromaticNumber.{u} :
    ∃ (V : Type u) (instFintype : Fintype V) (G : SimpleGraph V)
      (instDecAdj : DecidableRel G.Adj),
      have : Fintype V := instFintype
      have : DecidableRel G.Adj := instDecAdj
      G.Connected ∧ Fintype.card V = 13 ∧
        ∃ k : ℕ, G.chromaticNumber = k ∧
          (G.edgeFinset.card : ℝ) / Real.sqrt (Fintype.card V : ℝ) < (k : ℝ) := by
  let G' : SimpleGraph (ULift.{u} (Fin 5 ⊕ Fin 8)) := k5WithEightPendants.comap ULift.down
  have : DecidableRel G'.Adj := fun x y ↦ instDecidableRelK5WithEightPendantsAdj x.down y.down
  let e : G' ≃g k5WithEightPendants :=
    { toEquiv := Equiv.ulift
      map_rel_iff' := Iff.rfl }
  have hcard : Fintype.card (ULift.{u} (Fin 5 ⊕ Fin 8)) = 13 := by
    rw [Fintype.card_ulift, card_k5WithPendants_verts]
  have hedge : G'.edgeFinset.card = 18 := by
    have hsum : ∑ v : ULift.{u} (Fin 5 ⊕ Fin 8), G'.degree v =
        ∑ w : Fin 5 ⊕ Fin 8, k5WithEightPendants.degree w :=
      Fintype.sum_equiv e.toEquiv (fun v ↦ G'.degree v)
        (fun w ↦ k5WithEightPendants.degree w) fun v ↦ (e.degree_eq v).symm
    have h1 := G'.sum_degrees_eq_twice_card_edges
    have h2 := k5WithEightPendants.sum_degrees_eq_twice_card_edges
    have h3 := card_edgeFinset_k5WithEightPendants
    omega
  have hconn' : G'.Connected := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨w⟩ := connected_k5WithEightPendants x.down y.down
    exact ⟨w.map e.symm.toHom⟩
  refine ⟨ULift.{u} (Fin 5 ⊕ Fin 8), inferInstance, G', this,
    hconn', hcard, 5,
    (chromaticNumber_congr e).trans chromaticNumber_k5WithEightPendants, ?_⟩
  rw [hedge, hcard]
  simpa [card_edgeFinset_k5WithEightPendants, card_k5WithPendants_verts] using
    div_sqrt_lt_five_k5WithEightPendants

/-- Intended-domain sanity witness of order `14` and size `19`: `K₅` with `9` pendant vertices
attached to vertex `0`. -/
def k5WithNinePendants : SimpleGraph (Fin 5 ⊕ Fin 9) :=
  k5WithPendants 9

/-- Definitional expansion of `k5WithNinePendants`. -/
theorem k5WithNinePendants_def : k5WithNinePendants = k5WithPendants 9 := by
  rfl

/-- Adjacency in `k5WithNinePendants` between two `K₅` vertices. -/
@[simp, grind =]
theorem k5WithNinePendants_adj_inl_inl {u v : Fin 5} :
    k5WithNinePendants.Adj (.inl u) (.inl v) ↔ u ≠ v := by
  rfl

/-- Adjacency in `k5WithNinePendants` between a `K₅` vertex and a pendant vertex. -/
@[simp, grind =]
theorem k5WithNinePendants_adj_inl_inr {u : Fin 5} {j : Fin 9} :
    k5WithNinePendants.Adj (.inl u) (.inr j) ↔ u = 0 := by
  rfl

/-- Adjacency in `k5WithNinePendants` between a pendant vertex and a `K₅` vertex. -/
@[simp, grind =]
theorem k5WithNinePendants_adj_inr_inl {j : Fin 9} {v : Fin 5} :
    k5WithNinePendants.Adj (.inr j) (.inl v) ↔ v = 0 := by
  rfl

/-- Pendant vertices are pairwise non-adjacent in `k5WithNinePendants`. -/
@[simp, grind =]
theorem k5WithNinePendants_adj_inr_inr {i j : Fin 9} :
    k5WithNinePendants.Adj (.inr i) (.inr j) ↔ False := by
  rfl

/-- Decidable adjacency instance for `k5WithNinePendants`. -/
instance instDecidableRelK5WithNinePendantsAdj : DecidableRel k5WithNinePendants.Adj
  | .inl u, .inl v => decidable_of_iff (u ≠ v) k5WithNinePendants_adj_inl_inl.symm
  | .inl u, .inr _ => decidable_of_iff (u = 0) k5WithNinePendants_adj_inl_inr.symm
  | .inr _, .inl v => decidable_of_iff (v = 0) k5WithNinePendants_adj_inr_inl.symm
  | .inr _, .inr _ => decidable_of_iff False k5WithNinePendants_adj_inr_inr.symm

/-- `k5WithNinePendants` has `19` edges. -/
theorem card_edgeFinset_k5WithNinePendants : k5WithNinePendants.edgeFinset.card = 19 := by
  have h := card_edgeFinset_k5WithPendants 9
  have heq : k5WithNinePendants.edgeFinset = (k5WithPendants 9).edgeFinset := by
    ext e
    simp [mem_edgeFinset, k5WithNinePendants_def]
  rw [heq, h]

/-- `k5WithNinePendants` is connected. -/
theorem connected_k5WithNinePendants : k5WithNinePendants.Connected := by
  simpa only [k5WithNinePendants_def] using connected_k5WithPendants 9

/-- `k5WithNinePendants` has chromatic number `5`. -/
theorem chromaticNumber_k5WithNinePendants : k5WithNinePendants.chromaticNumber = 5 := by
  simpa only [k5WithNinePendants_def] using chromaticNumber_k5WithPendants 9

/-- For `k5WithNinePendants`, `\chi = 5 \le 19 / \sqrt{14} = m / \sqrt{n}`. -/
theorem five_le_div_sqrt_k5WithNinePendants :
    (5 : ℝ) ≤
      (k5WithNinePendants.edgeFinset.card : ℝ) / Real.sqrt (Fintype.card (Fin 5 ⊕ Fin 9) : ℝ) := by
  rw [card_edgeFinset_k5WithNinePendants, card_k5WithPendants_verts]
  norm_num
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)), mul_comm,
    ← le_div_iff₀ (by norm_num : (0 : ℝ) < 5), Real.sqrt_le_left (by norm_num)]
  norm_num

end Witnesses

end Papers.arxiv_2609_07014
