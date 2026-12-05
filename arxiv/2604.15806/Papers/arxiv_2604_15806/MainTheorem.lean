module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ping Hu, Ting Lan, "On the Turán number of
   double stars", arXiv:2604.15806, https://arxiv.org/abs/2604.15806. Original paper copyright
   (c) 2026 Ping Hu, Ting Lan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15806.ConnectedDegreeBounds
public import Papers.arxiv_2604_15806.SpecialConstructions
import PaperLib.Combinatorics.Ramsey.DoubleStar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Connected Extremal Characterization and Exact Turán Number of $S_{3,b}$

This module completes the characterization of connected extremal $S_{3,b}$-free graphs and
determines the exact Turán number $\mathrm{ex}(n, S_{3,b})$ for all $b > 3$ and $n \ge b + 5$ from
Ping Hu and Ting Lan, *On the Turán number of double stars*, `arXiv:2604.15806`, under standard
Lean axioms.

## Source correspondence (`main0417.tex`)

* Section 3, connected extremal graphs:
  - `\label{clm:n=2b+1}` (`clm_n_eq_two_b_add_one`, `main0417.tex:437–445, 629–636`): for
    $b \ge 11$ and $n = 2b + 1$, $\Delta(G) = b + 1$ and $e(G) = \lfloor (bn + 3) / 2 \rfloor$.
  - `\label{clm:n=2b+2}` (`clm_n_eq_two_b_add_two`, `main0417.tex:638–646, 799–800`): for
    $b \ge 11$ and $n = 2b + 2$, $\Delta(G) = b + 1$ and
    $e(G) = \lfloor (bn + 2 + \lfloor b / 2 \rfloor) / 2 \rfloor$.
  - `\label{clm:n<2(b+4)}` (`clm_n_lt_two_mul_b_add_four`, `main0417.tex:803–919`): every
    connected extremal $S_{3,b}$-free graph on $n \ge b + 5$ vertices satisfies $n < 2(b + 4)$.
  - `\label{lem:connected}` (`lem_connected`, `main0417.tex:177–184`) and concrete witnesses for
    all three branches (`lem_connected_branch1_witness`, `lem_connected_branch2_witness`,
    `lem_connected_branch3_witness`).
* Section 4, proof of main theorem (`\label{sec:main}`, `main0417.tex:922–1044`):
  - `\label{clm:ni<b+4}` (`clm_ni_le_b_add_four`) and `\label{clm:ni>b+4}`
    (`clm_ni_ge_b_add_four`): component order bounds in disconnected extremal $S_{3,b}$-free
    graphs.
  - `\label{thm:main}` (`thm_main`, `main0417.tex:188–203`): exact four-branch formula for
    $\mathrm{ex}(n, S_{3,b})$ when $b > 3$ and $n \ge b + 5$.
* Section 5, concluding remarks (`\label{sec:conclu}`, `main0417.tex:1074–1081`):
  - Connected extremal summary for $a = 3$ (`rem_connected_a_three`).
-/

public section

namespace Papers.arxiv_2604_15806

open SimpleGraph Finset

/-! ### 1. Arithmetic and Connected-Component Helpers -/

private lemma two_mul_choose_two_add (x : ℕ) : 2 * x.choose 2 + x = x * x := by
  rw [Nat.choose_two_right]
  cases x with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have h := Nat.even_iff.mp (mul_comm m (m + 1) ▸ Nat.even_mul_succ_self m)
    have hdiv : 2 * ((m + 1) * m / 2) = (m + 1) * m := by omega
    nlinarith only [hdiv]

private lemma two_mul_choose_two_eq (x : ℕ) : 2 * x.choose 2 = x * (x - 1) := by
  cases x with
  | zero => simp
  | succ m =>
    have h := two_mul_choose_two_add (m + 1)
    simp only [Nat.add_sub_cancel]
    nlinarith only [h]

private lemma choose_two_add_div_two (x y : ℕ) :
    x.choose 2 + y / 2 = (x * (x - 1) + y) / 2 := by
  have hx := two_mul_choose_two_eq x
  omega

private lemma mul_choose_two_add_div_two (k x y : ℕ) :
    k * x.choose 2 + y / 2 = (k * (x * (x - 1)) + y) / 2 := by
  have hx : 2 * (k * x.choose 2) = k * (x * (x - 1)) := by
    rw [← mul_assoc, mul_comm 2 k, mul_assoc, two_mul_choose_two_eq]
  omega

private lemma card_edgeFinset_le_of_maxDegree_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hΔ : G.maxDegree ≤ d) :
    #G.edgeFinset ≤ d * Fintype.card V / 2 := by
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, G.degree v ≤ Fintype.card V * d := by
    simpa using sum_le_sum (s := Finset.univ) fun v _ ↦ (G.degree_le_maxDegree v).trans hΔ
  have hcomm : Fintype.card V * d = d * Fintype.card V := mul_comm _ _
  omega

private lemma div_mod_unique {p q k r d : ℕ} (hq : q < d) (hr : r < d)
    (h : p * d + q = k * d + r) : q = r ∧ p = k := by
  have hq_eq : q = r := by
    have h1 := congrArg (· % d) h
    simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hr] using h1
  exact ⟨hq_eq, Nat.eq_of_mul_eq_mul_right (by omega) (by omega : p * d = k * d)⟩

/-- Exact edge count of a connected extremal `(doubleStar 3 b)`-free graph of bounded order
`m`. -/
private def connEdgeVal (b m : ℕ) : ℕ :=
  if 11 ≤ b ∧ m = 2 * b + 1 then (b * m + 3) / 2
  else if 11 ≤ b ∧ m = 2 * b + 2 then (b * m + 2 + b / 2) / 2
  else b * m / 2

private lemma connEdgeVal_le_upper (b m : ℕ) :
    connEdgeVal b m ≤ (b * m + 2 + b / 2) / 2 := by
  dsimp only [connEdgeVal]
  split_ifs with h1 h2 <;> omega

private lemma cliqueUnion_add_connEdgeVal_le_extremalNumber {p b r : ℕ} (hr : b + 5 ≤ r) :
    p * (b + 4).choose 2 + connEdgeVal b r ≤
      extremalNumber (p * (b + 4) + r) (doubleStar 3 b) := by
  dsimp only [connEdgeVal]
  split_ifs with h1 h2
  · obtain ⟨hb11, rfl⟩ := h1
    let K := cliqueUnion (fun _ : Fin p ↦ b + 4) ⊕g graphH2 b
    have hfree : (doubleStar 3 b).Free K :=
      free_doubleStar_sum_iff.mpr ⟨free_doubleStar_cliqueUnion fun _ ↦ by omega,
        free_doubleStar_graphH2 hb11⟩
    have hle := card_edgeFinset_le_extremalNumber hfree
    have hverts : Fintype.card ((Σ _ : Fin p, Fin (b + 4)) ⊕
        ((Fin 3 ⊕ Fin (b - 1)) ⊕ Fin (b - 1))) = p * (b + 4) + (2 * b + 1) := by
      rw [Fintype.card_sum, card_verts_graphH2 hb11]; simp
    have hedges : #K.edgeFinset = p * (b + 4).choose 2 + (b * (2 * b + 1) + 3) / 2 := by
      have hs : #K.edgeFinset =
          #(cliqueUnion fun _ : Fin p ↦ b + 4).edgeFinset + #(graphH2 b).edgeFinset := by
        convert card_edgeFinset_sum (G := cliqueUnion fun _ : Fin p ↦ b + 4) (H := graphH2 b)
      rw [hs, card_edgeFinset_cliqueUnion, card_edgeFinset_graphH2 hb11]; simp
    rwa [hverts, hedges] at hle
  · obtain ⟨hb11, rfl⟩ := h2
    let K := cliqueUnion (fun _ : Fin p ↦ b + 4) ⊕g graphH3 b
    have hfree : (doubleStar 3 b).Free K :=
      free_doubleStar_sum_iff.mpr ⟨free_doubleStar_cliqueUnion fun _ ↦ by omega,
        free_doubleStar_graphH3 hb11⟩
    have hle := card_edgeFinset_le_extremalNumber hfree
    have hverts : Fintype.card ((Σ _ : Fin p, Fin (b + 4)) ⊕
        ((Fin (b + 2 - b / 2) ⊕ Fin (b / 2)) ⊕ Fin b)) = p * (b + 4) + (2 * b + 2) := by
      rw [Fintype.card_sum, card_verts_graphH3 b]; simp
    have hedges : #K.edgeFinset =
        p * (b + 4).choose 2 + (b * (2 * b + 2) + 2 + b / 2) / 2 := by
      have hs : #K.edgeFinset =
          #(cliqueUnion fun _ : Fin p ↦ b + 4).edgeFinset + #(graphH3 b).edgeFinset := by
        convert card_edgeFinset_sum (G := cliqueUnion fun _ : Fin p ↦ b + 4) (H := graphH3 b)
      rw [hs, card_edgeFinset_cliqueUnion, card_edgeFinset_graphH3 hb11]; simp
    rwa [hverts, hedges] at hle
  · exact cliquePlusHarary_le_extremalNumber_doubleStar (n := p * (b + 4) + r) (p := p)
      (m := b + 4) (d := b) (r := r) (a := 3) (b := b) (by omega) le_rfl (by omega) rfl

/-! ### 2. Connected Extremal Graphs on $2b + 1$ and $2b + 2$ Vertices -/

/-- Every connected `(doubleStar 3 b)`-free extremal graph on `2 * b + 1` vertices with `11 ≤ b`
has maximum degree `b + 1` and `(b * Fintype.card V + 3) / 2` edges. -/
theorem clm_n_eq_two_b_add_one {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : ℕ} (hb : 11 ≤ b) (hn : Fintype.card V = 2 * b + 1) (hconn : G.Connected)
    (hG : G.IsExtremal (doubleStar 3 b).Free) :
    G.maxDegree = b + 1 ∧ #G.edgeFinset = (b * Fintype.card V + 3) / 2 := by
  classical
  have hlow : (b * Fintype.card V + 3) / 2 ≤ #G.edgeFinset := by
    rw [card_edgeFinset_of_isExtremal_free hG, hn]
    exact le_extremalNumber_two_b_add_one hb
  have hΔ_up : G.maxDegree ≤ b + 1 :=
    maxDegree_le_add_one_of_lt_two_mul (by omega) (by omega) (by omega) hconn hG
  have hΔ : G.maxDegree = b + 1 := by
    by_contra hne
    have hle : #G.edgeFinset ≤ b * Fintype.card V / 2 :=
      card_edgeFinset_le_of_maxDegree_le (by omega)
    omega
  have _ : Nonempty V := hconn.nonempty
  obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
  have hv₀_eq : G.degree v₀ = G.maxDegree := hv₀.symm
  set V₁ : Finset V := insert v₀ (G.neighborFinset v₀)
  set V₂ : Finset V := Finset.univ \ V₁
  set S₁ : Finset V := (G.neighborFinset v₀).filter fun v ↦ 1 ≤ degreeOn G V₂ v
  have hup : #G.edgeFinset ≤ (b * Fintype.card V + 3) / 2 := by
    by_cases hs : S₁.card ≤ b - 1
    · have htot : #G.edgeFinset ≤ ((b + 2) * (b + 1) + S₁.card) / 2 + V₂.card.choose 2 :=
        (two_mul_card_edgeFinset_le_of_maxDegree_eq_add_one (by omega) (by omega)
          hconn hG hv₀_eq hΔ).2
      have hcardV₂ : V₂.card = b - 1 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ,
          card_insert_of_notMem (G.notMem_neighborFinset_self v₀),
          G.card_neighborFinset_eq_degree, hv₀_eq, hΔ]; omega
      rw [hcardV₂, Nat.choose_two_right, show b - 1 - 1 = b - 2 by omega] at htot
      have h1 : ((b + 2) * (b + 1) + S₁.card) / 2 ≤ ((b + 2) * (b + 1) + b - 1) / 2 :=
        Nat.div_le_div_right (by omega)
      have h2 : ((b + 2) * (b + 1) + b - 1) / 2 + (b - 1) * (b - 2) / 2 =
          (b * (2 * b + 1) + 3) / 2 := by
        rw [← card_edgeFinset_graphH2_eq_add hb, card_edgeFinset_graphH2 hb]
      rw [hn]; omega
    · have h2deg : 2 * #G.edgeFinset ≤ b * Fintype.card V + (b + 2 - S₁.card) :=
        two_mul_card_edgeFinset_le_of_v2_degree_le_b hb (by omega) (by omega) hconn hG hv₀_eq hΔ
      omega
  exact ⟨hΔ, le_antisymm hup hlow⟩

/-- Every connected `(doubleStar 3 b)`-free extremal graph on `2 * b + 2` vertices with `11 ≤ b`
has maximum degree `b + 1` and `(b * Fintype.card V + 2 + b / 2) / 2` edges. -/
theorem clm_n_eq_two_b_add_two {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : ℕ} (hb : 11 ≤ b) (hn : Fintype.card V = 2 * b + 2) (hconn : G.Connected)
    (hG : G.IsExtremal (doubleStar 3 b).Free) :
    G.maxDegree = b + 1 ∧ #G.edgeFinset = (b * Fintype.card V + 2 + b / 2) / 2 := by
  classical
  have hlow : (b * Fintype.card V + 2 + b / 2) / 2 ≤ #G.edgeFinset := by
    rw [card_edgeFinset_of_isExtremal_free hG, hn]
    exact le_extremalNumber_two_b_add_two hb
  have hΔ_up : G.maxDegree ≤ b + 1 :=
    maxDegree_le_add_one_of_lt_two_mul (by omega) (by omega) (by omega) hconn hG
  have hΔ : G.maxDegree = b + 1 := by
    by_contra hne
    have hle : #G.edgeFinset ≤ b * Fintype.card V / 2 :=
      card_edgeFinset_le_of_maxDegree_le (by omega)
    omega
  have _ : Nonempty V := hconn.nonempty
  obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
  have hv₀_eq : G.degree v₀ = G.maxDegree := hv₀.symm
  set V₁ : Finset V := insert v₀ (G.neighborFinset v₀)
  set V₂ : Finset V := Finset.univ \ V₁
  set S₁ : Finset V := (G.neighborFinset v₀).filter fun v ↦ 1 ≤ degreeOn G V₂ v
  have hup : #G.edgeFinset ≤ (b * Fintype.card V + 2 + b / 2) / 2 := by
    by_cases hs : S₁.card ≤ b / 2
    · have htot : #G.edgeFinset ≤ ((b + 2) * (b + 1) + S₁.card) / 2 + V₂.card.choose 2 :=
        (two_mul_card_edgeFinset_le_of_maxDegree_eq_add_one (by omega) (by omega)
          hconn hG hv₀_eq hΔ).2
      have hcardV₂ : V₂.card = b := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ,
          card_insert_of_notMem (G.notMem_neighborFinset_self v₀),
          G.card_neighborFinset_eq_degree, hv₀_eq, hΔ]; omega
      rw [hcardV₂, Nat.choose_two_right] at htot
      have h1 : ((b + 2) * (b + 1) + S₁.card) / 2 ≤ ((b + 2) * (b + 1) + b / 2) / 2 :=
        Nat.div_le_div_right (by omega)
      have h2 : ((b + 2) * (b + 1) + b / 2) / 2 + b * (b - 1) / 2 =
          (b * (2 * b + 2) + 2 + b / 2) / 2 := by
        rw [← card_edgeFinset_graphH3_eq_add hb, card_edgeFinset_graphH3 hb]
      rw [hn]; omega
    · have h2deg : 2 * #G.edgeFinset ≤ b * Fintype.card V + (b + 2 - S₁.card) :=
        two_mul_card_edgeFinset_le_of_v2_degree_le_b hb (by omega) (by omega) hconn hG hv₀_eq hΔ
      omega
  exact ⟨hΔ, le_antisymm hup hlow⟩

private lemma card_edgeFinset_eq_connEdgeVal_of_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {b : ℕ} (hb : 3 < b) (hn : b + 5 ≤ Fintype.card V)
    (hlt : Fintype.card V < 2 * (b + 4)) (hconn : G.Connected)
    (hG : G.IsExtremal (doubleStar 3 b).Free) :
    #G.edgeFinset = connEdgeVal b (Fintype.card V) := by
  dsimp only [connEdgeVal]
  split_ifs with h1 h2
  · exact (clm_n_eq_two_b_add_one h1.1 h1.2 hconn hG).2
  · exact (clm_n_eq_two_b_add_two h2.1 h2.2 hconn hG).2
  · refine (clm_nneq hb hn hlt ?_ hconn hG).2.1
    by_cases hb10 : b ≤ 10
    · exact Or.inl hb10
    · exact Or.inr ⟨by omega, fun heq ↦ h1 ⟨by omega, heq⟩, fun heq ↦ h2 ⟨by omega, heq⟩⟩

/-! ### 3. Component Decomposition Lemmas -/

private lemma card_verts_eq_sum_connectedComponent {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c] :
    Fintype.card V = ∑ c : G.ConnectedComponent, Fintype.card c := by
  let e : V ≃ Σ c : G.ConnectedComponent, c :=
    { toFun := fun v ↦
        ⟨G.connectedComponentMk v, ⟨v, ConnectedComponent.connectedComponentMk_mem⟩⟩
      invFun := fun ⟨_, ⟨v, _⟩⟩ ↦ v
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨c, ⟨v, hv⟩⟩ ↦ by
        have hc : G.connectedComponentMk v = c := hv
        cases hc; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]

private lemma card_edgeFinset_eq_sum_connectedComponent {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    [∀ c : G.ConnectedComponent, Fintype c]
    [∀ c : G.ConnectedComponent, DecidableRel c.toSimpleGraph.Adj] :
    #G.edgeFinset = ∑ c : G.ConnectedComponent, #c.toSimpleGraph.edgeFinset := by
  have hG : #G.edgeFinset = Fintype.card G.edgeSet := Set.toFinset_card G.edgeSet
  have hc : ∀ c : G.ConnectedComponent,
      #c.toSimpleGraph.edgeFinset = Fintype.card c.toSimpleGraph.edgeSet := fun c ↦
    Set.toFinset_card c.toSimpleGraph.edgeSet
  rw [hG, Fintype.card_congr G.edgeSetEquivSigmaConnectedComponent, Fintype.card_sigma]
  exact sum_congr rfl fun c _ ↦ (hc c).symm

private lemma card_edgeFinset_le_choose_two_of_simpleGraph {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    #H.edgeFinset ≤ (Fintype.card W).choose 2 := by
  classical
  calc #H.edgeFinset ≤ #(⊤ : SimpleGraph W).edgeFinset :=
        card_le_card (edgeFinset_subset_edgeFinset.mpr le_top)
    _ = (Fintype.card W).choose 2 := card_edgeFinset_top_eq_card_choose_two

private lemma card_edgeFinset_eq_choose_two_of_isExtremal_le {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {a b : ℕ}
    (hH : H.IsExtremal (doubleStar a b).Free) (hcard : Fintype.card W ≤ a + b + 1) :
    #H.edgeFinset = (Fintype.card W).choose 2 := by
  apply le_antisymm (card_edgeFinset_le_choose_two_of_simpleGraph H)
  rw [card_edgeFinset_of_isExtremal_free hH]
  simpa using cliquePlusClique_le_extremalNumber_doubleStar (n := Fintype.card W) (p := 0)
    (m := a + b + 1) (q := Fintype.card W) (a := a) (b := b) le_rfl hcard (by simp)

private lemma extremalNumber_card_add_eq_of_ne_connectedComponent {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ}
    (hG : G.IsExtremal (doubleStar a b).Free) {c₁ c₂ : G.ConnectedComponent}
    [Fintype c₁] [Fintype c₂] [DecidableRel c₁.toSimpleGraph.Adj]
    [DecidableRel c₂.toSimpleGraph.Adj] (hne : c₁ ≠ c₂) :
    extremalNumber (Fintype.card c₁ + Fintype.card c₂) (doubleStar a b) =
      #c₁.toSimpleGraph.edgeFinset + #c₂.toSimpleGraph.edgeFinset ∧
      Fintype.card c₁ + Fintype.card c₂ ≤ Fintype.card V := by
  classical
  have hdisj : ∀ v : V, ¬ (v ∈ c₁.supp ∧ v ∈ c₂.supp) := fun v ⟨h1, h2⟩ ↦
    hne (h1.symm.trans h2)
  let D : Finset V := Finset.univ.filter fun v ↦ v ∈ c₁.supp ∨ v ∈ c₂.supp
  have hclosed : ∀ u ∈ D, ∀ v ∉ D, ¬ G.Adj u v := fun u hu v hv hadj ↦ by
    have hu' := (mem_filter.mp hu).2
    refine hv (mem_filter.mpr ⟨mem_univ v, ?_⟩)
    exact hu'.elim (fun h1 ↦ Or.inl ((c₁.mem_supp_congr_adj hadj).mp h1))
      (fun h2 ↦ Or.inr ((c₂.mem_supp_congr_adj hadj).mp h2))
  have hext := isExtremal_induce_of_closed hG D hclosed
  let eqv : c₁ ⊕ c₂ ≃ (D : Set V) :=
    { toFun := Sum.elim (fun ⟨v, hv⟩ ↦ ⟨v, mem_coe.mpr (mem_filter.mpr ⟨mem_univ v, Or.inl hv⟩)⟩)
        (fun ⟨v, hv⟩ ↦ ⟨v, mem_coe.mpr (mem_filter.mpr ⟨mem_univ v, Or.inr hv⟩)⟩)
      invFun := fun ⟨v, hv⟩ ↦
        if h1 : v ∈ c₁.supp then .inl ⟨v, h1⟩
        else .inr ⟨v, ((mem_filter.mp (mem_coe.mp hv)).2).resolve_left h1⟩
      left_inv := by
        rintro (⟨v, hv⟩ | ⟨v, hv⟩) <;> dsimp only <;> split_ifs with h1
        · rfl
        · exact absurd hv h1
        · exact absurd ⟨h1, hv⟩ (hdisj v)
        · rfl
      right_inv := fun ⟨v, hv⟩ ↦ by dsimp only; split_ifs <;> rfl }
  let iso : (c₁.toSimpleGraph ⊕g c₂.toSimpleGraph) ≃g G.induce (D : Set V) :=
    { toEquiv := eqv
      map_rel_iff' := fun {x y} ↦ by
        rcases x with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases y with ⟨v, hv⟩ | ⟨v, hv⟩
        · simp [eqv, ConnectedComponent.toSimpleGraph_adj]
        · dsimp only [eqv, Sum.elim_inl, Sum.elim_inr]
          exact ⟨fun hadj ↦ False.elim (hdisj v ⟨(c₁.mem_supp_congr_adj hadj).mp hu, hv⟩),
            fun h ↦ by simp at h⟩
        · dsimp only [eqv, Sum.elim_inr, Sum.elim_inl]
          exact ⟨fun hadj ↦ False.elim (hdisj v ⟨hv, (c₂.mem_supp_congr_adj hadj).mp hu⟩),
            fun h ↦ by simp at h⟩
        · simp [eqv, ConnectedComponent.toSimpleGraph_adj] }
  have hcardD : Fintype.card (D : Set V) = Fintype.card c₁ + Fintype.card c₂ := by
    rw [← Fintype.card_congr eqv, Fintype.card_sum]
  have hedgesD : #(G.induce (D : Set V)).edgeFinset =
      #c₁.toSimpleGraph.edgeFinset + #c₂.toSimpleGraph.edgeFinset := by
    rw [← iso.card_edgeFinset_eq]
    convert card_edgeFinset_sum (G := c₁.toSimpleGraph) (H := c₂.toSimpleGraph)
  have hext_eq := card_edgeFinset_of_isExtremal_free hext
  rw [hcardD, hedgesD] at hext_eq
  have hD_coe : Fintype.card (D : Set V) = D.card := Fintype.card_coe D
  exact ⟨hext_eq.symm, by have := card_le_univ D; omega⟩

/-- In any `(doubleStar 3 b)`-free extremal graph, at most one connected component has fewer than
`b + 4` vertices. -/
theorem clm_ni_ge_b_add_four {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : ℕ} (hG : G.IsExtremal (doubleStar 3 b).Free) {c₁ c₂ : G.ConnectedComponent}
    (hne : c₁ ≠ c₂) :
    b + 4 ≤ Nat.card c₁ ∨ b + 4 ≤ Nat.card c₂ := by
  classical
  have : Fintype c₁ := Fintype.ofFinite _
  have : Fintype c₂ := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  by_contra hnot
  push Not at hnot
  obtain ⟨h1_lt, h2_lt⟩ := hnot
  have _ : Nonempty c₁ := c₁.connected_toSimpleGraph.nonempty
  have _ : Nonempty c₂ := c₂.connected_toSimpleGraph.nonempty
  have hn₁_pos : 1 ≤ Fintype.card c₁ := Fintype.card_pos
  have hn₂_pos : 1 ≤ Fintype.card c₂ := Fintype.card_pos
  have he1 := card_edgeFinset_le_choose_two_of_simpleGraph c₁.toSimpleGraph
  have he2 := card_edgeFinset_le_choose_two_of_simpleGraph c₂.toSimpleGraph
  have hex := (extremalNumber_card_add_eq_of_ne_connectedComponent hG hne).1
  by_cases hsum : Fintype.card c₁ + Fintype.card c₂ ≤ b + 4
  · have hclq := cliquePlusClique_le_extremalNumber_doubleStar
      (n := Fintype.card c₁ + Fintype.card c₂) (p := 0) (m := b + 4)
      (q := Fintype.card c₁ + Fintype.card c₂) (a := 3) (b := b) (by omega) (by omega) (by simp)
    simp only [zero_mul, zero_add] at hclq
    have hlt := lem_n1n2_sum hn₁_pos hn₂_pos
    omega
  · have hclq := cliquePlusClique_le_extremalNumber_doubleStar
      (n := Fintype.card c₁ + Fintype.card c₂) (p := 1) (m := b + 4)
      (q := Fintype.card c₁ + Fintype.card c₂ - (b + 4)) (a := 3) (b := b)
      (by omega) (by omega) (by omega)
    simp only [one_mul] at hclq
    have hlt := lem_n1n2_split (n := b + 5) (n₁ := Fintype.card c₁) (n₂ := Fintype.card c₂)
      (by omega) (by omega) (by omega)
    have hsub1 : b + 5 - 1 = b + 4 := by omega
    have hsub2 : Fintype.card c₁ + Fintype.card c₂ + 1 - (b + 5) =
        Fintype.card c₁ + Fintype.card c₂ - (b + 4) := by omega
    rw [hsub1, hsub2] at hlt
    omega

/-- Bounded-order predicate asserting that every connected `(doubleStar 3 b)`-free extremal graph
on `m` vertices (`b + 5 ≤ m ≤ N`) has `m < 2 * (b + 4)`. -/
private def ConnOrderBound (b N : ℕ) : Prop :=
  ∀ {m : ℕ}, b + 5 ≤ m → m ≤ N →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      G.Connected → G.IsExtremal (doubleStar 3 b).Free → m < 2 * (b + 4)

private lemma lt_two_mul_of_connOrderBound {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {b N : ℕ} (hBound : ConnOrderBound b N)
    (hm_low : b + 5 ≤ Fintype.card W) (hm_high : Fintype.card W ≤ N)
    (hconn : H.Connected) (hH : H.IsExtremal (doubleStar 3 b).Free) :
    Fintype.card W < 2 * (b + 4) := by
  classical
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H' : SimpleGraph (Fin (Fintype.card W)) := H.map e.toEmbedding
  let iso : H ≃g H' := Iso.map e H
  have hconn' : H'.Connected := iso.connected_iff.mp hconn
  have hExt' : H'.IsExtremal (doubleStar 3 b).Free := by
    rw [isExtremal_free_iff] at hH ⊢
    refine ⟨(free_congr .refl iso).mp hH.1, ?_⟩
    rw [← iso.card_edgeFinset_eq, Fintype.card_fin, hH.2]
  exact hBound hm_low hm_high H' hconn' hExt'

private lemma clm_ni_le_b_add_four_of_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {b N : ℕ} (hb : 3 < b) (hBound : ConnOrderBound b N)
    (hVN : Fintype.card V ≤ N) (hG : G.IsExtremal (doubleStar 3 b).Free)
    {c₁ c₂ : G.ConnectedComponent} [inst1 : Fintype c₁] [inst2 : Fintype c₂] (hne : c₁ ≠ c₂) :
    Fintype.card c₁ ≤ b + 4 ∨ Fintype.card c₂ ≤ b + 4 := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨h1_gt, h2_gt⟩ := hnot
  obtain ⟨hex, hsum_le⟩ := extremalNumber_card_add_eq_of_ne_connectedComponent hG hne
  have hc1_raw := isExtremal_toSimpleGraph_connectedComponent hG c₁
  have hc2_raw := isExtremal_toSimpleGraph_connectedComponent hG c₂
  have hc1_ext : c₁.toSimpleGraph.IsExtremal (doubleStar 3 b).Free := by
    convert hc1_raw
  have hc2_ext : c₂.toSimpleGraph.IsExtremal (doubleStar 3 b).Free := by
    convert hc2_raw
  have h1_lt := lt_two_mul_of_connOrderBound hBound (by omega) (by omega)
    c₁.connected_toSimpleGraph hc1_ext
  have h2_lt := lt_two_mul_of_connOrderBound hBound (by omega) (by omega)
    c₂.connected_toSimpleGraph hc2_ext
  have he1 : #c₁.toSimpleGraph.edgeFinset ≤ (b * Fintype.card c₁ + 2 + b / 2) / 2 :=
    (card_edgeFinset_eq_connEdgeVal_of_lt hb (by omega) h1_lt
      c₁.connected_toSimpleGraph hc1_ext).trans_le (connEdgeVal_le_upper _ _)
  have he2 : #c₂.toSimpleGraph.edgeFinset ≤ (b * Fintype.card c₂ + 2 + b / 2) / 2 :=
    (card_edgeFinset_eq_connEdgeVal_of_lt hb (by omega) h2_lt
      c₂.connected_toSimpleGraph hc2_ext).trans_le (connEdgeVal_le_upper _ _)
  let r : ℕ := Fintype.card c₁ + Fintype.card c₂ - (b + 4)
  have hhar := cliquePlusHarary_le_extremalNumber_doubleStar
    (n := Fintype.card c₁ + Fintype.card c₂) (p := 1) (m := b + 4) (d := b)
    (r := r) (a := 3) (b := b) (by omega) le_rfl (by omega) (by omega)
  rw [one_mul, choose_two_add_div_two] at hhar
  have hsum_edges : #c₁.toSimpleGraph.edgeFinset + #c₂.toSimpleGraph.edgeFinset ≤
      (b * (Fintype.card c₁ + Fintype.card c₂) + b + 4) / 2 := by
    have hmul : b * Fintype.card c₁ + b * Fintype.card c₂ =
        b * (Fintype.card c₁ + Fintype.card c₂) := (mul_add _ _ _).symm
    omega
  have hgap : (b * (Fintype.card c₁ + Fintype.card c₂) + b + 4) + 2 ≤
      (b + 4) * (b + 4 - 1) + b * r := by
    have hr_eq : Fintype.card c₁ + Fintype.card c₂ = r + (b + 4) := by omega
    rw [show b + 4 - 1 = b + 3 by omega]
    nlinarith only [hb, hr_eq]
  omega

private lemma eq_b_add_four_of_other_ge_of_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {b N : ℕ} (hb : 3 < b) (hBound : ConnOrderBound b N)
    (hVN : Fintype.card V ≤ N) (hG : G.IsExtremal (doubleStar 3 b).Free)
    {c₁ c₂ : G.ConnectedComponent} [Fintype c₁] [Fintype c₂] (hne : c₁ ≠ c₂)
    (hc₂ : b + 5 ≤ Fintype.card c₂) :
    Fintype.card c₁ = b + 4 := by
  classical
  have hc₁_le : Fintype.card c₁ ≤ b + 4 :=
    (clm_ni_le_b_add_four_of_bound hb hBound hVN hG hne).resolve_right (by omega)
  by_contra hc₁_ne
  have hc₁_lt : Fintype.card c₁ ≤ b + 3 := by omega
  have _ : Nonempty c₁ := c₁.connected_toSimpleGraph.nonempty
  have hn₁_pos : 1 ≤ Fintype.card c₁ := Fintype.card_pos
  obtain ⟨hex, hsum_le⟩ := extremalNumber_card_add_eq_of_ne_connectedComponent hG hne
  have hc2_ext : c₂.toSimpleGraph.IsExtremal (doubleStar 3 b).Free := by
    convert isExtremal_toSimpleGraph_connectedComponent hG c₂
  have h2_lt := lt_two_mul_of_connOrderBound hBound hc₂ (by omega)
    c₂.connected_toSimpleGraph hc2_ext
  have he1 := card_edgeFinset_le_choose_two_of_simpleGraph c₁.toSimpleGraph
  have he2_eq := card_edgeFinset_eq_connEdgeVal_of_lt hb hc₂ h2_lt
    c₂.connected_toSimpleGraph hc2_ext
  set n₁ := Fintype.card c₁
  set n₂ := Fintype.card c₂
  by_cases hn₁_le_b : n₁ ≤ b
  · have hlow := eq_lowerbound_extremalNumber_doubleStar (n := n₁ + n₂) (a := 3) (b := b)
      (by omega)
    have hprod_le : n₁ * (n₁ - 1) ≤ b * (n₁ - 1) := Nat.mul_le_mul_right _ hn₁_le_b
    have hsub1 : b * (n₁ - 1) + b = b * n₁ := by
      have : n₁ - 1 + 1 = n₁ := by omega
      nlinarith only [this]
    by_cases hb10 : b ≤ 10
    · have hcval : connEdgeVal b n₂ = b * n₂ / 2 := by
        dsimp only [connEdgeVal]; split_ifs <;> omega
      rw [hcval] at he2_eq
      have htot : #c₁.toSimpleGraph.edgeFinset + #c₂.toSimpleGraph.edgeFinset ≤
          (n₁ * (n₁ - 1) + b * n₂) / 2 := by
        have := choose_two_add_div_two n₁ (b * n₂); omega
      have hgap : (n₁ * (n₁ - 1) + b * n₂) + 2 ≤ b * (n₁ + n₂) := by
        nlinarith only [hb, hprod_le, hsub1]
      omega
    · have hb11 : 11 ≤ b := by omega
      have he2_up : #c₂.toSimpleGraph.edgeFinset ≤ (b * n₂ + 2 + b / 2) / 2 :=
        he2_eq.trans_le (connEdgeVal_le_upper _ _)
      have htot : #c₁.toSimpleGraph.edgeFinset + #c₂.toSimpleGraph.edgeFinset ≤
          (n₁ * (n₁ - 1) + (b * n₂ + 2 + b / 2)) / 2 := by
        have := choose_two_add_div_two n₁ (b * n₂ + 2 + b / 2); omega
      have hgap : (n₁ * (n₁ - 1) + (b * n₂ + 2 + b / 2)) + 2 ≤ b * (n₁ + n₂) := by
        have hb2 : 2 + b / 2 + 2 ≤ b := by omega
        nlinarith only [hb11, hprod_le, hsub1, hb2]
      omega
  · have hn₁_ge : b + 1 ≤ n₁ := by omega
    let r : ℕ := n₁ + n₂ - (b + 4)
    have hhar := cliquePlusHarary_le_extremalNumber_doubleStar (n := n₁ + n₂) (p := 1)
      (m := b + 4) (d := b) (r := r) (a := 3) (b := b) (by omega) le_rfl (by omega) (by omega)
    rw [one_mul, choose_two_add_div_two] at hhar
    have he2_up : #c₂.toSimpleGraph.edgeFinset ≤ (b * n₂ + 2 + b / 2) / 2 :=
      he2_eq.trans_le (connEdgeVal_le_upper _ _)
    have htot : #c₁.toSimpleGraph.edgeFinset + #c₂.toSimpleGraph.edgeFinset ≤
        (n₁ * (n₁ - 1) + (b * n₂ + 2 + b / 2)) / 2 := by
      have := choose_two_add_div_two n₁ (b * n₂ + 2 + b / 2); omega
    have hgap : (n₁ * (n₁ - 1) + (b * n₂ + 2 + b / 2)) + 2 ≤
        (b + 4) * (b + 4 - 1) + b * r := by
      have hr_eq : n₁ + n₂ = r + (b + 4) := by omega
      have hk : n₁ - (b + 1) ≤ 2 := by omega
      have hn₁_eq : n₁ = b + 1 + (n₁ - (b + 1)) := by omega
      have hn₁_sub : n₁ - 1 = b + (n₁ - (b + 1)) := by omega
      have hprod : n₁ * (n₁ - (b + 1)) ≤ 2 * (b + 3) := by
        calc n₁ * (n₁ - (b + 1)) ≤ (b + 3) * 2 := Nat.mul_le_mul hc₁_lt hk
          _ = 2 * (b + 3) := mul_comm _ _
      have hb2 : b / 2 ≤ b := Nat.div_le_self b 2
      rw [show b + 4 - 1 = b + 3 by omega]
      nlinarith only [hb, hr_eq, hn₁_eq, hn₁_sub, hprod, hb2]
    omega

private lemma extremalNumber_eq_of_connOrderBound {m b p q N : ℕ} (hb : 3 < b)
    (hBound : ConnOrderBound b N) (hm_low : b + 5 ≤ m) (hm_high : m ≤ N)
    (hpq : m = p * (b + 4) + q) (hq : q ≤ b + 3) :
    extremalNumber m (doubleStar 3 b) =
      if q = 0 then p * (b + 4).choose 2
      else max (p * (b + 4).choose 2 + q.choose 2)
        ((p - 1) * (b + 4).choose 2 + connEdgeVal b (b + 4 + q)) := by
  classical
  have hp1 : 1 ≤ p := by nlinarith only [hm_low, hpq, hq]
  have hp_sub : p - 1 + 1 = p := by omega
  have hp_m : (p - 1) * (b + 4) + (b + 4 + q) = m := by nlinarith only [hpq, hp_sub]
  have hne_bot : doubleStar 3 b ≠ ⊥ := fun h ↦ by
    have hadj : (doubleStar 3 b).Adj (.inl none) (.inr none) := by simp
    rw [h] at hadj; exact hadj
  obtain ⟨G, instDec, hG⟩ := exists_isExtremal_free (V := Fin m) hne_bot
  let _ : DecidableRel G.Adj := instDec
  have hex_G : extremalNumber m (doubleStar 3 b) = #G.edgeFinset := by
    have h := card_edgeFinset_of_isExtremal_free hG
    rw [Fintype.card_fin] at h
    exact h.symm
  have hclq_low : p * (b + 4).choose 2 + q.choose 2 ≤ extremalNumber m (doubleStar 3 b) :=
    cliquePlusClique_le_extremalNumber_doubleStar (n := m) (by omega) (by omega) hpq
  have hverts := card_verts_eq_sum_connectedComponent G
  rw [Fintype.card_fin] at hverts
  have hc_le_m : ∀ c : G.ConnectedComponent, Fintype.card c ≤ m := fun c ↦
    (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ c)).trans hverts.symm.le
  have hedges := card_edgeFinset_eq_sum_connectedComponent G
  have hcard_fin : Fintype.card (Fin m) ≤ N := by simpa using hm_high
  by_cases hex_big : ∃ c : G.ConnectedComponent, b + 5 ≤ Fintype.card c
  · obtain ⟨ct, hct⟩ := hex_big
    have hct_le : Fintype.card ct ≤ N := (hc_le_m ct).trans hm_high
    have hother_eq : ∀ c : G.ConnectedComponent, c ≠ ct → Fintype.card c = b + 4 := fun c hc ↦
      eq_b_add_four_of_other_ge_of_bound hb hBound hcard_fin hG hc hct
    have hct_ext : ct.toSimpleGraph.IsExtremal (doubleStar 3 b).Free := by
      convert isExtremal_toSimpleGraph_connectedComponent hG ct
    have hct_lt : Fintype.card ct < 2 * (b + 4) :=
      lt_two_mul_of_connOrderBound hBound hct hct_le ct.connected_toSimpleGraph hct_ext
    set k : ℕ := (Finset.univ.erase ct).card
    have hsum_verts : m = k * (b + 4) + Fintype.card ct := by
      calc m = ∑ c : G.ConnectedComponent, Fintype.card c := hverts
        _ = Fintype.card ct + ∑ c ∈ Finset.univ.erase ct, Fintype.card c :=
            (add_sum_erase _ _ (mem_univ ct)).symm
        _ = Fintype.card ct + k * (b + 4) := by
            rw [sum_congr rfl fun c hc ↦ hother_eq c (mem_erase.mp hc).1, sum_const, smul_eq_mul]
        _ = k * (b + 4) + Fintype.card ct := add_comm _ _
    let r : ℕ := Fintype.card ct - (b + 4)
    have hr_bounds : 1 ≤ r ∧ r ≤ b + 3 := by omega
    have hdiv_eq : m = (k + 1) * (b + 4) + r := by
      have : Fintype.card ct = (b + 4) + r := by omega
      nlinarith only [hsum_verts, this]
    have hqr : q = r ∧ p = k + 1 :=
      div_mod_unique (d := b + 4) (by omega) (by omega) (hpq.symm.trans hdiv_eq)
    have hother_edges : ∀ c ∈ Finset.univ.erase ct,
        #c.toSimpleGraph.edgeFinset = (b + 4).choose 2 := fun c hc ↦ by
      have hc_card := hother_eq c (mem_erase.mp hc).1
      have hc_ext : c.toSimpleGraph.IsExtremal (doubleStar 3 b).Free := by
        convert isExtremal_toSimpleGraph_connectedComponent hG c
      rw [card_edgeFinset_eq_choose_two_of_isExtremal_le hc_ext (by omega), hc_card]
    have hct_edges : #ct.toSimpleGraph.edgeFinset = connEdgeVal b (b + 4 + q) := by
      rw [card_edgeFinset_eq_connEdgeVal_of_lt hb hct hct_lt ct.connected_toSimpleGraph hct_ext,
        show Fintype.card ct = b + 4 + q by omega]
    have hG_edges : #G.edgeFinset =
        (p - 1) * (b + 4).choose 2 + connEdgeVal b (b + 4 + q) := by
      calc #G.edgeFinset = ∑ c : G.ConnectedComponent, #c.toSimpleGraph.edgeFinset := hedges
        _ = #ct.toSimpleGraph.edgeFinset +
              ∑ c ∈ Finset.univ.erase ct, #c.toSimpleGraph.edgeFinset :=
            (add_sum_erase _ _ (mem_univ ct)).symm
        _ = connEdgeVal b (b + 4 + q) + k * (b + 4).choose 2 := by
            rw [hct_edges, sum_congr rfl hother_edges, sum_const, smul_eq_mul]
        _ = (p - 1) * (b + 4).choose 2 + connEdgeVal b (b + 4 + q) := by
            rw [show k = p - 1 by omega, add_comm]
    have hq_ne : q ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq_ne]
    exact le_antisymm (hex_G ▸ hG_edges ▸ le_max_right _ _)
      (max_le hclq_low (by
        have hconn_low := cliqueUnion_add_connEdgeVal_le_extremalNumber (p := p - 1) (b := b)
          (r := b + 4 + q) (by omega)
        rwa [hp_m] at hconn_low))
  · push Not at hex_big
    have hall_le : ∀ c : G.ConnectedComponent, Fintype.card c ≤ b + 4 := fun c ↦ by
      have := hex_big c; omega
    have hall_edges : ∀ c : G.ConnectedComponent,
        #c.toSimpleGraph.edgeFinset = (Fintype.card c).choose 2 := fun c ↦ by
      have hc := hall_le c
      have hc_ext : c.toSimpleGraph.IsExtremal (doubleStar 3 b).Free := by
        convert isExtremal_toSimpleGraph_connectedComponent hG c
      exact card_edgeFinset_eq_choose_two_of_isExtremal_le hc_ext (by omega)
    by_cases hex_small : ∃ c : G.ConnectedComponent, Fintype.card c ≤ b + 3
    · obtain ⟨c₀, hc₀⟩ := hex_small
      have _ : Nonempty c₀ := c₀.connected_toSimpleGraph.nonempty
      have hc₀_pos : 1 ≤ Fintype.card c₀ := Fintype.card_pos
      have hother_eq : ∀ c : G.ConnectedComponent, c ≠ c₀ → Fintype.card c = b + 4 :=
        fun c hc ↦ by
          have hge := clm_ni_ge_b_add_four hG hc
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hge
          exact le_antisymm (hall_le c) (hge.resolve_right (by omega))
      set k : ℕ := (Finset.univ.erase c₀).card
      have hsum_verts : m = k * (b + 4) + Fintype.card c₀ := by
        calc m = ∑ c : G.ConnectedComponent, Fintype.card c := hverts
          _ = Fintype.card c₀ + ∑ c ∈ Finset.univ.erase c₀, Fintype.card c :=
              (add_sum_erase _ _ (mem_univ c₀)).symm
          _ = Fintype.card c₀ + k * (b + 4) := by
              rw [sum_congr rfl fun c hc ↦ hother_eq c (mem_erase.mp hc).1, sum_const,
                smul_eq_mul]
          _ = k * (b + 4) + Fintype.card c₀ := add_comm _ _
      have hqc : q = Fintype.card c₀ ∧ p = k :=
        div_mod_unique (d := b + 4) (by omega) (by omega) (hpq.symm.trans hsum_verts)
      have hG_edges : #G.edgeFinset = p * (b + 4).choose 2 + q.choose 2 := by
        calc #G.edgeFinset = ∑ c : G.ConnectedComponent, #c.toSimpleGraph.edgeFinset := hedges
          _ = #c₀.toSimpleGraph.edgeFinset +
                ∑ c ∈ Finset.univ.erase c₀, #c.toSimpleGraph.edgeFinset :=
              (add_sum_erase _ _ (mem_univ c₀)).symm
          _ = q.choose 2 + k * (b + 4).choose 2 := by
              rw [hall_edges c₀, ← hqc.1,
                sum_congr rfl fun c hc ↦ by rw [hall_edges c, hother_eq c (mem_erase.mp hc).1],
                sum_const, smul_eq_mul]
          _ = p * (b + 4).choose 2 + q.choose 2 := by rw [← hqc.2, add_comm]
      have hq_ne : q ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq_ne]
      exact le_antisymm (hex_G ▸ hG_edges ▸ le_max_left _ _)
        (max_le hclq_low (by
          have hconn_low := cliqueUnion_add_connEdgeVal_le_extremalNumber (p := p - 1) (b := b)
            (r := b + 4 + q) (by omega)
          rwa [hp_m] at hconn_low))
    · push Not at hex_small
      have hall_eq : ∀ c : G.ConnectedComponent, Fintype.card c = b + 4 := fun c ↦
        le_antisymm (hall_le c) (hex_small c)
      set k : ℕ := Fintype.card G.ConnectedComponent
      have hsum_verts : m = k * (b + 4) + 0 := by
        calc m = ∑ c : G.ConnectedComponent, Fintype.card c := hverts
          _ = k * (b + 4) + 0 := by
              rw [sum_congr rfl fun c _ ↦ hall_eq c, sum_const, card_univ, smul_eq_mul, add_zero]
      have hq0 : q = 0 ∧ p = k :=
        div_mod_unique (d := b + 4) (by omega) (by omega) (hpq.symm.trans hsum_verts)
      have hG_edges : #G.edgeFinset = p * (b + 4).choose 2 := by
        calc #G.edgeFinset = ∑ c : G.ConnectedComponent, #c.toSimpleGraph.edgeFinset := hedges
          _ = k * (b + 4).choose 2 := by
              rw [sum_congr rfl fun c _ ↦ by rw [hall_edges c, hall_eq c],
                sum_const, card_univ, smul_eq_mul]
          _ = p * (b + 4).choose 2 := by rw [← hq0.2]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hq0.1 h, hex_G, hG_edges]

/-! ### 4. Connected Order Bound and `\label{lem:connected}` -/

private lemma connOrderBound_all (b : ℕ) (hb : 3 < b) : ∀ N : ℕ, ConnOrderBound b N := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro m hm_low hm_high G _ hconn hG
    by_cases hltN : m < N
    · exact ih m hltN hm_low le_rfl G hconn hG
    have hm_eq_N : m = N := by omega
    subst hm_eq_N
    have hBound_pred : ConnOrderBound b (m - 1) := by
      intro k hk_low hk_high
      exact ih (m - 1) (by omega) hk_low hk_high
    have hΔ_max : G.maxDegree ≤ b + 2 := by
      have h := maxDegree_le_of_connected_of_isExtremal_doubleStar (a := 3) (b := b)
        (by omega) hb (by rw [Fintype.card_fin]; omega) hconn hG
      omega
    by_contra hge
    have hm2 : 2 * (b + 4) ≤ m := by omega
    let p : ℕ := m / (b + 4)
    let q : ℕ := m % (b + 4)
    have hpq : m = p * (b + 4) + q := by
      dsimp only [p, q]; rw [mul_comm, Nat.div_add_mod]
    have hq : q ≤ b + 3 := by
      have := Nat.mod_lt m (by omega : 0 < b + 4); omega
    have hp2 : 2 ≤ p := by nlinarith only [hm2, hpq, hq]
    have hp_sub1 : p - 1 + 1 = p := by omega
    have hex_G : #G.edgeFinset = extremalNumber m (doubleStar 3 b) := by
      have := card_edgeFinset_of_isExtremal_free hG; rwa [Fintype.card_fin] at this
    have hL_clq : p * (b + 4).choose 2 + q.choose 2 ≤ #G.edgeFinset := by
      rw [hex_G]
      exact cliquePlusClique_le_extremalNumber_doubleStar (n := m) (by omega) (by omega) hpq
    have hL_har : (p - 1) * (b + 4).choose 2 + b * (b + 4 + q) / 2 ≤ #G.edgeFinset := by
      rw [hex_G]
      exact cliquePlusHarary_le_extremalNumber_doubleStar (n := m) (p := p - 1) (m := b + 4)
        (d := b) (r := b + 4 + q) (a := 3) (b := b) (by omega) le_rfl (by omega)
        (by nlinarith only [hpq, hp_sub1])
    have hedges_b2 : #G.edgeFinset ≤ (b + 2) * m / 2 := by
      simpa using card_edgeFinset_le_of_maxDegree_le hΔ_max
    have h_p_le_4 : p ≤ 4 := by
      by_contra hp5
      let k : ℕ := p - 3
      have hp_k : p = k + 3 := by omega
      have hp1_k : p - 1 = k + 2 := by omega
      have hk2 : 2 ≤ k := by omega
      rw [mul_choose_two_add_div_two] at hL_har
      have hgap : (b + 2) * m + 2 ≤ (p - 1) * ((b + 4) * (b + 4 - 1)) + b * (b + 4 + q) := by
        rw [show b + 4 - 1 = b + 3 by omega, hp1_k]
        have hm_k : m = (k + 3) * (b + 4) + q := by rw [← hp_k]; exact hpq
        have hid : (k + 2) * ((b + 4) * (b + 3)) + b * (b + 4 + q) + 2 * q =
            (b + 2) * ((k + 3) * (b + 4) + q) + k * (b + 4) := by ring
        have hk_ge : 2 * q + 2 ≤ k * (b + 4) :=
          (by omega : 2 * q + 2 ≤ 2 * (b + 4)).trans (Nat.mul_le_mul_right _ hk2)
        rw [hm_k]; omega
      omega
    have hΔ_eq : G.maxDegree = b + 2 := by
      by_contra hne
      have hedges_b1 : #G.edgeFinset ≤ (b + 1) * m / 2 := by
        simpa using card_edgeFinset_le_of_maxDegree_le (by omega : G.maxDegree ≤ b + 1)
      by_cases hq_max : q = b + 3
      · have hch4 := two_mul_choose_two_eq (b + 4)
        have hch3 := two_mul_choose_two_eq (b + 3)
        rw [show b + 4 - 1 = b + 3 by omega] at hch4
        rw [show b + 3 - 1 = b + 2 by omega] at hch3
        rw [hq_max] at hL_clq
        have hm_max : m = p * (b + 4) + (b + 3) := hpq.trans (by rw [hq_max])
        have h2clq : (b + 1) * m + 2 ≤ 2 * (p * (b + 4).choose 2 + (b + 3).choose 2) := by
          have hp_ch : 2 * (p * (b + 4).choose 2) = p * ((b + 4) * (b + 3)) := by
            nlinarith only [hch4]
          have hid : p * ((b + 4) * (b + 3)) + (b + 3) * (b + 2) =
              (b + 1) * (p * (b + 4) + (b + 3)) + 2 * p * (b + 4) + (b + 3) := by ring
          rw [hm_max]; omega
        omega
      · rw [mul_choose_two_add_div_two] at hL_har
        let k : ℕ := p - 2
        have hp_k : p = k + 2 := by omega
        have hp1_k : p - 1 = k + 1 := by omega
        have hgap : (b + 1) * m + 2 ≤ (p - 1) * ((b + 4) * (b + 4 - 1)) + b * (b + 4 + q) := by
          rw [show b + 4 - 1 = b + 3 by omega, hp1_k]
          have hm_k : m = (k + 2) * (b + 4) + q := by rw [← hp_k]; exact hpq
          have hid : (k + 1) * ((b + 4) * (b + 3)) + b * (b + 4 + q) + q =
              (b + 1) * ((k + 2) * (b + 4) + q) + (2 * k + 1) * (b + 4) := by ring
          have hk_ge : q + 2 ≤ (2 * k + 1) * (b + 4) :=
            (by omega : q + 2 ≤ 1 * (b + 4)).trans (Nat.mul_le_mul_right _ (by omega))
          rw [hm_k]; omega
        omega
    have hq_mid : p + 1 ≤ q ∧ q ≤ b + 3 - p := by
      have hch4 := two_mul_choose_two_eq (b + 4)
      have hchq := two_mul_choose_two_eq q
      rw [show b + 4 - 1 = b + 3 by omega] at hch4
      have hp_ch : 2 * (p * (b + 4).choose 2) = p * ((b + 4) * (b + 3)) := by
        nlinarith only [hch4]
      refine ⟨?_, ?_⟩
      · by_contra hq_low
        have hq_le_p : q ≤ p := by omega
        have hgap : (b + 2) * m + 2 ≤ 2 * (p * (b + 4).choose 2 + q.choose 2) := by
          by_cases hq0 : q = 0
          · have hm0 : m = p * (b + 4) := by omega
            have hch0 : q.choose 2 = 0 := by rw [hq0]; rfl
            rw [hm0, hch0]
            nlinarith only [hb, hp2, hp_ch]
          · have hq1 : q - 1 + 1 = q := by omega
            have hp_q : p - q + q = p := Nat.sub_add_cancel hq_le_p
            have hpos : 0 ≤ (p - q) * (b + 4) := Nat.zero_le _
            nlinarith only [hb, hp2, hq_le_p, hq1, hp_q, hpos, hpq, hp_ch, hchq]
        omega
      · by_contra hq_high
        have hr_le : b + 3 - q ≤ p - 1 := by omega
        have hq1 : q - 1 + 1 = q := by omega
        have hr_eq : (b + 3 - q) + q = b + 3 := Nat.sub_add_cancel hq
        have hprod_le : q * (b + 3 - q) ≤ (b + 3) * (p - 1) :=
          Nat.mul_le_mul hq hr_le
        have hgap : (b + 2) * m + 2 ≤ 2 * (p * (b + 4).choose 2 + q.choose 2) := by
          nlinarith only [hb, hp2, hq1, hr_eq, hprod_le, hp_sub1, hpq, hp_ch, hchq]
        omega
    have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
    have hv₀_eq : G.degree v₀ = G.maxDegree := hv₀.symm
    set V₁ : Finset (Fin m) := insert v₀ (G.neighborFinset v₀)
    set V₂ : Finset (Fin m) := Finset.univ \ V₁
    have hcardV₂_raw : V₂.card = m - (b + 3) := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_insert_of_notMem (G.notMem_neighborFinset_self v₀),
        G.card_neighborFinset_eq_degree, hv₀_eq, hΔ_eq]
    have hcardV₂ : V₂.card = (p - 1) * (b + 4) + (q + 1) := by
      have hm_split : m = (p - 1) * (b + 4) + (b + 4) + q := by
        have : p * (b + 4) = (p - 1) * (b + 4) + (b + 4) := by
          calc p * (b + 4) = (p - 1 + 1) * (b + 4) := by rw [hp_sub1]
            _ = (p - 1) * (b + 4) + (b + 4) := by ring
        omega
      omega
    have hV₂_low : b + 5 ≤ V₂.card := by
      have hge1 : 1 * (b + 4) ≤ (p - 1) * (b + 4) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hV₂_high : V₂.card ≤ m - 1 := by omega
    have hv1_bound : #G.edgeFinset ≤
        (b + 3).choose 2 + #(G.induce (V₂ : Set (Fin m))).edgeFinset :=
      (card_edgeFinset_v1_add_cross_le_of_maxDegree_eq_add_two hb
        (by rw [Fintype.card_fin]; exact hm_low) hconn hG hv₀_eq hΔ_eq).2
    have hV₂_le_ex : #(G.induce (V₂ : Set (Fin m))).edgeFinset ≤
        extremalNumber V₂.card (doubleStar 3 b) := by
      have hfree_V₂ : (doubleStar 3 b).Free (G.induce (V₂ : Set (Fin m))) :=
        fun h ↦ hG.1 (h.trans ⟨Copy.induce G (V₂ : Set (Fin m))⟩)
      have hle := card_edgeFinset_le_extremalNumber hfree_V₂
      have hcoe : Fintype.card (V₂ : Set (Fin m)) = V₂.card := Fintype.card_coe V₂
      rwa [hcoe] at hle
    have hex_V₂ := extremalNumber_eq_of_connOrderBound hb hBound_pred hV₂_low hV₂_high
      hcardV₂ (by omega)
    rw [ite_eq_right_iff.mpr fun h ↦ by omega] at hex_V₂
    rw [hex_V₂, show p - 1 - 1 = p - 2 by omega] at hV₂_le_ex
    have hch4 := two_mul_choose_two_eq (b + 4)
    have hch3 := two_mul_choose_two_eq (b + 3)
    have hchq := two_mul_choose_two_eq q
    have hchq1 := two_mul_choose_two_eq (q + 1)
    rw [show b + 4 - 1 = b + 3 by omega] at hch4
    rw [show b + 3 - 1 = b + 2 by omega] at hch3
    rw [show q + 1 - 1 = q by omega] at hchq1
    have hch4_sub : (b + 3).choose 2 + (b + 3) = (b + 4).choose 2 := by
      nlinarith only [hch4, hch3]
    have hchq_sub : q.choose 2 + q = (q + 1).choose 2 := by
      have hq1 : q - 1 + 1 = q := by omega
      nlinarith only [hq1, hchq, hchq1]
    by_cases hmax_left : #(G.induce (V₂ : Set (Fin m))).edgeFinset ≤
        (p - 1) * (b + 4).choose 2 + (q + 1).choose 2
    · have hp_split : p * (b + 4).choose 2 = (p - 1) * (b + 4).choose 2 + (b + 4).choose 2 := by
        nlinarith only [hp_sub1]
      have hlt_clq : (b + 3).choose 2 + ((p - 1) * (b + 4).choose 2 + (q + 1).choose 2) <
          p * (b + 4).choose 2 + q.choose 2 := by
        have hq_lt : q < b + 3 := by omega
        nlinarith only [hch4_sub, hchq_sub, hp_split, hq_lt]
      omega
    · have hmax_right : #(G.induce (V₂ : Set (Fin m))).edgeFinset ≤
          (p - 2) * (b + 4).choose 2 + connEdgeVal b (b + 4 + (q + 1)) := by omega
      have hconn_up : connEdgeVal b (b + 4 + (q + 1)) ≤
          (b * (b + 4 + (q + 1)) + 2 + b / 2) / 2 := connEdgeVal_le_upper _ _
      have hlt_step : (b * (b + 4 + (q + 1)) + 2 + b / 2) / 2 <
          (b + 3) + b * (b + 4 + q) / 2 := by
        have hb2 : b / 2 ≤ b := Nat.div_le_self b 2
        have hmul : b * (b + 4 + (q + 1)) = b * (b + 4 + q) + b := by ring
        omega
      have hp_split2 : (p - 1) * (b + 4).choose 2 =
          (p - 2) * (b + 4).choose 2 + (b + 4).choose 2 := by
        have hp_sub2 : p - 2 + 1 = p - 1 := by omega
        nlinarith only [hp_sub2]
      omega

/-- Every connected `(doubleStar 3 b)`-free extremal graph on at least `b + 5` vertices with
`3 < b` has strictly fewer than `2 * (b + 4)` vertices. -/
theorem clm_n_lt_two_mul_b_add_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {b : ℕ} (hb : 3 < b) (hn : b + 5 ≤ Fintype.card V)
    (hconn : G.Connected) (hG : G.IsExtremal (doubleStar 3 b).Free) :
    Fintype.card V < 2 * (b + 4) :=
  lt_two_mul_of_connOrderBound (connOrderBound_all b hb (Fintype.card V)) hn le_rfl hconn hG

/-- Structure of connected `(doubleStar 3 b)`-free extremal graphs on `n ≥ b + 5` vertices
(`3 < b`): `n < 2 * (b + 4)`, and `(G.maxDegree, #G.edgeFinset)` is determined by `(b, n)` across
three mutually exclusive regimes. -/
theorem lem_connected {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : ℕ} (hb : 3 < b) (hn : b + 5 ≤ Fintype.card V)
    (hG : G.IsExtremal (doubleStar 3 b).Free) (hconn : G.Connected) :
    Fintype.card V < 2 * (b + 4) ∧
      ((b ≤ 10 ∨ (11 ≤ b ∧ Fintype.card V ≠ 2 * b + 1 ∧ Fintype.card V ≠ 2 * b + 2)) →
        G.maxDegree = b ∧ #G.edgeFinset = b * Fintype.card V / 2) ∧
      (11 ≤ b ∧ Fintype.card V = 2 * b + 1 →
        G.maxDegree = b + 1 ∧ #G.edgeFinset = (b * Fintype.card V + 3) / 2) ∧
      (11 ≤ b ∧ Fintype.card V = 2 * b + 2 →
        G.maxDegree = b + 1 ∧ #G.edgeFinset = (b * Fintype.card V + 2 + b / 2) / 2) := by
  have hlt := clm_n_lt_two_mul_b_add_four hb hn hconn hG
  refine ⟨hlt, ?_, ?_, ?_⟩
  · intro hcase
    have h := clm_nneq hb hn hlt hcase hconn hG
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨hb11, hn1⟩
    exact clm_n_eq_two_b_add_one hb11 hn1 hconn hG
  · rintro ⟨hb11, hn2⟩
    exact clm_n_eq_two_b_add_two hb11 hn2 hconn hG

/-- In any `(doubleStar 3 b)`-free extremal graph (`3 < b`), at most one connected component has
more than `b + 4` vertices. -/
theorem clm_ni_le_b_add_four {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : ℕ} (hb : 3 < b) (hG : G.IsExtremal (doubleStar 3 b).Free)
    {c₁ c₂ : G.ConnectedComponent} (hne : c₁ ≠ c₂) :
    Nat.card c₁ ≤ b + 4 ∨ Nat.card c₂ ≤ b + 4 := by
  classical
  have : Fintype c₁ := Fintype.ofFinite _
  have : Fintype c₂ := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact clm_ni_le_b_add_four_of_bound hb (connOrderBound_all b hb (Fintype.card V)) le_rfl hG hne

/-! ### 5. Exact Turán Number of $S_{3,b}$ -/

private lemma max_cliques_connEdgeVal_eq {b q : ℕ} (hb : 3 < b) (hq1 : 1 ≤ q) (hq : q ≤ b + 3) :
    max ((b + 4).choose 2 + q.choose 2) (connEdgeVal b (b + 4 + q)) =
      if (24 ≤ b ∧ 4 ≤ q ∧ q ≤ b - 4) ∨
          (16 ≤ b ∧ b ≤ 23 ∧ 5 ≤ q ∧ q ≤ b - 4) ∨
          (14 ≤ b ∧ b ≤ 15 ∧ 6 ≤ q ∧ q ≤ b - 5) then
        b * (b + 4 + q) / 2
      else if 22 ≤ b ∧ q = b - 3 then
        (b * (2 * b + 1) + 3) / 2
      else if 34 ≤ b ∧ q = b - 2 then
        (b * (2 * b + 2) + 2 + b / 2) / 2
      else
        (b + 4).choose 2 + q.choose 2 := by
  have hch4 := two_mul_choose_two_eq (b + 4)
  have hchq := two_mul_choose_two_eq q
  rw [show b + 4 - 1 = b + 3 by omega] at hch4
  have h2C : 2 * ((b + 4).choose 2 + q.choose 2) = (b + 4) * (b + 3) + q * (q - 1) := by
    nlinarith only [hch4, hchq]
  have hq_sub1 : q - 1 + 1 = q := by omega
  by_cases h21 : 11 ≤ b ∧ q = b - 3
  · obtain ⟨hb11, hq_eq⟩ := h21
    have hbm : b + 4 + q = 2 * b + 1 := by omega
    have hcval : connEdgeVal b (b + 4 + q) = (b * (2 * b + 1) + 3) / 2 := by
      rw [hbm]; dsimp only [connEdgeVal]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hb11, rfl⟩ h]
    have hnot1 : ¬ ((24 ≤ b ∧ 4 ≤ q ∧ q ≤ b - 4) ∨
        (16 ≤ b ∧ b ≤ 23 ∧ 5 ≤ q ∧ q ≤ b - 4) ∨
        (14 ≤ b ∧ b ≤ 15 ∧ 6 ≤ q ∧ q ≤ b - 5)) := by omega
    rw [hcval, ite_eq_right_iff.mpr fun h ↦ absurd h hnot1]
    have h2C_val : 2 * ((b + 4).choose 2 + q.choose 2) = 2 * b * b + 24 := by
      have hqb : q + 3 = b := by omega
      nlinarith only [h2C, hq_sub1, hqb]
    have hmul1 : b * (2 * b + 1) = 2 * b * b + b := by ring
    split_ifs with h22 h34
    · exact max_eq_right (by omega)
    · omega
    · exact max_eq_left (by omega)
  · by_cases h22_case : 11 ≤ b ∧ q = b - 2
    · obtain ⟨hb11, hq_eq⟩ := h22_case
      have hbm : b + 4 + q = 2 * b + 2 := by omega
      have hcval : connEdgeVal b (b + 4 + q) = (b * (2 * b + 2) + 2 + b / 2) / 2 := by
        rw [hbm]; dsimp only [connEdgeVal]
        rw [ite_eq_right_iff.mpr fun h ↦ by omega,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hb11, rfl⟩ h]
      have hnot1 : ¬ ((24 ≤ b ∧ 4 ≤ q ∧ q ≤ b - 4) ∨
          (16 ≤ b ∧ b ≤ 23 ∧ 5 ≤ q ∧ q ≤ b - 4) ∨
          (14 ≤ b ∧ b ≤ 15 ∧ 6 ≤ q ∧ q ≤ b - 5)) := by omega
      have hnot2 : ¬ (22 ≤ b ∧ q = b - 3) := by omega
      rw [hcval, ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot2]
      have h2C_val : 2 * ((b + 4).choose 2 + q.choose 2) = 2 * b * b + 2 * b + 18 := by
        have hqb : q + 2 = b := by omega
        nlinarith only [h2C, hq_sub1, hqb]
      have hmul2 : b * (2 * b + 2) = 2 * b * b + 2 * b := by ring
      split_ifs with h34
      · exact max_eq_right (by omega)
      · exact max_eq_left (by omega)
    · have hcval : connEdgeVal b (b + 4 + q) = b * (b + 4 + q) / 2 := by
        dsimp only [connEdgeVal]; split_ifs with hc1 hc2
        · exact absurd ⟨hc1.1, by omega⟩ h21
        · exact absurd ⟨hc2.1, by omega⟩ h22_case
        · rfl
      have hnot2 : ¬ (22 ≤ b ∧ q = b - 3) := fun ⟨hb22, hq3⟩ ↦ h21 ⟨by omega, hq3⟩
      have hnot3 : ¬ (34 ≤ b ∧ q = b - 2) := fun ⟨hb34, hq2⟩ ↦ h22_case ⟨by omega, hq2⟩
      rw [hcval]
      split_ifs with hcond
      · refine max_eq_right ?_
        suffices 2 * ((b + 4).choose 2 + q.choose 2) ≤ b * (b + 4 + q) by omega
        rcases hcond with ⟨hb24, hq4, hqb4⟩ | ⟨hb16, _, hq5, hqb4⟩ | ⟨hb14, _, hq6, hqb5⟩
        · have hpos : 0 ≤ (q - 4) * (b - 3 - q) := Nat.zero_le _
          have hs1 : q - 4 + 4 = q := by omega
          have hs2 : b - 3 - q + (q + 3) = b := by omega
          nlinarith only [hb24, hpos, hs1, hs2, h2C, hq_sub1]
        · have hpos : 0 ≤ (q - 5) * (b - 4 - q) := Nat.zero_le _
          have hs1 : q - 5 + 5 = q := by omega
          have hs2 : b - 4 - q + (q + 4) = b := by omega
          nlinarith only [hb16, hpos, hs1, hs2, h2C, hq_sub1]
        · have hpos : 0 ≤ (q - 6) * (b - 5 - q) := Nat.zero_le _
          have hs1 : q - 6 + 6 = q := by omega
          have hs2 : b - 5 - q + (q + 5) = b := by omega
          nlinarith only [hb14, hpos, hs1, hs2, h2C, hq_sub1]
      · refine max_eq_left ?_
        suffices b * (b + 4 + q) < 2 * ((b + 4).choose 2 + q.choose 2) by omega
        by_cases hq3 : q ≤ 3
        · nlinarith only [hb, hq1, hq3, h2C, hq_sub1]
        by_cases hqb_high : b - 3 ≤ q
        · by_cases hqb1 : b + 1 ≤ q
          · nlinarith only [hb, hqb1, hq, h2C, hq_sub1]
          · have hcase_q : q = b - 3 ∨ q = b - 2 ∨ q = b - 1 ∨ q = b := by omega
            rcases hcase_q with hq_b3 | hq_b2 | hq_b1 | hq_b0
            · have hb10 : b ≤ 10 := by omega
              have hqb : q + 3 = b := by omega
              nlinarith only [hb, hb10, hqb, h2C, hq_sub1]
            · have hb10 : b ≤ 10 := by omega
              have hqb : q + 2 = b := by omega
              nlinarith only [hb, hb10, hqb, h2C, hq_sub1]
            · have hqb : q + 1 = b := by omega
              nlinarith only [hb, hqb, h2C, hq_sub1]
            · subst hq_b0; nlinarith only [hb, h2C, hq_sub1]
        · have hq_range : 4 ≤ q ∧ q ≤ b - 4 := by omega
          by_cases hb24 : 24 ≤ b
          · exact absurd (Or.inl ⟨hb24, hq_range.1, hq_range.2⟩) hcond
          by_cases hb16 : 16 ≤ b
          · have hq4 : q = 4 := by
              by_contra hne4
              exact hcond (Or.inr (Or.inl ⟨hb16, by omega, by omega, hq_range.2⟩))
            subst hq4; nlinarith only [hb, hb24, h2C, hq_sub1]
          by_cases hb14 : 14 ≤ b
          · have hq_edge : q = 4 ∨ q = 5 ∨ q = b - 4 := by
              by_contra hmid
              exact hcond (Or.inr (Or.inr ⟨hb14, by omega, by omega, by omega⟩))
            rcases hq_edge with rfl | rfl | hqb4
            · nlinarith only [hb, hb16, h2C, hq_sub1]
            · nlinarith only [hb, hb16, h2C, hq_sub1]
            · have hqb : q + 4 = b := by omega
              nlinarith only [hb, hb16, hqb, h2C, hq_sub1]
          · have hb13 : b ≤ 13 := by omega
            zify [hq1] at h2C ⊢
            have hsq : (0 : ℤ) ≤ (2 * (q : ℤ) - ((b : ℤ) + 1)) ^ 2 := sq_nonneg _
            nlinarith only [hb, hb13, h2C, hsq]

/-- Exact Turán number `extremalNumber n (doubleStar 3 b)` for `3 < b` and `b + 5 ≤ n`, written
via Euclidean division `n = p * (b + 4) + q` with `q ≤ b + 3`. -/
theorem thm_main {n b p q : ℕ} (hb : 3 < b) (hn : b + 5 ≤ n)
    (hpq : n = p * (b + 4) + q) (hq : q ≤ b + 3) :
    extremalNumber n (doubleStar 3 b) =
      if (24 ≤ b ∧ 4 ≤ q ∧ q ≤ b - 4) ∨
          (16 ≤ b ∧ b ≤ 23 ∧ 5 ≤ q ∧ q ≤ b - 4) ∨
          (14 ≤ b ∧ b ≤ 15 ∧ 6 ≤ q ∧ q ≤ b - 5) then
        (p - 1) * (b + 4).choose 2 + b * (b + 4 + q) / 2
      else if 22 ≤ b ∧ q = b - 3 then
        (p - 1) * (b + 4).choose 2 + (b * (2 * b + 1) + 3) / 2
      else if 34 ≤ b ∧ q = b - 2 then
        (p - 1) * (b + 4).choose 2 + (b * (2 * b + 2) + 2 + b / 2) / 2
      else
        p * (b + 4).choose 2 + q.choose 2 := by
  have hp1 : 1 ≤ p := by nlinarith only [hn, hpq, hq]
  have hex := extremalNumber_eq_of_connOrderBound hb (connOrderBound_all b hb n) hn le_rfl hpq hq
  rw [hex]
  by_cases hq0 : q = 0
  · subst hq0
    have h0 : Nat.choose 0 2 = 0 := rfl
    rw [h0]; split_ifs <;> omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq0]
    have hp_split : p * (b + 4).choose 2 + q.choose 2 =
        (p - 1) * (b + 4).choose 2 + ((b + 4).choose 2 + q.choose 2) := by
      have hp_sub : p - 1 + 1 = p := by omega
      nlinarith only [hp_sub]
    rw [hp_split, ← add_max, max_cliques_connEdgeVal_eq hb (by omega) hq]
    split_ifs <;> omega

/-! ### 6. Concluding Connected-Extremal Summary and Concrete Witnesses -/

/-- Every connected `(doubleStar 3 b)`-free extremal graph on `n ≥ b + 5` vertices (`3 < b`) has
maximum degree `b` or `b + 1`, and strictly exceeds `b * n / 2` edges whenever
`n ∈ {2 * b + 1, 2 * b + 2}`. -/
theorem rem_connected_a_three {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : ℕ} (hb : 3 < b) (hn : b + 5 ≤ Fintype.card V) (hconn : G.Connected)
    (hG : G.IsExtremal (doubleStar 3 b).Free) :
    (G.maxDegree = b ∨ G.maxDegree = b + 1) ∧
      ((Fintype.card V = 2 * b + 1 ∨ Fintype.card V = 2 * b + 2) →
        b * Fintype.card V / 2 < #G.edgeFinset) := by
  obtain ⟨_, h1, h2, h3⟩ := lem_connected hb hn hG hconn
  refine ⟨?_, ?_⟩
  · by_cases hb10 : b ≤ 10
    · exact Or.inl (h1 (Or.inl hb10)).1
    · by_cases hn1 : Fintype.card V = 2 * b + 1
      · exact Or.inr (h2 ⟨by omega, hn1⟩).1
      · by_cases hn2 : Fintype.card V = 2 * b + 2
        · exact Or.inr (h3 ⟨by omega, hn2⟩).1
        · exact Or.inl (h1 (Or.inr ⟨by omega, hn1, hn2⟩)).1
  · intro hn_eq
    by_cases hb11 : 11 ≤ b
    · rcases hn_eq with hn1 | hn2
      · have heq := (h2 ⟨hb11, hn1⟩).2; omega
      · have heq := (h3 ⟨hb11, hn2⟩).2; omega
    · have hex := card_edgeFinset_of_isExtremal_free hG
      have hch4 := two_mul_choose_two_eq (b + 4)
      rw [show b + 4 - 1 = b + 3 by omega] at hch4
      rcases hn_eq with hn1 | hn2
      · have hclq := cliquePlusClique_le_extremalNumber_doubleStar (n := Fintype.card V)
          (p := 1) (m := b + 4) (q := b - 3) (a := 3) (b := b) (by omega) (by omega) (by omega)
        have hchq := two_mul_choose_two_eq (b - 3)
        rw [show b - 3 - 1 = b - 4 by omega] at hchq
        have h2 : b * Fintype.card V + 2 ≤ 2 * ((b + 4).choose 2 + (b - 3).choose 2) := by
          zify [show 3 ≤ b by omega, show 4 ≤ b by omega] at hch4 hchq ⊢
          rw [hn1]; push_cast; nlinarith only [hb, hb11, hch4, hchq]
        omega
      · have hclq := cliquePlusClique_le_extremalNumber_doubleStar (n := Fintype.card V)
          (p := 1) (m := b + 4) (q := b - 2) (a := 3) (b := b) (by omega) (by omega) (by omega)
        have hchq := two_mul_choose_two_eq (b - 2)
        rw [show b - 2 - 1 = b - 3 by omega] at hchq
        have h2 : b * Fintype.card V + 2 ≤ 2 * ((b + 4).choose 2 + (b - 2).choose 2) := by
          zify [show 2 ≤ b by omega, show 3 ≤ b by omega] at hch4 hchq ⊢
          rw [hn2]; push_cast; nlinarith only [hb, hb11, hch4, hchq]
        omega

private lemma connected_hararyGraph {d m : ℕ} (hd : 2 ≤ d) (hdm : d + 1 ≤ m) :
    (hararyGraph d m).Connected := by
  have hm3 : 3 ≤ m := by omega
  let v₀ : Fin m := ⟨0, by omega⟩
  have : Nonempty (Fin m) := ⟨v₀⟩
  refine Connected.mk ?_
  have hstep : ∀ k : ℕ, (hk : k + 1 < m) →
      (hararyGraph d m).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := fun k hk ↦ by
    rw [hararyGraph_adj]
    left
    have hm1 : (k + m - (k + 1)) % m = m - 1 := by
      rw [show k + m - (k + 1) = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    have hm2 : (k + 1 + m - k) % m = 1 := by
      rw [show k + 1 + m - k = m + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hm1, hm2, min_eq_right (by omega)]
    exact ⟨le_rfl, by omega⟩
  have hreach : ∀ k : ℕ, (hk : k < m) → (hararyGraph d m).Reachable v₀ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Reachable.refl v₀
    | succ k ih => intro hk; exact (ih (by omega)).trans (hstep k hk).reachable
  exact fun u v ↦ (hreach u.1 u.2).symm.trans (hreach v.1 v.2)

/-- Concrete witness for the near-regular branch of `lem_connected` and the first branch of
`thm_main`: `hararyGraph 14 25` is connected and extremal `(doubleStar 3 14)`-free with maximum
degree `14` and `175` edges. -/
theorem lem_connected_branch1_witness :
    (hararyGraph 14 25).Connected ∧
      (hararyGraph 14 25).IsExtremal (doubleStar 3 14).Free ∧
      (hararyGraph 14 25).maxDegree = 14 ∧
      #(hararyGraph 14 25).edgeFinset = 175 := by
  have hconn : (hararyGraph 14 25).Connected := connected_hararyGraph (by decide) (by decide)
  have hnear := isNearlyRegular_hararyGraph (d := 14) (m := 25) (by decide)
  have hedges : #(hararyGraph 14 25).edgeFinset = 175 := hnear.card_edgeFinset
  have hex : extremalNumber (Fintype.card (Fin 25)) (doubleStar 3 14) = 175 := by
    rw [Fintype.card_fin, thm_main (n := 25) (b := 14) (p := 1) (q := 7)
      (by decide) (by decide) (by decide) (by decide)]
    decide
  have hG : (hararyGraph 14 25).IsExtremal (doubleStar 3 14).Free :=
    isExtremal_free_iff.mpr ⟨free_doubleStar_of_forall_degree_le hnear.degree_le,
      hedges.trans hex.symm⟩
  have hlem := (lem_connected (G := hararyGraph 14 25) (b := 14)
    (by decide) (by simp) hG hconn).2.1 (Or.inr ⟨by decide, by simp, by simp⟩)
  exact ⟨hconn, hG, hlem.1, hedges⟩

/-- Concrete witness for the `(2 * b + 1)`-vertex branch of `lem_connected` and the second branch
of `thm_main`: `graphH2 22` is connected and extremal `(doubleStar 3 22)`-free with maximum degree
`23` and `496` edges. -/
theorem lem_connected_branch2_witness :
    (graphH2 22).Connected ∧
      (graphH2 22).IsExtremal (doubleStar 3 22).Free ∧
      (graphH2 22).maxDegree = 23 ∧
      #(graphH2 22).edgeFinset = 496 := by
  have hb : 11 ≤ 22 := by decide
  have hconn := connected_graphH2 hb
  have hedges : #(graphH2 22).edgeFinset = 496 := card_edgeFinset_graphH2 hb
  have hverts := card_verts_graphH2 hb
  have hex : extremalNumber (Fintype.card ((Fin 3 ⊕ Fin (22 - 1)) ⊕ Fin (22 - 1)))
      (doubleStar 3 22) = 496 := by
    rw [hverts, thm_main (n := 2 * 22 + 1) (b := 22) (p := 1) (q := 19)
      (by decide) (by decide) (by decide) (by decide)]
    decide
  have hG : (graphH2 22).IsExtremal (doubleStar 3 22).Free :=
    isExtremal_free_iff.mpr ⟨free_doubleStar_graphH2 hb, hedges.trans hex.symm⟩
  exact ⟨hconn, hG, maxDegree_graphH2 hb, hedges⟩

/-- Concrete witness for the `(2 * b + 2)`-vertex branch of `lem_connected` and the third branch
of `thm_main`: `graphH3 34` is connected and extremal `(doubleStar 3 34)`-free with maximum degree
`35` and `1199` edges. -/
theorem lem_connected_branch3_witness :
    (graphH3 34).Connected ∧
      (graphH3 34).IsExtremal (doubleStar 3 34).Free ∧
      (graphH3 34).maxDegree = 35 ∧
      #(graphH3 34).edgeFinset = 1199 := by
  have hb : 11 ≤ 34 := by decide
  have hconn := connected_graphH3 hb
  have hedges : #(graphH3 34).edgeFinset = 1199 := card_edgeFinset_graphH3 hb
  have hverts := card_verts_graphH3 34
  have hex : extremalNumber (Fintype.card ((Fin (34 + 2 - 34 / 2) ⊕ Fin (34 / 2)) ⊕ Fin 34))
      (doubleStar 3 34) = 1199 := by
    rw [hverts, thm_main (n := 2 * 34 + 2) (b := 34) (p := 1) (q := 32)
      (by decide) (by decide) (by decide) (by decide)]
    decide
  have hG : (graphH3 34).IsExtremal (doubleStar 3 34).Free :=
    isExtremal_free_iff.mpr ⟨free_doubleStar_graphH3 hb, hedges.trans hex.symm⟩
  exact ⟨hconn, hG, maxDegree_graphH3 hb, hedges⟩

end Papers.arxiv_2604_15806
