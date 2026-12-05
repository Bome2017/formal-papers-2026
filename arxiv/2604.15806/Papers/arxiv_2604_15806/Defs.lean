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

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.ExtremalGraphTheory.PathStarMatching
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import PaperLib.Combinatorics.Ramsey.DoubleStar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions, Extremal Families, and Preliminary Lemmas for Double-Star Turán Numbers

This module formalizes the foundational graph-theoretic notation, extremal model families, and
preliminary lemmas from Ping Hu and Ting Lan, *On the Turán number of double stars*,
`arXiv:2604.15806`, under standard Lean axioms.

## Source correspondence (`main0417.tex`)

* Introduction (`main0417.tex:122–129, 175`):
  - Subset neighborhood degree $d_A(v) = |N_G(v) \cap A|$ (`degreeOn`) and cross-edge count
    $e(A, B)$ (`crossEdges`), together with induced handshaking and vertex-partition formulas.
  - Parity characterization of near $r$-regular graphs (`isNearlyRegular_iff_even_or_odd`).
  - Disjoint-clique and Harary-union candidate families $p K_m \cup K_q$ (`cliquePlusClique`,
    `card_verts_cliquePlusClique`) and $p K_m \cup \hat{G}$ (`cliquePlusHarary`,
    `card_verts_cliquePlusHarary`), closed-subset and component extremality, and
    clique-replacement edge bounds.
* Section 2, Preliminaries (`\label{lemmas}`, `main0417.tex:210–256`):
  - `\label{lem:K1b}` (`lem_K1b`) and `\label{eq:lowerbound}`
    (`eq_lowerbound_extremalNumber_doubleStar`): $\mathrm{ex}(n, K_{1,b}) = \lfloor (b-1)n/2
    \rfloor$ and $\mathrm{ex}(n, S_{a,b}) \ge \lfloor bn/2 \rfloor$.
  - `\label{lem:n1n2}` (`lem_n1n2_sum`, `lem_n1n2_split`, `lem_n1n2`): strict convexity of
    binomial edge counts.
  - `\label{lem:maxdegree}` (`lem_maxdegree_lower`, `lem_maxdegree_upper`, `lem_maxdegree`,
    `lem_maxdegree_component`, `maxDegree_le_of_connected_of_isExtremal_doubleStar`): maximum
    degree bounds $b \le \Delta(G) \le a + b$ and $K_{a+b+1}$ component rigidity at degree
    $a + b$.

## Formalization Notes

* In `\label{lem:n1n2}` (`main0417.tex:219–224`), the strict inequality
  $\binom{n_1}{2} + \binom{n_2}{2} < \min\left\{\binom{n_1+n_2}{2}, \binom{n-1}{2} +
  \binom{n_1+n_2-n+1}{2}\right\}$ requires $n_1, n_2 \ge 1$ (for $n_1 = 0, n_2 = 2, n = 5$ both
  $\binom{n_1}{2}+\binom{n_2}{2} = \binom{n_1+n_2}{2} = 1$; see `lem_n1n2_counterexample_zero`).
  (In $\mathbb{N}$ with truncated subtraction, the $n_1 + n_2 < n - 1$ branch follows from
  superadditivity and monotonicity without an extra bound.)
* In `\label{lem:maxdegree}` part (i), the lower bound $\Delta(G) \ge b$ requires $n \ge b + 1$
  (for $n \le b$, $K_n$ is $S_{a,b}$-free and extremal with $\Delta(K_n) = n - 1 < b$; see
  `lem_maxdegree_lower_counterexample` on $K_3$ for $S_{1,3}$).
* In `\label{lem:maxdegree}` part (ii), the $K_{a+b+1}$ component conclusion at $d_G(u) = a + b$
  requires $a \ge 1$ (for $a = 0, b = 2, n = 4$, $C_4$ is connected and extremal $S_{0,2}$-free
  with every vertex of degree $a + b = 2$, yet $C_4 \not\cong K_3$; see
  `lem_maxdegree_part_ii_counterexample_a_zero`).
-/

public section

namespace Papers.arxiv_2604_15806

open SimpleGraph Finset

/-! ### 1. Subset-Degree and Edge-Partition API -/

section SubsetDegree

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of neighbors of `v` in `G` that belong to a vertex subset `A`. -/
def degreeOn (A : Finset V) (v : V) : ℕ := (G.neighborFinset v ∩ A).card

/-- Unapplied definitional equality for `degreeOn`. -/
theorem degreeOn_def (A : Finset V) : degreeOn G A = fun v ↦ (G.neighborFinset v ∩ A).card := by
  rfl

/-- Evaluation of `degreeOn` as the cardinality of `G.neighborFinset v ∩ A`. -/
@[simp]
theorem degreeOn_apply (A : Finset V) (v : V) :
    degreeOn G A v = (G.neighborFinset v ∩ A).card := by rfl

/-- Reformulation of `degreeOn` as filtering `A` by adjacency to `v`. -/
theorem degreeOn_eq_card_filter (A : Finset V) (v : V) :
    degreeOn G A v = (A.filter (G.Adj v)).card := by
  rw [degreeOn_apply]; congr 1; ext w; simp [G.mem_neighborFinset v w, and_comm]

/-- Subset degree is bounded above by full vertex degree. -/
theorem degreeOn_le_degree (A : Finset V) (v : V) : degreeOn G A v ≤ G.degree v := by
  rw [degreeOn_apply, ← G.card_neighborFinset_eq_degree]; exact card_le_card inter_subset_left

/-- Subset degree in `A` is bounded above by `A.card`. -/
theorem degreeOn_le_card (A : Finset V) (v : V) : degreeOn G A v ≤ A.card := by
  rw [degreeOn_apply]; exact card_le_card inter_subset_right

/-- For `v ∈ A`, looplessness implies `degreeOn G A v ≤ A.card - 1`. -/
theorem degreeOn_not_mem_le {A : Finset V} {v : V} (hv : v ∈ A) :
    degreeOn G A v ≤ A.card - 1 := by
  rw [degreeOn_apply, ← card_erase_of_mem hv]
  refine card_le_card fun w hw ↦ ?_
  rw [mem_inter, G.mem_neighborFinset v w] at hw
  exact mem_erase.mpr ⟨(G.ne_of_adj hw.1).symm, hw.2⟩

/-- Subset degree is additive across disjoint vertex subsets. -/
theorem degreeOn_union_disjoint {A B : Finset V} (hAB : Disjoint A B) (v : V) :
    degreeOn G (A ∪ B) v = degreeOn G A v + degreeOn G B v := by
  rw [degreeOn_apply, degreeOn_apply, degreeOn_apply, inter_union_distrib_left,
    card_union_of_disjoint (hAB.mono inter_subset_right inter_subset_right)]

/-- For `A ⊆ B`, degrees into `A` and `B \ A` sum to the degree into `B`. -/
theorem degreeOn_add_degreeOn_sdiff_of_subset {A B : Finset V} (hAB : A ⊆ B) (v : V) :
    degreeOn G A v + degreeOn G (B \ A) v = degreeOn G B v := by
  rw [← degreeOn_union_disjoint G disjoint_sdiff_self_right, union_sdiff_of_subset hAB]

/-- Subset degree on `Finset.univ` equals `G.degree v`. -/
theorem degreeOn_univ (v : V) : degreeOn G Finset.univ v = G.degree v := by simp

/-- Degrees into `A` and `Finset.univ \ A` sum to `G.degree v`. -/
theorem degreeOn_add_degreeOn_sdiff (A : Finset V) (v : V) :
    degreeOn G A v + degreeOn G (Finset.univ \ A) v = G.degree v := by
  rw [degreeOn_add_degreeOn_sdiff_of_subset G (subset_univ A), degreeOn_univ]

/-- Handshaking identity on an induced subgraph `G[A]`. -/
theorem two_mul_card_edgeFinset_induce_eq_sum_degreeOn (A : Finset V) :
    2 * #(G.induce (A : Set V)).edgeFinset = ∑ v ∈ A, degreeOn G A v := by
  rw [← (G.induce (A : Set V)).sum_degrees_eq_twice_card_edges]
  have hdeg : ∀ x : (A : Set V), (G.induce (A : Set V)).degree x = degreeOn G A x.1 := fun x ↦ by
    rw [← (G.induce (A : Set V)).card_neighborFinset_eq_degree, degreeOn_apply]
    have himg : ((G.induce (A : Set V)).neighborFinset x).map (Function.Embedding.subtype _) =
        G.neighborFinset x.1 ∩ A := by
      ext w; simp only [mem_map, Function.Embedding.subtype_apply, Subtype.exists,
        mem_neighborFinset, induce_adj, mem_inter, mem_coe]
      exact ⟨fun ⟨y, hy, hadj, hwy⟩ ↦ ⟨hwy ▸ hadj, hwy ▸ hy⟩, fun ⟨hadj, hw⟩ ↦ ⟨w, hw, hadj, rfl⟩⟩
    rw [← himg, card_map]
  exact (sum_congr rfl fun x _ ↦ hdeg x).trans (sum_coe_sort A (degreeOn G A))

/-- The number of oriented edges (or cross edges when disjoint) from `A` to `B` in `G`. -/
def crossEdges (A B : Finset V) : ℕ := ∑ u ∈ A, degreeOn G B u

/-- Unapplied definitional equality for `crossEdges`. -/
theorem crossEdges_def : crossEdges G = fun A B ↦ ∑ u ∈ A, degreeOn G B u := by rfl

/-- Evaluation of `crossEdges` as the sum of `degreeOn G B u` over `u ∈ A`. -/
@[simp]
theorem crossEdges_apply (A B : Finset V) : crossEdges G A B = ∑ u ∈ A, degreeOn G B u := by rfl

/-- Symmetry of `crossEdges`: `crossEdges G A B = crossEdges G B A`. -/
theorem crossEdges_comm (A B : Finset V) : crossEdges G A B = crossEdges G B A := by
  simp only [crossEdges_apply, degreeOn_eq_card_filter, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by simp [G.adj_comm]

/-- Edge partition of an induced subgraph `G[V₂]` along a subset `S ⊆ V₂`. -/
theorem card_edgeFinset_sdiff_partition {S V₂ : Finset V} (hS : S ⊆ V₂) :
    #(G.induce (V₂ : Set V)).edgeFinset =
      #(G.induce (S : Set V)).edgeFinset + crossEdges G S (V₂ \ S) +
        #(G.induce ((V₂ \ S : Finset V) : Set V)).edgeFinset := by
  have hV₂ := two_mul_card_edgeFinset_induce_eq_sum_degreeOn G V₂
  have hS_eq := two_mul_card_edgeFinset_induce_eq_sum_degreeOn G S
  have hR_eq := two_mul_card_edgeFinset_induce_eq_sum_degreeOn G (V₂ \ S)
  have hcomm := crossEdges_comm G (V₂ \ S) S
  have hunion : ∑ v ∈ V₂, degreeOn G V₂ v =
      (∑ v ∈ S, degreeOn G V₂ v) + ∑ v ∈ V₂ \ S, degreeOn G V₂ v := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hS]
  have h1 : ∑ v ∈ S, degreeOn G V₂ v =
      (∑ v ∈ S, degreeOn G S v) + crossEdges G S (V₂ \ S) := by
    rw [crossEdges_apply, ← sum_add_distrib]
    exact sum_congr rfl fun v _ ↦ (degreeOn_add_degreeOn_sdiff_of_subset G hS v).symm
  have h2 : ∑ v ∈ V₂ \ S, degreeOn G V₂ v =
      crossEdges G (V₂ \ S) S + ∑ v ∈ V₂ \ S, degreeOn G (V₂ \ S) v := by
    rw [crossEdges_apply, ← sum_add_distrib]
    exact sum_congr rfl fun v _ ↦ (degreeOn_add_degreeOn_sdiff_of_subset G hS v).symm
  omega

/-- Edge partition of `G` across a vertex subset `V₁` and its complement `Finset.univ \ V₁`. -/
theorem card_edgeFinset_eq_partition (V₁ : Finset V) :
    #G.edgeFinset =
      #(G.induce (V₁ : Set V)).edgeFinset + crossEdges G V₁ (Finset.univ \ V₁) +
        #(G.induce ((Finset.univ \ V₁ : Finset V) : Set V)).edgeFinset := by
  have huniv : #G.edgeFinset = #(G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset := by
    have h1 := G.sum_degrees_eq_twice_card_edges
    have h2 := two_mul_card_edgeFinset_induce_eq_sum_degreeOn G Finset.univ
    have h3 : ∑ v ∈ (Finset.univ : Finset V), degreeOn G Finset.univ v = ∑ v : V, G.degree v :=
      sum_congr rfl fun v _ ↦ degreeOn_univ G v
    omega
  exact huniv.trans (card_edgeFinset_sdiff_partition G (subset_univ V₁))

/-- Internal plus crossing edges incident to `U` do not exceed `∑ v ∈ U, G.degree v`. -/
theorem card_induce_add_crossEdges_le_sum_degree (U : Finset V) :
    #(G.induce (U : Set V)).edgeFinset + crossEdges G U (Finset.univ \ U) ≤
      ∑ v ∈ U, G.degree v := by
  have h1 := two_mul_card_edgeFinset_induce_eq_sum_degreeOn G U
  have h2 : (∑ v ∈ U, degreeOn G U v) + crossEdges G U (Finset.univ \ U) =
      ∑ v ∈ U, G.degree v := by
    rw [crossEdges_apply, ← sum_add_distrib]
    exact sum_congr rfl fun v _ ↦ degreeOn_add_degreeOn_sdiff G U v
  omega

end SubsetDegree

/-! ### 2. Near-Regular Parity Characterization and Extremal Families -/

/-- Parity characterization of near `r`-regularity: `G` is nearly `r`-regular iff it is
`r`-regular when `r * Fintype.card V` is even, and otherwise has all degrees in `{r, r - 1}`
with a unique vertex of degree `r - 1`. -/
theorem isNearlyRegular_iff_even_or_odd {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} :
    G.IsNearlyRegular r ↔
      if Even (r * Fintype.card V) then G.IsRegularOfDegree r
      else (∀ v, G.degree v = r ∨ G.degree v + 1 = r) ∧
        (Finset.univ.filter fun v ↦ G.degree v + 1 = r).card = 1 := by
  have hdeficit : ∀ (hdeg : ∀ v, G.degree v = r ∨ G.degree v + 1 = r),
      (∑ v : V, G.degree v) + (Finset.univ.filter fun v ↦ G.degree v ≠ r).card =
        r * Fintype.card V := fun hdeg ↦ by
    rw [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
    calc ∑ v : V, (G.degree v + if G.degree v ≠ r then 1 else 0)
        = ∑ _v : V, r := sum_congr rfl fun v _ ↦ by
            rcases hdeg v with h | h <;> split_ifs <;> omega
      _ = r * Fintype.card V := by simp [mul_comm]
  have hfilter_eq : ∀ (hdeg : ∀ v, G.degree v = r ∨ G.degree v + 1 = r),
      (Finset.univ.filter fun v ↦ G.degree v + 1 = r) =
        Finset.univ.filter fun v ↦ G.degree v ≠ r := fun hdeg ↦ by
    ext v; simp only [mem_filter, mem_univ, true_and]; have := hdeg v; omega
  split_ifs with heven
  · refine ⟨fun h v ↦ ?_, IsRegularOfDegree.isNearlyRegular⟩
    rw [isNearlyRegular_def] at h
    have hsum := hdeficit h.1; have hhand := G.sum_degrees_eq_twice_card_edges
    rcases heven with ⟨k, hk⟩
    have hzero : (Finset.univ.filter fun w ↦ G.degree w ≠ r).card = 0 := by have := h.2; omega
    rw [card_eq_zero, filter_eq_empty_iff] at hzero
    exact not_not.mp (hzero (mem_univ v))
  · rw [isNearlyRegular_def]
    refine ⟨fun ⟨hdeg, hle⟩ ↦ ⟨hdeg, ?_⟩, fun ⟨hdeg, hcard⟩ ↦ ⟨hdeg, ?_⟩⟩
    · rw [hfilter_eq hdeg]
      have hsum := hdeficit hdeg; have hhand := G.sum_degrees_eq_twice_card_edges
      have hnot : (r * Fintype.card V) % 2 = 1 := by rw [Nat.even_iff] at heven; omega
      omega
    · rw [← hfilter_eq hdeg, hcard]

/-- Any finite graph of maximum degree at most `b` is `(doubleStar a b)`-free. -/
theorem free_doubleStar_of_forall_degree_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (hdeg : ∀ v, G.degree v ≤ b) :
    (doubleStar a b).Free G := by
  classical
  rw [SimpleGraph.Free, doubleStar_isContained_iff_exists_adj_degree_card_union]
  rintro ⟨_, v, _, _, hdv, _⟩; have := hdeg v; omega

private lemma free_doubleStar_of_card_le {V : Type*} [Fintype V] (G : SimpleGraph V) {a b : ℕ}
    (hcard : Fintype.card V ≤ a + b + 1) : (doubleStar a b).Free G := by
  rintro ⟨f⟩
  have hle := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at hle; omega

/-- Every double star `doubleStar a b` is connected. -/
theorem connected_doubleStar (a b : ℕ) : (doubleStar a b).Connected :=
  (isTree_doubleStar a b).connected

private lemma isContained_sum_iff_of_connected {W V₁ V₂ : Type*} {H : SimpleGraph W}
    (hH : H.Connected) {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    H ⊑ G₁ ⊕g G₂ ↔ H ⊑ G₁ ∨ H ⊑ G₂ := by
  refine ⟨fun ⟨f⟩ ↦ ?_, ?_⟩
  · obtain ⟨x₀⟩ := hH.nonempty
    have hwalk : ∀ {x y : W}, H.Walk x y → (f x).isLeft = (f y).isLeft := fun p ↦ by
      induction p with
      | nil => rfl
      | @cons u v _ huv _ ih =>
        have hadj : (G₁ ⊕g G₂).Adj (f u) (f v) := f.toHom.map_rel huv
        cases hfu : f u <;> cases hfv : f v <;> rw [hfu, hfv] at hadj <;>
          simp at hadj <;> rw [hfv] at ih <;> exact ih
    have hsame : ∀ x : W, (f x).isLeft = (f x₀).isLeft := fun x ↦
      hwalk (hH.preconnected x x₀).some
    cases hfx₀ : f x₀ with
    | inl _ =>
      left
      have hex : ∀ x : W, ∃ v : V₁, f x = .inl v := fun x ↦ by
        have hx := hsame x; rw [hfx₀] at hx
        cases hfx : f x with
        | inl v => exact ⟨v, rfl⟩
        | inr _ => rw [hfx] at hx; simp at hx
      choose g hg using hex
      refine ⟨⟨⟨g, fun {x y} hxy ↦ ?_⟩, fun x y hgy ↦ ?_⟩⟩
      · have hadj : (G₁ ⊕g G₂).Adj (f x) (f y) := f.toHom.map_rel hxy
        rw [hg x, hg y] at hadj; exact sum_adj_inl.mp hadj
      · apply f.injective; change f x = f y; dsimp at hgy; rw [hg x, hg y, hgy]
    | inr _ =>
      right
      have hex : ∀ x : W, ∃ w : V₂, f x = .inr w := fun x ↦ by
        have hx := hsame x; rw [hfx₀] at hx
        cases hfx : f x with
        | inl _ => rw [hfx] at hx; simp at hx
        | inr w => exact ⟨w, rfl⟩
      choose g hg using hex
      refine ⟨⟨⟨g, fun {x y} hxy ↦ ?_⟩, fun x y hgy ↦ ?_⟩⟩
      · have hadj : (G₁ ⊕g G₂).Adj (f x) (f y) := f.toHom.map_rel hxy
        rw [hg x, hg y] at hadj; exact sum_adj_inr.mp hadj
      · apply f.injective; change f x = f y; dsimp at hgy; rw [hg x, hg y, hgy]
  · rintro (h | h)
    · obtain ⟨f⟩ := h
      exact ⟨({ toHom := ⟨Sum.inl, fun hab ↦ sum_adj_inl.mpr hab⟩
                injective' := Sum.inl_injective } : Copy G₁ (G₁ ⊕g G₂)).comp f⟩
    · obtain ⟨f⟩ := h
      exact ⟨({ toHom := ⟨Sum.inr, fun hab ↦ sum_adj_inr.mpr hab⟩
                injective' := Sum.inr_injective } : Copy G₂ (G₁ ⊕g G₂)).comp f⟩

/-- A disjoint sum `G₁ ⊕g G₂` is `(doubleStar a b)`-free iff both summands are. -/
theorem free_doubleStar_sum_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {a b : ℕ} :
    (doubleStar a b).Free (G₁ ⊕g G₂) ↔ (doubleStar a b).Free G₁ ∧ (doubleStar a b).Free G₂ := by
  simp only [SimpleGraph.Free,
    isContained_sum_iff_of_connected (connected_doubleStar a b), not_or]

/-- A disjoint union of cliques `cliqueUnion ns` with `ns i ≤ a + b + 1` is
`(doubleStar a b)`-free. -/
theorem free_doubleStar_cliqueUnion {ι : Type*} {ns : ι → ℕ} {a b : ℕ}
    (hns : ∀ i, ns i ≤ a + b + 1) : (doubleStar a b).Free (cliqueUnion ns) := by
  rintro ⟨f⟩
  let i₀ : ι := (f (.inl none)).1
  have hwalk : ∀ {x y : Option (Fin a) ⊕ Option (Fin b)},
      (doubleStar a b).Walk x y → (f x).1 = (f y).1 := fun p ↦ by
    induction p with
    | nil => rfl
    | @cons _ _ _ huv _ ih => exact ((cliqueUnion_adj.mp (f.toHom.map_rel huv)).2).trans ih
  have hsame : ∀ x, (f x).1 = i₀ := fun x ↦
    hwalk ((connected_doubleStar a b).preconnected x (.inl none)).some
  have hex : ∀ x, ∃ v : Fin (ns i₀), f x = ⟨i₀, v⟩ := fun x ↦ by
    rcases hfx : f x with ⟨i, v⟩
    have hi : i = i₀ := by simpa [hfx] using hsame x
    subst hi; exact ⟨v, rfl⟩
  choose g hg using hex
  have hginj : Function.Injective g := fun x y hxy ↦ by
    apply f.injective; change f x = f y; rw [hg x, hg y, hxy]
  have hcard := Fintype.card_le_of_injective g hginj
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at hcard
  have := hns i₀; omega

/-- Disjoint union of `p` cliques of order `m` and one clique of order `q` ($p K_m \cup K_q$). -/
def cliquePlusClique (p m q : ℕ) : SimpleGraph ((Σ _ : Fin p, Fin m) ⊕ Fin q) :=
  cliqueUnion (fun _ : Fin p ↦ m) ⊕g (⊤ : SimpleGraph (Fin q))

/-- Definitional unfolding of `cliquePlusClique`. -/
theorem cliquePlusClique_def (p m q : ℕ) :
    cliquePlusClique p m q = cliqueUnion (fun _ : Fin p ↦ m) ⊕g (⊤ : SimpleGraph (Fin q)) := by
  rfl

/-- Decidable adjacency for `cliquePlusClique p m q`. -/
instance instDecidableRelCliquePlusCliqueAdj (p m q : ℕ) :
    DecidableRel (cliquePlusClique p m q).Adj := by
  rw [cliquePlusClique_def]; exact TauCeti.instDecidableRelSumAdj _ _

/-- Left-summand adjacency in `cliquePlusClique p m q`. -/
@[simp]
theorem cliquePlusClique_adj_inl {p m q : ℕ} {u v : Σ _ : Fin p, Fin m} :
    (cliquePlusClique p m q).Adj (.inl u) (.inl v) ↔ u ≠ v ∧ u.1 = v.1 := by
  simp [cliquePlusClique_def]

/-- Right-summand adjacency in `cliquePlusClique p m q`. -/
@[simp]
theorem cliquePlusClique_adj_inr {p m q : ℕ} {u v : Fin q} :
    (cliquePlusClique p m q).Adj (.inr u) (.inr v) ↔ u ≠ v := by simp [cliquePlusClique_def]

/-- Absence of cross edges from left to right in `cliquePlusClique p m q`. -/
@[simp]
theorem not_cliquePlusClique_adj_inl_inr (p m q : ℕ) (u : Σ _ : Fin p, Fin m) (v : Fin q) :
    ¬ (cliquePlusClique p m q).Adj (.inl u) (.inr v) := by simp [cliquePlusClique_def]

/-- Absence of cross edges from right to left in `cliquePlusClique p m q`. -/
@[simp]
theorem not_cliquePlusClique_adj_inr_inl (p m q : ℕ) (v : Fin q) (u : Σ _ : Fin p, Fin m) :
    ¬ (cliquePlusClique p m q).Adj (.inr v) (.inl u) := by simp [cliquePlusClique_def]

/-- Vertex count of `cliquePlusClique p m q` (and `cliquePlusHarary p m d q`). -/
theorem card_verts_cliquePlusClique (p m q : ℕ) :
    Fintype.card ((Σ _ : Fin p, Fin m) ⊕ Fin q) = p * m + q := by simp

/-- Edge count of `cliquePlusClique p m q`. -/
@[simp]
theorem card_edgeFinset_cliquePlusClique (p m q : ℕ) :
    #(cliquePlusClique p m q).edgeFinset = p * m.choose 2 + q.choose 2 := by
  have h : #(cliquePlusClique p m q).edgeFinset =
      #(cliqueUnion (fun _ : Fin p ↦ m) ⊕g (⊤ : SimpleGraph (Fin q))).edgeFinset := rfl
  rw [h, card_edgeFinset_sum, card_edgeFinset_cliqueUnion, card_edgeFinset_top_eq_card_choose_two]
  simp

/-- `cliquePlusClique p m q` is `(doubleStar a b)`-free when `m, q ≤ a + b + 1`. -/
theorem free_doubleStar_cliquePlusClique {p m q a b : ℕ} (hm : m ≤ a + b + 1)
    (hq : q ≤ a + b + 1) : (doubleStar a b).Free (cliquePlusClique p m q) := by
  rw [cliquePlusClique_def, free_doubleStar_sum_iff]
  exact ⟨free_doubleStar_cliqueUnion fun _ ↦ hm,
    free_doubleStar_of_card_le _ (by simpa using hq)⟩

/-- Lower bound on `extremalNumber n (doubleStar a b)` from `cliquePlusClique p m q`. -/
theorem cliquePlusClique_le_extremalNumber_doubleStar {n p m q a b : ℕ}
    (hm : m ≤ a + b + 1) (hq : q ≤ a + b + 1) (hn : n = p * m + q) :
    p * m.choose 2 + q.choose 2 ≤ extremalNumber n (doubleStar a b) := by
  subst hn; rw [← card_verts_cliquePlusClique p m q, ← card_edgeFinset_cliquePlusClique]
  exact card_edgeFinset_le_extremalNumber (free_doubleStar_cliquePlusClique hm hq)

/-- Disjoint union of `p` cliques of order `m` and `hararyGraph d r` ($p K_m \cup \hat{G}$). -/
def cliquePlusHarary (p m d r : ℕ) : SimpleGraph ((Σ _ : Fin p, Fin m) ⊕ Fin r) :=
  cliqueUnion (fun _ : Fin p ↦ m) ⊕g hararyGraph d r

/-- Definitional unfolding of `cliquePlusHarary`. -/
theorem cliquePlusHarary_def (p m d r : ℕ) :
    cliquePlusHarary p m d r = cliqueUnion (fun _ : Fin p ↦ m) ⊕g hararyGraph d r := by rfl

/-- Decidable adjacency for `cliquePlusHarary p m d r`. -/
instance instDecidableRelCliquePlusHararyAdj (p m d r : ℕ) :
    DecidableRel (cliquePlusHarary p m d r).Adj := by
  rw [cliquePlusHarary_def]; exact TauCeti.instDecidableRelSumAdj _ _

/-- Left-summand adjacency in `cliquePlusHarary p m d r`. -/
@[simp]
theorem cliquePlusHarary_adj_inl {p m d r : ℕ} {u v : Σ _ : Fin p, Fin m} :
    (cliquePlusHarary p m d r).Adj (.inl u) (.inl v) ↔ u ≠ v ∧ u.1 = v.1 := by
  simp [cliquePlusHarary_def]

/-- Right-summand adjacency in `cliquePlusHarary p m d r`. -/
@[simp]
theorem cliquePlusHarary_adj_inr {p m d r : ℕ} {u v : Fin r} :
    (cliquePlusHarary p m d r).Adj (.inr u) (.inr v) ↔ (hararyGraph d r).Adj u v := by
  simp [cliquePlusHarary_def]

/-- Absence of cross edges from left to right in `cliquePlusHarary p m d r`. -/
@[simp]
theorem not_cliquePlusHarary_adj_inl_inr (p m d r : ℕ) (u : Σ _ : Fin p, Fin m) (v : Fin r) :
    ¬ (cliquePlusHarary p m d r).Adj (.inl u) (.inr v) := by simp [cliquePlusHarary_def]

/-- Absence of cross edges from right to left in `cliquePlusHarary p m d r`. -/
@[simp]
theorem not_cliquePlusHarary_adj_inr_inl (p m d r : ℕ) (v : Fin r) (u : Σ _ : Fin p, Fin m) :
    ¬ (cliquePlusHarary p m d r).Adj (.inr v) (.inl u) := by simp [cliquePlusHarary_def]

/-- Vertex count of `cliquePlusHarary p m d r`. -/
theorem card_verts_cliquePlusHarary (p m r : ℕ) :
    Fintype.card ((Σ _ : Fin p, Fin m) ⊕ Fin r) = p * m + r := by simp

/-- Edge count of `cliquePlusHarary p m d r` when `d + 1 ≤ r`. -/
theorem card_edgeFinset_cliquePlusHarary {p m d r : ℕ} (hdr : d + 1 ≤ r) :
    #(cliquePlusHarary p m d r).edgeFinset = p * m.choose 2 + d * r / 2 := by
  have h : #(cliquePlusHarary p m d r).edgeFinset =
      #(cliqueUnion (fun _ : Fin p ↦ m) ⊕g hararyGraph d r).edgeFinset := rfl
  rw [h, card_edgeFinset_sum, card_edgeFinset_cliqueUnion,
    (isNearlyRegular_hararyGraph hdr).card_edgeFinset]
  simp

/-- `cliquePlusHarary p m d r` is `(doubleStar a b)`-free when `m ≤ a + b + 1`, `d ≤ b`, and
`d + 1 ≤ r`. -/
theorem free_doubleStar_cliquePlusHarary {p m d r a b : ℕ} (hm : m ≤ a + b + 1) (hd : d ≤ b)
    (hdr : d + 1 ≤ r) : (doubleStar a b).Free (cliquePlusHarary p m d r) := by
  rw [cliquePlusHarary_def, free_doubleStar_sum_iff]
  refine ⟨free_doubleStar_cliqueUnion fun _ ↦ hm, free_doubleStar_of_forall_degree_le fun v ↦ ?_⟩
  exact ((isNearlyRegular_hararyGraph hdr).degree_le v).trans hd

/-- Lower bound on `extremalNumber n (doubleStar a b)` from `cliquePlusHarary p m d r`. -/
theorem cliquePlusHarary_le_extremalNumber_doubleStar {n p m d r a b : ℕ}
    (hm : m ≤ a + b + 1) (hd : d ≤ b) (hdr : d + 1 ≤ r) (hn : n = p * m + r) :
    p * m.choose 2 + d * r / 2 ≤ extremalNumber n (doubleStar a b) := by
  subst hn; rw [← card_verts_cliquePlusClique p m r, ← card_edgeFinset_cliquePlusHarary hdr]
  exact card_edgeFinset_le_extremalNumber (free_doubleStar_cliquePlusHarary hm hd hdr)

private lemma card_edgeFinset_congr_inst {W : Type*} (H : SimpleGraph W)
    (f₁ f₂ : Fintype H.edgeSet) :
    (@SimpleGraph.edgeFinset W H f₁).card = (@SimpleGraph.edgeFinset W H f₂).card := by
  cases Subsingleton.elim f₁ f₂; rfl

private def finsetComplEquiv {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V) :
    (U : Set V) ⊕ ((Finset.univ \ U : Finset V) : Set V) ≃ V where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun v := if hv : v ∈ U then .inl ⟨v, hv⟩ else .inr ⟨v, mem_sdiff.mpr ⟨mem_univ v, hv⟩⟩
  left_inv := by
    rintro (⟨v, hv⟩ | ⟨v, hv⟩)
    · simp [mem_coe.mp hv]
    · simp [(mem_sdiff.mp (mem_coe.mp hv)).2]
  right_inv v := by by_cases hv : v ∈ U <;> simp [hv]

private lemma isExtremal_induce_set_of_closed {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ}
    (hG : G.IsExtremal (doubleStar a b).Free) (s : Set V) [Fintype s]
    (hclosed : ∀ u ∈ s, ∀ v ∉ s, ¬ G.Adj u v) :
    (G.induce s).IsExtremal (doubleStar a b).Free := by
  refine ⟨fun h ↦ hG.1 (h.trans ⟨Copy.induce G s⟩), fun H _ hH ↦ ?_⟩
  classical
  let e : s ⊕ (sᶜ : Set V) ≃ V := Equiv.Set.sumCompl s
  let K₀ : SimpleGraph (s ⊕ (sᶜ : Set V)) := H ⊕g G.induce sᶜ
  let isoK : K₀ ≃g K₀.map e.toEmbedding := Iso.map e K₀
  have hK_free : (doubleStar a b).Free (K₀.map e.toEmbedding) :=
    (free_congr .refl isoK).mp
      (free_doubleStar_sum_iff.mpr ⟨hH, fun h ↦ hG.1 (h.trans ⟨Copy.induce G sᶜ⟩)⟩)
  have hK_le := hG.2 hK_free
  have hK_edges : #(K₀.map e.toEmbedding).edgeFinset =
      #H.edgeFinset + #(G.induce sᶜ).edgeFinset := by
    rw [← isoK.card_edgeFinset_eq]; convert card_edgeFinset_sum (G := H) (H := G.induce sᶜ)
  let isoG : (G.induce s ⊕g G.induce sᶜ) ≃g G :=
    { toEquiv := e
      map_rel_iff' := fun {x y} ↦ by
        rcases x with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases y with ⟨v, hv⟩ | ⟨v, hv⟩
        · simp [e]
        · simp [e, hclosed u hu v hv]
        · dsimp only [e, Equiv.Set.sumCompl_apply_inr, Equiv.Set.sumCompl_apply_inl]
          exact ⟨fun h ↦ absurd h.symm (hclosed v hv u hu), fun h ↦ by simp at h⟩
        · simp [e] }
  have hG_edges : #G.edgeFinset = #(G.induce s).edgeFinset + #(G.induce sᶜ).edgeFinset := by
    rw [← isoG.card_edgeFinset_eq]
    convert card_edgeFinset_sum (G := G.induce s) (H := G.induce sᶜ)
  omega

/-- An edge-closed induced subgraph of a `(doubleStar a b)`-free extremal graph is extremal. -/
theorem isExtremal_induce_of_closed {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ}
    (hG : G.IsExtremal (doubleStar a b).Free) (D : Finset V)
    (hclosed : ∀ u ∈ D, ∀ v ∉ D, ¬ G.Adj u v) :
    (G.induce (D : Set V)).IsExtremal (doubleStar a b).Free :=
  isExtremal_induce_set_of_closed hG (D : Set V) fun u hu v hv ↦
    hclosed u (mem_coe.mp hu) v (mem_coe.not.mp hv)

/-- Every connected component of a `(doubleStar a b)`-free extremal graph is extremal. -/
theorem isExtremal_toSimpleGraph_connectedComponent {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ}
    (hG : G.IsExtremal (doubleStar a b).Free) (c : G.ConnectedComponent) :
    (let _ : Fintype c := Fintype.ofFinite c
     let _ : DecidableRel c.toSimpleGraph.Adj :=
       fun u v ↦ inferInstanceAs (Decidable (G.Adj u.1 v.1))
     c.toSimpleGraph.IsExtremal (doubleStar a b).Free) := by
  classical
  have hext := isExtremal_induce_set_of_closed hG c.supp fun _ hu _ hv hadj ↦
    hv ((c.mem_supp_congr_adj hadj).mp hu)
  refine ⟨hext.1, fun H hdecH hH ↦ ?_⟩
  convert @hext.2 H hdecH hH
  rfl

/-- Surgical clique-replacement bound: for `U` of size at most `a + b + 1` in a
`(doubleStar a b)`-free extremal graph `G`, replacing `U` by `K_{|U|}` yields
`U.card.choose 2 + #(G.induce (Finset.univ \ U)).edgeFinset ≤ #G.edgeFinset`. -/
theorem card_edgeFinset_le_choose_add_induce_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ}
    (hG : G.IsExtremal (doubleStar a b).Free) (U : Finset V) (hU : U.card ≤ a + b + 1) :
    U.card.choose 2 + #(G.induce ((Finset.univ \ U : Finset V) : Set V)).edgeFinset ≤
      #G.edgeFinset := by
  classical
  let e := finsetComplEquiv U
  let K₀ : SimpleGraph ((U : Set V) ⊕ ((Finset.univ \ U : Finset V) : Set V)) :=
    (⊤ : SimpleGraph (U : Set V)) ⊕g G.induce ((Finset.univ \ U : Finset V) : Set V)
  have hfree_K₀ : (doubleStar a b).Free K₀ := free_doubleStar_sum_iff.mpr
    ⟨free_doubleStar_of_card_le _ (by simpa using hU),
      fun h ↦ hG.1 (h.trans ⟨Copy.induce G ((Finset.univ \ U : Finset V) : Set V)⟩)⟩
  let isoK : K₀ ≃g K₀.map e.toEmbedding := Iso.map e K₀
  have hle := hG.2 ((free_congr .refl isoK).mp hfree_K₀)
  have hcard : #(K₀.map e.toEmbedding).edgeFinset =
      U.card.choose 2 + #(G.induce ((Finset.univ \ U : Finset V) : Set V)).edgeFinset := by
    rw [← isoK.card_edgeFinset_eq]
    have hsum : #K₀.edgeFinset = #(⊤ : SimpleGraph (U : Set V)).edgeFinset +
        #(G.induce ((Finset.univ \ U : Finset V) : Set V)).edgeFinset := by
      convert card_edgeFinset_sum (G := (⊤ : SimpleGraph (U : Set V)))
        (H := G.induce ((Finset.univ \ U : Finset V) : Set V))
    have htop : #(⊤ : SimpleGraph (U : Set V)).edgeFinset = U.card.choose 2 := by
      rw [card_edgeFinset_top_eq_card_choose_two]; simp
    omega
  omega

/-! ### 3. Preliminary Lemmas -/

private def completeBipartiteGraphFinOneIsoStarGraph (b : ℕ) :
    completeBipartiteGraph (Fin 1) (Fin b) ≃g starGraph (0 : Fin (b + 1)) where
  toEquiv :=
    { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
      invFun := Fin.cases (.inl 0) Sum.inr
      left_inv := by
        rintro (x | i)
        · simp [Subsingleton.elim x 0]
        · simp
      right_inv x := Fin.cases (by simp) (fun i ↦ by simp) x }
  map_rel_iff' {x y} := by
    rcases x with x | i <;> rcases y with y | j
    · simp [starGraph]
    · simp [starGraph, (Fin.succ_ne_zero j).symm]
    · simp [starGraph, Fin.succ_ne_zero i]
    · simp [starGraph, Fin.succ_ne_zero]

/-- Exact Turán number of the star $K_{1,b}$: for $1 \le b \le n$,
$\mathrm{ex}(n, K_{1,b}) = \lfloor (b - 1)n / 2 \rfloor$. -/
theorem lem_K1b {n b : ℕ} (hb : 1 ≤ b) (hnb : b ≤ n) :
    extremalNumber n (completeBipartiteGraph (Fin 1) (Fin b)) = (b - 1) * n / 2 := by
  rw [extremalNumber_congr_right (completeBipartiteGraphFinOneIsoStarGraph b)]
  have h0 : (0 : Fin (b + 1)) = ⟨0, by omega⟩ := rfl
  apply le_antisymm
  · rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ hfree; rw [Fintype.card_fin]
    have hdeg : ∀ v : Fin n, G.degree v ≤ b - 1 := fun v ↦ by
      rw [h0] at hfree
      have := (free_starGraph_iff_forall_degree_lt (r := b + 1) (by omega)).mp hfree v; omega
    have hsum : ∑ v : Fin n, G.degree v ≤ n * (b - 1) := by
      simpa using sum_le_sum (s := Finset.univ) fun v _ ↦ hdeg v
    have hhand := G.sum_degrees_eq_twice_card_edges
    have hcomm : n * (b - 1) = (b - 1) * n := mul_comm _ _
    omega
  · have hnear := isNearlyRegular_hararyGraph (d := b - 1) (m := n) (by omega)
    have hfree : (starGraph (0 : Fin (b + 1))).Free (hararyGraph (b - 1) n) := by
      rw [h0, free_starGraph_iff_forall_degree_lt (r := b + 1) (by omega)]
      intro v; have := hnear.degree_le v; omega
    have hle := card_edgeFinset_le_extremalNumber hfree
    rw [hnear.card_edgeFinset, Fintype.card_fin] at hle; exact hle

private lemma completeBipartiteGraph_isContained_doubleStar (a b : ℕ) :
    completeBipartiteGraph (Fin 1) (Fin (b + 1)) ⊑ doubleStar a b := by
  refine ⟨⟨⟨Sum.elim (fun _ ↦ .inr none)
    (Fin.cases (.inl none) (fun j ↦ .inr (some j))), ?_⟩, ?_⟩⟩
  · intro x y hxy; rcases x with x | i <;> rcases y with y | j
    · simp at hxy
    · exact Fin.cases (by simp) (fun _ ↦ by simp) j
    · exact Fin.cases (by simp) (fun _ ↦ by simp) i
    · simp at hxy
  · intro x y hxy; rcases x with x | i <;> rcases y with y | j
    · exact congrArg Sum.inl (Subsingleton.elim x y)
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩ <;> simp at hxy
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;> simp at hxy
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩ <;> simp_all

/-- Lower bound $\lfloor bn/2 \rfloor \le \mathrm{ex}(n, S_{a,b})$ for $n \ge b + 1$. -/
theorem eq_lowerbound_extremalNumber_doubleStar {n a b : ℕ} (hnb : b + 1 ≤ n) :
    b * n / 2 ≤ extremalNumber n (doubleStar a b) := by
  have h1 := lem_K1b (n := n) (b := b + 1) (by omega) hnb
  simp only [Nat.add_sub_cancel] at h1
  have h2 := (completeBipartiteGraph_isContained_doubleStar a b).extremalNumber_le (n := n)
  omega

private lemma two_mul_choose_two_add (x : ℕ) : 2 * x.choose 2 + x = x * x := by
  rw [Nat.choose_two_right]
  cases x with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have h : (m + 1) * m % 2 = 0 :=
      Nat.even_iff.mp (mul_comm m (m + 1) ▸ Nat.even_mul_succ_self m)
    have hdiv : 2 * ((m + 1) * m / 2) = (m + 1) * m := by omega
    nlinarith only [hdiv]

/-- Strict superadditivity of $\binom{\cdot}{2}$ on positive integers. -/
theorem lem_n1n2_sum {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    n₁.choose 2 + n₂.choose 2 < (n₁ + n₂).choose 2 := by
  have h1 := two_mul_choose_two_add n₁; have h2 := two_mul_choose_two_add n₂
  have h3 := two_mul_choose_two_add (n₁ + n₂); nlinarith only [hn₁, hn₂, h1, h2, h3]

/-- Unbalancing strict inequality for $\binom{n_1}{2} + \binom{n_2}{2}$ when $n_1, n_2 < n - 1$
and $n \le n_1 + n_2 + 1$. -/
theorem lem_n1n2_split {n n₁ n₂ : ℕ} (h1 : n₁ + 1 < n) (h2 : n₂ + 1 < n)
    (hsum : n ≤ n₁ + n₂ + 1) :
    n₁.choose 2 + n₂.choose 2 < (n - 1).choose 2 + (n₁ + n₂ + 1 - n).choose 2 := by
  let a := n - 1 - n₁; let b := n - 1 - n₂; let k := n₁ + n₂ + 1 - n
  have ha : 1 ≤ a := by omega
  have hb : 1 ≤ b := by omega
  have hn₁ : n₁ = k + b := by omega
  have hn₂ : n₂ = k + a := by omega
  have hm : n - 1 = k + a + b := by omega
  have eq1 := two_mul_choose_two_add n₁; have eq2 := two_mul_choose_two_add n₂
  have eq3 := two_mul_choose_two_add (n - 1); have eq4 := two_mul_choose_two_add k
  nlinarith only [ha, hb, hn₁, hn₂, hm, eq1, eq2, eq3, eq4]

/-- Combined binomial inequality $\binom{n_1}{2} + \binom{n_2}{2} < \min\{\binom{n_1 + n_2}{2},
\binom{n - 1}{2} + \binom{n_1 + n_2 + 1 - n}{2}\}$. -/
theorem lem_n1n2 {n n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (h1 : n₁ + 1 < n)
    (h2 : n₂ + 1 < n) :
    n₁.choose 2 + n₂.choose 2 <
      min ((n₁ + n₂).choose 2) ((n - 1).choose 2 + (n₁ + n₂ + 1 - n).choose 2) := by
  refine lt_min (lem_n1n2_sum hn₁ hn₂) ?_
  by_cases hsum : n ≤ n₁ + n₂ + 1
  · exact lem_n1n2_split h1 h2 hsum
  · have hlt_n1 : n₁ + n₂ ≤ n - 2 := by omega
    have hlt_n : (n₁ + n₂).choose 2 ≤ (n - 2).choose 2 := Nat.choose_le_choose 2 hlt_n1
    have hsub : n - 1 = (n - 2) + 1 := by omega
    have hlt_step : (n - 2).choose 2 < (n - 1).choose 2 := by
      have eq1 := two_mul_choose_two_add (n - 2)
      have eq2 := two_mul_choose_two_add ((n - 2) + 1)
      have hn3 : 1 ≤ n - 2 := by omega
      rw [hsub]
      nlinarith only [hn3, eq1, eq2]
    have hsum2 := lem_n1n2_sum hn₁ hn₂
    omega

/-- Lower bound `b ≤ G.maxDegree` for `(doubleStar a b)`-free extremal graphs on `n ≥ b + 1`. -/
theorem lem_maxdegree_lower {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (hnb : b + 1 ≤ Fintype.card V) (hG : G.IsExtremal (doubleStar a b).Free) :
    b ≤ G.maxDegree := by
  cases b with
  | zero => exact Nat.zero_le _
  | succ b' =>
    by_contra hlt
    have hdeg : ∀ v : V, G.degree v ≤ b' := fun v ↦ by have := G.degree_le_maxDegree v; omega
    have hsum : ∑ v : V, G.degree v ≤ Fintype.card V * b' := by
      simpa using sum_le_sum (s := Finset.univ) fun v _ ↦ hdeg v
    have hhand := G.sum_degrees_eq_twice_card_edges
    have hlow := eq_lowerbound_extremalNumber_doubleStar (a := a) hnb
    have hex := card_edgeFinset_of_isExtremal_free hG
    have hmul : (b' + 1) * Fintype.card V = Fintype.card V * b' + Fintype.card V := by ring
    omega

/-- Upper bound `G.maxDegree ≤ a + b` for `(doubleStar a b)`-free extremal graphs when `a < b`. -/
theorem lem_maxdegree_upper {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (hab : a < b) (hG : G.IsExtremal (doubleStar a b).Free) :
    G.maxDegree ≤ a + b := by
  classical
  by_cases hne : Nonempty V
  · obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
    rw [hu]; by_contra hgt
    have hnb_deg : ∀ w ∈ G.neighborFinset u, G.degree w ≤ a := fun w hw ↦ by
      by_contra hwa
      have hadj : G.Adj w u := ((G.mem_neighborFinset u w).mp hw).symm
      have hunion : a + b + 2 ≤ (G.neighborFinset w ∪ G.neighborFinset u).card := by
        have hsub : insert u (G.neighborFinset u) ⊆ G.neighborFinset w ∪ G.neighborFinset u := by
          intro z hz; rcases mem_insert.mp hz with hzu | hz
          · subst z; exact mem_union_left _ ((G.mem_neighborFinset w u).mpr hadj)
          · exact mem_union_right _ hz
        have hcard : (insert u (G.neighborFinset u)).card = 1 + G.degree u := by
          rw [card_insert_of_notMem (G.notMem_neighborFinset_self u),
            G.card_neighborFinset_eq_degree, add_comm]
        exact (by omega : a + b + 2 ≤ (insert u (G.neighborFinset u)).card).trans
          (card_le_card hsub)
      exact hG.1 (doubleStar_isContained_iff_exists_adj_degree_card_union.mpr
        ⟨w, u, hadj, by omega, by omega, hunion⟩)
    obtain ⟨U, hU_sub, hU_card⟩ := exists_subset_card_eq (s := G.neighborFinset u)
      (by rw [G.card_neighborFinset_eq_degree]; omega : a + b + 1 ≤ _)
    have hpart := card_edgeFinset_eq_partition G U
    have hinc := card_induce_add_crossEdges_le_sum_degree G U
    have hsum_le : ∑ w ∈ U, G.degree w ≤ (a + b + 1) * a := by
      calc ∑ w ∈ U, G.degree w ≤ ∑ _w ∈ U, a := sum_le_sum fun w hw ↦ hnb_deg w (hU_sub hw)
        _ = (a + b + 1) * a := by simp [hU_card]
    have hsurg := card_edgeFinset_le_choose_add_induce_sdiff hG U (by omega)
    have hchoose : (a + b + 1) * a < U.card.choose 2 := by
      rw [hU_card]; have htwo := two_mul_choose_two_add (a + b + 1); nlinarith only [hab, htwo]
    omega
  · rw [not_nonempty_iff] at hne; simp [SimpleGraph.maxDegree]

/-- Two-sided maximum degree bound $b \le \Delta(G) \le a + b$ for `(doubleStar a b)`-free
extremal graphs on `n ≥ b + 1` vertices when `a < b`. -/
theorem lem_maxdegree {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (hab : a < b) (hnb : b + 1 ≤ Fintype.card V)
    (hG : G.IsExtremal (doubleStar a b).Free) :
    b ≤ G.maxDegree ∧ G.maxDegree ≤ a + b :=
  ⟨lem_maxdegree_lower hnb hG, lem_maxdegree_upper hab hG⟩

/-- Component rigidity at maximum degree `a + b`: when `1 ≤ a < b` and `u` has degree `a + b` in
a `(doubleStar a b)`-free extremal graph `G`, the connected component of `u` is a complete graph
of order `a + b + 1`. -/
theorem lem_maxdegree_component {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hG : G.IsExtremal (doubleStar a b).Free)
    {u : V} (hu : G.degree u = a + b) :
    Nat.card (G.connectedComponentMk u) = a + b + 1 ∧
      (G.connectedComponentMk u).toSimpleGraph = ⊤ ∧
      Nonempty
        ((G.connectedComponentMk u).toSimpleGraph ≃g (⊤ : SimpleGraph (Fin (a + b + 1)))) := by
  classical
  let N : Finset V := G.neighborFinset u
  let D : Finset V := insert u N
  have huN : u ∉ N := G.notMem_neighborFinset_self u
  have hN_card : N.card = a + b := by rw [G.card_neighborFinset_eq_degree, hu]
  have hD_card : D.card = a + b + 1 := by rw [card_insert_of_notMem huN, hN_card]
  let X : Finset V := N.filter fun v ↦ (G.neighborFinset v \ D).Nonempty
  have hXD : X ⊆ D := (filter_subset _ _).trans (subset_insert u N)
  have hX_empty : X = ∅ := by
    by_contra hX_ne
    obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.mpr hX_ne
    have hℓ_pos : 1 ≤ X.card := card_pos.mpr ⟨x₀, hx₀⟩
    have hℓ_le : X.card ≤ a + b := (card_le_card (filter_subset _ _)).trans hN_card.le
    have hX_deg : ∀ v ∈ X, G.degree v ≤ a := fun v hv ↦ by
      obtain ⟨hvN, z, hz⟩ := mem_filter.mp hv; obtain ⟨hzv, hzD⟩ := mem_sdiff.mp hz
      have hadj : G.Adj v u := ((G.mem_neighborFinset u v).mp hvN).symm
      by_contra hva
      have hunion : a + b + 2 ≤ (G.neighborFinset v ∪ G.neighborFinset u).card := by
        have hsub : insert z D ⊆ G.neighborFinset v ∪ G.neighborFinset u := fun w hw ↦ by
          rcases mem_insert.mp hw with hwu | hwD
          · subst w; exact mem_union_left _ hzv
          · rcases mem_insert.mp hwD with hwu | hwN
            · subst w; exact mem_union_left _ ((G.mem_neighborFinset v u).mpr hadj)
            · exact mem_union_right _ hwN
        have hcard : (insert z D).card = a + b + 2 := by rw [card_insert_of_notMem hzD, hD_card]
        exact hcard ▸ card_le_card hsub
      exact hG.1 (doubleStar_isContained_iff_exists_adj_degree_card_union.mpr
        ⟨v, u, hadj, by omega, by omega, hunion⟩)
    let W : Finset V := Finset.univ \ D
    let Gstar : SimpleGraph V :=
      { Adj x y := x ≠ y ∧
          ((x ∈ D ∧ y ∈ D ∧ (x = u ∨ y = u ∨ x ∈ X ∨ y ∈ X ∨ G.Adj x y)) ∨
            (x ∉ D ∧ y ∉ D ∧ G.Adj x y))
        symm.symm x y := fun ⟨hne, h⟩ ↦ ⟨hne.symm, by
          rcases h with ⟨hx, hy, hmid⟩ | ⟨hx, hy, hadj⟩
          · left; refine ⟨hy, hx, ?_⟩
            rcases hmid with rfl | rfl | hxX | hyX | hadj
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inl hxX)))
            · exact Or.inr (Or.inr (Or.inl hyX))
            · exact Or.inr (Or.inr (Or.inr (Or.inr hadj.symm)))
          · exact Or.inr ⟨hy, hx, hadj.symm⟩⟩
        loopless.irrefl _ := fun ⟨hne, _⟩ ↦ hne rfl }
    have hGstar_closed : ∀ x ∈ D, ∀ y ∉ D, ¬ Gstar.Adj x y := fun x hx y hy ⟨_, h⟩ ↦
      h.elim (fun ⟨_, hyD, _⟩ ↦ hy hyD) (fun ⟨hxD, _, _⟩ ↦ hxD hx)
    let eDW := finsetComplEquiv D
    have hGstar_iso : (Gstar.induce (D : Set V) ⊕g Gstar.induce (W : Set V)) ≃g Gstar :=
      { toEquiv := eDW
        map_rel_iff' := fun {p q} ↦ by
          rcases p with ⟨x, hx⟩ | ⟨x, hx⟩ <;> rcases q with ⟨y, hy⟩ | ⟨y, hy⟩
          · simp [eDW, finsetComplEquiv]
          · simp [eDW, finsetComplEquiv,
              hGstar_closed x (mem_coe.mp hx) y (mem_sdiff.mp (mem_coe.mp hy)).2]
          · dsimp only [eDW, finsetComplEquiv, Sum.elim_inr, Sum.elim_inl]
            exact ⟨fun h ↦ absurd h.symm
              (hGstar_closed y (mem_coe.mp hy) x (mem_sdiff.mp (mem_coe.mp hx)).2),
              fun h ↦ by simp at h⟩
          · simp [eDW, finsetComplEquiv] }
    have hW_eq : Gstar.induce (W : Set V) = G.induce (W : Set V) := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      have hxD := (mem_sdiff.mp (mem_coe.mp hx)).2; have hyD := (mem_sdiff.mp (mem_coe.mp hy)).2
      simp only [induce_adj, Gstar, hxD, hyD, false_and, not_false_eq_true, true_and, false_or]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.ne_of_adj h, h⟩⟩
    have hGstar_free : (doubleStar a b).Free Gstar := by
      rw [← free_congr .refl hGstar_iso, free_doubleStar_sum_iff, hW_eq]
      exact ⟨free_doubleStar_of_card_le _ (by simpa using hD_card.le),
        fun h ↦ hG.1 (h.trans ⟨Copy.induce G (W : Set V)⟩)⟩
    have hDX_eq : Gstar.induce ((D \ X : Finset V) : Set V) =
        G.induce ((D \ X : Finset V) : Set V) := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      obtain ⟨hxD, hxX⟩ := mem_sdiff.mp (mem_coe.mp hx)
      obtain ⟨hyD, hyX⟩ := mem_sdiff.mp (mem_coe.mp hy)
      simp only [induce_adj, Gstar, hxD, hyD, hxX, hyX, false_or, true_and, not_true_eq_false,
        false_and, or_false]
      refine ⟨fun ⟨hne, hmid⟩ ↦ ?_, fun hadj ↦ ⟨G.ne_of_adj hadj, Or.inr (Or.inr hadj)⟩⟩
      rcases hmid with rfl | rfl | hadj
      · exact (mem_insert.mp hyD).elim (fun h ↦ absurd h.symm hne) (G.mem_neighborFinset x y).mp
      · exact (mem_insert.mp hxD).elim (fun h ↦ absurd h hne)
          (fun h ↦ ((G.mem_neighborFinset y x).mp h).symm)
      · exact hadj
    have hG_part1 := card_edgeFinset_eq_partition G D
    have hG_part2 := card_edgeFinset_sdiff_partition G hXD
    have hGs_part1 := card_edgeFinset_eq_partition Gstar D
    have hGs_part2 := card_edgeFinset_sdiff_partition Gstar hXD
    have hGs_DW : crossEdges Gstar D W = 0 := by
      rw [crossEdges_apply]; refine sum_eq_zero fun x hx ↦ ?_
      rw [degreeOn_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
      exact fun y hy ↦ hGstar_closed x hx y (mem_sdiff.mp hy).2
    have hG_DW : crossEdges G D W = crossEdges G X W := by
      rw [← union_sdiff_of_subset hXD, crossEdges_apply, sum_union disjoint_sdiff_self_right,
        ← crossEdges_apply]
      suffices ∑ x ∈ D \ X, degreeOn G W x = 0 by omega
      refine sum_eq_zero fun x hx ↦ ?_
      obtain ⟨hxD, hxX⟩ := mem_sdiff.mp hx
      rw [degreeOn_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
      intro y hy hadj; have hyD := (mem_sdiff.mp hy).2
      rcases mem_insert.mp hxD with hxu | hxN
      · subst x; exact hyD (mem_insert_of_mem ((G.mem_neighborFinset u y).mpr hadj))
      · exact hxX (mem_filter.mpr
          ⟨hxN, y, mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr hadj, hyD⟩⟩)
    have hG_X_le : #(G.induce (X : Set V)).edgeFinset + crossEdges G X (D \ X) +
        crossEdges G X W ≤ X.card * a := by
      have h2X := two_mul_card_edgeFinset_induce_eq_sum_degreeOn G X
      have hsumX : (∑ v ∈ X, degreeOn G X v) + crossEdges G X (D \ X) + crossEdges G X W =
          ∑ v ∈ X, G.degree v := by
        rw [crossEdges_apply, crossEdges_apply, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun v _ ↦ ?_
        have h1 := degreeOn_add_degreeOn_sdiff_of_subset G hXD v
        have h2 := degreeOn_add_degreeOn_sdiff G D v
        dsimp only [W]; omega
      have hdeg_sum : ∑ v ∈ X, G.degree v ≤ X.card * a := by
        calc ∑ v ∈ X, G.degree v ≤ ∑ _v ∈ X, a := sum_le_sum fun v hv ↦ hX_deg v hv
          _ = X.card * a := by simp
      omega
    have hGs_X_top : Gstar.induce (X : Set V) = ⊤ := by
      ext ⟨x, hx⟩ ⟨y, hy⟩; simp only [induce_adj, top_adj, ne_eq, Subtype.mk.injEq]
      exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, Or.inl ⟨hXD (mem_coe.mp hx), hXD (mem_coe.mp hy),
        Or.inr (Or.inr (Or.inl (mem_coe.mp hx)))⟩⟩⟩
    have hGs_X_edges : #(Gstar.induce (X : Set V)).edgeFinset = X.card.choose 2 := by
      have hc : #(Gstar.induce (X : Set V)).edgeFinset =
          #(⊤ : SimpleGraph (X : Set V)).edgeFinset := by congr 1; ext e; simp [hGs_X_top]
      rw [hc, card_edgeFinset_top_eq_card_choose_two]; simp
    have hGs_cross : crossEdges Gstar X (D \ X) = X.card * (a + b + 1 - X.card) := by
      have hcard_sdiff : (D \ X).card = a + b + 1 - X.card := by
        rw [card_sdiff_of_subset hXD, hD_card]
      rw [crossEdges_apply]
      have hdeg_each : ∀ x ∈ X, degreeOn Gstar (D \ X) x = (D \ X).card := fun x hx ↦ by
        rw [degreeOn_eq_card_filter, show (D \ X).filter (Gstar.Adj x) = D \ X from
          filter_eq_self.mpr fun y hy ↦ ⟨fun h ↦ (mem_sdiff.mp hy).2 (h ▸ hx),
            Or.inl ⟨hXD hx, (mem_sdiff.mp hy).1, Or.inr (Or.inr (Or.inl hx))⟩⟩]
      rw [sum_congr rfl hdeg_each, sum_const, smul_eq_mul, hcard_sdiff]
    have hgain : X.card * a < X.card.choose 2 + X.card * (a + b + 1 - X.card) := by
      have htwo := two_mul_choose_two_add X.card
      have hsub : X.card * (a + b + 1 - X.card) + X.card * X.card = X.card * (a + b + 1) := by
        rw [← mul_add, Nat.sub_add_cancel (by omega)]
      nlinarith only [hab, hℓ_pos, hℓ_le, htwo, hsub]
    have hDX_cards : #(Gstar.induce ((D \ X : Finset V) : Set V)).edgeFinset =
        #(G.induce ((D \ X : Finset V) : Set V)).edgeFinset := by congr 1; ext e; simp [hDX_eq]
    have hW_cards : #(Gstar.induce (W : Set V)).edgeFinset =
        #(G.induce (W : Set V)).edgeFinset := by congr 1; ext e; simp [hW_eq]
    have hle_ext := hG.2 hGstar_free
    dsimp only [W] at hGs_DW hG_DW hG_X_le hW_cards; omega
  have hD_closed : ∀ x ∈ D, ∀ y ∉ D, ¬ G.Adj x y := fun x hx y hy hadj ↦ by
    rcases mem_insert.mp hx with rfl | hxN
    · exact hy (mem_insert_of_mem ((G.mem_neighborFinset x y).mpr hadj))
    · have hxX : x ∈ X :=
        mem_filter.mpr ⟨hxN, y, mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr hadj, hy⟩⟩
      simp [hX_empty] at hxX
  have hextD := isExtremal_induce_of_closed hG D hD_closed
  have hD_top : G.induce (D : Set V) = ⊤ :=
    (hextD.le_iff_eq (free_doubleStar_of_card_le _ (by simpa using hD_card.le))).mp le_top
  have hsupp : ∀ v : V, v ∈ G.connectedComponentMk u ↔ v ∈ D := fun v ↦ by
    change G.connectedComponentMk v = G.connectedComponentMk u ↔ v ∈ D
    rw [ConnectedComponent.eq]
    refine ⟨fun ⟨p⟩ ↦ ?_, fun hvD ↦ ?_⟩
    · have hwalk : ∀ {x y : V}, G.Walk x y → x ∈ D → y ∈ D := fun q hx ↦ by
        induction q with
        | nil => exact hx
        | cons hstep _ ih => exact ih (by by_contra hx₂; exact hD_closed _ hx _ hx₂ hstep)
      exact hwalk p.reverse (mem_insert_self u N)
    · rcases mem_insert.mp hvD with hvu | hvN
      · subst v; exact Reachable.refl u
      · exact (((G.mem_neighborFinset u v).mp hvN).reachable).symm
  let eqvD : G.connectedComponentMk u ≃ (D : Set V) :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨v, mem_coe.mpr ((hsupp v).mp hv)⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨v, (hsupp v).mpr (mem_coe.mp hv)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcard_cc : Nat.card (G.connectedComponentMk u) = a + b + 1 := by
    rw [Nat.card_congr eqvD, Nat.card_eq_fintype_card]; simpa using hD_card
  have htop_cc : (G.connectedComponentMk u).toSimpleGraph = ⊤ := by
    ext ⟨x, hx⟩ ⟨y, hy⟩; simp only [ConnectedComponent.toSimpleGraph_adj, top_adj]
    refine ⟨fun hadj hsub ↦ G.ne_of_adj hadj (congrArg Subtype.val hsub), fun hne ↦ ?_⟩
    have hxD : x ∈ (D : Set V) := mem_coe.mpr ((hsupp x).mp hx)
    have hyD : y ∈ (D : Set V) := mem_coe.mpr ((hsupp y).mp hy)
    have htop_adj : (⊤ : SimpleGraph (D : Set V)).Adj ⟨x, hxD⟩ ⟨y, hyD⟩ :=
      fun h ↦ hne (Subtype.ext (Subtype.mk.inj h))
    rw [← hD_top] at htop_adj; exact htop_adj
  refine ⟨hcard_cc, htop_cc, ?_⟩
  let _ : Fintype (G.connectedComponentMk u) := Fintype.ofFinite _
  let eqv : G.connectedComponentMk u ≃ Fin (a + b + 1) :=
    Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card, hcard_cc, Fintype.card_fin])
  exact ⟨{ toEquiv := eqv, map_rel_iff' := fun {x y} ↦ by simp [htop_cc, eqv.injective.ne_iff] }⟩

/-- In a connected `(doubleStar a b)`-free extremal graph of order at least `a + b + 2` with
`1 ≤ a < b`, the maximum degree is at most `a + b - 1`. -/
theorem maxDegree_le_of_connected_of_isExtremal_doubleStar {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hn : a + b + 2 ≤ Fintype.card V) (hconn : G.Connected)
    (hG : G.IsExtremal (doubleStar a b).Free) :
    G.maxDegree ≤ a + b - 1 := by
  classical
  have hup := lem_maxdegree_upper hab hG
  have _ : Nonempty V := hconn.nonempty
  obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
  by_cases hEq : G.maxDegree = a + b
  · have hcomp := (lem_maxdegree_component ha hab hG (hu.symm.trans hEq)).1
    let eqvU : G.connectedComponentMk u ≃ V :=
      { toFun := Subtype.val
        invFun := fun v ↦ ⟨v, ConnectedComponent.eq.mpr (hconn.preconnected v u)⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hcard : Nat.card (G.connectedComponentMk u) = Fintype.card V :=
      (Nat.card_congr eqvU).trans (Nat.card_eq_fintype_card)
    omega
  · omega

/-! ### 4. Boundary Counterexamples for Source Discrepancies -/

/-- Counterexample showing `b + 1 ≤ Fintype.card V` is required for `b ≤ G.maxDegree`: on `Fin 3`,
`K_3` is extremal `(doubleStar 1 3)`-free with maximum degree `2 < 3`. -/
theorem lem_maxdegree_lower_counterexample :
    (⊤ : SimpleGraph (Fin 3)).IsExtremal (doubleStar 1 3).Free ∧
      (⊤ : SimpleGraph (Fin 3)).maxDegree < 3 := by
  refine ⟨⟨free_doubleStar_of_card_le _ (by simp), fun _ _ _ ↦ ?_⟩, ?_⟩
  · exact card_le_card (edgeFinset_subset_edgeFinset.mpr le_top)
  · rw [maxDegree_top]; simp

/-- Counterexample showing `1 ≤ a` is required in `lem_maxdegree_component`: for `a = 0, b = 2`,
`cycleGraph 4` is connected and extremal `(doubleStar 0 2)`-free with vertex `0` of degree
`a + b = 2`, yet its order is `4 ≠ a + b + 1`. -/
theorem lem_maxdegree_part_ii_counterexample_a_zero :
    (cycleGraph 4).IsExtremal (doubleStar 0 2).Free ∧
      (cycleGraph 4).Connected ∧
      (cycleGraph 4).degree 0 = 0 + 2 ∧
      Fintype.card (Fin 4) ≠ 0 + 2 + 1 := by
  have hdegC4 : ∀ v : Fin 4, (cycleGraph 4).degree v = 2 := fun v ↦
    cycleGraph_degree_three_le (n := 1) (v := v)
  have hcardC4 : #(cycleGraph 4).edgeFinset = 4 := by
    have hhand := (cycleGraph 4).sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : Fin 4, (cycleGraph 4).degree v = 8 := by simp [hdegC4]
    omega
  refine ⟨⟨free_doubleStar_of_forall_degree_le fun v ↦ (hdegC4 v).le, fun G' _ hfree ↦ ?_⟩,
    connected_cycleGraph_add_one (n := 3), hdegC4 0, by simp⟩
  have hdegG' : ∀ v : Fin 4, G'.degree v ≤ 2 := fun v ↦ by
    by_contra hv3
    have hne : (G'.neighborFinset v).Nonempty := by
      rw [← card_pos, G'.card_neighborFinset_eq_degree]; omega
    obtain ⟨w, hw⟩ := hne
    have hadj : G'.Adj w v := ((G'.mem_neighborFinset v w).mp hw).symm
    have hunion : 0 + 2 + 2 ≤ (G'.neighborFinset w ∪ G'.neighborFinset v).card := by
      have hsub : insert v (G'.neighborFinset v) ⊆ G'.neighborFinset w ∪ G'.neighborFinset v := by
        intro z hz; rcases mem_insert.mp hz with hzv | hz
        · subst z; exact mem_union_left _ ((G'.mem_neighborFinset w v).mpr hadj)
        · exact mem_union_right _ hz
      have hcard : (insert v (G'.neighborFinset v)).card = 1 + G'.degree v := by
        rw [card_insert_of_notMem (G'.notMem_neighborFinset_self v),
          G'.card_neighborFinset_eq_degree, add_comm]
      exact (by omega : 4 ≤ (insert v (G'.neighborFinset v)).card).trans (card_le_card hsub)
    have hdw : 1 ≤ G'.degree w := by
      rw [← G'.card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨v, (G'.mem_neighborFinset w v).mpr hadj⟩
    exact hfree (doubleStar_isContained_iff_exists_adj_degree_card_union.mpr
      ⟨w, v, hadj, hdw, by omega, hunion⟩)
  have hsumG' : ∑ v : Fin 4, G'.degree v ≤ 8 := by
    calc ∑ v : Fin 4, G'.degree v ≤ ∑ _v : Fin 4, 2 := sum_le_sum fun v _ ↦ hdegG' v
      _ = 8 := by simp
  have hhandG' := G'.sum_degrees_eq_twice_card_edges
  omega

/-- Counterexample showing `1 ≤ n₁` and `1 ≤ n₂` are required in `lem_n1n2`: for `n = 5`,
`n₁ = 0`, `n₂ = 2`, both `n₁ + 1 < n` and `n₂ + 1 < n` hold, yet
`n₁.choose 2 + n₂.choose 2 = (n₁ + n₂).choose 2`. -/
theorem lem_n1n2_counterexample_zero :
    (0 + 1 < 5 ∧ 2 + 1 < 5) ∧
      ¬ ((0 : ℕ).choose 2 + (2 : ℕ).choose 2 <
        min ((0 + 2 : ℕ).choose 2) ((5 - 1 : ℕ).choose 2 + (0 + 2 + 1 - 5 : ℕ).choose 2)) := by
  decide

end Papers.arxiv_2604_15806
