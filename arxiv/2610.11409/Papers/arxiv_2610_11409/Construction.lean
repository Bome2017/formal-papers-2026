module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianying Xie, "A linear upper bound for
   Berge saturation numbers", arXiv:2610.11409, https://arxiv.org/abs/2610.11409. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Berge
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2610_11409.DistinctSubsets

import PaperLib.Combinatorics.Hypergraph.BergeTreeDegeneracy
import Mathlib.Tactic.FinCases

/-!
# Initial Berge-Free Construction, Degeneracy Bound, and Example Graph

This module formalizes the initial Berge-free hypergraph construction,
the extension degeneracy linear bound, and the concrete `4`-uniform
`12`-vertex witness from Section 3.1 of Tianying Xie's *A linear upper
bound for Berge saturation numbers* (`arXiv:2610.11409`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2610_11409.InitialConstruction`: parameter bundle for a
  finite simple graph `F` and uniformity `k ≥ 2`.
- `Papers.arxiv_2610_11409.InitialConstruction.hypergraph`: the concrete `k`-uniform hypergraph
  `H₀` on `Fin n` for `n ≥ C.Z0Size`.
- `Papers.arxiv_2610_11409.InitialConstruction.card_edges_hypergraph`,
  `Papers.arxiv_2610_11409.InitialConstruction.isBergeFree_hypergraph`,
  `Papers.arxiv_2610_11409.InitialConstruction.no_bergeCopy_sdiff`,
  `Papers.arxiv_2610_11409.InitialConstruction.card_edges_sdiff_le_of_isBergeFree_super`,
  `Papers.arxiv_2610_11409.InitialConstruction.card_edges_le_of_isBergeFree_super`,
  `Papers.arxiv_2610_11409.InitialConstruction.`
  `  bergeSaturationNumber_isBigO_of_initialConstruction`,
  `Papers.arxiv_2610_11409.InitialConstruction.exists_isBergeSaturated_linear_bound`:
  Berge-freeness, edge-count bounds, and linear Berge saturation consequences.
- `Papers.arxiv_2610_11409.exampleGraph`,
  `Papers.arxiv_2610_11409.exampleGraph_ne_bot`,
  `Papers.arxiv_2610_11409.exampleInitialConstruction`,
  `Papers.arxiv_2610_11409.bergeSaturationNumber_exampleGraph_isBigO`:
  nontrivial `12`-vertex witness.

## Source correspondence

- `A_linear_upper_bound_for_Berge_saturation_numbers.tex`
  (`arXiv:2610.11409`, Section 3.1):
  - `\label{con:initial}`, `\label{eq:fixed-size}`:
    `Papers.arxiv_2610_11409.InitialConstruction`, `.hypergraph`, `.card_Z_le`,
    `.card_edges_hypergraph`.
  - `\label{fig:example}`: `Papers.arxiv_2610_11409.exampleGraph`,
    `Papers.arxiv_2610_11409.exampleInitialConstruction`,
    `Papers.arxiv_2610_11409.bergeSaturationNumber_exampleGraph_isBigO`.
  - `\label{lem:construction}`: `Papers.arxiv_2610_11409.InitialConstruction.`
    `{isBergeFree_hypergraph,no_bergeCopy_sdiff,card_edges_sdiff_le_of_isBergeFree_super,`
    `card_edges_le_of_isBergeFree_super,exists_isBergeSaturated_linear_bound,`
    `bergeSaturationNumber_isBigO_of_initialConstruction}`.

## Formalization Notes

None.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2610_11409

/-! ### 1. Initial Construction Parameters -/

/-- Parameter bundle on a finite simple graph `F` and uniformity `k ≥ 2`: degree threshold
`d ≥ 2`, acyclic vertex subset `R` meeting `A = {v | d ≤ F.degree v}` such that every `R`-to-`Rᶜ`
edge lands in `S = A \ R`, and an injective family `P : Fin q → Finset W` of `t`-subsets of `S`
(`1 ≤ q ≤ d - 1`, `t < k`) saturating every `Q_v = N_F(v) \ R` (`v ∈ R`). -/
structure InitialConstruction {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (k : ℕ) where
  /-- Uniformity lower bound `2 ≤ k`. -/
  hk : 2 ≤ k
  /-- Degree threshold `d`. -/
  d : ℕ
  /-- Threshold lower bound `2 ≤ d`. -/
  hd : 2 ≤ d
  /-- Acyclic subset `R` of vertices of `F`. -/
  R : Finset W
  /-- `R` meets `A = {v | d ≤ F.degree v}`. -/
  hR_nonempty_inter : ∃ v ∈ R, d ≤ F.degree v
  /-- The induced subgraph `F[R]` is a forest (acyclic). -/
  hR_acyclic : (F.induce (R : Set W)).IsAcyclic
  /-- Every edge between `R` and `W \ R` has its non-`R` endpoint in `A`. -/
  hR_adj_S : ∀ v ∈ R, ∀ w : W, w ∉ R → F.Adj v w → d ≤ F.degree w
  /-- Number `q` of subsets `P_j`. -/
  q : ℕ
  /-- Size `t` of each subset `P_j`. -/
  t : ℕ
  /-- Positivity `1 ≤ q`. -/
  hq_pos : 1 ≤ q
  /-- Upper bound `q ≤ d - 1`. -/
  hq_le : q ≤ d - 1
  /-- Strict bound `t < k`, ensuring `a = k - t ≥ 1`. -/
  ht_lt : t < k
  /-- Pairwise distinct `t`-subsets `P_j ⊆ S`. -/
  P : Fin q → Finset W
  /-- Injectivity of `j ↦ P j`. -/
  hP_inj : Function.Injective P
  /-- Containment `P j ⊆ A \ R`. -/
  hP_sub : ∀ j, P j ⊆ Finset.univ.filter (fun w ↦ d ≤ F.degree w) \ R
  /-- Cardinality `#(P j) = t`. -/
  hP_card : ∀ j, #(P j) = t
  /-- Incidence-graph matching saturating `Q_v = N_F(v) \ R` for every `v ∈ R`. -/
  hmatch : ∀ v : R, HasSubsetMatching P ((F.neighborFinset v.1) \ R)

namespace InitialConstruction

section Derived

variable {W : Type*} [Fintype W] [DecidableEq W] {F : SimpleGraph W} [DecidableRel F.Adj]
  {k : ℕ} (C : InitialConstruction F k)

/-- The high-degree vertex set `A = {w ∈ V(F) | C.d ≤ F.degree w}`. -/
def A : Finset W := Finset.univ.filter (fun w ↦ C.d ≤ F.degree w)

/-- Definitional unfolding of `InitialConstruction.A`. -/
theorem A_def : C.A = Finset.univ.filter (fun w ↦ C.d ≤ F.degree w) := by rfl

/-- Membership characterization for `C.A`. -/
@[simp, grind =]
theorem mem_A_iff (w : W) : w ∈ C.A ↔ C.d ≤ F.degree w := by
  simp [A_def]

/-- The high-degree set outside `R`: `S = A \ R`. -/
def S : Finset W := C.A \ C.R

/-- Definitional unfolding of `InitialConstruction.S`. -/
theorem S_def : C.S = C.A \ C.R := by rfl

/-- Membership characterization for `C.S`. -/
@[simp, grind =]
theorem mem_S_iff (w : W) : w ∈ C.S ↔ C.d ≤ F.degree w ∧ w ∉ C.R := by
  simp [S_def, A_def]

/-- Every vertex in `C.S` lies in `C.A`, and `#C.S < #C.A` because `C.R` meets `C.A`. -/
theorem card_S_lt_card_A : #C.S < #C.A := by
  obtain ⟨v, hvR, hvdeg⟩ := C.hR_nonempty_inter
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩)
  intro heq
  have hvA : v ∈ C.A := (C.mem_A_iff v).mpr hvdeg
  rw [← heq] at hvA
  exact ((C.mem_S_iff v).mp hvA).2 hvR

/-- The induced subgraph `G = F - R` on `{w : W // w ∉ C.R}`. -/
def G : SimpleGraph {w : W // w ∉ C.R} := F.induce {w : W | w ∉ C.R}

/-- Definitional unfolding of `InitialConstruction.G`. -/
theorem G_def : C.G = F.induce {w : W | w ∉ C.R} := by rfl

/-- Decidable adjacency for `C.G`. -/
instance instDecidableRelGAdj : DecidableRel C.G.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (F.Adj u.1 v.1))

/-- Adjacency characterization for `C.G`. -/
@[simp, grind =]
theorem G_adj_iff (u v : {w : W // w ∉ C.R}) : C.G.Adj u v ↔ F.Adj u.1 v.1 := by
  rw [G_def]
  exact Iff.rfl

private lemma G_degree_le (w : {w : W // w ∉ C.R}) : C.G.degree w ≤ F.degree w.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro u hu
  rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu ⊢
  exact (C.G_adj_iff w u).mp hu

/-- Part size `a = k - C.t`. -/
def a : ℕ := k - C.t

/-- Definitional unfolding of `InitialConstruction.a`. -/
theorem a_def : C.a = k - C.t := by rfl

/-- Every part has size at least `1`. -/
theorem one_le_a : 1 ≤ C.a := by
  have := C.ht_lt
  rw [a_def]
  omega

/-- The core expansion vertex budget `|Z₀| = |V(G)| + (k - 2) * |E(G)|`. -/
noncomputable def Z0Size : ℕ :=
  Fintype.card {w : W // w ∉ C.R} + Fintype.card C.G.edgeSet * (k - 2)

/-- Definitional unfolding of `InitialConstruction.Z0Size`. -/
theorem Z0Size_def :
    C.Z0Size = Fintype.card {w : W // w ∉ C.R} + Fintype.card C.G.edgeSet * (k - 2) := by
  rfl

/-- Number of `a`-element parts `B_i` on `n` vertices: `⌊(n - |Z₀|) / a⌋`. -/
noncomputable def partCount (n : ℕ) : ℕ := (n - C.Z0Size) / C.a

/-- Definitional unfolding of `InitialConstruction.partCount`. -/
theorem partCount_def (n : ℕ) : C.partCount n = (n - C.Z0Size) / C.a := by rfl

/-- Constant `γ = (|Z₀| + a - 1 + a * |R|).choose (k - 1) + |R|` bounding the degeneracy of
added hyperedges outside `H₀`. -/
noncomputable def gamma : ℕ := (C.Z0Size + C.a - 1 + C.a * #C.R).choose (k - 1) + #C.R

/-- Definitional unfolding of `InitialConstruction.gamma`. -/
theorem gamma_def :
    C.gamma = (C.Z0Size + C.a - 1 + C.a * #C.R).choose (k - 1) + #C.R := by rfl

end Derived

/-! ### 2. Concrete Partition on `Fin n` and Hypergraph `H₀` -/

section HypergraphDef

variable {W : Type*} [Fintype W] [DecidableEq W] {F : SimpleGraph W} [DecidableRel F.Adj]
  {k : ℕ} (C : InitialConstruction F k)

private noncomputable def eZ0 :
    ({w : W // w ∉ C.R} ⊕ C.G.edgeSet × Fin (k - 2)) ≃ Fin C.Z0Size :=
  Fintype.equivFinOfCardEq (by
    rw [Z0Size_def, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin])

private noncomputable def embedZ0 {n : ℕ} (hn : C.Z0Size ≤ n) : Fin C.Z0Size ↪ Fin n :=
  Fin.castLEEmb hn

private noncomputable def embedG {n : ℕ} (hn : C.Z0Size ≤ n) :
    {w : W // w ∉ C.R} ↪ Fin n :=
  Function.Embedding.inl.trans ((eZ0 C).toEmbedding.trans (embedZ0 C hn))

private noncomputable def embedW {n : ℕ} (hn : C.Z0Size ≤ n) :
    C.G.edgeSet × Fin (k - 2) ↪ Fin n :=
  Function.Embedding.inr.trans ((eZ0 C).toEmbedding.trans (embedZ0 C hn))

private lemma embedG_ne_embedW {n : ℕ} (hn : C.Z0Size ≤ n)
    (w : {w : W // w ∉ C.R}) (p : C.G.edgeSet × Fin (k - 2)) :
    embedG C hn w ≠ embedW C hn p := by
  intro h
  exact Sum.inl_ne_inr ((eZ0 C).injective ((embedZ0 C hn).injective h))

private lemma embedG_lt_Z0Size {n : ℕ} (hn : C.Z0Size ≤ n) (w : {w : W // w ∉ C.R}) :
    (embedG C hn w).1 < C.Z0Size :=
  ((eZ0 C) (Sum.inl w)).2

private lemma embedW_lt_Z0Size {n : ℕ} (hn : C.Z0Size ≤ n) (p : C.G.edgeSet × Fin (k - 2)) :
    (embedW C hn p).1 < C.Z0Size :=
  ((eZ0 C) (Sum.inr p)).2

private lemma exists_embed_of_lt_Z0Size {n : ℕ} (hn : C.Z0Size ≤ n) {x : Fin n}
    (hx : x.1 < C.Z0Size) :
    (∃ w : {w : W // w ∉ C.R}, embedG C hn w = x) ∨
      (∃ p : C.G.edgeSet × Fin (k - 2), embedW C hn p = x) := by
  let z : Fin C.Z0Size := ⟨x.1, hx⟩
  rcases hsum : (eZ0 C).symm z with w | p
  · refine Or.inl ⟨w, Fin.ext ?_⟩
    change ((embedZ0 C hn) ((eZ0 C) (Sum.inl w))).1 = x.1
    rw [← hsum, Equiv.apply_symm_apply]
    rfl
  · refine Or.inr ⟨p, Fin.ext ?_⟩
    change ((embedZ0 C hn) ((eZ0 C) (Sum.inr p))).1 = x.1
    rw [← hsum, Equiv.apply_symm_apply]
    rfl

private noncomputable def Z0 (n : ℕ) (_hn : C.Z0Size ≤ n) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n ↦ x.1 < C.Z0Size)

private lemma mem_Z0_iff {n : ℕ} (hn : C.Z0Size ≤ n) (x : Fin n) :
    x ∈ Z0 C n hn ↔ x.1 < C.Z0Size := by
  simp [Z0]

private lemma card_Z0_le {n : ℕ} (hn : C.Z0Size ≤ n) : #(Z0 C n hn) ≤ C.Z0Size := by
  have hsub : Z0 C n hn ⊆ Finset.univ.map (embedZ0 C hn) := by
    intro x hx
    exact Finset.mem_map.mpr ⟨⟨x.1, (mem_Z0_iff C hn x).mp hx⟩, Finset.mem_univ _, Fin.ext rfl⟩
  exact (Finset.card_le_card hsub).trans (by simp)

private noncomputable def Z1 (n : ℕ) (_hn : C.Z0Size ≤ n) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n ↦ C.Z0Size + C.partCount n * C.a ≤ x.1)

private lemma mem_Z1_iff {n : ℕ} (hn : C.Z0Size ≤ n) (x : Fin n) :
    x ∈ Z1 C n hn ↔ C.Z0Size + C.partCount n * C.a ≤ x.1 := by
  simp [Z1]

private lemma card_Z1_le {n : ℕ} (hn : C.Z0Size ≤ n) : #(Z1 C n hn) ≤ C.a - 1 := by
  have ha_pos : 0 < C.a := Nat.lt_of_lt_of_le Nat.zero_lt_one C.one_le_a
  have hdiv : C.Z0Size + C.partCount n * C.a ≤ n := by
    have hmul := Nat.div_mul_le_self (n - C.Z0Size) C.a
    rw [← partCount_def] at hmul
    omega
  have hsplit : C.partCount n * C.a + (n - C.Z0Size) % C.a = n - C.Z0Size := by
    rw [partCount_def]
    exact Nat.div_add_mod' (n - C.Z0Size) C.a
  have hm : n - (C.Z0Size + C.partCount n * C.a) ≤ C.a - 1 := by
    have hmod : (n - C.Z0Size) % C.a < C.a := Nat.mod_lt _ ha_pos
    omega
  have hcard : #(Z1 C n hn) ≤ #(Finset.Ico (C.Z0Size + C.partCount n * C.a) n) := by
    refine Finset.card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn
    intro x hx
    have hx' := (mem_Z1_iff C hn x).mp (Finset.mem_coe.mp hx)
    exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨hx', x.2⟩)
  rw [Nat.card_Ico] at hcard
  exact hcard.trans hm

/-- The forbidden vertex set `Z = Z₀ ∪ Z₁` outside which all `B_i` live. -/
noncomputable def Z (n : ℕ) (_hn : C.Z0Size ≤ n) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n ↦ x.1 < C.Z0Size ∨ C.Z0Size + C.partCount n * C.a ≤ x.1)

/-- Definitional unfolding of `InitialConstruction.Z`. -/
theorem Z_def (n : ℕ) (hn : C.Z0Size ≤ n) :
    C.Z n hn =
      Finset.univ.filter
        (fun x : Fin n ↦ x.1 < C.Z0Size ∨ C.Z0Size + C.partCount n * C.a ≤ x.1) := by
  rfl

/-- Membership characterization for `C.Z n hn`. -/
@[simp, grind =]
theorem mem_Z_iff {n : ℕ} (hn : C.Z0Size ≤ n) (x : Fin n) :
    x ∈ C.Z n hn ↔ x.1 < C.Z0Size ∨ C.Z0Size + C.partCount n * C.a ≤ x.1 := by
  simp [Z_def]

private lemma Z_eq_Z0_union_Z1 {n : ℕ} (hn : C.Z0Size ≤ n) :
    C.Z n hn = Z0 C n hn ∪ Z1 C n hn := by
  ext x
  simp [Z_def, mem_Z0_iff, mem_Z1_iff]

/-- Upper bound `|Z| ≤ |Z₀| + a - 1` on the forbidden vertex set `C.Z n hn`. -/
theorem card_Z_le {n : ℕ} (hn : C.Z0Size ≤ n) : #(C.Z n hn) ≤ C.Z0Size + C.a - 1 := by
  have ha := C.one_le_a
  have h1 := Finset.card_union_le (Z0 C n hn) (Z1 C n hn)
  have h2 := card_Z0_le C hn
  have h3 := card_Z1_le C hn
  rw [Z_eq_Z0_union_Z1 C hn]
  omega

private lemma partVert_lt {n : ℕ} (hn : C.Z0Size ≤ n) (i : Fin (C.partCount n)) (r : Fin C.a) :
    C.Z0Size + i.1 * C.a + r.1 < n := by
  have hmul : C.partCount n * C.a ≤ n - C.Z0Size := by
    rw [partCount_def]
    exact Nat.div_mul_le_self (n - C.Z0Size) C.a
  have hi1 : (i.1 + 1) * C.a ≤ C.partCount n * C.a := Nat.mul_le_mul_right C.a i.2
  have hi2 : i.1 * C.a + C.a = (i.1 + 1) * C.a := by rw [Nat.add_mul, Nat.one_mul]
  have hr : r.1 < C.a := r.2
  omega

private noncomputable def partVert {n : ℕ} (hn : C.Z0Size ≤ n)
    (i : Fin (C.partCount n)) (r : Fin C.a) : Fin n :=
  ⟨C.Z0Size + i.1 * C.a + r.1, partVert_lt C hn i r⟩

private lemma partVert_inj {n : ℕ} (hn : C.Z0Size ≤ n)
    {i₁ i₂ : Fin (C.partCount n)} {r₁ r₂ : Fin C.a}
    (h : partVert C hn i₁ r₁ = partVert C hn i₂ r₂) : i₁ = i₂ ∧ r₁ = r₂ := by
  have hval : C.Z0Size + i₁.1 * C.a + r₁.1 = C.Z0Size + i₂.1 * C.a + r₂.1 :=
    congrArg Fin.val h
  have hr₁ : r₁.1 < C.a := r₁.2
  have hr₂ : r₂.1 < C.a := r₂.2
  have hi : i₁.1 = i₂.1 := by
    rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
    · have h1 : (i₁.1 + 1) * C.a ≤ i₂.1 * C.a := Nat.mul_le_mul_right C.a hlt
      have h2 : i₁.1 * C.a + C.a = (i₁.1 + 1) * C.a := by rw [Nat.add_mul, Nat.one_mul]
      omega
    · exact heq
    · have h1 : (i₂.1 + 1) * C.a ≤ i₁.1 * C.a := Nat.mul_le_mul_right C.a hgt
      have h2 : i₂.1 * C.a + C.a = (i₂.1 + 1) * C.a := by rw [Nat.add_mul, Nat.one_mul]
      omega
  rw [hi] at hval
  exact ⟨Fin.ext hi, Fin.ext (by omega)⟩

private noncomputable def part {n : ℕ} (hn : C.Z0Size ≤ n) (i : Fin (C.partCount n)) :
    Finset (Fin n) :=
  Finset.univ.map ⟨fun r : Fin C.a ↦ partVert C hn i r,
    fun _ _ h ↦ (partVert_inj C hn h).2⟩

private lemma mem_part_iff {n : ℕ} (hn : C.Z0Size ≤ n) {i : Fin (C.partCount n)} {x : Fin n} :
    x ∈ part C hn i ↔ ∃ r : Fin C.a, partVert C hn i r = x := by
  simp only [part, Finset.mem_map, Finset.mem_univ, true_and]
  exact Iff.rfl

private lemma card_part {n : ℕ} (hn : C.Z0Size ≤ n) (i : Fin (C.partCount n)) :
    #(part C hn i) = C.a := by
  simp [part]

private lemma part_nonempty {n : ℕ} (hn : C.Z0Size ≤ n) (i : Fin (C.partCount n)) :
    (part C hn i).Nonempty := by
  rw [← Finset.card_pos, card_part]
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one C.one_le_a

private lemma notMem_Z0_of_mem_part {n : ℕ} (hn : C.Z0Size ≤ n)
    {i : Fin (C.partCount n)} {x : Fin n} (hx : x ∈ part C hn i) :
    x ∉ Z0 C n hn := by
  obtain ⟨r, rfl⟩ := (mem_part_iff C hn).mp hx
  rw [mem_Z0_iff]
  change ¬ (C.Z0Size + i.1 * C.a + r.1 < C.Z0Size)
  omega

private lemma part_inj {n : ℕ} (hn : C.Z0Size ≤ n) {i₁ i₂ : Fin (C.partCount n)}
    (h : part C hn i₁ = part C hn i₂) : i₁ = i₂ := by
  obtain ⟨x, hx₁⟩ := part_nonempty C hn i₁
  have hx₂ : x ∈ part C hn i₂ := h ▸ hx₁
  obtain ⟨r₁, rfl⟩ := (mem_part_iff C hn).mp hx₁
  obtain ⟨r₂, hr₂⟩ := (mem_part_iff C hn).mp hx₂
  exact (partVert_inj C hn hr₂.symm).1

/-- Partition map `partOf : Fin n → Option (Fin (C.partCount n))` assigning each vertex in `B_i`
to `some i` and each vertex in `Z = Z₀ ∪ Z₁` to `none`. -/
noncomputable def partOf (n : ℕ) (_hn : C.Z0Size ≤ n) (x : Fin n) :
    Option (Fin (C.partCount n)) :=
  if hx : C.Z0Size ≤ x.1 ∧ x.1 < C.Z0Size + C.partCount n * C.a then
    some ⟨(x.1 - C.Z0Size) / C.a, by
      have ha : 0 < C.a := Nat.lt_of_lt_of_le Nat.zero_lt_one C.one_le_a
      rw [Nat.div_lt_iff_lt_mul ha]
      omega⟩
  else none

/-- Definitional unfolding of `InitialConstruction.partOf`. -/
theorem partOf_def (n : ℕ) (hn : C.Z0Size ≤ n) (x : Fin n) :
    C.partOf n hn x =
      if hx : C.Z0Size ≤ x.1 ∧ x.1 < C.Z0Size + C.partCount n * C.a then
        some ⟨(x.1 - C.Z0Size) / C.a, by
          have ha : 0 < C.a := Nat.lt_of_lt_of_le Nat.zero_lt_one C.one_le_a
          rw [Nat.div_lt_iff_lt_mul ha]
          omega⟩
      else none := by
  rfl

/-- `C.partOf n hn x = none` if and only if `x ∈ C.Z n hn`. -/
@[simp]
theorem partOf_eq_none_iff {n : ℕ} (hn : C.Z0Size ≤ n) (x : Fin n) :
    C.partOf n hn x = none ↔ x ∈ C.Z n hn := by
  rw [partOf_def, mem_Z_iff]
  by_cases hx : C.Z0Size ≤ x.1 ∧ x.1 < C.Z0Size + C.partCount n * C.a
  · rw [dite_eq_left_of_eq_true (eq_true hx)]
    exact iff_of_false (Option.some_ne_none _) (by omega)
  · rw [dite_eq_right_of_eq_false (eq_false hx)]
    exact iff_of_true rfl (by omega)

private lemma partOf_eq_some_iff_mem_part {n : ℕ} (hn : C.Z0Size ≤ n) (x : Fin n)
    (i : Fin (C.partCount n)) : C.partOf n hn x = some i ↔ x ∈ part C hn i := by
  have ha : 0 < C.a := Nat.lt_of_lt_of_le Nat.zero_lt_one C.one_le_a
  rw [partOf_def, mem_part_iff]
  constructor
  · intro h
    by_cases hx : C.Z0Size ≤ x.1 ∧ x.1 < C.Z0Size + C.partCount n * C.a
    · rw [dite_eq_left_of_eq_true (eq_true hx)] at h
      have hi : (x.1 - C.Z0Size) / C.a = i.1 := congrArg Fin.val (Option.some.inj h)
      refine ⟨⟨(x.1 - C.Z0Size) % C.a, Nat.mod_lt _ ha⟩, Fin.ext ?_⟩
      change C.Z0Size + i.1 * C.a + (x.1 - C.Z0Size) % C.a = x.1
      have hsplit : (x.1 - C.Z0Size) / C.a * C.a + (x.1 - C.Z0Size) % C.a = x.1 - C.Z0Size :=
        Nat.div_add_mod' (x.1 - C.Z0Size) C.a
      rw [hi] at hsplit
      omega
    · rw [dite_eq_right_of_eq_false (eq_false hx)] at h
      cases h
  · rintro ⟨r, rfl⟩
    have hx : C.Z0Size ≤ (partVert C hn i r).1 ∧
        (partVert C hn i r).1 < C.Z0Size + C.partCount n * C.a := by
      change C.Z0Size ≤ C.Z0Size + i.1 * C.a + r.1 ∧
        C.Z0Size + i.1 * C.a + r.1 < C.Z0Size + C.partCount n * C.a
      have hi1 : (i.1 + 1) * C.a ≤ C.partCount n * C.a := Nat.mul_le_mul_right C.a i.2
      have hi2 : i.1 * C.a + C.a = (i.1 + 1) * C.a := by rw [Nat.add_mul, Nat.one_mul]
      have hr : r.1 < C.a := r.2
      omega
    rw [dite_eq_left_of_eq_true (eq_true hx)]
    congr 1
    apply Fin.ext
    change (C.Z0Size + i.1 * C.a + r.1 - C.Z0Size) / C.a = i.1
    have hsub : C.Z0Size + i.1 * C.a + r.1 - C.Z0Size = r.1 + C.a * i.1 := by
      rw [Nat.mul_comm]
      omega
    rw [hsub, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt r.2, Nat.zero_add]

private noncomputable def expEdge {n : ℕ} (hn : C.Z0Size ≤ n) (e : C.G.edgeSet) :
    Finset (Fin n) :=
  e.1.toFinset.map (embedG C hn) ∪
    Finset.univ.map ⟨fun l : Fin (k - 2) ↦ embedW C hn (e, l),
      fun _ _ h ↦ (Prod.ext_iff.mp ((embedW C hn).injective h)).2⟩

private lemma card_expEdge {n : ℕ} (hn : C.Z0Size ≤ n) (e : C.G.edgeSet) :
    #(expEdge C hn e) = k := by
  have h2 : #e.1.toFinset = 2 :=
    Sym2.card_toFinset_of_not_isDiag e.1 (C.G.not_isDiag_of_mem_edgeSet e.2)
  have hdisj : Disjoint (e.1.toFinset.map (embedG C hn))
      (Finset.univ.map ⟨fun l : Fin (k - 2) ↦ embedW C hn (e, l),
        fun _ _ h ↦ (Prod.ext_iff.mp ((embedW C hn).injective h)).2⟩) := by
    refine Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ ?_
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hx1
    obtain ⟨l, _, hEq⟩ := Finset.mem_map.mp hx2
    exact embedG_ne_embedW C hn w (e, l) hEq.symm
  rw [expEdge, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, h2,
    Finset.card_univ, Fintype.card_fin]
  have := C.hk
  omega

private lemma expEdge_injective {n : ℕ} (hn : C.Z0Size ≤ n) :
    Function.Injective (expEdge C hn) := by
  intro e₁ e₂ hEq
  apply Subtype.ext
  apply Sym2.ext
  intro w
  have hmem : embedG C hn w ∈ expEdge C hn e₁ ↔ embedG C hn w ∈ expEdge C hn e₂ := by
    rw [hEq]
  simp only [expEdge, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
    Sym2.mem_toFinset] at hmem
  constructor
  · intro hw
    rcases hmem.mp (Or.inl ⟨w, hw, rfl⟩) with ⟨u, hu, huw⟩ | ⟨l, hl⟩
    · rwa [← (embedG C hn).injective huw]
    · exact absurd hl.symm (embedG_ne_embedW C hn w (e₂, l))
  · intro hw
    rcases hmem.mpr (Or.inl ⟨w, hw, rfl⟩) with ⟨u, hu, huw⟩ | ⟨l, hl⟩
    · rwa [← (embedG C hn).injective huw]
    · exact absurd hl.symm (embedG_ne_embedW C hn w (e₁, l))

private lemma subset_Z0_expEdge {n : ℕ} (hn : C.Z0Size ≤ n) (e : C.G.edgeSet) :
    expEdge C hn e ⊆ Z0 C n hn := by
  intro x hx
  rw [mem_Z0_iff]
  simp only [expEdge, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and] at hx
  rcases hx with ⟨w, _, rfl⟩ | ⟨l, rfl⟩
  · exact embedG_lt_Z0Size C hn w
  · exact embedW_lt_Z0Size C hn (e, l)

private noncomputable def embedP {n : ℕ} (hn : C.Z0Size ≤ n) (j : Fin C.q) : Finset (Fin n) :=
  ((C.P j).subtype (fun w ↦ w ∉ C.R)).map (embedG C hn)

private lemma mem_embedP_iff {n : ℕ} (hn : C.Z0Size ≤ n) {j : Fin C.q} {x : Fin n} :
    x ∈ embedP C hn j ↔ ∃ w : {w : W // w ∉ C.R}, w.1 ∈ C.P j ∧ embedG C hn w = x := by
  simp [embedP]

private lemma subset_Z0_embedP {n : ℕ} (hn : C.Z0Size ≤ n) (j : Fin C.q) :
    embedP C hn j ⊆ Z0 C n hn := by
  intro x hx
  obtain ⟨w, _, rfl⟩ := (mem_embedP_iff C hn).mp hx
  exact (mem_Z0_iff C hn _).mpr (embedG_lt_Z0Size C hn w)

private lemma card_embedP {n : ℕ} (hn : C.Z0Size ≤ n) (j : Fin C.q) :
    #(embedP C hn j) = C.t := by
  rw [embedP, Finset.card_map, Finset.card_subtype]
  have hfil : (C.P j).filter (fun w ↦ w ∉ C.R) = C.P j := by
    rw [Finset.filter_eq_self]
    intro w hw
    exact (Finset.mem_sdiff.mp (C.hP_sub j hw)).2
  rw [hfil, C.hP_card j]

private lemma embedP_injective {n : ℕ} (hn : C.Z0Size ≤ n) :
    Function.Injective (embedP C hn) := by
  intro j₁ j₂ hEq
  apply C.hP_inj
  ext w
  constructor
  · intro hw
    have hwR : w ∉ C.R := (Finset.mem_sdiff.mp (C.hP_sub j₁ hw)).2
    have hmem : embedG C hn ⟨w, hwR⟩ ∈ embedP C hn j₂ := by
      rw [← hEq]
      exact (mem_embedP_iff C hn).mpr ⟨⟨w, hwR⟩, hw, rfl⟩
    obtain ⟨u, hu, huEq⟩ := (mem_embedP_iff C hn).mp hmem
    have hwu : (⟨w, hwR⟩ : {w : W // w ∉ C.R}) = u := (embedG C hn).injective huEq.symm
    have hwu' : w = u.1 := congrArg Subtype.val hwu
    rw [hwu']
    exact hu
  · intro hw
    have hwR : w ∉ C.R := (Finset.mem_sdiff.mp (C.hP_sub j₂ hw)).2
    have hmem : embedG C hn ⟨w, hwR⟩ ∈ embedP C hn j₁ := by
      rw [hEq]
      exact (mem_embedP_iff C hn).mpr ⟨⟨w, hwR⟩, hw, rfl⟩
    obtain ⟨u, hu, huEq⟩ := (mem_embedP_iff C hn).mp hmem
    have hwu : (⟨w, hwR⟩ : {w : W // w ∉ C.R}) = u := (embedG C hn).injective huEq.symm
    have hwu' : w = u.1 := congrArg Subtype.val hwu
    rw [hwu']
    exact hu

private noncomputable def partEdge {n : ℕ} (hn : C.Z0Size ≤ n)
    (p : Fin (C.partCount n) × Fin C.q) : Finset (Fin n) :=
  part C hn p.1 ∪ embedP C hn p.2

private lemma card_partEdge {n : ℕ} (hn : C.Z0Size ≤ n) (p : Fin (C.partCount n) × Fin C.q) :
    #(partEdge C hn p) = k := by
  have hdisj : Disjoint (part C hn p.1) (embedP C hn p.2) := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    exact notMem_Z0_of_mem_part C hn hx1 (subset_Z0_embedP C hn p.2 hx2)
  rw [partEdge, Finset.card_union_of_disjoint hdisj, card_part, card_embedP, a_def]
  have := C.ht_lt
  omega

private lemma partEdge_injective {n : ℕ} (hn : C.Z0Size ≤ n) :
    Function.Injective (partEdge C hn) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
  have hpart : part C hn i₁ = part C hn i₂ := by
    ext x
    have hx := Finset.ext_iff.mp hEq x
    simp only [partEdge, Finset.mem_union] at hx
    constructor
    · intro h1
      rcases hx.mp (Or.inl h1) with h2 | h2
      · exact h2
      · exact absurd (subset_Z0_embedP C hn j₂ h2) (notMem_Z0_of_mem_part C hn h1)
    · intro h2
      rcases hx.mpr (Or.inl h2) with h1 | h1
      · exact h1
      · exact absurd (subset_Z0_embedP C hn j₁ h1) (notMem_Z0_of_mem_part C hn h2)
  have hP : embedP C hn j₁ = embedP C hn j₂ := by
    ext x
    have hx := Finset.ext_iff.mp hEq x
    simp only [partEdge, Finset.mem_union] at hx
    constructor
    · intro h1
      rcases hx.mp (Or.inr h1) with h2 | h2
      · exact absurd (subset_Z0_embedP C hn j₁ h1) (notMem_Z0_of_mem_part C hn h2)
      · exact h2
    · intro h2
      rcases hx.mpr (Or.inr h2) with h1 | h1
      · exact absurd (subset_Z0_embedP C hn j₂ h2) (notMem_Z0_of_mem_part C hn h1)
      · exact h1
  exact Prod.ext (part_inj C hn hpart) (embedP_injective C hn hP)

private lemma expEdge_ne_partEdge {n : ℕ} (hn : C.Z0Size ≤ n)
    (e : C.G.edgeSet) (p : Fin (C.partCount n) × Fin C.q) :
    expEdge C hn e ≠ partEdge C hn p := by
  intro hEq
  obtain ⟨x, hx⟩ := part_nonempty C hn p.1
  have hx' : x ∈ expEdge C hn e := by
    rw [hEq]
    exact Finset.mem_union_left _ hx
  exact notMem_Z0_of_mem_part C hn hx (subset_Z0_expEdge C hn e hx')

/-- The initial `k`-uniform hypergraph `H₀` on `Fin n` (`hn : C.Z0Size ≤ n`), consisting of the
`k`-uniform expansion of `G = F - R` together with all part-subset edges `B_i ∪ P_j`. -/
noncomputable def hypergraph (n : ℕ) (hn : C.Z0Size ≤ n) : UniformHypergraph k (Fin n) where
  edges :=
    Finset.univ.map ⟨expEdge C hn, expEdge_injective C hn⟩ ∪
      Finset.univ.map ⟨partEdge C hn, partEdge_injective C hn⟩
  edge_card f hf := by
    rcases Finset.mem_union.mp hf with hf1 | hf2
    · obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hf1
      exact card_expEdge C hn e
    · obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hf2
      exact card_partEdge C hn p

private lemma hypergraph_edges_eq {n : ℕ} (hn : C.Z0Size ≤ n) :
    (C.hypergraph n hn).edges =
      Finset.univ.map ⟨expEdge C hn, expEdge_injective C hn⟩ ∪
        Finset.univ.map ⟨partEdge C hn, partEdge_injective C hn⟩ := by
  rfl

private lemma mem_hypergraph_edges_iff {n : ℕ} (hn : C.Z0Size ≤ n) {f : Finset (Fin n)} :
    f ∈ (C.hypergraph n hn).edges ↔
      (∃ e : C.G.edgeSet, expEdge C hn e = f) ∨
        (∃ p : Fin (C.partCount n) × Fin C.q, partEdge C hn p = f) := by
  simp [hypergraph_edges_eq]

end HypergraphDef

/-! ### 3. Edge Count, Berge-Freeness, and Degeneracy Bound -/

section LemmaConstruction

variable {W : Type*} [Fintype W] [DecidableEq W] {F : SimpleGraph W} [DecidableRel F.Adj]
  {k : ℕ} (C : InitialConstruction F k)

/-- Exact hyperedge count of `H₀`: `|E(H₀)| = |E(G)| + q * m`. -/
theorem card_edges_hypergraph {n : ℕ} (hn : C.Z0Size ≤ n) :
    #(C.hypergraph n hn).edges = Fintype.card C.G.edgeSet + C.q * C.partCount n := by
  have hdisj : Disjoint
      (Finset.univ.map ⟨expEdge C hn, expEdge_injective C hn⟩)
      (Finset.univ.map ⟨partEdge C hn, partEdge_injective C hn⟩) := by
    refine Finset.disjoint_left.mpr fun f hf1 hf2 ↦ ?_
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hf1
    obtain ⟨p, _, hEq⟩ := Finset.mem_map.mp hf2
    exact expEdge_ne_partEdge C hn e p hEq.symm
  rw [hypergraph_edges_eq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Finset.card_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Nat.mul_comm]

omit [DecidableEq W] in
private lemma degree_le_degree_of_bergeCopy {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} (b : BergeCopy F H) (w : W) :
    F.degree w ≤ H.degree (b.toVert w) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, degree_def]
  have hinj : Set.InjOn
      (fun u : W ↦ if h : F.Adj w u then (b.toEdge ⟨s(w, u), F.mem_edgeSet.mpr h⟩).1 else ∅)
      (F.neighborFinset w) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have h₁ : F.Adj w u₁ := (SimpleGraph.mem_neighborFinset F w u₁).mp (Finset.mem_coe.mp hu₁)
    have h₂ : F.Adj w u₂ := (SimpleGraph.mem_neighborFinset F w u₂).mp (Finset.mem_coe.mp hu₂)
    dsimp only at hEq
    simp only [h₁, h₂, ↓reduceDIte] at hEq
    have hs := congrArg Subtype.val (b.toEdge.injective (Subtype.ext hEq))
    rcases Sym2.eq_iff.mp hs with ⟨_, hu⟩ | ⟨hw₂, _⟩
    · exact hu
    · exact absurd hw₂ h₂.ne
  refine Finset.card_le_card_of_injOn _ ?_ hinj
  intro u hu
  have hadj : F.Adj w u := (SimpleGraph.mem_neighborFinset F w u).mp (Finset.mem_coe.mp hu)
  dsimp only
  simp only [hadj, ↓reduceDIte]
  exact Finset.mem_coe.mpr (mem_incEdges_iff.mpr
    ⟨(b.toEdge _).2, b.mem_toEdge ⟨s(w, u), F.mem_edgeSet.mpr hadj⟩ (Sym2.mem_mk_left w u)⟩)

private lemma exists_adj_of_mem_edgeSet {V' : Type*} {G' : SimpleGraph V'} {w : V'}
    {e : G'.edgeSet} (hwe : w ∈ e.1) : ∃ u, G'.Adj w u ∧ e.1 = s(w, u) := by
  rcases e with ⟨s, hs⟩
  revert hs hwe
  refine Sym2.ind (fun u v huv hwuv ↦ ?_) s
  rcases Sym2.mem_iff.mp hwuv with rfl | rfl
  · exact ⟨v, huv, rfl⟩
  · exact ⟨u, huv.symm, Sym2.eq_swap⟩

private lemma hypergraph_degree_lt_of_notMem_S {n : ℕ} (hn : C.Z0Size ≤ n) (x : Fin n)
    (hx_not : ¬ ∃ w : {w : W // w ∉ C.R}, w.1 ∈ C.S ∧ embedG C hn w = x) :
    (C.hypergraph n hn).degree x < C.d := by
  by_cases hxZ0 : x.1 < C.Z0Size
  · rcases exists_embed_of_lt_Z0Size C hn hxZ0 with ⟨w, rfl⟩ | ⟨⟨e₀, l₀⟩, rfl⟩
    · have hwS : w.1 ∉ C.S := fun hw ↦ hx_not ⟨w, hw, rfl⟩
      have hwdeg : F.degree w.1 < C.d := by
        by_contra hle
        exact hwS ((C.mem_S_iff w.1).mpr ⟨by omega, w.2⟩)
      have hinc_sub : ((C.hypergraph n hn).incEdges (embedG C hn w)) ⊆
          (Finset.univ.filter (fun e : C.G.edgeSet ↦ w ∈ e.1)).image (expEdge C hn) := by
        intro f hf
        rcases mem_incEdges_iff.mp hf with ⟨hfH, hwf⟩
        rcases (mem_hypergraph_edges_iff C hn).mp hfH with ⟨e, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
        · refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          simp only [expEdge, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
            Sym2.mem_toFinset] at hwf
          rcases hwf with ⟨u, hu, huw⟩ | ⟨l, hl⟩
          · rwa [← (embedG C hn).injective huw]
          · have hl' : embedW C hn (e, l) = embedG C hn w := hl
            exact absurd hl'.symm (embedG_ne_embedW C hn w (e, l))
        · rcases Finset.mem_union.mp hwf with hpart | hP
          · exact absurd ((mem_Z0_iff C hn _).mpr (embedG_lt_Z0Size C hn w))
              (notMem_Z0_of_mem_part C hn hpart)
          · obtain ⟨u, huP, huEq⟩ := (mem_embedP_iff C hn).mp hP
            have hwu : u.1 = w.1 := congrArg Subtype.val ((embedG C hn).injective huEq)
            rw [hwu] at huP
            have hw_ge : C.d ≤ F.degree w.1 :=
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp (C.hP_sub j huP)).1).2
            exact absurd hw_ge (Nat.not_le_of_lt hwdeg)
      have hcard_inc : (C.hypergraph n hn).degree (embedG C hn w) ≤ C.G.degree w := by
        rw [degree_def]
        calc #((C.hypergraph n hn).incEdges (embedG C hn w))
            ≤ #((Finset.univ.filter (fun e : C.G.edgeSet ↦ w ∈ e.1)).image (expEdge C hn)) :=
              Finset.card_le_card hinc_sub
          _ ≤ #(Finset.univ.filter (fun e : C.G.edgeSet ↦ w ∈ e.1)) := Finset.card_image_le
          _ ≤ #(C.G.neighborFinset w) := by
              refine Finset.card_le_card_of_injOn
                (fun e ↦ if h : ∃ u, C.G.Adj w u ∧ e.1 = s(w, u) then h.choose else w) ?_ ?_
              · intro e he
                have hex := exists_adj_of_mem_edgeSet
                  (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
                dsimp only
                simp only [hex, ↓reduceDIte]
                exact Finset.mem_coe.mpr
                  ((SimpleGraph.mem_neighborFinset C.G w _).mpr hex.choose_spec.1)
              · intro e₁ he₁ e₂ he₂ hEq
                have hex₁ := exists_adj_of_mem_edgeSet
                  (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2
                have hex₂ := exists_adj_of_mem_edgeSet
                  (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2
                dsimp only at hEq
                simp only [hex₁, hex₂, ↓reduceDIte] at hEq
                exact Subtype.ext (hex₁.choose_spec.2.trans
                  (by rw [hEq]; exact hex₂.choose_spec.2.symm))
          _ = C.G.degree w := SimpleGraph.card_neighborFinset_eq_degree C.G w
      exact lt_of_le_of_lt (hcard_inc.trans (C.G_degree_le w)) hwdeg
    · have hinc_sub : (C.hypergraph n hn).incEdges (embedW C hn (e₀, l₀)) ⊆
          {expEdge C hn e₀} := by
        intro f hf
        rcases mem_incEdges_iff.mp hf with ⟨hfH, hwf⟩
        rcases (mem_hypergraph_edges_iff C hn).mp hfH with ⟨e, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
        · simp only [expEdge, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
            true_and] at hwf
          rcases hwf with ⟨w, _, hw⟩ | ⟨l, hl⟩
          · exact absurd hw (embedG_ne_embedW C hn w (e₀, l₀))
          · have he : e = e₀ := (Prod.ext_iff.mp ((embedW C hn).injective hl)).1
            rw [he, Finset.mem_singleton]
        · rcases Finset.mem_union.mp hwf with hpart | hP
          · exact absurd ((mem_Z0_iff C hn _).mpr (embedW_lt_Z0Size C hn (e₀, l₀)))
              (notMem_Z0_of_mem_part C hn hpart)
          · obtain ⟨w, _, hw⟩ := (mem_embedP_iff C hn).mp hP
            exact absurd hw (embedG_ne_embedW C hn w (e₀, l₀))
      have hle : (C.hypergraph n hn).degree (embedW C hn (e₀, l₀)) ≤ 1 := by
        rw [degree_def]
        exact (Finset.card_le_card hinc_sub).trans (by simp)
      have := C.hd
      omega
  · by_cases hxpart : ∃ i₀ : Fin (C.partCount n), x ∈ part C hn i₀
    · obtain ⟨i₀, hi₀⟩ := hxpart
      have hinc_sub : (C.hypergraph n hn).incEdges x ⊆
          (Finset.univ : Finset (Fin C.q)).image (fun j ↦ partEdge C hn (i₀, j)) := by
        intro f hf
        rcases mem_incEdges_iff.mp hf with ⟨hfH, hxf⟩
        rcases (mem_hypergraph_edges_iff C hn).mp hfH with ⟨e, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
        · exact absurd ((mem_Z0_iff C hn x).mp (subset_Z0_expEdge C hn e hxf)) hxZ0
        · rcases Finset.mem_union.mp hxf with hpart | hP
          · have hii₀ : i = i₀ := by
              have h1 := (partOf_eq_some_iff_mem_part C hn x i).mpr hpart
              have h2 := (partOf_eq_some_iff_mem_part C hn x i₀).mpr hi₀
              exact Option.some.inj (h1.symm.trans h2)
            subst hii₀
            exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
          · exact absurd ((mem_Z0_iff C hn x).mp (subset_Z0_embedP C hn j hP)) hxZ0
      have hle : (C.hypergraph n hn).degree x ≤ C.q := by
        rw [degree_def]
        exact (Finset.card_le_card hinc_sub).trans (Finset.card_image_le.trans (by simp))
      have := C.hd
      have := C.hq_le
      omega
    · have hinc_empty : (C.hypergraph n hn).incEdges x = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro f hf
        rcases mem_incEdges_iff.mp hf with ⟨hfH, hxf⟩
        rcases (mem_hypergraph_edges_iff C hn).mp hfH with ⟨e, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
        · exact hxZ0 ((mem_Z0_iff C hn x).mp (subset_Z0_expEdge C hn e hxf))
        · rcases Finset.mem_union.mp hxf with hpart | hP
          · exact hxpart ⟨i, hpart⟩
          · exact hxZ0 ((mem_Z0_iff C hn x).mp (subset_Z0_embedP C hn j hP))
      rw [degree_def, hinc_empty, Finset.card_empty]
      have := C.hd
      omega

/-- The initial hypergraph `H₀` (`C.hypergraph n hn`) is Berge-`F`-free. -/
theorem isBergeFree_hypergraph {n : ℕ} (hn : C.Z0Size ≤ n) :
    (C.hypergraph n hn).IsBergeFree F := by
  rw [isBergeFree_iff, containsBerge_iff]
  rintro ⟨b⟩
  let Hdeg : Finset (Fin n) :=
    Finset.univ.filter (fun x : Fin n ↦ C.d ≤ (C.hypergraph n hn).degree x)
  have hA_le : #C.A ≤ #Hdeg := by
    refine Finset.card_le_card_of_injOn b.toVert ?_ b.toVert.injective.injOn
    intro w hw
    have hwA : C.d ≤ F.degree w := (C.mem_A_iff w).mp (Finset.mem_coe.mp hw)
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hwA.trans (degree_le_degree_of_bergeCopy b w)⟩)
  have hex_of : ∀ x ∈ Hdeg, ∃ w : {w : W // w ∉ C.R}, w.1 ∈ C.S ∧ embedG C hn w = x := by
    intro x hx
    by_contra hnot
    exact absurd (Finset.mem_filter.mp hx).2
      (Nat.not_le_of_lt (hypergraph_degree_lt_of_notMem_S C hn x hnot))
  obtain ⟨v₀, _, _⟩ := C.hR_nonempty_inter
  have hH_le : #Hdeg ≤ #C.S := by
    refine Finset.card_le_card_of_injOn
      (fun x ↦ if h : ∃ w : {w : W // w ∉ C.R}, w.1 ∈ C.S ∧ embedG C hn w = x
        then h.choose.1 else v₀) ?_ ?_
    · intro x hx
      have hex := hex_of x (Finset.mem_coe.mp hx)
      dsimp only
      simp only [hex, ↓reduceDIte]
      exact Finset.mem_coe.mpr hex.choose_spec.1
    · intro x₁ hx₁ x₂ hx₂ hEq
      have hex₁ := hex_of x₁ (Finset.mem_coe.mp hx₁)
      have hex₂ := hex_of x₂ (Finset.mem_coe.mp hx₂)
      dsimp only at hEq
      simp only [hex₁, hex₂, ↓reduceDIte] at hEq
      have hsub : hex₁.choose = hex₂.choose := Subtype.ext hEq
      rw [← hex₁.choose_spec.2, ← hex₂.choose_spec.2, hsub]
  have := C.card_S_lt_card_A
  omega

/-- In any Berge-`F`-free extension `H ⊇ H₀`, the difference `H \ H₀` contains no Berge copy of
`F[R]` whose core vertices lie outside `Z` in pairwise distinct parts `B_i`. -/
theorem no_bergeCopy_sdiff {n : ℕ} (hn : C.Z0Size ≤ n) {H : UniformHypergraph k (Fin n)}
    (hsub : (C.hypergraph n hn).edges ⊆ H.edges) (hfree : H.IsBergeFree F) :
    ¬ ∃ b : BergeCopy (F.induce (C.R : Set W)) (H.sdiff (C.hypergraph n hn)),
      (∀ r, b.toVert r ∉ C.Z n hn) ∧ Function.Injective (C.partOf n hn ∘ b.toVert) := by
  classical
  rintro ⟨b, hbZ, hbinj⟩
  let toVertFun : W → Fin n := fun w ↦
    if hw : w ∈ C.R then b.toVert ⟨w, hw⟩ else embedG C hn ⟨w, hw⟩
  have htoVert_inj : Function.Injective toVertFun := by
    intro w₁ w₂ hEq
    dsimp only [toVertFun] at hEq
    by_cases h1 : w₁ ∈ C.R <;> by_cases h2 : w₂ ∈ C.R <;>
      simp only [h1, h2, ↓reduceDIte] at hEq
    · exact congrArg Subtype.val (b.toVert.injective hEq)
    · exact absurd (hEq ▸ (C.mem_Z_iff hn _).mpr (Or.inl (embedG_lt_Z0Size C hn ⟨w₂, h2⟩)))
        (hbZ ⟨w₁, h1⟩)
    · exact absurd (hEq.symm ▸ (C.mem_Z_iff hn _).mpr (Or.inl (embedG_lt_Z0Size C hn ⟨w₁, h1⟩)))
        (hbZ ⟨w₂, h2⟩)
    · exact congrArg Subtype.val ((embedG C hn).injective hEq)
  let toVert : W ↪ Fin n := ⟨toVertFun, htoVert_inj⟩
  have hR_lift : ∀ (e : F.edgeSet), (∀ w ∈ e.1, w ∈ C.R) →
      ∃ eR : (F.induce (C.R : Set W)).edgeSet, eR.1.map Subtype.val = e.1 := by
    rintro ⟨s, hs⟩ hmem
    revert hs hmem
    refine Sym2.ind (fun u v huv hmem ↦ ?_) s
    exact ⟨⟨s(⟨u, hmem u (Sym2.mem_mk_left u v)⟩, ⟨v, hmem v (Sym2.mem_mk_right u v)⟩), huv⟩, rfl⟩
  have hG_lift : ∀ (e : F.edgeSet), (∀ w ∈ e.1, w ∉ C.R) →
      ∃ eG : C.G.edgeSet, eG.1.map Subtype.val = e.1 := by
    rintro ⟨s, hs⟩ hmem
    revert hs hmem
    refine Sym2.ind (fun u v huv hmem ↦ ?_) s
    exact ⟨⟨s(⟨u, hmem u (Sym2.mem_mk_left u v)⟩, ⟨v, hmem v (Sym2.mem_mk_right u v)⟩), huv⟩, rfl⟩
  have hRG_split : ∀ (e : F.edgeSet),
      ¬ (∀ w ∈ e.1, w ∈ C.R) → ¬ (∀ w ∈ e.1, w ∉ C.R) →
      ∃ (v : C.R) (z : {w : W // w ∉ C.R}), F.Adj v.1 z.1 ∧ e.1 = s(v.1, z.1) := by
    rintro ⟨s, hs⟩ hnR hnG
    revert hs hnR hnG
    refine Sym2.ind (fun u v huv hnR hnG ↦ ?_) s
    by_cases hu : u ∈ C.R
    · have hv : v ∉ C.R := fun hv ↦ hnR fun w hw ↦ by
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
      exact ⟨⟨u, hu⟩, ⟨v, hv⟩, huv, rfl⟩
    · have hv : v ∈ C.R := by
        by_contra hv
        exact hnG fun w hw ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
      exact ⟨⟨v, hv⟩, ⟨u, hu⟩, huv.symm, Sym2.eq_swap⟩
  let rho (v : C.R) : ↥((F.neighborFinset v.1) \ C.R) ↪ Fin C.q :=
    Classical.choose ((hasSubsetMatching_iff _ _).mp (C.hmatch v))
  have hrho_spec : ∀ (v : C.R) (z : ↥((F.neighborFinset v.1) \ C.R)),
      z.1 ∈ C.P (rho v z) :=
    fun v ↦ Classical.choose_spec ((hasSubsetMatching_iff _ _).mp (C.hmatch v))
  let partIdx (v : C.R) : Fin (C.partCount n) :=
    Option.get (C.partOf n hn (b.toVert v))
      (Option.isSome_iff_ne_none.mpr fun hnone ↦
        hbZ v ((C.partOf_eq_none_iff hn (b.toVert v)).mp hnone))
  have hpartIdx_spec : ∀ (v : C.R), C.partOf n hn (b.toVert v) = some (partIdx v) :=
    fun v ↦ (Option.some_get _).symm
  let toEdgeFun (e : F.edgeSet) : H.edges :=
    if hR : ∀ w ∈ e.1, w ∈ C.R then
      let eR := Classical.choose (hR_lift e hR)
      ⟨(b.toEdge eR).1, edges_sdiff_subset H (C.hypergraph n hn) (b.toEdge eR).2⟩
    else if hG : ∀ w ∈ e.1, w ∉ C.R then
      let eG := Classical.choose (hG_lift e hG)
      ⟨expEdge C hn eG, hsub ((mem_hypergraph_edges_iff C hn).mpr (Or.inl ⟨eG, rfl⟩))⟩
    else
      let hmix := hRG_split e hR hG
      let v : C.R := hmix.choose
      let z : {w : W // w ∉ C.R} := hmix.choose_spec.choose
      have hadj : F.Adj v.1 z.1 := hmix.choose_spec.choose_spec.1
      let hzQ : z.1 ∈ (F.neighborFinset v.1) \ C.R :=
        Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset F v.1 z.1).mpr hadj, z.2⟩
      ⟨partEdge C hn (partIdx v, rho v ⟨z.1, hzQ⟩),
        hsub ((mem_hypergraph_edges_iff C hn).mpr
          (Or.inr ⟨(partIdx v, rho v ⟨z.1, hzQ⟩), rfl⟩))⟩
  have hmem_H0_of_not_R : ∀ (e : F.edgeSet), ¬ (∀ w ∈ e.1, w ∈ C.R) →
      (toEdgeFun e).1 ∈ (C.hypergraph n hn).edges := by
    intro e hnR
    dsimp only [toEdgeFun]
    rw [dite_eq_right_of_eq_false (eq_false hnR)]
    by_cases hG : ∀ w ∈ e.1, w ∉ C.R
    · rw [dite_eq_left_of_eq_true (eq_true hG)]
      exact (mem_hypergraph_edges_iff C hn).mpr (Or.inl ⟨_, rfl⟩)
    · rw [dite_eq_right_of_eq_false (eq_false hG)]
      exact (mem_hypergraph_edges_iff C hn).mpr (Or.inr ⟨_, rfl⟩)
  have htoEdge_inj : Function.Injective toEdgeFun := by
    intro e₁ e₂ hEq
    have hval := congrArg Subtype.val hEq
    by_cases hR₁ : ∀ w ∈ e₁.1, w ∈ C.R <;> by_cases hR₂ : ∀ w ∈ e₂.1, w ∈ C.R
    · dsimp only [toEdgeFun] at hval
      rw [dite_eq_left_of_eq_true (eq_true hR₁), dite_eq_left_of_eq_true (eq_true hR₂)] at hval
      have h12 : Classical.choose (hR_lift e₁ hR₁) = Classical.choose (hR_lift e₂ hR₂) :=
        b.toEdge.injective (Subtype.ext hval)
      have hm₁ := Classical.choose_spec (hR_lift e₁ hR₁)
      have hm₂ := Classical.choose_spec (hR_lift e₂ hR₂)
      exact Subtype.ext (hm₁.symm.trans (h12 ▸ hm₂))
    · have hnH₀ := (mem_sdiff_edges_iff.mp (b.toEdge (Classical.choose (hR_lift e₁ hR₁))).2).2
      dsimp only [toEdgeFun] at hval
      rw [dite_eq_left_of_eq_true (eq_true hR₁)] at hval
      rw [hval] at hnH₀
      exact absurd (hmem_H0_of_not_R e₂ hR₂) hnH₀
    · have hnH₀ := (mem_sdiff_edges_iff.mp (b.toEdge (Classical.choose (hR_lift e₂ hR₂))).2).2
      dsimp only [toEdgeFun] at hval
      rw [dite_eq_left_of_eq_true (eq_true hR₂)] at hval
      rw [← hval] at hnH₀
      exact absurd (hmem_H0_of_not_R e₁ hR₁) hnH₀
    · dsimp only [toEdgeFun] at hval
      rw [dite_eq_right_of_eq_false (eq_false hR₁),
        dite_eq_right_of_eq_false (eq_false hR₂)] at hval
      by_cases hG₁ : ∀ w ∈ e₁.1, w ∉ C.R <;> by_cases hG₂ : ∀ w ∈ e₂.1, w ∉ C.R
      · rw [dite_eq_left_of_eq_true (eq_true hG₁),
          dite_eq_left_of_eq_true (eq_true hG₂)] at hval
        have h12 := expEdge_injective C hn hval
        have hm₁ := Classical.choose_spec (hG_lift e₁ hG₁)
        have hm₂ := Classical.choose_spec (hG_lift e₂ hG₂)
        exact Subtype.ext (hm₁.symm.trans (h12 ▸ hm₂))
      · rw [dite_eq_left_of_eq_true (eq_true hG₁),
          dite_eq_right_of_eq_false (eq_false hG₂)] at hval
        exact absurd hval (expEdge_ne_partEdge C hn _ _)
      · rw [dite_eq_right_of_eq_false (eq_false hG₁),
          dite_eq_left_of_eq_true (eq_true hG₂)] at hval
        exact absurd hval.symm (expEdge_ne_partEdge C hn _ _)
      · rw [dite_eq_right_of_eq_false (eq_false hG₁),
          dite_eq_right_of_eq_false (eq_false hG₂)] at hval
        have hp := partEdge_injective C hn hval
        have hi : partIdx (hRG_split e₁ hR₁ hG₁).choose =
            partIdx (hRG_split e₂ hR₂ hG₂).choose := congrArg Prod.fst hp
        have hj := congrArg Prod.snd hp
        have hv : (hRG_split e₁ hR₁ hG₁).choose = (hRG_split e₂ hR₂ hG₂).choose := by
          apply hbinj
          change C.partOf n hn (b.toVert _) = C.partOf n hn (b.toVert _)
          rw [hpartIdx_spec, hpartIdx_spec, hi]
        have hz : (hRG_split e₁ hR₁ hG₁).choose_spec.choose.1 =
            (hRG_split e₂ hR₂ hG₂).choose_spec.choose.1 := by
          have hAux : ∀ (u₁ u₂ : C.R) (hu : u₁ = u₂)
              (a₁ : ↥(F.neighborFinset u₁.1 \ C.R))
              (a₂ : ↥(F.neighborFinset u₂.1 \ C.R)),
              rho u₁ a₁ = rho u₂ a₂ → a₁.1 = a₂.1 := by
            rintro u₁ _ rfl a₁ a₂ hEq'
            exact congrArg Subtype.val ((rho u₁).injective hEq')
          exact hAux _ _ hv _ _ hj
        have he₁ := (hRG_split e₁ hR₁ hG₁).choose_spec.choose_spec.2
        have he₂ := (hRG_split e₂ hR₂ hG₂).choose_spec.choose_spec.2
        have mk_eq : ∀ {a₁ a₂ b₁ b₂ : W}, a₁ = a₂ → b₁ = b₂ → s(a₁, b₁) = s(a₂, b₂) :=
          fun h1 h2 ↦ by rw [h1, h2]
        have hs_eq := mk_eq (congrArg Subtype.val hv) hz
        exact Subtype.ext (he₁.trans (hs_eq.trans he₂.symm))
  rw [isBergeFree_iff, containsBerge_iff] at hfree
  refine hfree ⟨⟨toVert, ⟨toEdgeFun, htoEdge_inj⟩, fun e w hw ↦ ?_⟩⟩
  change toVertFun w ∈ (toEdgeFun e).1
  dsimp only [toEdgeFun, toVertFun]
  by_cases hR : ∀ u ∈ e.1, u ∈ C.R
  · rw [dite_eq_left_of_eq_true (eq_true hR), dite_eq_left_of_eq_true (eq_true (hR w hw))]
    have hm := Classical.choose_spec (hR_lift e hR)
    have hwR : (⟨w, hR w hw⟩ : C.R) ∈ (Classical.choose (hR_lift e hR)).1 := by
      rcases Sym2.mem_map.mp (hm.symm ▸ hw) with ⟨u, hu, huw⟩
      have hu_eq : u = ⟨w, hR w hw⟩ := Subtype.ext huw
      exact hu_eq ▸ hu
    exact b.mem_toEdge (Classical.choose (hR_lift e hR)) hwR
  · by_cases hG : ∀ u ∈ e.1, u ∉ C.R
    · rw [dite_eq_right_of_eq_false (eq_false hR), dite_eq_left_of_eq_true (eq_true hG),
        dite_eq_right_of_eq_false (eq_false (hG w hw))]
      have hm := Classical.choose_spec (hG_lift e hG)
      have hwG : (⟨w, hG w hw⟩ : {u : W // u ∉ C.R}) ∈
          (Classical.choose (hG_lift e hG)).1.toFinset := by
        rw [Sym2.mem_toFinset]
        rcases Sym2.mem_map.mp (hm.symm ▸ hw) with ⟨u, hu, huw⟩
        have hu_eq : u = ⟨w, hG w hw⟩ := Subtype.ext huw
        exact hu_eq ▸ hu
      exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_, hwG, rfl⟩)
    · rw [dite_eq_right_of_eq_false (eq_false hR), dite_eq_right_of_eq_false (eq_false hG)]
      have he_eq := (hRG_split e hR hG).choose_spec.choose_spec.2
      have hw_cases : w = (hRG_split e hR hG).choose.1 ∨
          w = (hRG_split e hR hG).choose_spec.choose.1 :=
        Sym2.mem_iff.mp (he_eq ▸ hw)
      rcases hw_cases with rfl | rfl
      · rw [dite_eq_left_of_eq_true (eq_true (hRG_split e hR hG).choose.2)]
        have hbpart := (partOf_eq_some_iff_mem_part C hn _ _).mp
          (hpartIdx_spec (hRG_split e hR hG).choose)
        exact Finset.mem_union_left _ hbpart
      · rw [dite_eq_right_of_eq_false (eq_false (hRG_split e hR hG).choose_spec.choose.2)]
        refine Finset.mem_union_right _ ?_
        exact (mem_embedP_iff C hn).mpr
          ⟨(hRG_split e hR hG).choose_spec.choose, hrho_spec _ _, rfl⟩

/-- Every Berge-`F`-free extension `H ⊇ H₀` adds at most `C.gamma * n` edges outside `H₀`. -/
theorem card_edges_sdiff_le_of_isBergeFree_super {n : ℕ} (hn : C.Z0Size ≤ n)
    {H : UniformHypergraph k (Fin n)} (hsub : (C.hypergraph n hn).edges ⊆ H.edges)
    (hfree : H.IsBergeFree F) :
    #(H.sdiff (C.hypergraph n hn)).edges ≤ C.gamma * n := by
  have ha : ∀ i : Option (Fin (C.partCount n)),
      #(Finset.univ.filter (fun v : Fin n ↦ v ∉ C.Z n hn ∧ C.partOf n hn v = i)) ≤ C.a := by
    rintro (_ | i)
    · have hemp :
          Finset.univ.filter (fun v : Fin n ↦ v ∉ C.Z n hn ∧ C.partOf n hn v = none) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        have ⟨hvZ, hvn⟩ := (Finset.mem_filter.mp hv).2
        exact hvZ ((C.partOf_eq_none_iff hn v).mp hvn)
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
    · have hsub_part : Finset.univ.filter
          (fun v : Fin n ↦ v ∉ C.Z n hn ∧ C.partOf n hn v = some i) ⊆ part C hn i := by
        intro v hv
        exact (partOf_eq_some_iff_mem_part C hn v i).mp (Finset.mem_filter.mp hv).2.2
      exact (Finset.card_le_card hsub_part).trans_eq (card_part C hn i)
  have hbound := (H.sdiff (C.hypergraph n hn)).card_edges_le_of_not_exists_bergeCopy_outside
    (C.Z n hn) (C.partOf n hn) C.a ha (F.induce (C.R : Set W)) C.hR_acyclic
    (by have := C.hk; omega) (C.no_bergeCopy_sdiff hn hsub hfree)
  rw [Fintype.card_fin] at hbound
  have hRcard : Nat.card ↥(C.R : Set W) = #C.R := by
    rw [Nat.card_eq_fintype_card]
    simp
  have hZcard : #(C.Z n hn) + C.a * #C.R ≤ C.Z0Size + C.a - 1 + C.a * #C.R := by
    have hZ := C.card_Z_le hn
    have ha := C.one_le_a
    omega
  have hgamma : (#(C.Z n hn) + C.a * Nat.card ↥(C.R : Set W)).choose (k - 1) +
      Nat.card ↥(C.R : Set W) ≤ C.gamma := by
    rw [gamma_def, hRcard]
    exact Nat.add_le_add_right (Nat.choose_le_choose (k - 1) hZcard) #C.R
  exact hbound.trans (Nat.mul_le_mul_right n hgamma)

/-- Every Berge-`F`-free extension `H ⊇ H₀` on `Fin n` has at most
`(C.q + C.gamma) * n + Fintype.card C.G.edgeSet` hyperedges. -/
theorem card_edges_le_of_isBergeFree_super {n : ℕ} (hn : C.Z0Size ≤ n)
    {H : UniformHypergraph k (Fin n)} (hsub : (C.hypergraph n hn).edges ⊆ H.edges)
    (hfree : H.IsBergeFree F) :
    #H.edges ≤ (C.q + C.gamma) * n + Fintype.card C.G.edgeSet := by
  have hpart_le : C.partCount n ≤ n := by
    rw [partCount_def]
    exact (Nat.div_le_self (n - C.Z0Size) C.a).trans (Nat.sub_le n C.Z0Size)
  have hH0 : #(C.hypergraph n hn).edges ≤ C.q * n + Fintype.card C.G.edgeSet := by
    rw [C.card_edges_hypergraph hn]
    have hmul : C.q * C.partCount n ≤ C.q * n := Nat.mul_le_mul_left C.q hpart_le
    omega
  have hsdiff := C.card_edges_sdiff_le_of_isBergeFree_super hn hsub hfree
  have hsplit : #H.edges = #(C.hypergraph n hn).edges + #(H.sdiff (C.hypergraph n hn)).edges := by
    have hle := Finset.card_le_card hsub
    rw [edges_sdiff, Finset.card_sdiff_of_subset hsub]
    omega
  have hmul : C.q * n + C.gamma * n = (C.q + C.gamma) * n := by rw [Nat.add_mul]
  omega

/-- Inclusion-maximal Berge-`F`-free extension of `H₀`: for every `n ≥ C.Z0Size`, there exists a
Berge-`F`-saturated `k`-uniform hypergraph `H` on `Fin n` extending `H₀` with at most
`(C.q + C.gamma) * n + Fintype.card C.G.edgeSet` hyperedges. -/
theorem exists_isBergeSaturated_linear_bound {n : ℕ} (hn : C.Z0Size ≤ n) :
    ∃ H : UniformHypergraph k (Fin n),
      (C.hypergraph n hn).edges ⊆ H.edges ∧
      H.IsBergeSaturated F ∧
      #H.edges ≤ (C.q + C.gamma) * n + Fintype.card C.G.edgeSet := by
  obtain ⟨H, hsub, hsat⟩ :=
    exists_subset_isBergeSaturated_of_isBergeFree (C.isBergeFree_hypergraph hn)
  exact ⟨H, hsub, hsat,
    C.card_edges_le_of_isBergeFree_super hn hsub (isBergeSaturated_iff.mp hsat).1⟩

end LemmaConstruction

/-- Linear upper bound on `bergeSaturationNumber k n F` from an `InitialConstruction F k`. -/
theorem bergeSaturationNumber_isBigO_of_initialConstruction
    {W : Type*} [Fintype W] [DecidableEq W] {F : SimpleGraph W} [DecidableRel F.Adj]
    {k : ℕ} (C : InitialConstruction F k) :
    (fun n ↦ (bergeSaturationNumber k n F : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine bergeSaturationNumber_isBigO_of_extension_degeneracy (by have := C.hk; omega)
    F C.Z0Size C.q (Fintype.card C.G.edgeSet) C.gamma fun n hn ↦ ?_
  refine ⟨C.hypergraph n hn, C.isBergeFree_hypergraph hn, ?_,
    fun H hsub hfree ↦ C.card_edges_sdiff_le_of_isBergeFree_super hn hsub hfree⟩
  rw [C.card_edges_hypergraph hn]
  have hpart_le : C.partCount n ≤ n := by
    rw [partCount_def]
    exact (Nat.div_le_self (n - C.Z0Size) C.a).trans (Nat.sub_le n C.Z0Size)
  have hmul : C.q * C.partCount n ≤ C.q * n := Nat.mul_le_mul_left C.q hpart_le
  omega

end InitialConstruction

/-! ### 4. Concrete Twelve-Vertex Four-Uniform Example Witness -/

section ExampleWitness

/-- A `12`-vertex graph obtained from a clique `K₄` on `{0, 1, 2, 3}` by attaching two pendant
leaves to each clique vertex (`{4, 5}` at `0`, `{6, 7}` at `1`, `{8, 9}` at `2`, and `{10, 11}`
at `3`). -/
def exampleGraph : SimpleGraph (Fin 12) where
  Adj u v :=
    u ≠ v ∧
      ((u.1 < 4 ∧ v.1 < 4) ∨
       (u.1 < 4 ∧ (v.1 = 2 * u.1 + 4 ∨ v.1 = 2 * u.1 + 5)) ∨
       (v.1 < 4 ∧ (u.1 = 2 * v.1 + 4 ∨ u.1 = 2 * v.1 + 5)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hne, h1 | h2 | h3⟩
    · exact ⟨hne.symm, Or.inl ⟨h1.2, h1.1⟩⟩
    · exact ⟨hne.symm, Or.inr (Or.inr h2)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl h3)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Explicit adjacency characterization for `exampleGraph`. -/
@[simp]
theorem exampleGraph_adj_iff (u v : Fin 12) :
    exampleGraph.Adj u v ↔
      u ≠ v ∧ ((u.1 < 4 ∧ v.1 < 4) ∨
        (u.1 < 4 ∧ (v.1 = 2 * u.1 + 4 ∨ v.1 = 2 * u.1 + 5)) ∨
        (v.1 < 4 ∧ (u.1 = 2 * v.1 + 4 ∨ u.1 = 2 * v.1 + 5))) := by
  rfl

/-- Decidable adjacency for `exampleGraph`. -/
instance instDecidableRelExampleGraphAdj : DecidableRel exampleGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (exampleGraph_adj_iff u v).symm

/-- `exampleGraph` is nonempty (not equal to `⊥`). -/
theorem exampleGraph_ne_bot : exampleGraph ≠ ⊥ := by
  intro h
  have hadj : exampleGraph.Adj 0 1 := (exampleGraph_adj_iff 0 1).mpr (by decide)
  rw [h] at hadj
  exact hadj

private lemma exampleGraph_neighborFinset_eq (v : Fin 12) :
    exampleGraph.neighborFinset v =
      Finset.univ.filter (fun w : Fin 12 ↦
        v ≠ w ∧ ((v.1 < 4 ∧ w.1 < 4) ∨
          (v.1 < 4 ∧ (w.1 = 2 * v.1 + 4 ∨ w.1 = 2 * v.1 + 5)) ∨
          (w.1 < 4 ∧ (v.1 = 2 * w.1 + 4 ∨ v.1 = 2 * w.1 + 5)))) := by
  rw [SimpleGraph.neighborFinset_eq_filter]
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, exampleGraph_adj_iff]

private lemma exampleGraph_degree_eq (v : Fin 12) :
    exampleGraph.degree v = if v.1 < 4 then 5 else 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, exampleGraph_neighborFinset_eq]
  fin_cases v <;> decide

private lemma mem_exampleR_cases {u : Fin 12}
    (hu : u ∈ (({0, 4, 5} : Finset (Fin 12)) : Set (Fin 12))) :
    u = 0 ∨ u = 4 ∨ u = 5 := by
  simpa [Finset.mem_coe] using hu

private lemma exampleGraph_induce_acyclic :
    (exampleGraph.induce (({0, 4, 5} : Finset (Fin 12)) : Set (Fin 12))).IsAcyclic := by
  let f : (exampleGraph.induce (({0, 4, 5} : Finset (Fin 12)) : Set (Fin 12))) →g
      SimpleGraph.pathGraph 3 :=
    { toFun := fun v ↦ if v.1 = 4 then 0 else if v.1 = 0 then 1 else 2
      map_rel' := by
        rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
        change exampleGraph.Adj u v at huv
        rw [exampleGraph_adj_iff] at huv
        rcases mem_exampleR_cases hu with rfl | rfl | rfl <;>
          rcases mem_exampleR_cases hv with rfl | rfl | rfl <;>
          simp [SimpleGraph.pathGraph_adj] at huv ⊢ }
  have hinj : Function.Injective f := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ hEq
    rcases mem_exampleR_cases hu with rfl | rfl | rfl <;>
      rcases mem_exampleR_cases hv with rfl | rfl | rfl <;>
      simp [f] at hEq ⊢
  exact (SimpleGraph.isAcyclic_pathGraph 3).comap f hinj

/-- Concrete `InitialConstruction exampleGraph 4` with `d = 5`, `R = {0, 4, 5}`, `q = 3`,
`t = 2`, and `P = ![{1, 2}, {2, 3}, {1, 3}]`. -/
def exampleInitialConstruction : InitialConstruction exampleGraph 4 where
  hk := by omega
  d := 5
  hd := by omega
  R := {0, 4, 5}
  hR_nonempty_inter := ⟨0, by simp, by simp [exampleGraph_degree_eq]⟩
  hR_acyclic := exampleGraph_induce_acyclic
  hR_adj_S := by
    simp only [exampleGraph_degree_eq, exampleGraph_adj_iff]
    decide
  q := 3
  t := 2
  hq_pos := by omega
  hq_le := by omega
  ht_lt := by omega
  P := ![{1, 2}, {2, 3}, {1, 3}]
  hP_inj := by
    intro i j hEq
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact absurd hEq (by decide)
  hP_sub := by
    intro j
    simp only [exampleGraph_degree_eq]
    fin_cases j <;> decide
  hP_card := by
    intro j
    fin_cases j <;> decide
  hmatch := by
    rintro ⟨v, hv⟩
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · let Q0 : Finset (Fin 12) := {1, 2, 3}
      have hQ0 : (exampleGraph.neighborFinset 0) \ ({0, 4, 5} : Finset (Fin 12)) = Q0 := by
        rw [exampleGraph_neighborFinset_eq]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Q0]
        fin_cases x <;> decide
      rw [hQ0]
      let ρFun : ↥Q0 → Fin 3 := fun z ↦ if z.1 = 1 then 0 else if z.1 = 2 then 1 else 2
      have hρ_inj : Function.Injective ρFun := by
        rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ hEq
        have hc1 : z₁ = 1 ∨ z₁ = 2 ∨ z₁ = 3 := by simpa [Q0] using hz₁
        have hc2 : z₂ = 1 ∨ z₂ = 2 ∨ z₂ = 3 := by simpa [Q0] using hz₂
        rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;>
          simp [ρFun] at hEq ⊢
      refine (hasSubsetMatching_iff _ _).mpr ⟨⟨ρFun, hρ_inj⟩, fun ⟨z, hz⟩ ↦ ?_⟩
      have hc : z = 1 ∨ z = 2 ∨ z = 3 := by simpa [Q0] using hz
      rcases hc with rfl | rfl | rfl <;> simp [ρFun]
    · rcases Finset.mem_insert.mp hv' with rfl | hv''
      · have hQ4 : (exampleGraph.neighborFinset 4) \ ({0, 4, 5} : Finset (Fin 12)) = ∅ := by
          rw [exampleGraph_neighborFinset_eq]
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          fin_cases x <;> decide
        rw [hQ4]
        exact hasSubsetMatching_empty _
      · have hv5 : v = 5 := Finset.mem_singleton.mp hv''
        subst hv5
        have hQ5 : (exampleGraph.neighborFinset 5) \ ({0, 4, 5} : Finset (Fin 12)) = ∅ := by
          rw [exampleGraph_neighborFinset_eq]
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          fin_cases x <;> decide
        rw [hQ5]
        exact hasSubsetMatching_empty _

/-- Linear upper bound `sat_4(n, Berge-F) = O(n)` for the `12`-vertex graph `exampleGraph`. -/
theorem bergeSaturationNumber_exampleGraph_isBigO :
    (fun n ↦ (bergeSaturationNumber 4 n exampleGraph : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) :=
  exampleInitialConstruction.bergeSaturationNumber_isBigO_of_initialConstruction

end ExampleWitness

end Papers.arxiv_2610_11409
