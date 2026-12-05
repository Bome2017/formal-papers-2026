module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Rose McCarty, Yelena
   Yuditsky, "Biclique decompositions from Welzl orders", arXiv:2606.09785,
   https://arxiv.org/abs/2606.09785. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2606_09785.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.Bertrand
import Papers.arxiv_2606_09785.KollarRonyaiSzabo
import Papers.arxiv_2606_09785.WelzlOrders

/-!
# Zarankiewicz Problem and Biclique Cover Lower Bounds (Section 3.1)

Formalization of Section 3.1 of Cardinal–McCarty–Yuditsky (`main.tex:499-537`):
- `HasKstSubgraph`: containment of a complete bipartite subgraph `K_{s, t}`.
- **Lemma `lemma:sizeviaZarankiewicz`** (`card_edgeFinset_le_of_bicliqueCover_of_free`):
  every `K_{d, t}`-free graph (`d ≤ t`) with a biclique cover of size `s` has at most `t * s`
  edges.
- **Section 3.1 Corollary** (`card_edgeFinset_le_of_polyNeighborhoodComplexity_of_free`):
  every `n`-vertex `K_{t, t}`-free graph with `η_G(m) ≤ c * m ^ d` (`d > 1`) has at most
  `c' * t * n ^ (2 - 1 / d) * log n` edges.
- **Theorem `thm:LBZarankiewicz`** (`exists_bipartite_kstFree_many_edges`):
  Alon–Rónyai–Szabó projective norm graphs (`[alon1999norm]`), proved unconditionally from
  `kollar_ronyai_szabo_card_solutions_le`, `GaloisField`, `FiniteField.algebraMap_norm_eq_pow`,
  and Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`).
- **Theorem `thm:LB`** (`exists_polyNeighborhoodComplexity_bicliqueCover_lowerBound`):
  for every `d ≥ 1`, there exists `c : ℕ` and graphs on `n` vertices with `η_G(m) ≤ c * m ^ d`
  whose every biclique cover has size `Ω(n ^ (2 - 1 / d))`.
-/

namespace Papers.arxiv_2606_09785

public section

section Zarankiewicz

/-! ### 1. Complete Bipartite Subgraphs `K_{s, t}` -/

/-- A graph `G` contains a copy of `K_{s, t}` as a subgraph if there are disjoint vertex subsets
of cardinalities `s` and `t` with every cross-pair adjacent in `G` (`main.tex:502-507`). -/
def HasKstSubgraph {V : Type*} (G : SimpleGraph V) (s t : ℕ) : Prop :=
  ∃ (f : Fin s ↪ V) (g : Fin t ↪ V),
    Disjoint (Set.range f) (Set.range g) ∧ ∀ (i : Fin s) (j : Fin t), G.Adj (f i) (g j)

/-- Characterization of `HasKstSubgraph` via disjoint vertex embeddings. -/
theorem hasKstSubgraph_iff {V : Type*} (G : SimpleGraph V) (s t : ℕ) :
    HasKstSubgraph G s t ↔
      ∃ (f : Fin s ↪ V) (g : Fin t ↪ V),
        Disjoint (Set.range f) (Set.range g) ∧ ∀ (i : Fin s) (j : Fin t), G.Adj (f i) (g j) :=
  Iff.rfl

/-- Symmetry of `K_{s, t}` containment. -/
theorem HasKstSubgraph.symm {V : Type*} {G : SimpleGraph V} {s t : ℕ}
    (h : HasKstSubgraph G s t) : HasKstSubgraph G t s := by
  obtain ⟨f, g, hdisj, hadj⟩ := h
  exact ⟨g, f, hdisj.symm, fun j i ↦ (hadj i j).symm⟩

/-- Monotonicity of `K_{s, t}` containment in `(s, t)`. -/
theorem HasKstSubgraph.mono {V : Type*} {G : SimpleGraph V} {s s' t t' : ℕ}
    (hs : s' ≤ s) (ht : t' ≤ t) (h : HasKstSubgraph G s t) : HasKstSubgraph G s' t' := by
  obtain ⟨f, g, hdisj, hadj⟩ := h
  let f' : Fin s' ↪ V := (Fin.castLEEmb hs).trans f
  let g' : Fin t' ↪ V := (Fin.castLEEmb ht).trans g
  refine ⟨f', g', ?_, fun i j ↦ hadj (Fin.castLE hs i) (Fin.castLE ht j)⟩
  refine hdisj.mono ?_ ?_
  · rintro v ⟨i, rfl⟩; exact ⟨Fin.castLE hs i, rfl⟩
  · rintro v ⟨j, rfl⟩; exact ⟨Fin.castLE ht j, rfl⟩

private lemma exists_fin_embedding_into_finset {V : Type*} {S : Finset V} {k : ℕ}
    (hk : k ≤ S.card) : ∃ f : Fin k ↪ V, ∀ i : Fin k, f i ∈ S := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hk
  let e : Fin k ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  refine ⟨⟨fun i ↦ (e i).1, fun i j h ↦ e.injective (Subtype.ext h)⟩, fun i ↦ hTS (e i).2⟩

/-! ### 2. Lemma `lemma:sizeviaZarankiewicz` and Section 3.1 Corollary -/

private lemma biclique_size_eq {V : Type*} {G : SimpleGraph V} (B : Biclique G) :
    B.size = B.left.card + B.right.card := by
  classical
  rw [← B.card_vertices]
  have hEq : B.vertices = B.left ∪ B.right := by ext v; simp
  rw [hEq, Finset.card_union_of_disjoint B.disjoint]

/-- Each biclique `B` in a `K_{d, t}`-free graph (`d ≤ t`) has at most `t * B.size` pairs
`(u, v) ∈ B.left ×ˢ B.right`. -/
private lemma biclique_prod_card_le_of_not_hasKst {V : Type*} {G : SimpleGraph V} {d t : ℕ}
    (hdt : d ≤ t) (hfree : ¬ HasKstSubgraph G d t) (B : Biclique G) :
    B.left.card * B.right.card ≤ t * B.size := by
  have hlt : B.left.card < d ∨ B.right.card < t := by
    by_contra hnot
    push Not at hnot
    obtain ⟨hL, hR⟩ := hnot
    obtain ⟨f, hf⟩ := exists_fin_embedding_into_finset hL
    obtain ⟨g, hg⟩ := exists_fin_embedding_into_finset hR
    refine hfree ⟨f, g, ?_, fun i j ↦ B.adj _ (hf i) _ (hg j)⟩
    rw [Set.disjoint_left]
    rintro v ⟨i, rfl⟩ ⟨j, hj⟩
    exact Finset.disjoint_left.mp B.disjoint (hf i) (hj ▸ hg j)
  rcases hlt with hL | hR
  · have hLt : B.left.card ≤ t := by omega
    calc B.left.card * B.right.card ≤ t * B.right.card := Nat.mul_le_mul_right _ hLt
      _ ≤ t * (B.left.card + B.right.card) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      _ = t * B.size := by rw [biclique_size_eq]
  · have hRt : B.right.card ≤ t := by omega
    calc B.left.card * B.right.card ≤ B.left.card * t := Nat.mul_le_mul_left _ hRt
      _ = t * B.left.card := Nat.mul_comm _ _
      _ ≤ t * (B.left.card + B.right.card) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      _ = t * B.size := by rw [biclique_size_eq]

private def bicliqueCoversSym2 {V : Type*} {G : SimpleGraph V} (B : Biclique G) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v ↦ B.CoversEdge u v,
    fun _ _ ↦ propext ⟨B.coversEdge_symm, B.coversEdge_symm⟩⟩

/-- The number of edges of `G` covered by a single biclique `B` is at most
`B.left.card * B.right.card`. -/
private lemma card_edges_covered_by_biclique_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : Biclique G)
    [DecidablePred (bicliqueCoversSym2 B)] :
    (G.edgeFinset.filter fun e : Sym2 V ↦ bicliqueCoversSym2 B e).card ≤
      B.left.card * B.right.card := by
  classical
  let S := G.edgeFinset.filter fun e : Sym2 V ↦ bicliqueCoversSym2 B e
  have hsub : S ⊆ (B.left ×ˢ B.right).image (fun p : V × V ↦ s(p.1, p.2)) := by
    intro e he
    have hcov : bicliqueCoversSym2 B e := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ u v =>
      simp only [bicliqueCoversSym2, Sym2.lift_mk] at hcov
      rcases (B.coversEdge_iff u v).mp hcov with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
      · exact Finset.mem_image.mpr
          ⟨(v, u), Finset.mem_product.mpr ⟨hv, hu⟩, Sym2.eq_swap⟩
  calc S.card ≤ ((B.left ×ˢ B.right).image (fun p : V × V ↦ s(p.1, p.2))).card :=
        Finset.card_le_card hsub
    _ ≤ (B.left ×ˢ B.right).card := Finset.card_image_le
    _ = B.left.card * B.right.card := Finset.card_product _ _

/-- **Lemma `lemma:sizeviaZarankiewicz`** (`main.tex:505-507`):
if `G` contains no `K_{d, t}` subgraph (`d ≤ t`) and has a biclique cover `ℬ` of size
`s = bicliqueCoverSize ℬ`, then `|E(G)| ≤ t * s`. -/
theorem card_edgeFinset_le_of_bicliqueCover_of_free {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d t : ℕ} (hdt : d ≤ t)
    (hfree : ¬ HasKstSubgraph G d t) {ℬ : List (Biclique G)} (hcov : IsBicliqueCover ℬ) :
    G.edgeFinset.card ≤ t * bicliqueCoverSize ℬ := by
  classical
  have hstep : ∀ (L : List (Biclique G)) (E : Finset (Sym2 V)),
      E ⊆ G.edgeFinset → (∀ e ∈ E, ∃ B ∈ L, bicliqueCoversSym2 B e) →
      E.card ≤ t * bicliqueCoverSize L := by
    intro L
    induction L with
    | nil =>
      intro E _ hE
      have hEmp : E = ∅ := by
        ext e; simp only [Finset.notMem_empty, iff_false]
        intro he; obtain ⟨B, hB, _⟩ := hE e he; exact List.not_mem_nil hB
      simp [hEmp]
    | cons B rest ih =>
      intro E hEG hE
      let E₁ := E.filter fun e ↦ bicliqueCoversSym2 B e
      let E₂ := E.filter fun e ↦ ¬ bicliqueCoversSym2 B e
      have hcard_eq : E.card = E₁.card + E₂.card :=
        (Finset.card_filter_add_card_filter_not (s := E) (p := fun e ↦ bicliqueCoversSym2 B e)).symm
      have hE₁_le : E₁.card ≤ t * B.size := by
        have hsub : E₁ ⊆ G.edgeFinset.filter (fun e ↦ bicliqueCoversSym2 B e) :=
          Finset.filter_subset_filter _ hEG
        calc E₁.card ≤ (G.edgeFinset.filter (fun e ↦ bicliqueCoversSym2 B e)).card :=
              Finset.card_le_card hsub
          _ ≤ B.left.card * B.right.card := card_edges_covered_by_biclique_le B
          _ ≤ t * B.size := biclique_prod_card_le_of_not_hasKst hdt hfree B
      have hE₂_le : E₂.card ≤ t * bicliqueCoverSize rest := by
        refine ih E₂ ((Finset.filter_subset _ E).trans hEG) fun e he ↦ ?_
        have ⟨heE, hnotB⟩ := Finset.mem_filter.mp he
        obtain ⟨B', hB'mem, hB'cov⟩ := hE e heE
        rcases List.mem_cons.mp hB'mem with rfl | hrest
        · exact absurd hB'cov hnotB
        · exact ⟨B', hrest, hB'cov⟩
      rw [hcard_eq, bicliqueCoverSize_cons, mul_add]
      exact Nat.add_le_add hE₁_le hE₂_le
  refine hstep ℬ G.edgeFinset Finset.Subset.rfl fun e he ↦ ?_
  have hadj : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨B, hB, hBcov⟩ := (isBicliqueCover_iff ℬ).mp hcov (G.mem_edgeSet.mp hadj)
    exact ⟨B, hB, by simpa [bicliqueCoversSym2] using hBcov⟩

/-- **Section 3.1 Corollary** (`main.tex:514-518`):
for any real numbers `c > 0` and `d > 1`, there exists `c' > 0` such that every `n`-vertex graph
(`n ≥ 2`) with neighborhood complexity `η_G(m) ≤ c * m ^ d` and no `K_{t, t}` subgraph has at most
`c' * t * n ^ (2 - 1 / d) * log n` edges. -/
theorem card_edgeFinset_le_of_polyNeighborhoodComplexity_of_free {c d : ℝ} (hc : 0 < c)
    (hd : 1 < d) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (t : ℕ), 2 ≤ Fintype.card V → HasPolyNeighborhoodComplexity G c d →
      ¬ HasKstSubgraph G t t →
      (G.edgeFinset.card : ℝ) ≤
        c' * (t : ℝ) * (Fintype.card V : ℝ) ^ (2 - 1 / d) * Real.log (Fintype.card V : ℝ) := by
  obtain ⟨c', hc', hdecomp⟩ := exists_bicliqueDecomp_of_polyNeighborhoodComplexity hc hd
  refine ⟨c', hc', fun {V} _ G _ t hn hpoly hfree ↦ ?_⟩
  classical
  obtain ⟨ℬ, hdec, _, hsize⟩ := hdecomp G hn hpoly
  have hedge : (G.edgeFinset.card : ℝ) ≤ (t : ℝ) * (bicliqueCoverSize ℬ : ℝ) := by
    exact_mod_cast card_edgeFinset_le_of_bicliqueCover_of_free le_rfl hfree hdec.isBicliqueCover
  calc (G.edgeFinset.card : ℝ) ≤ (t : ℝ) * (bicliqueCoverSize ℬ : ℝ) := hedge
    _ ≤ (t : ℝ) * (c' * (Fintype.card V : ℝ) ^ (2 - 1 / d) * Real.log (Fintype.card V : ℝ)) :=
        mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg t)
    _ = c' * (t : ℝ) * (Fintype.card V : ℝ) ^ (2 - 1 / d) * Real.log (Fintype.card V : ℝ) := by
        ring

/-! ### 3. Alon–Rónyai–Szabó Projective Norm Graphs (`thm:LBZarankiewicz`) -/

private lemma geom_sum_mul_sub_one (p m : ℕ) (hp : 1 ≤ p) :
    (p - 1) * (∑ j ∈ Finset.range m, p ^ j) = p ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
    have h2 : (p - 1) * p ^ m = p ^ (m + 1) - p ^ m := by
      rw [Nat.sub_mul, one_mul, pow_succ']
    rw [h2]
    have h3 : p ^ m ≤ p ^ (m + 1) := by
      rw [pow_succ']
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega

private lemma norm_eq_prod_frobenius (p m : ℕ) [hp : Fact p.Prime] (hm : 1 ≤ m)
    (x : GaloisField p m) :
    algebraMap (ZMod p) (GaloisField p m) (Algebra.norm (ZMod p) x) =
      ∏ j : Fin m, x ^ (p ^ j.1) := by
  rw [FiniteField.algebraMap_norm_eq_pow]
  have hcardK : Nat.card (GaloisField p m) = p ^ m := GaloisField.card p m (by omega)
  have hcardZ : Nat.card (ZMod p) = p := Nat.card_zmod p
  have hp2 : 2 ≤ p := hp.out.two_le
  have hdiv : (p ^ m - 1) / (p - 1) = ∑ j ∈ Finset.range m, p ^ j := by
    rw [← geom_sum_mul_sub_one p m (by omega), Nat.mul_div_cancel_left _ (by omega)]
  rw [hcardK, hcardZ, hdiv,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ p ^ j) m, Finset.prod_pow_eq_pow_sum]

private lemma norm_eq_zero_iff_galois (p m : ℕ) [hp : Fact p.Prime] (hm : 1 ≤ m)
    (x : GaloisField p m) :
    Algebra.norm (ZMod p) x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 := norm_eq_prod_frobenius p m hm x
    rw [h, map_zero] at h1
    have h0 : (∏ j : Fin m, x ^ (p ^ j.1)) = 0 := h1.symm
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp h0
    by_contra hne
    exact pow_ne_zero _ hne hj
  · rintro rfl
    have h1 := norm_eq_prod_frobenius p m hm 0
    have hzero : (∏ j : Fin m, (0 : GaloisField p m) ^ (p ^ j.1)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by simp)
    rw [hzero] at h1
    exact (map_eq_zero_iff (algebraMap (ZMod p) (GaloisField p m))
      (algebraMap (ZMod p) (GaloisField p m)).injective).mp h1

/-- The bipartite Alon–Rónyai–Szabó projective norm graph on `(K × (ZMod p)ˣ) ⊕ (K × (ZMod p)ˣ)`
where `K = GaloisField p (d - 1)` (`main.tex:523-525`, `[alon1999norm]`). -/
private noncomputable def projNormGraph (p d : ℕ) [Fact p.Prime] :
    SimpleGraph ((GaloisField p (d - 1) × (ZMod p)ˣ) ⊕ (GaloisField p (d - 1) × (ZMod p)ˣ)) where
  Adj u v :=
    match u, v with
    | Sum.inl (x, α), Sum.inr (y, β) =>
        Algebra.norm (ZMod p) (x + y) = (α : ZMod p) * (β : ZMod p)
    | Sum.inr (y, β), Sum.inl (x, α) =>
        Algebra.norm (ZMod p) (x + y) = (α : ZMod p) * (β : ZMod p)
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

private lemma projNormGraph_card_edges (p d : ℕ) [hp : Fact p.Prime] (hd : 2 ≤ d)
    [Fintype (GaloisField p (d - 1))] [DecidableRel (projNormGraph p d).Adj] :
    (projNormGraph p d).edgeFinset.card = p ^ (d - 1) * (p - 1) * (p ^ (d - 1) - 1) := by
  classical
  let G := projNormGraph p d
  change G.edgeFinset.card = _
  let K := GaloisField p (d - 1)
  let P := K × (ZMod p)ˣ
  have hm : 1 ≤ d - 1 := by omega
  let validTriples : Finset (P × K) := Finset.univ.filter fun q ↦ q.1.1 + q.2 ≠ 0
  let mkEdge (q : P × K) : Sym2 (P ⊕ P) :=
    if h : q.1.1 + q.2 ≠ 0 then
      let nrm : (ZMod p)ˣ :=
        Units.mk0 (Algebra.norm (ZMod p) (q.1.1 + q.2))
          (fun h0 ↦ h ((norm_eq_zero_iff_galois p (d - 1) hm _).mp h0))
      s(Sum.inl q.1, Sum.inr (q.2, q.1.2⁻¹ * nrm))
    else s(Sum.inl q.1, Sum.inl q.1)
  have hbij : validTriples.card = G.edgeFinset.card := by
    refine Finset.card_bij (fun q _ ↦ mkEdge q) ?_ ?_ ?_
    · intro q hq
      have hne : q.1.1 + q.2 ≠ 0 := (Finset.mem_filter.mp hq).2
      dsimp only [mkEdge]
      rw [dite_eq_left hne, G.mem_edgeFinset, G.mem_edgeSet]
      change Algebra.norm (ZMod p) (q.1.1 + q.2) =
        (q.1.2 : ZMod p) * ((q.1.2⁻¹ * Units.mk0 (Algebra.norm (ZMod p) (q.1.1 + q.2)) _) : ZMod p)
      rw [Units.val_inv_eq_inv_val, Units.val_mk0, ← mul_assoc,
        mul_inv_cancel₀ q.1.2.ne_zero, one_mul]
    · intro q₁ hq₁ q₂ hq₂ hEq
      have hne₁ : q₁.1.1 + q₁.2 ≠ 0 := (Finset.mem_filter.mp hq₁).2
      have hne₂ : q₂.1.1 + q₂.2 ≠ 0 := (Finset.mem_filter.mp hq₂).2
      dsimp only [mkEdge] at hEq
      rw [dite_eq_left hne₁, dite_eq_left hne₂] at hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · have h1' : q₁.1 = q₂.1 := Sum.inl.inj h1
        have h2' : q₁.2 = q₂.2 := congrArg Prod.fst (Sum.inr.inj h2)
        exact Prod.ext h1' h2'
      · exact False.elim (Sum.inl_ne_inr h1)
    · intro e he
      have hadj := G.mem_edgeFinset.mp he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := G.mem_edgeSet.mp hadj
        cases u with
        | inl p₁ =>
          cases v with
          | inl _ => exact False.elim huv
          | inr p₂ =>
            have hnorm : Algebra.norm (ZMod p) (p₁.1 + p₂.1) = (p₁.2 : ZMod p) * (p₂.2 : ZMod p) :=
              huv
            have hne : p₁.1 + p₂.1 ≠ 0 := by
              intro h0
              have h0' : Algebra.norm (ZMod p) (p₁.1 + p₂.1) = 0 :=
                (norm_eq_zero_iff_galois p (d - 1) hm _).mpr h0
              rw [h0'] at hnorm
              exact mul_ne_zero p₁.2.ne_zero p₂.2.ne_zero hnorm.symm
            refine ⟨(p₁, p₂.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, ?_⟩
            dsimp only [mkEdge]
            rw [dite_eq_left hne]
            have hβ : p₁.2⁻¹ * Units.mk0 (Algebra.norm (ZMod p) (p₁.1 + p₂.1))
                (fun h0 ↦ hne ((norm_eq_zero_iff_galois p (d - 1) hm _).mp h0)) = p₂.2 := by
              apply Units.ext
              simp [hnorm]
            have hp₂_eq : (p₂.1, p₁.2⁻¹ * Units.mk0 (Algebra.norm (ZMod p) (p₁.1 + p₂.1))
                (fun h0 ↦ hne ((norm_eq_zero_iff_galois p (d - 1) hm _).mp h0))) = p₂ :=
              Prod.ext rfl hβ
            rw [hp₂_eq]
        | inr p₂ =>
          cases v with
          | inl p₁ =>
            have hnorm : Algebra.norm (ZMod p) (p₁.1 + p₂.1) = (p₁.2 : ZMod p) * (p₂.2 : ZMod p) :=
              huv
            have hne : p₁.1 + p₂.1 ≠ 0 := by
              intro h0
              have h0' : Algebra.norm (ZMod p) (p₁.1 + p₂.1) = 0 :=
                (norm_eq_zero_iff_galois p (d - 1) hm _).mpr h0
              rw [h0'] at hnorm
              exact mul_ne_zero p₁.2.ne_zero p₂.2.ne_zero hnorm.symm
            refine ⟨(p₁, p₂.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, ?_⟩
            dsimp only [mkEdge]
            rw [dite_eq_left hne, Sym2.eq_swap]
            have hβ : p₁.2⁻¹ * Units.mk0 (Algebra.norm (ZMod p) (p₁.1 + p₂.1))
                (fun h0 ↦ hne ((norm_eq_zero_iff_galois p (d - 1) hm _).mp h0)) = p₂.2 := by
              apply Units.ext
              simp [hnorm]
            have hp₂_eq : (p₂.1, p₁.2⁻¹ * Units.mk0 (Algebra.norm (ZMod p) (p₁.1 + p₂.1))
                (fun h0 ↦ hne ((norm_eq_zero_iff_galois p (d - 1) hm _).mp h0))) = p₂ :=
              Prod.ext rfl hβ
            rw [hp₂_eq]
          | inr _ => exact False.elim huv
  rw [← hbij]
  have hcardK : Fintype.card K = p ^ (d - 1) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p (d - 1) (by omega)
  have hcardU : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  have hcount : validTriples.card = Fintype.card P * (Fintype.card K - 1) := by
    have hsplit : validTriples =
        (Finset.univ : Finset P).biUnion fun u ↦
          ((Finset.univ : Finset K).erase (-u.1)).image fun y ↦ (u, y) := by
      ext ⟨u, y⟩
      simp only [validTriples, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_erase]
      constructor
      · intro hne
        exact ⟨u, y, ⟨fun hEq ↦ hne (by rw [hEq, add_neg_cancel]), trivial⟩, rfl⟩
      · rintro ⟨u', y', ⟨hy', _⟩, hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        intro h0
        exact hy' (eq_neg_of_add_eq_zero_right h0)
    rw [hsplit, Finset.card_biUnion]
    · simp only [Finset.card_image_of_injective _ (fun y₁ y₂ h ↦ (Prod.mk.inj h).2),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.sum_const,
        smul_eq_mul]
    · intro u₁ _ u₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2
      exact hne (Prod.mk.inj hEq).1.symm
  rw [hcount, Fintype.card_prod, hcardK, hcardU]

private lemma projNormGraph_not_hasKst (p d : ℕ) [hp : Fact p.Prime] (hd : 2 ≤ d) :
    ¬ HasKstSubgraph (projNormGraph p d) d ((d - 1).factorial + 1) := by
  classical
  let m := d - 1
  have hm : 1 ≤ m := by omega
  let K := GaloisField p m
  let P := K × (ZMod p)ˣ
  rintro ⟨f, g, _, hadj⟩
  have h0d : 0 < d := by omega
  have hex_parts : ∃ (y : Fin d ↪ P) (x : Fin (m.factorial + 1) ↪ P),
      ∀ (i : Fin d) (k : Fin (m.factorial + 1)),
        Algebra.norm (ZMod p) ((x k).1 + (y i).1) = ((x k).2 : ZMod p) * ((y i).2 : ZMod p) := by
    cases hf0 : f ⟨0, h0d⟩ with
    | inl p₀ =>
      have hg_inr : ∀ k : Fin (m.factorial + 1), ∃ q : P, g k = Sum.inr q := fun k ↦ by
        have h := hadj ⟨0, h0d⟩ k
        rw [hf0] at h
        cases hgk : g k with
        | inl _ => rw [hgk] at h; exact False.elim h
        | inr q => exact ⟨q, rfl⟩
      choose x hx using hg_inr
      have hf_inl : ∀ i : Fin d, ∃ q : P, f i = Sum.inl q := fun i ↦ by
        have h := hadj i ⟨0, Nat.succ_pos _⟩
        rw [hx ⟨0, Nat.succ_pos _⟩] at h
        cases hfi : f i with
        | inl q => exact ⟨q, rfl⟩
        | inr _ => rw [hfi] at h; exact False.elim h
      choose y hy using hf_inl
      refine ⟨⟨y, fun i₁ i₂ h ↦ f.injective (by rw [hy i₁, hy i₂, h])⟩,
        ⟨x, fun k₁ k₂ h ↦ g.injective (by rw [hx k₁, hx k₂, h])⟩, fun i k ↦ ?_⟩
      have h := hadj i k
      rw [hy i, hx k] at h
      change Algebra.norm (ZMod p) ((y i).1 + (x k).1) =
        ((y i).2 : ZMod p) * ((x k).2 : ZMod p) at h
      change Algebra.norm (ZMod p) ((x k).1 + (y i).1) =
        ((x k).2 : ZMod p) * ((y i).2 : ZMod p)
      rw [add_comm (x k).1 (y i).1, mul_comm ((x k).2 : ZMod p) ((y i).2 : ZMod p)]
      exact h
    | inr p₀ =>
      have hg_inl : ∀ k : Fin (m.factorial + 1), ∃ q : P, g k = Sum.inl q := fun k ↦ by
        have h := hadj ⟨0, h0d⟩ k
        rw [hf0] at h
        cases hgk : g k with
        | inl q => exact ⟨q, rfl⟩
        | inr _ => rw [hgk] at h; exact False.elim h
      choose x hx using hg_inl
      have hf_inr : ∀ i : Fin d, ∃ q : P, f i = Sum.inr q := fun i ↦ by
        have h := hadj i ⟨0, Nat.succ_pos _⟩
        rw [hx ⟨0, Nat.succ_pos _⟩] at h
        cases hfi : f i with
        | inl _ => rw [hfi] at h; exact False.elim h
        | inr q => exact ⟨q, rfl⟩
      choose y hy using hf_inr
      refine ⟨⟨y, fun i₁ i₂ h ↦ f.injective (by rw [hy i₁, hy i₂, h])⟩,
        ⟨x, fun k₁ k₂ h ↦ g.injective (by rw [hx k₁, hx k₂, h])⟩, fun i k ↦ ?_⟩
      have h := hadj i k
      rw [hy i, hx k] at h
      exact h
  obtain ⟨y, x, hnorm⟩ := hex_parts
  have hy_inj : Function.Injective (fun i : Fin d ↦ (y i).1) := by
    intro i₁ i₂ hEq
    dsimp only at hEq
    have h0 := hnorm i₁ ⟨0, Nat.succ_pos _⟩
    have h1 := hnorm i₂ ⟨0, Nat.succ_pos _⟩
    rw [hEq] at h0
    have hmul : ((x ⟨0, Nat.succ_pos _⟩).2 : ZMod p) * ((y i₁).2 : ZMod p) =
        ((x ⟨0, Nat.succ_pos _⟩).2 : ZMod p) * ((y i₂).2 : ZMod p) := h0.symm.trans h1
    have hβ : (y i₁).2 = (y i₂).2 :=
      Units.ext (mul_left_cancel₀ (x ⟨0, Nat.succ_pos _⟩).2.ne_zero hmul)
    exact y.injective (Prod.ext hEq hβ)
  have hx_inj : Function.Injective (fun k : Fin (m.factorial + 1) ↦ (x k).1) := by
    intro k₁ k₂ hEq
    dsimp only at hEq
    have h0 := hnorm ⟨0, h0d⟩ k₁
    have h1 := hnorm ⟨0, h0d⟩ k₂
    rw [hEq] at h0
    have hmul : ((x k₁).2 : ZMod p) * ((y ⟨0, h0d⟩).2 : ZMod p) =
        ((x k₂).2 : ZMod p) * ((y ⟨0, h0d⟩).2 : ZMod p) := h0.symm.trans h1
    have hα : (x k₁).2 = (x k₂).2 :=
      Units.ext (mul_right_cancel₀ (y ⟨0, h0d⟩).2.ne_zero hmul)
    exact x.injective (Prod.ext hEq hα)
  let iLast : Fin d := ⟨m, by omega⟩
  let yLast : K := (y iLast).1
  let βLast : (ZMod p)ˣ := (y iLast).2
  let y' : Fin m → K := fun i ↦ (y ⟨i.1, by omega⟩).1
  let β' : Fin m → (ZMod p)ˣ := fun i ↦ (y ⟨i.1, by omega⟩).2
  have hy'_ne : ∀ i : Fin m, y' i - yLast ≠ 0 := fun i h0 ↦ by
    have hEq := hy_inj (sub_eq_zero.mp h0)
    have hval := congrArg Fin.val hEq
    dsimp only [iLast] at hval
    omega
  have hy'_inj : Function.Injective y' := fun i₁ i₂ h ↦ by
    have hEq : (⟨i₁.1, by omega⟩ : Fin d) = ⟨i₂.1, by omega⟩ := hy_inj h
    exact Fin.ext (congrArg (fun a : Fin d ↦ a.1) hEq)
  let c : Fin m → K := fun i ↦ (y' i - yLast)⁻¹
  have hc_inj : Function.Injective c := fun i₁ i₂ h ↦ by
    have hsub : y' i₁ - yLast = y' i₂ - yLast := inv_injective h
    exact hy'_inj (sub_left_inj.mp hsub)
  have hxLast_ne : ∀ k : Fin (m.factorial + 1), (x k).1 + yLast ≠ 0 := fun k h0 ↦ by
    have h := hnorm iLast k
    have hn0 : Algebra.norm (ZMod p) ((x k).1 + yLast) = 0 :=
      (norm_eq_zero_iff_galois p m hm _).mpr h0
    rw [hn0] at h
    exact mul_ne_zero (x k).2.ne_zero βLast.ne_zero h.symm
  let z : Fin (m.factorial + 1) → K := fun k ↦ ((x k).1 + yLast)⁻¹
  have hz_inj : Function.Injective z := fun k₁ k₂ h ↦ by
    have hadd : (x k₁).1 + yLast = (x k₂).1 + yLast := inv_injective h
    exact hx_inj (add_right_cancel hadd)
  let frobPow (j : Fin m) : K →+* K := iterateFrobenius K p j.1
  have hfrob_apply : ∀ (j : Fin m) (w : K), frobPow j w = w ^ (p ^ j.1) :=
    fun j w ↦ iterateFrobenius_def p j.1 w
  let aMat : Fin m → Fin m → K := fun i j ↦ frobPow j (-c i)
  have ha_col : ∀ j : Fin m, Function.Injective (fun i ↦ aMat i j) := fun j i₁ i₂ h ↦
    hc_inj (neg_injective ((frobPow j).injective h))
  let bVec : Fin m → K := fun i ↦
    algebraMap (ZMod p) K
      (Algebra.norm (ZMod p) (c i) * (((β' i : ZMod p) * (βLast⁻¹ : (ZMod p)ˣ))))
  let uSol : Fin (m.factorial + 1) → (Fin m → K) := fun k j ↦ frobPow j (z k)
  have hu_inj : Function.Injective uSol := fun k₁ k₂ h ↦ by
    have h0 := congrFun h ⟨0, by omega⟩
    simp only [uSol, hfrob_apply, pow_zero, pow_one] at h0
    exact hz_inj h0
  have hu_sol : ∀ (k : Fin (m.factorial + 1)) (i : Fin m),
      (∏ j : Fin m, (uSol k j - aMat i j)) = bVec i := fun k i ↦ by
    have hprod_eq : (∏ j : Fin m, (uSol k j - aMat i j)) =
        algebraMap (ZMod p) K (Algebra.norm (ZMod p) (z k - (-c i))) := by
      rw [norm_eq_prod_frobenius p m hm]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← hfrob_apply j (z k - (-c i)), map_sub]
    rw [hprod_eq]
    congr 1
    have hid : z k - (-c i) = c i * (((x k).1 + y' i) * z k) := by
      have hci_ne : y' i - yLast ≠ 0 := hy'_ne i
      have hzk_ne : (x k).1 + yLast ≠ 0 := hxLast_ne k
      simp only [z, c, sub_neg_eq_add]
      field_simp [hci_ne, hzk_ne]
      ring
    rw [hid, map_mul, map_mul]
    congr 1
    have h1 := hnorm ⟨i.1, by omega⟩ k
    have h2 := hnorm iLast k
    have hz_norm : Algebra.norm (ZMod p) (z k) =
        (((x k).2 : ZMod p) * (βLast : ZMod p))⁻¹ := by
      have hmul1 : ((x k).1 + yLast) * z k = 1 := mul_inv_cancel₀ (hxLast_ne k)
      have hmn := congrArg (Algebra.norm (ZMod p)) hmul1
      rw [map_mul, map_one] at hmn
      change Algebra.norm (ZMod p) ((x k).1 + yLast) * Algebra.norm (ZMod p) (z k) = 1 at hmn
      rw [h2] at hmn
      exact eq_inv_of_mul_eq_one_right hmn
    change Algebra.norm (ZMod p) ((x k).1 + y' i) * Algebra.norm (ZMod p) (z k) =
      (β' i : ZMod p) * ((βLast⁻¹ : (ZMod p)ˣ) : ZMod p)
    rw [h1, hz_norm, Units.val_inv_eq_inv_val]
    have hα_ne : ((x k).2 : ZMod p) ≠ 0 := (x k).2.ne_zero
    have hβ_ne : (βLast : ZMod p) ≠ 0 := βLast.ne_zero
    field_simp [hα_ne, hβ_ne]
    rfl
  let S : Finset (Fin m → K) := Finset.univ.image uSol
  have hS_card : S.card = m.factorial + 1 := by
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
  have hS_sol : ∀ w ∈ S, ∀ i : Fin m, (∏ j : Fin m, (w j - aMat i j)) = bVec i := by
    intro w hw i
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
    exact hu_sol k i
  have hle := kollar_ronyai_szabo_card_solutions_le hm aMat ha_col bVec S hS_sol
  omega

/-- **Theorem `thm:LBZarankiewicz`** (`[alon1999norm]`, `main.tex:523-525`):
for any fixed integers `d ≥ 2` and `t ≥ (d - 1)! + 1`, there exist `c > 0` and `N₀` such that for
every `n ≥ N₀` there is a bipartite graph `G` with both parts of size `n`, containing no `K_{d, t}`
subgraph, and having at least `c * n ^ (2 - 1 / d)` edges. -/
theorem exists_bipartite_kstFree_many_edges {d t : ℕ} (hd : 2 ≤ d)
    (ht : (d - 1).factorial + 1 ≤ t) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ G : SimpleGraph (Fin n ⊕ Fin n),
        (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
        ¬ HasKstSubgraph G d t ∧
        ∀ [DecidableRel G.Adj], c * (n : ℝ) ^ (2 - 1 / (d : ℝ)) ≤ (G.edgeFinset.card : ℝ) := by
  classical
  refine ⟨1 / (4 : ℝ) ^ (2 * d), by positivity, 4 ^ d, fun n hn ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ 4 ^ d := Nat.one_le_pow d 4 (by omega)
    exact_mod_cast (by omega : 0 < n)
  let r : ℝ := (n : ℝ) ^ (1 / (d : ℝ))
  have hr_ge : (4 : ℝ) ≤ r := by
    have h4d : (4 : ℝ) ^ (d : ℝ) ≤ (n : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hn
    calc (4 : ℝ) = ((4 : ℝ) ^ (d : ℝ)) ^ (1 / (d : ℝ)) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (ne_of_gt hd_pos), Real.rpow_one]
      _ ≤ (n : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_le_rpow (by positivity) h4d (by positivity)
  let q : ℕ := Nat.floor (r / 4)
  have hq_ge : 1 ≤ q := Nat.le_floor (by linarith)
  obtain ⟨p, hp_prime, hqp, hp2q⟩ := Nat.exists_prime_lt_and_le_two_mul q (by omega)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_le_r : (p : ℝ) ≤ r / 2 := by
    have hq_le : (q : ℝ) ≤ r / 4 := Nat.floor_le (by positivity)
    have h2 : (p : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hp2q
    linarith
  have hp_gt_r : r / 4 < (p : ℝ) := by
    have h1 : r / 4 < (q : ℝ) + 1 := Nat.lt_floor_add_one (r / 4)
    have h2 : (q : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hqp
    linarith
  have hpd_le_n : p ^ d ≤ n := by
    have hR : ((p ^ d : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      calc (p : ℝ) ^ d ≤ r ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
        _ = ((n : ℝ) ^ (1 / (d : ℝ))) ^ (d : ℝ) := by rw [Real.rpow_natCast]
        _ = (n : ℝ) := by
            rw [← Real.rpow_mul (le_of_lt hn_pos), one_div_mul_cancel (ne_of_gt hd_pos),
              Real.rpow_one]
    exact_mod_cast hR
  let K := GaloisField p (d - 1)
  have hK_fin : Finite K :=
    Nat.finite_of_card_ne_zero
      (by rw [GaloisField.card p (d - 1) (by omega)]; exact pow_ne_zero _ hp_prime.ne_zero)
  let : Fintype K := Fintype.ofFinite K
  let P := K × (ZMod p)ˣ
  have hcardK : Fintype.card K = p ^ (d - 1) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p (d - 1) (by omega)
  have hcardU : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp_prime]
  have hcardP : Fintype.card P = p ^ (d - 1) * (p - 1) := by
    rw [Fintype.card_prod, hcardK, hcardU]
  have hcardP_le : Fintype.card P ≤ n := by
    rw [hcardP]
    calc p ^ (d - 1) * (p - 1) ≤ p ^ (d - 1) * p := Nat.mul_le_mul_left _ (Nat.sub_le p 1)
      _ = p ^ d := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ ≤ n := hpd_le_n
  let eP : P ↪ Fin n :=
    (Fintype.equivFin P).toEmbedding.trans (Fin.castLEEmb hcardP_le)
  let eSum : P ⊕ P ↪ Fin n ⊕ Fin n := Function.Embedding.sumMap eP eP
  let H := projNormGraph p d
  let G : SimpleGraph (Fin n ⊕ Fin n) :=
    { Adj := fun u v ↦ ∃ a b : P ⊕ P, eSum a = u ∧ eSum b = v ∧ H.Adj a b
      symm := ⟨fun _ _ ⟨a, b, ha, hb, hab⟩ ↦ ⟨b, a, hb, ha, hab.symm⟩⟩
      loopless := ⟨fun _ ⟨a, b, ha, hb, hab⟩ ↦ by
        have hEq : a = b := eSum.injective (ha.trans hb.symm)
        subst hEq
        exact H.loopless.irrefl a hab⟩ }
  refine ⟨G, ?_, ?_, ?_⟩
  · rintro u v ⟨a, b, rfl, rfl, hab⟩
    cases a <;> cases b <;> simp [eSum, H, projNormGraph] at hab ⊢
  · intro hKst
    have hKst' : HasKstSubgraph G d ((d - 1).factorial + 1) := hKst.mono le_rfl ht
    obtain ⟨f, g, hdisj, hadj⟩ := hKst'
    have hf_range : ∀ i : Fin d, ∃ a : P ⊕ P, eSum a = f i := fun i ↦ by
      obtain ⟨a, _, ha, _, _⟩ := hadj i ⟨0, Nat.succ_pos _⟩
      exact ⟨a, ha⟩
    have hg_range : ∀ k : Fin ((d - 1).factorial + 1), ∃ b : P ⊕ P, eSum b = g k := fun k ↦ by
      obtain ⟨_, b, _, hb, _⟩ := hadj ⟨0, by omega⟩ k
      exact ⟨b, hb⟩
    choose f' hf' using hf_range
    choose g' hg' using hg_range
    refine projNormGraph_not_hasKst p d hd
      ⟨⟨f', fun i₁ i₂ h ↦ f.injective (by rw [← hf' i₁, ← hf' i₂, h])⟩,
       ⟨g', fun k₁ k₂ h ↦ g.injective (by rw [← hg' k₁, ← hg' k₂, h])⟩, ?_, fun i k ↦ ?_⟩
    · rw [Set.disjoint_left]
      rintro a ⟨i, rfl⟩ ⟨k, hk⟩
      have hk' : g' k = f' i := hk
      exact Set.disjoint_left.mp hdisj ⟨i, (hf' i).symm⟩ ⟨k, by rw [← hg' k, hk']⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := hadj i k
      have ha' : a = f' i := eSum.injective (ha.trans (hf' i).symm)
      have hb' : b = g' k := eSum.injective (hb.trans (hg' k).symm)
      subst ha' hb'
      exact hab
  · intro _
    have hcard_eq : G.edgeFinset.card = H.edgeFinset.card := by
      refine (Finset.card_bij (fun e _ ↦ Sym2.map eSum e) ?_ ?_ ?_).symm
      · intro e he
        have hadj := H.mem_edgeFinset.mp he
        induction e using Sym2.ind with
        | _ a b =>
          change s(eSum a, eSum b) ∈ G.edgeFinset
          rw [G.mem_edgeFinset, G.mem_edgeSet]
          exact ⟨a, b, rfl, rfl, H.mem_edgeSet.mp hadj⟩
      · intro e₁ _ e₂ _ hEq
        exact Sym2.map.injective eSum.injective hEq
      · intro e he
        have hadj := G.mem_edgeFinset.mp he
        induction e using Sym2.ind with
        | _ u v =>
          obtain ⟨a, b, rfl, rfl, hab⟩ := G.mem_edgeSet.mp hadj
          exact ⟨s(a, b), H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hab), rfl⟩
    have hH_edges : H.edgeFinset.card = p ^ (d - 1) * (p - 1) * (p ^ (d - 1) - 1) := by
      simpa [H] using projNormGraph_card_edges p d hd
    rw [hcard_eq, hH_edges]
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hp_sub : (p : ℝ) / 2 ≤ ((p - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      linarith
    have hpow_ge : 2 ≤ p ^ (d - 1) := by
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow_sub : ((p : ℝ) ^ (d - 1)) / 2 ≤ ((p ^ (d - 1) - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ p ^ (d - 1)), Nat.cast_pow, Nat.cast_one]
      have : (2 : ℝ) ≤ (p : ℝ) ^ (d - 1) := by exact_mod_cast hpow_ge
      linarith
    have hstep1 : ((p : ℝ) ^ (2 * d - 1)) / 4 ≤
        ((p ^ (d - 1) * (p - 1) * (p ^ (d - 1) - 1) : ℕ) : ℝ) := by
      have hcast : ((p ^ (d - 1) * (p - 1) * (p ^ (d - 1) - 1) : ℕ) : ℝ) =
          (p : ℝ) ^ (d - 1) * ((p - 1 : ℕ) : ℝ) * ((p ^ (d - 1) - 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast]
      have hexp : (p : ℝ) ^ (d - 1) * ((p : ℝ) / 2) * ((p : ℝ) ^ (d - 1) / 2) =
          (p : ℝ) ^ (2 * d - 1) / 4 := by
        have h2d : (d - 1) + 1 + (d - 1) = 2 * d - 1 := by omega
        calc (p : ℝ) ^ (d - 1) * ((p : ℝ) / 2) * ((p : ℝ) ^ (d - 1) / 2)
            = ((p : ℝ) ^ (d - 1) * (p : ℝ) ^ 1 * (p : ℝ) ^ (d - 1)) / 4 := by ring
          _ = (p : ℝ) ^ ((d - 1) + 1 + (d - 1)) / 4 := by rw [pow_add, pow_add]
          _ = (p : ℝ) ^ (2 * d - 1) / 4 := by rw [h2d]
      rw [← hexp]
      refine mul_le_mul (mul_le_mul_of_nonneg_left hp_sub (by positivity)) hpow_sub
        (by positivity) (by positivity)
    have hstep2 : (1 / (4 : ℝ) ^ (2 * d)) * (n : ℝ) ^ (2 - 1 / (d : ℝ)) ≤
        ((p : ℝ) ^ (2 * d - 1)) / 4 := by
      have hrpow : r ^ (2 * d - 1) = (n : ℝ) ^ (2 - 1 / (d : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
        congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * d), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        field_simp [ne_of_gt hd_pos]
      have h4pow : (4 : ℝ) ^ (2 * d) = (4 : ℝ) ^ (2 * d - 1) * 4 := by
        conv_lhs => rw [show 2 * d = (2 * d - 1) + 1 by omega, pow_succ]
      calc (1 / (4 : ℝ) ^ (2 * d)) * (n : ℝ) ^ (2 - 1 / (d : ℝ))
          = (r / 4) ^ (2 * d - 1) / 4 := by
            rw [div_pow, hrpow, h4pow]; ring
        _ ≤ (p : ℝ) ^ (2 * d - 1) / 4 := by
            gcongr
    exact hstep2.trans hstep1

/-! ### 4. Neighborhood Complexity of `K_{d, t}`-Free Graphs and Theorem `thm:LB` -/

/-- Every `K_{d, t}`-free graph has polynomial neighborhood complexity
`η_G(m) ≤ (d + t) * m ^ d` (`main.tex:534`). -/
theorem hasPolyNeighborhoodComplexity_of_not_hasKstSubgraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d t : ℕ} (hfree : ¬ HasKstSubgraph G d t) :
    HasPolyNeighborhoodComplexity G ((d + t : ℕ) : ℝ) (d : ℝ) := by
  classical
  rw [hasPolyNeighborhoodComplexity_iff]
  intro m hm _
  rw [Real.rpow_natCast]
  suffices hnat : openNeighborhoodComplexity G m ≤ (d + t) * m ^ d by exact_mod_cast hnat
  rw [openNeighborhoodComplexity_le_iff]
  intro C hC
  let tr := openNeighborhoodTrace G C
  let Tsmall := tr.filter fun T ↦ T.card < d
  let Tlarge := tr.filter fun T ↦ d ≤ T.card
  have hsplit : tr.card = Tsmall.card + Tlarge.card := by
    have h := Finset.card_filter_add_card_filter_not (s := tr) (p := fun T ↦ T.card < d)
    have hT : Tlarge = tr.filter fun T ↦ ¬ T.card < d := by
      ext T; simp [Tlarge, not_lt]
    rw [hT]; exact h.symm
  have hsmall : Tsmall.card ≤ d * m ^ d := by
    have hsub : Tsmall ⊆ (Finset.range d).biUnion fun k ↦ C.powersetCard k := by
      intro T hT
      obtain ⟨hTtr, hTlt⟩ := Finset.mem_filter.mp hT
      obtain ⟨v, hv⟩ := (mem_openNeighborhoodTrace G C T).mp hTtr
      have hTC : T ⊆ C := fun u hu ↦ ((hv u).mp hu).1
      exact Finset.mem_biUnion.mpr ⟨T.card, Finset.mem_range.mpr hTlt,
        Finset.mem_powersetCard.mpr ⟨hTC, rfl⟩⟩
    calc Tsmall.card ≤ ((Finset.range d).biUnion fun k ↦ C.powersetCard k).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Finset.range d, (C.powersetCard k).card := Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.range d, m.choose k := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.card_powersetCard, hC]
      _ ≤ ∑ _k ∈ Finset.range d, m ^ d := Finset.sum_le_sum fun k hk ↦ by
          have hkd : k ≤ d := Nat.le_of_lt (Finset.mem_range.mp hk)
          calc m.choose k ≤ m ^ k := Nat.choose_le_pow m k
            _ ≤ m ^ d := Nat.pow_le_pow_right (by omega) hkd
      _ = d * m ^ d := by simp
  have hlarge : Tlarge.card ≤ t * m ^ d := by
    have hexD : ∀ T : Finset V, ∃ D : Finset V, T ∈ Tlarge → D ⊆ T ∧ D.card = d := fun T ↦ by
      by_cases hT : T ∈ Tlarge
      · obtain ⟨D, hDT, hDcard⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hT).2
        exact ⟨D, fun _ ↦ ⟨hDT, hDcard⟩⟩
      · exact ⟨∅, fun h ↦ absurd h hT⟩
    choose pickD hpickD using hexD
    have hmap : ∀ T ∈ Tlarge, pickD T ∈ C.powersetCard d := fun T hT ↦ by
      have ⟨hDT, hDcard⟩ := hpickD T hT
      obtain ⟨v, hv⟩ := (mem_openNeighborhoodTrace G C T).mp (Finset.mem_filter.mp hT).1
      have hTC : T ⊆ C := fun u hu ↦ ((hv u).mp hu).1
      exact Finset.mem_powersetCard.mpr ⟨hDT.trans hTC, hDcard⟩
    have hfiber : ∀ D ∈ C.powersetCard d, (Tlarge.filter fun T ↦ pickD T = D).card ≤ t := by
      intro D hD
      by_contra hgt
      push Not at hgt
      have hcardD : D.card = d := (Finset.mem_powersetCard.mp hD).2
      obtain ⟨f, hf⟩ := exists_fin_embedding_into_finset (le_of_eq hcardD.symm)
      obtain ⟨gT, hgT⟩ := exists_fin_embedding_into_finset (le_of_lt hgt)
      have hexV : ∀ j : Fin t, ∃ v : V, ∀ u : V, u ∈ gT j ↔ u ∈ C ∧ G.Adj v u := fun j ↦
        (mem_openNeighborhoodTrace G C (gT j)).mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp (hgT j)).1).1
      choose v hv using hexV
      have hv_inj : Function.Injective v := fun j₁ j₂ hEq ↦ by
        apply gT.injective
        ext u
        rw [hv j₁ u, hv j₂ u, hEq]
      have hadj : ∀ (i : Fin d) (j : Fin t), G.Adj (f i) (v j) := fun i j ↦ by
        have hD_eq : pickD (gT j) = D := (Finset.mem_filter.mp (hgT j)).2
        have hDT : D ⊆ gT j := hD_eq ▸ (hpickD (gT j) (Finset.mem_filter.mp (hgT j)).1).1
        exact ((hv j (f i)).mp (hDT (hf i))).2.symm
      refine hfree ⟨f, ⟨v, hv_inj⟩, ?_, hadj⟩
      rw [Set.disjoint_left]
      rintro w ⟨i, rfl⟩ ⟨j, hj⟩
      exact G.loopless.irrefl (f i) (hj ▸ hadj i j)
    calc Tlarge.card
        = ∑ D ∈ C.powersetCard d, (Tlarge.filter fun T ↦ pickD T = D).card :=
          Finset.card_eq_sum_card_fiberwise hmap
      _ ≤ ∑ _D ∈ C.powersetCard d, t := Finset.sum_le_sum hfiber
      _ = (C.powersetCard d).card * t := by simp
      _ = m.choose d * t := by rw [Finset.card_powersetCard, hC]
      _ ≤ m ^ d * t := Nat.mul_le_mul_right t (Nat.choose_le_pow m d)
      _ = t * m ^ d := Nat.mul_comm _ _
  rw [openNeighborhoodComplexityOn_eq_card_trace, hsplit, add_mul]
  exact Nat.add_le_add hsmall hlarge

private lemma le_factorial_add_one (d : ℕ) : d ≤ (d - 1).factorial + 1 := by
  cases d with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hfac : k ≤ k.factorial := by
      cases k with
      | zero => simp
      | succ j => exact Nat.self_le_factorial (j + 1)
    omega

/-- **Theorem `thm:LB`** (`main.tex:529-531`):
for every fixed positive integer `d ≥ 1`, there exist an integer `c > 0`, a real constant `C > 0`,
and a threshold `N₀` such that for every `n ≥ N₀` there is an `n`-vertex graph `G` with
neighborhood complexity `η_G(m) ≤ c * m ^ d` such that every biclique cover of `G` has size at
least `C * n ^ (2 - 1 / d)`. -/
theorem exists_polyNeighborhoodComplexity_bicliqueCover_lowerBound {d : ℕ} (hd : 1 ≤ d) :
    ∃ c : ℕ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ G : SimpleGraph (Fin n),
        HasPolyNeighborhoodComplexity G (c : ℝ) (d : ℝ) ∧
        ∀ ℬ : List (Biclique G), IsBicliqueCover ℬ →
          C * (n : ℝ) ^ (2 - 1 / (d : ℝ)) ≤ (bicliqueCoverSize ℬ : ℝ) := by
  classical
  rcases eq_or_lt_of_le hd with rfl | hd2
  · -- Case `d = 1`: matching of `n / 2` disjoint edges on `Fin n`.
    refine ⟨3, by omega, 1 / 8, by positivity, 2, fun n hn ↦ ?_⟩
    let G : SimpleGraph (Fin n) :=
      { Adj := fun u v ↦ (u.1 % 2 = 0 ∧ v.1 = u.1 + 1) ∨ (v.1 % 2 = 0 ∧ u.1 = v.1 + 1)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega⟩ }
    have hfree : ¬ HasKstSubgraph G 1 2 := by
      rintro ⟨f, g, _, hadj⟩
      have h0 := hadj 0 0
      have h1 := hadj 0 1
      have hEq : (g 0).1 = (g 1).1 := by
        rcases h0 with ⟨h0e, h0v⟩ | ⟨h0e, h0v⟩ <;>
          rcases h1 with ⟨h1e, h1v⟩ | ⟨h1e, h1v⟩ <;> omega
      exact absurd (g.injective (Fin.ext hEq)) (by decide)
    have hpoly : HasPolyNeighborhoodComplexity G ((3 : ℕ) : ℝ) ((1 : ℕ) : ℝ) :=
      hasPolyNeighborhoodComplexity_of_not_hasKstSubgraph (d := 1) (t := 2) hfree
    refine ⟨G, hpoly, fun ℬ hcov ↦ ?_⟩
    have hedge_ge : n / 2 ≤ G.edgeFinset.card := by
      let fEdge (i : Fin (n / 2)) : Sym2 (Fin n) :=
        s(⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩)
      have hinj : Function.Injective fEdge := fun i j hEq ↦ by
        rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · have hv := congrArg Fin.val h1; simp only at hv; exact Fin.ext (by omega)
        · have hv := congrArg Fin.val h1; simp only at hv; omega
      have hsub : Finset.univ.image fEdge ⊆ G.edgeFinset := by
        intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        rw [G.mem_edgeFinset, G.mem_edgeSet]
        exact Or.inl ⟨by simp, by simp⟩
      calc n / 2 = (Finset.univ.image fEdge).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        _ ≤ G.edgeFinset.card := Finset.card_le_card hsub
    have hcov_ge := card_edgeFinset_le_of_bicliqueCover_of_free (d := 1) (t := 2)
      (by omega) hfree hcov
    have h1 : (n : ℝ) / 4 ≤ (G.edgeFinset.card : ℝ) := by
      have hdiv : n ≤ 4 * (n / 2) := by omega
      have hdivR : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv
      have hedgeR : ((n / 2 : ℕ) : ℝ) ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast hedge_ge
      linarith
    have h2 : (G.edgeFinset.card : ℝ) ≤ 2 * (bicliqueCoverSize ℬ : ℝ) := by
      exact_mod_cast hcov_ge
    have hexp : (2 - 1 / ((1 : ℕ) : ℝ)) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
    linarith
  · -- Case `d ≥ 2`: Alon–Rónyai–Szabó graph embedded in `Fin n` with `t = (d - 1)! + 1`.
    let t := (d - 1).factorial + 1
    obtain ⟨c₀, hc₀, N₀, hARS⟩ := exists_bipartite_kstFree_many_edges (d := d) (t := t) hd2 le_rfl
    have ht_pos_nat : 0 < t := Nat.succ_pos _
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos_nat
    refine ⟨d + t, by omega, c₀ / (t : ℝ) / 4 ^ 2, by positivity, max (2 * N₀) 4, fun n hn ↦ ?_⟩
    let k := n / 2
    have hk_ge : N₀ ≤ k := by omega
    obtain ⟨H, _, hHfree, hHedges⟩ := hARS k hk_ge
    let emb : Fin k ⊕ Fin k ↪ Fin n :=
      ⟨fun x ↦ match x with
        | Sum.inl i => ⟨2 * i.1, by omega⟩
        | Sum.inr i => ⟨2 * i.1 + 1, by omega⟩,
       fun x y h ↦ by
        cases x with
        | inl i =>
          cases y with
          | inl j =>
            have hv := congrArg Fin.val h; simp only at hv
            exact congrArg Sum.inl (Fin.ext (by omega))
          | inr j => have hv := congrArg Fin.val h; simp only at hv; omega
        | inr i =>
          cases y with
          | inl j => have hv := congrArg Fin.val h; simp only at hv; omega
          | inr j =>
            have hv := congrArg Fin.val h; simp only at hv
            exact congrArg Sum.inr (Fin.ext (by omega))⟩
    let G : SimpleGraph (Fin n) :=
      { Adj := fun u v ↦ ∃ a b : Fin k ⊕ Fin k, emb a = u ∧ emb b = v ∧ H.Adj a b
        symm := ⟨fun _ _ ⟨a, b, ha, hb, hab⟩ ↦ ⟨b, a, hb, ha, hab.symm⟩⟩
        loopless := ⟨fun _ ⟨a, b, ha, hb, hab⟩ ↦ by
          have hEq := emb.injective (ha.trans hb.symm)
          subst hEq; exact H.loopless.irrefl a hab⟩ }
    have hGfree : ¬ HasKstSubgraph G d t := by
      rintro ⟨f, g, hdisj, hadj⟩
      have hf_r : ∀ i : Fin d, ∃ a, emb a = f i := fun i ↦ by
        obtain ⟨a, _, ha, _, _⟩ := hadj i ⟨0, ht_pos_nat⟩; exact ⟨a, ha⟩
      have hg_r : ∀ j : Fin t, ∃ b, emb b = g j := fun j ↦ by
        obtain ⟨_, b, _, hb, _⟩ := hadj ⟨0, by omega⟩ j; exact ⟨b, hb⟩
      choose f' hf' using hf_r
      choose g' hg' using hg_r
      refine hHfree ⟨⟨f', fun i₁ i₂ h ↦ f.injective (by rw [← hf' i₁, ← hf' i₂, h])⟩,
        ⟨g', fun j₁ j₂ h ↦ g.injective (by rw [← hg' j₁, ← hg' j₂, h])⟩, ?_, fun i j ↦ ?_⟩
      · rw [Set.disjoint_left]
        rintro a ⟨i, rfl⟩ ⟨j, hj⟩
        have hj' : g' j = f' i := hj
        exact Set.disjoint_left.mp hdisj ⟨i, (hf' i).symm⟩ ⟨j, by rw [← hg' j, hj']⟩
      · obtain ⟨a, b, ha, hb, hab⟩ := hadj i j
        have ha' : a = f' i := emb.injective (ha.trans (hf' i).symm)
        have hb' : b = g' j := emb.injective (hb.trans (hg' j).symm)
        subst ha' hb'
        exact hab
    have hpoly : HasPolyNeighborhoodComplexity G ((d + t : ℕ) : ℝ) (d : ℝ) :=
      hasPolyNeighborhoodComplexity_of_not_hasKstSubgraph hGfree
    refine ⟨G, hpoly, fun ℬ hcov ↦ ?_⟩
    have hcard_eq : G.edgeFinset.card = H.edgeFinset.card := by
      refine (Finset.card_bij (fun e _ ↦ Sym2.map emb e) ?_ ?_ ?_).symm
      · intro e he
        have hadj := H.mem_edgeFinset.mp he
        induction e using Sym2.ind with
        | _ a b =>
          change s(emb a, emb b) ∈ G.edgeFinset
          rw [G.mem_edgeFinset, G.mem_edgeSet]
          exact ⟨a, b, rfl, rfl, H.mem_edgeSet.mp hadj⟩
      · intro e₁ _ e₂ _ hEq
        exact Sym2.map.injective emb.injective hEq
      · intro e he
        have hadj := G.mem_edgeFinset.mp he
        induction e using Sym2.ind with
        | _ u v =>
          obtain ⟨a, b, rfl, rfl, hab⟩ := G.mem_edgeSet.mp hadj
          exact ⟨s(a, b), H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hab), rfl⟩
    have hdt : d ≤ t := le_factorial_add_one d
    have hcov_ge : (G.edgeFinset.card : ℝ) ≤ (t : ℝ) * (bicliqueCoverSize ℬ : ℝ) := by
      exact_mod_cast card_edgeFinset_le_of_bicliqueCover_of_free hdt hGfree hcov
    have hHe : c₀ * (k : ℝ) ^ (2 - 1 / (d : ℝ)) ≤ (H.edgeFinset.card : ℝ) := hHedges
    have hk_ge_n4 : (n : ℝ) / 4 ≤ (k : ℝ) := by
      have h1 : n ≤ 4 * (n / 2) := by omega
      have h1R : (n : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast h1
      linarith
    have hexp_pos : (0 : ℝ) ≤ 2 - 1 / (d : ℝ) := by
      have : (1 : ℝ) / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd) (by positivity)
      linarith
    have hexp_le2 : 2 - 1 / (d : ℝ) ≤ (2 : ℝ) := by
      have : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
      linarith
    have hrpow_k : (n : ℝ) ^ (2 - 1 / (d : ℝ)) / 4 ^ 2 ≤ (k : ℝ) ^ (2 - 1 / (d : ℝ)) := by
      have h4le : (4 : ℝ) ^ (2 - 1 / (d : ℝ)) ≤ (4 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le2
      have h4eq : (4 : ℝ) ^ (2 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
      calc (n : ℝ) ^ (2 - 1 / (d : ℝ)) / 4 ^ 2
          ≤ (n : ℝ) ^ (2 - 1 / (d : ℝ)) / (4 : ℝ) ^ (2 - 1 / (d : ℝ)) := by
            gcongr
            exact h4le.trans_eq h4eq
        _ = ((n : ℝ) / 4) ^ (2 - 1 / (d : ℝ)) := by
            rw [Real.div_rpow (by positivity) (by positivity)]
        _ ≤ (k : ℝ) ^ (2 - 1 / (d : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hk_ge_n4 hexp_pos
    have hmul := mul_le_mul_of_nonneg_left hrpow_k (le_of_lt hc₀)
    have hchain : c₀ * ((n : ℝ) ^ (2 - 1 / (d : ℝ)) / 4 ^ 2) ≤
        (t : ℝ) * (bicliqueCoverSize ℬ : ℝ) := by
      calc c₀ * ((n : ℝ) ^ (2 - 1 / (d : ℝ)) / 4 ^ 2)
          ≤ c₀ * (k : ℝ) ^ (2 - 1 / (d : ℝ)) := hmul
        _ ≤ (H.edgeFinset.card : ℝ) := hHe
        _ = (G.edgeFinset.card : ℝ) := by rw [hcard_eq]
        _ ≤ (t : ℝ) * (bicliqueCoverSize ℬ : ℝ) := hcov_ge
    have hmul_le : (t : ℝ) * (c₀ / (t : ℝ) / 4 ^ 2 * (n : ℝ) ^ (2 - 1 / (d : ℝ))) ≤
        (t : ℝ) * (bicliqueCoverSize ℬ : ℝ) := by
      have heq : (t : ℝ) * (c₀ / (t : ℝ) / 4 ^ 2 * (n : ℝ) ^ (2 - 1 / (d : ℝ))) =
          c₀ * ((n : ℝ) ^ (2 - 1 / (d : ℝ)) / 4 ^ 2) := by
        field_simp [ne_of_gt ht_pos]
      rwa [heq]
    exact le_of_mul_le_mul_left hmul_le ht_pos

end Zarankiewicz

end

end Papers.arxiv_2606_09785
