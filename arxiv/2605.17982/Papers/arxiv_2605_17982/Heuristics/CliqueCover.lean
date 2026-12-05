module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilge Varol, Tınaz Ekim, Kübra Tanınmış,
   "A Benders Decomposition Approach for the k-Defensive Domination Problem", arXiv:2605.17982,
   https://arxiv.org/abs/2605.17982. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Defensive

/-!
# Baseline Clique-Cover Heuristic, Algorithm 2, and Pool-Tracked Repair

Formalization of Section 4.2 (baseline clique-cover heuristic, complement-coloring clique cover,
Algorithm 2 matching-reduced clique-cover heuristic, Erratum 3 unpooled failure witness, and
pool-tracked repair via `SimpleGraph.IsPoolValid`) of Bilge Varol, Tınaz Ekim, and Kübra
Tanınmış, *"A Benders Decomposition Approach for the k-Defensive Domination Problem"*
(`arXiv:2605.17982`), verified under standard Lean axioms.

## Main declarations

- **Baseline clique-cover heuristic**: `Papers.«arxiv-2605.17982».topDegSubset`,
  `Papers.«arxiv-2605.17982».baselineCliqueCoverSet`,
  `Papers.«arxiv-2605.17982».isKDefensiveDominatingSet_baselineCliqueCoverSet`,
  `Papers.«arxiv-2605.17982».card_baselineCliqueCoverSet_le`,
  `Papers.«arxiv-2605.17982».cliqueCoverOfComplColoring`,
  `Papers.«arxiv-2605.17982».IsVertexCliqueCover`,
  `Papers.«arxiv-2605.17982».vertexCliqueCoverNum`,
  `Papers.«arxiv-2605.17982».isVertexCliqueCover_of_cliqueCoverOfComplColoring`,
  `Papers.«arxiv-2605.17982».card_cliqueCoverOfComplColoring_le`,
  `Papers.«arxiv-2605.17982».isKDefensiveDominatingSet_baselineCliqueCoverSet_of_complColoring`,
  `Papers.«arxiv-2605.17982».exists_cliqueCover_of_vertexCliqueCoverNum`,
  `Papers.«arxiv-2605.17982».k3SumK3`, `Papers.«arxiv-2605.17982».k3SumK3_baseline_witness`.
- **Bipartite matchings & Algorithm 2**: `Papers.«arxiv-2605.17982».IsBipartiteMatching`,
  `Papers.«arxiv-2605.17982».IsMaxBipartiteMatching`,
  `Papers.«arxiv-2605.17982».maxBipartiteMatching`,
  `Papers.«arxiv-2605.17982».isMaxBipartiteMatching_maxBipartiteMatching`,
  `Papers.«arxiv-2605.17982».sortCliquesDesc`, `Papers.«arxiv-2605.17982».alg2UnpooledStep`,
  `Papers.«arxiv-2605.17982».alg2UnpooledFold`,
  `Papers.«arxiv-2605.17982».erratum3Graph`, `Papers.«arxiv-2605.17982».erratum3Cliques`,
  `Papers.«arxiv-2605.17982».erratum_three_alg2_unpooled_counterexample`.
- **Pool-tracked repair**: `Papers.«arxiv-2605.17982».alg2PooledStep`,
  `Papers.«arxiv-2605.17982».alg2PooledFold`, `Papers.«arxiv-2605.17982».alg2Pooled`,
  `Papers.«arxiv-2605.17982».isKDefensiveDominatingSet_alg2Pooled`,
  `Papers.«arxiv-2605.17982».isKDefensiveDominatingSet_alg2Pooled_sortDesc`,
  `Papers.«arxiv-2605.17982».erratum3_alg2Pooled_witness`.

## Source correspondence

- `arXiv:2605.17982`, Section 4.2 (`\label{section:warmstart}`, `\label{alg:warmstart}`):
  baseline clique-cover heuristic, complement-coloring duality, and matching-reduced clique-cover
  heuristic.
- **Defender pool tracking in `\label{alg:warmstart}` (Section 4.2)**: Algorithm 2
  matches each subsequent clique `C_i` against the entire accumulated defender set `D` rather
  than tracking a reusable defender pool `P`, allowing defenders in `D` to be matched repeatedly
  across disjoint cliques. On `erratum3Graph` (`k = 2`) partitioned into descending cliques
  `C₁ = {0, 1, 2}`, `C₂ = {3, 4}`, `C₃ = {5, 6}` with cross-edges `0—3, 1—4, 0—5, 1—6`, the
  unpooled algorithm selects `D = {0, 1}`, which fails to defend `{3, 5}`
  (`erratum_three_alg2_unpooled_counterexample`). Tracking a reusable pool `P` as in
  `alg2PooledStep` / `alg2PooledFold` guarantees a valid `k`-defensive dominating set on every
  pairwise-disjoint clique partition (`isKDefensiveDominatingSet_alg2Pooled`).
-/

@[expose] public section

namespace Papers.arxiv_2605_17982

/-! ### 1. Baseline Clique-Cover Heuristic -/

section BaselineCliqueCover

variable {V : Type*}

/-- Deterministically select a vertex in `cand` maximizing `G.degree v`, breaking ties by the
linear order on `V`. -/
def chooseMaxDegVertex [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cand : Finset V) : Option V :=
  if h : cand.Nonempty then
    let maxDeg := (cand.image fun v ↦ G.degree v).max' (h.image fun v ↦ G.degree v)
    let best := cand.filter fun v ↦ G.degree v = maxDeg
    have hbest : best.Nonempty := by
      obtain ⟨v, hv, hdeg⟩ := Finset.mem_image.mp (Finset.max'_mem _ (h.image fun v ↦ G.degree v))
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hdeg⟩⟩
    some (best.min' hbest)
  else none

private lemma chooseMaxDegVertex_eq_none_iff [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cand : Finset V) : chooseMaxDegVertex G cand = none ↔ cand = ∅ := by
  unfold chooseMaxDegVertex; split_ifs with h
  · simp [Finset.nonempty_iff_ne_empty.mp h]
  · exact iff_of_true rfl (Finset.not_nonempty_iff_eq_empty.mp h)

private lemma chooseMaxDegVertex_eq_some_mem [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {cand : Finset V} {v : V} (hv : chooseMaxDegVertex G cand = some v) :
    v ∈ cand := by
  unfold chooseMaxDegVertex at hv; split_ifs at hv with h
  have hbest : (cand.filter fun u ↦ G.degree u =
      (cand.image fun u ↦ G.degree u).max' (h.image fun u ↦ G.degree u)).Nonempty := by
    obtain ⟨u, hu, hdeg⟩ := Finset.mem_image.mp (Finset.max'_mem _ (h.image fun u ↦ G.degree u))
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, hdeg⟩⟩
  exact (Finset.mem_filter.mp (Option.some.inj hv ▸ Finset.min'_mem _ hbest)).1

/-- Select up to `m` highest-degree vertices from `S` iteratively by maximum degree. -/
def topDegSubset [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → Finset V → Finset V
  | 0, _ => ∅
  | m + 1, S =>
    match chooseMaxDegVertex G S with
    | none => ∅
    | some v => insert v (topDegSubset G m (S.erase v))

@[simp] lemma topDegSubset_zero [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : topDegSubset G 0 S = ∅ := rfl

lemma topDegSubset_subset [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (m : ℕ) (S : Finset V), topDegSubset G m S ⊆ S
  | 0, _ => Finset.empty_subset _
  | m + 1, S => by
    rw [topDegSubset]; cases h : chooseMaxDegVertex G S with
    | none => exact Finset.empty_subset _
    | some v => exact Finset.insert_subset_iff.mpr ⟨chooseMaxDegVertex_eq_some_mem G h,
        (topDegSubset_subset G m (S.erase v)).trans (Finset.erase_subset _ _)⟩

lemma card_topDegSubset [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (m : ℕ) (S : Finset V), (topDegSubset G m S).card = min m S.card
  | 0, _ => by simp [topDegSubset]
  | m + 1, S => by
    rw [topDegSubset]; cases h : chooseMaxDegVertex G S with
    | none => simp [(chooseMaxDegVertex_eq_none_iff G S).mp h]
    | some v =>
      have hv := chooseMaxDegVertex_eq_some_mem G h
      have hnot : v ∉ topDegSubset G m (S.erase v) :=
        fun hv' ↦ (Finset.mem_erase.mp (topDegSubset_subset G m (S.erase v) hv')).1 rfl
      rw [Finset.card_insert_of_notMem hnot, card_topDegSubset G m (S.erase v),
        Finset.card_erase_of_mem hv]
      have hpos := Finset.card_pos.mpr ⟨v, hv⟩; omega

lemma topDegSubset_eq_self_of_le [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} {S : Finset V} (hm : S.card ≤ m) : topDegSubset G m S = S :=
  Finset.eq_of_subset_of_card_le (topDegSubset_subset G m S)
    (by rw [card_topDegSubset, min_eq_right hm])

/-- Baseline clique-cover heuristic selecting `min k |C|` highest-degree vertices per clique. -/
def baselineCliqueCoverSet [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (𝒞 : Finset (Finset V)) : Finset V :=
  𝒞.biUnion fun C ↦ topDegSubset G k C

lemma baselineCliqueCoverSet_def [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (𝒞 : Finset (Finset V)) :
    baselineCliqueCoverSet G k 𝒞 = 𝒞.biUnion fun C ↦ topDegSubset G k C := rfl

/-- **Baseline clique-cover soundness**. -/
theorem isKDefensiveDominatingSet_baselineCliqueCoverSet [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (k : ℕ) {𝒞 : Finset (Finset V)}
    (hcl : ∀ C ∈ 𝒞, G.IsClique (C : Set V)) (hcov : ∀ v : V, ∃ C ∈ 𝒞, v ∈ C) :
    G.IsKDefensiveDominatingSet k (baselineCliqueCoverSet G k 𝒞 : Set V) := by
  refine SimpleGraph.isKDefensiveDominatingSet_of_cliqueCover_finset hcl hcov fun C hC ↦ ?_
  rw [← card_topDegSubset G k C]
  exact Finset.card_le_card fun v hv ↦
    Finset.mem_inter.mpr ⟨topDegSubset_subset G k C hv, Finset.mem_biUnion.mpr ⟨C, hC, hv⟩⟩

/-- Upper bound `|(baselineCliqueCoverSet G k 𝒞)| ≤ ∑ C ∈ 𝒞, min k |C|`. -/
theorem card_baselineCliqueCoverSet_le [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (𝒞 : Finset (Finset V)) :
    (baselineCliqueCoverSet G k 𝒞).card ≤ ∑ C ∈ 𝒞, min k C.card :=
  Finset.card_biUnion_le.trans (Finset.sum_le_sum fun C _ ↦ (card_topDegSubset G k C).le)

/-- Color classes of a proper coloring `col : Gᶜ.Coloring α` form a pairwise-disjoint finset
clique cover of `G`. -/
def cliqueCoverOfComplColoring [Fintype V] [DecidableEq V] {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph V) (col : Gᶜ.Coloring α) : Finset (Finset V) :=
  (Finset.univ.image fun c : α ↦ Finset.univ.filter fun v ↦ col v = c).filter Finset.Nonempty

lemma isClique_of_mem_cliqueCoverOfComplColoring [Fintype V] [DecidableEq V] {α : Type*}
    [Fintype α] [DecidableEq α] {G : SimpleGraph V} (col : Gᶜ.Coloring α)
    {C : Finset V} (hC : C ∈ cliqueCoverOfComplColoring G col) : G.IsClique (C : Set V) := by
  simp only [cliqueCoverOfComplColoring, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and] at hC
  obtain ⟨⟨c, rfl⟩, _⟩ := hC
  intro u hu v hv huv
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hu hv
  by_contra hn; exact col.valid (by simp [huv, hn]) (hu.trans hv.symm)

lemma exists_mem_cliqueCoverOfComplColoring [Fintype V] [DecidableEq V] {α : Type*} [Fintype α]
    [DecidableEq α] (G : SimpleGraph V) (col : Gᶜ.Coloring α) (v : V) :
    ∃ C ∈ cliqueCoverOfComplColoring G col, v ∈ C := by
  refine ⟨Finset.univ.filter fun u ↦ col u = col v, ?_, by simp⟩
  simp only [cliqueCoverOfComplColoring, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and]
  exact ⟨⟨col v, rfl⟩, v, by simp⟩

lemma pairwiseDisjoint_cliqueCoverOfComplColoring [Fintype V] [DecidableEq V] {α : Type*}
    [Fintype α] [DecidableEq α] (G : SimpleGraph V) (col : Gᶜ.Coloring α) :
    (cliqueCoverOfComplColoring G col : Set (Finset V)).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  simp only [cliqueCoverOfComplColoring, Finset.mem_coe, Finset.mem_filter, Finset.mem_image,
    Finset.mem_univ, true_and] at hC₁ hC₂
  obtain ⟨⟨c₁, rfl⟩, _⟩ := hC₁; obtain ⟨⟨c₂, rfl⟩, _⟩ := hC₂
  dsimp only [Function.onFun, id]; rw [Finset.disjoint_left]
  intro v hv₁ hv₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
  exact hne (by rw [← hv₁, hv₂])

/-- A family `𝒞 : Set (Set V)` of vertex subsets is a vertex clique cover of `G` if every
member is a clique of `G` and their union is `Set.univ`. -/
def IsVertexCliqueCover (G : SimpleGraph V) (𝒞 : Set (Set V)) : Prop :=
  (∀ K ∈ 𝒞, G.IsClique K) ∧ ⋃₀ 𝒞 = Set.univ

lemma isVertexCliqueCover_iff {G : SimpleGraph V} {𝒞 : Set (Set V)} :
    IsVertexCliqueCover G 𝒞 ↔ (∀ K ∈ 𝒞, G.IsClique K) ∧ ⋃₀ 𝒞 = Set.univ := Iff.rfl

/-- The vertex clique cover number of `G`, defined as the chromatic number of `Gᶜ`. -/
noncomputable def vertexCliqueCoverNum (G : SimpleGraph V) : ℕ :=
  Gᶜ.chromaticNumber.toNat

/-- The color classes of any proper coloring `col : Gᶜ.Coloring α` form a vertex clique cover of
`G`. -/
theorem isVertexCliqueCover_of_cliqueCoverOfComplColoring [Fintype V] [DecidableEq V] {α : Type*}
    [Fintype α] [DecidableEq α] (G : SimpleGraph V) (col : Gᶜ.Coloring α) :
    IsVertexCliqueCover G (((cliqueCoverOfComplColoring G col).image
      (fun C : Finset V ↦ (C : Set V)) : Finset (Set V)) : Set (Set V)) := by
  rw [isVertexCliqueCover_iff]
  refine ⟨fun K hK ↦ ?_, ?_⟩
  · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hK
    rcases hK with ⟨C, hC, rfl⟩; exact isClique_of_mem_cliqueCoverOfComplColoring col hC
  · ext v; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨C, hC, hvC⟩ := exists_mem_cliqueCoverOfComplColoring G col v
    exact Set.mem_sUnion.mpr ⟨(C : Set V), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hC), hvC⟩

/-- The number of cliques in `cliqueCoverOfComplColoring G col` is bounded by `Fintype.card α`. -/
theorem card_cliqueCoverOfComplColoring_le [Fintype V] [DecidableEq V] {α : Type*} [Fintype α]
    [DecidableEq α] (G : SimpleGraph V) (col : Gᶜ.Coloring α) :
    (cliqueCoverOfComplColoring G col).card ≤ Fintype.card α :=
  (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans_eq Finset.card_univ)

/-- The baseline clique-cover heuristic applied to `cliqueCoverOfComplColoring G col` yields a
`k`-defensive dominating set of `G`. -/
theorem isKDefensiveDominatingSet_baselineCliqueCoverSet_of_complColoring [Fintype V]
    [LinearOrder V] {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (col : Gᶜ.Coloring α) :
    G.IsKDefensiveDominatingSet k
      (baselineCliqueCoverSet G k (cliqueCoverOfComplColoring G col) : Set V) :=
  isKDefensiveDominatingSet_baselineCliqueCoverSet k
    (fun _ hC ↦ isClique_of_mem_cliqueCoverOfComplColoring col hC)
    (exists_mem_cliqueCoverOfComplColoring G col)

/-- Every finite simple graph `G` admits a pairwise-disjoint clique cover of size at most
`vertexCliqueCoverNum G`. -/
theorem exists_cliqueCover_of_vertexCliqueCoverNum [Finite V] (G : SimpleGraph V) :
    ∃ 𝒞 : Finset (Finset V), 𝒞.card ≤ vertexCliqueCoverNum G ∧
      (𝒞 : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ C ∈ 𝒞, G.IsClique (C : Set V)) ∧ (∀ v : V, ∃ C ∈ 𝒞, v ∈ C) := by
  classical
  let _ := Fintype.ofFinite V
  have hfin : Gᶜ.Colorable (Fintype.card V) :=
    ⟨SimpleGraph.Coloring.mk (Fintype.equivFin V)
      (fun {u v} huv heq ↦ huv.ne ((Fintype.equivFin V).injective heq))⟩
  let m := Nat.find (⟨Fintype.card V, hfin⟩ : ∃ n, Gᶜ.Colorable n)
  have hm : Gᶜ.Colorable m := Nat.find_spec (⟨Fintype.card V, hfin⟩ : ∃ n, Gᶜ.Colorable n)
  have hle : Gᶜ.chromaticNumber ≤ m := hm.chromaticNumber_le
  have hge : (m : ℕ∞) ≤ Gᶜ.chromaticNumber := by
    unfold SimpleGraph.chromaticNumber
    exact le_iInf₂ fun k hk ↦ Nat.cast_le.mpr (not_lt.mp fun hlt ↦
      Nat.find_min (⟨Fintype.card V, hfin⟩ : ∃ n, Gᶜ.Colorable n) hlt hk)
  have heq : Gᶜ.chromaticNumber = (m : ℕ∞) := le_antisymm hle hge
  have hcol : Gᶜ.Colorable (vertexCliqueCoverNum G) := by
    rw [vertexCliqueCoverNum, heq, ENat.toNat_natCast]
    exact hm
  obtain ⟨col⟩ := hcol
  exact ⟨cliqueCoverOfComplColoring G col,
    (card_cliqueCoverOfComplColoring_le G col).trans_eq (Fintype.card_fin _),
    pairwiseDisjoint_cliqueCoverOfComplColoring G col,
    fun _ hC ↦ isClique_of_mem_cliqueCoverOfComplColoring col hC,
    exists_mem_cliqueCoverOfComplColoring G col⟩

/-- Disjoint union `K₃ ⊕ K₃` on `Fin 6`, realizing a strict baseline clique-cover improvement
over `|V| = 6` at `k = 2`. -/
def k3SumK3 : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `k3SumK3`. -/
instance decidableRel_k3SumK3 : DecidableRel k3SumK3.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val))))

/-- On `k3SumK3` with `k = 2`, the baseline clique-cover heuristic selects `{0, 1, 3, 4}` (size
`4 < 6`), proving `k3SumK3.kDefDomNumber 2 ≤ 4`. -/
theorem k3SumK3_baseline_witness :
    let 𝒞 : Finset (Finset (Fin 6)) := {{0, 1, 2}, {3, 4, 5}}
    (∀ C ∈ 𝒞, k3SumK3.IsClique (C : Set (Fin 6))) ∧ (∀ v : Fin 6, ∃ C ∈ 𝒞, v ∈ C) ∧
      baselineCliqueCoverSet k3SumK3 2 𝒞 = {0, 1, 3, 4} ∧
      (baselineCliqueCoverSet k3SumK3 2 𝒞).card < Fintype.card (Fin 6) ∧
      k3SumK3.IsKDefensiveDominatingSet 2 (baselineCliqueCoverSet k3SumK3 2 𝒞 : Set (Fin 6)) ∧
      k3SumK3.kDefDomNumber 2 ≤ 4 := by
  intro 𝒞
  have hcl : ∀ C ∈ 𝒞, k3SumK3.IsClique (C : Set (Fin 6)) := fun C hC x hx y hy hne ↦ by
    simp only [𝒞, Finset.mem_insert, Finset.mem_singleton] at hC
    simp only [Finset.mem_coe] at hx hy
    rcases hC with rfl | rfl <;> revert x y hx hy hne <;> decide
  have hcov : ∀ v : Fin 6, ∃ C ∈ 𝒞, v ∈ C := fun v ↦ by
    fin_cases v <;> first
      | exact ⟨{0, 1, 2}, by simp [𝒞], by decide⟩ | exact ⟨{3, 4, 5}, by simp [𝒞], by decide⟩
  have heval : baselineCliqueCoverSet k3SumK3 2 𝒞 = {0, 1, 3, 4} := by decide
  have hdef := isKDefensiveDominatingSet_baselineCliqueCoverSet 2 hcl hcov
  exact ⟨hcl, hcov, heval, by rw [heval]; decide, hdef,
    (k3SumK3.kDefDomNumber_le_of_isKDefensiveDominatingSet hdef).trans_eq (by rw [heval]; decide)⟩

end BaselineCliqueCover

/-! ### 2. Algorithm 2, Erratum 3, and Pool-Tracked Repair -/

section MatchingCliqueCover

variable {V : Type*}

/-- Deterministically select the lexicographically smallest pair in `S : Finset (V × V)`. -/
def chooseMinPair [LinearOrder V] (S : Finset (V × V)) : Option (V × V) :=
  if h : S.Nonempty then
    let m1 := (S.image Prod.fst).min' (h.image Prod.fst)
    let S1 := S.filter fun p ↦ p.1 = m1
    have h1 : S1.Nonempty := by
      obtain ⟨p, hp, hfst⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image Prod.fst))
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, hfst⟩⟩
    some (m1, (S1.image Prod.snd).min' (h1.image Prod.snd))
  else none

private lemma chooseMinPair_eq_none_iff [LinearOrder V] (S : Finset (V × V)) :
    chooseMinPair S = none ↔ S = ∅ := by
  unfold chooseMinPair; split_ifs with h
  · simp [Finset.nonempty_iff_ne_empty.mp h]
  · exact iff_of_true rfl (Finset.not_nonempty_iff_eq_empty.mp h)

private lemma chooseMinPair_eq_some_mem [LinearOrder V] {S : Finset (V × V)} {p : V × V}
    (hp : chooseMinPair S = some p) : p ∈ S := by
  unfold chooseMinPair at hp; split_ifs at hp with h
  let m1 := (S.image Prod.fst).min' (h.image Prod.fst)
  let S1 := S.filter fun q ↦ q.1 = m1
  have h1 : S1.Nonempty := by
    obtain ⟨q, hq, hfst⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image Prod.fst))
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, hfst⟩⟩
  obtain ⟨q, hq1, hsnd⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h1.image Prod.snd))
  have hqS := Finset.mem_filter.mp hq1
  have hpeq : p = q := Prod.ext (Option.some.inj hp ▸ hqS.2.symm) (Option.some.inj hp ▸ hsnd.symm)
  exact hpeq ▸ hqS.1

/-- Convert `S : Finset (V × V)` into a canonical duplicate-free list using at most `n` steps. -/
def pairsToList [LinearOrder V] : ℕ → Finset (V × V) → List (V × V)
  | 0, _ => []
  | n + 1, S =>
    match chooseMinPair S with
    | none => []
    | some p => p :: pairsToList n (S.erase p)

private lemma pairsToList_spec [LinearOrder V] :
    ∀ (n : ℕ) (S : Finset (V × V)), (pairsToList n S).Nodup ∧ (∀ p ∈ pairsToList n S, p ∈ S) ∧
        (S.card ≤ n → ∀ p, p ∈ pairsToList n S ↔ p ∈ S)
  | 0, S => ⟨List.nodup_nil, fun _ h ↦ False.elim (by cases h), fun hle p ↦ by
      have : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
      simp [this, pairsToList]⟩
  | n + 1, S => by
    rw [pairsToList]; cases h : chooseMinPair S with
    | none =>
      have hS := (chooseMinPair_eq_none_iff S).mp h
      exact ⟨List.nodup_nil, fun _ hmem ↦ False.elim (by cases hmem), fun _ p ↦ by simp [hS]⟩
    | some p =>
      have hpS := chooseMinPair_eq_some_mem h
      obtain ⟨hnd, hsub, hiff⟩ := pairsToList_spec n (S.erase p)
      refine ⟨List.nodup_cons.mpr ⟨fun hmem ↦ (Finset.mem_erase.mp (hsub p hmem)).1 rfl, hnd⟩,
        fun q hq ↦ ?_, fun hle q ↦ ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hql
        · exact hpS
        · exact Finset.mem_of_mem_erase (hsub q hql)
      · have hle' : (S.erase p).card ≤ n := by rw [Finset.card_erase_of_mem hpS]; omega
        rw [List.mem_cons, hiff hle', Finset.mem_erase]
        exact ⟨fun hq ↦ hq.elim (· ▸ hpS) (·.2),
          fun hq ↦ if hqp : q = p then Or.inl hqp else Or.inr ⟨hqp, hq⟩⟩

/-- A bipartite matching `M : Finset (V × V)` assigning defenders `e.1 ∈ A` to vertices
`e.2 ∈ B ∩ N[e.1]` injectively on both sides. -/
def IsBipartiteMatching (G : SimpleGraph V) (A B : Finset V) (M : Finset (V × V)) : Prop :=
  (∀ e ∈ M, e.1 ∈ A ∧ e.2 ∈ B ∧ e.1 ∈ G.closedNeighborSet e.2) ∧
    (M : Set (V × V)).InjOn Prod.fst ∧ (M : Set (V × V)).InjOn Prod.snd

lemma isBipartiteMatching_def (G : SimpleGraph V) (A B : Finset V) (M : Finset (V × V)) :
    IsBipartiteMatching G A B M =
      ((∀ e ∈ M, e.1 ∈ A ∧ e.2 ∈ B ∧ e.1 ∈ G.closedNeighborSet e.2) ∧
        (M : Set (V × V)).InjOn Prod.fst ∧ (M : Set (V × V)).InjOn Prod.snd) := rfl

@[simp, grind =]
lemma isBipartiteMatching_iff {G : SimpleGraph V} {A B M : Finset V} :
    IsBipartiteMatching G A B (M.map ⟨fun v ↦ (v, v), fun _ _ h ↦ (Prod.mk.inj h).1⟩) ↔
      ∀ v ∈ M, v ∈ A ∧ v ∈ B := by
  refine ⟨fun h v hv ↦ ?_, fun h ↦ ?_⟩
  · have hmem := h.1 (v, v) (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
    exact ⟨hmem.1, hmem.2.1⟩
  · refine ⟨fun e he ↦ ?_, fun _ h1 _ h2 heq ↦ ?_, fun _ h1 _ h2 heq ↦ ?_⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp he
      exact ⟨(h v hv).1, (h v hv).2, (G.mem_closedNeighborSet v v).mpr (.inl rfl)⟩
    · obtain ⟨v₁, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨v₂, _, rfl⟩ := Finset.mem_map.mp h2
      have h12 : v₁ = v₂ := heq
      subst h12; rfl
    · obtain ⟨v₁, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨v₂, _, rfl⟩ := Finset.mem_map.mp h2
      have h12 : v₁ = v₂ := heq
      subst h12; rfl

/-- A maximum-cardinality bipartite matching between `A` and `B` in `G`. -/
def IsMaxBipartiteMatching (G : SimpleGraph V) (A B : Finset V) (M : Finset (V × V)) : Prop :=
  IsBipartiteMatching G A B M ∧
    ∀ M' : Finset (V × V), IsBipartiteMatching G A B M' → M'.card ≤ M.card

lemma isMaxBipartiteMatching_def (G : SimpleGraph V) (A B : Finset V) (M : Finset (V × V)) :
    IsMaxBipartiteMatching G A B M = (IsBipartiteMatching G A B M ∧
      ∀ M' : Finset (V × V), IsBipartiteMatching G A B M' → M'.card ≤ M.card) := rfl

lemma isMaxBipartiteMatching_iff {G : SimpleGraph V} {A B : Finset V} {M : Finset (V × V)} :
    IsMaxBipartiteMatching G A B M ↔ IsBipartiteMatching G A B M ∧
      ∀ M' : Finset (V × V), IsBipartiteMatching G A B M' → M'.card ≤ M.card := Iff.rfl

/-- Finset of all bipartite defense pairs `(d, v) ∈ A ×ˢ B` with `d ∈ N[v]`. -/
def bipartiteMatchEdges [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : Finset (V × V) :=
  (A ×ˢ B).filter fun e ↦ e.1 = e.2 ∨ G.Adj e.1 e.2

private lemma mem_bipartiteMatchEdges_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} {e : V × V} :
    e ∈ bipartiteMatchEdges G A B ↔ e.1 ∈ A ∧ e.2 ∈ B ∧ e.1 ∈ G.closedNeighborSet e.2 := by
  simp only [bipartiteMatchEdges, Finset.mem_filter, Finset.mem_product,
    SimpleGraph.mem_closedNeighborSet, SimpleGraph.adj_comm]; tauto

/-- Boolean check whether a list of pairs `l` has pairwise disjoint first and second coordinates. -/
def isMatchingList [DecidableEq V] : List (V × V) → Bool
  | [] => true
  | e :: l => l.all (fun e' ↦ decide (e.1 ≠ e'.1 ∧ e.2 ≠ e'.2)) && isMatchingList l

private lemma isMatchingList_eq_true_iff [DecidableEq V] {l : List (V × V)} :
    isMatchingList l = true ↔ l.Pairwise fun a b ↦ a.1 ≠ b.1 ∧ a.2 ≠ b.2 := by
  induction l with
  | nil => simp [isMatchingList]
  | cons e l ih =>
    simp only [isMatchingList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.pairwise_cons, ih]

private lemma isMatchingList_of_pairwise [DecidableEq V] {l : List (V × V)}
    (hl : l.Pairwise fun a b ↦ a.1 ≠ b.1 ∧ a.2 ≠ b.2) :
    l.Nodup ∧ (l.toFinset : Set (V × V)).InjOn Prod.fst ∧
      (l.toFinset : Set (V × V)).InjOn Prod.snd := by
  have hpair : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → x.1 ≠ y.1 ∧ x.2 ≠ y.2 := by
    intro x hx y hy hne; induction hl with
    | nil => cases hx
    | @cons a t ha _ ih =>
      rcases List.mem_cons.mp hx with rfl | hxt <;> rcases List.mem_cons.mp hy with rfl | hyt
      · exact absurd rfl hne
      · exact ha y hyt
      · exact ⟨(ha x hxt).1.symm, (ha x hxt).2.symm⟩
      · exact ih hxt hyt
  refine ⟨hl.imp fun h heq ↦ h.1 (congrArg Prod.fst heq), fun x hx y hy heq ↦ ?_,
    fun x hx y hy heq ↦ ?_⟩
  · by_contra hne; exact (hpair x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) hne).1 heq
  · by_contra hne; exact (hpair x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) hne).2 heq

/-- Computable maximum-cardinality bipartite matching between `A` and `B` in `G`. -/
def maxBipartiteMatching [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : Finset (V × V) :=
  let E := bipartiteMatchEdges G A B
  let edges := pairsToList E.card E
  let best := (edges.sublists.filter isMatchingList).foldl
    (fun acc l ↦ if acc.length < l.length then l else acc) []
  best.toFinset

private lemma maxBipartiteMatching_foldl_inv (P : List (V × V) → Prop) :
    ∀ (f : List (List (V × V))), (∀ l ∈ f, P l) → ∀ init : List (V × V), P init →
      P (f.foldl (fun acc l ↦ if acc.length < l.length then l else acc) init) ∧
        init.length ≤
          (f.foldl (fun acc l ↦ if acc.length < l.length then l else acc) init).length ∧
        ∀ l ∈ f, l.length ≤
          (f.foldl (fun acc l ↦ if acc.length < l.length then l else acc) init).length
  | [], _, init, hinit => ⟨hinit, le_rfl, fun _ h ↦ False.elim (by cases h)⟩
  | x :: xs, hf, init, hinit => by
    simp only [List.foldl_cons]
    let init' := if init.length < x.length then x else init
    have hinit' : P init' := by
      dsimp only [init']; split_ifs <;> [exact hf x (by simp); exact hinit]
    obtain ⟨hP, hle1, hle2⟩ :=
      maxBipartiteMatching_foldl_inv P xs (fun l hl ↦ hf l (List.mem_cons_of_mem x hl)) init' hinit'
    refine ⟨hP, (by dsimp only [init']; split_ifs <;> omega : init.length ≤ init'.length).trans
      hle1, fun l hl ↦ ?_⟩
    rcases List.mem_cons.mp hl with rfl | hlm
    · exact (by dsimp only [init']; split_ifs <;> omega : l.length ≤ init'.length).trans hle1
    · exact hle2 l hlm

/-- `maxBipartiteMatching G A B` is a maximum bipartite matching between `A` and `B` in `G`. -/
theorem isMaxBipartiteMatching_maxBipartiteMatching [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    IsMaxBipartiteMatching G A B (maxBipartiteMatching G A B) := by
  let E := bipartiteMatchEdges G A B; let edges := pairsToList E.card E
  obtain ⟨hedges_nd, hedges_sub, hedges_iff⟩ := pairsToList_spec E.card E
  let candidates := edges.sublists.filter isMatchingList
  let P : List (V × V) → Prop := fun l ↦ isMatchingList l = true ∧ ∀ e ∈ l, e ∈ E
  have hinv := maxBipartiteMatching_foldl_inv P candidates (fun l hl ↦ by
      simp only [candidates, List.mem_filter, List.mem_sublists] at hl
      exact ⟨hl.2, fun e he ↦ hedges_sub e (hl.1.subset he)⟩)
    [] ⟨rfl, fun _ h ↦ False.elim (by cases h)⟩
  set best := candidates.foldl (fun acc l ↦ if acc.length < l.length then l else acc) []
  obtain ⟨⟨hmatch, hsub⟩, _, hmax⟩ := hinv
  obtain ⟨hnodup, hinj1, hinj2⟩ := isMatchingList_of_pairwise (isMatchingList_eq_true_iff.mp hmatch)
  refine ⟨⟨fun e he ↦ (mem_bipartiteMatchEdges_iff G).mp (hsub e (List.mem_toFinset.mp he)),
    hinj1, hinj2⟩, fun M' hM' ↦ ?_⟩
  let l' := edges.filter fun e ↦ decide (e ∈ M'); have hl'_nd : l'.Nodup := hedges_nd.filter _
  have hl'_toFinset : l'.toFinset = M' := by
    ext e; simp only [l', List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    rw [hedges_iff le_rfl]
    exact ⟨(·.2), fun he ↦ ⟨(mem_bipartiteMatchEdges_iff G).mpr (hM'.1 e he), he⟩⟩
  have hl'_match : isMatchingList l' = true := by
    rw [isMatchingList_eq_true_iff]
    refine (List.nodup_iff_pairwise_ne.mp hl'_nd).imp_of_mem fun {a b} ha hb hne ↦ ?_
    have haM : a ∈ M' := by simpa [l'] using (List.mem_filter.mp ha).2
    have hbM : b ∈ M' := by simpa [l'] using (List.mem_filter.mp hb).2
    exact ⟨fun h1 ↦ hne (hM'.2.1 haM hbM h1), fun h2 ↦ hne (hM'.2.2 haM hbM h2)⟩
  have hlen := hmax l' (by
    simp only [candidates, List.mem_filter, List.mem_sublists]
    exact ⟨List.filter_sublist, hl'_match⟩)
  have hl'_card : M'.card = l'.length := by
    rw [← hl'_toFinset]; exact List.toFinset_card_of_nodup hl'_nd
  have hbest_card : (maxBipartiteMatching G A B).card = best.length := by
    simpa [maxBipartiteMatching, E, edges, candidates, best] using
      List.toFinset_card_of_nodup hnodup
  omega

/-- Insert a clique `C` into a list already sorted by descending cardinality. -/
def insertCliqueDesc (C : Finset V) : List (Finset V) → List (Finset V)
  | [] => [C]
  | C' :: cs => if C'.card ≤ C.card then C :: C' :: cs else C' :: insertCliqueDesc C cs

/-- Sort a list of cliques by descending cardinality. -/
def sortCliquesDesc : List (Finset V) → List (Finset V)
  | [] => []
  | C :: cs => insertCliqueDesc C (sortCliquesDesc cs)

private lemma perm_insertCliqueDesc (C : Finset V) (cs : List (Finset V)) :
    (insertCliqueDesc C cs).Perm (C :: cs) := by
  induction cs with
  | nil => exact List.Perm.refl _
  | cons C' cs ih =>
    dsimp [insertCliqueDesc]; split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons C').trans (List.Perm.swap C C' cs)

lemma perm_sortCliquesDesc (𝒞 : List (Finset V)) : (sortCliquesDesc 𝒞).Perm 𝒞 := by
  induction 𝒞 with
  | nil => exact List.Perm.refl _
  | cons C cs ih => exact (perm_insertCliqueDesc C _).trans (ih.cons C)

/-- Single step of the unpooled matching-reduced clique-cover heuristic. -/
def alg2UnpooledStep [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (D C : Finset V) : Finset V :=
  let M := maxBipartiteMatching G D C; let U := C \ M.image Prod.snd
  D ∪ topDegSubset G (min k U.card) U

lemma alg2UnpooledStep_def [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (D C : Finset V) : alg2UnpooledStep G k D C =
      D ∪ topDegSubset G (min k (C \ (maxBipartiteMatching G D C).image Prod.snd).card)
        (C \ (maxBipartiteMatching G D C).image Prod.snd) := rfl

/-- Iterated fold of the unpooled matching-reduced clique-cover heuristic over `𝒞`. -/
def alg2UnpooledFold [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (𝒞 : List (Finset V)) : Finset V :=
  𝒞.foldl (alg2UnpooledStep G k) ∅

lemma alg2UnpooledFold_def [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (𝒞 : List (Finset V)) :
    alg2UnpooledFold G k 𝒞 = 𝒞.foldl (alg2UnpooledStep G k) ∅ := rfl

/-- Adjacency witness predicate for the `7`-vertex unpooled matching-heuristic counterexample graph.
-/
abbrev erratum3Rel (u v : Fin 7) : Prop :=
  (u.val < 3 ∧ v.val < 3) ∨ ((u = 3 ∨ u = 4) ∧ (v = 3 ∨ v = 4)) ∨
  ((u = 5 ∨ u = 6) ∧ (v = 5 ∨ v = 6)) ∨
  (u = 0 ∧ (v = 3 ∨ v = 5)) ∨ (u = 1 ∧ (v = 4 ∨ v = 6))

/-- The `7`-vertex counterexample graph with cliques `{0, 1, 2}`, `{3, 4}`, `{5, 6}` and cross
edges `0—3`, `1—4`, `0—5`, `1—6`. -/
def erratum3Graph : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ (erratum3Rel u v ∨ erratum3Rel v u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `erratum3Graph`. -/
instance decidableRel_erratum3Graph : DecidableRel erratum3Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ (erratum3Rel u v ∨ erratum3Rel v u)))

/-- Descending clique partition `[{0, 1, 2}, {3, 4}, {5, 6}]` of `erratum3Graph`. -/
def erratum3Cliques : List (Finset (Fin 7)) := [{0, 1, 2}, {3, 4}, {5, 6}]

private lemma erratum3_pair_matching {a b : Fin 7} {B : Finset (Fin 7)} (hne : a ≠ b)
    (ha : (0 : Fin 7) ∈ erratum3Graph.closedNeighborSet a)
    (hb : (1 : Fin 7) ∈ erratum3Graph.closedNeighborSet b) (haB : a ∈ B) (hbB : b ∈ B) :
    IsBipartiteMatching erratum3Graph {0, 1} B {(0, a), (1, b)} := by
  refine ⟨fun e he ↦ ?_, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> [exact ⟨by simp, haB, ha⟩; exact ⟨by simp, hbB, hb⟩]
  all_goals
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

private lemma erratum3_maxMatch_sat {B : Finset (Fin 7)} {M W : Finset (Fin 7 × Fin 7)}
    (hM : IsMaxBipartiteMatching erratum3Graph {0, 1} B M)
    (hB : B.card = 2) (hW : IsBipartiteMatching erratum3Graph {0, 1} B W) (hWc : W.card = 2) :
    M.image Prod.snd = B :=
  Finset.eq_of_subset_of_card_le
    (fun _ hu ↦ let ⟨_, he, h⟩ := Finset.mem_image.mp hu; h ▸ (hM.1.1 _ he).2.1)
    (by rw [hB, Finset.card_image_of_injOn hM.1.2.2, ← hWc]; exact hM.2 W hW)

/-- Counterexample showing that matching against all accumulated defenders `D` without tracking a
reusable pool can fail to produce a `k`-defensive dominating set. -/
theorem erratum_three_alg2_unpooled_counterexample :
    (∀ C ∈ erratum3Cliques, erratum3Graph.IsClique (C : Set (Fin 7))) ∧
    erratum3Cliques.Pairwise Disjoint ∧ (∀ v : Fin 7, ∃ C ∈ erratum3Cliques, v ∈ C) ∧
    sortCliquesDesc erratum3Cliques = erratum3Cliques ∧
    alg2UnpooledFold erratum3Graph 2 erratum3Cliques = ({0, 1} : Finset (Fin 7)) ∧
    (∀ M₁ M₂ M₃ : Finset (Fin 7 × Fin 7),
      IsMaxBipartiteMatching erratum3Graph ∅ {0, 1, 2} M₁ →
      let D₁ := topDegSubset erratum3Graph (min 2 ({0, 1, 2} \ M₁.image Prod.snd).card)
        ({0, 1, 2} \ M₁.image Prod.snd)
      IsMaxBipartiteMatching erratum3Graph D₁ {3, 4} M₂ →
      let D₂ := D₁ ∪ topDegSubset erratum3Graph (min 2 ({3, 4} \ M₂.image Prod.snd).card)
        ({3, 4} \ M₂.image Prod.snd)
      IsMaxBipartiteMatching erratum3Graph D₂ {5, 6} M₃ →
      D₂ ∪ topDegSubset erratum3Graph (min 2 ({5, 6} \ M₃.image Prod.snd).card)
        ({5, 6} \ M₃.image Prod.snd) = ({0, 1} : Finset (Fin 7))) ∧
    ¬ erratum3Graph.IsKDefensiveDominatingSet 2 (({0, 1} : Finset (Fin 7)) : Set (Fin 7)) ∧
    (erratum3Graph.finsetClosedNeighborFinset {3, 5} ∩ ({0, 1} : Finset (Fin 7))).card = 1 := by
  have hcl : ∀ C ∈ erratum3Cliques, erratum3Graph.IsClique (C : Set (Fin 7)) :=
    fun C hC x hx y hy hne ↦ by
      simp only [erratum3Cliques, List.mem_cons, List.not_mem_nil, or_false] at hC
      simp only [Finset.mem_coe] at hx hy
      rcases hC with rfl | rfl | rfl <;> revert x y hx hy hne <;> decide
  have hcov : ∀ v : Fin 7, ∃ C ∈ erratum3Cliques, v ∈ C := fun v ↦ by
    fin_cases v <;> first
      | exact ⟨{0, 1, 2}, by simp [erratum3Cliques], by decide⟩
      | exact ⟨{3, 4}, by simp [erratum3Cliques], by decide⟩
      | exact ⟨{5, 6}, by simp [erratum3Cliques], by decide⟩
  have hany : ∀ M₁ M₂ M₃ : Finset (Fin 7 × Fin 7),
      IsMaxBipartiteMatching erratum3Graph ∅ {0, 1, 2} M₁ →
      let D₁ := topDegSubset erratum3Graph (min 2 ({0, 1, 2} \ M₁.image Prod.snd).card)
        ({0, 1, 2} \ M₁.image Prod.snd)
      IsMaxBipartiteMatching erratum3Graph D₁ {3, 4} M₂ →
      let D₂ := D₁ ∪ topDegSubset erratum3Graph (min 2 ({3, 4} \ M₂.image Prod.snd).card)
        ({3, 4} \ M₂.image Prod.snd)
      IsMaxBipartiteMatching erratum3Graph D₂ {5, 6} M₃ →
      D₂ ∪ topDegSubset erratum3Graph (min 2 ({5, 6} \ M₃.image Prod.snd).card)
        ({5, 6} \ M₃.image Prod.snd) = ({0, 1} : Finset (Fin 7)) := by
    intro M₁ M₂ M₃ hM₁ D₁ hM₂ D₂ hM₃
    have hM1e : M₁ = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ Finset.notMem_empty _ (hM₁.1.1 e he).1
    have hD1 : D₁ = {0, 1} := by dsimp only [D₁]; rw [hM1e]; decide
    have hW2 := erratum3_pair_matching (a := 3) (b := 4) (B := {3, 4}) (by decide)
      (Or.inr (by decide)) (Or.inr (by decide)) (by decide) (by decide)
    have hM2_eq := erratum3_maxMatch_sat (hD1 ▸ hM₂) (by decide) hW2 (by decide)
    have hD2 : D₂ = {0, 1} := by dsimp only [D₂]; rw [hM2_eq, Finset.sdiff_self, hD1]; decide
    have hW3 := erratum3_pair_matching (a := 5) (b := 6) (B := {5, 6}) (by decide)
      (Or.inr (by decide)) (Or.inr (by decide)) (by decide) (by decide)
    have hM3_eq := erratum3_maxMatch_sat (hD2 ▸ hM₃) (by decide) hW3 (by decide)
    rw [hM3_eq, Finset.sdiff_self, hD2]; decide
  have hcard35 : (erratum3Graph.finsetClosedNeighborFinset {3, 5} ∩ {0, 1}).card = 1 := by
    have hN : erratum3Graph.finsetClosedNeighborFinset {3, 5} ∩ {0, 1} = {0} := by
      ext v; rw [Finset.mem_inter, SimpleGraph.mem_finsetClosedNeighborFinset]; revert v; decide
    rw [hN]; decide
  have hnot : ¬ erratum3Graph.IsKDefensiveDominatingSet 2
      (({0, 1} : Finset (Fin 7)) : Set (Fin 7)) := fun h ↦ by
    have hh := (erratum3Graph.isKDefensiveDominatingSet_coe_iff_hall (by decide) {0, 1}).mp h
      {3, 5} (by decide)
    rw [hcard35] at hh; revert hh; decide
  exact ⟨hcl, by decide, hcov, by decide, by decide, hany, hnot, hcard35⟩

/-- Pool-tracked step for the matching-reduced clique-cover heuristic. -/
def alg2PooledStep [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (state : Finset V × Finset V × Finset V) (C : Finset V) :
    Finset V × Finset V × Finset V :=
  let M := maxBipartiteMatching G state.2.2 C
  let U := C \ M.image Prod.snd; let W := topDegSubset G (min k U.card) U
  let P' := if k ≤ U.card then (state.2.2 \ M.image Prod.fst) ∪ W else state.2.2 \ M.image Prod.fst
  (state.1 ∪ C, state.2.1 ∪ W, P')

lemma alg2PooledStep_def [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (state : Finset V × Finset V × Finset V) (C : Finset V) :
    alg2PooledStep G k state C =
      (let M := maxBipartiteMatching G state.2.2 C
       let U := C \ M.image Prod.snd
       let W := topDegSubset G (min k U.card) U
       let P' := if k ≤ U.card then (state.2.2 \ M.image Prod.fst) ∪ W
                 else state.2.2 \ M.image Prod.fst
       (state.1 ∪ C, state.2.1 ∪ W, P')) := rfl

/-- Fold of `alg2PooledStep` returning `(covered, D, pool)`. -/
def alg2PooledFold [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (𝒞 : List (Finset V)) : Finset V × Finset V × Finset V :=
  𝒞.foldl (alg2PooledStep G k) (∅, ∅, ∅)

lemma alg2PooledFold_def [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (𝒞 : List (Finset V)) :
    alg2PooledFold G k 𝒞 = 𝒞.foldl (alg2PooledStep G k) (∅, ∅, ∅) := rfl

/-- Defender set returned by the pool-tracked matching-reduced clique-cover heuristic. -/
def alg2Pooled [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (𝒞 : List (Finset V)) : Finset V :=
  (alg2PooledFold G k 𝒞).2.1

lemma alg2Pooled_def [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (𝒞 : List (Finset V)) :
    alg2Pooled G k 𝒞 = (alg2PooledFold G k 𝒞).2.1 := rfl

private lemma isPoolValid_alg2PooledStep [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) {covered D P C : Finset V}
    (hvalid : G.IsPoolValid k (covered : Set V) (D : Set V) (P : Set V))
    (hDC : D ⊆ covered) (hC : G.IsClique (C : Set V)) (hdisj : Disjoint covered C) :
    let st' := alg2PooledStep G k (covered, D, P) C
    G.IsPoolValid k (st'.1 : Set V) (st'.2.1 : Set V) (st'.2.2 : Set V) ∧ st'.2.1 ⊆ st'.1 := by
  classical
  dsimp only [alg2PooledStep]
  set M := maxBipartiteMatching G P C
  set Vm := M.image Prod.snd; set Qm := M.image Prod.fst
  set U := C \ Vm; set W := topDegSubset G (min k U.card) U
  have hM := (isMaxBipartiteMatching_maxBipartiteMatching G P C).1
  have hVC : (Vm : Set V) ⊆ (C : Set V) := fun _ hu ↦
    let ⟨_, he, h⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu); h ▸ (hM.1 _ he).2.1
  have hQP : (Qm : Set V) ⊆ (P : Set V) := fun _ hd ↦
    let ⟨_, he, h⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hd); h ▸ (hM.1 _ he).1
  have hex : ∀ v : V, v ∈ Vm → ∃ e ∈ M, e.2 = v := fun _ hv ↦ Finset.mem_image.mp hv
  let m : V → V := fun v ↦ if hv : v ∈ Vm then (hex v hv).choose.1 else v
  have hm_spec : ∀ v (hv : v ∈ Vm), (hex v hv).choose ∈ M ∧ (hex v hv).choose.2 = v :=
    fun v hv ↦ (hex v hv).choose_spec
  have hm_inj : Set.InjOn m (Vm : Set V) := fun v₁ hv₁ v₂ hv₂ heq ↦ by
    have hv1 : v₁ ∈ Vm := Finset.mem_coe.mp hv₁; have hv2 : v₂ ∈ Vm := Finset.mem_coe.mp hv₂
    have he1 := hm_spec v₁ hv1; have he2 := hm_spec v₂ hv₂
    rw [← he1.2, ← he2.2, hM.2.1 he1.1 he2.1 (by simpa [m, hv1, hv2] using heq)]
  have hm_map : ∀ v ∈ Vm, m v ∈ Qm ∧ m v ∈ G.closedNeighborSet v := fun v hv ↦ by
    have he := hm_spec v hv; have hm_eq : m v = (hex v hv).choose.1 := by simp [m, hv]
    have hnb : (hex v hv).choose.1 ∈ G.closedNeighborSet v := by
      have h1 := (hM.1 _ he.1).2.2; rwa [he.2] at h1
    exact ⟨hm_eq ▸ Finset.mem_image_of_mem Prod.fst he.1, hm_eq ▸ hnb⟩
  have hWC : (W : Set V) ⊆ (C : Set V) \ (Vm : Set V) := by
    rw [← Finset.coe_sdiff]; exact Finset.coe_subset.mpr (topDegSubset_subset G (min k U.card) U)
  have hW_cond : (k ≤ W.card ∧
      ((if k ≤ U.card then (P \ Qm) ∪ W else P \ Qm : Finset V) : Set V) =
        ((P : Set V) \ (Qm : Set V)) ∪ (W : Set V)) ∨
      ((W : Set V) = (C : Set V) \ (Vm : Set V) ∧
        ((if k ≤ U.card then (P \ Qm) ∪ W else P \ Qm : Finset V) : Set V) =
          (P : Set V) \ (Qm : Set V)) := by
    by_cases hkU : k ≤ U.card
    · left; refine ⟨?_, by simp [hkU, Finset.coe_union, Finset.coe_sdiff]⟩
      simp only [W, card_topDegSubset]; omega
    · right; have hUW : W = U :=
        topDegSubset_eq_self_of_le G (by rw [min_eq_right (Nat.le_of_not_ge hkU)])
      exact ⟨by rw [hUW, Finset.coe_sdiff], by simp [hkU, Finset.coe_sdiff]⟩
  have hstep := hvalid.step hC (Finset.disjoint_coe.mpr hdisj)
    (Finset.disjoint_coe.mpr (hdisj.mono_left hDC)) hVC hQP hm_inj hm_map hWC hW_cond
  exact ⟨by simpa [Finset.coe_union] using hstep,
    Finset.union_subset (hDC.trans Finset.subset_union_left)
      ((topDegSubset_subset G (min k U.card) U).trans
        (Finset.sdiff_subset.trans Finset.subset_union_right))⟩

private lemma isPoolValid_alg2PooledFold_aux [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    ∀ (𝒞 : List (Finset V)) (covered D P : Finset V),
      G.IsPoolValid k (covered : Set V) (D : Set V) (P : Set V) → D ⊆ covered →
      (∀ C ∈ 𝒞, G.IsClique (C : Set V)) → 𝒞.Pairwise Disjoint →
      (∀ C ∈ 𝒞, Disjoint covered C) →
      let st' := 𝒞.foldl (alg2PooledStep G k) (covered, D, P)
      G.IsPoolValid k (st'.1 : Set V) (st'.2.1 : Set V) (st'.2.2 : Set V) ∧
        (∀ C ∈ 𝒞, C ⊆ st'.1) ∧ covered ⊆ st'.1
  | [], _, _, _, hv, _, _, _, _ => ⟨hv, fun _ h ↦ False.elim (by cases h), Finset.Subset.rfl⟩
  | C :: cs, covered, D, P, hvalid, hDC, hcl, hpair, hdisj => by
    rw [List.foldl_cons]
    obtain ⟨hvalid1, hDC1⟩ := isPoolValid_alg2PooledStep G k hvalid hDC (hcl C (by simp))
      (hdisj C (by simp))
    have hdisj1 : ∀ C' ∈ cs, Disjoint (alg2PooledStep G k (covered, D, P) C).1 C' := fun C' hC' ↦
      Finset.disjoint_union_left.mpr
        ⟨hdisj C' (List.mem_cons_of_mem C hC'), (List.pairwise_cons.mp hpair).1 C' hC'⟩
    obtain ⟨hvalid_f, hmem_f, hcov_f⟩ := isPoolValid_alg2PooledFold_aux G k cs _ _ _ hvalid1 hDC1
      (fun C' hC' ↦ hcl C' (List.mem_cons_of_mem C hC')) (List.pairwise_cons.mp hpair).2 hdisj1
    refine ⟨hvalid_f, fun C' hC' ↦ ?_, Finset.subset_union_left.trans hcov_f⟩
    rcases List.mem_cons.mp hC' with rfl | hC'cs
    · exact Finset.subset_union_right.trans hcov_f
    · exact hmem_f C' hC'cs

/-- **Pool-tracked matching-heuristic soundness**: on every finite pairwise-disjoint clique
partition `𝒞`, `alg2Pooled G k 𝒞` is a `k`-defensive dominating set of `G`. -/
theorem isKDefensiveDominatingSet_alg2Pooled [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) {𝒞 : List (Finset V)}
    (hcl : ∀ C ∈ 𝒞, G.IsClique (C : Set V)) (hpair : 𝒞.Pairwise Disjoint)
    (hcov : ∀ v : V, ∃ C ∈ 𝒞, v ∈ C) :
    G.IsKDefensiveDominatingSet k (alg2Pooled G k 𝒞 : Set V) := by
  obtain ⟨hvalid, hmem, _⟩ := isPoolValid_alg2PooledFold_aux G k 𝒞 ∅ ∅ ∅
    (by simpa using G.isPoolValid_empty k) (Finset.Subset.refl _) hcl hpair
    (fun _ _ ↦ Finset.disjoint_empty_left _)
  exact hvalid.isKDefensiveDominatingSet fun v _ ↦
    let ⟨C, hC, hvC⟩ := hcov v; Finset.mem_coe.mpr (hmem C hC hvC)

/-- **Pool-tracked matching-heuristic soundness** under descending cardinality sort
`sortCliquesDesc 𝒞`. -/
theorem isKDefensiveDominatingSet_alg2Pooled_sortDesc [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {𝒞 : List (Finset V)}
    (hcl : ∀ C ∈ 𝒞, G.IsClique (C : Set V)) (hpair : 𝒞.Pairwise Disjoint)
    (hcov : ∀ v : V, ∃ C ∈ 𝒞, v ∈ C) :
    G.IsKDefensiveDominatingSet k (alg2Pooled G k (sortCliquesDesc 𝒞) : Set V) := by
  have hperm := perm_sortCliquesDesc 𝒞
  exact isKDefensiveDominatingSet_alg2Pooled G k (fun _ hC ↦ hcl _ (hperm.mem_iff.mp hC))
    (hpair.perm hperm.symm fun {_ _} h ↦ h.symm)
    fun v ↦ let ⟨C, hC, hv⟩ := hcov v; ⟨C, hperm.mem_iff.mpr hC, hv⟩

/-- Concrete witness verifying that `alg2Pooled erratum3Graph 2 erratum3Cliques` returns
`{0, 1, 5, 6}`, which is `2`-defensive dominating on `erratum3Graph`. -/
theorem erratum3_alg2Pooled_witness :
    alg2Pooled erratum3Graph 2 erratum3Cliques = ({0, 1, 5, 6} : Finset (Fin 7)) ∧
      erratum3Graph.IsKDefensiveDominatingSet 2
        (({0, 1, 5, 6} : Finset (Fin 7)) : Set (Fin 7)) := by
  have heval : alg2Pooled erratum3Graph 2 erratum3Cliques = {0, 1, 5, 6} := by decide
  have h := erratum_three_alg2_unpooled_counterexample
  exact ⟨heval, heval ▸ isKDefensiveDominatingSet_alg2Pooled erratum3Graph 2 h.1 h.2.1 h.2.2.1⟩

end MatchingCliqueCover

end Papers.arxiv_2605_17982
