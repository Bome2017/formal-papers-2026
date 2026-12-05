module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jun Ge and Yamin Yu, "The bipartite analogue of a classical spanning tree enumeration formula,
Boolean functions, and their applications to counting odd spanning trees", arXiv:2602.13750v1,
https://arxiv.org/abs/2602.13750v1. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2602_13750.BooleanMoments
public import Papers.arxiv_2602_13750.BipartiteSpanningTrees
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Counting Odd Spanning Trees in Complete and Complete Bipartite Graphs

Formalization of Section 1 (`oddSpanningTreeCount`, Theorem `\label{Kn}`, and the odd-`n` note on
`lines 112–120`) and Section 4 (`\label{appl}`, `lines 230–291`, including the proof of Theorem
`\label{Kn}`, Theorem `\label{Kmn}`, and the even-part parity remark on `line 291`) of Jun Ge and
Yamin Yu, *The bipartite analogue of a classical spanning tree enumeration formula, Boolean
functions, and their applications to counting odd spanning trees*
(`odd_spanning_tree.tex`, arXiv:2602.13750).

## Main declarations

- `Papers.«arxiv-2602.13750».IsOddSpanningTree`, `Papers.«arxiv-2602.13750».isOddSpanningTree_def`,
  `Papers.«arxiv-2602.13750».isOddSpanningTree_iff`,
  `Papers.«arxiv-2602.13750».isOddSpanningTree_iff_degree`,
  `Papers.«arxiv-2602.13750».Iso.isOddSpanningTree_iff`,
  `Papers.«arxiv-2602.13750».IsOddSpanningTree.map_iso`:
  predicate for an odd spanning tree `T ≤ G` (every vertex has odd degree in `T`) and
  isomorphism invariance.
- `Papers.«arxiv-2602.13750».oddSpanningTreeCount`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_def`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_eq_ncard`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_le_spanningTreeCount`,
  `Papers.«arxiv-2602.13750».Iso.oddSpanningTreeCount_eq`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_eq_zero_of_odd_card`:
  count `τ_o(G)` of labeled odd spanning trees of `G`, monotonicity against `spanningTreeCount`,
  isomorphism invariance, and handshaking vanishing on odd-cardinality vertex types.
- `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeGraph_eq_sum_multinomial`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeGraph`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeGraph_fin`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeGraph_fin_of_two_le`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeGraph_of_odd`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeGraph_fin_piecewise`:
  even-exponent multinomial sum and binomial sign-sum formulas for `τ_o(K_n)`, including the
  odd-`n` vanishing and piecewise `[FCW]` formulation.
- `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeBipartiteGraph_eq_sum_multinomial`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeBipartiteGraph`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeBipartiteGraph_fin`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeBipartiteGraph_eq_zero_of_even`:
  bipartite multinomial product, binomial sign-sum formula for `τ_o(K_{m,n})`, and parity
  vanishing whenever either part has even cardinality.
- `Papers.«arxiv-2602.13750».isOddSpanningTree_starGraph_four`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeGraph_fin_two`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeGraph_fin_three`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeGraph_fin_four`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeBipartiteGraph_fin_one_three`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeBipartiteGraph_fin_three_three`,
  `Papers.«arxiv-2602.13750».exists_isOddSpanningTree_completeBipartiteGraph_fin_three_three`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeBipartiteGraph_fin_two_three`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeBipartiteGraph_fin_two_two`:
  explicit non-vacuity witnesses, small-graph evaluations, and parity-sharpness checks.

## Source correspondence

Corresponds to `odd_spanning_tree.tex`:

- Section 1 (`lines 100–101`, `104`): `Papers.«arxiv-2602.13750».IsOddSpanningTree`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount`.
- Theorem `\label{Kn}` (`lines 107–110`) and Section 4 proof (`lines 234–251`):
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeGraph_eq_sum_multinomial`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeGraph`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeGraph_fin`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeGraph_fin_of_two_le`.
- Section 1 odd-`n` Note (`lines 112–120`):
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_eq_zero_of_odd_card`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeGraph_of_odd`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeGraph_fin_piecewise`.
- Section 4 (`\label{appl}`, `lines 230–291`), Theorem `\label{Kmn}` (`lines 255–289`):
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeBipartiteGraph_eq_sum_multinomial`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeBipartiteGraph`,
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeBipartiteGraph_fin`.
- Section 4 even-part parity remark (`line 291`):
  `Papers.«arxiv-2602.13750».oddSpanningTreeCount_completeBipartiteGraph_eq_zero_of_even`.
-/

@[expose] public section

namespace Papers.arxiv_2602_13750

open SimpleGraph

/-! ### 1. Odd Spanning Trees and Basic Counting API -/

section OddSpanningTree

/-- An odd spanning tree of a simple graph `G` is a spanning tree `T ≤ G` in which every vertex
has odd neighborhood cardinality `(T.neighborSet v).ncard`. -/
def IsOddSpanningTree {V : Type*} (G T : SimpleGraph V) : Prop :=
  T ≤ G ∧ T.IsTree ∧ ∀ v : V, Odd (T.neighborSet v).ncard

/-- Definitional unfolding of `Papers.«arxiv-2602.13750».IsOddSpanningTree`. -/
theorem isOddSpanningTree_def {V : Type*} (G T : SimpleGraph V) :
    IsOddSpanningTree G T = (T ≤ G ∧ T.IsTree ∧ ∀ v : V, Odd (T.neighborSet v).ncard) :=
  rfl

/-- Characterization of `Papers.«arxiv-2602.13750».IsOddSpanningTree` as a conjunction of subgraph
inclusion, the tree property, and odd neighborhood cardinality at every vertex. -/
@[simp, grind =]
theorem isOddSpanningTree_iff {V : Type*} (G T : SimpleGraph V) :
    IsOddSpanningTree G T ↔ T ≤ G ∧ T.IsTree ∧ ∀ v : V, Odd (T.neighborSet v).ncard :=
  Iff.rfl

/-- Characterization of `Papers.«arxiv-2602.13750».IsOddSpanningTree` via `SimpleGraph.degree` on a
finite vertex type. -/
theorem isOddSpanningTree_iff_degree {V : Type*} [Fintype V] (G T : SimpleGraph V)
    [DecidableRel T.Adj] :
    IsOddSpanningTree G T ↔ T ≤ G ∧ T.IsTree ∧ ∀ v : V, Odd (T.degree v) := by
  simp [isOddSpanningTree_iff, T.ncard_neighborSet]

private lemma map_equiv_le_iff_odd {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (T : SimpleGraph V) :
    T.map e.toEquiv.toEmbedding ≤ G' ↔ T ≤ G := by
  rw [map_le_iff_le_comap]
  exact ⟨fun h u v huv ↦ e.map_adj_iff.mp (h huv), fun h u v huv ↦ e.map_adj_iff.mpr (h huv)⟩

private lemma ncard_neighborSet_map_equiv_odd {V W : Type*} (e : V ≃ W)
    (T : SimpleGraph V) (v : V) :
    ((T.map e.toEmbedding).neighborSet (e v)).ncard = (T.neighborSet v).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr ((Iso.map e T).mapNeighborSet v)).symm

private lemma map_symm_map_odd {V W : Type*} (e : V ≃ W) (T : SimpleGraph V) :
    (T.map e.toEmbedding).map e.symm.toEmbedding = T := by
  rw [map_map, show (⇑e.symm.toEmbedding ∘ ⇑e.toEmbedding) = id from funext e.symm_apply_apply,
    map_id]

/-- Graph isomorphisms preserve odd spanning trees. -/
theorem Iso.isOddSpanningTree_iff {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {T : SimpleGraph V} :
    IsOddSpanningTree G' (T.map e.toEquiv.toEmbedding) ↔ IsOddSpanningTree G T := by
  have htree : (T.map e.toEquiv.toEmbedding).IsTree ↔ T.IsTree :=
    (Iso.map e.toEquiv T).isTree_iff.symm
  rw [Papers.arxiv_2602_13750.isOddSpanningTree_iff,
    Papers.arxiv_2602_13750.isOddSpanningTree_iff,
    map_equiv_le_iff_odd e T, htree]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
  · have hdeg := ncard_neighborSet_map_equiv_odd e.toEquiv T v
    change ((T.map e.toEquiv.toEmbedding).neighborSet (e v)).ncard = (T.neighborSet v).ncard at hdeg
    rw [← hdeg]
    exact h (e v)
  · have hdeg := ncard_neighborSet_map_equiv_odd e.toEquiv T (e.toEquiv.symm w)
    change ((T.map e.toEquiv.toEmbedding).neighborSet (e.toEquiv (e.toEquiv.symm w))).ncard =
      (T.neighborSet (e.toEquiv.symm w)).ncard at hdeg
    rw [e.toEquiv.apply_symm_apply w] at hdeg
    rw [hdeg]
    exact h (e.toEquiv.symm w)

/-- Transporting an odd spanning tree along a graph isomorphism `e : G ≃g G'` yields an odd
spanning tree of `G'`. -/
theorem IsOddSpanningTree.map_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    {T : SimpleGraph V} (hT : IsOddSpanningTree G T) (e : G ≃g G') :
    IsOddSpanningTree G' (T.map e.toEquiv.toEmbedding) :=
  (Iso.isOddSpanningTree_iff e).mpr hT

/-- The number of labeled odd spanning trees of a simple graph `G`, defined as `Nat.card` of the
subtype of odd spanning trees `T` of `G`. -/
noncomputable def oddSpanningTreeCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {T : SimpleGraph V // IsOddSpanningTree G T}

/-- Definitional unfolding of `Papers.«arxiv-2602.13750».oddSpanningTreeCount`. -/
theorem oddSpanningTreeCount_def {V : Type*} (G : SimpleGraph V) :
    oddSpanningTreeCount G = Nat.card {T : SimpleGraph V // IsOddSpanningTree G T} :=
  rfl

/-- Characterization of `Papers.«arxiv-2602.13750».oddSpanningTreeCount` via `Set.ncard`. -/
theorem oddSpanningTreeCount_eq_ncard {V : Type*} (G : SimpleGraph V) :
    oddSpanningTreeCount G = {T : SimpleGraph V | IsOddSpanningTree G T}.ncard := by
  rw [oddSpanningTreeCount_def, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun ⟨T, h⟩ ↦ ⟨T, h⟩
      invFun := fun ⟨T, h⟩ ↦ ⟨T, h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- On a finite vertex type `V`, the number of odd spanning trees of `G` is at most the total
number of spanning trees of `G`. -/
theorem oddSpanningTreeCount_le_spanningTreeCount {V : Type*} [Finite V] (G : SimpleGraph V) :
    oddSpanningTreeCount G ≤ spanningTreeCount G := by
  rw [oddSpanningTreeCount_def, spanningTreeCount_def]
  refine Nat.card_le_card_of_injective
    (fun T ↦ ⟨T.1, ((isOddSpanningTree_iff G T.1).mp T.2).1,
      ((isOddSpanningTree_iff G T.1).mp T.2).2.1⟩)
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h))

/-- Graph isomorphisms preserve `Papers.«arxiv-2602.13750».oddSpanningTreeCount`. -/
theorem Iso.oddSpanningTreeCount_eq {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : oddSpanningTreeCount G = oddSpanningTreeCount G' := by
  let heq : {T : SimpleGraph V // IsOddSpanningTree G T} ≃
      {T' : SimpleGraph W // IsOddSpanningTree G' T'} :=
    { toFun := fun ⟨T, hT⟩ ↦ ⟨T.map e.toEquiv.toEmbedding, IsOddSpanningTree.map_iso hT e⟩
      invFun := fun ⟨T', hT'⟩ ↦
        ⟨T'.map e.symm.toEquiv.toEmbedding, IsOddSpanningTree.map_iso hT' e.symm⟩
      left_inv := fun ⟨T, _⟩ ↦ Subtype.ext (map_symm_map_odd e.toEquiv T)
      right_inv := fun ⟨T', _⟩ ↦ Subtype.ext (map_symm_map_odd e.symm.toEquiv T') }
  rw [oddSpanningTreeCount_def, oddSpanningTreeCount_def, Nat.card_congr heq]

/-- By the handshaking lemma, a simple graph on a finite vertex type of odd cardinality has zero
odd spanning trees. -/
theorem oddSpanningTreeCount_eq_zero_of_odd_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hodd : Odd (Fintype.card V)) : oddSpanningTreeCount G = 0 := by
  classical
  have hempty : IsEmpty {T : SimpleGraph V // IsOddSpanningTree G T} := by
    refine ⟨fun ⟨T, hT⟩ ↦ ?_⟩
    have hdeg : ∀ v : V, Odd (T.degree v) := ((isOddSpanningTree_iff_degree G T).mp hT).2.2
    have hsum := congrArg (Nat.cast : ℕ → ZMod 2) T.sum_degrees_eq_twice_card_edges
    have hlhs : ((∑ v : V, T.degree v : ℕ) : ZMod 2) = 1 := by
      push_cast
      have hterm : ∀ v : V, (T.degree v : ZMod 2) = 1 :=
        fun v ↦ (ZMod.natCast_eq_one_iff_odd).mpr (hdeg v)
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact (ZMod.natCast_eq_one_iff_odd).mpr hodd
    have hrhs : ((2 * T.edgeFinset.card : ℕ) : ZMod 2) = 0 := by
      rw [Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
    rw [hlhs, hrhs] at hsum
    exact one_ne_zero hsum
  rw [oddSpanningTreeCount_def, Nat.card_of_isEmpty]

end OddSpanningTree

/-! ### 2. Odd Spanning Trees of Complete Graphs (`K_n`) -/

section CompleteGraphOdd

private lemma even_sub_one_of_odd {k : ℕ} (hk : Odd k) : Even (k - 1) := by
  obtain ⟨m, rfl⟩ := hk
  exact ⟨m, by omega⟩

/-- For a finite vertex type `V` with `2 ≤ Fintype.card V`, the number of odd spanning trees of
`completeGraph V` equals the sum of `Nat.multinomial Finset.univ k` over all even-entry tuples `k`
summing to `Fintype.card V - 2`. -/
theorem oddSpanningTreeCount_completeGraph_eq_sum_multinomial {V : Type*} [Fintype V]
    [DecidableEq V] (hV : 2 ≤ Fintype.card V) :
    oddSpanningTreeCount (completeGraph V) =
      ∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset V) (Fintype.card V - 2)).filter
          (fun k ↦ ∀ v, Even (k v)),
        Nat.multinomial Finset.univ k := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let Anti := ↥((Finset.piAntidiag (Finset.univ : Finset V) (Fintype.card V - 2)).filter
    (fun k ↦ ∀ v, Even (k v)))
  let degMap : {T : SimpleGraph V // IsOddSpanningTree (completeGraph V) T} → Anti :=
    fun ⟨T, hT⟩ ↦
      let hT' := (isOddSpanningTree_iff (completeGraph V) T).mp hT
      ⟨fun v ↦ (T.neighborSet v).ncard - 1,
        Finset.mem_filter.mpr
          ⟨Finset.mem_piAntidiag.mpr ⟨hT'.2.1.sum_ncard_neighborSet_sub_one,
            fun _ _ ↦ Finset.mem_univ _⟩,
          fun v ↦ even_sub_one_of_odd (hT'.2.2 v)⟩⟩
  have hfib : ∀ k : Anti,
      {T : {T : SimpleGraph V // IsOddSpanningTree (completeGraph V) T} // degMap T = k} ≃
        {T : SimpleGraph V // T ≤ completeGraph V ∧ T.IsTree ∧
          ∀ v, (T.neighborSet v).ncard = k.1 v + 1} := by
    intro k
    refine
      { toFun := fun ⟨⟨T, hT⟩, hk⟩ ↦
          let hT' := (isOddSpanningTree_iff (completeGraph V) T).mp hT
          ⟨T, hT'.1, hT'.2.1, fun v ↦ by
            have hv : (T.neighborSet v).ncard - 1 = k.1 v :=
              congrFun (congrArg Subtype.val hk) v
            have hpos := hT'.2.1.pos_ncard_neighborSet v
            omega⟩
        invFun := fun ⟨T, hle, hT, hdeg⟩ ↦
          ⟨⟨T, (isOddSpanningTree_iff (completeGraph V) T).mpr
            ⟨hle, hT, fun v ↦ by
              rw [hdeg v]
              exact ((Finset.mem_filter.mp k.2).2 v).add_one⟩⟩,
            Subtype.ext <| funext fun v ↦ by
              dsimp only [degMap]
              rw [hdeg v]
              rfl⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  have hfib_card : ∀ k : Anti,
      Nat.card {T : {T : SimpleGraph V // IsOddSpanningTree (completeGraph V) T} //
          degMap T = k} =
        Nat.multinomial Finset.univ k.1 := by
    intro k
    have hk_sum : ∑ v : V, k.1 v = Fintype.card V - 2 :=
      (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp k.2).1).1
    have hsum_d : ∑ v : V, (k.1 v + 1) = 2 * Fintype.card V - 2 := by
      rw [Finset.sum_add_distrib, hk_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        mul_one]
      omega
    rw [Nat.card_congr (hfib k),
      natCard_spanningTree_completeGraph_degree_eq (fun v ↦ k.1 v + 1) (fun _ ↦ by omega) hsum_d]
    simp
  rw [oddSpanningTreeCount_def, ← Nat.card_congr (Equiv.sigmaFiberEquiv degMap), Nat.card_sigma]
  simp_rw [hfib_card]
  rw [Finset.sum_coe_sort
    ((Finset.piAntidiag (Finset.univ : Finset V) (Fintype.card V - 2)).filter
      (fun k ↦ ∀ v, Even (k v)))
    (fun k ↦ Nat.multinomial Finset.univ k)]

/-- Formula for the number of odd spanning trees of `completeGraph V` on any finite nonempty
vertex type `V`:
`(oddSpanningTreeCount (completeGraph V) : ℝ) =`
`(1 / 2 ^ |V|) * ∑ k ∈ range (|V| + 1), choose |V| k * (2 * k - |V|) ^ ((|V| : ℤ) - 2)`. -/
theorem oddSpanningTreeCount_completeGraph {V : Type*} [Fintype V] [Nonempty V] :
    (oddSpanningTreeCount (completeGraph V) : ℝ) =
      (1 / (2 : ℝ) ^ Fintype.card V) *
        ∑ k ∈ Finset.range (Fintype.card V + 1),
          (Nat.choose (Fintype.card V) k : ℝ) *
            (2 * (k : ℝ) - Fintype.card V) ^ ((Fintype.card V : ℤ) - 2) := by
  by_cases h1 : Fintype.card V = 1
  · have hodd : Odd (Fintype.card V) := by
      rw [h1]
      exact odd_one
    rw [oddSpanningTreeCount_eq_zero_of_odd_card (completeGraph V) hodd]
    simp only [Nat.cast_zero, h1, Nat.cast_one]
    have hzero := sum_choose_mul_two_mul_sub_zpow_eq_zero_of_odd (n := 1) (e := -1)
      (by decide) (by decide)
    rw [show (1 : ℤ) - 2 = -1 by norm_num]
    simpa using hzero
  · have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    have hV2 : 2 ≤ Fintype.card V := by omega
    set n := Fintype.card V
    have hiso : oddSpanningTreeCount (completeGraph V) =
        oddSpanningTreeCount (completeGraph (Fin n)) :=
      Iso.oddSpanningTreeCount_eq (Iso.completeGraph (Fintype.equivFin V))
    rw [hiso, oddSpanningTreeCount_completeGraph_eq_sum_multinomial (by simp [hV2]),
      Fintype.card_fin]
    have hmom := sum_signCube_sum_pow_eq_two_pow_mul_sum_multinomial (Fin n) (n - 2)
    rw [Fintype.card_fin, sum_signCube_comp_sum n (fun t ↦ t ^ (n - 2))] at hmom
    have hexp : ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) := (Int.ofNat_sub hV2).symm
    have hcast :
        ∑ k ∈ Finset.range (n + 1),
            (Nat.choose n k : ℝ) * (2 * (k : ℝ) - n) ^ ((n : ℤ) - 2) =
          ∑ k ∈ Finset.range (n + 1),
            (Nat.choose n k : ℝ) * (2 * (k : ℝ) - n) ^ (n - 2) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hexp, zpow_natCast]
    rw [hcast, hmom]
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    push_cast
    rw [← mul_assoc, one_div, inv_mul_cancel₀ h2, one_mul]

/-- Binomial sign-sum formula for `completeGraph (Fin n)` with `1 ≤ n`. -/
theorem oddSpanningTreeCount_completeGraph_fin {n : ℕ} (hn : 1 ≤ n) :
    (oddSpanningTreeCount (completeGraph (Fin n)) : ℝ) =
      (1 / (2 : ℝ) ^ n) *
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * (2 * (k : ℝ) - n) ^ ((n : ℤ) - 2) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa [Fintype.card_fin] using oddSpanningTreeCount_completeGraph (V := Fin n)

/-- Natural-exponent binomial sign-sum formula for `completeGraph (Fin n)` with `2 ≤ n`. -/
theorem oddSpanningTreeCount_completeGraph_fin_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (oddSpanningTreeCount (completeGraph (Fin n)) : ℝ) =
      (1 / (2 : ℝ) ^ n) *
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * (2 * (k : ℝ) - n) ^ (n - 2) := by
  rw [oddSpanningTreeCount_completeGraph_fin (by omega)]
  have hexp : ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) := (Int.ofNat_sub hn).symm
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hexp, zpow_natCast]

/-- On any finite vertex type `V` of odd cardinality, `completeGraph V` has zero odd spanning
trees. -/
theorem oddSpanningTreeCount_completeGraph_of_odd {V : Type*} [Fintype V]
    (hodd : Odd (Fintype.card V)) :
    oddSpanningTreeCount (completeGraph V) = 0 :=
  oddSpanningTreeCount_eq_zero_of_odd_card (completeGraph V) hodd

/-- Piecewise form of the odd spanning tree count for `completeGraph (Fin n)` (`1 ≤ n`),
evaluating to `0` when `n` is odd and `(1 / 2 ^ n) * ∑ k, choose n k * (2 * k - n) ^ (n - 2)`
when `n` is even. -/
theorem oddSpanningTreeCount_completeGraph_fin_piecewise {n : ℕ} (hn : 1 ≤ n) :
    (oddSpanningTreeCount (completeGraph (Fin n)) : ℝ) =
      if Odd n then 0
      else (1 / (2 : ℝ) ^ n) *
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * (2 * (k : ℝ) - n) ^ (n - 2) := by
  split_ifs with hodd
  · rw [oddSpanningTreeCount_completeGraph_of_odd (by simpa [Fintype.card_fin] using hodd),
      Nat.cast_zero]
  · have heven : Even n := Nat.not_odd_iff_even.mp hodd
    obtain ⟨m, rfl⟩ := heven
    have hn2 : 2 ≤ m + m := by omega
    exact oddSpanningTreeCount_completeGraph_fin_of_two_le hn2

end CompleteGraphOdd

/-! ### 3. Odd Spanning Trees of Complete Bipartite Graphs (`K_{m,n}`) -/

section CompleteBipartiteOdd

/-- For finite nonempty vertex parts `A` and `B`, the number of odd spanning trees of
`completeBipartiteGraph A B` factors as the product of the even-entry multinomial sums over
tuples on `A` summing to `Fintype.card B - 1` and tuples on `B` summing to
`Fintype.card A - 1`. -/
theorem oddSpanningTreeCount_completeBipartiteGraph_eq_sum_multinomial
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] :
    oddSpanningTreeCount (completeBipartiteGraph A B) =
      (∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset A) (Fintype.card B - 1)).filter
          (fun k ↦ ∀ u, Even (k u)),
        Nat.multinomial Finset.univ k) *
      (∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset B) (Fintype.card A - 1)).filter
          (fun l ↦ ∀ v, Even (l v)),
        Nat.multinomial Finset.univ l) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have hnt : Nontrivial (A ⊕ B) := ⟨⟨Sum.inl a₀, Sum.inr b₀, Sum.inl_ne_inr⟩⟩
  let AntiA := ↥((Finset.piAntidiag (Finset.univ : Finset A) (Fintype.card B - 1)).filter
    (fun k ↦ ∀ u, Even (k u)))
  let AntiB := ↥((Finset.piAntidiag (Finset.univ : Finset B) (Fintype.card A - 1)).filter
    (fun l ↦ ∀ v, Even (l v)))
  let degMap :
      {T : SimpleGraph (A ⊕ B) // IsOddSpanningTree (completeBipartiteGraph A B) T} →
        AntiA × AntiB :=
    fun ⟨T, hT⟩ ↦
      let hT' := (isOddSpanningTree_iff (completeBipartiteGraph A B) T).mp hT
      (⟨fun u ↦ (T.neighborSet (Sum.inl u)).ncard - 1,
          Finset.mem_filter.mpr
            ⟨Finset.mem_piAntidiag.mpr
              ⟨IsTree.sum_ncard_neighborSet_left_sub_one hT'.2.1 hT'.1,
                fun _ _ ↦ Finset.mem_univ _⟩,
            fun u ↦ even_sub_one_of_odd (hT'.2.2 (Sum.inl u))⟩⟩,
       ⟨fun v ↦ (T.neighborSet (Sum.inr v)).ncard - 1,
          Finset.mem_filter.mpr
            ⟨Finset.mem_piAntidiag.mpr
              ⟨IsTree.sum_ncard_neighborSet_right_sub_one hT'.2.1 hT'.1,
                fun _ _ ↦ Finset.mem_univ _⟩,
            fun v ↦ even_sub_one_of_odd (hT'.2.2 (Sum.inr v))⟩⟩)
  have hfib : ∀ p : AntiA × AntiB,
      {T : {T : SimpleGraph (A ⊕ B) // IsOddSpanningTree (completeBipartiteGraph A B) T} //
          degMap T = p} ≃
        {T : SimpleGraph (A ⊕ B) //
          T ≤ completeBipartiteGraph A B ∧ T.IsTree ∧
          (∀ u, (T.neighborSet (Sum.inl u)).ncard = p.1.1 u + 1) ∧
          (∀ v, (T.neighborSet (Sum.inr v)).ncard = p.2.1 v + 1)} := by
    intro p
    refine
      { toFun := fun ⟨⟨T, hT⟩, hp⟩ ↦
          let hT' := (isOddSpanningTree_iff (completeBipartiteGraph A B) T).mp hT
          ⟨T, hT'.1, hT'.2.1,
            fun u ↦ by
              have hu : (T.neighborSet (Sum.inl u)).ncard - 1 = p.1.1 u :=
                congrFun (congrArg Subtype.val (congrArg Prod.fst hp)) u
              have hpos := hT'.2.1.pos_ncard_neighborSet (Sum.inl u)
              omega,
            fun v ↦ by
              have hv : (T.neighborSet (Sum.inr v)).ncard - 1 = p.2.1 v :=
                congrFun (congrArg Subtype.val (congrArg Prod.snd hp)) v
              have hpos := hT'.2.1.pos_ncard_neighborSet (Sum.inr v)
              omega⟩
        invFun := fun ⟨T, hle, hT, hu, hv⟩ ↦
          ⟨⟨T, (isOddSpanningTree_iff (completeBipartiteGraph A B) T).mpr
            ⟨hle, hT, fun z ↦ by
              rcases z with u | v
              · rw [hu u]
                exact ((Finset.mem_filter.mp p.1.2).2 u).add_one
              · rw [hv v]
                exact ((Finset.mem_filter.mp p.2.2).2 v).add_one⟩⟩,
            Prod.ext
              (Subtype.ext <| funext fun u ↦ by dsimp only [degMap]; rw [hu u]; rfl)
              (Subtype.ext <| funext fun v ↦ by dsimp only [degMap]; rw [hv v]; rfl)⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl }
  have hfib_card : ∀ p : AntiA × AntiB,
      Nat.card {T : {T : SimpleGraph (A ⊕ B) //
          IsOddSpanningTree (completeBipartiteGraph A B) T} // degMap T = p} =
        Nat.multinomial Finset.univ p.1.1 * Nat.multinomial Finset.univ p.2.1 := by
    intro p
    rw [Nat.card_congr (hfib p), natCard_spanningTree_completeBipartiteGraph_degree_eq_succ,
      ite_eq_left_iff.mpr fun h ↦ absurd
        ⟨(Finset.mem_piAntidiag.mp (Finset.mem_filter.mp p.1.2).1).1,
         (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp p.2.2).1).1⟩ h]
  rw [oddSpanningTreeCount_def, ← Nat.card_congr (Equiv.sigmaFiberEquiv degMap), Nat.card_sigma]
  simp_rw [hfib_card, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_coe_sort
      ((Finset.piAntidiag (Finset.univ : Finset A) (Fintype.card B - 1)).filter
        (fun k ↦ ∀ u, Even (k u)))
      (fun k ↦ Nat.multinomial Finset.univ k),
    Finset.sum_coe_sort
      ((Finset.piAntidiag (Finset.univ : Finset B) (Fintype.card A - 1)).filter
        (fun l ↦ ∀ v, Even (l v)))
      (fun l ↦ Nat.multinomial Finset.univ l)]

/-- Binomial sign-sum formula for the number of odd spanning trees of the complete bipartite
graph `completeBipartiteGraph A B` on finite nonempty parts `A` and `B`. -/
theorem oddSpanningTreeCount_completeBipartiteGraph
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    (oddSpanningTreeCount (completeBipartiteGraph A B) : ℝ) =
      (1 / (2 : ℝ) ^ (Fintype.card A + Fintype.card B)) *
        (∑ i ∈ Finset.range (Fintype.card A + 1),
          (Nat.choose (Fintype.card A) i : ℝ) * (2 * (i : ℝ) - Fintype.card A) ^
            (Fintype.card B - 1)) *
        (∑ j ∈ Finset.range (Fintype.card B + 1),
          (Nat.choose (Fintype.card B) j : ℝ) * (2 * (j : ℝ) - Fintype.card B) ^
            (Fintype.card A - 1)) := by
  set m := Fintype.card A
  set n := Fintype.card B
  have hiso : oddSpanningTreeCount (completeBipartiteGraph A B) =
      oddSpanningTreeCount (completeBipartiteGraph (Fin m) (Fin n)) :=
    Iso.oddSpanningTreeCount_eq
      (completeBipartiteGraphCongr (Fintype.equivFin A) (Fintype.equivFin B))
  rw [hiso, oddSpanningTreeCount_completeBipartiteGraph_eq_sum_multinomial]
  simp only [Fintype.card_fin]
  have hmomA :=
    sum_signCube_sum_pow_eq_two_pow_mul_sum_multinomial (Fin m) (n - 1)
  have hmomB :=
    sum_signCube_sum_pow_eq_two_pow_mul_sum_multinomial (Fin n) (m - 1)
  rw [Fintype.card_fin, sum_signCube_comp_sum m (fun t ↦ t ^ (n - 1))] at hmomA
  rw [Fintype.card_fin, sum_signCube_comp_sum n (fun t ↦ t ^ (m - 1))] at hmomB
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hdivA :
      (1 / (2 : ℝ) ^ m) *
          ∑ i ∈ Finset.range (m + 1),
            (Nat.choose m i : ℝ) * (2 * (i : ℝ) - m) ^ (n - 1) =
        ∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin m)) (n - 1)).filter
            (fun k ↦ ∀ u, Even (k u)), (Nat.multinomial Finset.univ k : ℝ) := by
    rw [hmomA, ← mul_assoc, one_div, inv_mul_cancel₀ h2m, one_mul]
    exact Finset.sum_congr (Finset.filter_congr_decidable ..) fun _ _ ↦ rfl
  have hdivB :
      (1 / (2 : ℝ) ^ n) *
          ∑ j ∈ Finset.range (n + 1),
            (Nat.choose n j : ℝ) * (2 * (j : ℝ) - n) ^ (m - 1) =
        ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin n)) (m - 1)).filter
            (fun l ↦ ∀ v, Even (l v)), (Nat.multinomial Finset.univ l : ℝ) := by
    rw [hmomB, ← mul_assoc, one_div, inv_mul_cancel₀ h2n, one_mul]
    exact Finset.sum_congr (Finset.filter_congr_decidable ..) fun _ _ ↦ rfl
  push_cast
  rw [Finset.sum_congr (Finset.filter_congr_decidable ..) (fun _ _ ↦ rfl), ← hdivA]
  conv_lhs =>
    arg 2
    rw [Finset.sum_congr (Finset.filter_congr_decidable ..) (fun _ _ ↦ rfl)]
  rw [← hdivB, pow_add]
  ring

/-- Binomial sign-sum formula for `completeBipartiteGraph (Fin m) (Fin n)` with `1 ≤ m` and
`1 ≤ n`. -/
theorem oddSpanningTreeCount_completeBipartiteGraph_fin {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (oddSpanningTreeCount (completeBipartiteGraph (Fin m) (Fin n)) : ℝ) =
      (1 / (2 : ℝ) ^ (m + n)) *
        (∑ i ∈ Finset.range (m + 1),
          (Nat.choose m i : ℝ) * (2 * (i : ℝ) - m) ^ (n - 1)) *
        (∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℝ) * (2 * (j : ℝ) - n) ^ (m - 1)) := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa [Fintype.card_fin] using
    oddSpanningTreeCount_completeBipartiteGraph (A := Fin m) (B := Fin n)

/-- If at least one part of `completeBipartiteGraph A B` has even cardinality, then there are
zero odd spanning trees. -/
theorem oddSpanningTreeCount_completeBipartiteGraph_eq_zero_of_even
    {A B : Type*} [Fintype A] [Fintype B]
    (heven : Even (Fintype.card A) ∨ Even (Fintype.card B)) :
    oddSpanningTreeCount (completeBipartiteGraph A B) = 0 := by
  classical
  have hempty :
      IsEmpty {T : SimpleGraph (A ⊕ B) // IsOddSpanningTree (completeBipartiteGraph A B) T} := by
    refine ⟨fun ⟨T, hT⟩ ↦ ?_⟩
    have hT' := (isOddSpanningTree_iff (completeBipartiteGraph A B) T).mp hT
    have hL := congrArg (Nat.cast : ℕ → ZMod 2)
      (IsTree.sum_ncard_neighborSet_left_eq hT'.2.1 hT'.1)
    have hR := congrArg (Nat.cast : ℕ → ZMod 2)
      (IsTree.sum_ncard_neighborSet_right_eq hT'.2.1 hT'.1)
    have htermL : ∀ u : A, ((T.neighborSet (Sum.inl u)).ncard : ZMod 2) = 1 :=
      fun u ↦ (ZMod.natCast_eq_one_iff_odd).mpr (hT'.2.2 (Sum.inl u))
    have htermR : ∀ v : B, ((T.neighborSet (Sum.inr v)).ncard : ZMod 2) = 1 :=
      fun v ↦ (ZMod.natCast_eq_one_iff_odd).mpr (hT'.2.2 (Sum.inr v))
    have hA_eq :
        (Fintype.card A : ZMod 2) = ((Fintype.card A + Fintype.card B - 1 : ℕ) : ZMod 2) := by
      rw [← hL, Nat.cast_sum]
      simp_rw [htermL, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hB_eq :
        (Fintype.card B : ZMod 2) = ((Fintype.card A + Fintype.card B - 1 : ℕ) : ZMod 2) := by
      rw [← hR, Nat.cast_sum]
      simp_rw [htermR, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hne : Nonempty (A ⊕ B) := hT'.2.1.connected.nonempty
    have hpos : 1 ≤ Fintype.card A + Fintype.card B := by
      rw [← Fintype.card_sum]
      exact Fintype.card_pos
    have hsum_nat :
        Fintype.card A + Fintype.card B = (Fintype.card A + Fintype.card B - 1) + 1 :=
      (Nat.sub_add_cancel hpos).symm
    have hsum_z := congrArg (Nat.cast : ℕ → ZMod 2) hsum_nat
    push_cast at hsum_z
    rw [hA_eq, hB_eq] at hsum_z
    set x : ZMod 2 := ((Fintype.card A + Fintype.card B - 1 : ℕ) : ZMod 2)
    have hx : x = 1 := by
      revert hsum_z
      generalize x = y
      revert y
      decide
    have hA1 : (Fintype.card A : ZMod 2) = 1 := hA_eq.trans hx
    have hB1 : (Fintype.card B : ZMod 2) = 1 := hB_eq.trans hx
    rcases heven with hAe | hBe
    · have hA0 : (Fintype.card A : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff_even).mpr hAe
      exact zero_ne_one (hA0.symm.trans hA1)
    · have hB0 : (Fintype.card B : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff_even).mpr hBe
      exact zero_ne_one (hB0.symm.trans hB1)
  rw [oddSpanningTreeCount_def, Nat.card_of_isEmpty]

end CompleteBipartiteOdd

/-! ### 4. Intended-Domain Non-Vacuity and Concrete Witnesses -/

section Witnesses

/-- Explicit odd spanning tree witness on `K_4`: `starGraph (0 : Fin 4)` is an odd spanning tree
of `completeGraph (Fin 4)` with degrees `(3, 1, 1, 1)`. -/
theorem isOddSpanningTree_starGraph_four :
    IsOddSpanningTree (completeGraph (Fin 4)) (starGraph (0 : Fin 4)) := by
  classical
  rw [isOddSpanningTree_iff_degree]
  refine ⟨le_top, isTree_starGraph 0, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv
    rw [degree_starGraph_center, Fintype.card_fin]
    decide
  · rw [degree_starGraph_of_ne_center hv]
    decide

/-- Evaluation on `K_2`: `completeGraph (Fin 2)` has `1` odd spanning tree. -/
theorem oddSpanningTreeCount_completeGraph_fin_two :
    oddSpanningTreeCount (completeGraph (Fin 2)) = 1 := by
  have h := oddSpanningTreeCount_completeGraph_fin_of_two_le (n := 2) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num at h
  exact_mod_cast h

/-- Evaluation on `K_3`: `completeGraph (Fin 3)` has `0` odd spanning trees. -/
theorem oddSpanningTreeCount_completeGraph_fin_three :
    oddSpanningTreeCount (completeGraph (Fin 3)) = 0 :=
  oddSpanningTreeCount_completeGraph_of_odd (by rw [Fintype.card_fin]; decide)

/-- Evaluation on `K_4`: `completeGraph (Fin 4)` has `4` odd spanning trees. -/
theorem oddSpanningTreeCount_completeGraph_fin_four :
    oddSpanningTreeCount (completeGraph (Fin 4)) = 4 := by
  have h := oddSpanningTreeCount_completeGraph_fin_of_two_le (n := 4) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num at h
  exact_mod_cast h

/-- Evaluation on `K_{1,3}`: `completeBipartiteGraph (Fin 1) (Fin 3)` has `1` odd spanning
tree. -/
theorem oddSpanningTreeCount_completeBipartiteGraph_fin_one_three :
    oddSpanningTreeCount (completeBipartiteGraph (Fin 1) (Fin 3)) = 1 := by
  have h := oddSpanningTreeCount_completeBipartiteGraph_fin
    (m := 1) (n := 3) (by decide) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num at h
  exact_mod_cast h

/-- Evaluation on `K_{3,3}`: `completeBipartiteGraph (Fin 3) (Fin 3)` has `9` odd spanning
trees. -/
theorem oddSpanningTreeCount_completeBipartiteGraph_fin_three_three :
    oddSpanningTreeCount (completeBipartiteGraph (Fin 3) (Fin 3)) = 9 := by
  have h := oddSpanningTreeCount_completeBipartiteGraph_fin
    (m := 3) (n := 3) (by decide) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num at h
  exact_mod_cast h

/-- Non-degenerate bipartite witness: `completeBipartiteGraph (Fin 3) (Fin 3)` admits an odd
spanning tree. -/
theorem exists_isOddSpanningTree_completeBipartiteGraph_fin_three_three :
    ∃ T : SimpleGraph (Fin 3 ⊕ Fin 3),
      IsOddSpanningTree (completeBipartiteGraph (Fin 3) (Fin 3)) T := by
  have hpos :
      0 < Nat.card
        {T : SimpleGraph (Fin 3 ⊕ Fin 3) //
          IsOddSpanningTree (completeBipartiteGraph (Fin 3) (Fin 3)) T} := by
    rw [← oddSpanningTreeCount_def, oddSpanningTreeCount_completeBipartiteGraph_fin_three_three]
    decide
  obtain ⟨⟨T, hT⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨T, hT⟩

/-- Even-odd parity sharpness witness: `completeBipartiteGraph (Fin 2) (Fin 3)` has `0` odd
spanning trees. -/
theorem oddSpanningTreeCount_completeBipartiteGraph_fin_two_three :
    oddSpanningTreeCount (completeBipartiteGraph (Fin 2) (Fin 3)) = 0 :=
  oddSpanningTreeCount_completeBipartiteGraph_eq_zero_of_even
    (Or.inl (by rw [Fintype.card_fin]; decide))

/-- Even-even parity sharpness witness: `completeBipartiteGraph (Fin 2) (Fin 2)` has `0` odd
spanning trees. -/
theorem oddSpanningTreeCount_completeBipartiteGraph_fin_two_two :
    oddSpanningTreeCount (completeBipartiteGraph (Fin 2) (Fin 2)) = 0 :=
  oddSpanningTreeCount_completeBipartiteGraph_eq_zero_of_even
    (Or.inl (by rw [Fintype.card_fin]; decide))

end Witnesses

end Papers.arxiv_2602_13750
