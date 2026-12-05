module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Eion Mulrenin, Cosmin
   Pohoata, "Two counterexamples to a conjecture about even cycles", arXiv:2603.24515 (v1),
   https://arxiv.org/abs/2603.24515v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases

/-!
# Hypercube Odd Layers, $\mathbb{F}_2^r$-Basis Layer Subgraphs, and Deterministic $C_6$-Freeness

This module formalizes in Lean under standard Lean axioms the combinatorial layer decomposition of
the $n$-dimensional hypercube graph $Q_n$ and the deterministic part of the Grebennikov–Marciano
$\mathbb{F}_2^r$-basis layer construction:

1. **Hamming support, weight, upward edges, and odd hypercube layers**: `bitSupport`, `bitWeight`,
   `upwardPairs`, `upwardEdge`, `hypercubeLayerGraph n r` ($L_r(Q_n)$), and
   `card_edgeFinset_hypercubeGraph_le_two_mul_sum_odd`, proving via a coordinate-flip injection that
   the union of odd layers $1 \le r \le n$ contains at least half the edges of $Q_n$.
2. **Induced $\mathbb{F}_2^r$-basis layer subgraphs and deterministic $C_6$-freeness**:
   `NonzeroF2Vec r`, `gmBaseVec r hr`, `gmLowerSet n r hr ω`, `gmUpperSet n r ω`,
   `gmVertSet n r hr ω`, and `gmLayerGraph n r hr ω` ($G_r(v_0, \omega) \subseteq L_r(Q_n)$),
   proving `free_cycleGraph_six_gmLayerGraph` for every choice of vectors
   $\omega : \mathrm{Fin}\,n \to (\mathbb{F}_2^r \setminus \{0\})$.

## Main declarations
* `Papers.arxiv_2603_24515.bitSupport`, `Papers.arxiv_2603_24515.bitWeight`,
  `Papers.arxiv_2603_24515.upwardPairs`, `Papers.arxiv_2603_24515.upwardEdge`,
  `Papers.arxiv_2603_24515.hypercubeLayerGraph`,
  `Papers.arxiv_2603_24515.card_edgeFinset_eq_card_upward`,
  `Papers.arxiv_2603_24515.card_edgeFinset_hypercubeGraph_le_two_mul_sum_odd`.
* `Papers.arxiv_2603_24515.NonzeroF2Vec`, `Papers.arxiv_2603_24515.gmBaseVec`,
  `Papers.arxiv_2603_24515.gmLowerSet`, `Papers.arxiv_2603_24515.gmUpperSet`,
  `Papers.arxiv_2603_24515.gmVertSet`, `Papers.arxiv_2603_24515.gmLayerGraph`,
  `Papers.arxiv_2603_24515.gmLayerGraph_le_hypercubeLayerGraph`,
  `Papers.arxiv_2603_24515.free_cycleGraph_six_gmLayerGraph`.

## Source correspondence
* `cycles.tex`:
  * Hypercube odd-layer $\mathbb{F}_2^r$-basis construction and deterministic $C_6$-freeness
    (Section 2, lines 270–281): `hypercubeLayerGraph`,
    `card_edgeFinset_hypercubeGraph_le_two_mul_sum_odd`, `gmLowerSet`, `gmUpperSet`,
    `gmLayerGraph`, `free_cycleGraph_six_gmLayerGraph`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2603_24515

open Finset Function

/-! ### 1. Hamming support, weight, upward edges, and odd hypercube layers -/

/-- The `Finset` of coordinates at which a Boolean bitstring `x : Fin n → Bool` equals `true`. -/
def bitSupport {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x i = true

/-- Definitional expansion of `bitSupport`. -/
theorem bitSupport_def {n : ℕ} (x : Fin n → Bool) :
    bitSupport x = Finset.univ.filter fun i ↦ x i = true := by
  simp only [bitSupport]

/-- Membership in `bitSupport x` holds iff `x i = true`. -/
@[simp, grind =]
theorem mem_bitSupport {n : ℕ} {x : Fin n → Bool} {i : Fin n} :
    i ∈ bitSupport x ↔ x i = true := by
  simp [bitSupport]

/-- The Hamming weight of a Boolean bitstring `x : Fin n → Bool`. -/
def bitWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  #(Finset.univ.filter fun i ↦ x i = true)

/-- Definitional expansion of `bitWeight`. -/
theorem bitWeight_def {n : ℕ} (x : Fin n → Bool) :
    bitWeight x = #(Finset.univ.filter fun i ↦ x i = true) := by
  simp only [bitWeight]

/-- `bitWeight x` equals `#(bitSupport x)`. -/
@[simp, grind =]
theorem card_bitSupport {n : ℕ} (x : Fin n → Bool) : #(bitSupport x) = bitWeight x := by
  simp only [bitSupport, bitWeight]

private lemma bitSupport_injective {n : ℕ} : Function.Injective (@bitSupport n) := by
  intro x y h
  funext i
  have hi := Finset.ext_iff.mp h i
  simp only [mem_bitSupport] at hi
  exact Bool.eq_iff_iff.mpr hi

/-- Updating coordinate `i` of `x` to `true` inserts `i` into `bitSupport x`. -/
theorem bitSupport_update_true {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    bitSupport (Function.update x i true) = insert i (bitSupport x) := by
  ext j
  by_cases hji : j = i <;> simp [hji]

/-- Updating coordinate `i` of `x` to `false` erases `i` from `bitSupport x`. -/
theorem bitSupport_update_false {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    bitSupport (Function.update x i false) = (bitSupport x).erase i := by
  ext j
  by_cases hji : j = i <;> simp [hji]

/-- Flipping a `false` coordinate `i` of `x` to `true` increases `bitWeight x` by `1`. -/
theorem bitWeight_update_true_of_false {n : ℕ} {x : Fin n → Bool} {i : Fin n}
    (hx : x i = false) :
    bitWeight (Function.update x i true) = bitWeight x + 1 := by
  rw [← card_bitSupport, bitSupport_update_true,
    Finset.card_insert_of_notMem (by simp [hx]), card_bitSupport]

/-- Flipping a `true` coordinate `i` of `x` to `false` decreases `bitWeight x` by `1`. -/
theorem bitWeight_update_false_of_true {n : ℕ} {x : Fin n → Bool} {i : Fin n}
    (hx : x i = true) :
    bitWeight (Function.update x i false) + 1 = bitWeight x := by
  rw [← card_bitSupport, bitSupport_update_false, ← card_bitSupport]
  exact Finset.card_erase_add_one (by simp [hx])

/-- The Hamming weight of `x : Fin n → Bool` is at most `n`. -/
theorem bitWeight_le {n : ℕ} (x : Fin n → Bool) : bitWeight x ≤ n := by
  rw [bitWeight_def]
  exact (Finset.card_filter_le (Finset.univ : Finset (Fin n)) _).trans_eq (Finset.card_fin n)

/-- If `x` has a `false` coordinate `i`, then `bitWeight x < n`. -/
theorem bitWeight_lt_of_false {n : ℕ} {x : Fin n → Bool} {i : Fin n} (hx : x i = false) :
    bitWeight x < n := by
  have hsub : insert i (bitSupport x) ⊆ Finset.univ := Finset.subset_univ _
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hx]), Finset.card_fin, card_bitSupport] at hcard
  omega

/-- The $r$-th layer graph $L_r(Q_n)$ of the $n$-dimensional hypercube, keeping hypercube edges
between vertices of Hamming weights `r - 1` and `r`. -/
def hypercubeLayerGraph (n r : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := (SimpleGraph.hypercubeGraph n).Adj x y ∧
    ((bitWeight x = r - 1 ∧ bitWeight y = r) ∨ (bitWeight y = r - 1 ∧ bitWeight x = r))
  symm := ⟨fun _ _ ⟨hadj, hw⟩ ↦ ⟨hadj.symm, hw.symm⟩⟩
  loopless := ⟨fun _ ⟨hadj, _⟩ ↦ (SimpleGraph.hypercubeGraph n).loopless.irrefl _ hadj⟩

/-- Definitional expansion of `hypercubeLayerGraph`. -/
theorem hypercubeLayerGraph_def (n r : ℕ) :
    hypercubeLayerGraph n r =
      { Adj := fun x y ↦ (SimpleGraph.hypercubeGraph n).Adj x y ∧
          ((bitWeight x = r - 1 ∧ bitWeight y = r) ∨ (bitWeight y = r - 1 ∧ bitWeight x = r))
        symm := ⟨fun _ _ ⟨hadj, hw⟩ ↦ ⟨hadj.symm, hw.symm⟩⟩
        loopless := ⟨fun _ ⟨hadj, _⟩ ↦
          (SimpleGraph.hypercubeGraph n).loopless.irrefl _ hadj⟩ } := by
  simp only [hypercubeLayerGraph]

/-- Adjacency characterization of `hypercubeLayerGraph`. -/
@[simp, grind =]
theorem hypercubeLayerGraph_adj {n r : ℕ} {x y : Fin n → Bool} :
    (hypercubeLayerGraph n r).Adj x y ↔
      (SimpleGraph.hypercubeGraph n).Adj x y ∧
        ((bitWeight x = r - 1 ∧ bitWeight y = r) ∨
          (bitWeight y = r - 1 ∧ bitWeight x = r)) := by
  simp only [hypercubeLayerGraph]

/-- Decidable adjacency instance for `hypercubeLayerGraph`. -/
instance instDecidableRelHypercubeLayerGraphAdj (n r : ℕ) :
    DecidableRel (hypercubeLayerGraph n r).Adj := fun _ _ ↦
  decidable_of_iff _ hypercubeLayerGraph_adj.symm

/-- Every layer graph `hypercubeLayerGraph n r` is a spanning subgraph of `hypercubeGraph n`. -/
theorem hypercubeLayerGraph_le_hypercubeGraph (n r : ℕ) :
    hypercubeLayerGraph n r ≤ SimpleGraph.hypercubeGraph n :=
  fun _ _ h ↦ (hypercubeLayerGraph_adj.mp h).1

/-- The `Finset` of upward coordinate pairs `(x, i)` where `x i = false`. -/
def upwardPairs (n : ℕ) : Finset ((Fin n → Bool) × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 p.2 = false

/-- Definitional expansion of `upwardPairs`. -/
theorem upwardPairs_def (n : ℕ) :
    upwardPairs n = Finset.univ.filter fun p ↦ p.1 p.2 = false := by
  simp only [upwardPairs]

/-- Membership in `upwardPairs n` holds iff `p.1 p.2 = false`. -/
@[simp, grind =]
theorem mem_upwardPairs {n : ℕ} {p : (Fin n → Bool) × Fin n} :
    p ∈ upwardPairs n ↔ p.1 p.2 = false := by
  simp [upwardPairs]

/-- The undirected hypercube edge `s(p.1, Function.update p.1 p.2 true)` associated with an
upward pair `p`. -/
def upwardEdge {n : ℕ} (p : (Fin n → Bool) × Fin n) : Sym2 (Fin n → Bool) :=
  s(p.1, Function.update p.1 p.2 true)

/-- Definitional expansion of `upwardEdge`. -/
theorem upwardEdge_def {n : ℕ} (p : (Fin n → Bool) × Fin n) :
    upwardEdge p = s(p.1, Function.update p.1 p.2 true) := by
  simp only [upwardEdge]

private lemma upwardEdge_injOn (n : ℕ) :
    Set.InjOn (@upwardEdge n) (upwardPairs n : Set ((Fin n → Bool) × Fin n)) := by
  rintro ⟨x, i⟩ hx ⟨x', i'⟩ hx' heq
  simp only [Finset.mem_coe, mem_upwardPairs] at hx hx'
  simp only [upwardEdge_def] at heq
  have hw := bitWeight_update_true_of_false hx
  have hw' := bitWeight_update_true_of_false hx'
  rcases Sym2.eq_iff.mp heq with ⟨rfl, hupd⟩ | ⟨hx1, hx2⟩
  · refine Prod.ext rfl ?_
    by_contra hne
    have hval := congrFun hupd i
    simp [Function.update_self, Function.update_of_ne hne, hx] at hval
  · rw [hx2] at hw
    rw [← hx1] at hw'
    omega

/-- For any spanning subgraph `H ≤ SimpleGraph.hypercubeGraph n`, `#H.edgeFinset` equals the
number of upward pairs `(x, i)` whose flipped edge belongs to `H`. -/
theorem card_edgeFinset_eq_card_upward {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    [DecidableRel H.Adj] (hH : H ≤ SimpleGraph.hypercubeGraph n) :
    #H.edgeFinset =
      #((upwardPairs n).filter fun p ↦ H.Adj p.1 (Function.update p.1 p.2 true)) := by
  have himg : H.edgeFinset =
      ((upwardPairs n).filter fun p ↦ H.Adj p.1 (Function.update p.1 p.2 true)).image
        upwardEdge := by
    ext e
    refine Sym2.ind (fun u v ↦ ?_) e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image,
      Finset.mem_filter, mem_upwardPairs]
    refine ⟨fun huv ↦ ?_, ?_⟩
    · obtain ⟨i, hv⟩ :=
        SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp (hH huv)
      subst hv
      cases hui : u i
      · refine ⟨(u, i), ⟨hui, ?_⟩, by simp [upwardEdge_def]⟩
        simpa [hui] using huv
      · have hback : Function.update (Function.update u i false) i true = u := by
          ext j; by_cases hji : j = i <;> simp [hji, hui]
        refine ⟨(Function.update u i false, i), ⟨by simp, ?_⟩, ?_⟩
        · rw [hback]
          simpa [hui] using huv.symm
        · simp [upwardEdge_def, hback, Sym2.eq_swap]
    · rintro ⟨⟨x, i⟩, ⟨_, hadj⟩, heq⟩
      rw [upwardEdge_def] at heq
      rw [← SimpleGraph.mem_edgeSet, ← heq, SimpleGraph.mem_edgeSet]
      exact hadj
  rw [himg, Finset.card_image_of_injOn]
  exact (upwardEdge_injOn n).mono (by intro p hp; exact (Finset.mem_filter.mp hp).1)

/-- An upward pair `(x, i)` with `x i = false` spans an edge of `hypercubeLayerGraph n r` iff
`bitWeight x + 1 = r`. -/
theorem hypercubeLayerGraph_adj_upward_iff {n r : ℕ} {x : Fin n → Bool} {i : Fin n}
    (hx : x i = false) :
    (hypercubeLayerGraph n r).Adj x (Function.update x i true) ↔ bitWeight x + 1 = r := by
  have hadj : (SimpleGraph.hypercubeGraph n).Adj x (Function.update x i true) :=
    SimpleGraph.adj_hypercubeGraph_update x i (by simp [hx])
  have hw := bitWeight_update_true_of_false hx
  simp only [hypercubeLayerGraph_adj, hadj, true_and, hw]
  omega

/-- Twice the total number of edges across all odd layers $L_r(Q_n)$ ($1 \le r \le n$) is at least
the edge count of $Q_n$. -/
theorem card_edgeFinset_hypercubeGraph_le_two_mul_sum_odd (n : ℕ) :
    #(SimpleGraph.hypercubeGraph n).edgeFinset ≤
      2 * ∑ r ∈ (Finset.Icc 1 n).filter Odd, #(hypercubeLayerGraph n r).edgeFinset := by
  rw [card_edgeFinset_eq_card_upward (SimpleGraph.hypercubeGraph n) le_rfl]
  have hall : ((upwardPairs n).filter fun p ↦
      (SimpleGraph.hypercubeGraph n).Adj p.1 (Function.update p.1 p.2 true)) = upwardPairs n := by
    refine Finset.filter_true_of_mem fun p hp ↦ ?_
    have hfalse : p.1 p.2 = false := mem_upwardPairs.mp hp
    exact SimpleGraph.adj_hypercubeGraph_update p.1 p.2 (by simp [hfalse])
  rw [hall]
  have hsum : ∑ r ∈ (Finset.Icc 1 n).filter Odd, #(hypercubeLayerGraph n r).edgeFinset =
      #((upwardPairs n).filter fun p ↦ Odd (bitWeight p.1 + 1)) := by
    have hcongr : ∀ r ∈ (Finset.Icc 1 n).filter Odd,
        #(hypercubeLayerGraph n r).edgeFinset =
          #((upwardPairs n).filter fun p ↦ bitWeight p.1 + 1 = r) := by
      intro r _
      rw [card_edgeFinset_eq_card_upward _ (hypercubeLayerGraph_le_hypercubeGraph n r)]
      congr 1
      ext p
      simp only [Finset.mem_filter]
      exact and_congr_right fun hp ↦
        hypercubeLayerGraph_adj_upward_iff (mem_upwardPairs.mp hp)
    rw [Finset.sum_congr rfl hcongr, ← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨r, ⟨⟨_, _⟩, hodd⟩, hp, hr⟩ ↦ ⟨hp, hr ▸ hodd⟩, fun ⟨hp, hodd⟩ ↦ ?_⟩
      have hlt := bitWeight_lt_of_false (mem_upwardPairs.mp hp)
      exact ⟨bitWeight p.1 + 1, ⟨⟨by omega, by omega⟩, hodd⟩, hp, rfl⟩
    · intro r₁ _ r₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
        hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  rw [hsum]
  have hpart := Finset.card_filter_add_card_filter_not (s := upwardPairs n)
    (fun p ↦ Odd (bitWeight p.1 + 1))
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have hempty : ((upwardPairs n).filter fun p ↦ ¬ Odd (bitWeight p.1 + 1)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨x, i⟩ hp
      simp only [Finset.mem_filter, mem_upwardPairs] at hp
      have hn1 : n = 1 := by have := i.isLt; omega
      subst hn1
      have hi0 : i = 0 := Subsingleton.elim _ _
      subst hi0
      have hw0 : bitWeight x = 0 := by
        rw [bitWeight_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have hj0 : j = 0 := Subsingleton.elim _ _
        subst hj0
        simp [hp.1] at hj
      exact hp.2 ⟨0, by omega⟩
    rw [hempty, Finset.card_empty] at hpart
    omega
  · let flipIdx : Fin n → Fin n := fun i ↦
      if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let φ : (Fin n → Bool) × Fin n → (Fin n → Bool) × Fin n := fun p ↦
      (Function.update p.1 (flipIdx p.2) (!p.1 (flipIdx p.2)), p.2)
    have hne_idx : ∀ i : Fin n, flipIdx i ≠ i := by
      intro i h
      have hval := congrArg Fin.val h
      by_cases hi0 : i.1 = 0
      · simp [flipIdx, hi0] at hval
      · simp [flipIdx, hi0] at hval
        omega
    have hinj : Function.Injective φ := by
      intro ⟨x₁, i₁⟩ ⟨x₂, i₂⟩ h
      have hi : i₁ = i₂ := congrArg Prod.snd h
      subst hi
      have hx := congrArg Prod.fst h
      refine Prod.ext (funext fun j ↦ ?_) rfl
      have hj := congrFun hx j
      by_cases hji : j = flipIdx i₁
      · subst hji; simpa [φ] using hj
      · simpa [φ, Function.update_of_ne hji] using hj
    have hmaps : ∀ p ∈ (upwardPairs n).filter (fun p ↦ ¬ Odd (bitWeight p.1 + 1)),
        φ p ∈ (upwardPairs n).filter (fun p ↦ Odd (bitWeight p.1 + 1)) := by
      rintro ⟨x, i⟩ hp
      simp only [Finset.mem_filter, mem_upwardPairs] at hp ⊢
      refine ⟨by simp [φ, Function.update_of_ne (hne_idx i).symm, hp.1], ?_⟩
      dsimp [φ]
      cases hxj : x (flipIdx i)
      · have hw := bitWeight_update_true_of_false hxj
        simp only [Bool.not_false]
        rw [hw]
        obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hp.2
        exact ⟨k, by omega⟩
      · have hw := bitWeight_update_false_of_true hxj
        simp only [Bool.not_true]
        obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hp.2
        exact ⟨k - 1, by omega⟩
    have hle : #((upwardPairs n).filter fun p ↦ ¬ Odd (bitWeight p.1 + 1)) ≤
        #((upwardPairs n).filter fun p ↦ Odd (bitWeight p.1 + 1)) :=
      Finset.card_le_card_of_injOn φ hmaps hinj.injOn
    omega

/-! ### 2. Induced $\mathbb{F}_2^r$-basis layer subgraphs and deterministic $C_6$-freeness -/

/-- Nonzero vectors in $\mathbb{F}_2^r$, modeled on `{v : Fin r → ZMod 2 // v ≠ 0}`. -/
abbrev NonzeroF2Vec (r : ℕ) : Type := {v : Fin r → ZMod 2 // v ≠ 0}

/-- The cardinality of `NonzeroF2Vec r` is `2 ^ r - 1`. -/
theorem card_nonzeroF2Vec (r : ℕ) : Fintype.card (NonzeroF2Vec r) = 2 ^ r - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_pi]
  simp

/-- The distinguished nonzero vector $v_0 = e_0 \in \mathbb{F}_2^r$ for `1 ≤ r`. -/
def gmBaseVec (r : ℕ) (hr : 1 ≤ r) : Fin r → ZMod 2 :=
  Pi.single ⟨0, hr⟩ 1

/-- Definitional expansion of `gmBaseVec`. -/
theorem gmBaseVec_def (r : ℕ) (hr : 1 ≤ r) :
    gmBaseVec r hr = Pi.single ⟨0, hr⟩ 1 := by
  simp only [gmBaseVec]

/-- The distinguished base vector `gmBaseVec r hr` is nonzero whenever `1 ≤ r`. -/
theorem gmBaseVec_ne_zero (r : ℕ) (hr : 1 ≤ r) : gmBaseVec r hr ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, hr⟩
  simp [gmBaseVec] at h0

/-- The lower vertex set $B_{r-1}(\omega)$ of bitstrings `x` of Hamming weight `r - 1` for which
`{v₀} ∪ {ω_i : x i = true}` is $\mathbb{F}_2$-linearly independent. -/
def gmLowerSet (n r : ℕ) (hr : 1 ≤ r) (ω : Fin n → NonzeroF2Vec r) : Set (Fin n → Bool) :=
  {x | bitWeight x = r - 1 ∧
    LinearIndependent (ZMod 2)
      (fun o : Option {j : Fin n // x j = true} ↦
        o.elim (gmBaseVec r hr) (fun i ↦ (ω i.1).1))}

/-- Definitional expansion of `gmLowerSet`. -/
theorem gmLowerSet_def (n r : ℕ) (hr : 1 ≤ r) (ω : Fin n → NonzeroF2Vec r) :
    gmLowerSet n r hr ω =
      {x | bitWeight x = r - 1 ∧
        LinearIndependent (ZMod 2)
          (fun o : Option {j : Fin n // x j = true} ↦
            o.elim (gmBaseVec r hr) (fun i ↦ (ω i.1).1))} := by
  simp only [gmLowerSet]

/-- Membership characterization for `gmLowerSet`. -/
@[simp, grind =]
theorem mem_gmLowerSet {n r : ℕ} {hr : 1 ≤ r} {ω : Fin n → NonzeroF2Vec r} {x : Fin n → Bool} :
    x ∈ gmLowerSet n r hr ω ↔
      bitWeight x = r - 1 ∧
        LinearIndependent (ZMod 2)
          (fun o : Option {j : Fin n // x j = true} ↦
            o.elim (gmBaseVec r hr) (fun i ↦ (ω i.1).1)) := by
  simp only [gmLowerSet, Set.mem_ofPred_eq]

/-- The upper vertex set $B_r(\omega)$ of bitstrings `x` of Hamming weight `r` for which
`{ω_i : x i = true}` is $\mathbb{F}_2$-linearly independent. -/
def gmUpperSet (n r : ℕ) (ω : Fin n → NonzeroF2Vec r) : Set (Fin n → Bool) :=
  {x | bitWeight x = r ∧
    LinearIndependent (ZMod 2) (fun i : {j : Fin n // x j = true} ↦ (ω i.1).1)}

/-- Definitional expansion of `gmUpperSet`. -/
theorem gmUpperSet_def (n r : ℕ) (ω : Fin n → NonzeroF2Vec r) :
    gmUpperSet n r ω =
      {x | bitWeight x = r ∧
        LinearIndependent (ZMod 2) (fun i : {j : Fin n // x j = true} ↦ (ω i.1).1)} := by
  simp only [gmUpperSet]

/-- Membership characterization for `gmUpperSet`. -/
@[simp, grind =]
theorem mem_gmUpperSet {n r : ℕ} {ω : Fin n → NonzeroF2Vec r} {x : Fin n → Bool} :
    x ∈ gmUpperSet n r ω ↔
      bitWeight x = r ∧
        LinearIndependent (ZMod 2) (fun i : {j : Fin n // x j = true} ↦ (ω i.1).1) := by
  simp only [gmUpperSet, Set.mem_ofPred_eq]

/-- The combined vertex set $B_{r-1}(\omega) \cup B_r(\omega)$ of `gmLayerGraph`. -/
def gmVertSet (n r : ℕ) (hr : 1 ≤ r) (ω : Fin n → NonzeroF2Vec r) : Set (Fin n → Bool) :=
  gmLowerSet n r hr ω ∪ gmUpperSet n r ω

/-- Definitional expansion of `gmVertSet`. -/
theorem gmVertSet_def (n r : ℕ) (hr : 1 ≤ r) (ω : Fin n → NonzeroF2Vec r) :
    gmVertSet n r hr ω = gmLowerSet n r hr ω ∪ gmUpperSet n r ω := by
  simp only [gmVertSet]

/-- Membership characterization for `gmVertSet`. -/
@[simp, grind =]
theorem mem_gmVertSet {n r : ℕ} {hr : 1 ≤ r} {ω : Fin n → NonzeroF2Vec r} {x : Fin n → Bool} :
    x ∈ gmVertSet n r hr ω ↔ x ∈ gmLowerSet n r hr ω ∨ x ∈ gmUpperSet n r ω := by
  simp only [gmVertSet, Set.mem_union]

/-- Decidability of linear independence over `ZMod 2` on a finite index type. -/
def decidableLinearIndependentZMod2 {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (v : ι → Fin r → ZMod 2) : Decidable (LinearIndependent (ZMod 2) v) :=
  decidable_of_iff (∀ g : ι → ZMod 2, ∑ i, g i • v i = 0 → ∀ i, g i = 0)
    Fintype.linearIndependent_iff.symm

/-- Decidable membership instance for `gmLowerSet`. -/
instance instDecidablePredMemGmLowerSet (n r : ℕ) (hr : 1 ≤ r) (ω : Fin n → NonzeroF2Vec r) :
    DecidablePred (· ∈ gmLowerSet n r hr ω) := fun _ ↦
  @decidable_of_iff _ _ mem_gmLowerSet.symm
    (@instDecidableAnd _ _ inferInstance (decidableLinearIndependentZMod2 _))

/-- Decidable membership instance for `gmUpperSet`. -/
instance instDecidablePredMemGmUpperSet (n r : ℕ) (ω : Fin n → NonzeroF2Vec r) :
    DecidablePred (· ∈ gmUpperSet n r ω) := fun _ ↦
  @decidable_of_iff _ _ mem_gmUpperSet.symm
    (@instDecidableAnd _ _ inferInstance (decidableLinearIndependentZMod2 _))

/-- Decidable membership instance for `gmVertSet`. -/
instance instDecidablePredMemGmVertSet (n r : ℕ) (hr : 1 ≤ r) (ω : Fin n → NonzeroF2Vec r) :
    DecidablePred (· ∈ gmVertSet n r hr ω) := fun _ ↦
  decidable_of_iff _ mem_gmVertSet.symm

/-- The Grebennikov–Marciano induced layer subgraph $G_r(v_0, \omega) \subseteq L_r(Q_n)$, keeping
all hypercube edges with both endpoints in `gmVertSet n r hr ω`. -/
def gmLayerGraph (n r : ℕ) (hr : 1 ≤ r) (ω : Fin n → NonzeroF2Vec r) :
    SimpleGraph (Fin n → Bool) where
  Adj x y := (SimpleGraph.hypercubeGraph n).Adj x y ∧
    x ∈ gmVertSet n r hr ω ∧ y ∈ gmVertSet n r hr ω
  symm := ⟨fun _ _ ⟨hadj, hx, hy⟩ ↦ ⟨hadj.symm, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨hadj, _⟩ ↦ (SimpleGraph.hypercubeGraph n).loopless.irrefl _ hadj⟩

/-- Definitional expansion of `gmLayerGraph`. -/
theorem gmLayerGraph_def (n r : ℕ) (hr : 1 ≤ r) (ω : Fin n → NonzeroF2Vec r) :
    gmLayerGraph n r hr ω =
      { Adj := fun x y ↦ (SimpleGraph.hypercubeGraph n).Adj x y ∧
          x ∈ gmVertSet n r hr ω ∧ y ∈ gmVertSet n r hr ω
        symm := ⟨fun _ _ ⟨hadj, hx, hy⟩ ↦ ⟨hadj.symm, hy, hx⟩⟩
        loopless := ⟨fun _ ⟨hadj, _⟩ ↦
          (SimpleGraph.hypercubeGraph n).loopless.irrefl _ hadj⟩ } := by
  simp only [gmLayerGraph]

/-- Adjacency characterization for `gmLayerGraph`. -/
@[simp, grind =]
theorem gmLayerGraph_adj {n r : ℕ} {hr : 1 ≤ r} {ω : Fin n → NonzeroF2Vec r}
    {x y : Fin n → Bool} :
    (gmLayerGraph n r hr ω).Adj x y ↔
      (SimpleGraph.hypercubeGraph n).Adj x y ∧
        x ∈ gmVertSet n r hr ω ∧ y ∈ gmVertSet n r hr ω := by
  simp only [gmLayerGraph]

/-- Decidable adjacency instance for `gmLayerGraph`. -/
instance instDecidableRelGmLayerGraphAdj (n r : ℕ) (hr : 1 ≤ r) (ω : Fin n → NonzeroF2Vec r) :
    DecidableRel (gmLayerGraph n r hr ω).Adj := fun _ _ ↦
  decidable_of_iff _ gmLayerGraph_adj.symm

/-- Adjacent vertices in `SimpleGraph.hypercubeGraph n` differ by `1` in Hamming weight. -/
theorem hypercubeGraph_adj_bitWeight_ne {n : ℕ} {x y : Fin n → Bool}
    (hadj : (SimpleGraph.hypercubeGraph n).Adj x y) :
    bitWeight x + 1 = bitWeight y ∨ bitWeight y + 1 = bitWeight x := by
  obtain ⟨i, rfl⟩ := SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp hadj
  cases hxi : x i
  · exact Or.inl (bitWeight_update_true_of_false hxi).symm
  · exact Or.inr (bitWeight_update_false_of_true hxi)

/-- `gmLayerGraph n r hr ω` is a spanning subgraph of `hypercubeLayerGraph n r`. -/
theorem gmLayerGraph_le_hypercubeLayerGraph (n r : ℕ) (hr : 1 ≤ r)
    (ω : Fin n → NonzeroF2Vec r) :
    gmLayerGraph n r hr ω ≤ hypercubeLayerGraph n r := by
  intro x y h
  obtain ⟨hadj, hx, hy⟩ := gmLayerGraph_adj.mp h
  refine hypercubeLayerGraph_adj.mpr ⟨hadj, ?_⟩
  have hne := hypercubeGraph_adj_bitWeight_ne hadj
  rcases mem_gmVertSet.mp hx with hx | hx <;> rcases mem_gmVertSet.mp hy with hy | hy
  · have hwx := (mem_gmLowerSet.mp hx).1
    have hwy := (mem_gmLowerSet.mp hy).1
    omega
  · exact Or.inl ⟨(mem_gmLowerSet.mp hx).1, (mem_gmUpperSet.mp hy).1⟩
  · exact Or.inr ⟨(mem_gmLowerSet.mp hy).1, (mem_gmUpperSet.mp hx).1⟩
  · have hwx := (mem_gmUpperSet.mp hx).1
    have hwy := (mem_gmUpperSet.mp hy).1
    omega

private lemma gmLayerGraph_adj_cases {n r : ℕ} {hr : 1 ≤ r} {ω : Fin n → NonzeroF2Vec r}
    {x y : Fin n → Bool} (hadj : (gmLayerGraph n r hr ω).Adj x y) :
    (x ∈ gmLowerSet n r hr ω ∧ y ∈ gmUpperSet n r ω) ∨
      (x ∈ gmUpperSet n r ω ∧ y ∈ gmLowerSet n r hr ω) := by
  obtain ⟨hadjQ, hx, hy⟩ := gmLayerGraph_adj.mp hadj
  have hne := hypercubeGraph_adj_bitWeight_ne hadjQ
  rcases mem_gmVertSet.mp hx with hx | hx <;> rcases mem_gmVertSet.mp hy with hy | hy
  · have hwx := (mem_gmLowerSet.mp hx).1
    have hwy := (mem_gmLowerSet.mp hy).1
    omega
  · exact Or.inl ⟨hx, hy⟩
  · exact Or.inr ⟨hx, hy⟩
  · have hwx := (mem_gmUpperSet.mp hx).1
    have hwy := (mem_gmUpperSet.mp hy).1
    omega

private lemma bitSupport_subset_of_adj {n : ℕ} {x y : Fin n → Bool}
    (hadj : (SimpleGraph.hypercubeGraph n).Adj x y) (hw : bitWeight x + 1 = bitWeight y) :
    bitSupport x ⊆ bitSupport y := by
  obtain ⟨i, rfl⟩ := SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp hadj
  cases hxi : x i
  · simp [bitSupport_update_true]
  · have hfalse := bitWeight_update_false_of_true hxi
    simp only [hxi, Bool.not_true] at hw
    omega

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-- Adding a vector in `Fin r → ZMod 2` to itself gives `0`. -/
theorem vec_add_self {r : ℕ} (v : Fin r → ZMod 2) : v + v = 0 :=
  funext fun i ↦ zmod2_add_self (v i)

/-- Every element of `ZMod 2` equals `0` or `1`. -/
theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma six_set_decomposition {α : Type*} [DecidableEq α] {r : ℕ}
    {S₀ S₁ S₂ T₀ T₁ T₂ : Finset α}
    (hS₀ : #S₀ = r - 1) (hS₁ : #S₁ = r - 1) (hS₂ : #S₂ = r - 1)
    (hT₀ : #T₀ = r) (hT₁ : #T₁ = r) (hT₂ : #T₂ = r)
    (hneS₀₁ : S₀ ≠ S₁) (hneS₁₂ : S₁ ≠ S₂) (hneS₂₀ : S₂ ≠ S₀) (hneT₀₁ : T₀ ≠ T₁)
    (h00 : S₀ ⊆ T₀) (h10 : S₁ ⊆ T₀) (h11 : S₁ ⊆ T₁) (h21 : S₂ ⊆ T₁)
    (h22 : S₂ ⊆ T₂) (h02 : S₀ ⊆ T₂) :
    2 ≤ r ∧ ∃ (U : Finset α) (a b c : α),
      a ∉ U ∧ b ∉ U ∧ c ∉ U ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      S₀ = insert a U ∧ S₁ = insert b U ∧ S₂ = insert c U ∧
      T₀ = insert a (insert b U) ∧ T₁ = insert b (insert c U) ∧ T₂ = insert c (insert a U) := by
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have h0 : #S₀ = 0 := by omega
    have h1 : #S₁ = 0 := by omega
    exact hneS₀₁ ((Finset.card_eq_zero.mp h0).trans (Finset.card_eq_zero.mp h1).symm)
  have hunion : ∀ {A B T : Finset α}, #A = r - 1 → #B = r - 1 → #T = r → A ≠ B →
      A ⊆ T → B ⊆ T → A ∪ B = T ∧ #(A ∩ B) = r - 2 := by
    intro A B T hA hB hT hAB hAT hBT
    have hsub : A ∪ B ⊆ T := Finset.union_subset hAT hBT
    have hgt : r ≤ #(A ∪ B) := by
      by_contra hle
      have heqA : A = A ∪ B := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      have hBA : B ⊆ A := heqA ▸ Finset.subset_union_right
      exact hAB (Finset.eq_of_subset_of_card_le hBA (by omega)).symm
    have hUT : A ∪ B = T := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hci := Finset.card_union_add_card_inter A B
    rw [hUT, hT, hA, hB] at hci
    exact ⟨hUT, by omega⟩
  obtain ⟨hU01, hI01⟩ := hunion hS₀ hS₁ hT₀ hneS₀₁ h00 h10
  obtain ⟨hU12, hI12⟩ := hunion hS₁ hS₂ hT₁ hneS₁₂ h11 h21
  obtain ⟨hU20, hI20⟩ := hunion hS₂ hS₀ hT₂ hneS₂₀ h22 h02
  have hnS2T0 : ¬ S₂ ⊆ T₀ := fun hsub ↦ by
    have hT1T0 : T₁ ⊆ T₀ := hU12 ▸ Finset.union_subset h10 hsub
    exact hneT₀₁ (Finset.eq_of_subset_of_card_le hT1T0 (by omega)).symm
  have hcard_S2T0 : #(S₂ ∩ T₀) ≤ r - 2 := by
    by_contra hgt
    have heq : S₂ ∩ T₀ = S₂ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact hnS2T0 (heq ▸ Finset.inter_subset_right)
  have h20_eq : S₂ ∩ S₀ = S₂ ∩ T₀ :=
    Finset.eq_of_subset_of_card_le (Finset.inter_subset_inter_left h00) (by omega)
  have h21_eq : S₂ ∩ S₁ = S₂ ∩ T₀ :=
    Finset.eq_of_subset_of_card_le
      (Finset.inter_subset_inter_left h10) (by rw [Finset.inter_comm S₂ S₁]; omega)
  have hnS0T1 : ¬ S₀ ⊆ T₁ := fun hsub ↦ by
    have hT0T1 : T₀ ⊆ T₁ := hU01 ▸ Finset.union_subset hsub h11
    exact hneT₀₁ (Finset.eq_of_subset_of_card_le hT0T1 (by omega))
  have hcard_S0T1 : #(S₀ ∩ T₁) ≤ r - 2 := by
    by_contra hgt
    have heq : S₀ ∩ T₁ = S₀ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact hnS0T1 (heq ▸ Finset.inter_subset_right)
  have h01_eq : S₀ ∩ S₁ = S₀ ∩ T₁ :=
    Finset.eq_of_subset_of_card_le (Finset.inter_subset_inter_left h11) (by omega)
  have h02_eq : S₀ ∩ S₂ = S₀ ∩ T₁ :=
    Finset.eq_of_subset_of_card_le
      (Finset.inter_subset_inter_left h21) (by rw [Finset.inter_comm S₀ S₂]; omega)
  let U := S₀ ∩ S₁
  have hU_12 : S₁ ∩ S₂ = U := by
    calc S₁ ∩ S₂ = S₂ ∩ S₁ := Finset.inter_comm _ _
      _ = S₂ ∩ S₀ := h21_eq.trans h20_eq.symm
      _ = S₀ ∩ S₂ := Finset.inter_comm _ _
      _ = S₀ ∩ S₁ := h02_eq.trans h01_eq.symm
  have hU_20 : S₂ ∩ S₀ = U := by
    rw [Finset.inter_comm, h02_eq, ← h01_eq]
  have hsingle : ∀ {S : Finset α}, U ⊆ S → #S = r - 1 → ∃ x ∉ U, S = insert x U := by
    intro S hUS hS
    have hsd : #(S \ U) = 1 := by
      rw [Finset.card_sdiff_of_subset hUS, hS, hI01]
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsd
    have hxmem : x ∈ S \ U := hx ▸ Finset.mem_singleton_self x
    refine ⟨x, (Finset.mem_sdiff.mp hxmem).2, ?_⟩
    rw [← Finset.sdiff_union_of_subset hUS, hx, Finset.singleton_union]
  obtain ⟨a, haU, hSa⟩ := hsingle Finset.inter_subset_left hS₀
  obtain ⟨b, hbU, hSb⟩ := hsingle Finset.inter_subset_right hS₁
  obtain ⟨c, hcU, hSc⟩ := hsingle (hU_20 ▸ Finset.inter_subset_left) hS₂
  have hab : a ≠ b := fun h ↦ hneS₀₁ (by rw [hSa, hSb, h])
  have hbc : b ≠ c := fun h ↦ hneS₁₂ (by rw [hSb, hSc, h])
  have hac : a ≠ c := fun h ↦ hneS₂₀ (by rw [hSc, hSa, h])
  refine ⟨hr2, U, a, b, c, haU, hbU, hcU, hab, hbc, hac, hSa, hSb, hSc, ?_, ?_, ?_⟩
  · rw [← hU01, hSa, hSb]; ext x; simp [or_left_comm]
  · rw [← hU12, hSb, hSc]; ext x; simp [or_left_comm]
  · rw [← hU20, hSc, hSa]; ext x; simp [or_left_comm]

private def shiftCycleIso (m : ℕ) :
    SimpleGraph.cycleGraph (m + 2) ≃g SimpleGraph.cycleGraph (m + 2) where
  toFun i := i + 1
  invFun i := i - 1
  left_inv i := add_sub_cancel_right i 1
  right_inv i := sub_add_cancel i 1
  map_rel_iff' := by
    intro a b
    simp only [Equiv.coe_fn_mk, SimpleGraph.cycleGraph_adj, add_sub_add_right_eq_sub]

private lemma li_upper_sum_ne_zero {n r : ℕ} {ω : Fin n → NonzeroF2Vec r} {x : Fin n → Bool}
    (hx : x ∈ gmUpperSet n r ω) (c : Fin n → ZMod 2) {i₀ : Fin n}
    (hi₀ : i₀ ∈ bitSupport x) (hc₀ : c i₀ ≠ 0) :
    ∑ i ∈ bitSupport x, c i • (ω i).1 ≠ 0 := by
  intro hsum
  have hli := Fintype.linearIndependent_iff.mp (mem_gmUpperSet.mp hx).2
    (fun j : {j : Fin n // x j = true} ↦ c j.1)
  have hsum' : (∑ j : {j : Fin n // x j = true}, c j.1 • (ω j.1).1) = 0 := by
    rw [← Finset.sum_coe_sort (bitSupport x) (fun i ↦ c i • (ω i).1)] at hsum
    exact (Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun j ↦ mem_bitSupport.symm)
      _ _ fun _ ↦ rfl).trans hsum
  exact hc₀ (hli hsum' ⟨i₀, mem_bitSupport.mp hi₀⟩)

private lemma li_lower_sum_ne_base {n r : ℕ} {hr : 1 ≤ r} {ω : Fin n → NonzeroF2Vec r}
    {x : Fin n → Bool} (hx : x ∈ gmLowerSet n r hr ω) (c : Fin n → ZMod 2) :
    gmBaseVec r hr ≠ ∑ i ∈ bitSupport x, c i • (ω i).1 := by
  intro heq
  have hli := Fintype.linearIndependent_iff.mp (mem_gmLowerSet.mp hx).2
    (fun o : Option {j : Fin n // x j = true} ↦ o.elim 1 (fun j ↦ c j.1))
  have hsum' : (∑ o : Option {j : Fin n // x j = true},
      (o.elim (1 : ZMod 2) (fun j ↦ c j.1)) •
        o.elim (gmBaseVec r hr) (fun j ↦ (ω j.1).1)) = 0 := by
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, one_smul]
    have hsub : (∑ x_1 : {j : Fin n // x j = true}, c x_1.1 • (ω x_1.1).1) =
        ∑ i ∈ bitSupport x, c i • (ω i).1 := by
      rw [← Finset.sum_coe_sort (bitSupport x) (fun i ↦ c i • (ω i).1)]
      exact Fintype.sum_equiv
        (Equiv.subtypeEquivRight fun j ↦ mem_bitSupport.symm) _ _ fun _ ↦ rfl
    rw [hsub, ← heq]
    exact vec_add_self _
  exact one_ne_zero (hli hsum' none)

/-- Every Grebennikov–Marciano layer subgraph `gmLayerGraph n r hr ω` is deterministically
$C_6$-free. -/
theorem free_cycleGraph_six_gmLayerGraph (n r : ℕ) (hr : 1 ≤ r)
    (ω : Fin n → NonzeroF2Vec r) :
    (SimpleGraph.cycleGraph 6).Free (gmLayerGraph n r hr ω) := by
  rintro ⟨f₀⟩
  have hadj01 : (gmLayerGraph n r hr ω).Adj (f₀ 0) (f₀ 1) :=
    f₀.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 6).Adj 0 1)
  have hexists : ∃ g : (SimpleGraph.cycleGraph 6).Copy (gmLayerGraph n r hr ω),
      g 0 ∈ gmLowerSet n r hr ω := by
    rcases gmLayerGraph_adj_cases hadj01 with ⟨h0, _⟩ | ⟨_, h1⟩
    · exact ⟨f₀, h0⟩
    · exact ⟨f₀.comp (shiftCycleIso 4).toCopy, h1⟩
  obtain ⟨g, hg0⟩ := hexists
  have hadj : ∀ k : Fin 6, (gmLayerGraph n r hr ω).Adj (g k) (g (k + 1)) := fun k ↦
    g.toHom.map_adj (by simp [SimpleGraph.cycleGraph_adj])
  have hg1 : g 1 ∈ gmUpperSet n r ω := by
    rcases gmLayerGraph_adj_cases (hadj 0) with ⟨_, h⟩ | ⟨h0', _⟩
    · exact h
    · have := (mem_gmLowerSet.mp hg0).1
      have := (mem_gmUpperSet.mp h0').1
      omega
  have hg2 : g 2 ∈ gmLowerSet n r hr ω := by
    rcases gmLayerGraph_adj_cases (hadj 1) with ⟨h1', _⟩ | ⟨_, h⟩
    · have := (mem_gmUpperSet.mp hg1).1
      have := (mem_gmLowerSet.mp h1').1
      omega
    · exact h
  have hg3 : g 3 ∈ gmUpperSet n r ω := by
    rcases gmLayerGraph_adj_cases (hadj 2) with ⟨_, h⟩ | ⟨h2', _⟩
    · exact h
    · have := (mem_gmLowerSet.mp hg2).1
      have := (mem_gmUpperSet.mp h2').1
      omega
  have hg4 : g 4 ∈ gmLowerSet n r hr ω := by
    rcases gmLayerGraph_adj_cases (hadj 3) with ⟨h3', _⟩ | ⟨_, h⟩
    · have := (mem_gmUpperSet.mp hg3).1
      have := (mem_gmLowerSet.mp h3').1
      omega
    · exact h
  have hg5 : g 5 ∈ gmUpperSet n r ω := by
    rcases gmLayerGraph_adj_cases (hadj 4) with ⟨_, h⟩ | ⟨h4', _⟩
    · exact h
    · have := (mem_gmLowerSet.mp hg4).1
      have := (mem_gmUpperSet.mp h4').1
      omega
  have hsub : ∀ i j : Fin 6, (gmLayerGraph n r hr ω).Adj (g i) (g j) →
      g i ∈ gmLowerSet n r hr ω → g j ∈ gmUpperSet n r ω →
      bitSupport (g i) ⊆ bitSupport (g j) := by
    intro i j hij hgi hgj
    exact bitSupport_subset_of_adj (gmLayerGraph_adj.mp hij).1
      (by have := (mem_gmLowerSet.mp hgi).1; have := (mem_gmUpperSet.mp hgj).1; omega)
  have hneS : ∀ i j : Fin 6, i ≠ j → bitSupport (g i) ≠ bitSupport (g j) := fun i j hij h ↦
    hij (g.injective (bitSupport_injective h))
  obtain ⟨_, U, a, b, c, haU, hbU, hcU, hab, hbc, hac,
      hS₀, hS₁, hS₂, hT₀, hT₁, hT₂⟩ :=
    six_set_decomposition
      (by rw [card_bitSupport]; exact (mem_gmLowerSet.mp hg0).1)
      (by rw [card_bitSupport]; exact (mem_gmLowerSet.mp hg2).1)
      (by rw [card_bitSupport]; exact (mem_gmLowerSet.mp hg4).1)
      (by rw [card_bitSupport]; exact (mem_gmUpperSet.mp hg1).1)
      (by rw [card_bitSupport]; exact (mem_gmUpperSet.mp hg3).1)
      (by rw [card_bitSupport]; exact (mem_gmUpperSet.mp hg5).1)
      (hneS 0 2 (by decide)) (hneS 2 4 (by decide))
      (hneS 4 0 (by decide)) (hneS 1 3 (by decide))
      (hsub 0 1 (hadj 0) hg0 hg1) (hsub 2 1 (hadj 1).symm hg2 hg1)
      (hsub 2 3 (hadj 2) hg2 hg3) (hsub 4 3 (hadj 3).symm hg4 hg3)
      (hsub 4 5 (hadj 4) hg4 hg5) (hsub 0 5 (hadj 5).symm hg0 hg5)
  -- Linear combination map on `T₀ = bitSupport (g 1)` is bijective onto `Fin r → ZMod 2`.
  let linMap : (bitSupport (g 1) → ZMod 2) → (Fin r → ZMod 2) :=
    fun α ↦ ∑ s : bitSupport (g 1), α s • (ω s.1).1
  have hlin_inj : Function.Injective linMap := by
    intro α₁ α₂ heq
    funext s
    by_contra hne
    let d : Fin n → ZMod 2 := fun i ↦
      if hi : i ∈ bitSupport (g 1) then α₁ ⟨i, hi⟩ - α₂ ⟨i, hi⟩ else 0
    have hd_ne : d s.1 ≠ 0 := by
      dsimp [d]
      split_ifs with h
      · exact sub_ne_zero.mpr hne
      · exact (h s.2).elim
    refine li_upper_sum_ne_zero hg1 d s.2 hd_ne ?_
    rw [← Finset.sum_coe_sort (bitSupport (g 1)) (fun i ↦ d i • (ω i).1)]
    have hd_eq : ∀ x : bitSupport (g 1), d x.1 = α₁ x - α₂ x := fun x ↦ by
      dsimp [d]
      split_ifs with h
      · rfl
      · exact (h x.2).elim
    have hdiff : ∑ x : bitSupport (g 1), d x.1 • (ω x.1).1 = linMap α₁ - linMap α₂ := by
      simp only [hd_eq, sub_smul, Finset.sum_sub_distrib, linMap]
    rw [hdiff, heq, sub_self]
  have hcard_eq : Fintype.card (bitSupport (g 1) → ZMod 2) = Fintype.card (Fin r → ZMod 2) := by
    simp only [Fintype.card_fun, Fintype.card_coe, card_bitSupport,
      (mem_gmUpperSet.mp hg1).1, Fintype.card_fin]
  have hlin_surj : Function.Surjective linMap :=
    (Fintype.bijective_iff_injective_and_card linMap).mpr ⟨hlin_inj, hcard_eq⟩ |>.2
  have expandT₀ : ∀ v : Fin r → ZMod 2, ∃ (ca cb : ZMod 2) (cu : Fin n → ZMod 2),
      v = ca • (ω a).1 + cb • (ω b).1 + ∑ u ∈ U, cu u • (ω u).1 := by
    intro v
    obtain ⟨α, hα⟩ := hlin_surj v
    let cfull : Fin n → ZMod 2 := fun i ↦ if hi : i ∈ bitSupport (g 1) then α ⟨i, hi⟩ else 0
    have hv : v = ∑ i ∈ bitSupport (g 1), cfull i • (ω i).1 := by
      rw [← hα, ← Finset.sum_coe_sort (bitSupport (g 1)) (fun i ↦ cfull i • (ω i).1)]
      exact Fintype.sum_congr _ _ fun s ↦ by
        dsimp [cfull]
        split_ifs with h
        · rfl
        · exact (h s.2).elim
    have habU : a ∉ insert b U := by simp [hab, haU]
    rw [hT₀, Finset.sum_insert habU, Finset.sum_insert hbU, ← add_assoc] at hv
    exact ⟨cfull a, cfull b, cfull, hv⟩
  -- Expand `gmBaseVec r hr` and `(ω c).1` over `T₀ = insert a (insert b U)`.
  obtain ⟨la, lb, lu, hv₀⟩ := expandT₀ (gmBaseVec r hr)
  obtain ⟨ma, mb, mu, hwc⟩ := expandT₀ (ω c).1
  have hlb1 : lb = 1 := by
    rcases zmod2_eq_zero_or_one lb with rfl | rfl
    · exfalso
      let c₀ : Fin n → ZMod 2 := fun i ↦ if i = a then la else lu i
      refine li_lower_sum_ne_base hg0 c₀ ?_
      rw [hS₀, Finset.sum_insert haU]
      have hUeq : ∑ u ∈ U, c₀ u • (ω u).1 = ∑ u ∈ U, lu u • (ω u).1 :=
        Finset.sum_congr rfl fun u hu ↦ by
          have : u ≠ a := fun h ↦ haU (h ▸ hu)
          simp [c₀, this]
      rw [hUeq, hv₀]
      simp [c₀]
    · rfl
  have hla1 : la = 1 := by
    rcases zmod2_eq_zero_or_one la with rfl | rfl
    · exfalso
      let c₁ : Fin n → ZMod 2 := fun i ↦ if i = b then lb else lu i
      refine li_lower_sum_ne_base hg2 c₁ ?_
      rw [hS₁, Finset.sum_insert hbU]
      have hUeq : ∑ u ∈ U, c₁ u • (ω u).1 = ∑ u ∈ U, lu u • (ω u).1 :=
        Finset.sum_congr rfl fun u hu ↦ by
          have : u ≠ b := fun h ↦ hbU (h ▸ hu)
          simp [c₁, this]
      rw [hUeq, hv₀]
      simp [c₁]
    · rfl
  have hmb1 : mb = 1 := by
    rcases zmod2_eq_zero_or_one mb with rfl | rfl
    · exfalso
      let c₅ : Fin n → ZMod 2 := fun i ↦ if i = c then 1 else if i = a then ma else mu i
      have hc_mem : c ∈ bitSupport (g 5) := by rw [hT₂]; simp
      refine li_upper_sum_ne_zero hg5 c₅ hc_mem (by simp [c₅]) ?_
      have hcaU : c ∉ insert a U := by simp [hac.symm, hcU]
      rw [hT₂, Finset.sum_insert hcaU, Finset.sum_insert haU]
      have hUeq : ∑ u ∈ U, c₅ u • (ω u).1 = ∑ u ∈ U, mu u • (ω u).1 :=
        Finset.sum_congr rfl fun u hu ↦ by
          have huc : u ≠ c := fun h ↦ hcU (h ▸ hu)
          have hua : u ≠ a := fun h ↦ haU (h ▸ hu)
          simp [c₅, huc, hua]
      simp only [c₅, ↓reduceIte, hac, one_smul, hUeq]
      rw [zero_smul, add_zero] at hwc
      rw [hwc, vec_add_self]
    · rfl
  have hma1 : ma = 1 := by
    rcases zmod2_eq_zero_or_one ma with rfl | rfl
    · exfalso
      let c₃ : Fin n → ZMod 2 := fun i ↦ if i = c then 1 else if i = b then mb else mu i
      have hc_mem : c ∈ bitSupport (g 3) := by rw [hT₁]; simp
      refine li_upper_sum_ne_zero hg3 c₃ hc_mem (by simp [c₃]) ?_
      have hbcU : b ∉ insert c U := by simp [hbc, hbU]
      rw [hT₁, Finset.sum_insert hbcU, Finset.sum_insert hcU]
      have hUeq : ∑ u ∈ U, c₃ u • (ω u).1 = ∑ u ∈ U, mu u • (ω u).1 :=
        Finset.sum_congr rfl fun u hu ↦ by
          have huc : u ≠ c := fun h ↦ hcU (h ▸ hu)
          have hub : u ≠ b := fun h ↦ hbU (h ▸ hu)
          simp [c₃, huc, hub]
      simp only [c₃, hbc, ↓reduceIte, one_smul, hUeq]
      rw [zero_smul, zero_add] at hwc
      calc mb • (ω b).1 + ((ω c).1 + ∑ u ∈ U, mu u • (ω u).1)
          = mb • (ω b).1 + ((mb • (ω b).1 + ∑ u ∈ U, mu u • (ω u).1) +
              ∑ u ∈ U, mu u • (ω u).1) := by rw [hwc]
        _ = (mb • (ω b).1 + mb • (ω b).1) +
              (∑ u ∈ U, mu u • (ω u).1 + ∑ u ∈ U, mu u • (ω u).1) := by abel
        _ = 0 := by rw [vec_add_self, vec_add_self, add_zero]
    · rfl
  -- Adding `hv₀` and `hwc` cancels `(ω a).1` and `(ω b).1`, contradicting `g 4 ∈ gmLowerSet`.
  let c₄ : Fin n → ZMod 2 := fun i ↦ if i = c then 1 else lu i + mu i
  refine li_lower_sum_ne_base hg4 c₄ ?_
  rw [hS₂, Finset.sum_insert hcU]
  have hUeq : ∑ u ∈ U, c₄ u • (ω u).1 =
      ∑ u ∈ U, lu u • (ω u).1 + ∑ u ∈ U, mu u • (ω u).1 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huc : u ≠ c := fun h ↦ hcU (h ▸ hu)
    simp [c₄, huc, add_smul]
  simp only [c₄, ↓reduceIte, one_smul, hUeq]
  rw [hla1, hlb1, one_smul, one_smul] at hv₀
  rw [hma1, hmb1, one_smul, one_smul] at hwc
  calc gmBaseVec r hr
      = ((ω a).1 + (ω b).1 + ∑ u ∈ U, lu u • (ω u).1) + 0 := by rw [hv₀, add_zero]
    _ = ((ω a).1 + (ω b).1 + ∑ u ∈ U, lu u • (ω u).1) +
          ((ω c).1 + ((ω a).1 + (ω b).1 + ∑ u ∈ U, mu u • (ω u).1)) := by
        rw [← hwc, vec_add_self]
    _ = ((ω a).1 + (ω a).1) + ((ω b).1 + (ω b).1) +
          ((ω c).1 + (∑ u ∈ U, lu u • (ω u).1 + ∑ u ∈ U, mu u • (ω u).1)) := by abel
    _ = (ω c).1 + (∑ u ∈ U, lu u • (ω u).1 + ∑ u ∈ U, mu u • (ω u).1) := by
        rw [vec_add_self, vec_add_self, add_zero, zero_add]

end Papers.arxiv_2603_24515
