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

public import Papers.arxiv_2603_24515.ChungHypercube
public import Papers.arxiv_2603_24515.GrebennikovMarciano
public import Papers.arxiv_2603_24515.PrefixColoring
public import Papers.arxiv_2603_24515.WengerGraphs

import Mathlib.Algebra.IsPrimePow
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Results: Hypercube and Wenger Counterexamples to Verstraëte's Conjecture

This module brings together the hypercube and Wenger-graph components to formalize under standard
Lean axioms all main theorems and concluding remarks of Conlon, Mulrenin, and Pohoata
(*Two counterexamples to a conjecture about even cycles*, arXiv:2603.24515v1):

1. **Grebennikov–Marciano $C_{10}$-free hypercube theorem**:
   `free_cycleGraph_ten_prefixColorSubgraph_gmOddUnion`,
   `exists_free_cycleGraph_ten_le_hypercubeGraph_density` (fraction `1575 / 65536`), and
   `exists_free_cycleGraph_ten_le_hypercubeGraph` (`|E(F_n)| > 0.024 |E(Q_n)|` for `1 ≤ n`).
2. **Theorem 1.2**: `hypercube_counterexample` constructs arbitrarily
   large $C_{10}$-free bipartite graphs on `Fin N` (`N = 2 ^ n`) whose subgraphs of relative
   density `≥ c` necessarily contain $C_8$.
3. **Theorem 1.3**: `wenger_counterexample_prime_witness` and
   `wenger_counterexample` construct arbitrarily large $C_{10}$-free bipartite graphs on
   `Fin N ⊕ Fin N` (`N = q ^ 5` with `q` prime) having `N ^ (6 / 5)` edges whose subgraphs of
   relative density `≥ c` necessarily contain $C_8$.
4. **Refutation of Verstraëte's even-cycle conjecture**:
   `not_verstraeteEvenCyclePairProp_four_five_via_hypercube`,
   `not_verstraeteEvenCyclePairProp_four_five_via_wenger`,
   `not_verstraeteEvenCyclePairProp_four_five`, and `not_verstraeteEvenCycleConjecture`.
5. **Section 4 general $1$-subdivision forcing**:
   containment monotonicity `oneSubdivision_isContained_of_isContained`, bipartite embedding
   `isContained_completeBipartiteGraph_of_isBipartite`, relative extremal upper bound
   `relativeExtremalNumber_pointLineIncidenceGraph_oneSubdivision_le`, positive-density
   thresholds `pointLineIncidenceGraph_oneSubdivision_threshold` (and `_subgraph`), little-`o`
   bound `isLittleO_sup_oneSubdivision_free_pointLineIncidenceGraph`, cycle subdivision
   isomorphism `cycleGraph_two_mul_oneSubdivisionIso`, and the $C_{4k}$-forcing results on
   `wengerGraph F (2 * k)` (`2 ≤ k`).
6. **Section 4 subdivision sharpness and erratum counterexample**:
   `edgeSubdivision` (general edge-wise path subdivision),
   `edgeSubdivision_ones_iso_oneSubdivision`,
   `exists_proper_edgeSubdivision_cycleGraph_four_iso_cycleGraph_ten` (subdividing $C_4$ with
   `(1, 1, 1, 3)` internal vertices yields $C_{10}$), and
   `wengerGraph_fin_five_subdivision_sharpness` (`ex(W_5(q), C_{10}) = q^6 = |E(W_5(q))|`).

## Main declarations

- `Papers.arxiv_2603_24515.free_cycleGraph_ten_prefixColorSubgraph_gmOddUnion`,
  `Papers.arxiv_2603_24515.exists_free_cycleGraph_ten_le_hypercubeGraph_density`,
  `Papers.arxiv_2603_24515.exists_free_cycleGraph_ten_le_hypercubeGraph`,
  `Papers.arxiv_2603_24515.hypercube_counterexample`.
- `Papers.arxiv_2603_24515.wenger_counterexample_prime_witness`,
  `Papers.arxiv_2603_24515.wenger_counterexample`.
- `Papers.arxiv_2603_24515.not_verstraeteEvenCyclePairProp_four_five_via_hypercube`,
  `Papers.arxiv_2603_24515.not_verstraeteEvenCyclePairProp_four_five_via_wenger`,
  `Papers.arxiv_2603_24515.not_verstraeteEvenCyclePairProp_four_five`,
  `Papers.arxiv_2603_24515.not_verstraeteEvenCycleConjecture`.
- `Papers.arxiv_2603_24515.oneSubdivision_isContained_of_isContained`,
  `Papers.arxiv_2603_24515.isContained_completeBipartiteGraph_of_isBipartite`,
  `Papers.arxiv_2603_24515.relativeExtremalNumber_pointLineIncidenceGraph_oneSubdivision_le`,
  `Papers.arxiv_2603_24515.pointLineIncidenceGraph_oneSubdivision_threshold`,
  `Papers.arxiv_2603_24515.pointLineIncidenceGraph_oneSubdivision_threshold_subgraph`,
  `Papers.arxiv_2603_24515.isLittleO_sup_oneSubdivision_free_pointLineIncidenceGraph`,
  `Papers.arxiv_2603_24515.cycleGraph_two_mul_oneSubdivisionIso`,
  `Papers.arxiv_2603_24515.fintypeCard_wengerGraph_two_mul`,
  `Papers.arxiv_2603_24515.card_edgeFinset_wengerGraph_two_mul`,
  `Papers.arxiv_2603_24515.wengerGraph_two_mul_c_four_mul_free_bound`,
  `Papers.arxiv_2603_24515.wengerGraph_two_mul_c_four_mul_threshold`,
  `Papers.arxiv_2603_24515.wengerGraph_two_mul_c_four_mul_threshold_subgraph`.
- `Papers.arxiv_2603_24515.edgeSubdivision`,
  `Papers.arxiv_2603_24515.edgeSubdivision_ones_iso_oneSubdivision`,
  `Papers.arxiv_2603_24515.exists_proper_edgeSubdivision_cycleGraph_four_iso_cycleGraph_ten`,
  `Papers.arxiv_2603_24515.wengerGraph_fin_five_subdivision_sharpness`.

## Source correspondence

All references below are to `cycles.tex`:
- `\label{thm: GM25}` (lines 247–251): Section 1 declarations.
- `\label{thm: hypercube}` (lines 216–219, 258–261): `hypercube_counterexample`.
- `\label{thm: wenger}` (lines 229–234, 312–313): `wenger_counterexample_prime_witness`,
  `wenger_counterexample`.
- `\label{conj: main}` (lines 208–211): Section 4 refutation theorems.
- `\label{section: conclusion}` (lines 448–453): Section 5 $1$-subdivision theorems and $W_{2k}(q)$
  bounds.

## Formalization Notes

- `cycles.tex:448-452` asserts $\mathrm{ex}(G_{\mathscr{L}}(q), H) = o(e(G_{\mathscr{L}}(q)))$ for
  every fixed graph $H$ that is "a subdivision of a bipartite graph", omitting the `"1-"`
  qualifier. Subdividing the four edges of $C_4$ with `(1, 1, 1, 3)` internal vertices yields
  bipartite $C_{10}$ (`exists_proper_edgeSubdivision_cycleGraph_four_iso_cycleGraph_ten`), yet in
  dimension `k = 5`, $W_5(q)$ is $C_{10}$-free so
  `relativeExtremalNumber (wengerGraph F 5) (cycleGraph 10) = q^6 = |E(W_5(q))|`
  (`wengerGraph_fin_five_subdivision_sharpness`). Restricting to `1`-subdivisions `B.oneSubdivision`
  gives the true `o(q^(k+1))` theorem
  (`isLittleO_sup_oneSubdivision_free_pointLineIncidenceGraph`).
-/

public section

open Asymptotics Filter Finset Function SimpleGraph
open scoped Affine Topology

namespace Papers.arxiv_2603_24515

open scoped Papers.arxiv_2603_24515

/-! ### 1. Grebennikov–Marciano $C_{10}$-free Hypercube Theorem -/

section GrebennikovMarcianoTheorem

private lemma gmVertSet_eq_of_odd {n r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (ho₁ : Odd r₁) (ho₂ : Odd r₂) {ω₁ : Fin n → NonzeroF2Vec r₁}
    {ω₂ : Fin n → NonzeroF2Vec r₂} {x : Fin n → Bool}
    (hx₁ : x ∈ gmVertSet n r₁ hr₁ ω₁) (hx₂ : x ∈ gmVertSet n r₂ hr₂ ω₂) :
    r₁ = r₂ := by
  obtain ⟨k₁, rfl⟩ := ho₁
  obtain ⟨k₂, rfl⟩ := ho₂
  rcases mem_gmVertSet.mp hx₁ with h₁ | h₁ <;> rcases mem_gmVertSet.mp hx₂ with h₂ | h₂
  · have := (mem_gmLowerSet.mp h₁).1; have := (mem_gmLowerSet.mp h₂).1; omega
  · have := (mem_gmLowerSet.mp h₁).1; have := (mem_gmUpperSet.mp h₂).1; omega
  · have := (mem_gmUpperSet.mp h₁).1; have := (mem_gmLowerSet.mp h₂).1; omega
  · have := (mem_gmUpperSet.mp h₁).1; have := (mem_gmUpperSet.mp h₂).1; omega

/-- Every modulo-3 prefix-sum color class of the Grebennikov–Marciano odd-layer union
`gmOddUnion n ωs` is $C_{10}$-free: any $10$-cycle is confined to a single odd layer
`gmLayerGraph n r₀ hr₀ (ωs r₀ hr₀)`, which avoids $C_6^-$. -/
theorem free_cycleGraph_ten_prefixColorSubgraph_gmOddUnion (n : ℕ)
    (ωs : ∀ r, 1 ≤ r → Fin n → NonzeroF2Vec r) (c : ZMod 3) :
    (SimpleGraph.cycleGraph 10).Free (prefixColorSubgraph (gmOddUnion n ωs) c) := by
  rintro ⟨f⟩
  have hadj01 : (prefixColorSubgraph (gmOddUnion n ωs) c).Adj (f 0) (f 1) :=
    f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 10).Adj 0 1)
  obtain ⟨r₀, hr₀⟩ := gmOddUnion_adj.mp (prefixColorSubgraph_le _ c hadj01)
  let hr₀_le : 1 ≤ r₀.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp r₀.2).1).1
  let ho₀ : Odd r₀.1 := (Finset.mem_filter.mp r₀.2).2
  let G₀ : SimpleGraph (Fin n → Bool) := gmLayerGraph n r₀.1 hr₀_le (ωs r₀.1 hr₀_le)
  have hvert : ∀ k : ℕ, ∀ hk : k < 10,
      f ⟨k, hk⟩ ∈ gmVertSet n r₀.1 hr₀_le (ωs r₀.1 hr₀_le) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact (gmLayerGraph_adj.mp hr₀).2.1
    | succ k ih =>
      intro hk
      have hk' : k < 10 := by omega
      have ihk := ih hk'
      have hadj_c : (SimpleGraph.cycleGraph 10).Adj ⟨k, hk'⟩ ⟨k + 1, hk⟩ := by
        have hstep : (⟨k, hk'⟩ : Fin 10) + 1 = ⟨k + 1, hk⟩ :=
          Fin.ext (by simp only [Fin.val_add, Fin.val_one]; omega)
        rw [← hstep, SimpleGraph.cycleGraph_adj]; right; simp
      have hadj_p : (prefixColorSubgraph (gmOddUnion n ωs) c).Adj
          (f ⟨k, hk'⟩) (f ⟨k + 1, hk⟩) := f.toHom.map_adj hadj_c
      obtain ⟨rk, hrk⟩ := gmOddUnion_adj.mp (prefixColorSubgraph_le _ c hadj_p)
      let hrk_le : 1 ≤ rk.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp rk.2).1).1
      let hok : Odd rk.1 := (Finset.mem_filter.mp rk.2).2
      have heq : rk = r₀ := Subtype.ext <|
        gmVertSet_eq_of_odd hrk_le hr₀_le hok ho₀ (gmLayerGraph_adj.mp hrk).2.1 ihk
      subst heq
      exact (gmLayerGraph_adj.mp hrk).2.2
  have hG₀_le : G₀ ≤ gmOddUnion n ωs := fun x y hxy ↦ gmOddUnion_adj.mpr ⟨r₀, hxy⟩
  have hNoC6m : ∀ v : Fin 6 → Fin n → Bool,
      ¬ (Function.Injective v ∧
        (∀ k : Fin 5, G₀.Adj (v k.castSucc) (v k.succ) ∧
          (SimpleGraph.hypercubeGraph n).Adj (v k.castSucc) (v k.succ)) ∧
        (SimpleGraph.hypercubeGraph n).Adj (v 5) (v 0)) := fun v hv ↦ by
    refine not_isCubeSixCycleMinus_gmOddUnion n ωs v (isCubeSixCycleMinus_iff.mpr ?_)
    exact ⟨hv.1, fun k ↦ ⟨hG₀_le (hv.2.1 k).1, (hv.2.1 k).2⟩, hv.2.2⟩
  have hfree := free_cycleGraph_ten_prefixColorSubgraph_of_layer
    (gmLayerGraph_le_hypercubeLayerGraph n r₀.1 hr₀_le (ωs r₀.1 hr₀_le)) hNoC6m c
  refine hfree ⟨⟨{ toFun := f, map_rel' := fun {a b} hab ↦ ?_ }, f.injective⟩⟩
  have hadj_p := prefixColorSubgraph_adj.mp (f.toHom.map_adj hab)
  exact prefixColorSubgraph_adj.mpr
    ⟨gmLayerGraph_adj.mpr ⟨hadj_p.2.1, hvert a.1 a.isLt, hvert b.1 b.isLt⟩,
      hadj_p.2.1, hadj_p.2.2⟩

/-- For every `n : ℕ`, there exists a $C_{10}$-free spanning subgraph `F ≤ hypercubeGraph n`
retaining at least `1575 / 65536` of the edges of `hypercubeGraph n`. -/
theorem exists_free_cycleGraph_ten_le_hypercubeGraph_density (n : ℕ) :
    ∃ (F : SimpleGraph (Fin n → Bool)) (_ : DecidableRel F.Adj),
      F ≤ SimpleGraph.hypercubeGraph n ∧
      (SimpleGraph.cycleGraph 10).Free F ∧
      (1575 / 65536 : ℝ) * (#(SimpleGraph.hypercubeGraph n).edgeFinset : ℝ) ≤
        (#F.edgeFinset : ℝ) := by
  obtain ⟨ωs, hωs⟩ := exists_gmOddUnion_card_edgeFinset_ge n
  obtain ⟨c, hc⟩ := exists_prefixColorSubgraph_three_mul_ge
    (gmOddUnion n ωs) (gmOddUnion_le_hypercubeGraph n ωs)
  refine ⟨prefixColorSubgraph (gmOddUnion n ωs) c, inferInstance,
    prefixColorSubgraph_le_hypercubeGraph (gmOddUnion n ωs) c,
    free_cycleGraph_ten_prefixColorSubgraph_gmOddUnion n ωs c, ?_⟩
  have hc_real : (#(gmOddUnion n ωs).edgeFinset : ℝ) ≤
      3 * (#(prefixColorSubgraph (gmOddUnion n ωs) c).edgeFinset : ℝ) := by exact_mod_cast hc
  linarith

/-- **Grebennikov–Marciano theorem**: for every `1 ≤ n`, there exists a
$C_{10}$-free spanning subgraph `F ≤ hypercubeGraph n` with strictly more than
`0.024 * #(hypercubeGraph n).edgeFinset` edges. -/
theorem exists_free_cycleGraph_ten_le_hypercubeGraph (n : ℕ) (hn : 1 ≤ n) :
    ∃ (F : SimpleGraph (Fin n → Bool)) (_ : DecidableRel F.Adj),
      F ≤ SimpleGraph.hypercubeGraph n ∧
      (SimpleGraph.cycleGraph 10).Free F ∧
      (0.024 : ℝ) * (#(SimpleGraph.hypercubeGraph n).edgeFinset : ℝ) <
        (#F.edgeFinset : ℝ) := by
  obtain ⟨F, _, hFQ, hFree, hdense⟩ := exists_free_cycleGraph_ten_le_hypercubeGraph_density n
  have hQ_pos : (0 : ℝ) < (#(SimpleGraph.hypercubeGraph n).edgeFinset : ℝ) := by
    rw [SimpleGraph.card_edgeFinset_hypercubeGraph]
    exact_mod_cast Nat.mul_pos hn (pow_pos (by decide : 0 < 2) (n - 1))
  refine ⟨F, inferInstance, hFQ, hFree, ?_⟩
  nlinarith

end GrebennikovMarcianoTheorem

/-! ### 2. Theorem 1.2: Hypercube Counterexamples -/

section HypercubeCounterexample

private lemma card_edgeFinset_eq_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) :
    #G₁.edgeFinset = #G₂.edgeFinset := by
  rw [← G₁.card_edgeSet, ← G₂.card_edgeSet]
  exact Fintype.card_congr e.mapEdgeSet

/-- **Theorem 1.2**: for every `c > 0` and `N₀ : ℕ`, there exist `N ≥ N₀`
and a $C_{10}$-free bipartite graph `G` on `Fin N` such that every subgraph of `G` (both spanning
`H ≤ G` and general `S : G.Subgraph`) with at least `c * |E(G)|` edges contains a copy of $C_8$. -/
theorem hypercube_counterexample (c : ℝ) (hc : 0 < c) (N₀ : ℕ) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
      N₀ ≤ N ∧ G.IsBipartite ∧ (SimpleGraph.cycleGraph 10).Free G ∧
        (∀ (H : SimpleGraph (Fin N)) [DecidableRel H.Adj], H ≤ G →
          c * (#G.edgeFinset : ℝ) ≤ (#H.edgeFinset : ℝ) →
          SimpleGraph.cycleGraph 8 ⊑ H) ∧
        (∀ (S : G.Subgraph),
          c * (#G.edgeFinset : ℝ) ≤ (S.edgeSet.ncard : ℝ) →
          SimpleGraph.cycleGraph 8 ⊑ S.coe) := by
  classical
  have hbound := (isLittleO_relativeExtremalNumber_hypercubeGraph_cycleGraph_eight.bound
    (show (0 : ℝ) < 0.012 * c by positivity))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hbound
  let n : ℕ := max 1 (max n₀ N₀)
  have hn1 : 1 ≤ n := le_max_left 1 _
  have hn_n₀ : n₀ ≤ n := (le_max_left n₀ N₀).trans (le_max_right 1 _)
  have hn_N₀ : N₀ ≤ n := (le_max_right n₀ N₀).trans (le_max_right 1 _)
  let N : ℕ := 2 ^ n
  have hN₀_le_N : N₀ ≤ N := hn_N₀.trans (Nat.lt_two_pow_self (n := n)).le
  obtain ⟨F, _, hFQ, hFree10, hdense⟩ := exists_free_cycleGraph_ten_le_hypercubeGraph n hn1
  have hchung :
      (relativeExtremalNumber (SimpleGraph.hypercubeGraph n) (SimpleGraph.cycleGraph 8) : ℝ) ≤
        (0.012 * c) * (#(SimpleGraph.hypercubeGraph n).edgeFinset : ℝ) := by
    have h := hn₀ n hn_n₀
    rwa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  have hQ_pos : (0 : ℝ) < (#(SimpleGraph.hypercubeGraph n).edgeFinset : ℝ) := by
    rw [SimpleGraph.card_edgeFinset_hypercubeGraph]
    exact_mod_cast Nat.mul_pos hn1 (pow_pos (by decide : 0 < 2) (n - 1))
  have hex_lt :
      (relativeExtremalNumber (SimpleGraph.hypercubeGraph n) (SimpleGraph.cycleGraph 8) : ℝ) <
        c * (#F.edgeFinset : ℝ) := by
    have h1 : (0.012 * c) * (#(SimpleGraph.hypercubeGraph n).edgeFinset : ℝ) <
        c * ((0.024 : ℝ) * (#(SimpleGraph.hypercubeGraph n).edgeFinset : ℝ)) := by
      have hmul : (0.012 : ℝ) * c < c * (0.024 : ℝ) := by linarith
      nlinarith
    have h2 : c * ((0.024 : ℝ) * (#(SimpleGraph.hypercubeGraph n).edgeFinset : ℝ)) <
        c * (#F.edgeFinset : ℝ) := mul_lt_mul_of_pos_left hdense hc
    exact hchung.trans_lt (h1.trans h2)
  have hcard_bool : Fintype.card (Fin n → Bool) = N := by simp [N, Fintype.card_pi]
  let e : (Fin n → Bool) ≃ Fin N := Fintype.equivFinOfCardEq hcard_bool
  let G : SimpleGraph (Fin N) := F.map e.toEmbedding
  let φ : F ≃g G := Iso.map e F
  have hBipG : G.IsBipartite := by
    obtain ⟨col⟩ := SimpleGraph.isBipartite_hypercubeGraph n
    exact ⟨(col.comap (Hom.ofLE hFQ)).comap φ.symm.toHom⟩
  have hFreeG : (SimpleGraph.cycleGraph 10).Free G :=
    (free_congr Iso.refl φ).mp hFree10
  have hcardG : #G.edgeFinset = #F.edgeFinset := (card_edgeFinset_eq_of_iso φ).symm
  have hSpan : ∀ (H : SimpleGraph (Fin N)) [DecidableRel H.Adj], H ≤ G →
      c * (#G.edgeFinset : ℝ) ≤ (#H.edgeFinset : ℝ) →
      SimpleGraph.cycleGraph 8 ⊑ H := by
    intro H _ hHG hHdense
    let H' : SimpleGraph (Fin n → Bool) := H.comap e
    let ψ : H' ≃g H := { toEquiv := e, map_rel_iff' := Iff.rfl }
    have hH'F : H' ≤ F := fun x y hxy ↦ φ.map_rel_iff.mp (hHG hxy)
    have hH'Q : H' ≤ SimpleGraph.hypercubeGraph n := hH'F.trans hFQ
    have hcardH' : #H'.edgeFinset = #H.edgeFinset := card_edgeFinset_eq_of_iso ψ
    have hex_lt' :
        relativeExtremalNumber (SimpleGraph.hypercubeGraph n) (SimpleGraph.cycleGraph 8) <
          #H'.edgeFinset := by
      exact_mod_cast calc
        (relativeExtremalNumber (SimpleGraph.hypercubeGraph n)
            (SimpleGraph.cycleGraph 8) : ℝ)
          < c * (#F.edgeFinset : ℝ) := hex_lt
        _ = c * (#G.edgeFinset : ℝ) := by rw [hcardG]
        _ ≤ (#H.edgeFinset : ℝ) := hHdense
        _ = (#H'.edgeFinset : ℝ) := by rw [hcardH']
    have hcont' : SimpleGraph.cycleGraph 8 ⊑ H' :=
      of_relativeExtremalNumber_lt_card_edgeFinset hH'Q hex_lt'
    exact (isContained_congr Iso.refl ψ).mp hcont'
  refine ⟨N, G, inferInstance, hN₀_le_N, hBipG, hFreeG, hSpan, fun S hSdense ↦ ?_⟩
  have hSdense' : c * (#G.edgeFinset : ℝ) ≤ (#S.spanningCoe.edgeFinset : ℝ) := by
    rwa [card_edgeFinset_spanningCoe_eq_ncard_edgeSet S]
  exact (cycleGraph_isContained_subgraph_coe_iff S (by norm_num)).mpr
    (hSpan S.spanningCoe S.spanningCoe_le hSdense')

end HypercubeCounterexample

/-! ### 3. Theorem 1.3: Wenger-Graph Counterexamples -/

section WengerCounterexample

/-- Prime-witness version of **Theorem 1.3**: for every `c > 0` and
`N₀ : ℕ`, there exist a prime `q` and a graph `W` on `Fin (q ^ 5) ⊕ Fin (q ^ 5)` (isomorphic to
`wengerGraph (ZMod q) 5`) with `N₀ ≤ q ^ 5`, `W.IsBipartite`, `(cycleGraph 10).Free W`,
`#W.edgeFinset = q ^ 6 = (q ^ 5) ^ (6 / 5)`, such that every subgraph of `W` of density `≥ c`
contains `C_8`. -/
theorem wenger_counterexample_prime_witness (c : ℝ) (hc : 0 < c) (N₀ : ℕ) :
    ∃ (q : ℕ) (W : SimpleGraph (Fin (q ^ 5) ⊕ Fin (q ^ 5))) (_ : DecidableRel W.Adj),
      Nat.Prime q ∧ N₀ ≤ q ^ 5 ∧
        W ≤ completeBipartiteGraph (Fin (q ^ 5)) (Fin (q ^ 5)) ∧
        W.IsBipartite ∧ (SimpleGraph.cycleGraph 10).Free W ∧
        #W.edgeFinset = q ^ 6 ∧
        (#W.edgeFinset : ℝ) = ((q ^ 5 : ℕ) : ℝ) ^ ((6 : ℝ) / 5) ∧
        (∀ (H : SimpleGraph (Fin (q ^ 5) ⊕ Fin (q ^ 5))) [DecidableRel H.Adj], H ≤ W →
          c * (#W.edgeFinset : ℝ) ≤ (#H.edgeFinset : ℝ) →
          SimpleGraph.cycleGraph 8 ⊑ H) ∧
        (∀ (S : W.Subgraph),
          c * (#W.edgeFinset : ℝ) ≤ (S.edgeSet.ncard : ℝ) →
          SimpleGraph.cycleGraph 8 ⊑ S.coe) := by
  classical
  obtain ⟨q₀, hq₀⟩ := pointLineIncidenceGraph_fin_five_primePow_threshold.{0} c hc
  obtain ⟨q, hq_ge_max, hprime⟩ := Nat.exists_infinite_primes (max q₀ N₀)
  have hq_pow : IsPrimePow q := hprime.isPrimePow
  have hq_ge : q₀ ≤ q := (le_max_left q₀ N₀).trans hq_ge_max
  have hN₀_q : N₀ ≤ q := (le_max_right q₀ N₀).trans hq_ge_max
  have hN₀_pow : N₀ ≤ q ^ 5 :=
    hN₀_q.trans (Nat.le_self_pow (by decide : 5 ≠ 0) q)
  let _ : Fact (Nat.Prime q) := ⟨hprime⟩
  have hcard_F : Fintype.card (ZMod q) = q := ZMod.card q
  have hcard_pts : Fintype.card (Fin 5 → ZMod q) = q ^ 5 := by
    simp [Fintype.card_pi, hcard_F]
  have hcard_lines : Fintype.card ↥(wengerLines (ZMod q) 5) = q ^ 5 := by
    rw [fintypeCard_wengerLines (ZMod q) (by norm_num), hcard_F]
  let ePts : (Fin 5 → ZMod q) ≃ Fin (q ^ 5) := Fintype.equivFinOfCardEq hcard_pts
  let eLines : ↥(wengerLines (ZMod q) 5) ≃ Fin (q ^ 5) := Fintype.equivFinOfCardEq hcard_lines
  let eSum : (Fin 5 → ZMod q) ⊕ ↥(wengerLines (ZMod q) 5) ≃ Fin (q ^ 5) ⊕ Fin (q ^ 5) :=
    ePts.sumCongr eLines
  let W : SimpleGraph (Fin (q ^ 5) ⊕ Fin (q ^ 5)) :=
    (wengerGraph (ZMod q) 5).map eSum.toEmbedding
  let φ : wengerGraph (ZMod q) 5 ≃g W := Iso.map eSum (wengerGraph (ZMod q) 5)
  have hW_bip_le : W ≤ completeBipartiteGraph (Fin (q ^ 5)) (Fin (q ^ 5)) := by
    intro u v huv
    rcases huv with ⟨_, x, y, hxy, rfl, rfl⟩
    have hcomp :
        (completeBipartiteGraph (Fin 5 → ZMod q) ↥(wengerLines (ZMod q) 5)).Adj x y := by
      have hle : wengerGraph (ZMod q) 5 ≤
          completeBipartiteGraph (Fin 5 → ZMod q) ↥(wengerLines (ZMod q) 5) := by
        rw [wengerGraph_def]
        exact pointLineIncidenceGraph_le_completeBipartiteGraph _ _
      exact hle hxy
    cases x <;> cases y <;> simp [eSum, completeBipartiteGraph_adj] at hcomp ⊢
  have hW_bip : W.IsBipartite := by
    obtain ⟨col⟩ := isBipartite_wengerGraph (ZMod q) 5; exact ⟨col.comap φ.symm.toHom⟩
  have hW_free10 : (SimpleGraph.cycleGraph 10).Free W :=
    (free_congr Iso.refl φ).mp (free_cycleGraph_ten_wengerGraph_five (ZMod q))
  have hW_edges : #W.edgeFinset = q ^ 6 := by
    rw [← card_edgeFinset_eq_of_iso φ, card_edgeFinset_wengerGraph_fin_five (ZMod q), hcard_F]
  have hW_rpow : (#W.edgeFinset : ℝ) = ((q ^ 5 : ℕ) : ℝ) ^ ((6 : ℝ) / 5) := by
    rw [hW_edges]
    push_cast
    rw [← Real.rpow_natCast (q : ℝ) 5, ← Real.rpow_mul (Nat.cast_nonneg q),
      show ((5 : ℕ) : ℝ) * ((6 : ℝ) / 5) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  let eK : Fin q ≃ ZMod q := (Fintype.equivFinOfCardEq hcard_F).symm
  let K : Fin q → Set (AffineSubspace (ZMod q) (Fin 5 → ZMod q)) :=
    fun i ↦ wengerParallelClass (ZMod q) 5 (eK i)
  have hinjK : Function.Injective K :=
    (wengerParallelClass_injective (by norm_num : 2 ≤ 5)).comp eK.injective
  have hK : ∀ i, IsParallelLineClass (K i) :=
    fun i ↦ isParallelLineClass_wengerParallelClass (by norm_num : 1 ≤ 5) (eK i)
  have hlines_eq : wengerLines (ZMod q) 5 = ⋃ i : Fin q, K i := by
    ext L
    simp only [wengerLines_def, Set.mem_iUnion, K]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨eK.symm a, by simpa using ha⟩, fun ⟨i, hi⟩ ↦ ⟨eK i, hi⟩⟩
  let eSet : ↥(⋃ i : Fin q, K i) ≃ ↥(wengerLines (ZMod q) 5) :=
    { toFun := fun ⟨L, hL⟩ ↦ ⟨L, hlines_eq.symm ▸ hL⟩
      invFun := fun ⟨L, hL⟩ ↦ ⟨L, hlines_eq ▸ hL⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eInc : ((Fin 5 → ZMod q) ⊕ ↥(⋃ i : Fin q, K i)) ≃ Fin (q ^ 5) ⊕ Fin (q ^ 5) :=
    ((Equiv.refl _).sumCongr eSet).trans eSum
  have hSpan : ∀ (H : SimpleGraph (Fin (q ^ 5) ⊕ Fin (q ^ 5))) [DecidableRel H.Adj], H ≤ W →
      c * (#W.edgeFinset : ℝ) ≤ (#H.edgeFinset : ℝ) →
      SimpleGraph.cycleGraph 8 ⊑ H := by
    intro H _ hHW hHdense
    let H₀ : SimpleGraph ((Fin 5 → ZMod q) ⊕ ↥(⋃ i : Fin q, K i)) := H.comap eInc
    let ψ : H₀ ≃g H := { toEquiv := eInc, map_rel_iff' := Iff.rfl }
    have hH₀_le : H₀ ≤ pointLineIncidenceGraph (ZMod q) (⋃ i : Fin q, K i) := by
      intro u v huv
      have hWuv : W.Adj (eInc u) (eInc v) := hHW huv
      have hWeq : (wengerGraph (ZMod q) 5).Adj
          (((Equiv.refl _).sumCongr eSet) u) (((Equiv.refl _).sumCongr eSet) v) :=
        φ.map_rel_iff.mp hWuv
      rw [wengerGraph_def] at hWeq
      rcases u with x | ℓ <;> rcases v with y | ℓ' <;> exact hWeq
    have hdense₀ : c * (q : ℝ) ^ 6 ≤ (#H₀.edgeFinset : ℝ) := by
      have hcardH : (#H₀.edgeFinset : ℝ) = (#H.edgeFinset : ℝ) :=
        congrArg Nat.cast (card_edgeFinset_eq_of_iso ψ)
      have hW_real : (#W.edgeFinset : ℝ) = (q : ℝ) ^ 6 := by exact_mod_cast hW_edges
      rw [hcardH, ← hW_real]
      exact hHdense
    have hcont₀ : SimpleGraph.cycleGraph 8 ⊑ H₀ :=
      hq₀ q hq_pow hq_ge (ZMod q) hcard_F K hinjK hK H₀ hH₀_le hdense₀
    exact (isContained_congr Iso.refl ψ).mp hcont₀
  refine ⟨q, W, inferInstance, hprime, hN₀_pow, hW_bip_le, hW_bip, hW_free10, hW_edges,
    hW_rpow, hSpan, fun S hSdense ↦ ?_⟩
  have hSdense' : c * (#W.edgeFinset : ℝ) ≤ (#S.spanningCoe.edgeFinset : ℝ) := by
    rwa [card_edgeFinset_spanningCoe_eq_ncard_edgeSet S]
  exact (cycleGraph_isContained_subgraph_coe_iff S (by norm_num)).mpr
    (hSpan S.spanningCoe S.spanningCoe_le hSdense')

/-- **Theorem 1.3**: for every `c > 0` and `N₀ : ℕ`, there exist `N ≥ N₀`
and a $C_{10}$-free balanced bipartite graph `W` on `Fin N ⊕ Fin N` with `N ^ (6 / 5)` edges such
that every subgraph of `W` (spanning or general) with at least `c * |E(W)|` edges contains a copy
of $C_8$. -/
theorem wenger_counterexample (c : ℝ) (hc : 0 < c) (N₀ : ℕ) :
    ∃ (N : ℕ) (W : SimpleGraph (Fin N ⊕ Fin N)) (_ : DecidableRel W.Adj),
      N₀ ≤ N ∧ W ≤ completeBipartiteGraph (Fin N) (Fin N) ∧ W.IsBipartite ∧
        (SimpleGraph.cycleGraph 10).Free W ∧
        (#W.edgeFinset : ℝ) = (N : ℝ) ^ ((6 : ℝ) / 5) ∧
        (∀ (H : SimpleGraph (Fin N ⊕ Fin N)) [DecidableRel H.Adj], H ≤ W →
          c * (#W.edgeFinset : ℝ) ≤ (#H.edgeFinset : ℝ) →
          SimpleGraph.cycleGraph 8 ⊑ H) ∧
        (∀ (S : W.Subgraph),
          c * (#W.edgeFinset : ℝ) ≤ (S.edgeSet.ncard : ℝ) →
          SimpleGraph.cycleGraph 8 ⊑ S.coe) := by
  obtain ⟨q, W, _, _, hN₀, hle, hBip, hFree10, _, hEdges, hSpan, hSub⟩ :=
    wenger_counterexample_prime_witness c hc N₀
  exact ⟨q ^ 5, W, inferInstance, hN₀, hle, hBip, hFree10, hEdges, hSpan, hSub⟩

end WengerCounterexample

/-! ### 4. Refutation of Verstraëte's Conjecture -/

section Refutation

/-- Disproof of Verstraëte's even-cycle property for `(ℓ, k) = (4, 5)` via the hypercube
construction (`hypercube_counterexample`). -/
theorem not_verstraeteEvenCyclePairProp_four_five_via_hypercube :
    ¬ VerstraeteEvenCyclePairProp 4 5 := by
  rw [VerstraeteEvenCyclePairProp_def]
  rintro ⟨c, hc, hN⟩
  obtain ⟨N, G, _, _, hBip, hFree10, hForcing, _⟩ := hypercube_counterexample c hc 0
  obtain ⟨F, _, hFG, hFree8, hdense⟩ := hN N G hBip (by simpa using hFree10)
  exact (by simpa using hFree8 : (SimpleGraph.cycleGraph 8).Free F) (hForcing F hFG hdense)

/-- Disproof of Verstraëte's even-cycle property for `(ℓ, k) = (4, 5)` via the Wenger-graph
construction (`wenger_counterexample`). -/
theorem not_verstraeteEvenCyclePairProp_four_five_via_wenger :
    ¬ VerstraeteEvenCyclePairProp 4 5 := by
  rw [verstraeteEvenCyclePairProp_iff_fintype.{0}]
  rintro ⟨c, hc, hV⟩
  obtain ⟨N, W, _, _, _, hBip, hFree10, _, hForcing, _⟩ := wenger_counterexample c hc 0
  obtain ⟨F, _, hFW, hFree8, hdense⟩ := hV (Fin N ⊕ Fin N) W hBip (by simpa using hFree10)
  exact (by simpa using hFree8 : (SimpleGraph.cycleGraph 8).Free F) (hForcing F hFW hdense)

/-- Verstraëte's even-cycle property fails for `(ℓ, k) = (4, 5)`. -/
theorem not_verstraeteEvenCyclePairProp_four_five : ¬ VerstraeteEvenCyclePairProp 4 5 :=
  not_verstraeteEvenCyclePairProp_four_five_via_wenger

/-- **Refutation of Conjecture 1.1**: Verstraëte's even-cycle conjecture
is false. -/
theorem not_verstraeteEvenCycleConjecture : ¬ VerstraeteEvenCycleConjecture := by
  rw [VerstraeteEvenCycleConjecture_def]
  intro h
  exact not_verstraeteEvenCyclePairProp_four_five (h 4 5 (by decide) (by decide))

end Refutation

/-! ### 5. Section 4 Generalization: $1$-Subdivisions -/

section SectionFourGeneralization

/-- Subgraph containment is monotone under taking `1`-subdivisions: `B₁ ⊑ B₂` implies
`B₁.oneSubdivision ⊑ B₂.oneSubdivision`. -/
theorem oneSubdivision_isContained_of_isContained {W₁ W₂ : Type*}
    {B₁ : SimpleGraph W₁} {B₂ : SimpleGraph W₂} (h : B₁ ⊑ B₂) :
    B₁.oneSubdivision ⊑ B₂.oneSubdivision := by
  obtain ⟨f⟩ := h
  refine ⟨⟨{
    toFun := fun
      | .inl w => .inl (f w)
      | .inr e => .inr (f.mapEdgeSet e)
    map_rel' := fun {a b} hab ↦ by
      rcases a with w | e <;> rcases b with w' | e'
      · exact False.elim hab
      · rw [oneSubdivision_adj_inl_inr] at hab ⊢
        exact Sym2.mem_map.mpr ⟨w, hab, rfl⟩
      · rw [oneSubdivision_adj_inr_inl] at hab ⊢
        exact Sym2.mem_map.mpr ⟨w', hab, rfl⟩
      · exact False.elim hab }, fun a b hab ↦ ?_⟩⟩
  rcases a with w | e <;> rcases b with w' | e'
  · exact congrArg Sum.inl (f.injective (Sum.inl.inj hab))
  · exact False.elim (Sum.inl_ne_inr hab)
  · exact False.elim (Sum.inr_ne_inl hab)
  · exact congrArg Sum.inr (f.mapEdgeSet.injective (Sum.inr.inj hab))

/-- Every finite bipartite simple graph embeds into a complete bipartite graph
`completeBipartiteGraph (Fin s) (Fin t)` with `1 ≤ s` and `1 ≤ t`. -/
theorem isContained_completeBipartiteGraph_of_isBipartite {W : Type*} [Finite W]
    {B : SimpleGraph W} (hB : B.IsBipartite) :
    ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ B ⊑ completeBipartiteGraph (Fin s) (Fin t) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨col⟩ := hB
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let s : ℕ := Fintype.card W + 1
  let f : W → Fin s ⊕ Fin s := fun w ↦
    if col w = 0 then .inl (e w).castSucc else .inr (e w).castSucc
  have hf_inj : Function.Injective f := fun u v huv ↦ by
    by_cases hu : col u = 0 <;> by_cases hv : col v = 0 <;>
      simp only [f, hu, hv, ↓reduceIte] at huv
    · exact e.injective (Fin.castSucc_inj.mp (Sum.inl.inj huv))
    · exact False.elim (Sum.inl_ne_inr huv)
    · exact False.elim (Sum.inr_ne_inl huv)
    · exact e.injective (Fin.castSucc_inj.mp (Sum.inr.inj huv))
  refine ⟨s, s, by omega, by omega, ⟨⟨{ toFun := f, map_rel' := fun {u v} hadj ↦ ?_ },
    hf_inj⟩⟩⟩
  have hne : col u ≠ col v := col.valid hadj
  dsimp [f]
  rcases fin_two_cases (col u) with hu | hu <;> rcases fin_two_cases (col v) with hv | hv
  · exact False.elim (hne (hu.trans hv.symm))
  · simp [hu, hv, completeBipartiteGraph_adj]
  · simp [hu, hv, completeBipartiteGraph_adj]
  · exact False.elim (hne (hu.trans hv.symm))
where
  fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

/-- **Section 4 relative extremal bound for arbitrary `1`-subdivisions**: for `2 ≤ k` and any
finite bipartite graph `B`, there exist `C > 0` and `1 ≤ s` (depending only on `B`) such that
for every finite field `F` of size `q` and every injective family `K` of `q` parallel line classes
in `Fin k → F`, `ex(G_ℒ(F), B') ≤ C * q ^ (k + 1 - 1 / (2 * s))`. -/
theorem relativeExtremalNumber_pointLineIncidenceGraph_oneSubdivision_le.{u, v}
    {k : ℕ} (hk : 2 ≤ k) {W : Type v} [Finite W] {B : SimpleGraph W} (hB : B.IsBipartite) :
    ∃ (C : ℝ) (s : ℕ), 0 < C ∧ 1 ≤ s ∧
      ∀ (F : Type u) [Field F] [Fintype F]
        (K : Fin (Fintype.card F) → Set (AffineSubspace F (Fin k → F))),
        Function.Injective K → (∀ i, IsParallelLineClass (K i)) →
        (relativeExtremalNumber (pointLineIncidenceGraph F (⋃ i, K i))
            B.oneSubdivision : ℝ) ≤
          C * (Fintype.card F : ℝ) ^ ((k : ℝ) + 1 - 1 / (2 * (s : ℝ))) := by
  obtain ⟨s, t, hs, ht, hcont⟩ := isContained_completeBipartiteGraph_of_isBipartite hB
  have hsub := oneSubdivision_isContained_of_isContained hcont
  let C : ℝ := 1 + Real.sqrt ((t : ℝ) + (s : ℝ))
  refine ⟨C, s, by positivity, hs, fun F _ _ K hinj hK ↦ ?_⟩
  have hmono :
      relativeExtremalNumber (pointLineIncidenceGraph F (⋃ i, K i)) B.oneSubdivision ≤
        relativeExtremalNumber (pointLineIncidenceGraph F (⋃ i, K i))
          (completeBipartiteGraph (Fin s) (Fin t)).oneSubdivision :=
    relativeExtremalNumber_mono_right _ hsub
  have hle :
      (relativeExtremalNumber (pointLineIncidenceGraph F (⋃ i, K i))
          (completeBipartiteGraph (Fin s) (Fin t)).oneSubdivision : ℝ) ≤
        C * (Fintype.card F : ℝ) ^ ((k : ℝ) + 1 - 1 / (2 * (s : ℝ))) := by
    rw [relativeExtremalNumber_le_iff_of_nonneg _ _ (by positivity)]
    intro H _ hH hfree
    exact card_edgeFinset_le_of_free_oneSubdivision_completeBipartiteGraph hk hs ht hinj hK hH
      hfree
  exact (Nat.cast_le.mpr hmono).trans hle

private lemma rpow_sub_threshold_contradiction {k s : ℕ} (hs : 1 ≤ s)
    {C δ : ℝ} (hδ : 0 < δ) {q : ℕ} (hq1 : 1 ≤ q)
    (hq_lt : (C / δ) ^ (2 * s) < (q : ℝ))
    (hle : δ * (q : ℝ) ^ (k + 1) ≤
      C * (q : ℝ) ^ ((k : ℝ) + 1 - 1 / (2 * (s : ℝ)))) : False := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hdiv : C ^ (2 * s) / δ ^ (2 * s) < (q : ℝ) := by rwa [← div_pow]
  have hlt1 : C ^ (2 * s) < (q : ℝ) * δ ^ (2 * s) := (div_lt_iff₀ (by positivity)).mp hdiv
  let m : ℕ := 2 * s * (k + 1) - 1
  have hm_eq : m + 1 = 2 * s * (k + 1) := by
    have : 1 ≤ 2 * s * (k + 1) := by nlinarith
    omega
  have hexp : ((k : ℝ) + 1 - 1 / (2 * (s : ℝ))) * ((2 * s : ℕ) : ℝ) = (m : ℝ) := by
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : ((k : ℝ) + 1 - 1 / (2 * (s : ℝ))) * (2 * (s : ℝ)) =
        2 * (s : ℝ) * ((k : ℝ) + 1) - 1 := by field_simp
    have h2 : (m : ℝ) = 2 * (s : ℝ) * ((k : ℝ) + 1) - 1 := by
      have hcast : ((m + 1 : ℕ) : ℝ) = ((2 * s * (k + 1) : ℕ) : ℝ) := congrArg Nat.cast hm_eq
      push_cast at hcast; linarith
    push_cast; linarith
  have hrhs_pow :
      (C * (q : ℝ) ^ ((k : ℝ) + 1 - 1 / (2 * (s : ℝ)))) ^ (2 * s) =
        C ^ (2 * s) * (q : ℝ) ^ m := by
    rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul hq_pos.le, hexp,
      Real.rpow_natCast]
  have hlhs_pow :
      (δ * (q : ℝ) ^ (k + 1)) ^ (2 * s) = ((q : ℝ) * δ ^ (2 * s)) * (q : ℝ) ^ m := by
    calc (δ * (q : ℝ) ^ (k + 1)) ^ (2 * s)
        = δ ^ (2 * s) * (q : ℝ) ^ ((k + 1) * (2 * s)) := by rw [mul_pow, ← pow_mul]
      _ = δ ^ (2 * s) * (q : ℝ) ^ (m + 1) := by rw [mul_comm (k + 1) (2 * s), hm_eq]
      _ = ((q : ℝ) * δ ^ (2 * s)) * (q : ℝ) ^ m := by rw [pow_succ]; ring
  have hpow := pow_le_pow_left₀ (by positivity) hle (2 * s)
  rw [hlhs_pow, hrhs_pow] at hpow
  have hmul : C ^ (2 * s) * (q : ℝ) ^ m < ((q : ℝ) * δ ^ (2 * s)) * (q : ℝ) ^ m :=
    mul_lt_mul_of_pos_right hlt1 (by positivity)
  linarith

/-- **Section 4 positive-density threshold for arbitrary `1`-subdivisions**: for `2 ≤ k`, any
finite bipartite graph `B`, and any `δ > 0`, every spanning subgraph `H` of
`pointLineIncidenceGraph F (⋃ i, K i)` (`q ≥ q₀`) with at least `δ * q ^ (k + 1)` edges contains
`B.oneSubdivision`. -/
theorem pointLineIncidenceGraph_oneSubdivision_threshold.{u, v}
    {k : ℕ} (hk : 2 ≤ k) {W : Type v} [Finite W] {B : SimpleGraph W} (hB : B.IsBipartite) :
    ∀ δ : ℝ, 0 < δ → ∃ q₀ : ℕ,
      ∀ (F : Type u) [Field F] [Fintype F], q₀ ≤ Fintype.card F →
        ∀ (K : Fin (Fintype.card F) → Set (AffineSubspace F (Fin k → F))),
          Function.Injective K → (∀ i, IsParallelLineClass (K i)) →
          ∀ (H : SimpleGraph ((Fin k → F) ⊕ ↥(⋃ i, K i))) [DecidableRel H.Adj],
            H ≤ pointLineIncidenceGraph F (⋃ i, K i) →
            δ * (Fintype.card F : ℝ) ^ (k + 1) ≤ (#H.edgeFinset : ℝ) →
            B.oneSubdivision ⊑ H := by
  intro δ hδ
  obtain ⟨C, s, _, hs, hbound⟩ :=
    relativeExtremalNumber_pointLineIncidenceGraph_oneSubdivision_le.{u, v} hk hB
  obtain ⟨N, hN⟩ := exists_nat_gt ((C / δ) ^ (2 * s))
  refine ⟨max 1 N, fun F _ _ hq K hinj hK H _ hH hdense ↦ ?_⟩
  by_contra hnot
  have hfree : B.oneSubdivision.Free H := hnot
  have hle_ex : (#H.edgeFinset : ℝ) ≤
      (relativeExtremalNumber (pointLineIncidenceGraph F (⋃ i, K i))
        B.oneSubdivision : ℝ) :=
    Nat.cast_le.mpr (card_edgeFinset_le_relativeExtremalNumber hH hfree)
  have hle_bound := hbound F K hinj hK
  have hq1 : 1 ≤ Fintype.card F := (le_max_left 1 N).trans hq
  have hN_le : N ≤ Fintype.card F := (le_max_right 1 N).trans hq
  exact rpow_sub_threshold_contradiction hs hδ hq1
    (hN.trans_le (Nat.cast_le.mpr hN_le)) (hdense.trans (hle_ex.trans hle_bound))

private lemma isContained_subgraph_coe_of_spanningCoe_of_card_le {V U : Type*}
    [Fintype V] [Finite U] {G : SimpleGraph U} {H : SimpleGraph V}
    (S : G.Subgraph) (hcont : H ⊑ S.spanningCoe) (hcard : Fintype.card V ≤ S.verts.ncard) :
    H ⊑ S.coe := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  rw [Set.ncard_eq_toFinset_card'] at hcard
  obtain ⟨f⟩ := hcont
  let Vact : Finset V := Finset.univ.filter fun v ↦ ∃ w : V, H.Adj v w
  let Viso : Finset V := Finset.univ.filter fun v ↦ ¬ ∃ w : V, H.Adj v w
  have hpart : #Vact + #Viso = Fintype.card V := by
    rw [← Finset.card_univ (α := V)]
    exact Finset.card_filter_add_card_filter_not _
  have hact_mem : ∀ v ∈ Vact, f v ∈ S.verts := fun v hv ↦ by
    obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hv).2
    exact S.edge_vert (f.toHom.map_adj hw)
  let used : Finset U := Vact.image f
  have hused_sub : used ⊆ S.verts.toFinset := fun u hu ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact Set.mem_toFinset.mpr (hact_mem v hv)
  have hused_card : #used = #Vact := Finset.card_image_of_injective _ f.injective
  have hrem_card : #Viso ≤ #(S.verts.toFinset \ used) := by
    rw [Finset.card_sdiff_of_subset hused_sub, hused_card]
    omega
  let eIso : Viso ≃ Fin (#Viso) := Finset.equivFin Viso
  let eRem : Fin (#(S.verts.toFinset \ used)) ≃ (S.verts.toFinset \ used : Finset U) :=
    (Finset.equivFin (S.verts.toFinset \ used)).symm
  let gIso : Viso → U := fun v ↦ (eRem ⟨(eIso v).1, lt_of_lt_of_le (eIso v).2 hrem_card⟩).1
  have hgIso_mem : ∀ v : Viso, gIso v ∈ S.verts.toFinset \ used := fun v ↦
    (eRem ⟨(eIso v).1, lt_of_lt_of_le (eIso v).2 hrem_card⟩).2
  have hgIso_inj : Function.Injective gIso := fun v₁ v₂ h ↦ by
    have hfin := congrArg Fin.val (eRem.injective (Subtype.ext h))
    exact eIso.injective (Fin.ext hfin)
  have hviso_mem : ∀ {v : V}, v ∉ Vact → v ∈ Viso := fun {v} hv ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun ⟨w, hw⟩ ↦
      hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨w, hw⟩⟩)⟩
  let toU : V → U := fun v ↦ if hv : v ∈ Vact then f v else gIso ⟨v, hviso_mem hv⟩
  have htoU_mem : ∀ v, toU v ∈ S.verts := fun v ↦ by
    dsimp [toU]; split_ifs with hv
    · exact hact_mem v hv
    · exact Set.mem_toFinset.mp (Finset.mem_sdiff.mp (hgIso_mem _)).1
  have htoU_act : ∀ {v}, v ∈ Vact → toU v = f v := fun hv ↦ by dsimp [toU]; split_ifs; rfl
  have htoU_iso : ∀ {v} (hv : v ∉ Vact), toU v = gIso ⟨v, hviso_mem hv⟩ := fun hv ↦ by
    dsimp [toU]; split_ifs; rfl
  let toV : V → S.verts := fun v ↦ ⟨toU v, htoU_mem v⟩
  refine ⟨⟨{ toFun := toV, map_rel' := fun {a b} hab ↦ ?_ }, fun a b hab ↦ ?_⟩⟩
  · have ha : a ∈ Vact := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨b, hab⟩⟩
    have hb : b ∈ Vact := Finset.mem_filter.mpr ⟨Finset.mem_univ b, ⟨a, hab.symm⟩⟩
    change S.Adj (toU a) (toU b)
    rw [htoU_act ha, htoU_act hb]
    exact f.toHom.map_adj hab
  · have hU : toU a = toU b := congrArg Subtype.val hab
    by_cases ha : a ∈ Vact <;> by_cases hb : b ∈ Vact
    · rw [htoU_act ha, htoU_act hb] at hU; exact f.injective hU
    · rw [htoU_act ha, htoU_iso hb] at hU
      exact False.elim ((Finset.mem_sdiff.mp (hgIso_mem ⟨b, hviso_mem hb⟩)).2
        (hU ▸ Finset.mem_image_of_mem f ha))
    · rw [htoU_iso ha, htoU_act hb] at hU
      exact False.elim ((Finset.mem_sdiff.mp (hgIso_mem ⟨a, hviso_mem ha⟩)).2
        (hU.symm ▸ Finset.mem_image_of_mem f hb))
    · rw [htoU_iso ha, htoU_iso hb] at hU; exact congrArg Subtype.val (hgIso_inj hU)

/-- **`Subgraph` version of `pointLineIncidenceGraph_oneSubdivision_threshold.{u, v}`**: holds even
when `B` has isolated vertices, by choosing `q₀` large enough to ensure `|S.verts| ≥ |V(B')|`. -/
theorem pointLineIncidenceGraph_oneSubdivision_threshold_subgraph.{u, v}
    {k : ℕ} (hk : 2 ≤ k) {W : Type v} [Finite W] {B : SimpleGraph W} (hB : B.IsBipartite) :
    ∀ δ : ℝ, 0 < δ → ∃ q₀ : ℕ,
      ∀ (F : Type u) [Field F] [Fintype F], q₀ ≤ Fintype.card F →
        ∀ (K : Fin (Fintype.card F) → Set (AffineSubspace F (Fin k → F))),
          Function.Injective K → (∀ i, IsParallelLineClass (K i)) →
          ∀ (S : (pointLineIncidenceGraph F (⋃ i, K i)).Subgraph),
            δ * (Fintype.card F : ℝ) ^ (k + 1) ≤ (S.edgeSet.ncard : ℝ) →
            B.oneSubdivision ⊑ S.coe := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  intro δ hδ
  obtain ⟨q₀, hq₀⟩ := pointLineIncidenceGraph_oneSubdivision_threshold.{u, v} hk hB δ hδ
  obtain ⟨M, hM⟩ := exists_nat_gt ((Fintype.card (OneSubdivVertex B) : ℝ) / δ)
  refine ⟨max 1 (max q₀ M), fun F _ _ hq K hinj hK S hdense ↦ ?_⟩
  have hq1 : 1 ≤ Fintype.card F := (le_max_left 1 _).trans hq
  have hq_ge : q₀ ≤ Fintype.card F := (le_max_left q₀ M).trans ((le_max_right 1 _).trans hq)
  have hM_le : M ≤ Fintype.card F := (le_max_right q₀ M).trans ((le_max_right 1 _).trans hq)
  have hdense' : δ * (Fintype.card F : ℝ) ^ (k + 1) ≤ (#S.spanningCoe.edgeFinset : ℝ) := by
    rwa [card_edgeFinset_spanningCoe_eq_ncard_edgeSet S]
  have hcont := hq₀ F hq_ge K hinj hK S.spanningCoe S.spanningCoe_le hdense'
  let q : ℕ := Fintype.card F
  have hsum_deg : ∑ x : Fin k → F, S.spanningCoe.degree (.inl x) = #S.spanningCoe.edgeFinset :=
    sum_degree_inl_eq_card_edgeFinset
      (S.spanningCoe_le.trans (pointLineIncidenceGraph_le_completeBipartiteGraph F (⋃ i, K i)))
  let A : Finset (Fin k → F) := Finset.univ.filter fun x ↦ Sum.inl x ∈ S.verts
  have hdeg_le : ∀ x : Fin k → F, S.spanningCoe.degree (.inl x) ≤
      if x ∈ A then q else 0 := fun x ↦ by
    by_cases hx : x ∈ A
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
      have h1 : S.spanningCoe.degree (.inl x) ≤
          (pointLineIncidenceGraph F (⋃ i, K i)).degree (.inl x) :=
        SimpleGraph.degree_le_of_le S.spanningCoe_le
      have h2 := degree_inl_pointLineIncidenceGraph_iUnion hinj hK x
      rw [Fintype.card_fin] at h2; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
      have hzero : S.spanningCoe.neighborFinset (.inl x) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv; rw [mem_neighborFinset] at hv
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, S.edge_vert hv⟩)
      rw [← S.spanningCoe.card_neighborFinset_eq_degree, hzero, Finset.card_empty]
  have hcard_edges_le : #S.spanningCoe.edgeFinset ≤ #A * q := by
    calc #S.spanningCoe.edgeFinset
        = ∑ x : Fin k → F, S.spanningCoe.degree (.inl x) := hsum_deg.symm
      _ ≤ ∑ x : Fin k → F, (if x ∈ A then q else 0) := Finset.sum_le_sum fun x _ ↦ hdeg_le x
      _ = #A * q := by simp [Finset.sum_ite_mem]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hA_le_S : #A ≤ S.verts.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    refine Finset.card_le_card_of_injOn Sum.inl
      (fun x hx ↦ Set.mem_toFinset.mpr (Finset.mem_filter.mp hx).2) (fun _ _ _ _ h ↦ Sum.inl.inj h)
  have hcard_real : (Fintype.card (OneSubdivVertex B) : ℝ) ≤ (S.verts.ncard : ℝ) := by
    have h1 : (Fintype.card (OneSubdivVertex B) : ℝ) < δ * (q : ℝ) := by
      rw [mul_comm]; exact (div_lt_iff₀ hδ).mp (hM.trans_le (Nat.cast_le.mpr hM_le))
    have h2 : (q : ℝ) ≤ (q : ℝ) ^ k := by
      simpa using (Nat.cast_le (α := ℝ)).mpr (Nat.pow_le_pow_right hq1 (by omega : 1 ≤ k))
    have h3 : δ * (q : ℝ) ^ (k + 1) ≤ (#A : ℝ) * (q : ℝ) :=
      hdense'.trans (by exact_mod_cast hcard_edges_le)
    have h4 : δ * (q : ℝ) ^ k ≤ (#A : ℝ) := by
      have : (δ * (q : ℝ) ^ k) * (q : ℝ) ≤ (#A : ℝ) * (q : ℝ) := by
        calc (δ * (q : ℝ) ^ k) * (q : ℝ) = δ * (q : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
          _ ≤ (#A : ℝ) * (q : ℝ) := h3
      exact le_of_mul_le_mul_right this hq_pos
    have h5 : (#A : ℝ) ≤ (S.verts.ncard : ℝ) := Nat.cast_le.mpr hA_le_S
    nlinarith
  exact isContained_subgraph_coe_of_spanningCoe_of_card_le S hcont (by exact_mod_cast hcard_real)

/-- **Section 4 asymptotic `o(q^(k+1))` bound**: for `2 ≤ k` and any finite bipartite graph `B`,
`ex(G_ℒ(q), B') = o(q^(k+1))` as `q → ∞`. -/
theorem isLittleO_sup_oneSubdivision_free_pointLineIncidenceGraph
    {k : ℕ} (hk : 2 ≤ k) {W : Type*} [Finite W] {B : SimpleGraph W} (hB : B.IsBipartite) :
    (fun q : ℕ ↦
      sSup {m : ℝ | ∃ (F : Type) (_ : Field F) (_ : Fintype F)
        (K : Fin q → Set (AffineSubspace F (Fin k → F)))
        (H : SimpleGraph ((Fin k → F) ⊕ ↥(⋃ i, K i))) (_ : DecidableRel H.Adj),
        Fintype.card F = q ∧ Function.Injective K ∧ (∀ i, IsParallelLineClass (K i)) ∧
          H ≤ pointLineIncidenceGraph F (⋃ i, K i) ∧
          B.oneSubdivision.Free H ∧ m = (#H.edgeFinset : ℝ)})
      =o[Filter.atTop] (fun q : ℕ ↦ (q : ℝ) ^ (k + 1)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨q₀, hq₀⟩ := pointLineIncidenceGraph_oneSubdivision_threshold.{0, _} hk hB ε hε
  filter_upwards [eventually_ge_atTop q₀] with q hq
  set S : Set ℝ :=
    {m : ℝ | ∃ (F : Type) (_ : Field F) (_ : Fintype F)
      (K : Fin q → Set (AffineSubspace F (Fin k → F)))
      (H : SimpleGraph ((Fin k → F) ⊕ ↥(⋃ i, K i))) (_ : DecidableRel H.Adj),
      Fintype.card F = q ∧ Function.Injective K ∧ (∀ i, IsParallelLineClass (K i)) ∧
        H ≤ pointLineIncidenceGraph F (⋃ i, K i) ∧
        B.oneSubdivision.Free H ∧ m = (#H.edgeFinset : ℝ)}
  have hsSup_nonneg : 0 ≤ sSup S := Real.sSup_nonneg fun m hm ↦ by
    rcases hm with ⟨F, _, _, K, H, _, _, _, _, _, _, rfl⟩
    exact Nat.cast_nonneg _
  have hpow_nonneg : 0 ≤ (q : ℝ) ^ (k + 1) := by positivity
  rw [Real.norm_of_nonneg hsSup_nonneg, Real.norm_of_nonneg hpow_nonneg]
  by_cases hne : S.Nonempty
  · refine csSup_le hne fun m hm ↦ ?_
    rcases hm with ⟨F, _, _, K, H, _, hcard, hinj, hK, hH, hfree, rfl⟩
    subst q
    by_contra hgt
    push Not at hgt
    exact hfree (hq₀ F hq K hinj hK H hH hgt.le)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    positivity

private lemma cycleGraph_adj_iff_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a b : Fin n) :
    (SimpleGraph.cycleGraph n).Adj a b ↔ a - b = 1 ∨ b - a = 1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
  subst hm
  convert SimpleGraph.cycleGraph_adj

private lemma fin_even_add_one_parity {m : ℕ} (hm : 2 ≤ m) (heven : 2 ∣ m) [NeZero m]
    (x : Fin m) :
    (x + 1).1 % 2 = 1 - x.1 % 2 := by
  have h1 : 1 < m := by omega
  have h2 : (x + 1).1 = (x.1 + 1) % m := by
    rw [Fin.val_add, show ((1 : Fin m) : ℕ) = 1 from Nat.mod_eq_of_lt h1]
  rw [h2, Nat.mod_mod_of_dvd _ heven]
  omega

private lemma isBipartite_cycleGraph_two_mul (k : ℕ) :
    (SimpleGraph.cycleGraph (2 * k)).IsBipartite := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨Coloring.mk Fin.elim0 fun {a} _ ↦ Fin.elim0 a⟩
  · let _ : NeZero (2 * k) := ⟨by omega⟩
    refine ⟨Coloring.mk (fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩) fun {a b} hab hcol ↦ ?_⟩
    rw [cycleGraph_adj_iff_of_two_le (by omega : 2 ≤ 2 * k)] at hab
    have hmod := Fin.mk.inj hcol
    rcases hab with h | h
    · have ha : a = b + 1 := (eq_add_of_sub_eq h).trans (add_comm 1 b)
      rw [ha, fin_even_add_one_parity (by omega) ⟨k, rfl⟩ b] at hmod; omega
    · have hb : b = a + 1 := (eq_add_of_sub_eq h).trans (add_comm 1 a)
      rw [hb, fin_even_add_one_parity (by omega) ⟨k, rfl⟩ a] at hmod; omega

/-- Explicit graph isomorphism `(cycleGraph (2 * k)).oneSubdivision ≃g cycleGraph (4 * k)` for
all `2 ≤ k`. -/
noncomputable def cycleGraph_two_mul_oneSubdivisionIso (k : ℕ) (hk : 2 ≤ k) :
    (SimpleGraph.cycleGraph (2 * k)).oneSubdivision ≃g SimpleGraph.cycleGraph (4 * k) := by
  let _ : NeZero (2 * k) := ⟨by omega⟩
  let _ : NeZero (4 * k) := ⟨by omega⟩
  have hedge_adj : ∀ i : Fin (2 * k), (SimpleGraph.cycleGraph (2 * k)).Adj i (i + 1) := fun i ↦ by
    rw [cycleGraph_adj_iff_of_two_le (by omega : 2 ≤ 2 * k)]; right; exact add_sub_cancel_left i 1
  have hedge_inj : Function.Injective (fun i : Fin (2 * k) ↦ s(i, i + 1)) := fun i j hij ↦ by
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have h02 : (2 : Fin (2 * k)) = 0 := by
        have htwo : (2 : Fin (2 * k)) = (1 : Fin (2 * k)) + 1 := Fin.ext (by
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < 2 * k),
            Nat.mod_eq_of_lt (by omega : 1 < 2 * k)])
        calc (2 : Fin (2 * k)) = (1 : Fin (2 * k)) + 1 := htwo
          _ = ((j + 1) + 1) - j := by abel
          _ = j - j := by rw [← h1, h2]
          _ = 0 := sub_self j
      have hval : 2 % (2 * k) = 0 := congrArg Fin.val h02
      rw [Nat.mod_eq_of_lt (by omega : 2 < 2 * k)] at hval; omega
  let fwd : Fin (4 * k) → OneSubdivVertex (SimpleGraph.cycleGraph (2 * k)) := fun z ↦
    if z.1 % 2 = 0 then .inl ⟨z.1 / 2, by omega⟩
    else .inr ⟨s(⟨z.1 / 2, by omega⟩, ⟨z.1 / 2, by omega⟩ + 1), hedge_adj ⟨z.1 / 2, by omega⟩⟩
  have hfwd_even : ∀ z : Fin (4 * k), z.1 % 2 = 0 → fwd z = .inl ⟨z.1 / 2, by omega⟩ :=
    fun z hz ↦ by dsimp [fwd]; exact ite_eq_left_iff.mpr fun h ↦ absurd hz h
  have hfwd_odd : ∀ z : Fin (4 * k), z.1 % 2 ≠ 0 →
      fwd z = .inr ⟨s(⟨z.1 / 2, by omega⟩, ⟨z.1 / 2, by omega⟩ + 1),
        hedge_adj ⟨z.1 / 2, by omega⟩⟩ := fun z hz ↦ by
    dsimp [fwd]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hz
  have hfwd_inj : Function.Injective fwd := fun z₁ z₂ hz ↦ by
    by_cases h1 : z₁.1 % 2 = 0 <;> by_cases h2 : z₂.1 % 2 = 0
    · rw [hfwd_even z₁ h1, hfwd_even z₂ h2] at hz
      have hdiv := congrArg Fin.val (Sum.inl.inj hz); dsimp at hdiv; exact Fin.ext (by omega)
    · rw [hfwd_even z₁ h1, hfwd_odd z₂ h2] at hz; exact False.elim (Sum.inl_ne_inr hz)
    · rw [hfwd_odd z₁ h1, hfwd_even z₂ h2] at hz; exact False.elim (Sum.inr_ne_inl hz)
    · rw [hfwd_odd z₁ h1, hfwd_odd z₂ h2] at hz
      have hdiv := congrArg Fin.val (hedge_inj (Subtype.mk.inj (Sum.inr.inj hz)))
      dsimp at hdiv; exact Fin.ext (by omega)
  have hfwd_surj : Function.Surjective fwd := fun v ↦ by
    rcases v with i | ⟨e, he⟩
    · refine ⟨⟨2 * i.1, by omega⟩, ?_⟩
      rw [hfwd_even _ (by dsimp; omega)]; exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeSet, cycleGraph_adj_iff_of_two_le (by omega : 2 ≤ 2 * k)] at he
      rcases he with hab | hba
      · have ha : a = b + 1 := (eq_add_of_sub_eq hab).trans (add_comm 1 b)
        refine ⟨⟨2 * b.1 + 1, by omega⟩, ?_⟩
        rw [hfwd_odd _ (by dsimp; omega)]; congr 1; apply Subtype.ext; dsimp
        rw [show (⟨(2 * b.1 + 1) / 2, by omega⟩ : Fin (2 * k)) = b from Fin.ext (by dsimp; omega),
          ha, Sym2.eq_swap]
      · have hb : b = a + 1 := (eq_add_of_sub_eq hba).trans (add_comm 1 a)
        refine ⟨⟨2 * a.1 + 1, by omega⟩, ?_⟩
        rw [hfwd_odd _ (by dsimp; omega)]; congr 1; apply Subtype.ext; dsimp
        rw [show (⟨(2 * a.1 + 1) / 2, by omega⟩ : Fin (2 * k)) = a from Fin.ext (by dsimp; omega),
          hb]
  let eInv : Fin (4 * k) ≃ OneSubdivVertex (SimpleGraph.cycleGraph (2 * k)) :=
    Equiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩
  have heInv : ∀ z, eInv z = fwd z := fun _ ↦ rfl
  have hrel : ∀ z₁ z₂ : Fin (4 * k),
      (SimpleGraph.cycleGraph (4 * k)).Adj z₁ z₂ ↔
        (SimpleGraph.cycleGraph (2 * k)).oneSubdivision.Adj (eInv z₁) (eInv z₂) := by
    have hhalf : ∀ u v : Fin (4 * k), u.1 % 2 = 0 → v.1 % 2 = 1 →
        ((SimpleGraph.cycleGraph (4 * k)).Adj u v ↔
          (SimpleGraph.cycleGraph (2 * k)).oneSubdivision.Adj (eInv u) (eInv v)) := by
      intro u v hu hv
      rw [heInv u, heInv v, hfwd_even u hu, hfwd_odd v (by omega),
        oneSubdivision_adj_inl_inr, Sym2.mem_iff,
        cycleGraph_adj_iff_of_two_le (by omega : 2 ≤ 4 * k)]
      let i : Fin (2 * k) := ⟨u.1 / 2, by omega⟩
      let j : Fin (2 * k) := ⟨v.1 / 2, by omega⟩
      change u - v = 1 ∨ v - u = 1 ↔ i = j ∨ i = j + 1
      have hu_eq : u.1 = 2 * i.1 := by dsimp [i]; omega
      have hv_eq : v.1 = 2 * j.1 + 1 := by dsimp [j]; omega
      have h1_4k : ((1 : Fin (4 * k)) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      have h1_2k : ((1 : Fin (2 * k)) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      have hvu_iff : v - u = 1 ↔ i = j := by
        constructor
        · intro h
          have hv' : v = u + 1 := (eq_add_of_sub_eq h).trans (add_comm 1 u)
          have hval := congrArg Fin.val hv'
          rw [Fin.val_add, h1_4k, Nat.mod_eq_of_lt (by omega : u.1 + 1 < 4 * k)] at hval
          exact Fin.ext (by dsimp [i, j]; omega)
        · intro hij
          have hijv := congrArg Fin.val hij; dsimp [i, j] at hijv
          have hv' : v = u + 1 := Fin.ext (by
            rw [Fin.val_add, h1_4k, Nat.mod_eq_of_lt (by omega : u.1 + 1 < 4 * k)]; omega)
          rw [hv', add_sub_cancel_left]
      have huv_iff : u - v = 1 ↔ i = j + 1 := by
        constructor
        · intro h
          have hu' : u = v + 1 := (eq_add_of_sub_eq h).trans (add_comm 1 v)
          have hval := congrArg Fin.val hu'
          rw [Fin.val_add, h1_4k, hv_eq, hu_eq] at hval
          have hmod : (2 * j.1 + 1 + 1) % (4 * k) = 2 * ((j.1 + 1) % (2 * k)) := by
            rw [show 2 * j.1 + 1 + 1 = 2 * (j.1 + 1) by ring,
              show 4 * k = 2 * (2 * k) by ring, Nat.mul_mod_mul_left]
          rw [hmod] at hval
          exact Fin.ext (by dsimp [i, j] at hval ⊢; rw [Fin.val_add, h1_2k]; dsimp; omega)
        · intro hij
          have hval := congrArg Fin.val hij; rw [Fin.val_add, h1_2k] at hval
          have hu' : u = v + 1 := Fin.ext (by
            dsimp [i, j] at hval ⊢
            rw [Fin.val_add, h1_4k, hv_eq, hu_eq,
              show 2 * j.1 + 1 + 1 = 2 * (j.1 + 1) by ring,
              show 4 * k = 2 * (2 * k) by ring, Nat.mul_mod_mul_left, ← hval])
          rw [hu', add_sub_cancel_left]
      rw [huv_iff, hvu_iff, or_comm]
    have hL_par : ∀ z₁ z₂ : Fin (4 * k), z₁.1 % 2 = z₂.1 % 2 →
        ¬ (SimpleGraph.cycleGraph (4 * k)).Adj z₁ z₂ := fun z₁ z₂ hpar hadj ↦ by
      rw [cycleGraph_adj_iff_of_two_le (by omega : 2 ≤ 4 * k)] at hadj
      rcases hadj with h | h
      · have hz1 := congrArg Fin.val ((eq_add_of_sub_eq h).trans (add_comm 1 z₂))
        have := fin_even_add_one_parity (by omega : 2 ≤ 4 * k) ⟨2 * k, by ring⟩ z₂; omega
      · have hz2 := congrArg Fin.val ((eq_add_of_sub_eq h).trans (add_comm 1 z₁))
        have := fin_even_add_one_parity (by omega : 2 ≤ 4 * k) ⟨2 * k, by ring⟩ z₁; omega
    intro z₁ z₂
    rcases Nat.mod_two_eq_zero_or_one z₁.1 with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one z₂.1 with h2 | h2
    · exact iff_of_false (hL_par z₁ z₂ (by omega)) (by
        rw [heInv z₁, heInv z₂, hfwd_even z₁ h1, hfwd_even z₂ h2]
        exact oneSubdivision_adj_inl_inl)
    · exact hhalf z₁ z₂ h1 h2
    · rw [adj_comm (SimpleGraph.cycleGraph (4 * k)),
        adj_comm (SimpleGraph.cycleGraph (2 * k)).oneSubdivision]
      exact hhalf z₂ z₁ h2 h1
    · exact iff_of_false (hL_par z₁ z₂ (by omega)) (by
        rw [heInv z₁, heInv z₂, hfwd_odd z₁ (by omega), hfwd_odd z₂ (by omega)]
        exact oneSubdivision_adj_inr_inr)
  exact ({ toEquiv := eInv, map_rel_iff' := (hrel _ _).symm } :
    SimpleGraph.cycleGraph (4 * k) ≃g (SimpleGraph.cycleGraph (2 * k)).oneSubdivision).symm

/-- For `1 ≤ k`, `wengerGraph F (2 * k)` has `2 * (Fintype.card F) ^ (2 * k)` vertices. -/
theorem fintypeCard_wengerGraph_two_mul {k : ℕ} (hk : 1 ≤ k) (F : Type*) [Field F] [Fintype F] :
    Fintype.card ((Fin (2 * k) → F) ⊕ ↥(wengerLines F (2 * k))) =
      2 * (Fintype.card F) ^ (2 * k) := by
  rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin,
    fintypeCard_wengerLines F (by omega : 2 ≤ 2 * k)]
  ring

/-- For `1 ≤ k`, `wengerGraph F (2 * k)` has `(Fintype.card F) ^ (2 * k + 1)` edges. -/
theorem card_edgeFinset_wengerGraph_two_mul {k : ℕ} (hk : 1 ≤ k) (F : Type*) [Field F]
    [Fintype F] [DecidableRel (wengerGraph F (2 * k)).Adj] :
    #(wengerGraph F (2 * k)).edgeFinset = (Fintype.card F) ^ (2 * k + 1) :=
  card_edgeFinset_wengerGraph F (by omega : 2 ≤ 2 * k)

private lemma cycleGraph_two_mul_isContained_completeBipartiteGraph {k : ℕ} (hk : 1 ≤ k) :
    SimpleGraph.cycleGraph (2 * k) ⊑ completeBipartiteGraph (Fin k) (Fin k) := by
  let _ : NeZero (2 * k) := ⟨by omega⟩
  let f : Fin (2 * k) → Fin k ⊕ Fin k := fun i ↦
    if i.1 % 2 = 0 then .inl ⟨i.1 / 2, by omega⟩ else .inr ⟨i.1 / 2, by omega⟩
  have hf_even : ∀ i : Fin (2 * k), i.1 % 2 = 0 → f i = .inl ⟨i.1 / 2, by omega⟩ :=
    fun i hi ↦ by dsimp [f]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi h
  have hf_odd : ∀ i : Fin (2 * k), i.1 % 2 ≠ 0 → f i = .inr ⟨i.1 / 2, by omega⟩ :=
    fun i hi ↦ by dsimp [f]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hi
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
    · rw [hf_even i hi, hf_even j hj] at hij
      have hdiv := congrArg Fin.val (Sum.inl.inj hij); dsimp at hdiv; exact Fin.ext (by omega)
    · rw [hf_even i hi, hf_odd j hj] at hij; exact False.elim (Sum.inl_ne_inr hij)
    · rw [hf_odd i hi, hf_even j hj] at hij; exact False.elim (Sum.inr_ne_inl hij)
    · rw [hf_odd i hi, hf_odd j hj] at hij
      have hdiv := congrArg Fin.val (Sum.inr.inj hij); dsimp at hdiv; exact Fin.ext (by omega)
  refine ⟨⟨{ toFun := f, map_rel' := fun {a b} hab ↦ ?_ }, hf_inj⟩⟩
  rw [cycleGraph_adj_iff_of_two_le (by omega : 2 ≤ 2 * k)] at hab
  have hpar : a.1 % 2 ≠ b.1 % 2 := by
    rcases hab with h | h
    · have ha : a = b + 1 := (eq_add_of_sub_eq h).trans (add_comm 1 b)
      rw [ha, fin_even_add_one_parity (by omega) ⟨k, rfl⟩ b]; omega
    · have hb : b = a + 1 := (eq_add_of_sub_eq h).trans (add_comm 1 a)
      rw [hb, fin_even_add_one_parity (by omega) ⟨k, rfl⟩ a]; omega
  rcases Nat.mod_two_eq_zero_or_one a.1 with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b.1 with hb | hb
  · exact False.elim (hpar (ha.trans hb.symm))
  · rw [hf_even a ha, hf_odd b (by omega), completeBipartiteGraph_adj]; simp
  · rw [hf_odd a (by omega), hf_even b hb, completeBipartiteGraph_adj]; simp
  · exact False.elim (hpar (ha.trans hb.symm))

/-- **Section 4 quantitative $C_{4k}$-free upper bound on $W_{2k}(F)$ (`2 ≤ k`)**: any
$C_{4k}$-free spanning subgraph `H ≤ wengerGraph F (2 * k)` has at most
`(1 + √(2 * k)) * q ^ (2 * k + 1 - 1 / (2 * k))` edges. -/
theorem wengerGraph_two_mul_c_four_mul_free_bound {k : ℕ} (hk : 2 ≤ k)
    (F : Type*) [Field F] [Fintype F]
    {H : SimpleGraph ((Fin (2 * k) → F) ⊕ ↥(wengerLines F (2 * k)))} [DecidableRel H.Adj]
    (hH : H ≤ wengerGraph F (2 * k)) (hfree : (SimpleGraph.cycleGraph (4 * k)).Free H) :
    (#H.edgeFinset : ℝ) ≤
      (1 + Real.sqrt (2 * (k : ℝ))) *
        (Fintype.card F : ℝ) ^ (((2 * k : ℕ) : ℝ) + 1 - 1 / (2 * (k : ℝ))) := by
  classical
  let eK : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  let K : Fin (Fintype.card F) → Set (AffineSubspace F (Fin (2 * k) → F)) :=
    fun i ↦ wengerParallelClass F (2 * k) (eK i)
  have hinjK : Function.Injective K :=
    (wengerParallelClass_injective (by omega : 2 ≤ 2 * k)).comp eK.injective
  have hK : ∀ i, IsParallelLineClass (K i) :=
    fun i ↦ isParallelLineClass_wengerParallelClass (by omega : 1 ≤ 2 * k) (eK i)
  have hlines_eq : wengerLines F (2 * k) = ⋃ i : Fin (Fintype.card F), K i := by
    ext L
    simp only [wengerLines_def, Set.mem_iUnion, K]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨eK.symm a, by simpa using ha⟩, fun ⟨i, hi⟩ ↦ ⟨eK i, hi⟩⟩
  let eSet : ↥(⋃ i : Fin (Fintype.card F), K i) ≃ ↥(wengerLines F (2 * k)) :=
    { toFun := fun ⟨L, hL⟩ ↦ ⟨L, hlines_eq.symm ▸ hL⟩
      invFun := fun ⟨L, hL⟩ ↦ ⟨L, hlines_eq ▸ hL⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eInc : ((Fin (2 * k) → F) ⊕ ↥(⋃ i : Fin (Fintype.card F), K i)) ≃
      (Fin (2 * k) → F) ⊕ ↥(wengerLines F (2 * k)) :=
    (Equiv.refl _).sumCongr eSet
  let H' : SimpleGraph ((Fin (2 * k) → F) ⊕ ↥(⋃ i : Fin (Fintype.card F), K i)) := H.comap eInc
  let ψ : H' ≃g H := { toEquiv := eInc, map_rel_iff' := Iff.rfl }
  have hH' : H' ≤ pointLineIncidenceGraph F (⋃ i : Fin (Fintype.card F), K i) := by
    intro u v huv
    have hW := hH huv
    rw [wengerGraph_def] at hW
    rcases u with x | ℓ <;> rcases v with y | ℓ' <;> exact hW
  have hcont_sub :
      (completeBipartiteGraph (Fin k) (Fin k)).oneSubdivision ⊑ H' → False := by
    intro hcont
    have h4k_sub : SimpleGraph.cycleGraph (4 * k) ⊑
        (completeBipartiteGraph (Fin k) (Fin k)).oneSubdivision :=
      (Iso.isContained (cycleGraph_two_mul_oneSubdivisionIso k hk).symm).trans
        (oneSubdivision_isContained_of_isContained
          (cycleGraph_two_mul_isContained_completeBipartiteGraph (by omega)))
    have h4k_H : SimpleGraph.cycleGraph (4 * k) ⊑ H :=
      (h4k_sub.trans hcont).trans (Iso.isContained ψ)
    exact hfree h4k_H
  have hbound := card_edgeFinset_le_of_free_oneSubdivision_completeBipartiteGraph
    (by omega : 2 ≤ 2 * k) (by omega : 1 ≤ k) (by omega : 1 ≤ k) hinjK hK hH' hcont_sub
  rw [← card_edgeFinset_eq_of_iso ψ]
  simpa only [show ((k : ℝ) + (k : ℝ)) = 2 * (k : ℝ) by ring] using hbound

/-- **Section 4 positive-density $C_{4k}$-forcing threshold in $W_{2k}(F)$ (`2 ≤ k`)**: for every
`δ > 0`, there is `q₀` such that for every finite field `F : Type u` of size `q ≥ q₀`, every
spanning subgraph `H ≤ wengerGraph F (2 * k)` with at least `δ * q ^ (2 * k + 1)` edges contains
$C_{4k}$. -/
theorem wengerGraph_two_mul_c_four_mul_threshold.{u} {k : ℕ} (hk : 2 ≤ k) :
    ∀ δ : ℝ, 0 < δ → ∃ q₀ : ℕ,
      ∀ (F : Type u) [Field F] [Fintype F], q₀ ≤ Fintype.card F →
        ∀ (H : SimpleGraph ((Fin (2 * k) → F) ⊕ ↥(wengerLines F (2 * k))))
          [DecidableRel H.Adj],
          H ≤ wengerGraph F (2 * k) →
          δ * (Fintype.card F : ℝ) ^ (2 * k + 1) ≤ (#H.edgeFinset : ℝ) →
          SimpleGraph.cycleGraph (4 * k) ⊑ H := by
  intro δ hδ
  let C : ℝ := 1 + Real.sqrt (2 * (k : ℝ))
  obtain ⟨N, hN⟩ := exists_nat_gt ((C / δ) ^ (2 * k))
  refine ⟨max 1 N, fun F _ _ hq H _ hH hdense ↦ ?_⟩
  by_contra hnot
  have hfree : (SimpleGraph.cycleGraph (4 * k)).Free H := hnot
  have hbound := wengerGraph_two_mul_c_four_mul_free_bound hk F hH hfree
  have hq1 : 1 ≤ Fintype.card F := (le_max_left 1 N).trans hq
  have hN_le : N ≤ Fintype.card F := (le_max_right 1 N).trans hq
  exact rpow_sub_threshold_contradiction (by omega : 1 ≤ k) hδ hq1
    (hN.trans_le (Nat.cast_le.mpr hN_le)) (hdense.trans hbound)

/-- **`Subgraph` version of `wengerGraph_two_mul_c_four_mul_threshold.{u}`**. -/
theorem wengerGraph_two_mul_c_four_mul_threshold_subgraph.{u} {k : ℕ} (hk : 2 ≤ k) :
    ∀ δ : ℝ, 0 < δ → ∃ q₀ : ℕ,
      ∀ (F : Type u) [Field F] [Fintype F], q₀ ≤ Fintype.card F →
        ∀ (S : (wengerGraph F (2 * k)).Subgraph),
          δ * (Fintype.card F : ℝ) ^ (2 * k + 1) ≤ (S.edgeSet.ncard : ℝ) →
          SimpleGraph.cycleGraph (4 * k) ⊑ S.coe := by
  intro δ hδ
  obtain ⟨q₀, hq₀⟩ := wengerGraph_two_mul_c_four_mul_threshold.{u} hk δ hδ
  refine ⟨q₀, fun F _ _ hq S hdense ↦ ?_⟩
  classical
  have hdense' : δ * (Fintype.card F : ℝ) ^ (2 * k + 1) ≤ (#S.spanningCoe.edgeFinset : ℝ) := by
    rwa [card_edgeFinset_spanningCoe_eq_ncard_edgeSet S]
  exact (cycleGraph_isContained_subgraph_coe_iff S (by omega : 3 ≤ 4 * k)).mpr
    (hq₀ F hq S.spanningCoe S.spanningCoe_le hdense')

end SectionFourGeneralization

/-! ### 6. Section 4 Subdivision Sharpness and Erratum Counterexample -/

section SubdivisionSharpness

/-- General **edge subdivision** of a simple graph `B : SimpleGraph W` subdividing each edge
`e : {e : Sym2 W // e ∈ B.edgeSet}` (oriented via `e.1.out`) by inserting `m e` internal path
vertices `Fin (m e)` (retaining direct adjacency when `m e = 0`). -/
def edgeSubdivision {W : Type*} (B : SimpleGraph W)
    (m : {e : Sym2 W // e ∈ B.edgeSet} → ℕ) :
    SimpleGraph (W ⊕ (Σ e : {e : Sym2 W // e ∈ B.edgeSet}, Fin (m e))) where
  Adj
    | .inl u, .inl v => ∃ h : B.Adj u v, m ⟨s(u, v), h⟩ = 0
    | .inl w, .inr ⟨e, j⟩ => (w = e.1.out.1 ∧ j.1 = 0) ∨ (w = e.1.out.2 ∧ j.1 + 1 = m e)
    | .inr ⟨e, j⟩, .inl w => (w = e.1.out.1 ∧ j.1 = 0) ∨ (w = e.1.out.2 ∧ j.1 + 1 = m e)
    | .inr ⟨e₁, j₁⟩, .inr ⟨e₂, j₂⟩ =>
        e₁ = e₂ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1)
  symm := ⟨fun x y h ↦ by
    rcases x with u | ⟨e₁, j₁⟩ <;> rcases y with v | ⟨e₂, j₂⟩
    · rcases h with ⟨huv, hm⟩
      refine ⟨huv.symm, ?_⟩
      rwa [show (⟨s(v, u), huv.symm⟩ : {e : Sym2 W // e ∈ B.edgeSet}) = ⟨s(u, v), huv⟩ from
        Subtype.ext Sym2.eq_swap]
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with u | ⟨e, j⟩
    · exact B.loopless.irrefl u h.1
    · omega⟩

/-- Definitional expansion of `edgeSubdivision`. -/
theorem edgeSubdivision_def {W : Type*} (B : SimpleGraph W)
    (m : {e : Sym2 W // e ∈ B.edgeSet} → ℕ)
    (x y : W ⊕ (Σ e : {e : Sym2 W // e ∈ B.edgeSet}, Fin (m e))) :
    (edgeSubdivision B m).Adj x y ↔
      match x, y with
      | .inl u, .inl v => ∃ h : B.Adj u v, m ⟨s(u, v), h⟩ = 0
      | .inl w, .inr ⟨e, j⟩ => (w = e.1.out.1 ∧ j.1 = 0) ∨ (w = e.1.out.2 ∧ j.1 + 1 = m e)
      | .inr ⟨e, j⟩, .inl w => (w = e.1.out.1 ∧ j.1 = 0) ∨ (w = e.1.out.2 ∧ j.1 + 1 = m e)
      | .inr ⟨e₁, j₁⟩, .inr ⟨e₂, j₂⟩ =>
          e₁ = e₂ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1) := by
  cases x <;> cases y <;> rfl

/-- Adjacency in `edgeSubdivision B m` between two original vertices. -/
@[simp, grind =]
theorem edgeSubdivision_adj_inl_inl {W : Type*} {B : SimpleGraph W}
    {m : {e : Sym2 W // e ∈ B.edgeSet} → ℕ} {u v : W} :
    (edgeSubdivision B m).Adj (.inl u) (.inl v) ↔ ∃ h : B.Adj u v, m ⟨s(u, v), h⟩ = 0 :=
  Iff.rfl

/-- Adjacency in `edgeSubdivision B m` between an original vertex and a subdivision vertex. -/
@[simp, grind =]
theorem edgeSubdivision_adj_inl_inr {W : Type*} {B : SimpleGraph W}
    {m : {e : Sym2 W // e ∈ B.edgeSet} → ℕ} {w : W}
    {e : {e : Sym2 W // e ∈ B.edgeSet}} {j : Fin (m e)} :
    (edgeSubdivision B m).Adj (.inl w) (.inr ⟨e, j⟩) ↔
      (w = e.1.out.1 ∧ j.1 = 0) ∨ (w = e.1.out.2 ∧ j.1 + 1 = m e) :=
  Iff.rfl

/-- Adjacency in `edgeSubdivision B m` between a subdivision vertex and an original vertex. -/
@[simp, grind =]
theorem edgeSubdivision_adj_inr_inl {W : Type*} {B : SimpleGraph W}
    {m : {e : Sym2 W // e ∈ B.edgeSet} → ℕ} {e : {e : Sym2 W // e ∈ B.edgeSet}}
    {j : Fin (m e)} {w : W} :
    (edgeSubdivision B m).Adj (.inr ⟨e, j⟩) (.inl w) ↔
      (w = e.1.out.1 ∧ j.1 = 0) ∨ (w = e.1.out.2 ∧ j.1 + 1 = m e) :=
  Iff.rfl

/-- Adjacency in `edgeSubdivision B m` between two subdivision vertices. -/
@[simp, grind =]
theorem edgeSubdivision_adj_inr_inr {W : Type*} {B : SimpleGraph W}
    {m : {e : Sym2 W // e ∈ B.edgeSet} → ℕ}
    {e₁ e₂ : {e : Sym2 W // e ∈ B.edgeSet}} {j₁ : Fin (m e₁)} {j₂ : Fin (m e₂)} :
    (edgeSubdivision B m).Adj (.inr ⟨e₁, j₁⟩) (.inr ⟨e₂, j₂⟩) ↔
      e₁ = e₂ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1) :=
  Iff.rfl

/-- Subdividing every edge once via `edgeSubdivision B (fun _ ↦ 1)` is canonically isomorphic to
`B.oneSubdivision`. -/
def edgeSubdivision_ones_iso_oneSubdivision {W : Type*} (B : SimpleGraph W) :
    edgeSubdivision B (fun _ ↦ 1) ≃g B.oneSubdivision where
  toFun
    | .inl w => .inl w
    | .inr ⟨e, _⟩ => .inr e
  invFun
    | .inl w => .inl w
    | .inr e => .inr ⟨e, 0⟩
  left_inv
    | .inl _ => rfl
    | .inr ⟨_, j⟩ => by rw [Subsingleton.elim j 0]
  right_inv
    | .inl _ => rfl
    | .inr _ => rfl
  map_rel_iff' {x y} := by
    rcases x with u | ⟨e, j⟩ <;> rcases y with v | ⟨e', j'⟩
    · simp
    · rw [Subsingleton.elim j' 0]
      simp only [Equiv.coe_fn_mk, oneSubdivision_adj_inl_inr, edgeSubdivision_adj_inl_inr]
      conv_lhs => rw [← Sym2.mk_fst_out_snd_out e'.1, Sym2.mem_iff]
      simp
    · rw [Subsingleton.elim j 0]
      simp only [Equiv.coe_fn_mk, oneSubdivision_adj_inr_inl, edgeSubdivision_adj_inr_inl]
      conv_lhs => rw [← Sym2.mk_fst_out_snd_out e.1, Sym2.mem_iff]
      simp
    · rw [Subsingleton.elim j 0, Subsingleton.elim j' 0]; simp

private lemma cycleFourEdgeSet_cases (e : Sym2 (Fin 4))
    (he : e ∈ (SimpleGraph.cycleGraph 4).edgeSet) :
    e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3) ∨ e = s(3, 0) := by
  induction e using Sym2.ind with | _ a b =>
  fin_cases a <;> fin_cases b <;>
    first
    | exact False.elim (by revert he; decide)
    | (left; rfl)
    | (right; left; rfl)
    | (right; right; left; rfl)
    | (right; right; right; rfl)
    | (left; exact Sym2.eq_swap)
    | (right; left; exact Sym2.eq_swap)
    | (right; right; left; exact Sym2.eq_swap)
    | (right; right; right; exact Sym2.eq_swap)

/-- Subdividing the four edges of $C_4$ with `(1, 1, 1, 3)` internal vertices yields a proper
edge subdivision (`∀ e, 1 ≤ m e`) isomorphic to the bipartite cycle $C_{10}$. -/
theorem exists_proper_edgeSubdivision_cycleGraph_four_iso_cycleGraph_ten :
    (SimpleGraph.cycleGraph 4).IsBipartite ∧
      (SimpleGraph.cycleGraph 10).IsBipartite ∧
      ∃ m : {e : Sym2 (Fin 4) // e ∈ (SimpleGraph.cycleGraph 4).edgeSet} → ℕ,
        (∀ e, 1 ≤ m e) ∧
        Nonempty (edgeSubdivision (SimpleGraph.cycleGraph 4) m ≃g SimpleGraph.cycleGraph 10) := by
  refine ⟨isBipartite_cycleGraph_two_mul 2, isBipartite_cycleGraph_two_mul 5, ?_⟩
  let m : {e : Sym2 (Fin 4) // e ∈ (SimpleGraph.cycleGraph 4).edgeSet} → ℕ :=
    fun e ↦ if e.1 = s(3, 0) then 3 else 1
  have hm_ge1 : ∀ e, 1 ≤ m e := fun e ↦ by dsimp [m]; split_ifs <;> omega
  let e01 : {e : Sym2 (Fin 4) // e ∈ (SimpleGraph.cycleGraph 4).edgeSet} := ⟨s(0, 1), by decide⟩
  let e12 : {e : Sym2 (Fin 4) // e ∈ (SimpleGraph.cycleGraph 4).edgeSet} := ⟨s(1, 2), by decide⟩
  let e23 : {e : Sym2 (Fin 4) // e ∈ (SimpleGraph.cycleGraph 4).edgeSet} := ⟨s(2, 3), by decide⟩
  let e30 : {e : Sym2 (Fin 4) // e ∈ (SimpleGraph.cycleGraph 4).edgeSet} := ⟨s(3, 0), by decide⟩
  have hsub_cases : ∀ e : {e : Sym2 (Fin 4) // e ∈ (SimpleGraph.cycleGraph 4).edgeSet},
      e = e01 ∨ e = e12 ∨ e = e23 ∨ e = e30 := fun e ↦ by
    rcases cycleFourEdgeSet_cases e.1 e.2 with h | h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
  have hm01 : m e01 = 1 := by decide
  have hm12 : m e12 = 1 := by decide
  have hm23 : m e23 = 1 := by decide
  have hm30 : m e30 = 3 := by decide
  let to10 :
      Fin 4 ⊕ (Σ e : {e : Sym2 (Fin 4) // e ∈ (SimpleGraph.cycleGraph 4).edgeSet}, Fin (m e)) →
        Fin 10
    | .inl i => ⟨2 * i.1, by omega⟩
    | .inr ⟨e, ⟨jv, _⟩⟩ =>
      if e.1 = s(0, 1) then 1
      else if e.1 = s(1, 2) then 3
      else if e.1 = s(2, 3) then 5
      else if e.1.out.1 = 3 then ⟨min 9 (7 + jv), by omega⟩
      else ⟨9 - jv, by omega⟩
  let from10 :
      Fin 10 →
        Fin 4 ⊕ (Σ e : {e : Sym2 (Fin 4) // e ∈ (SimpleGraph.cycleGraph 4).edgeSet}, Fin (m e))
    | 0 => .inl 0
    | 1 => .inr ⟨e01, ⟨0, by rw [hm01]; omega⟩⟩
    | 2 => .inl 1
    | 3 => .inr ⟨e12, ⟨0, by rw [hm12]; omega⟩⟩
    | 4 => .inl 2
    | 5 => .inr ⟨e23, ⟨0, by rw [hm23]; omega⟩⟩
    | 6 => .inl 3
    | 7 => .inr ⟨e30, if e30.1.out.1 = 3 then ⟨0, by rw [hm30]; omega⟩
        else ⟨2, by rw [hm30]; omega⟩⟩
    | 8 => .inr ⟨e30, ⟨1, by rw [hm30]; omega⟩⟩
    | 9 => .inr ⟨e30, if e30.1.out.1 = 3 then ⟨2, by rw [hm30]; omega⟩
        else ⟨0, by rw [hm30]; omega⟩⟩
  have hout30 : e30.1.out = (3, 0) ∨ e30.1.out = (0, 3) := by
    rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out e30.1) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h1 h2)
  have hto_inl : ∀ i : Fin 4, to10 (.inl i) = ⟨2 * i.1, by omega⟩ := fun _ ↦ rfl
  have hto01 : ∀ j : Fin (m e01), to10 (.inr ⟨e01, j⟩) = ⟨1, by omega⟩ := fun ⟨jv, hjv⟩ ↦ by
    obtain rfl : jv = 0 := by rw [hm01] at hjv; omega
    rfl
  have hto12 : ∀ j : Fin (m e12), to10 (.inr ⟨e12, j⟩) = ⟨3, by omega⟩ := fun ⟨jv, hjv⟩ ↦ by
    obtain rfl : jv = 0 := by rw [hm12] at hjv; omega
    dsimp [to10]; rw [ite_eq_right_iff.mpr (by decide), ite_eq_left_iff.mpr (by decide)]
  have hto23 : ∀ j : Fin (m e23), to10 (.inr ⟨e23, j⟩) = ⟨5, by omega⟩ := fun ⟨jv, hjv⟩ ↦ by
    obtain rfl : jv = 0 := by rw [hm23] at hjv; omega
    dsimp [to10]
    rw [ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide),
      ite_eq_left_iff.mpr (by decide)]
  have hto30_pos : ∀ j : Fin (m e30), e30.1.out = (3, 0) →
      to10 (.inr ⟨e30, j⟩) = ⟨min 9 (7 + j.1), by omega⟩ := fun ⟨jv, _⟩ h30 ↦ by
    dsimp [to10]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_left_iff.mpr (fun h ↦ by simp [h30] at h)]
  have hto30_neg : ∀ j : Fin (m e30), e30.1.out = (0, 3) →
      to10 (.inr ⟨e30, j⟩) = ⟨9 - j.1, by omega⟩ := fun ⟨jv, _⟩ h30 ↦ by
    dsimp [to10]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      ite_eq_right_iff.mpr (fun h ↦ by simp [h30] at h)]
  have hleft : Function.LeftInverse from10 to10 := fun x ↦ by
    rcases x with i | ⟨e, ⟨jv, hjv⟩⟩
    · fin_cases i <;> rfl
    · rcases hsub_cases e with rfl | rfl | rfl | rfl
      · obtain rfl : jv = 0 := by rw [hm01] at hjv; omega
        rfl
      · obtain rfl : jv = 0 := by rw [hm12] at hjv; omega
        rw [hto12 ⟨0, hjv⟩]
      · obtain rfl : jv = 0 := by rw [hm23] at hjv; omega
        rw [hto23 ⟨0, hjv⟩]
      · have hj3 : jv < 3 := by rw [hm30] at hjv; exact hjv
        rcases hout30 with h30 | h30
        · rw [hto30_pos ⟨jv, hjv⟩ h30]
          rcases jv with _ | _ | _ | _ <;> first | omega | simp [from10, h30]
        · rw [hto30_neg ⟨jv, hjv⟩ h30]
          rcases jv with _ | _ | _ | _ <;> first | omega | simp [from10, h30]
  have hright : Function.RightInverse from10 to10 := fun y ↦ by
    fin_cases y <;> try rfl
    · rcases hout30 with h30 | h30 <;> dsimp [from10]
      · rw [ite_eq_left_iff.mpr (fun h ↦ by simp [h30] at h)]
        refine (hto30_pos ⟨0, by rw [hm30]; omega⟩ h30).trans (Fin.ext ?_); dsimp; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ by simp [h30] at h)]
        refine (hto30_neg ⟨2, by rw [hm30]; omega⟩ h30).trans (Fin.ext ?_); dsimp
    · rcases hout30 with h30 | h30 <;> dsimp [from10]
      · refine (hto30_pos ⟨1, by rw [hm30]; omega⟩ h30).trans (Fin.ext ?_); dsimp; omega
      · refine (hto30_neg ⟨1, by rw [hm30]; omega⟩ h30).trans (Fin.ext ?_); dsimp
    · rcases hout30 with h30 | h30 <;> dsimp [from10]
      · rw [ite_eq_left_iff.mpr (fun h ↦ by simp [h30] at h)]
        refine (hto30_pos ⟨2, by rw [hm30]; omega⟩ h30).trans (Fin.ext ?_); dsimp; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ by simp [h30] at h)]
        refine (hto30_neg ⟨0, by rw [hm30]; omega⟩ h30).trans (Fin.ext ?_); dsimp
  let equiv : Fin 4 ⊕ (Σ e : {e : Sym2 (Fin 4) // e ∈ (SimpleGraph.cycleGraph 4).edgeSet},
      Fin (m e)) ≃ Fin 10 := ⟨to10, from10, hleft, hright⟩
  have hadj_inl_inr1 : ∀ (i : Fin 4)
      (e : {e : Sym2 (Fin 4) // e ∈ (SimpleGraph.cycleGraph 4).edgeSet}) (hm1 : m e = 1)
      (jv : ℕ) (hjv : jv < m e),
      (edgeSubdivision (SimpleGraph.cycleGraph 4) m).Adj (.inl i) (.inr ⟨e, ⟨jv, hjv⟩⟩) ↔
        i ∈ e.1 := fun i e hm1 jv hjv ↦ by
    obtain rfl : jv = 0 := by rw [hm1] at hjv; omega
    change (i = e.1.out.1 ∧ (0 : ℕ) = 0) ∨ (i = e.1.out.2 ∧ 0 + 1 = m e) ↔ i ∈ e.1
    rw [hm1]
    conv_rhs => rw [← Sym2.mk_fst_out_snd_out e.1, Sym2.mem_iff]
    simp
  have hstep : ∀ y : Fin 10,
      (edgeSubdivision (SimpleGraph.cycleGraph 4) m).Adj (from10 y) (from10 (y + 1)) := fun y ↦ by
    fin_cases y
    · exact (hadj_inl_inr1 0 e01 hm01 0 _).mpr (by decide)
    · rw [adj_comm (edgeSubdivision _ _)]; exact (hadj_inl_inr1 1 e01 hm01 0 _).mpr (by decide)
    · exact (hadj_inl_inr1 1 e12 hm12 0 _).mpr (by decide)
    · rw [adj_comm (edgeSubdivision _ _)]; exact (hadj_inl_inr1 2 e12 hm12 0 _).mpr (by decide)
    · exact (hadj_inl_inr1 2 e23 hm23 0 _).mpr (by decide)
    · rw [adj_comm (edgeSubdivision _ _)]; exact (hadj_inl_inr1 3 e23 hm23 0 _).mpr (by decide)
    · rcases hout30 with h30 | h30 <;> simp [from10, h30, hm30]
    · rcases hout30 with h30 | h30 <;> simp [from10, h30]
    · rcases hout30 with h30 | h30 <;> simp [from10, h30]
    · rcases hout30 with h30 | h30 <;>
        (rw [adj_comm (edgeSubdivision _ _)]; simp [from10, h30, hm30])
  have hmap_from : ∀ y₁ y₂ : Fin 10, (SimpleGraph.cycleGraph 10).Adj y₁ y₂ →
      (edgeSubdivision (SimpleGraph.cycleGraph 4) m).Adj (from10 y₁) (from10 y₂) := by
    intro y₁ y₂ hadj
    rw [SimpleGraph.cycleGraph_adj] at hadj
    rcases hadj with h | h
    · rw [(eq_add_of_sub_eq h).trans (add_comm 1 y₂)]; exact (hstep y₂).symm
    · rw [(eq_add_of_sub_eq h).trans (add_comm 1 y₁)]; exact hstep y₁
  have hadj10 : ∀ {a b : ℕ} (ha : a < 10) (hb : b < 10),
      ((a + 1) % 10 = b ∨ (b + 1) % 10 = a) →
      (SimpleGraph.cycleGraph 10).Adj ⟨a, ha⟩ ⟨b, hb⟩ := fun {a b} ha hb h ↦ by
    rw [SimpleGraph.cycleGraph_adj]
    rcases h with h | h
    · right
      rw [show (⟨b, hb⟩ : Fin 10) = ⟨a, ha⟩ + 1 from Fin.ext (by rw [Fin.val_add]; exact h.symm),
        add_sub_cancel_left]
    · left
      rw [show (⟨a, ha⟩ : Fin 10) = ⟨b, hb⟩ + 1 from Fin.ext (by rw [Fin.val_add]; exact h.symm),
        add_sub_cancel_left]
  have h_inl_inr : ∀ (w : Fin 4)
      (e : {e : Sym2 (Fin 4) // e ∈ (SimpleGraph.cycleGraph 4).edgeSet})
      (jv : ℕ) (hjv : jv < m e),
      (edgeSubdivision (SimpleGraph.cycleGraph 4) m).Adj (.inl w) (.inr ⟨e, ⟨jv, hjv⟩⟩) →
      (SimpleGraph.cycleGraph 10).Adj (to10 (.inl w)) (to10 (.inr ⟨e, ⟨jv, hjv⟩⟩)) := by
    intro w e jv hjv hadj
    rcases hsub_cases e with rfl | rfl | rfl | rfl
    · rw [hadj_inl_inr1 w e01 hm01 jv hjv] at hadj; rw [hto_inl, hto01 ⟨jv, hjv⟩]
      rcases Sym2.mem_iff.mp hadj with rfl | rfl <;> exact hadj10 (by omega) (by omega) (by omega)
    · rw [hadj_inl_inr1 w e12 hm12 jv hjv] at hadj; rw [hto_inl, hto12 ⟨jv, hjv⟩]
      rcases Sym2.mem_iff.mp hadj with rfl | rfl <;> exact hadj10 (by omega) (by omega) (by omega)
    · rw [hadj_inl_inr1 w e23 hm23 jv hjv] at hadj; rw [hto_inl, hto23 ⟨jv, hjv⟩]
      rcases Sym2.mem_iff.mp hadj with rfl | rfl <;> exact hadj10 (by omega) (by omega) (by omega)
    · have hj3 : jv < 3 := by rw [hm30] at hjv; exact hjv
      change (w = e30.1.out.1 ∧ jv = 0) ∨ (w = e30.1.out.2 ∧ jv + 1 = m e30) at hadj
      rw [hm30] at hadj
      rcases hout30 with h30 | h30
      · rw [h30] at hadj; rw [hto_inl, hto30_pos ⟨jv, hjv⟩ h30]; dsimp at hadj ⊢
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ <;> exact hadj10 (by omega) (by omega) (by omega)
      · rw [h30] at hadj; rw [hto_inl, hto30_neg ⟨jv, hjv⟩ h30]; dsimp at hadj ⊢
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ <;> exact hadj10 (by omega) (by omega) (by omega)
  have hmap_to : ∀ a b, (edgeSubdivision (SimpleGraph.cycleGraph 4) m).Adj a b →
      (SimpleGraph.cycleGraph 10).Adj (to10 a) (to10 b) := fun a b hadj ↦ by
    rcases a with u | ⟨e₁, ⟨j₁, hj₁⟩⟩ <;> rcases b with v | ⟨e₂, ⟨j₂, hj₂⟩⟩
    · rw [edgeSubdivision_adj_inl_inl] at hadj
      have := hm_ge1 ⟨s(u, v), hadj.1⟩; omega
    · exact h_inl_inr u e₂ j₂ hj₂ hadj
    · exact (h_inl_inr v e₁ j₁ hj₁ hadj.symm).symm
    · rw [edgeSubdivision_adj_inr_inr] at hadj
      rcases hadj with ⟨rfl, hnr⟩
      change j₁ + 1 = j₂ ∨ j₂ + 1 = j₁ at hnr
      rcases hsub_cases e₁ with rfl | rfl | rfl | rfl
      · rw [hm01] at hj₁ hj₂; omega
      · rw [hm12] at hj₁ hj₂; omega
      · rw [hm23] at hj₁ hj₂; omega
      · have hj1 : j₁ < 3 := by rw [hm30] at hj₁; exact hj₁
        have hj2 : j₂ < 3 := by rw [hm30] at hj₂; exact hj₂
        rcases hout30 with h30 | h30
        · rw [hto30_pos ⟨j₁, hj₁⟩ h30, hto30_pos ⟨j₂, hj₂⟩ h30]
          exact hadj10 (by omega) (by omega) (by dsimp; omega)
        · rw [hto30_neg ⟨j₁, hj₁⟩ h30, hto30_neg ⟨j₂, hj₂⟩ h30]
          exact hadj10 (by omega) (by omega) (by dsimp; omega)
  exact ⟨m, hm_ge1, ⟨{
    toEquiv := equiv
    map_rel_iff' := fun {a b} ↦
      ⟨fun hadj ↦ by simpa [equiv, hleft a, hleft b] using hmap_from (to10 a) (to10 b) hadj,
        hmap_to a b⟩ }⟩⟩

/-- **Sharpness / erratum counterexample (`cycles.tex:448-452`)**: for every finite field `F` of
size `q` (dimension `k = 5 ≥ 2`), `W_5(F)` is $C_{10}$-free, so
`relativeExtremalNumber (wengerGraph F 5) (cycleGraph 10) = #(wengerGraph F 5).edgeFinset = q ^ 6`.
Thus `ex(G_ℒ(q), H) = o(|E(G_ℒ(q))|)` fails when `H = C_{10}` is a non-`1`-subdivision of a
bipartite graph (`C_4`). -/
theorem wengerGraph_fin_five_subdivision_sharpness (F : Type*) [Field F] [Fintype F]
    [DecidableRel (wengerGraph F 5).Adj] :
    relativeExtremalNumber (wengerGraph F 5) (SimpleGraph.cycleGraph 10) =
        #(wengerGraph F 5).edgeFinset ∧
      #(wengerGraph F 5).edgeFinset = (Fintype.card F) ^ 6 := by
  have hne_bot : SimpleGraph.cycleGraph 10 ≠ ⊥ := fun hbot ↦ by
    have hadj : (SimpleGraph.cycleGraph 10).Adj 0 1 := by decide
    rw [hbot] at hadj; exact hadj
  exact ⟨(relativeExtremalNumber_eq_card_edgeFinset_iff (wengerGraph F 5) hne_bot).mpr
      (free_cycleGraph_ten_wengerGraph_five F),
    card_edgeFinset_wengerGraph_fin_five F⟩

end SubdivisionSharpness

end Papers.arxiv_2603_24515
