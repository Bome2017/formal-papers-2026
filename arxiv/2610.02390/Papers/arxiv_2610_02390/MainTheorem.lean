module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Gutin, Yiming Hao, "Note on
   near-spanning balanced antidirected trees missing from regular tournaments",
   arXiv:2610.02390, https://arxiv.org/abs/2610.02390. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Parameterized
public import PaperLib.Combinatorics.Digraph.Connectivity
public import Papers.arxiv_2610_02390.ExistentialClosure
public import Papers.arxiv_2610_02390.SevenVertexObstruction

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Near-Spanning Balanced Antidirected Caterpillars Missing from Regular Tournaments

This module formalizes under standard Lean axioms the parameterized balanced antidirected
caterpillar construction, the main near-spanning non-embedding theorem in regular vertex-transitive
tournaments, the refutations of the uniform sublinear-degree semidegree and pseudo-semidegree
assertions together with their linear-arc-density and target-arc-sublinear refinements, and concrete
intended-domain joint non-vacuity witnesses from Gutin and Hao (`arXiv:2610.02390`):

1. **Parameterized balanced antidirected caterpillars (`spineHalfLen`, `spineLeafCount`,
   `isCaterpillarSource`, `antidirectedCaterpillar`)**: the spine half-length sequence
   $r_n = \lfloor (s_n - 1) / 2 \rfloor = \frac{1}{2} \log_2 n - O(\log \log n)$, balanced leaf
   distribution along a $2r$-vertex antidirected spine, orientation of
   `SimpleGraph.caterpillarGraph (spineLeafCount r m)`, vertex/arc/source/sink counts, balanced
   antidirected caterpillar certification, maximum-degree bounds
   $\Delta \le 2 + \lceil (m - r) / r \rceil = 1 + \lceil m / r \rceil$, and leaf-obstruction core
   properties on `Set.range Sum.inl`.
2. **Explicit target sequence and main theorem (`degreeErrorSeq`, `targetCaterpillar`,
   `targetCaterpillar_main_theorem`,
   `exists_nearSpanning_caterpillar_missing_from_regular_tournament`)**: canonical target sequence
   $T_n$ on `Fin (n - 1)` determined as a function of $n$ alone, satisfying
   $\Delta(T_n) \le (1 + o(1)) n / \log_2 n$, $\Delta(T_n) / n \to 0$, and $T_n \not\subseteq D_n$
   against a regular vertex-transitive tournament $D_n$ on `Fin n` with
   $\delta^0(D_n) = \bar\delta^0(D_n) = (n - 1) / 2 = |E(T_n)| / 2 + 1 / 2$ for all sufficiently
   large odd $n$.
3. **Refutations of uniform sublinear-degree assertions and refinements**: disproofs of
   `UniformSemidegreeAssertion`, `UniformPseudoSemidegreeAssertion`, their linear-arc-density
   strengthenings requiring $|E(T)| \ge \eta n$ ($\eta \in (0, 1)$), and their target-arc-sublinear
   strengthenings replacing $\Delta(T) \le h(n)$ by $\Delta(T) \le h(|E(T)|)$ with $h(k) = o(k)$.
4. **Intended-domain joint non-vacuity witnesses**: certification that `paley7` is
   $2$-existentially closed (`isExistentiallyClosed_paley7_two`), and a genuine non-star,
   non-double-star witness (`exists_nonStar_intended_domain_leaf_obstruction_witness`) with at least
   $4$ non-leaf spine vertices jointly satisfying every hypothesis of the leaf obstruction and main
   construction.

## Main declarations

- `Papers.arxiv_2610_02390.spineHalfLen`,
  `Papers.arxiv_2610_02390.tendsto_spineHalfLen_atTop`,
  `Papers.arxiv_2610_02390.spineHalfLen_sub_half_logb_isBigO`
- `Papers.arxiv_2610_02390.spineLeafCount`,
  `Papers.arxiv_2610_02390.isCaterpillarSource`,
  `Papers.arxiv_2610_02390.antidirectedCaterpillar`,
  `Papers.arxiv_2610_02390.isOrientationOf_antidirectedCaterpillar`,
  `Papers.arxiv_2610_02390.toSimpleGraphInclusive_antidirectedCaterpillar`,
  `Papers.arxiv_2610_02390.antidirectedCaterpillar_adj_inl_inl`,
  `Papers.arxiv_2610_02390.card_antidirectedCaterpillar_verts`,
  `Papers.arxiv_2610_02390.arcCount_antidirectedCaterpillar`,
  `Papers.arxiv_2610_02390.card_sourceFinset_antidirectedCaterpillar`,
  `Papers.arxiv_2610_02390.card_sinkFinset_antidirectedCaterpillar`,
  `Papers.arxiv_2610_02390.isBalancedAntidirectedTree_antidirectedCaterpillar`,
  `Papers.arxiv_2610_02390.isBalancedAntidirectedCaterpillar_antidirectedCaterpillar`,
  `Papers.arxiv_2610_02390.maxUnderlyingDegree_antidirectedCaterpillar_le`,
  `Papers.arxiv_2610_02390.real_maxUnderlyingDegree_antidirectedCaterpillar_le`,
  `Papers.arxiv_2610_02390.spine_leaf_obstruction_antidirectedCaterpillar`
- `Papers.arxiv_2610_02390.degreeErrorSeq`,
  `Papers.arxiv_2610_02390.targetCaterpillar`,
  `Papers.arxiv_2610_02390.tendsto_maxUnderlyingDegree_div_targetCaterpillar`,
  `Papers.arxiv_2610_02390.targetCaterpillar_main_theorem`,
  `Papers.arxiv_2610_02390.exists_nearSpanning_caterpillar_missing_from_regular_tournament`
- `Papers.arxiv_2610_02390.not_uniformSemidegreeAssertion`,
  `Papers.arxiv_2610_02390.not_uniformPseudoSemidegreeAssertion`,
  `Papers.arxiv_2610_02390.not_uniformSemidegreeAssertion_linear_arcs`,
  `Papers.arxiv_2610_02390.not_uniformPseudoSemidegreeAssertion_linear_arcs`,
  `Papers.arxiv_2610_02390.tendsto_maxUnderlyingDegree_div_arcCount_targetCaterpillar`,
  `Papers.arxiv_2610_02390.not_uniformSemidegreeAssertion_arc_sublinear`,
  `Papers.arxiv_2610_02390.not_uniformPseudoSemidegreeAssertion_arc_sublinear`
- `Papers.arxiv_2610_02390.isExistentiallyClosed_paley7_two`,
  `Papers.arxiv_2610_02390.exists_nonStar_intended_domain_leaf_obstruction_witness`

## Source correspondence

- `balanced_antidirected_REV3a.tex`:
  - `\label{thm:main}`, `\label{eq:main-semi}` (lines 106--119): near-spanning
    balanced antidirected caterpillars on $n - 1$ vertices with maximum degree at most
    $(1 + o(1)) n / \log_2 n$ missing from regular vertex-transitive tournaments on $n$ vertices
    (`targetCaterpillar`, `targetCaterpillar_main_theorem`,
    `exists_nearSpanning_caterpillar_missing_from_regular_tournament`).
  - `\label{sec:proof}`, `\label{eq:r-asymptotic}` (lines 322--334):
    parameter choices $m = (n - 1) / 2$ and $r = \lfloor (s_n - 1) / 2 \rfloor$ and asymptotic
    expansion $r = \frac{1}{2} \log_2 n - O(\log \log n)$ (`spineHalfLen`,
    `tendsto_spineHalfLen_atTop`, `spineHalfLen_sub_half_logb_isBigO`).
  - `\label{eq:spine}`, `\label{eq:tree-degree}` (lines 335--357):
    antidirected spine, balanced leaf attachment, order and arc counts, and ceiling degree bounds
    (`spineLeafCount`, `isCaterpillarSource`, `antidirectedCaterpillar`,
    `antidirectedCaterpillar_adj_inl_inl`, `card_antidirectedCaterpillar_verts`,
    `arcCount_antidirectedCaterpillar`, `isBalancedAntidirectedCaterpillar_antidirectedCaterpillar`,
    `maxUnderlyingDegree_antidirectedCaterpillar_le`,
    `real_maxUnderlyingDegree_antidirectedCaterpillar_le`).
  - `\label{eq:final-semi}` and lines 358--382: spine core $U$, non-containment $T_n \not\subseteq
    D_n$, semidegree identity, and refutations of the uniform sublinear-degree assertions and their
    linear-arc and arc-sublinear variants (`spine_leaf_obstruction_antidirectedCaterpillar`,
    `not_uniformSemidegreeAssertion`, `not_uniformPseudoSemidegreeAssertion`,
    `not_uniformSemidegreeAssertion_linear_arcs`,
    `not_uniformPseudoSemidegreeAssertion_linear_arcs`,
    `tendsto_maxUnderlyingDegree_div_arcCount_targetCaterpillar`,
    `not_uniformSemidegreeAssertion_arc_sublinear`,
    `not_uniformPseudoSemidegreeAssertion_arc_sublinear`).

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter Finset Function
open scoped Topology

namespace Papers.arxiv_2610_02390

/-! ### 1. Parameterized Balanced Antidirected Caterpillar -/

section ParameterizedAntidirectedCaterpillar

/-- The spine half-length parameter `r_n = (ecNatSeq ecConst n - 1) / 2` determining the `2 * r_n`
spine vertices of the target caterpillar. -/
noncomputable def spineHalfLen (n : ℕ) : ℕ :=
  (ecNatSeq ecConst n - 1) / 2

/-- Definitional unfolding of `spineHalfLen`. -/
theorem spineHalfLen_def (n : ℕ) :
    spineHalfLen n = (ecNatSeq ecConst n - 1) / 2 := rfl

/-- Whenever `1 ≤ ecNatSeq ecConst n`, the spine size plus one satisfies
`2 * spineHalfLen n + 1 ≤ ecNatSeq ecConst n`. -/
theorem two_mul_spineHalfLen_add_one_le {n : ℕ} (hs : 1 ≤ ecNatSeq ecConst n) :
    2 * spineHalfLen n + 1 ≤ ecNatSeq ecConst n := by
  rw [spineHalfLen_def]
  omega

/-- Whenever `1 ≤ spineHalfLen n`, the spine size plus one satisfies
`2 * spineHalfLen n + 1 ≤ ecNatSeq ecConst n`. -/
theorem two_mul_spineHalfLen_add_one_le_of_pos {n : ℕ} (hr : 1 ≤ spineHalfLen n) :
    2 * spineHalfLen n + 1 ≤ ecNatSeq ecConst n := by
  rw [spineHalfLen_def] at hr ⊢
  omega

/-- The spine half-length `spineHalfLen n` tends to infinity as `n → ∞`. -/
theorem tendsto_spineHalfLen_atTop : Filter.Tendsto spineHalfLen Filter.atTop Filter.atTop := by
  refine tendsto_atTop_atTop.mpr fun k ↦ ?_
  obtain ⟨N₀, hN₀⟩ := (tendsto_atTop_atTop.mp (tendsto_ecNatSeq_atTop ecConst)) (2 * k + 1)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hs := hN₀ n hn
  rw [spineHalfLen_def]
  omega

/-- Asymptotic expansion `(spineHalfLen n : ℝ) - (1 / 2) * log₂ n = O(log (log n))` as `n → ∞`. -/
theorem spineHalfLen_sub_half_logb_isBigO :
    (fun n : ℕ ↦ (spineHalfLen n : ℝ) - (1 / 2 : ℝ) * Real.logb 2 (n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) := by
  have h1 : (fun n : ℕ ↦ (spineHalfLen n : ℝ) - (1 / 2 : ℝ) * (ecNatSeq ecConst n : ℝ))
      =O[Filter.atTop] fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) := by
    have hexp1 : Real.exp 1 ≤ 3 := by
      linarith [Real.exp_le_two_add_div_two_sub (x := 1) (by norm_num) (by norm_num)]
    have hexp3 : Real.exp 3 < (30 : ℝ) := by
      calc Real.exp 3 = Real.exp (3 * 1) := by ring_nf
        _ = Real.exp 1 ^ 3 := Real.exp_nat_mul 1 3
        _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_nonneg 1) hexp1 3
        _ < 30 := by norm_num
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (30 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlogn_gt3 : 3 < Real.log (n : ℝ) :=
      (Real.lt_log_iff_exp_lt hn_pos).mpr (hexp3.trans_le (by exact_mod_cast hn))
    have hloglog_gt1 : 1 < Real.log (Real.log (n : ℝ)) := by
      rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]
      linarith
    have hnat_lo : ecNatSeq ecConst n ≤ 2 * spineHalfLen n + 2 := by
      rw [spineHalfLen_def]; omega
    have hnat_hi : 2 * spineHalfLen n ≤ ecNatSeq ecConst n := by
      rw [spineHalfLen_def]; omega
    have hreal_lo : (ecNatSeq ecConst n : ℝ) ≤ 2 * (spineHalfLen n : ℝ) + 2 := by
      exact_mod_cast hnat_lo
    have hreal_hi : 2 * (spineHalfLen n : ℝ) ≤ (ecNatSeq ecConst n : ℝ) := by
      exact_mod_cast hnat_hi
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hloglog_gt1), one_mul]
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans hloglog_gt1.le
  have h2 : (fun n : ℕ ↦
      (1 / 2 : ℝ) * ((ecNatSeq ecConst n : ℝ) - Real.logb 2 (n : ℝ))) =O[Filter.atTop]
      fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) :=
    (ecNatSeq_sub_logb_isBigO ecConst).const_mul_left (1 / 2 : ℝ)
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  ring

/-- Leaf count attached to spine vertex `k : Fin (2 * r)` in the balanced antidirected caterpillar
with parameters `r` and `m`: grouping spine vertices into pairs `(2 * i, 2 * i + 1)` via
`k.val / 2`, the first `(m - r) % r` pairs receive `(m - r) / r + 1` leaves each and the remaining
pairs receive `(m - r) / r` leaves each. -/
def spineLeafCount (r m : ℕ) (k : Fin (2 * r)) : ℕ :=
  if k.val / 2 < (m - r) % r then (m - r) / r + 1 else (m - r) / r

/-- Definitional unfolding of `spineLeafCount`. -/
theorem spineLeafCount_def (r m : ℕ) :
    spineLeafCount r m =
      fun k : Fin (2 * r) ↦
        if k.val / 2 < (m - r) % r then (m - r) / r + 1 else (m - r) / r := rfl

/-- Pointwise evaluation of `spineLeafCount`. -/
@[simp, grind =] theorem spineLeafCount_apply (r m : ℕ) (k : Fin (2 * r)) :
    spineLeafCount r m k =
      if k.val / 2 < (m - r) % r then (m - r) / r + 1 else (m - r) / r := rfl

/-- Boolean indicator of the source vertex class on the vertices of `antidirectedCaterpillar r m`:
even-indexed spine vertices `Sum.inl k` (`k.val % 2 == 0`) and pendant leaves `Sum.inr x` attached
to odd-indexed spine vertices (`x.1.val % 2 == 1`). -/
def isCaterpillarSource {r m : ℕ} :
    Fin (2 * r) ⊕ (Σ k : Fin (2 * r), Fin (spineLeafCount r m k)) → Bool
  | .inl k => k.val % 2 == 0
  | .inr x => x.1.val % 2 == 1

/-- Definitional unfolding of `isCaterpillarSource`. -/
theorem isCaterpillarSource_def {r m : ℕ} :
    @isCaterpillarSource r m = fun v ↦ match v with
      | .inl k => k.val % 2 == 0
      | .inr x => x.1.val % 2 == 1 := rfl

/-- Evaluation of `isCaterpillarSource` on a spine vertex `Sum.inl k`. -/
@[simp, grind =] theorem isCaterpillarSource_inl {r m : ℕ} (k : Fin (2 * r)) :
    isCaterpillarSource (r := r) (m := m) (.inl k) = (k.val % 2 == 0) := rfl

/-- Evaluation of `isCaterpillarSource` on a pendant leaf vertex `Sum.inr x`. -/
@[simp, grind =] theorem isCaterpillarSource_inr {r m : ℕ}
    (x : Σ k : Fin (2 * r), Fin (spineLeafCount r m k)) :
    isCaterpillarSource (r := r) (m := m) (.inr x) = (x.1.val % 2 == 1) := rfl

/-- The parameterized balanced antidirected caterpillar `antidirectedCaterpillar r m`, obtained by
orienting every edge of `SimpleGraph.caterpillarGraph (spineLeafCount r m)` away from the vertices
with `isCaterpillarSource u = true`. -/
def antidirectedCaterpillar (r m : ℕ) :
    Digraph (Fin (2 * r) ⊕ (Σ k : Fin (2 * r), Fin (spineLeafCount r m k))) where
  Adj u v := (SimpleGraph.caterpillarGraph (spineLeafCount r m)).Adj u v ∧
    isCaterpillarSource u = true

/-- Definitional unfolding of `antidirectedCaterpillar`. -/
theorem antidirectedCaterpillar_def (r m : ℕ) :
    antidirectedCaterpillar r m =
      ⟨fun u v ↦ (SimpleGraph.caterpillarGraph (spineLeafCount r m)).Adj u v ∧
        isCaterpillarSource u = true⟩ := rfl

/-- Adjacency characterization for `antidirectedCaterpillar`. -/
@[simp, grind =] theorem antidirectedCaterpillar_adj {r m : ℕ}
    (u v : Fin (2 * r) ⊕ (Σ k : Fin (2 * r), Fin (spineLeafCount r m k))) :
    (antidirectedCaterpillar r m).Adj u v ↔
      (SimpleGraph.caterpillarGraph (spineLeafCount r m)).Adj u v ∧
        isCaterpillarSource u = true := .rfl

/-- Decidable adjacency instance for `antidirectedCaterpillar r m`. -/
instance instDecidableRelAntidirectedCaterpillarAdj (r m : ℕ) :
    DecidableRel (antidirectedCaterpillar r m).Adj :=
  fun u v ↦
    inferInstanceAs
      (Decidable ((SimpleGraph.caterpillarGraph (spineLeafCount r m)).Adj u v ∧
        isCaterpillarSource u = true))

private lemma isCaterpillarSource_eq_not_of_caterpillarGraph_adj {r m : ℕ}
    {u v : Fin (2 * r) ⊕ (Σ k : Fin (2 * r), Fin (spineLeafCount r m k))}
    (huv : (SimpleGraph.caterpillarGraph (spineLeafCount r m)).Adj u v) :
    isCaterpillarSource v = !isCaterpillarSource u := by
  rcases u with i | ⟨i, l⟩ <;> rcases v with j | ⟨j, l'⟩
  · rw [SimpleGraph.caterpillarGraph_adj_inl_inl, SimpleGraph.pathGraph_adj] at huv
    simp only [isCaterpillarSource_inl]
    rcases hp : i.val % 2 with _ | _
    · have hjp : j.val % 2 = 1 := by omega
      simp [hjp]
    · have hjp : j.val % 2 = 0 := by omega
      simp [hjp]
  · obtain rfl : i = j := SimpleGraph.caterpillarGraph_adj_inl_inr.mp huv
    simp only [isCaterpillarSource_inl, isCaterpillarSource_inr]
    have hmod : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
    rcases hmod with h | h <;> simp [h]
  · obtain rfl : i = j := SimpleGraph.caterpillarGraph_adj_inr_inl.mp huv
    simp only [isCaterpillarSource_inl, isCaterpillarSource_inr]
    have hmod : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
    rcases hmod with h | h <;> simp [h]
  · exact False.elim (SimpleGraph.caterpillarGraph_adj_inr_inr.mp huv)

/-- `antidirectedCaterpillar r m` is an orientation of
`SimpleGraph.caterpillarGraph (spineLeafCount r m)`. -/
theorem isOrientationOf_antidirectedCaterpillar (r m : ℕ) :
    (antidirectedCaterpillar r m).IsOrientationOf
      (SimpleGraph.caterpillarGraph (spineLeafCount r m)) := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext u v
    simp only [Digraph.inf_adj, Digraph.reverse_adj, antidirectedCaterpillar_adj,
      Digraph.bot_adj, iff_false, not_and]
    rintro ⟨huv, hsu⟩ _ hsv
    have hnot := isCaterpillarSource_eq_not_of_caterpillarGraph_adj huv
    rw [hsu, hsv] at hnot
    exact Bool.noConfusion hnot
  · ext u v
    simp only [Digraph.sup_adj, Digraph.reverse_adj, antidirectedCaterpillar_adj,
      SimpleGraph.toDigraph_adj]
    refine ⟨fun h ↦ h.elim And.left fun h' ↦ h'.1.symm, fun huv ↦ ?_⟩
    cases hsu : isCaterpillarSource u
    · right
      refine ⟨huv.symm, ?_⟩
      rw [isCaterpillarSource_eq_not_of_caterpillarGraph_adj huv, hsu]
      rfl
    · exact .inl ⟨huv, rfl⟩

/-- `antidirectedCaterpillar r m` is an oriented digraph. -/
theorem isOriented_antidirectedCaterpillar (r m : ℕ) :
    (antidirectedCaterpillar r m).IsOriented :=
  (isOrientationOf_antidirectedCaterpillar r m).isOriented

/-- The inclusive underlying simple graph of `antidirectedCaterpillar r m` is
`SimpleGraph.caterpillarGraph (spineLeafCount r m)`. -/
@[simp] theorem toSimpleGraphInclusive_antidirectedCaterpillar (r m : ℕ) :
    (antidirectedCaterpillar r m).toSimpleGraphInclusive =
      SimpleGraph.caterpillarGraph (spineLeafCount r m) :=
  (isOrientationOf_antidirectedCaterpillar r m).toSimpleGraphInclusive_eq

/-- Characterization of directed arcs between spine vertices of `antidirectedCaterpillar r m`:
`.inl i → .inl j` holds if and only if `i` has even index (`i.val % 2 = 0`) and `i, j` are
consecutive along `Fin (2 * r)`. -/
theorem antidirectedCaterpillar_adj_inl_inl {r m : ℕ} {i j : Fin (2 * r)} :
    (antidirectedCaterpillar r m).Adj (.inl i) (.inl j) ↔
      i.val % 2 = 0 ∧ (j.val = i.val + 1 ∨ i.val = j.val + 1) := by
  simp only [antidirectedCaterpillar_adj, SimpleGraph.caterpillarGraph_adj_inl_inl,
    SimpleGraph.pathGraph_adj, isCaterpillarSource_inl, beq_iff_eq]
  omega

private lemma card_filter_lt_fin {r ℓ : ℕ} (hℓ : ℓ ≤ r) :
    #(Finset.univ.filter fun i : Fin r ↦ i.val < ℓ) = ℓ := by
  conv_rhs => rw [← Fintype.card_fin ℓ, ← Finset.card_univ]
  refine (Finset.card_bij (fun (j : Fin ℓ) _ ↦ (⟨j.val, lt_of_lt_of_le j.isLt hℓ⟩ : Fin r))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)).symm

private lemma sum_half_leaf_formula {r m : ℕ} (hr : 1 ≤ r) :
    ∑ i : Fin r, (if i.val < (m - r) % r then (m - r) / r + 1 else (m - r) / r) = m - r := by
  have hmod_lt : (m - r) % r < r := Nat.mod_lt (m - r) (by omega)
  have hsplit : ∀ i : Fin r,
      (if i.val < (m - r) % r then (m - r) / r + 1 else (m - r) / r) =
        (m - r) / r + (if i.val < (m - r) % r then 1 else 0) := fun i ↦ by
    split_ifs <;> omega
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.card_filter, card_filter_lt_fin hmod_lt.le]
  have hdiv := Nat.div_add_mod (m - r) r
  omega

private def spinePairEquiv (r : ℕ) : Fin r × Bool ≃ Fin (2 * r) where
  toFun p := ⟨2 * p.1.val + cond p.2 1 0, by
    cases p.2
    · simp
    · simp; omega⟩
  invFun k := (⟨k.val / 2, by omega⟩, k.val % 2 == 1)
  left_inv := by
    rintro ⟨i, b⟩
    ext
    · cases b
      · simp
      · simp; omega
    · cases b <;> simp
  right_inv k := by
    apply Fin.ext
    have hmod : k.val % 2 = 0 ∨ k.val % 2 = 1 := by omega
    rcases hmod with h | h <;> (simp [h]; omega)

private lemma sum_spineLeafCount {r m : ℕ} (hr : 1 ≤ r) :
    ∑ k : Fin (2 * r), spineLeafCount r m k = 2 * (m - r) := by
  rw [← Equiv.sum_comp (spinePairEquiv r), Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  have htrue : ∀ i : Fin r, spineLeafCount r m (spinePairEquiv r (i, true)) =
      if i.val < (m - r) % r then (m - r) / r + 1 else (m - r) / r := fun i ↦ by
    simp only [spineLeafCount_apply, spinePairEquiv, Equiv.coe_fn_mk, Bool.cond_true]
    rw [show (2 * i.val + 1) / 2 = i.val by omega]
  have hfalse : ∀ i : Fin r, spineLeafCount r m (spinePairEquiv r (i, false)) =
      if i.val < (m - r) % r then (m - r) / r + 1 else (m - r) / r := fun i ↦ by
    simp only [spineLeafCount_apply, spinePairEquiv, Equiv.coe_fn_mk, Bool.cond_false, add_zero]
    rw [show (2 * i.val) / 2 = i.val by omega]
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [htrue i, hfalse i], Finset.sum_add_distrib,
    sum_half_leaf_formula hr]
  omega

/-- For `1 ≤ r` and `r ≤ m`, `antidirectedCaterpillar r m` has `2 * m` vertices. -/
theorem card_antidirectedCaterpillar_verts {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    Fintype.card (Fin (2 * r) ⊕ (Σ k : Fin (2 * r), Fin (spineLeafCount r m k))) = 2 * m := by
  rw [SimpleGraph.card_caterpillarGraph_vertex (spineLeafCount r m), sum_spineLeafCount hr]
  omega

/-- For `1 ≤ r` and `r ≤ m`, `antidirectedCaterpillar r m` has `2 * m - 1` directed arcs. -/
theorem arcCount_antidirectedCaterpillar {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    (antidirectedCaterpillar r m).arcCount = 2 * m - 1 := by
  rw [(isOrientationOf_antidirectedCaterpillar r m).arcCount_eq_card_edgeFinset,
    SimpleGraph.card_edgeFinset_caterpillarGraph (spineLeafCount r m) (by omega),
    sum_spineLeafCount hr]
  omega

/-- For `1 ≤ r`, `antidirectedCaterpillar r m` is an oriented tree. -/
theorem isOrientedTree_antidirectedCaterpillar {r m : ℕ} (hr : 1 ≤ r) :
    (antidirectedCaterpillar r m).IsOrientedTree := by
  rw [Digraph.isOrientedTree_iff, toSimpleGraphInclusive_antidirectedCaterpillar]
  exact ⟨isOriented_antidirectedCaterpillar r m,
    SimpleGraph.isTree_caterpillarGraph (spineLeafCount r m) (by omega)⟩

private lemma isSource_of_isCaterpillarSource_eq_true {r m : ℕ}
    {v : Fin (2 * r) ⊕ (Σ k : Fin (2 * r), Fin (spineLeafCount r m k))}
    (hv : isCaterpillarSource v = true) :
    (antidirectedCaterpillar r m).IsSource v := by
  rw [Digraph.isSource_iff]
  intro u ⟨huv, hsu⟩
  have hnot := isCaterpillarSource_eq_not_of_caterpillarGraph_adj huv
  rw [hv, hsu] at hnot
  exact Bool.noConfusion hnot

private lemma isSink_of_isCaterpillarSource_eq_false {r m : ℕ}
    {v : Fin (2 * r) ⊕ (Σ k : Fin (2 * r), Fin (spineLeafCount r m k))}
    (hv : isCaterpillarSource v = false) :
    (antidirectedCaterpillar r m).IsSink v := by
  rw [Digraph.isSink_iff]
  intro w ⟨_, hsv⟩
  rw [hv] at hsv
  exact Bool.noConfusion hsv

/-- For `1 ≤ r`, `antidirectedCaterpillar r m` is an antidirected tree. -/
theorem isAntidirectedTree_antidirectedCaterpillar {r m : ℕ} (hr : 1 ≤ r) :
    IsAntidirectedTree (antidirectedCaterpillar r m) := by
  rw [isAntidirectedTree_iff]
  refine ⟨isOrientedTree_antidirectedCaterpillar hr, fun v ↦ ?_⟩
  cases hv : isCaterpillarSource v
  · exact .inr (isSink_of_isCaterpillarSource_eq_false hv)
  · exact .inl (isSource_of_isCaterpillarSource_eq_true hv)

private lemma sourceFinset_antidirectedCaterpillar_eq_filter {r m : ℕ} (hr : 1 ≤ r) :
    sourceFinset (antidirectedCaterpillar r m) =
      Finset.univ.filter fun v ↦ isCaterpillarSource v = true := by
  have hnt : Nontrivial (Fin (2 * r) ⊕ (Σ k : Fin (2 * r), Fin (spineLeafCount r m k))) :=
    ⟨.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩, fun h ↦ by simpa [Fin.ext_iff] using Sum.inl.inj h⟩
  ext v
  simp only [mem_sourceFinset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hsrc ↦ ?_, isSource_of_isCaterpillarSource_eq_true⟩
  cases hv : isCaterpillarSource v
  · exact False.elim (not_isSource_and_isSink_of_isOrientedTree
      (isOrientedTree_antidirectedCaterpillar hr) v
      ⟨hsrc, isSink_of_isCaterpillarSource_eq_false hv⟩)
  · rfl

private lemma card_sourceFinset_antidirectedCaterpillar_formula {r m : ℕ} (hr : 1 ≤ r) :
    #(sourceFinset (antidirectedCaterpillar r m)) = r + (m - r) := by
  rw [sourceFinset_antidirectedCaterpillar_eq_filter hr, Finset.card_filter,
    Fintype.sum_sum_type, Fintype.sum_sigma]
  have hspine : (∑ k : Fin (2 * r),
      if isCaterpillarSource (r := r) (m := m) (.inl k) = true then (1 : ℕ) else 0) = r := by
    rw [← Equiv.sum_comp (spinePairEquiv r), Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    have hrow : ∀ i : Fin r,
        (if isCaterpillarSource (r := r) (m := m) (.inl (spinePairEquiv r (i, true))) = true
          then (1 : ℕ) else 0) +
        (if isCaterpillarSource (r := r) (m := m) (.inl (spinePairEquiv r (i, false))) = true
          then (1 : ℕ) else 0) = 1 := fun i ↦ by
      simp only [isCaterpillarSource_inl, spinePairEquiv, Equiv.coe_fn_mk, Bool.cond_true,
        Bool.cond_false, add_zero, beq_iff_eq]
      have h1 : (2 * i.val + 1) % 2 = 1 := by omega
      have h0 : (2 * i.val) % 2 = 0 := by omega
      simp [h1, h0]
    rw [Finset.sum_congr rfl fun i _ ↦ hrow i]
    simp
  have hleaves : (∑ k : Fin (2 * r), ∑ x : Fin (spineLeafCount r m k),
      if isCaterpillarSource (r := r) (m := m) (.inr ⟨k, x⟩) = true then (1 : ℕ) else 0) =
      m - r := by
    have hinner : ∀ k : Fin (2 * r),
        (∑ x : Fin (spineLeafCount r m k),
          if isCaterpillarSource (r := r) (m := m) (.inr ⟨k, x⟩) = true then (1 : ℕ) else 0) =
        if k.val % 2 = 1 then spineLeafCount r m k else 0 := fun k ↦ by
      simp only [isCaterpillarSource_inr, beq_iff_eq]
      split_ifs with hk
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      · simp
    simp_rw [hinner]
    rw [← Equiv.sum_comp (spinePairEquiv r), Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    have hrow : ∀ i : Fin r,
        (if (spinePairEquiv r (i, true)).val % 2 = 1
          then spineLeafCount r m (spinePairEquiv r (i, true)) else 0) +
        (if (spinePairEquiv r (i, false)).val % 2 = 1
          then spineLeafCount r m (spinePairEquiv r (i, false)) else 0) =
        if i.val < (m - r) % r then (m - r) / r + 1 else (m - r) / r := fun i ↦ by
      simp only [spinePairEquiv, Equiv.coe_fn_mk, Bool.cond_true, Bool.cond_false, add_zero,
        spineLeafCount_apply]
      have h1 : (2 * i.val + 1) % 2 = 1 := by omega
      have h0 : (2 * i.val) % 2 = 0 := by omega
      have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
      simp [h1, h0, hdiv]
    rw [Finset.sum_congr rfl fun i _ ↦ hrow i]
    exact sum_half_leaf_formula hr
  exact congrArg₂ (· + ·) hspine hleaves

private lemma card_sinkFinset_antidirectedCaterpillar_formula {r m : ℕ} (hr : 1 ≤ r) :
    #(sinkFinset (antidirectedCaterpillar r m)) = r + (m - r) := by
  have hnt : Nontrivial (Fin (2 * r) ⊕ (Σ k : Fin (2 * r), Fin (spineLeafCount r m k))) :=
    ⟨.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩, fun h ↦ by simpa [Fin.ext_iff] using Sum.inl.inj h⟩
  have hanti := isAntidirectedTree_antidirectedCaterpillar (m := m) hr
  have hdisj := disjoint_sourceFinset_sinkFinset_of_isAntidirectedTree hanti
  have hunion := sourceFinset_union_sinkFinset_of_isAntidirectedTree hanti
  have htot : #(sourceFinset (antidirectedCaterpillar r m)) +
      #(sinkFinset (antidirectedCaterpillar r m)) = 2 * r + 2 * (m - r) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
      SimpleGraph.card_caterpillarGraph_vertex (spineLeafCount r m), sum_spineLeafCount hr]
  have hsrc := card_sourceFinset_antidirectedCaterpillar_formula (m := m) hr
  omega

/-- For `1 ≤ r` and `r ≤ m`, `antidirectedCaterpillar r m` has exactly `m` source vertices. -/
theorem card_sourceFinset_antidirectedCaterpillar {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    #(sourceFinset (antidirectedCaterpillar r m)) = m := by
  rw [card_sourceFinset_antidirectedCaterpillar_formula hr]
  omega

/-- For `1 ≤ r` and `r ≤ m`, `antidirectedCaterpillar r m` has exactly `m` sink vertices. -/
theorem card_sinkFinset_antidirectedCaterpillar {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    #(sinkFinset (antidirectedCaterpillar r m)) = m := by
  rw [card_sinkFinset_antidirectedCaterpillar_formula hr]
  omega

/-- For `1 ≤ r`, `antidirectedCaterpillar r m` is a balanced antidirected tree. -/
theorem isBalancedAntidirectedTree_antidirectedCaterpillar {r m : ℕ} (hr : 1 ≤ r) :
    IsBalancedAntidirectedTree (antidirectedCaterpillar r m) := by
  have hnt : Nontrivial (Fin (2 * r) ⊕ (Σ k : Fin (2 * r), Fin (spineLeafCount r m k))) :=
    ⟨.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩, fun h ↦ by simpa [Fin.ext_iff] using Sum.inl.inj h⟩
  rw [isBalancedAntidirectedTree_iff]
  exact ⟨isAntidirectedTree_antidirectedCaterpillar hr, hnt,
    (card_sourceFinset_antidirectedCaterpillar_formula hr).trans
      (card_sinkFinset_antidirectedCaterpillar_formula hr).symm⟩

/-- For `1 ≤ r`, `antidirectedCaterpillar r m` is a balanced antidirected caterpillar. -/
theorem isBalancedAntidirectedCaterpillar_antidirectedCaterpillar {r m : ℕ} (hr : 1 ≤ r) :
    IsBalancedAntidirectedCaterpillar (antidirectedCaterpillar r m) := by
  rw [isBalancedAntidirectedCaterpillar_iff, toSimpleGraphInclusive_antidirectedCaterpillar]
  exact ⟨isBalancedAntidirectedTree_antidirectedCaterpillar hr,
    SimpleGraph.isCaterpillar_caterpillarGraph (spineLeafCount r m) (by omega)⟩

private lemma spineLeafCount_le_ceil_div {r m : ℕ} (hr : 1 ≤ r) (k : Fin (2 * r)) :
    spineLeafCount r m k ≤ (m - r + r - 1) / r := by
  rw [spineLeafCount_apply]
  have hdiv_mod := Nat.div_add_mod (m - r) r
  split_ifs with hlt
  · refine (Nat.le_div_iff_mul_le hr).mpr ?_
    have hmul : ((m - r) / r + 1) * r = r * ((m - r) / r) + r := by ring
    omega
  · refine (Nat.le_div_iff_mul_le hr).mpr ?_
    have hmul : ((m - r) / r) * r = r * ((m - r) / r) := mul_comm _ _
    omega

/-- Natural-number maximum-degree upper bound for `antidirectedCaterpillar r m`:
`maxUnderlyingDegree (antidirectedCaterpillar r m) ≤ 2 + (m - r + r - 1) / r`. -/
theorem maxUnderlyingDegree_antidirectedCaterpillar_le (r m : ℕ) :
    maxUnderlyingDegree (antidirectedCaterpillar r m) ≤ 2 + (m - r + r - 1) / r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : Subsingleton (Fin (2 * 0) ⊕ (Σ k : Fin (2 * 0), Fin (spineLeafCount 0 m k))) :=
      ⟨by rintro (i | ⟨i, _⟩) <;> exact Fin.elim0 i⟩
    rw [maxUnderlyingDegree_of_subsingleton]
    omega
  · rw [maxUnderlyingDegree_le_iff_of_isOriented (isOriented_antidirectedCaterpillar r m)]
    intro v
    rw [← ncard_neighborSet_toSimpleGraphInclusive_eq_totalDegree
        (isOriented_antidirectedCaterpillar r m) v,
      toSimpleGraphInclusive_antidirectedCaterpillar,
      (SimpleGraph.caterpillarGraph (spineLeafCount r m)).ncard_neighborSet v]
    rcases v with i | ⟨i, l⟩
    · have hleaf_le := spineLeafCount_le_ceil_div (m := m) hr i
      by_cases hend : i.val = 0 ∨ i.val + 1 = 2 * r
      · rw [SimpleGraph.degree_caterpillarGraph_inl_of_endpoint (spineLeafCount r m)
          (by omega) hend]
        omega
      · have hi0 : 0 < i.val := by omega
        have hir : i.val + 1 < 2 * r := by have := i.isLt; omega
        rw [SimpleGraph.degree_caterpillarGraph_inl_of_interior (spineLeafCount r m) hi0 hir]
        omega
    · rw [SimpleGraph.degree_caterpillarGraph_inr]
      exact Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_right 2 _)

/-- Real ceiling maximum-degree upper bound and ceiling shift identity for
`antidirectedCaterpillar r m` when `1 ≤ r` and `r ≤ m`:
`Δ ≤ 2 + ⌈(m - r) / r⌉` and `2 + ⌈(m - r) / r⌉ = 1 + ⌈m / r⌉`. -/
theorem real_maxUnderlyingDegree_antidirectedCaterpillar_le {r m : ℕ}
    (hr : 1 ≤ r) (hrm : r ≤ m) :
    (maxUnderlyingDegree (antidirectedCaterpillar r m) : ℝ) ≤
        2 + (⌈((m : ℝ) - (r : ℝ)) / (r : ℝ)⌉ : ℝ) ∧
      (2 : ℝ) + (⌈((m : ℝ) - (r : ℝ)) / (r : ℝ)⌉ : ℝ) =
        1 + (⌈(m : ℝ) / (r : ℝ)⌉ : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hshift : ((m : ℝ) - (r : ℝ)) / (r : ℝ) = (m : ℝ) / (r : ℝ) - (1 : ℝ) := by
    rw [sub_div, div_self hr_pos.ne']
  have hceil_id : (2 : ℝ) + (⌈((m : ℝ) - (r : ℝ)) / (r : ℝ)⌉ : ℝ) =
      1 + (⌈(m : ℝ) / (r : ℝ)⌉ : ℝ) := by
    rw [hshift, show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Int.ceil_sub_intCast]
    push_cast
    ring
  refine ⟨?_, hceil_id⟩
  have hnat := maxUnderlyingDegree_antidirectedCaterpillar_le r m
  set q : ℕ := (m - r + r - 1) / r
  have hceil_ge : (q : ℤ) ≤ ⌈((m : ℝ) - (r : ℝ)) / (r : ℝ)⌉ := by
    refine Int.le_ceil_iff.mpr ?_
    rcases Nat.eq_zero_or_pos q with hq0 | hqpos
    · rw [hq0]
      have hsub_nn : (0 : ℝ) ≤ (m : ℝ) - (r : ℝ) := sub_nonneg.mpr (by exact_mod_cast hrm)
      have hdiv_nn : (0 : ℝ) ≤ ((m : ℝ) - (r : ℝ)) / (r : ℝ) := div_nonneg hsub_nn hr_pos.le
      linarith
    · have hqr : q * r ≤ m - r + r - 1 := Nat.div_mul_le_self (m - r + r - 1) r
      have hlt_nat : (q - 1) * r < m - r := by
        have h1 : q * r = (q - 1) * r + r := by
          calc q * r = (q - 1 + 1) * r := by rw [Nat.sub_add_cancel hqpos]
            _ = (q - 1) * r + r := by ring
        omega
      have hlt_real : (((q : ℤ) : ℝ) - 1) * (r : ℝ) < (m : ℝ) - (r : ℝ) := by
        have hcast : (((q - 1) * r : ℕ) : ℝ) < ((m - r : ℕ) : ℝ) := by exact_mod_cast hlt_nat
        rw [Nat.cast_mul, Nat.cast_sub hqpos, Nat.cast_sub hrm, Nat.cast_one] at hcast
        simpa using hcast
      exact (lt_div_iff₀ hr_pos).mpr hlt_real
  have hq_real : (q : ℝ) ≤ (⌈((m : ℝ) - (r : ℝ)) / (r : ℝ)⌉ : ℝ) := by
    exact_mod_cast hceil_ge
  have hdeg_real : (maxUnderlyingDegree (antidirectedCaterpillar r m) : ℝ) ≤ 2 + (q : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Spine leaf-obstruction properties for `antidirectedCaterpillar r m`: for `1 ≤ r`, the spine
core `U = Set.range Sum.inl` is nonempty, has `U.ncard = 2 * r`, and every vertex outside `U` is a
leaf of `(antidirectedCaterpillar r m).toSimpleGraphInclusive` whose neighbors lie in `U`. -/
theorem spine_leaf_obstruction_antidirectedCaterpillar {r m : ℕ} (hr : 1 ≤ r) :
    let U : Set (Fin (2 * r) ⊕ (Σ k : Fin (2 * r), Fin (spineLeafCount r m k))) :=
      Set.range Sum.inl
    U.Nonempty ∧ U.ncard = 2 * r ∧
      ∀ v, v ∉ U →
        (antidirectedCaterpillar r m).toSimpleGraphInclusive.IsLeaf v ∧
          ∀ u, (antidirectedCaterpillar r m).toSimpleGraphInclusive.Adj v u → u ∈ U := by
  refine ⟨⟨.inl ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩, ?_, ?_⟩
  · rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rintro (i | ⟨i, l⟩) hv
    · exact False.elim (hv ⟨i, rfl⟩)
    · rw [toSimpleGraphInclusive_antidirectedCaterpillar]
      refine ⟨SimpleGraph.isLeaf_caterpillarGraph_inr (spineLeafCount r m) i l, fun u hadj ↦ ?_⟩
      rcases u with j | y
      · exact ⟨j, rfl⟩
      · exact False.elim (SimpleGraph.caterpillarGraph_adj_inr_inr.mp hadj)

end ParameterizedAntidirectedCaterpillar

/-! ### 2. Explicit Target Sequence `targetCaterpillar` and Main Theorem -/

section MainTheorem

/-- When `n` is odd and `1 ≤ spineHalfLen n ≤ (n - 1) / 2`, the vertex count of
`antidirectedCaterpillar (spineHalfLen n) ((n - 1) / 2)` equals `n - 1`. -/
theorem card_antidirectedCaterpillar_eq_pred_of_odd {n : ℕ}
    (hodd : Odd n) (hr : 1 ≤ spineHalfLen n) (hrm : spineHalfLen n ≤ (n - 1) / 2) :
    Fintype.card
      (Fin (2 * spineHalfLen n) ⊕
        (Σ k : Fin (2 * spineHalfLen n),
          Fin (spineLeafCount (spineHalfLen n) ((n - 1) / 2) k))) = n - 1 := by
  rw [card_antidirectedCaterpillar_verts hr hrm]
  rcases hodd with ⟨k, rfl⟩
  omega

/-- Canonical near-spanning balanced antidirected caterpillar sequence `targetCaterpillar n` on
`Fin (n - 1)`, defined as a function of `n` alone: when `Odd n`, `1 ≤ spineHalfLen n`, and
`spineHalfLen n ≤ (n - 1) / 2`, it transports
`antidirectedCaterpillar (spineHalfLen n) ((n - 1) / 2)` along `Fintype.equivFinOfCardEq`;
otherwise it defaults to `⊥`. -/
noncomputable def targetCaterpillar (n : ℕ) : Digraph (Fin (n - 1)) :=
  @dite (Digraph (Fin (n - 1)))
    (Odd n ∧ 1 ≤ spineHalfLen n ∧ spineHalfLen n ≤ (n - 1) / 2)
    (Classical.propDecidable _)
    (fun h ↦
      (antidirectedCaterpillar (spineHalfLen n) ((n - 1) / 2)).mapEquiv
        (Fintype.equivFinOfCardEq
          (card_antidirectedCaterpillar_eq_pred_of_odd h.1 h.2.1 h.2.2)))
    (fun _ ↦ ⊥)

/-- Definitional unfolding of `targetCaterpillar`. -/
theorem targetCaterpillar_def (n : ℕ) :
    targetCaterpillar n =
      @dite (Digraph (Fin (n - 1)))
        (Odd n ∧ 1 ≤ spineHalfLen n ∧ spineHalfLen n ≤ (n - 1) / 2)
        (Classical.propDecidable _)
        (fun h ↦
          (antidirectedCaterpillar (spineHalfLen n) ((n - 1) / 2)).mapEquiv
            (Fintype.equivFinOfCardEq
              (card_antidirectedCaterpillar_eq_pred_of_odd h.1 h.2.1 h.2.2)))
        (fun _ ↦ ⊥) := rfl

/-- Evaluation of `targetCaterpillar n` in the active odd parameter regime. -/
theorem targetCaterpillar_of_odd {n : ℕ} (hodd : Odd n) (hr : 1 ≤ spineHalfLen n)
    (hrm : spineHalfLen n ≤ (n - 1) / 2) :
    targetCaterpillar n =
      (antidirectedCaterpillar (spineHalfLen n) ((n - 1) / 2)).mapEquiv
        (Fintype.equivFinOfCardEq
          (card_antidirectedCaterpillar_eq_pred_of_odd hodd hr hrm)) := by
  rw [targetCaterpillar_def]
  have hcond : Odd n ∧ 1 ≤ spineHalfLen n ∧ spineHalfLen n ≤ (n - 1) / 2 := ⟨hodd, hr, hrm⟩
  exact dite_eq_left_of_eq_true (eq_true hcond)

/-- Evaluation of `targetCaterpillar n` outside the active odd parameter regime. -/
theorem targetCaterpillar_of_not {n : ℕ}
    (hnot : ¬ (Odd n ∧ 1 ≤ spineHalfLen n ∧ spineHalfLen n ≤ (n - 1) / 2)) :
    targetCaterpillar n = ⊥ := by
  rw [targetCaterpillar_def]
  exact dite_eq_right_of_eq_false (eq_false hnot)

/-- Canonical digraph isomorphism from `antidirectedCaterpillar (spineHalfLen n) ((n - 1) / 2)` to
`targetCaterpillar n` when `Odd n` and `1 ≤ spineHalfLen n ≤ (n - 1) / 2`. -/
noncomputable def isoAntidirectedCaterpillarTarget {n : ℕ}
    (hodd : Odd n) (hr : 1 ≤ spineHalfLen n) (hrm : spineHalfLen n ≤ (n - 1) / 2) :
    (antidirectedCaterpillar (spineHalfLen n) ((n - 1) / 2)).Iso (targetCaterpillar n) :=
  (targetCaterpillar_of_odd hodd hr hrm) ▸
    (antidirectedCaterpillar (spineHalfLen n) ((n - 1) / 2)).isoMapEquiv
      (Fintype.equivFinOfCardEq (card_antidirectedCaterpillar_eq_pred_of_odd hodd hr hrm))

/-- Explicit relative error sequence `ε_n` satisfying `ε_n → 0` and
`Δ(targetCaterpillar n) ≤ (1 + ε_n) * (n / log₂ n)` for all sufficiently large `n`. -/
noncomputable def degreeErrorSeq (n : ℕ) : ℝ :=
  2 * (Real.logb 2 (n : ℝ) / (n : ℝ)) +
    ((1 / 2 : ℝ) * (Real.logb 2 (n : ℝ) / (spineHalfLen n : ℝ)) - 1)

/-- Definitional unfolding of `degreeErrorSeq`. -/
theorem degreeErrorSeq_def (n : ℕ) :
    degreeErrorSeq n =
      2 * (Real.logb 2 (n : ℝ) / (n : ℝ)) +
        ((1 / 2 : ℝ) * (Real.logb 2 (n : ℝ) / (spineHalfLen n : ℝ)) - 1) := rfl

private lemma tendsto_log_log_div_logb_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.logb 2 (n : ℝ)) atTop (𝓝 0) := by
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlog_div : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun y ↦ by simp
  have hcomp : Tendsto (fun n : ℕ ↦
      Real.log 2 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) atTop
      (𝓝 (Real.log 2 * 0)) :=
    ((hlog_div.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul
      (Real.log 2))
  rw [mul_zero] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  simp only [Real.logb]
  field_simp [hlog2_ne]

private lemma tendsto_spineHalfLen_div_logb :
    Tendsto (fun n : ℕ ↦ (spineHalfLen n : ℝ) / Real.logb 2 (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hlittle : (fun n : ℕ ↦ (spineHalfLen n : ℝ) - (1 / 2 : ℝ) * Real.logb 2 (n : ℝ))
      =o[Filter.atTop] fun n : ℕ ↦ Real.logb 2 (n : ℝ) := by
    refine spineHalfLen_sub_half_logb_isBigO.trans_isLittleO ?_
    rw [Asymptotics.isLittleO_iff_tendsto']
    · exact tendsto_log_log_div_logb_atTop
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn h0
      have hpos : 0 < Real.logb 2 (n : ℝ) :=
        Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
      exact absurd h0 hpos.ne'
  have hdiff : Tendsto (fun n : ℕ ↦
      ((spineHalfLen n : ℝ) - (1 / 2 : ℝ) * Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ))
      atTop (𝓝 0) := hlittle.tendsto_div_nhds_zero
  have hadd := hdiff.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hpos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
  rw [sub_div, mul_div_cancel_right₀ _ hpos.ne', sub_add_cancel]

private lemma tendsto_logb_div_self_atTop :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ by simp
  have hmul := hlog_div.const_mul (1 / Real.log 2)
  rw [mul_zero] at hmul
  exact hmul.congr fun n ↦ by rw [Real.logb]; ring

private lemma tendsto_spineHalfLen_div_self_atTop :
    Tendsto (fun n : ℕ ↦ (spineHalfLen n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hprod := tendsto_spineHalfLen_div_logb.mul tendsto_logb_div_self_atTop
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hpos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
  field_simp [hpos.ne']

private lemma eventually_spineHalfLen_bounds :
    ∀ᶠ n : ℕ in atTop, 2 ≤ spineHalfLen n ∧ 2 * spineHalfLen n ≤ (n - 1) / 2 := by
  filter_upwards [eventually_ge_atTop (9 : ℕ),
    tendsto_spineHalfLen_atTop.eventually_ge_atTop 2,
    tendsto_spineHalfLen_div_self_atTop.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))]
    with n hn9 hr2 hdiv
  refine ⟨hr2, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr_lt : 8 * (spineHalfLen n : ℝ) < (n : ℝ) := by
    have := (div_lt_iff₀ hn_pos).mp hdiv
    linarith
  have hr_nat : 8 * spineHalfLen n < n := by exact_mod_cast hr_lt
  omega

/-- The relative degree error sequence `degreeErrorSeq n` converges to `0` as `n → ∞`. -/
theorem tendsto_degreeErrorSeq_nhds_zero :
    Filter.Tendsto degreeErrorSeq Filter.atTop (nhds 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (spineHalfLen n : ℝ)) atTop (𝓝 2) := by
    have h1 := tendsto_spineHalfLen_div_logb.inv₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)
    norm_num at h1
    exact h1
  have hterm1 : Tendsto (fun n : ℕ ↦ 2 * (Real.logb 2 (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_logb_div_self_atTop.const_mul 2
  have hterm2 : Tendsto
      (fun n : ℕ ↦ (1 / 2 : ℝ) * (Real.logb 2 (n : ℝ) / (spineHalfLen n : ℝ)) - 1)
      atTop (𝓝 0) := by
    have h := (hinv.const_mul (1 / 2 : ℝ)).sub (tendsto_const_nhds (x := (1 : ℝ)))
    norm_num at h
    exact h
  have hsum := hterm1.add hterm2
  rw [zero_add] at hsum
  exact hsum.congr fun n ↦ (degreeErrorSeq_def n).symm

/-- For every `n ≥ 2` with `1 ≤ spineHalfLen n`, `targetCaterpillar n` satisfies
`(maxUnderlyingDegree (targetCaterpillar n) : ℝ) ≤ (1 + degreeErrorSeq n) * (n / log₂ n)`. -/
theorem maxUnderlyingDegree_targetCaterpillar_le {n : ℕ} (hn2 : 2 ≤ n) (hr : 1 ≤ spineHalfLen n) :
    (maxUnderlyingDegree (targetCaterpillar n) : ℝ) ≤
      (1 + degreeErrorSeq n) * ((n : ℝ) / Real.logb 2 (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (spineHalfLen n : ℝ) := by exact_mod_cast hr
  have hlogb_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
  have hrhs_eq : (1 + degreeErrorSeq n) * ((n : ℝ) / Real.logb 2 (n : ℝ)) =
      2 + ((n : ℝ) / 2) / (spineHalfLen n : ℝ) := by
    rw [degreeErrorSeq_def]
    field_simp [hn_pos.ne', hr_pos.ne', hlogb_pos.ne']
    ring
  rw [hrhs_eq]
  by_cases hcond : Odd n ∧ 1 ≤ spineHalfLen n ∧ spineHalfLen n ≤ (n - 1) / 2
  · let φ := isoAntidirectedCaterpillarTarget hcond.1 hcond.2.1 hcond.2.2
    rw [← maxUnderlyingDegree_eq_of_iso φ]
    obtain ⟨hdeg_le, hceil_id⟩ :=
      real_maxUnderlyingDegree_antidirectedCaterpillar_le hcond.2.1 hcond.2.2
    have hceil_lt : (⌈(((n - 1) / 2 : ℕ) : ℝ) / (spineHalfLen n : ℝ)⌉ : ℝ) <
        (((n - 1) / 2 : ℕ) : ℝ) / (spineHalfLen n : ℝ) + 1 :=
      Int.ceil_lt_add_one _
    have hm_le : (((n - 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have h2m : 2 * ((n - 1) / 2) ≤ n := by omega
      have h2m_real : (2 : ℝ) * (((n - 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2m
      linarith
    have hdiv_le : (((n - 1) / 2 : ℕ) : ℝ) / (spineHalfLen n : ℝ) ≤
        ((n : ℝ) / 2) / (spineHalfLen n : ℝ) :=
      div_le_div_of_nonneg_right hm_le hr_pos.le
    linarith
  · rw [targetCaterpillar_of_not hcond, maxUnderlyingDegree_bot, Nat.cast_zero]
    positivity

/-- Global sublinear degree limit: `(maxUnderlyingDegree (targetCaterpillar n) : ℝ) / n → 0` as
`n → ∞` along all natural numbers `n`. -/
theorem tendsto_maxUnderlyingDegree_div_targetCaterpillar :
    Filter.Tendsto
      (fun n : ℕ ↦ (maxUnderlyingDegree (targetCaterpillar n) : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
  have hlogb_atTop : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      hlog2_pos).congr fun n ↦ by simp [Real.logb]
  have hupper : Tendsto (fun n : ℕ ↦ (1 + degreeErrorSeq n) / Real.logb 2 (n : ℝ))
      atTop (𝓝 0) := by
    have hnum : Tendsto (fun n : ℕ ↦ 1 + degreeErrorSeq n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_degreeErrorSeq_nhds_zero
    exact hnum.div_atTop hlogb_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards with n
    positivity
  · filter_upwards [eventually_ge_atTop (2 : ℕ),
      tendsto_spineHalfLen_atTop.eventually_ge_atTop 1] with n hn2 hr1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hdeg := maxUnderlyingDegree_targetCaterpillar_le hn2 hr1
    exact (div_le_div_of_nonneg_right hdeg hn_pos.le).trans_eq (by field_simp [hn_pos.ne'])

/-- Main near-spanning caterpillar obstruction theorem for the explicit sequence
`targetCaterpillar`: there exist `ε : ℕ → ℝ` with `ε n → 0` and `N₀ : ℕ` such that for every odd
`n ≥ N₀`, `targetCaterpillar n` is a balanced antidirected caterpillar on `Fin (n - 1)` with
`n - 2` arcs and maximum degree at most `(1 + ε n) * (n / log₂ n)`, missing from a regular
vertex-transitive tournament `D` on `Fin n` with
`δ⁰(D) = δ̄⁰(D) = (n - 1) / 2 = |E(targetCaterpillar n)| / 2 + 1 / 2`. -/
theorem targetCaterpillar_main_theorem :
    ∃ (ε : ℕ → ℝ) (N₀ : ℕ),
      Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ ⦃n : ℕ⦄, N₀ ≤ n → Odd n →
        IsBalancedAntidirectedCaterpillar (targetCaterpillar n) ∧
        (targetCaterpillar n).arcCount = n - 2 ∧
        (maxUnderlyingDegree (targetCaterpillar n) : ℝ) ≤
          (1 + ε n) * ((n : ℝ) / Real.logb 2 (n : ℝ)) ∧
        ∃ D : Digraph (Fin n),
          D.IsTournament ∧ D.IsRegularOfDegree ((n - 1) / 2) ∧ D.IsVertexTransitive ∧
          ¬ (targetCaterpillar n).ContainsCopy D ∧
          D.minSemidegree = (n - 1) / 2 ∧
          minPseudoSemidegree D = (n - 1) / 2 ∧
          (D.minSemidegree : ℝ) = (minPseudoSemidegree D : ℝ) ∧
          (minPseudoSemidegree D : ℝ) = ((n : ℝ) - 1) / 2 ∧
          ((n : ℝ) - 1) / 2 = ((targetCaterpillar n).arcCount : ℝ) / 2 + 1 / 2 := by
  obtain ⟨N₁, hN₁⟩ := exists_regular_vertexTransitive_ec_tournament_ecConst
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp eventually_spineHalfLen_bounds
  refine ⟨degreeErrorSeq, max (max N₁ N₂) 3, tendsto_degreeErrorSeq_nhds_zero,
    fun n hn hodd ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ 3).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ 3).trans hn)
  have hn3 : 3 ≤ n := (le_max_right _ 3).trans hn
  obtain ⟨hr2, h2r_le_m⟩ := hN₂ n hn2
  have hr1 : 1 ≤ spineHalfLen n := by omega
  have hrm : spineHalfLen n ≤ (n - 1) / 2 := by omega
  let φ := isoAntidirectedCaterpillarTarget hodd hr1 hrm
  have hcat : IsBalancedAntidirectedCaterpillar (targetCaterpillar n) :=
    (isBalancedAntidirectedCaterpillar_iff_of_iso φ).mp
      (isBalancedAntidirectedCaterpillar_antidirectedCaterpillar hr1)
  have harc : (targetCaterpillar n).arcCount = n - 2 := by
    rw [φ.arcCount_eq, arcCount_antidirectedCaterpillar hr1 hrm]
    rcases hodd with ⟨k, rfl⟩
    omega
  have hdeg : (maxUnderlyingDegree (targetCaterpillar n) : ℝ) ≤
      (1 + degreeErrorSeq n) * ((n : ℝ) / Real.logb 2 (n : ℝ)) :=
    maxUnderlyingDegree_targetCaterpillar_le (by omega) hr1
  obtain ⟨_, _, D, hDT, hDreg, hDvt, hDec⟩ := hN₁ hn1 hodd
  have hnot_copy : ¬ (targetCaterpillar n).ContainsCopy D := by
    rw [← φ.containsCopy_iff_left]
    obtain ⟨hU_ne, hU_ncard, hU_leaf⟩ :=
      spine_leaf_obstruction_antidirectedCaterpillar (m := (n - 1) / 2) hr1
    refine not_containsCopy_of_twoSided_leaf_obstruction hDec
      (isAntidirectedTree_antidirectedCaterpillar hr1) ?_ hU_ne hU_leaf ?_
    · rw [card_antidirectedCaterpillar_eq_pred_of_odd hodd hr1 hrm, Fintype.card_fin]
    · rw [hU_ncard]
      exact two_mul_spineHalfLen_add_one_le_of_pos hr1
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hm_pos : 0 < (n - 1) / 2 := by omega
  have hsemi : D.minSemidegree = (n - 1) / 2 := minSemidegree_eq_of_isRegularOfDegree hDreg
  have hpsemi : minPseudoSemidegree D = (n - 1) / 2 :=
    minPseudoSemidegree_eq_of_isRegularOfDegree hm_pos hDreg
  have hpsemi_real : (minPseudoSemidegree D : ℝ) = ((n : ℝ) - 1) / 2 := by
    rw [hpsemi]
    rcases hodd with ⟨k, rfl⟩
    rw [show (2 * k + 1 - 1) / 2 = k by omega]
    push_cast
    ring
  have harc_real : ((n : ℝ) - 1) / 2 = ((targetCaterpillar n).arcCount : ℝ) / 2 + 1 / 2 := by
    rw [harc, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
    ring
  exact ⟨hcat, harc, hdeg, D, hDT, hDreg, hDvt, hnot_copy, hsemi, hpsemi,
    by rw [hsemi, hpsemi], hpsemi_real, harc_real⟩

/-- Existence of near-spanning balanced antidirected caterpillars missing from regular
vertex-transitive tournaments, with the target sequence `T` chosen as a function of `n` alone. -/
theorem exists_nearSpanning_caterpillar_missing_from_regular_tournament :
    ∃ (T : (n : ℕ) → Digraph (Fin (n - 1))) (ε : ℕ → ℝ) (N₀ : ℕ),
      Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ ⦃n : ℕ⦄, N₀ ≤ n → Odd n →
        IsBalancedAntidirectedCaterpillar (T n) ∧
        (T n).arcCount = n - 2 ∧
        (maxUnderlyingDegree (T n) : ℝ) ≤
          (1 + ε n) * ((n : ℝ) / Real.logb 2 (n : ℝ)) ∧
        ∃ D : Digraph (Fin n),
          D.IsTournament ∧ D.IsRegularOfDegree ((n - 1) / 2) ∧ D.IsVertexTransitive ∧
          ¬ (T n).ContainsCopy D ∧
          D.minSemidegree = (n - 1) / 2 ∧
          minPseudoSemidegree D = (n - 1) / 2 ∧
          (D.minSemidegree : ℝ) = (minPseudoSemidegree D : ℝ) ∧
          (minPseudoSemidegree D : ℝ) = ((n : ℝ) - 1) / 2 ∧
          ((n : ℝ) - 1) / 2 = ((T n).arcCount : ℝ) / 2 + 1 / 2 := by
  obtain ⟨ε, N₀, h⟩ := targetCaterpillar_main_theorem
  exact ⟨targetCaterpillar, ε, N₀, h⟩

end MainTheorem

/-! ### 3. Refutations of Uniform Sublinear-Degree Assertions and Strengthened Variants -/

section ConjectureRefutations

private lemma maxUnderlyingDegree_targetCaterpillar_isLittleO :
    (fun n : ℕ ↦ (maxUnderlyingDegree (targetCaterpillar n) : ℝ)) =o[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · exact tendsto_maxUnderlyingDegree_div_targetCaterpillar
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn h0
    have hpos : (0 : ℝ) < (n : ℝ) := by positivity
    exact absurd h0 hpos.ne'

/-- Disproof of the uniform sublinear-degree semidegree assertion `UniformSemidegreeAssertion`. -/
theorem not_uniformSemidegreeAssertion : ¬ UniformSemidegreeAssertion := by
  rw [uniformSemidegreeAssertion_iff]
  intro hU
  obtain ⟨n₀, hn₀⟩ := hU (fun n : ℕ ↦ (maxUnderlyingDegree (targetCaterpillar n) : ℝ))
    (fun n ↦ Nat.cast_nonneg _) maxUnderlyingDegree_targetCaterpillar_isLittleO
  obtain ⟨_, N₀, _, hmain⟩ := targetCaterpillar_main_theorem
  let n : ℕ := 2 * max n₀ N₀ + 1
  have hn_n0 : n₀ ≤ n := by omega
  have hn_N0 : N₀ ≤ n := by omega
  have hodd : Odd n := ⟨max n₀ N₀, rfl⟩
  obtain ⟨hcat, _, _, D, hDT, _, _, hnot_copy, _, _, hsemi_eq, hpsemi_eq, harc_eq⟩ :=
    hmain hn_N0 hodd
  have htree : IsBalancedAntidirectedTree (targetCaterpillar n) :=
    (isBalancedAntidirectedCaterpillar_iff.mp hcat).1
  have hthresh : ((targetCaterpillar n).arcCount : ℝ) / 2 < (D.minSemidegree : ℝ) := by
    linarith
  exact hnot_copy (hn₀ hn_n0 D hDT.isOriented (targetCaterpillar n) htree le_rfl hthresh)

/-- Disproof of the uniform sublinear-degree pseudo-semidegree assertion
`UniformPseudoSemidegreeAssertion`. -/
theorem not_uniformPseudoSemidegreeAssertion : ¬ UniformPseudoSemidegreeAssertion :=
  mt uniformPseudoSemidegreeAssertion_imp_uniformSemidegreeAssertion
    not_uniformSemidegreeAssertion

/-- Disproof of the linear-arc-density refinement of the uniform sublinear-degree semidegree
assertion: for every `η ∈ Set.Ioo (0 : ℝ) 1`, requiring `η * n ≤ T.arcCount` still fails to force
containment of `T` in `D`. -/
theorem not_uniformSemidegreeAssertion_linear_arcs {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ (∀ h : ℕ → ℝ, (∀ n, 0 ≤ h n) → (h =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) →
      ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (D : Digraph (Fin n)), D.IsOriented →
        ∀ ⦃m : ℕ⦄ (T : Digraph (Fin m)), IsBalancedAntidirectedTree T →
          η * (n : ℝ) ≤ (T.arcCount : ℝ) → (maxUnderlyingDegree T : ℝ) ≤ h n →
          (T.arcCount : ℝ) / 2 < (D.minSemidegree : ℝ) → T.ContainsCopy D) := by
  intro hU
  obtain ⟨n₀, hn₀⟩ := hU (fun n : ℕ ↦ (maxUnderlyingDegree (targetCaterpillar n) : ℝ))
    (fun n ↦ Nat.cast_nonneg _) maxUnderlyingDegree_targetCaterpillar_isLittleO
  obtain ⟨_, N₀, _, hmain⟩ := targetCaterpillar_main_theorem
  have h1sub_pos : 0 < 1 - η := sub_pos.mpr hη.2
  let Nη : ℕ := ⌈2 / (1 - η)⌉₊ + 2
  let n : ℕ := 2 * max (max n₀ N₀) Nη + 1
  have hn_n0 : n₀ ≤ n := by omega
  have hn_N0 : N₀ ≤ n := by omega
  have hn_Nη : Nη ≤ n := by omega
  have hodd : Odd n := ⟨max (max n₀ N₀) Nη, rfl⟩
  obtain ⟨hcat, harc, _, D, hDT, _, _, hnot_copy, _, _, hsemi_eq, hpsemi_eq, harc_eq⟩ :=
    hmain hn_N0 hodd
  have htree : IsBalancedAntidirectedTree (targetCaterpillar n) :=
    (isBalancedAntidirectedCaterpillar_iff.mp hcat).1
  have hη_le : η * (n : ℝ) ≤ ((targetCaterpillar n).arcCount : ℝ) := by
    rw [harc, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
    have hceil : 2 / (1 - η) ≤ (n : ℝ) := by
      calc 2 / (1 - η) ≤ (⌈2 / (1 - η)⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (Nη : ℝ) := by exact_mod_cast (Nat.le_add_right _ 2)
        _ ≤ (n : ℝ) := by exact_mod_cast hn_Nη
    have hmul : 2 ≤ (n : ℝ) * (1 - η) := (div_le_iff₀ h1sub_pos).mp hceil
    linarith
  have hthresh : ((targetCaterpillar n).arcCount : ℝ) / 2 < (D.minSemidegree : ℝ) := by
    linarith
  exact hnot_copy (hn₀ hn_n0 D hDT.isOriented (targetCaterpillar n) htree hη_le le_rfl hthresh)

/-- Disproof of the linear-arc-density refinement of the uniform sublinear-degree
pseudo-semidegree assertion for every `η ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem not_uniformPseudoSemidegreeAssertion_linear_arcs {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ (∀ h : ℕ → ℝ, (∀ n, 0 ≤ h n) → (h =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) →
      ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (D : Digraph (Fin n)), D.IsOriented →
        ∀ ⦃m : ℕ⦄ (T : Digraph (Fin m)), IsBalancedAntidirectedTree T →
          η * (n : ℝ) ≤ (T.arcCount : ℝ) → (maxUnderlyingDegree T : ℝ) ≤ h n →
          (T.arcCount : ℝ) / 2 < (minPseudoSemidegree D : ℝ) → T.ContainsCopy D) := by
  intro hpseudo
  refine not_uniformSemidegreeAssertion_linear_arcs hη fun h hh_nn hh_o ↦ ?_
  obtain ⟨n₀, hn₀⟩ := hpseudo h hh_nn hh_o
  exact ⟨n₀, fun n hn D hD m T hT hη_le hdeg hsemi ↦ hn₀ hn D hD T hT hη_le hdeg
    (hsemi.trans_le (Nat.cast_le.mpr (minSemidegree_le_minPseudoSemidegree D)))⟩

/-- Target-arc-relative sublinearity:
`(maxUnderlyingDegree (targetCaterpillar n) : ℝ) / ((targetCaterpillar n).arcCount : ℝ) → 0` as
`n → ∞`. -/
theorem tendsto_maxUnderlyingDegree_div_arcCount_targetCaterpillar :
    Filter.Tendsto
      (fun n : ℕ ↦
        (maxUnderlyingDegree (targetCaterpillar n) : ℝ) /
          ((targetCaterpillar n).arcCount : ℝ))
      Filter.atTop (nhds 0) := by
  have h2 : Tendsto
      (fun n : ℕ ↦ 2 * ((maxUnderlyingDegree (targetCaterpillar n) : ℝ) / (n : ℝ)))
      atTop (nhds 0) := by
    simpa using tendsto_maxUnderlyingDegree_div_targetCaterpillar.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards with n
    positivity
  · filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn4
    by_cases hcond : Odd n ∧ 1 ≤ spineHalfLen n ∧ spineHalfLen n ≤ (n - 1) / 2
    · let φ := isoAntidirectedCaterpillarTarget hcond.1 hcond.2.1 hcond.2.2
      have harc : (targetCaterpillar n).arcCount = n - 2 := by
        rw [φ.arcCount_eq, arcCount_antidirectedCaterpillar hcond.2.1 hcond.2.2]
        rcases hcond.1 with ⟨k, rfl⟩
        omega
      rw [harc, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn4_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have hsub_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      have hinv_le : 1 / ((n : ℝ) - 2) ≤ 2 / (n : ℝ) := by
        rw [div_le_div_iff₀ hsub_pos hn_pos]
        linarith
      calc (maxUnderlyingDegree (targetCaterpillar n) : ℝ) / ((n : ℝ) - 2)
          = (maxUnderlyingDegree (targetCaterpillar n) : ℝ) * (1 / ((n : ℝ) - 2)) :=
            div_eq_mul_one_div _ _
        _ ≤ (maxUnderlyingDegree (targetCaterpillar n) : ℝ) * (2 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv_le (Nat.cast_nonneg _)
        _ = 2 * ((maxUnderlyingDegree (targetCaterpillar n) : ℝ) / (n : ℝ)) := by ring
    · rw [targetCaterpillar_of_not hcond, maxUnderlyingDegree_bot, Nat.cast_zero, zero_div,
        zero_div, mul_zero]

/-- Disproof of the target-arc-sublinear refinement of the uniform semidegree assertion: replacing
`(maxUnderlyingDegree T : ℝ) ≤ h n` (`h = o(n)`) by `(maxUnderlyingDegree T : ℝ) ≤ h T.arcCount`
(`h = o(k)`) still fails to force containment of `T` in `D`. -/
theorem not_uniformSemidegreeAssertion_arc_sublinear :
    ¬ (∀ h : ℕ → ℝ, (∀ k, 0 ≤ h k) → (h =o[Filter.atTop] fun k : ℕ ↦ (k : ℝ)) →
      ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (D : Digraph (Fin n)), D.IsOriented →
        ∀ ⦃m : ℕ⦄ (T : Digraph (Fin m)), IsBalancedAntidirectedTree T →
          (maxUnderlyingDegree T : ℝ) ≤ h T.arcCount →
          (T.arcCount : ℝ) / 2 < (D.minSemidegree : ℝ) → T.ContainsCopy D) := by
  intro hU
  let h : ℕ → ℝ := fun k ↦ (maxUnderlyingDegree (targetCaterpillar (k + 2)) : ℝ)
  have hh_nn : ∀ k, 0 ≤ h k := fun _ ↦ Nat.cast_nonneg _
  have hh_o : h =o[Filter.atTop] fun k : ℕ ↦ (k : ℝ) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have hshift : Tendsto
          (fun k : ℕ ↦ 2 * ((maxUnderlyingDegree (targetCaterpillar (k + 2)) : ℝ) /
            ((k + 2 : ℕ) : ℝ)))
          atTop (nhds 0) := by
        simpa using (tendsto_maxUnderlyingDegree_div_targetCaterpillar.comp
          (tendsto_add_atTop_nat 2)).const_mul 2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hshift
        (Eventually.of_forall fun k ↦ by positivity) ?_
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk2
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hinv : 1 / (k : ℝ) ≤ 2 / ((k + 2 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hk_pos hk2_pos]
        have hk2_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        push_cast
        linarith
      calc h k / (k : ℝ) = h k * (1 / (k : ℝ)) := div_eq_mul_one_div _ _
        _ ≤ h k * (2 / ((k + 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hinv (hh_nn k)
        _ = 2 * ((maxUnderlyingDegree (targetCaterpillar (k + 2)) : ℝ) / ((k + 2 : ℕ) : ℝ)) := by
            dsimp only [h]; ring
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk h0
      have hpos : (0 : ℝ) < (k : ℝ) := by positivity
      exact absurd h0 hpos.ne'
  obtain ⟨n₀, hn₀⟩ := hU h hh_nn hh_o
  obtain ⟨_, N₀, _, hmain⟩ := targetCaterpillar_main_theorem
  let n : ℕ := 2 * max (max n₀ N₀) 2 + 1
  have hn_n0 : n₀ ≤ n := by omega
  have hn_N0 : N₀ ≤ n := by omega
  have hodd : Odd n := ⟨max (max n₀ N₀) 2, rfl⟩
  obtain ⟨hcat, harc, _, D, hDT, _, _, hnot_copy, _, _, hsemi_eq, hpsemi_eq, harc_eq⟩ :=
    hmain hn_N0 hodd
  have htree : IsBalancedAntidirectedTree (targetCaterpillar n) :=
    (isBalancedAntidirectedCaterpillar_iff.mp hcat).1
  have hdeg_le : (maxUnderlyingDegree (targetCaterpillar n) : ℝ) ≤
      h (targetCaterpillar n).arcCount := by
    dsimp only [h]
    rw [harc, show n - 2 + 2 = n by omega]
  have hthresh : ((targetCaterpillar n).arcCount : ℝ) / 2 < (D.minSemidegree : ℝ) := by
    linarith
  exact hnot_copy (hn₀ hn_n0 D hDT.isOriented (targetCaterpillar n) htree hdeg_le hthresh)

/-- Disproof of the target-arc-sublinear refinement of the uniform pseudo-semidegree assertion. -/
theorem not_uniformPseudoSemidegreeAssertion_arc_sublinear :
    ¬ (∀ h : ℕ → ℝ, (∀ k, 0 ≤ h k) → (h =o[Filter.atTop] fun k : ℕ ↦ (k : ℝ)) →
      ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (D : Digraph (Fin n)), D.IsOriented →
        ∀ ⦃m : ℕ⦄ (T : Digraph (Fin m)), IsBalancedAntidirectedTree T →
          (maxUnderlyingDegree T : ℝ) ≤ h T.arcCount →
          (T.arcCount : ℝ) / 2 < (minPseudoSemidegree D : ℝ) → T.ContainsCopy D) := by
  intro hpseudo
  refine not_uniformSemidegreeAssertion_arc_sublinear fun h hh_nn hh_o ↦ ?_
  obtain ⟨n₀, hn₀⟩ := hpseudo h hh_nn hh_o
  exact ⟨n₀, fun n hn D hD m T hT hdeg hsemi ↦ hn₀ hn D hD T hT hdeg
    (hsemi.trans_le (Nat.cast_le.mpr (minSemidegree_le_minPseudoSemidegree D)))⟩

end ConjectureRefutations

/-! ### 4. Intended-Domain Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- The seven-vertex Paley tournament `paley7` is `2`-existentially closed. -/
theorem isExistentiallyClosed_paley7_two : IsExistentiallyClosed paley7 2 := by
  refine isExistentiallyClosed_of_exact_card isTournament_paley7 (by decide)
    fun A B hdisj hcard ↦ ?_
  have hcases : #A = 0 ∨ #A = 1 ∨ #A = 2 := by omega
  rcases hcases with hA0 | hA1 | hA2
  · obtain rfl := Finset.card_eq_zero.mp hA0
    obtain ⟨b₁, b₂, _, rfl⟩ := Finset.card_eq_two.mp (show #B = 2 by omega)
    fin_cases b₁ <;> fin_cases b₂ <;> decide
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (show #B = 1 by omega)
    revert hdisj
    fin_cases a <;> fin_cases b <;> decide
  · obtain rfl := Finset.card_eq_zero.mp (show #B = 0 by omega)
    obtain ⟨a₁, a₂, _, rfl⟩ := Finset.card_eq_two.mp hA2
    fin_cases a₁ <;> fin_cases a₂ <;> decide

private def isoUnderlying {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    (φ : D₁.Iso D₂) : D₁.toSimpleGraphInclusive ≃g D₂.toSimpleGraphInclusive where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro u v
    refine ⟨fun huv ↦ ?_, (Digraph.Copy.ofIso φ).toSimpleGraphInclusive.toHom.map_rel⟩
    have hsymm := (Digraph.Copy.ofIso φ.symm).toSimpleGraphInclusive.toHom.map_rel huv
    simpa using hsymm

/-- Intended-domain joint non-vacuity witness: there exist an odd integer `n ≥ 9`, a regular
vertex-transitive `s`-existentially closed tournament `D` on `Fin n`, and a nonempty spine core
`U ⊆ Fin (n - 1)` of size `4 ≤ U.ncard` (consisting entirely of genuine non-leaf vertices of
`targetCaterpillar n`, hence neither a star nor a double-star) jointly satisfying
`U.ncard + 1 ≤ s`, the two-sided leaf-obstruction hypotheses for `targetCaterpillar n`, and
`¬ (targetCaterpillar n).ContainsCopy D`. -/
theorem exists_nonStar_intended_domain_leaf_obstruction_witness :
    ∃ (n : ℕ) (D : Digraph (Fin n)) (s : ℕ) (U : Set (Fin (n - 1))),
      Odd n ∧ 9 ≤ n ∧ 4 ≤ U.ncard ∧
      D.IsRegularOfDegree ((n - 1) / 2) ∧ D.IsVertexTransitive ∧
      IsExistentiallyClosed D s ∧
      IsBalancedAntidirectedCaterpillar (targetCaterpillar n) ∧
      U.Nonempty ∧
      (∀ u ∈ U, (targetCaterpillar n).toSimpleGraphInclusive.IsNonLeaf u) ∧
      (∀ v, v ∉ U →
        (targetCaterpillar n).toSimpleGraphInclusive.IsLeaf v ∧
          ∀ u, (targetCaterpillar n).toSimpleGraphInclusive.Adj v u → u ∈ U) ∧
      U.ncard + 1 ≤ s ∧
      ¬ (targetCaterpillar n).ContainsCopy D := by
  obtain ⟨N₁, hN₁⟩ := exists_regular_vertexTransitive_ec_tournament_ecConst
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp eventually_spineHalfLen_bounds
  let n : ℕ := 2 * max (max N₁ N₂) 4 + 1
  have hn1 : N₁ ≤ n := by omega
  have hn2 : N₂ ≤ n := by omega
  have hn9 : 9 ≤ n := by omega
  have hodd : Odd n := ⟨max (max N₁ N₂) 4, rfl⟩
  obtain ⟨hr2, h2r_le_m⟩ := hN₂ n hn2
  have hr1 : 1 ≤ spineHalfLen n := by omega
  have hrm : spineHalfLen n ≤ (n - 1) / 2 := by omega
  obtain ⟨_, _, D, _, hDreg, hDvt, hDec⟩ := hN₁ hn1 hodd
  let φ := isoAntidirectedCaterpillarTarget hodd hr1 hrm
  let eG := isoUnderlying φ
  have heG_apply : ∀ x, eG x = φ x := fun _ ↦ rfl
  let U : Set (Fin (n - 1)) :=
    Set.range fun i : Fin (2 * spineHalfLen n) ↦ φ (.inl i)
  have hU_inj : Injective (fun i : Fin (2 * spineHalfLen n) ↦ φ (.inl i)) :=
    φ.injective.comp Sum.inl_injective
  have hU_ncard : U.ncard = 2 * spineHalfLen n := by
    rw [Set.ncard_range_of_injective hU_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hU_ge4 : 4 ≤ U.ncard := by omega
  have hU_ne : U.Nonempty := ⟨φ (.inl ⟨0, by omega⟩), ⟨0, by omega⟩, rfl⟩
  have hcat : IsBalancedAntidirectedCaterpillar (targetCaterpillar n) :=
    (isBalancedAntidirectedCaterpillar_iff_of_iso φ).mp
      (isBalancedAntidirectedCaterpillar_antidirectedCaterpillar hr1)
  have hpos_leaves : ∀ k : Fin (2 * spineHalfLen n),
      1 ≤ spineLeafCount (spineHalfLen n) ((n - 1) / 2) k := fun k ↦ by
    rw [spineLeafCount_apply]
    have hq_pos : 1 ≤ ((n - 1) / 2 - spineHalfLen n) / spineHalfLen n :=
      (Nat.le_div_iff_mul_le hr1).mpr (by omega)
    split_ifs <;> omega
  have hnonleaf : ∀ u ∈ U, (targetCaterpillar n).toSimpleGraphInclusive.IsNonLeaf u := by
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [← heG_apply, ← eG.isNonLeaf_iff, toSimpleGraphInclusive_antidirectedCaterpillar]
    exact SimpleGraph.isNonLeaf_caterpillarGraph_inl _ (by omega)
      (fun h1 ↦ by omega) (fun _ ↦ ⟨hpos_leaves _, hpos_leaves _⟩) i
  obtain ⟨_, _, hU0_leaf⟩ :=
    spine_leaf_obstruction_antidirectedCaterpillar (m := (n - 1) / 2) hr1
  have hleaf : ∀ v, v ∉ U →
      (targetCaterpillar n).toSimpleGraphInclusive.IsLeaf v ∧
        ∀ u, (targetCaterpillar n).toSimpleGraphInclusive.Adj v u → u ∈ U := by
    intro v hv
    have hv0 : eG.symm v ∉ (Set.range Sum.inl :
        Set (Fin (2 * spineHalfLen n) ⊕
          (Σ k : Fin (2 * spineHalfLen n),
            Fin (spineLeafCount (spineHalfLen n) ((n - 1) / 2) k)))) := by
      rintro ⟨i, hi⟩
      apply hv
      refine ⟨i, ?_⟩
      have h1 := congrArg eG hi
      rwa [eG.apply_symm_apply, heG_apply] at h1
    obtain ⟨hl0, hnb0⟩ := hU0_leaf (eG.symm v) hv0
    refine ⟨?_, fun u hadj ↦ ?_⟩
    · have hl1 := (eG.isLeaf_iff (eG.symm v)).mp hl0
      rwa [eG.apply_symm_apply] at hl1
    · obtain ⟨i, hi⟩ := hnb0 (eG.symm u) (eG.symm.map_adj_iff.mpr hadj)
      refine ⟨i, ?_⟩
      have h1 := congrArg eG hi
      rwa [eG.apply_symm_apply, heG_apply] at h1
  have hs_le : U.ncard + 1 ≤ ecNatSeq ecConst n := by
    rw [hU_ncard]
    exact two_mul_spineHalfLen_add_one_le_of_pos hr1
  have hnot_copy : ¬ (targetCaterpillar n).ContainsCopy D :=
    not_containsCopy_of_twoSided_leaf_obstruction hDec
      (isBalancedAntidirectedTree_iff.mp hcat.1).1
      (by simp) hU_ne hleaf hs_le
  exact ⟨n, D, ecNatSeq ecConst n, U, hodd, hn9, hU_ge4, hDreg, hDvt, hDec, hcat, hU_ne,
    hnonleaf, hleaf, hs_le, hnot_copy⟩

end NonVacuityWitnesses

end Papers.arxiv_2610_02390
