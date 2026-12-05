module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiongxin Yang, "$0/1$-Polytopes with
   Exponentially Small Edge Expansion", arXiv:2608.01870, https://arxiv.org/abs/2608.01870.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01870.EdgeExpansion
public import Papers.arxiv_2608_01870.NetworkMatrix

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Probabilistic Re-Proof, Network-Matrix Description, and Refutation of Mihail–Vazirani

This module completes the formalization of Xiongxin Yang, *$0/1$-Polytopes with Exponentially
Small Edge Expansion* (`arXiv:2608.01870`), under standard Lean axioms:

1. **Probabilistic second proof of  (,
   lines 877–913)**:
   - `componentFinsetV`: finite partition of `V_n` into the cross-layer equivalence classes
     `V_{K, L}` (`K, L ⊆ Fin n`).
   - `componentImbalanceR`: class-imbalance sum
     `R = \sum_{K, L} \min(3^{|K|} 2^{|L|}, 2^{|K|} 3^{|L|}) \le 12^n \beta^n`.
   - `theorem_expansion_via_class_imbalance`: derives `h(G_n) \le 4n R / (12^n - R) \le
     4n \beta^n / (1 - \beta^n)` directly from `lemma_class_imbalance`, together with the
     `2n`-block Hellinger affinity product `hellinger_product_eq_beta_pow` and Bayes
     misclassification bound `bayes_misclassification_bound`.
2. **Sparse network-matrix description of `P_n` (, Section 6,
   line 920)**:
   - `tuVertexSet_eq_generatorSetV` and `polytopeP_eq_tuPolyhedron`: proves `P_n = tuPolyhedron n`,
     identifying `P_n` with the bounded linear inequality system whose constraint matrix `B_n` is
     a directed-path network matrix.
3. **Main theorem (, lines 142–149) and refutations of the Mihail–Vazirani
   conjecture (`lines 133–140, 948`)**:
   - `theorem_main`: constructs the infinite family `(P_n)_{n \ge 1}` of full-dimensional
     `0/1`-polytopes with `\dim(P_n) = 4n + 1 \to \infty` and
     `h(G(P_n)) \le \exp(-c \dim(P_n)) < 1` for all sufficiently large `n`.
   - `not_inversePolyExpansionConjecture` and `not_mihailVaziraniConjecture`: disproves both the
     inverse-polynomial weakening and the original Mihail–Vazirani conjecture (`h(G(P)) \ge 1`),
     including for `0/1`-polytopes defined by network matrices (`not_mihailVazirani_networkMatrix`).

## Main declarations

- `Papers.arxiv_2608_01870.componentFinsetV`,
  `Papers.arxiv_2608_01870.componentImbalanceR`,
  `Papers.arxiv_2608_01870.componentImbalanceR_le`,
  `Papers.arxiv_2608_01870.theorem_expansion_via_class_imbalance`,
  `Papers.arxiv_2608_01870.hellinger_product_eq_beta_pow`,
  `Papers.arxiv_2608_01870.bayes_misclassification_bound`.
- `Papers.arxiv_2608_01870.tuVertexSet_eq_generatorSetV`,
  `Papers.arxiv_2608_01870.polytopeP_eq_tuPolyhedron`.
- `Papers.arxiv_2608_01870.theorem_main`,
  `Papers.arxiv_2608_01870.not_inversePolyExpansionConjecture`,
  `Papers.arxiv_2608_01870.not_mihailVaziraniConjecture`,
  `Papers.arxiv_2608_01870.not_mihailVazirani_networkMatrix`.

## Source correspondence

In `main.tex` (`arXiv:2608.01870`):
- Section 5 (, lines 877–913): `componentFinsetV`,
  `componentImbalanceR`, `componentImbalanceR_le`, `theorem_expansion_via_class_imbalance`,
  `hellinger_product_eq_beta_pow`, `bayes_misclassification_bound`.
- Section 6 (, , lines 920–943):
  `tuVertexSet_eq_generatorSetV`, `polytopeP_eq_tuPolyhedron`.
- Section 1 (, lines 133–149) & Section 6 (line 948):
  `theorem_main`, `not_inversePolyExpansionConjecture`, `not_mihailVaziraniConjecture`,
  `not_mihailVazirani_networkMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Finset Function
open scoped BigOperators

namespace Papers.arxiv_2608_01870

/-! ### 1. Probabilistic Second Proof of  -/

section ProbabilisticProof

/-- Finite subset of `vertexSet (polytopeP n)` corresponding to the cross-layer equivalence
class `V_{K, L} = \{u \in V_n : I(u) = K \land J(u) = L\}`. -/
noncomputable def componentFinsetV (n : ℕ) (K L : Finset (Fin n)) :
    Finset (vertexSet (polytopeP n)) :=
  ((componentLowerFinset n K L).attach.map
    ⟨fun x ↦ ⟨Fin.snoc x.1 0,
        snoc_zero_mem_vertexSet_polytopeP_iff.mpr (mem_componentLowerFinset_iff.mp x.2).1⟩,
      fun _ _ h ↦ Subtype.ext (snoc_zero_inj (congrArg Subtype.val h))⟩).disjUnion
    ((componentUpperFinset n K L).attach.map
      ⟨fun y ↦ ⟨Fin.snoc y.1 1,
          snoc_one_mem_vertexSet_polytopeP_iff.mpr (mem_componentUpperFinset_iff.mp y.2).1⟩,
        fun _ _ h ↦ Subtype.ext (snoc_one_inj (congrArg Subtype.val h))⟩)
    (Finset.disjoint_left.mpr fun _ h0 h1 ↦ by
      simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at h0 h1
      obtain ⟨x, _, hx⟩ := h0
      obtain ⟨y, _, hy⟩ := h1
      exact snoc_zero_ne_snoc_one x y
        ((congrArg Subtype.val hx).trans (congrArg Subtype.val hy).symm))

@[simp]
theorem mem_componentFinsetV_iff {n : ℕ} {K L : Finset (Fin n)} {u : vertexSet (polytopeP n)} :
    u ∈ componentFinsetV n K L ↔ activeFirstGroup n u.1 = K ∧ activeSecondGroup n u.1 = L := by
  simp only [componentFinsetV, Finset.mem_disjUnion, Finset.mem_map, Finset.mem_attach,
    true_and, Subtype.exists, mem_componentLowerFinset_iff, mem_componentUpperFinset_iff]
  constructor
  · rintro (⟨x, ⟨hx, hI, hJ⟩, hu⟩ | ⟨y, ⟨hy, hI, hJ⟩, hu⟩)
    · have hu' : u = ⟨Fin.snoc x 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hx⟩ := hu.symm
      subst hu'
      exact ⟨hI, hJ⟩
    · have hu' : u = ⟨Fin.snoc y 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr hy⟩ := hu.symm
      subst hu'
      exact ⟨hI, hJ⟩
  · rintro ⟨hI, hJ⟩
    rcases mem_vertexSet_polytopeP_cases u.2 with ⟨x, hx, hu_eq⟩ | ⟨y, hy, hu_eq⟩
    · have hu' : u = ⟨Fin.snoc x 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hx⟩ :=
        Subtype.ext hu_eq
      subst hu'
      exact Or.inl ⟨x, ⟨hx, hI, hJ⟩, rfl⟩
    · have hu' : u = ⟨Fin.snoc y 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr hy⟩ :=
        Subtype.ext hu_eq
      subst hu'
      exact Or.inr ⟨y, ⟨hy, hI, hJ⟩, rfl⟩

@[simp]
theorem card_componentFinsetV_inter_lower (n : ℕ) (K L : Finset (Fin n)) :
    (componentFinsetV n K L ∩ lowerLayerFinset n).card = 3 ^ K.card * 2 ^ L.card := by
  have heq : componentFinsetV n K L ∩ lowerLayerFinset n =
      (componentLowerFinset n K L).attach.map
        ⟨fun x ↦ ⟨Fin.snoc x.1 0,
            snoc_zero_mem_vertexSet_polytopeP_iff.mpr (mem_componentLowerFinset_iff.mp x.2).1⟩,
          fun _ _ h ↦ Subtype.ext (snoc_zero_inj (congrArg Subtype.val h))⟩ := by
    ext u
    simp only [Finset.mem_inter, mem_componentFinsetV_iff, mem_lowerLayerFinset_iff,
      Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, mem_componentLowerFinset_iff]
    constructor
    · rintro ⟨⟨hI, hJ⟩, ⟨x, hx, hu⟩⟩
      have hu' : u = ⟨Fin.snoc x 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hx⟩ :=
        Subtype.ext hu
      subst hu'
      exact ⟨x, ⟨hx, hI, hJ⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hI, hJ⟩, rfl⟩
      exact ⟨⟨hI, hJ⟩, ⟨x, hx, rfl⟩⟩
  rw [heq, Finset.card_map, Finset.card_attach, card_componentLowerFinset]

@[simp]
theorem card_componentFinsetV_inter_upper (n : ℕ) (K L : Finset (Fin n)) :
    (componentFinsetV n K L ∩ upperLayerFinset n).card = 2 ^ K.card * 3 ^ L.card := by
  have heq : componentFinsetV n K L ∩ upperLayerFinset n =
      (componentUpperFinset n K L).attach.map
        ⟨fun y ↦ ⟨Fin.snoc y.1 1,
            snoc_one_mem_vertexSet_polytopeP_iff.mpr (mem_componentUpperFinset_iff.mp y.2).1⟩,
          fun _ _ h ↦ Subtype.ext (snoc_one_inj (congrArg Subtype.val h))⟩ := by
    ext u
    simp only [Finset.mem_inter, mem_componentFinsetV_iff, mem_upperLayerFinset_iff,
      Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, mem_componentUpperFinset_iff]
    constructor
    · rintro ⟨⟨hI, hJ⟩, ⟨y, hy, hu⟩⟩
      have hu' : u = ⟨Fin.snoc y 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr hy⟩ :=
        Subtype.ext hu
      subst hu'
      exact ⟨y, ⟨hy, hI, hJ⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hI, hJ⟩, rfl⟩
      exact ⟨⟨hI, hJ⟩, ⟨y, hy, rfl⟩⟩
  rw [heq, Finset.card_map, Finset.card_attach, card_componentUpperFinset]

private lemma sum_pow_finset_card (n : ℕ) (x : ℝ) :
    (∑ K : Finset (Fin n), x ^ K.card) = (1 + x) ^ n := by
  have hfib : (∑ K ∈ (Finset.univ : Finset (Finset (Fin n))), x ^ K.card) =
      ∑ r ∈ Finset.range (n + 1),
        ∑ K ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun K ↦ K.card = r), x ^ r := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
      (fun K _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.card_le_univ K).trans_eq (Fintype.card_fin n))))]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun K hK ↦ ?_
    rw [(Finset.mem_filter.mp hK).2]
  rw [hfib]
  have hcard : ∀ r : ℕ,
      ((Finset.univ : Finset (Finset (Fin n))).filter (fun K ↦ K.card = r)).card = n.choose r := by
    intro r
    have heq : (Finset.univ : Finset (Finset (Fin n))).filter (fun K ↦ K.card = r) =
        (Finset.univ : Finset (Fin n)).powersetCard r := by
      ext K
      simp
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  simp_rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have h := add_pow x 1 n
  simp only [one_pow, mul_one] at h
  calc ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * x ^ r
      = ∑ r ∈ Finset.range (n + 1), x ^ r * (n.choose r : ℝ) :=
        Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    _ = (x + 1) ^ n := h.symm
    _ = (1 + x) ^ n := by ring

/-- Class-imbalance sum `R = \sum_{K, L \subseteq [n]} \min(3^{|K|} 2^{|L|}, 2^{|K|} 3^{|L|})`
from Section 5 (lines 889–896). -/
def componentImbalanceR (n : ℕ) : ℕ :=
  ∑ p : Finset (Fin n) × Finset (Fin n),
    min (3 ^ p.1.card * 2 ^ p.2.card) (2 ^ p.1.card * 3 ^ p.2.card)

/-- Bound `R \le 12^n \beta^n` via `\min\{a, b\} \le \sqrt{ab}` (lines 890–896). -/
theorem componentImbalanceR_le (n : ℕ) :
    (componentImbalanceR n : ℝ) ≤ (12 : ℝ) ^ n * expansionBaseBeta ^ n := by
  have hterm : ∀ p : Finset (Fin n) × Finset (Fin n),
      ((min (3 ^ p.1.card * 2 ^ p.2.card) (2 ^ p.1.card * 3 ^ p.2.card) : ℕ) : ℝ) ≤
        (Real.sqrt 6) ^ p.1.card * (Real.sqrt 6) ^ p.2.card := by
    intro ⟨K, L⟩
    let a : ℝ := (3 : ℝ) ^ K.card * (2 : ℝ) ^ L.card
    let b : ℝ := (2 : ℝ) ^ K.card * (3 : ℝ) ^ L.card
    have ha_nonneg : 0 ≤ a := by positivity
    have hb_nonneg : 0 ≤ b := by positivity
    have hmin_sq : (min a b) ^ 2 ≤ a * b := by
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab, sq]
        exact mul_le_mul_of_nonneg_left hab ha_nonneg
      · rw [min_eq_right hba, sq]
        exact mul_le_mul_of_nonneg_right hba hb_nonneg
    have hab_eq : a * b = ((Real.sqrt 6) ^ K.card * (Real.sqrt 6) ^ L.card) ^ 2 := by
      dsimp [a, b]
      have h6 : (6 : ℝ) = Real.sqrt 6 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      calc ((3 : ℝ) ^ K.card * (2 : ℝ) ^ L.card) * ((2 : ℝ) ^ K.card * (3 : ℝ) ^ L.card)
          = (3 * 2 : ℝ) ^ K.card * (2 * 3 : ℝ) ^ L.card := by
              rw [mul_pow, mul_pow]
              ring
        _ = (6 : ℝ) ^ K.card * (6 : ℝ) ^ L.card := by norm_num
        _ = ((Real.sqrt 6) ^ 2) ^ K.card * ((Real.sqrt 6) ^ 2) ^ L.card := by rw [← h6]
        _ = ((Real.sqrt 6) ^ K.card * (Real.sqrt 6) ^ L.card) ^ 2 := by
              rw [← pow_mul, ← pow_mul, mul_comm 2 K.card, mul_comm 2 L.card, pow_mul, pow_mul]
              ring
    have hsqrt : min a b ≤ (Real.sqrt 6) ^ K.card * (Real.sqrt 6) ^ L.card := by
      calc min a b
          ≤ Real.sqrt (a * b) := Real.le_sqrt_of_sq_le hmin_sq
        _ = Real.sqrt (((Real.sqrt 6) ^ K.card * (Real.sqrt 6) ^ L.card) ^ 2) := by rw [hab_eq]
        _ = (Real.sqrt 6) ^ K.card * (Real.sqrt 6) ^ L.card :=
              Real.sqrt_sq (by positivity)
    have hcast :
        ((min (3 ^ K.card * 2 ^ L.card) (2 ^ K.card * 3 ^ L.card) : ℕ) : ℝ) = min a b := by
      rw [Nat.cast_min]
      push_cast
      rfl
    rw [hcast]
    exact hsqrt
  have hsum_single :
      (∑ K : Finset (Fin n), (Real.sqrt 6) ^ K.card) = (1 + Real.sqrt 6) ^ n :=
    sum_pow_finset_card n (Real.sqrt 6)
  calc (componentImbalanceR n : ℝ)
      = ∑ p : Finset (Fin n) × Finset (Fin n),
          ((min (3 ^ p.1.card * 2 ^ p.2.card) (2 ^ p.1.card * 3 ^ p.2.card) : ℕ) : ℝ) := by
          dsimp [componentImbalanceR]
          push_cast
          rfl
    _ ≤ ∑ p : Finset (Fin n) × Finset (Fin n),
          (Real.sqrt 6) ^ p.1.card * (Real.sqrt 6) ^ p.2.card :=
          Finset.sum_le_sum fun p _ ↦ hterm p
    _ = (∑ K : Finset (Fin n), (Real.sqrt 6) ^ K.card) *
          (∑ L : Finset (Fin n), (Real.sqrt 6) ^ L.card) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    _ = ((1 + Real.sqrt 6) ^ n) ^ 2 := by rw [hsum_single, sq]
    _ = (12 * expansionBaseBeta) ^ n := by
          rw [← hellingerAffinityRho_sq, hellingerAffinityRho_eq, div_pow,
            Real.sq_sqrt (by norm_num), ← pow_mul, mul_comm n 2, pow_mul]
          congr 1
          ring
    _ = (12 : ℝ) ^ n * expansionBaseBeta ^ n := mul_pow _ _ _

/-- **Probabilistic second proof of ** (Section 5, lines 877–903):
applying `lemma_class_imbalance` to the cross-layer equivalence classes `V_{K, L}` yields
`h(G_n) \le 4n R / (12^n - R) \le 4n \beta^n / (1 - \beta^n)` without computing exact profile
boundary counts. -/
theorem theorem_expansion_via_class_imbalance {n : ℕ} (hn : 1 ≤ n)
    [Fintype (vertexSet (polytopeP n))] :
    (polytopeGraph (polytopeP n)).edgeIsoperimetric ≤
      ((4 * n * componentImbalanceR n : ℕ) : ℝ) / ((12 ^ n - componentImbalanceR n : ℕ) : ℝ) ∧
    ((4 * n * componentImbalanceR n : ℕ) : ℝ) / ((12 ^ n - componentImbalanceR n : ℕ) : ℝ) ≤
      4 * (n : ℝ) * expansionBaseBeta ^ n / (1 - expansionBaseBeta ^ n) := by
  classical
  let G := polytopeGraph (polytopeP n)
  have hbeta_pos := expansionBaseBeta_pos
  have hbeta_lt := expansionBaseBeta_lt_one
  have hbeta_pow_lt : expansionBaseBeta ^ n < 1 := pow_lt_one₀ hbeta_pos.le hbeta_lt (by omega)
  have hR_le_real := componentImbalanceR_le n
  have hR_lt_real : (componentImbalanceR n : ℝ) < (12 : ℝ) ^ n := by
    have h12_pos : (0 : ℝ) < (12 : ℝ) ^ n := by positivity
    nlinarith
  have hR_lt : componentImbalanceR n < 12 ^ n := by exact_mod_cast hR_lt_real
  have hdeg0 : ∀ u ∈ lowerLayerFinset n, ((lowerLayerFinset n).filter (G.Adj u)).card ≤ 4 * n := by
    intro u hu0
    have hsub : (lowerLayerFinset n).filter (G.Adj u) ⊆ (sameLayerGraph n).neighborFinset u := by
      intro v hv
      simp only [Finset.mem_filter] at hv
      rw [SimpleGraph.mem_neighborFinset]
      refine ⟨hv.2, ?_⟩
      obtain ⟨x, _, hx⟩ := mem_lowerLayerFinset_iff.mp hu0
      obtain ⟨y, _, hy⟩ := mem_lowerLayerFinset_iff.mp hv.1
      rw [hx, hy]; simp
    calc ((lowerLayerFinset n).filter (G.Adj u)).card
        ≤ ((sameLayerGraph n).neighborFinset u).card := Finset.card_le_card hsub
      _ = (sameLayerGraph n).degree u := SimpleGraph.card_neighborFinset_eq_degree _ _
      _ = 4 * n := degree_sameLayerGraph n u
  have hdeg1 : ∀ u ∈ upperLayerFinset n, ((upperLayerFinset n).filter (G.Adj u)).card ≤ 4 * n := by
    intro u hu1
    have hsub : (upperLayerFinset n).filter (G.Adj u) ⊆ (sameLayerGraph n).neighborFinset u := by
      intro v hv
      simp only [Finset.mem_filter] at hv
      rw [SimpleGraph.mem_neighborFinset]
      refine ⟨hv.2, ?_⟩
      obtain ⟨x, _, hx⟩ := mem_upperLayerFinset_iff.mp hu1
      obtain ⟨y, _, hy⟩ := mem_upperLayerFinset_iff.mp hv.1
      rw [hx, hy]; simp
    calc ((upperLayerFinset n).filter (G.Adj u)).card
        ≤ ((sameLayerGraph n).neighborFinset u).card := Finset.card_le_card hsub
      _ = (sameLayerGraph n).degree u := SimpleGraph.card_neighborFinset_eq_degree _ _
      _ = 4 * n := degree_sameLayerGraph n u
  have hW_disj : ∀ p q : Finset (Fin n) × Finset (Fin n),
      p ≠ q → Disjoint (componentFinsetV n p.1 p.2) (componentFinsetV n q.1 q.2) := by
    intro p q hpq
    rw [Finset.disjoint_left]
    intro u hup huq
    rw [mem_componentFinsetV_iff] at hup huq
    exact hpq (Prod.ext (hup.1.symm.trans huq.1) (hup.2.symm.trans huq.2))
  have hW_cover : ∀ u : vertexSet (polytopeP n),
      ∃ p : Finset (Fin n) × Finset (Fin n), u ∈ componentFinsetV n p.1 p.2 := fun u ↦
    ⟨(activeFirstGroup n u.1, activeSecondGroup n u.1), mem_componentFinsetV_iff.mpr ⟨rfl, rfl⟩⟩
  have hW_cross : ∀ u v : vertexSet (polytopeP n),
      G.Adj u v →
        ((u ∈ lowerLayerFinset n ∧ v ∈ upperLayerFinset n) ∨
          (u ∈ upperLayerFinset n ∧ v ∈ lowerLayerFinset n)) →
        ∃ p : Finset (Fin n) × Finset (Fin n),
          u ∈ componentFinsetV n p.1 p.2 ∧ v ∈ componentFinsetV n p.1 p.2 := by
    intro u v hadj hcross
    have hne_last : u.1 (Fin.last (4 * n)) ≠ v.1 (Fin.last (4 * n)) := by
      rcases hcross with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
      · obtain ⟨x, _, hx⟩ := mem_lowerLayerFinset_iff.mp hu0
        obtain ⟨y, _, hy⟩ := mem_upperLayerFinset_iff.mp hv1
        rw [hx, hy]; simp
      · obtain ⟨x, _, hx⟩ := mem_upperLayerFinset_iff.mp hu1
        obtain ⟨y, _, hy⟩ := mem_lowerLayerFinset_iff.mp hv0
        rw [hx, hy]; simp
    have hcross_adj : (crossLayerGraph n).Adj u v := ⟨hadj, hne_last⟩
    obtain ⟨hI, hJ⟩ := lemma_components_invariant hcross_adj
    refine ⟨(activeFirstGroup n u.1, activeSecondGroup n u.1),
      mem_componentFinsetV_iff.mpr ⟨rfl, rfl⟩,
      mem_componentFinsetV_iff.mpr ⟨hI.symm, hJ.symm⟩⟩
  have hR_eq :
      (∑ p : Finset (Fin n) × Finset (Fin n),
        min (componentFinsetV n p.1 p.2 ∩ lowerLayerFinset n).card
          (componentFinsetV n p.1 p.2 ∩ upperLayerFinset n).card) =
        componentImbalanceR n := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [card_componentFinsetV_inter_lower, card_componentFinsetV_inter_upper]
  have hci := lemma_class_imbalance G (lowerLayerFinset n) (upperLayerFinset n)
    (disjoint_lowerLayerFinset_upperLayerFinset n) (lowerLayerFinset_union_upperLayerFinset n)
    (card_lowerLayerFinset n) (card_upperLayerFinset n) hdeg0 hdeg1
    (fun p : Finset (Fin n) × Finset (Fin n) ↦ componentFinsetV n p.1 p.2)
    hW_disj hW_cover hW_cross (hR_eq.symm ▸ hR_lt)
  rw [hR_eq] at hci
  refine ⟨hci, ?_⟩
  have hsub_cast :
      ((12 ^ n - componentImbalanceR n : ℕ) : ℝ) = (12 : ℝ) ^ n - (componentImbalanceR n : ℝ) := by
    rw [Nat.cast_sub hR_lt.le]
    push_cast
    rfl
  rw [hsub_cast]
  push_cast
  have h12_pos : (0 : ℝ) < (12 : ℝ) ^ n := by positivity
  have hden1 : (0 : ℝ) < (12 : ℝ) ^ n - (componentImbalanceR n : ℝ) := by linarith
  have hden2 : (0 : ℝ) < 1 - expansionBaseBeta ^ n := by linarith
  rw [div_le_div_iff₀ hden1 hden2]
  have hn_nonneg : (0 : ℝ) ≤ 4 * (n : ℝ) := by positivity
  have hR_nonneg : (0 : ℝ) ≤ (componentImbalanceR n : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Product Hellinger affinity across the `2n` independent coordinate blocks equals
`\rho^{2n} = \beta^n` (Section 5, line 911). -/
theorem hellinger_product_eq_beta_pow (n : ℕ) :
    (∑ p : Finset (Fin n) × Finset (Fin n),
      Real.sqrt (((3 ^ p.1.card * 2 ^ p.2.card : ℕ) : ℝ) / (12 : ℝ) ^ n *
        (((2 ^ p.1.card * 3 ^ p.2.card : ℕ) : ℝ) / (12 : ℝ) ^ n))) =
      hellingerAffinityRho ^ (2 * n) ∧
    hellingerAffinityRho ^ (2 * n) = expansionBaseBeta ^ n := by
  have hrho2 : hellingerAffinityRho ^ (2 * n) = expansionBaseBeta ^ n := by
    rw [pow_mul, hellingerAffinityRho_sq]
  refine ⟨?_, hrho2⟩
  have h12_pos : (0 : ℝ) < (12 : ℝ) ^ n := by positivity
  have hterm : ∀ p : Finset (Fin n) × Finset (Fin n),
      Real.sqrt (((3 ^ p.1.card * 2 ^ p.2.card : ℕ) : ℝ) / (12 : ℝ) ^ n *
        (((2 ^ p.1.card * 3 ^ p.2.card : ℕ) : ℝ) / (12 : ℝ) ^ n)) =
        ((Real.sqrt 6) ^ p.1.card * (Real.sqrt 6) ^ p.2.card) / (12 : ℝ) ^ n := by
    intro ⟨K, L⟩
    have h6 : (6 : ℝ) = Real.sqrt 6 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
    have hnum :
        ((3 ^ K.card * 2 ^ L.card : ℕ) : ℝ) * ((2 ^ K.card * 3 ^ L.card : ℕ) : ℝ) =
          ((Real.sqrt 6) ^ K.card * (Real.sqrt 6) ^ L.card) ^ 2 := by
      push_cast
      calc ((3 : ℝ) ^ K.card * (2 : ℝ) ^ L.card) * ((2 : ℝ) ^ K.card * (3 : ℝ) ^ L.card)
          = (3 * 2 : ℝ) ^ K.card * (2 * 3 : ℝ) ^ L.card := by
              rw [mul_pow, mul_pow]
              ring
        _ = (6 : ℝ) ^ K.card * (6 : ℝ) ^ L.card := by norm_num
        _ = ((Real.sqrt 6) ^ 2) ^ K.card * ((Real.sqrt 6) ^ 2) ^ L.card := by rw [← h6]
        _ = ((Real.sqrt 6) ^ K.card * (Real.sqrt 6) ^ L.card) ^ 2 := by
              rw [← pow_mul, ← pow_mul, mul_comm 2 K.card, mul_comm 2 L.card, pow_mul, pow_mul]
              ring
    rw [div_mul_div_comm, Real.sqrt_div (by positivity), hnum,
      Real.sqrt_sq (by positivity), ← sq, Real.sqrt_sq h12_pos.le]
  have hsum_single :
      (∑ K : Finset (Fin n), (Real.sqrt 6) ^ K.card) = (1 + Real.sqrt 6) ^ n :=
    sum_pow_finset_card n (Real.sqrt 6)
  calc (∑ p : Finset (Fin n) × Finset (Fin n),
        Real.sqrt (((3 ^ p.1.card * 2 ^ p.2.card : ℕ) : ℝ) / (12 : ℝ) ^ n *
          (((2 ^ p.1.card * 3 ^ p.2.card : ℕ) : ℝ) / (12 : ℝ) ^ n)))
      = (∑ p : Finset (Fin n) × Finset (Fin n),
          (Real.sqrt 6) ^ p.1.card * (Real.sqrt 6) ^ p.2.card) / (12 : ℝ) ^ n := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun p _ ↦ hterm p
    _ = ((1 + Real.sqrt 6) ^ n) ^ 2 / (12 : ℝ) ^ n := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_single, sq]
    _ = expansionBaseBeta ^ n := by
          rw [← hellingerAffinityRho_sq, hellingerAffinityRho_eq, div_pow,
            Real.sq_sqrt (by norm_num), ← pow_mul, mul_comm n 2, pow_mul, div_pow]
    _ = hellingerAffinityRho ^ (2 * n) := hrho2.symm

/-- Bayes layer-prediction misclassification probability `R / (2 M) \le \beta^n / 2`
(Section 5, line 912). -/
theorem bayes_misclassification_bound (n : ℕ) :
    (componentImbalanceR n : ℝ) / (2 * (12 : ℝ) ^ n) ≤ expansionBaseBeta ^ n / 2 := by
  have hR := componentImbalanceR_le n
  have h12_pos : (0 : ℝ) < (12 : ℝ) ^ n := by positivity
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

end ProbabilisticProof

/-! ### 2. Sparse Network-Matrix Description of `P_n` -/

section NetworkDescription

/-- `tuVertexSet n` coincides with the Cayley-sum vertex set `generatorSetV n` (`V_n`). -/
theorem tuVertexSet_eq_generatorSetV (n : ℕ) :
    tuVertexSet n = generatorSetV n := by
  have hfirst : ∀ (z : Fin (4 * n + 1) → ℝ) (i : Fin n),
      tuFirstBlock z i = block1 n (Fin.init z) i := fun _ _ ↦ rfl
  have hsecond : ∀ (z : Fin (4 * n + 1) → ℝ) (i : Fin n),
      tuSecondBlock z i = block2 n (Fin.init z) i := fun _ _ ↦ rfl
  ext z
  rw [mem_tuVertexSet_iff, generatorSetV_def]
  simp only [hfirst, hsecond, Set.mem_union, Set.mem_image, mem_lowerPointsX_iff,
    mem_upperPointsY_iff]
  constructor
  · rintro (⟨ht0, hC, hD⟩ | ⟨ht1, hD, hC⟩)
    · refine Or.inl ⟨Fin.init z, ⟨hC, hD⟩, ?_⟩
      rw [← ht0, Fin.snoc_init_self]
    · refine Or.inr ⟨Fin.init z, ⟨hD, hC⟩, ?_⟩
      rw [← ht1, Fin.snoc_init_self]
  · rintro (⟨x, ⟨hC, hD⟩, rfl⟩ | ⟨y, ⟨hD, hC⟩, rfl⟩)
    · refine Or.inl ⟨by simp, fun i ↦ ?_, fun i ↦ ?_⟩
      · simpa only [Fin.init_snoc] using hC i
      · simpa only [Fin.init_snoc] using hD i
    · refine Or.inr ⟨by simp, fun i ↦ ?_, fun i ↦ ?_⟩
      · simpa only [Fin.init_snoc] using hD i
      · simpa only [Fin.init_snoc] using hC i

/-- **Sparse network-matrix inequality description**: the
Cayley-sum `0/1`-polytope `P_n` coincides with `tuPolyhedron n`, the bounded linear inequality
system whose coupling matrix `B_n` is a directed-path network matrix. -/
theorem polytopeP_eq_tuPolyhedron (n : ℕ) :
    polytopeP n = tuPolyhedron n := by
  rw [polytopeP_def, cayleySum_def, ← generatorSetV_def, ← tuVertexSet_eq_generatorSetV,
    tuPolyhedron_eq_convexHull_tuVertexSet]

end NetworkDescription

/-! ### 3. Main Theorem and Refutation of Mihail–Vazirani -/

section MainTheoremAndRefutation

/-- **Main Theorem (`thm:main`, lines 142–149)**: there exist a constant `c > 0` and an infinite
sequence of full-dimensional `0/1`-polytopes `(P_n)_{n \ge 1}` in `ℝ^{4n + 1}` with dimensions
`4n + 1 \to \infty` such that, for all sufficiently large `n`,
`h(G(P_n)) \le \exp(-c \dim(P_n))` and `h(G(P_n)) < 1`. -/
theorem theorem_main :
    ∃ c > 0,
      (∀ n : ℕ, 1 ≤ n →
        IsZeroOnePolytope (polytopeP n) ∧ Convex.affineDim (polytopeP n) = 4 * n + 1) ∧
      Filter.Tendsto (fun n : ℕ ↦ 4 * n + 1) Filter.atTop Filter.atTop ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ [Fintype (vertexSet (polytopeP n))],
          (polytopeGraph (polytopeP n)).edgeIsoperimetric ≤
            Real.exp (-c * (Convex.affineDim (polytopeP n) : ℝ)) ∧
          (polytopeGraph (polytopeP n)).edgeIsoperimetric < 1 := by
  obtain ⟨-, ⟨N₁, hlt1⟩, ⟨c, hc_pos, N₂, hexp⟩⟩ := theorem_expansion
  have htend : Filter.Tendsto (fun n : ℕ ↦ 4 * n + 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun n hn ↦ by omega⟩
  refine ⟨c, hc_pos, fun n _ ↦ ⟨isZeroOnePolytope_polytopeP n, lemma_dimension n⟩, htend,
    max N₁ N₂, fun n hn _ ↦ ⟨hexp (le_of_max_le_right hn), hlt1 (le_of_max_le_left hn)⟩⟩

private lemma not_invPolyBound_polytopeP {C : ℝ} (hC_pos : 0 < C) (k : ℕ)
    (hsub : ∀ n : ℕ, 1 ≤ n →
      ∀ [Fintype (vertexSet (polytopeP n))],
        C / (Convex.affineDim (polytopeP n) : ℝ) ^ k ≤
          (polytopeGraph (polytopeP n)).edgeIsoperimetric) : False := by
  obtain ⟨-, -, ⟨c, hc_pos, N₀, hexp⟩⟩ := theorem_expansion
  let M : ℝ := ((k + 1).factorial : ℝ) / (C * c ^ (k + 1)) + 1
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt M
  let n : ℕ := max (max N₀ N₁) 1
  have hn1 : 1 ≤ n := le_of_max_le_right le_rfl
  have hnN₀ : N₀ ≤ n := le_of_max_le_left (le_of_max_le_left le_rfl)
  have hnN₁ : N₁ ≤ n := le_of_max_le_right (le_of_max_le_left le_rfl)
  let _ : Fintype (vertexSet (polytopeP n)) :=
    fintypeVertexSet (isPolytope_polytopeP n)
  have hdim : Convex.affineDim (polytopeP n) = 4 * n + 1 := lemma_dimension n
  have hlow := hsub n hn1
  have hhigh := hexp hnN₀
  rw [hdim] at hlow hhigh
  push_cast at hlow hhigh
  let D : ℝ := 4 * (n : ℝ) + 1
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hD_gt : M < D := by
    have hN₁_real : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN₁
    dsimp [D]
    linarith
  have hchain : C / D ^ k ≤ Real.exp (-c * D) := hlow.trans hhigh
  rw [div_le_iff₀ (by positivity)] at hchain
  have hexp_pos : 0 < Real.exp (c * D) := Real.exp_pos _
  have hexp_mul : Real.exp (-c * D) * Real.exp (c * D) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hC_exp_le : C * Real.exp (c * D) ≤ D ^ k := by
    calc C * Real.exp (c * D)
        ≤ (Real.exp (-c * D) * D ^ k) * Real.exp (c * D) :=
          mul_le_mul_of_nonneg_right hchain hexp_pos.le
      _ = (Real.exp (-c * D) * Real.exp (c * D)) * D ^ k := by ring
      _ = D ^ k := by rw [hexp_mul, one_mul]
  have hterm_le_exp : (c * D) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp (c * D) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := c * D) (by positivity) (k + 2)
    have hmem : k + 1 ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
    exact (Finset.single_le_sum (fun m _ ↦ by positivity) hmem).trans hsum
  have hfact_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
  have hgt_Dk : D ^ k < C * Real.exp (c * D) := by
    have h1 : ((k + 1).factorial : ℝ) < C * c ^ (k + 1) * D := by
      have hM : ((k + 1).factorial : ℝ) / (C * c ^ (k + 1)) < D := by
        dsimp [M] at hD_gt
        linarith
      rw [div_lt_iff₀ (by positivity)] at hM
      linarith
    have h2 : D ^ k * ((k + 1).factorial : ℝ) < C * (c * D) ^ (k + 1) := by
      calc D ^ k * ((k + 1).factorial : ℝ)
          < D ^ k * (C * c ^ (k + 1) * D) := mul_lt_mul_of_pos_left h1 (by positivity)
        _ = C * (c * D) ^ (k + 1) := by
              rw [mul_pow, pow_succ]
              ring
    calc D ^ k
        < C * ((c * D) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
            rw [mul_div_assoc', lt_div_iff₀ hfact_pos]
            exact h2
      _ ≤ C * Real.exp (c * D) := mul_le_mul_of_nonneg_left hterm_le_exp hC_pos.le
  linarith

/-- **Disproof of the inverse-polynomial Mihail–Vazirani conjecture** (Section 1, lines 139–140):
there do not exist `C > 0` and `k \in \mathbb{N}` such that every positive-dimensional
`0/1`-polytope `P` satisfies `h(G(P)) \ge C / \dim(P)^k`. -/
theorem not_inversePolyExpansionConjecture : ¬ InversePolyExpansionConjecture := by
  rintro ⟨C, hC_pos, k, hbound⟩
  refine not_invPolyBound_polytopeP hC_pos k fun n hn _ ↦ ?_
  have hdim : Convex.affineDim (polytopeP n) = 4 * n + 1 := lemma_dimension n
  have hdim_ge1 : (1 : ℕ) ≤ Convex.affineDim (polytopeP n) := by omega
  exact hbound (4 * n + 1) (polytopeP n) (isZeroOnePolytope_polytopeP n) hdim_ge1

/-- **Refutation of the Mihail–Vazirani conjecture** (Abstract & Section 1, lines 105–106,
133–135): there exists a positive-dimensional `0/1`-polytope `P` with `h(G(P)) < 1`. -/
theorem not_mihailVaziraniConjecture : ¬ MihailVaziraniConjecture :=
  fun h ↦ not_inversePolyExpansionConjecture h.inversePolyExpansionConjecture

/-- **Network-matrix refutation** (Section 6, line 948): even within the class of `0/1`-polytopes
defined by totally unimodular directed-path network matrices (`tuPolyhedron n`), there is no
universal inverse-polynomial lower bound on the edge expansion of the `1`-skeleton. -/
theorem not_mihailVazirani_networkMatrix :
    ¬ (∃ C : ℝ, 0 < C ∧ ∃ k : ℕ,
        ∀ n : ℕ, 1 ≤ n →
          ∀ [Fintype (vertexSet (tuPolyhedron n))],
            C / (Convex.affineDim (tuPolyhedron n) : ℝ) ^ k ≤
              (polytopeGraph (tuPolyhedron n)).edgeIsoperimetric) := by
  rintro ⟨C, hC, k, hbound⟩
  refine not_invPolyBound_polytopeP hC k fun n hn inst ↦ ?_
  revert inst
  rw [polytopeP_eq_tuPolyhedron n]
  intro inst
  exact hbound n hn

end MainTheoremAndRefutation

end Papers.arxiv_2608_01870
