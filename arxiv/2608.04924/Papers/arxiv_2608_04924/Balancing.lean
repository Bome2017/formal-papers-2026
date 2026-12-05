module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Draisma, Linda Hoyer, Irem Portakal,
   "On the dimensions of correlated equilibrium polytopes of generic games", arXiv:2608.04924,
   https://arxiv.org/abs/2608.04924. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04924.Basic
public import Papers.arxiv_2608_04924.Subgames

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Best-Response Regions, Balanced Equilibria, and `PropositionBalancing`

Formalizes the best-response regions $\mathcal{C}^{X^{(i)}}_k$, the best-response remark for
product mixed strategies, balanced correlated equilibria, and the local balancing perturbation
theorem (`PropositionBalancing`) from Section 3 of Jan Draisma, Linda Hoyer, and Irem Portakal,
*"On the dimensions of correlated equilibrium polytopes of generic games"* (`arXiv:2608.04924`,
CC BY 4.0).

## Main declarations

- `Papers.arxiv_2608_04924.bestResponseRegion`,
  `Papers.arxiv_2608_04924.sliceCond_mem_bestResponseRegion_of_mem_correlatedPolytope`,
  `Papers.arxiv_2608_04924.otherProductTensor`,
  `Papers.arxiv_2608_04924.otherProductTensor_mem_bestResponseRegion_iff`,
  `Papers.arxiv_2608_04924.otherProductTensor_mem_bestResponseRegion_iff_mixedPayoff`:
  the best-response regions $\mathcal{C}^{X^{(i)}}_k$, normalization of $P_G$ slices into
  $\mathcal{C}^{X^{(i)}}_k \cup \{0\}$, and the Nash best-response characterization.
- `Papers.arxiv_2608_04924.IsBalanced`,
  `Papers.arxiv_2608_04924.isBalanced_iff_full`,
  `Papers.arxiv_2608_04924.isBalanced_iff_incentive_pos`,
  `Papers.arxiv_2608_04924.totallyMixedNash_isBalanced`:
  balanced correlated equilibria, strict-incentive equivalence, and totally mixed Nash equilibria.
- `Papers.arxiv_2608_04924.propositionBalancing`:
  arbitrary small payoff perturbations balancing any $p \in P_G$ (`PropositionBalancing`).

## Source correspondence

In `arXiv_version.tex`:
- Section 3 (Definition of $\mathcal{C}^{X^{(i)}}_k$ and $\pi_{-i,k}$, lines 280–292):
  `bestResponseRegion`, `sliceCond_mem_bestResponseRegion_of_mem_correlatedPolytope`.
- Section 3 (Remark on best-response interpretation, lines 295–300):
  `otherProductTensor`, `otherProductTensor_mem_bestResponseRegion_iff`,
  `otherProductTensor_mem_bestResponseRegion_iff_mixedPayoff`.
- Section 3 (Definition of balancedness, lines 303–316):
  `IsBalanced`, `isBalanced_iff_full`, `isBalanced_iff_incentive_pos`,
  `totallyMixedNash_isBalanced`.
- Section 3 (`\label{PropositionBalancing}`, lines 341–411):
  `propositionBalancing`.

## Formalization Notes

- None in this module.
-/

public section

namespace Papers.arxiv_2608_04924

open scoped BigOperators

section BestResponseAndBalancing

/-- Best-response region $\mathcal{C}^{X^{(i)}}_k \subseteq \Delta_{D/d_i - 1}$ consisting of
other-player distributions on which strategy `k` of player `i` is optimal. -/
def bestResponseRegion {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) (i : ι) (k : S i) :
    Set (OtherStrategies S i → ℝ) :=
  {q ∈ simplexWeights (OtherStrategies S i) | ∀ l : S i, 0 ≤ incentiveForm X i k l q}

theorem bestResponseRegion_def {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) (i : ι) (k : S i) :
    bestResponseRegion X i k =
      {q ∈ simplexWeights (OtherStrategies S i) | ∀ l : S i, 0 ≤ incentiveForm X i k l q} := by
  rfl

@[simp]
theorem mem_bestResponseRegion_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {X : ι → (∀ j, S j) → ℝ} {i : ι} {k : S i}
    {q : OtherStrategies S i → ℝ} :
    q ∈ bestResponseRegion X i k ↔
      q ∈ simplexWeights (OtherStrategies S i) ∧ ∀ l : S i, 0 ≤ incentiveForm X i k l q := by
  rfl

theorem zero_notMem_bestResponseRegion {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) (i : ι) (k : S i) :
    (0 : OtherStrategies S i → ℝ) ∉ bestResponseRegion X i k :=
  fun h ↦ zero_notMem_simplexWeights (OtherStrategies S i) h.1

theorem convex_bestResponseRegion {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) (i : ι) (k : S i) :
    Convex ℝ (bestResponseRegion X i k) := by
  have heq : bestResponseRegion X i k =
      simplexWeights (OtherStrategies S i) ∩ {q | ∀ l : S i, 0 ≤ incentiveForm X i k l q} := by
    rfl
  rw [heq]
  refine (convex_simplexWeights (OtherStrategies S i)).inter ?_
  intro q₁ hq₁ q₂ hq₂ a b ha hb _ l
  change 0 ≤ incentiveForm X i k l (a • q₁ + b • q₂)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hq₁ l)) (mul_nonneg hb (hq₂ l))

theorem isClosed_bestResponseRegion {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) (i : ι) (k : S i) :
    IsClosed (bestResponseRegion X i k) := by
  classical
  have heq : bestResponseRegion X i k =
      simplexWeights (OtherStrategies S i) ∩
        ⋂ l : S i, {q | 0 ≤ incentiveForm X i k l q} := by
    ext q
    simp [mem_bestResponseRegion_iff]
  rw [heq]
  refine (isClosed_simplexWeights (OtherStrategies S i)).inter (isClosed_iInter fun l ↦ ?_)
  have hcont : Continuous (fun q : OtherStrategies S i → ℝ ↦ incentiveForm X i k l q) := by
    simp_rw [incentiveForm_apply]
    have hsum : ∀ s : Finset (OtherStrategies S i),
        Continuous (fun q : OtherStrategies S i → ℝ ↦
          ∑ a ∈ s, (X i (combineAction i k a) - X i (combineAction i l a)) * q a) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_const.mul (continuous_apply a)).add ih
    exact hsum Finset.univ
  exact isClosed_Ici.preimage hcont

theorem isCompact_bestResponseRegion {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) (i : ι) (k : S i) :
    IsCompact (bestResponseRegion X i k) :=
  (isCompact_simplexWeights (OtherStrategies S i)).of_isClosed_subset
    (isClosed_bestResponseRegion X i k) (fun _ h ↦ h.1)

theorem sliceCond_mem_bestResponseRegion_of_mem_correlatedPolytope {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)] {X : ι → (∀ j, S j) → ℝ}
    {p : (∀ j, S j) → ℝ} (hp : p ∈ correlatedPolytope X) {i : ι} {k : S i}
    (hk : tensorSlice p i k ≠ 0) :
    sliceCond p i k ∈ bestResponseRegion X i k := by
  have hnn : ∀ a, 0 ≤ p a := (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hp).1).1
  exact ⟨sliceCond_mem_simplexWeights hnn hk,
    sliceCond_incentive_nonneg_of_mem_correlatedPolytope hp hk⟩

theorem sliceCond_mem_bestResponseRegion_union_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] {X : ι → (∀ j, S j) → ℝ} {p : (∀ j, S j) → ℝ}
    (hp : p ∈ correlatedPolytope X) (i : ι) (k : S i) :
    sliceCond p i k ∈ bestResponseRegion X i k ∪ {0} := by
  by_cases hk : tensorSlice p i k = 0
  · exact Or.inr (sliceCond_of_slice_eq_zero hk)
  · exact Or.inl (sliceCond_mem_bestResponseRegion_of_mem_correlatedPolytope hp hk)

/-- Product distribution $\bigotimes_{j \ne i} x^{(j)}$ on `OtherStrategies S i`. -/
def otherProductTensor {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} {i : ι}
    (x : ∀ j : {j : ι // j ≠ i}, S j.1 → ℝ) : OtherStrategies S i → ℝ :=
  fun a ↦ ∏ j, x j (a j)

theorem otherProductTensor_def {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} {i : ι}
    (x : ∀ j : {j : ι // j ≠ i}, S j.1 → ℝ) :
    otherProductTensor x = fun a ↦ ∏ j, x j (a j) := by
  rfl

@[simp]
theorem otherProductTensor_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} {i : ι}
    (x : ∀ j : {j : ι // j ≠ i}, S j.1 → ℝ) (a : OtherStrategies S i) :
    otherProductTensor x a = ∏ j, x j (a j) := by
  rfl

theorem otherProductTensor_mem_simplexWeights {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Finite (S i)] {i : ι}
    {x : ∀ j : {j : ι // j ≠ i}, S j.1 → ℝ} (hx : ∀ j, x j ∈ simplexWeights (S j.1)) :
    otherProductTensor x ∈ simplexWeights (OtherStrategies S i) := by
  classical
  have : ∀ i, Fintype (S i) := fun i ↦ Fintype.ofFinite (S i)
  rw [mem_simplexWeights_iff]
  refine ⟨fun a ↦ Finset.prod_nonneg fun j _ ↦ (mem_simplexWeights_iff.mp (hx j)).1 (a j), ?_⟩
  rw [otherProductTensor_def,
    ← Fintype.prod_sum (fun (j : {j : ι // j ≠ i}) (s : S j.1) ↦ x j s)]
  exact Finset.prod_eq_one fun j _ ↦ (mem_simplexWeights_iff.mp (hx j)).2

/-- **Remark (Section 3)**: `⨂_{j ≠ i} x^{(j)} ∈ C^{X^{(i)}}_k` iff pure strategy `k` maximizes
player `i`'s expected payoff against the other players' mixed strategies `x^{(j)}`. -/
theorem otherProductTensor_mem_bestResponseRegion_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) (i : ι) (k : S i)
    {x : ∀ j : {j : ι // j ≠ i}, S j.1 → ℝ} (hx : ∀ j, x j ∈ simplexWeights (S j.1)) :
    otherProductTensor x ∈ bestResponseRegion X i k ↔
      ∀ l : S i, ∑ a : OtherStrategies S i,
          X i (combineAction i l a) * otherProductTensor x a ≤
        ∑ a : OtherStrategies S i,
          X i (combineAction i k a) * otherProductTensor x a := by
  rw [mem_bestResponseRegion_iff, and_iff_right (otherProductTensor_mem_simplexWeights hx)]
  refine forall_congr' fun l ↦ ?_
  simp only [incentiveForm_apply, sub_mul, Finset.sum_sub_distrib, sub_nonneg]

theorem otherProductTensor_mem_bestResponseRegion_iff_mixedPayoff {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) (i : ι)
    (k : S i) (σ : ∀ j, Convexity.StdSimplex ℝ (S j)) :
    otherProductTensor (fun j : {j : ι // j ≠ i} ↦ (⇑(σ j.1).weights : S j.1 → ℝ)) ∈
        bestResponseRegion X i k ↔
      ∀ σ' : Convexity.StdSimplex ℝ (S i),
        GameTheory.mixedPayoff X i (Function.update σ i σ') ≤
          GameTheory.mixedPayoff X i (Function.update σ i (.single k)) := by
  classical
  have hx : ∀ j : {j : ι // j ≠ i}, (⇑(σ j.1).weights : S j.1 → ℝ) ∈ simplexWeights (S j.1) :=
    fun j ↦ simplexWeights_def (S j.1) ▸ ⟨σ j.1, rfl⟩
  rw [otherProductTensor_mem_bestResponseRegion_iff X i k hx]
  have hpayoff : ∀ σ' : Convexity.StdSimplex ℝ (S i),
      GameTheory.mixedPayoff X i (Function.update σ i σ') =
        ∑ l : S i, (σ'.weights l) * ∑ a : OtherStrategies S i,
          X i (combineAction i l a) *
            otherProductTensor (fun j : {j : ι // j ≠ i} ↦ ⇑(σ j.1).weights) a := by
    intro σ'
    rw [GameTheory.mixedPayoff_apply]
    rw [← Fintype.sum_equiv (actionEquiv S i)
      (fun p : S i × OtherStrategies S i ↦
        (∏ j, (Function.update σ i σ' j).weights (combineAction i p.1 p.2 j)) *
          X i (combineAction i p.1 p.2))
      (fun a : ∀ j, S j ↦
        (∏ j, (Function.update σ i σ' j).weights (a j)) * X i a)
      (fun p ↦ by rw [actionEquiv_apply])]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
      combineAction_self, otherProductTensor_apply]
    have hprod :
        ∏ j ∈ Finset.univ.erase i, (Function.update σ i σ' j).weights (combineAction i l a j) =
          ∏ j : {j : ι // j ≠ i}, (σ j.1).weights (a j) := by
      refine Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
        (fun j hj ↦ by
          have hne := (Finset.mem_erase.mp hj).1
          rw [Function.update_of_ne hne, combineAction_ne i l a hne])
    rw [hprod]
    ring
  have hsingle : ∀ l : S i,
      GameTheory.mixedPayoff X i (Function.update σ i (.single l)) =
        ∑ a : OtherStrategies S i,
          X i (combineAction i l a) *
            otherProductTensor (fun j : {j : ι // j ≠ i} ↦ ⇑(σ j.1).weights) a := by
    intro l
    rw [hpayoff (.single l), Finset.sum_eq_single l]
    · simp [Convexity.StdSimplex.weights_single]
    · intro m _ hm
      simp [Convexity.StdSimplex.weights_single, Finsupp.single_eq_of_ne hm]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  constructor
  · intro h σ'
    rw [hpayoff σ', hsingle k]
    have hsum1 : ∑ l : S i, σ'.weights l = 1 :=
      (mem_simplexWeights_iff.mp (simplexWeights_def (S i) ▸ ⟨σ', rfl⟩)).2
    have hnn : ∀ l : S i, 0 ≤ σ'.weights l :=
      (mem_simplexWeights_iff.mp (simplexWeights_def (S i) ▸ ⟨σ', rfl⟩)).1
    calc ∑ l : S i, σ'.weights l * ∑ a,
            X i (combineAction i l a) *
              otherProductTensor (fun j ↦ ⇑(σ j.1).weights) a
        ≤ ∑ l : S i, σ'.weights l * ∑ a,
            X i (combineAction i k a) *
              otherProductTensor (fun j ↦ ⇑(σ j.1).weights) a :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (h l) (hnn l)
      _ = (∑ l : S i, σ'.weights l) * ∑ a,
            X i (combineAction i k a) *
              otherProductTensor (fun j ↦ ⇑(σ j.1).weights) a :=
          (Finset.sum_mul Finset.univ _ _).symm
      _ = _ := by rw [hsum1, one_mul]
  · intro h l
    simpa [hsingle l, hsingle k] using h (.single l)

/-- **Definition (Section 3)**: `p ∈ P_G` is **balanced** for `X` if for all `i` and `k, l : S i`,
$\pi_{-i,k}(p) \in \mathcal{C}^{X^{(i)}}_\ell \implies \pi_{-i,k}(p) = \pi_{-i,\ell}(p)$. -/
def IsBalanced {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
    (X : ι → (∀ j, S j) → ℝ) (p : (∀ j, S j) → ℝ) : Prop :=
  p ∈ correlatedPolytope X ∧
    ∀ i (k l : S i), sliceCond p i k ∈ bestResponseRegion X i l →
      sliceCond p i k = sliceCond p i l

theorem isBalanced_def {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) (p : (∀ j, S j) → ℝ) :
    IsBalanced X p =
      (p ∈ correlatedPolytope X ∧
        ∀ i (k l : S i), sliceCond p i k ∈ bestResponseRegion X i l →
          sliceCond p i k = sliceCond p i l) := by
  rfl

theorem isBalanced_iff_full {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {X : ι → (∀ j, S j) → ℝ} {p : (∀ j, S j) → ℝ} :
    IsBalanced X p ↔
      p ∈ correlatedPolytope X ∧
        ∀ i (k l : S i), sliceCond p i k ∈ bestResponseRegion X i l →
          sliceCond p i k = sliceCond p i l ∧
            sliceCond p i k ∈ bestResponseRegion X i k ∩ bestResponseRegion X i l := by
  refine ⟨fun ⟨hp, hb⟩ ↦ ⟨hp, fun i k l hl ↦ ?_⟩,
    fun ⟨hp, hb⟩ ↦ ⟨hp, fun i k l hl ↦ (hb i k l hl).1⟩⟩
  have hne : tensorSlice p i k ≠ 0 := fun h0 ↦
    zero_notMem_bestResponseRegion X i l (sliceCond_of_slice_eq_zero h0 ▸ hl)
  exact ⟨hb i k l hl, sliceCond_mem_bestResponseRegion_of_mem_correlatedPolytope hp hne, hl⟩

/-- Balancedness is equivalent to strict positivity of `H^{X^{(i)}}_{k,l}(p_{-i,k})` whenever
`p_{-i,k} ≠ 0` and `π_{-i,k}(p) ≠ π_{-i,l}(p)`. -/
theorem isBalanced_iff_incentive_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {X : ι → (∀ j, S j) → ℝ} {p : (∀ j, S j) → ℝ}
    (hp : p ∈ correlatedPolytope X) :
    IsBalanced X p ↔
      ∀ i (k l : S i), tensorSlice p i k ≠ 0 → sliceCond p i k ≠ sliceCond p i l →
        0 < incentiveForm X i k l (tensorSlice p i k) := by
  have hp' := mem_correlatedPolytope_iff.mp hp
  have hp_nn : ∀ a, 0 ≤ p a := (mem_simplexWeights_iff.mp hp'.1).1
  have hmem_iff : ∀ i (k l : S i), tensorSlice p i k ≠ 0 →
      (sliceCond p i k ∈ bestResponseRegion X i l ↔
        incentiveForm X i k l (tensorSlice p i k) = 0) := by
    intro i k l hk
    have hsk : 0 < ∑ b : OtherStrategies S i, tensorSlice p i k b :=
      (sum_tensorSlice_pos_iff hp_nn i k).mpr hk
    constructor
    · intro hmem
      have h1 : 0 ≤ incentiveForm X i k l (sliceCond p i k) :=
        sliceCond_incentive_nonneg_of_mem_correlatedPolytope hp hk l
      have h2 : 0 ≤ incentiveForm X i l k (sliceCond p i k) := hmem.2 k
      rw [incentiveForm_neg] at h2
      have h0 : incentiveForm X i k l (sliceCond p i k) = 0 := by linarith
      rw [sliceCond_of_slice_ne_zero hp_nn hk, map_smul, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hsk.ne')
    · intro h0
      refine ⟨sliceCond_mem_simplexWeights hp_nn hk, fun m ↦ ?_⟩
      have hm : 0 ≤ incentiveForm X i k m (sliceCond p i k) :=
        sliceCond_incentive_nonneg_of_mem_correlatedPolytope hp hk m
      have hkl : incentiveForm X i k l (sliceCond p i k) = 0 := by
        rw [sliceCond_of_slice_ne_zero hp_nn hk, map_smul, smul_eq_mul, h0, mul_zero]
      have hadd := incentiveForm_add X i k l m (sliceCond p i k)
      linarith
  constructor
  · intro ⟨_, hb⟩ i k l hk hneq
    refine lt_of_le_of_ne (hp'.2 i k l) (Ne.symm fun h0 ↦ hneq ?_)
    exact hb i k l ((hmem_iff i k l hk).mpr h0)
  · intro hpos
    refine ⟨hp, fun i k l hl ↦ ?_⟩
    have hk : tensorSlice p i k ≠ 0 := fun h0 ↦
      zero_notMem_bestResponseRegion X i l (sliceCond_of_slice_eq_zero h0 ▸ hl)
    by_contra hneq
    have h0 := (hmem_iff i k l hk).mp hl
    exact (hpos i k l hk hneq).ne' h0

/-- Every totally mixed Nash equilibrium of `X` induces a balanced correlated equilibrium. -/
theorem totallyMixedNash_isBalanced {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {X : ι → (∀ j, S j) → ℝ}
    {σ : ∀ i, Convexity.StdSimplex ℝ (S i)}
    (hNash : GameTheory.IsMixedNashEquilibrium X σ)
    (hmix : ∀ i (k : S i), 0 < (σ i).weights k) :
    IsBalanced X (productTensor fun i ↦ (⇑(σ i).weights : S i → ℝ)) := by
  let p : (∀ j, S j) → ℝ := productTensor fun i ↦ (⇑(σ i).weights : S i → ℝ)
  have hp : p ∈ correlatedPolytope X :=
    isMixedNashEquilibrium_iff_productTensor_mem_correlatedPolytope.mp hNash
  refine ⟨hp, fun i k l _ ↦ ?_⟩
  have hp_nn : ∀ a, 0 ≤ p a := (mem_simplexWeights_iff.mp (mem_correlatedPolytope_iff.mp hp).1).1
  have hslice_pos : ∀ m : S i, tensorSlice p i m ≠ 0 := fun m hm ↦ by
    have hsum : ∑ a : OtherStrategies S i, tensorSlice p i m a = (σ i).weights m :=
      sum_tensorSlice_productTensor
        (fun j ↦ (mem_simplexWeights_iff.mp (simplexWeights_def (S j) ▸ ⟨σ j, rfl⟩)).2) i m
    have := congr_arg (Finset.sum Finset.univ) hm
    simp only [Pi.zero_apply, Finset.sum_const_zero] at this
    linarith [hmix i m, this]
  refine (sliceCond_eq_iff_exists_pos_smul hp_nn (hslice_pos k) (hslice_pos l)).mpr ?_
  refine ⟨(σ i).weights k / (σ i).weights l, div_pos (hmix i k) (hmix i l), ?_⟩
  ext a
  simp only [p, tensorSlice_productTensor, Pi.smul_apply, smul_eq_mul]
  field_simp [(hmix i l).ne']

/-- Given a finite nonempty subset `W ⊆ Δ_{α - 1}`, separates the norm-maximizing element
`w₁ ∈ W` from all other elements of `W` by a linear functional `t ↦ ∑ a, v a * t a`. -/
private lemma exists_separating_linear_of_finite_simplex {α : Type*} [Fintype α]
    (W : Finset (α → ℝ)) (hW : ∀ w ∈ W, ∑ a, w a = 1) (hW_ne : W.Nonempty) :
    ∃ w₁ ∈ W, ∃ v : α → ℝ,
      (0 < ∑ a, v a * w₁ a) ∧ ∀ w ∈ W, w ≠ w₁ → ∑ a, v a * w a < 0 := by
  classical
  let normSq (w : α → ℝ) : ℝ := ∑ a, w a * w a
  obtain ⟨w₁, hw₁_mem, hw₁_max⟩ := W.exists_max_image normSq hW_ne
  have hgap_pos : ∀ w ∈ W, w ≠ w₁ → 0 < normSq w₁ - ∑ a, w₁ a * w a := by
    intro w hw hne
    have hex : ∃ a₀, w₁ a₀ ≠ w a₀ := by
      by_contra hall
      push Not at hall
      exact hne (funext fun a ↦ (hall a).symm)
    obtain ⟨a₀, ha₀⟩ := hex
    have hsq_pos : 0 < ∑ a, (w₁ a - w a) ^ 2 :=
      Finset.sum_pos' (fun a _ ↦ sq_nonneg _)
        ⟨a₀, Finset.mem_univ a₀, sq_pos_iff.mpr (sub_ne_zero.mpr ha₀)⟩
    have hid : ∑ a, (w₁ a - w a) ^ 2 = normSq w₁ + normSq w - 2 * ∑ a, w₁ a * w a := by
      have hpt : ∀ a : α, (w₁ a - w a) ^ 2 = w₁ a * w₁ a + w a * w a - 2 * (w₁ a * w a) :=
        fun a ↦ by ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    have hle : normSq w ≤ normSq w₁ := hw₁_max w hw
    linarith
  let rest : Finset (α → ℝ) := W.erase w₁
  let gap : ℝ :=
    if h : rest.Nonempty then rest.inf' h (fun w ↦ normSq w₁ - ∑ a, w₁ a * w a) else 1
  have hgap : 0 < gap := by
    dsimp [gap]
    split_ifs with hr
    · rw [Finset.lt_inf'_iff]
      intro w hw
      exact hgap_pos w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw)
    · exact zero_lt_one
  have hgap_le : ∀ w ∈ W, w ≠ w₁ → gap ≤ normSq w₁ - ∑ a, w₁ a * w a := by
    intro w hw hne
    have hmem : w ∈ rest := Finset.mem_erase.mpr ⟨hne, hw⟩
    dsimp [gap]
    split_ifs with hr
    · exact Finset.inf'_le _ hmem
    · exact absurd ⟨w, hmem⟩ hr
  let c : ℝ := normSq w₁ - gap / 2
  refine ⟨w₁, hw₁_mem, fun a ↦ w₁ a - c, ?_, fun w hw hne ↦ ?_⟩
  · have hsum1 := hW w₁ hw₁_mem
    have hev : ∑ a, (w₁ a - c) * w₁ a = normSq w₁ - c * ∑ a, w₁ a := by
      simp only [normSq, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hev, hsum1, mul_one]
    dsimp [c]
    linarith
  · have hsum := hW w hw
    have hev : ∑ a, (w₁ a - c) * w a = (∑ a, w₁ a * w a) - c * ∑ a, w a := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hev, hsum, mul_one]
    have hg := hgap_le w hw hne
    dsimp [c]
    linarith

/-- Single-player induction step for `propositionBalancing`: perturbs player `i`'s payoff
tensor `Y₀ : (∀ j, S j) → ℝ` within `ε` so all nonzero slices of `p` in direction `i`
satisfy strict incentive inequalities against distinct conditional slices. -/
private lemma balance_player_step {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (p : (∀ j, S j) → ℝ)
    (hp_nn : ∀ a, 0 ≤ p a) (i : ι) :
    ∀ (m : ℕ) (W : Finset (OtherStrategies S i → ℝ)), W.card = m →
      (∀ w ∈ W, w ∈ simplexWeights (OtherStrategies S i)) →
      ∀ (Y₀ : (∀ j, S j) → ℝ) (ε : ℝ), 0 < ε →
        (∀ k l : S i, 0 ≤ ∑ a, (Y₀ (combineAction i k a) - Y₀ (combineAction i l a)) *
          tensorSlice p i k a) →
        (∀ k l : S i, tensorSlice p i k ≠ 0 → sliceCond p i k ∉ W →
          sliceCond p i k ≠ sliceCond p i l →
          0 < ∑ a, (Y₀ (combineAction i k a) - Y₀ (combineAction i l a)) *
            tensorSlice p i k a) →
        ∃ Y₁ : (∀ j, S j) → ℝ, (∀ a, |Y₁ a - Y₀ a| < ε) ∧
          (∀ k l : S i, 0 ≤ ∑ a, (Y₁ (combineAction i k a) - Y₁ (combineAction i l a)) *
            tensorSlice p i k a) ∧
          (∀ k l : S i, tensorSlice p i k ≠ 0 → sliceCond p i k ≠ sliceCond p i l →
            0 < ∑ a, (Y₁ (combineAction i k a) - Y₁ (combineAction i l a)) *
              tensorSlice p i k a) := by
  classical
  intro m
  induction m with
  | zero =>
    intro W hcard _ Y₀ ε hε hge hstrict
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    refine ⟨Y₀, fun a ↦ by simpa using hε, hge, fun k l hk hne ↦ hstrict k l hk (by simp) hne⟩
  | succ m ih =>
    intro W hcard hW Y₀ ε hε hge hstrict
    have hW_ne : W.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.succ_pos m)
    obtain ⟨w₁, hw₁_mem, v, hv_pos, hv_neg⟩ :=
      exists_separating_linear_of_finite_simplex W
        (fun w hw ↦ (mem_simplexWeights_iff.mp (hW w hw)).2) hW_ne
    let hv_lin (k : S i) : ℝ := ∑ a, v a * tensorSlice p i k a
    have hv_k_pos : ∀ k : S i, sliceCond p i k = w₁ → 0 < hv_lin k := by
      intro k hk
      have hne : tensorSlice p i k ≠ 0 := fun h0 ↦ by
        have h0' := sliceCond_of_slice_eq_zero h0
        rw [hk] at h0'
        exact zero_notMem_simplexWeights (OtherStrategies S i) (h0' ▸ hW w₁ hw₁_mem)
      have hsk : 0 < ∑ b, tensorSlice p i k b := (sum_tensorSlice_pos_iff hp_nn i k).mpr hne
      have heq : hv_lin k = (∑ b, tensorSlice p i k b) * ∑ a, v a * sliceCond p i k a := by
        dsimp [hv_lin]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hs := congr_fun (sum_slice_smul_sliceCond hp_nn i k) a
        simp only [Pi.smul_apply, smul_eq_mul] at hs
        rw [← hs]
        ring
      rw [heq, hk]
      exact mul_pos hsk hv_pos
    have hv_k_neg : ∀ k : S i, tensorSlice p i k ≠ 0 → sliceCond p i k ∈ W →
        sliceCond p i k ≠ w₁ → hv_lin k < 0 := by
      intro k hk hmem hne
      have hsk : 0 < ∑ b, tensorSlice p i k b := (sum_tensorSlice_pos_iff hp_nn i k).mpr hk
      have heq : hv_lin k = (∑ b, tensorSlice p i k b) * ∑ a, v a * sliceCond p i k a := by
        dsimp [hv_lin]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hs := congr_fun (sum_slice_smul_sliceCond hp_nn i k) a
        simp only [Pi.smul_apply, smul_eq_mul] at hs
        rw [← hs]
        ring
      rw [heq]
      exact mul_neg_of_pos_of_neg hsk (hv_neg _ hmem hne)
    let H (Y : (∀ j, S j) → ℝ) (k l : S i) : ℝ :=
      ∑ a, (Y (combineAction i k a) - Y (combineAction i l a)) * tensorSlice p i k a
    let bound : ℝ :=
      1 + (∑ a : OtherStrategies S i, |v a|) / (ε / 2) +
        ∑ k : S i, ∑ l : S i,
          if 0 < H Y₀ k l then (|hv_lin k| + 1) / H Y₀ k l else 0
    have hbound_ge : 1 ≤ bound := by
      have h1 : 0 ≤ (∑ a : OtherStrategies S i, |v a|) / (ε / 2) :=
        div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
      have h2 : 0 ≤ ∑ k : S i, ∑ l : S i,
          if 0 < H Y₀ k l then (|hv_lin k| + 1) / H Y₀ k l else 0 := by
        refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ ?_
        split_ifs with h
        · positivity
        · exact le_rfl
      dsimp [bound]
      linarith
    have hbound_pos : 0 < bound := lt_of_lt_of_le zero_lt_one hbound_ge
    let δ : ℝ := bound⁻¹
    have hδ_pos : 0 < δ := inv_pos.mpr hbound_pos
    let Y' : (∀ j, S j) → ℝ := fun a ↦
      if sliceCond p i (a i) = w₁ then Y₀ a + δ * v (fun j ↦ a j.1) else Y₀ a
    have hY'_close : ∀ a, |Y' a - Y₀ a| < ε / 2 := by
      intro a
      dsimp [Y']
      split_ifs with ha
      · rw [add_sub_cancel_left, abs_mul, abs_of_pos hδ_pos]
        have hle : |v (fun j ↦ a j.1)| ≤ ∑ b : OtherStrategies S i, |v b| :=
          Finset.single_le_sum (f := fun b : OtherStrategies S i ↦ |v b|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (fun j : {j : ι // j ≠ i} ↦ a j.1))
        have hlt : (∑ b : OtherStrategies S i, |v b|) / (ε / 2) < bound := by
          have h2 : 0 ≤ ∑ k : S i, ∑ l : S i,
              if 0 < H Y₀ k l then (|hv_lin k| + 1) / H Y₀ k l else 0 := by
            refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ ?_
            split_ifs with h
            · positivity
            · exact le_rfl
          dsimp [bound]
          linarith
        have hmul : |v (fun j ↦ a j.1)| < bound * (ε / 2) := by
          have := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp hlt
          linarith
        dsimp [δ]
        rwa [inv_mul_lt_iff₀ hbound_pos]
      · simp [sub_self, abs_zero, hε]
    have hY'_eq : ∀ k l : S i, H Y' k l =
        H Y₀ k l +
          ((if sliceCond p i k = w₁ then (1 : ℝ) else 0) -
            (if sliceCond p i l = w₁ then (1 : ℝ) else 0)) * (δ * hv_lin k) := by
      intro k l
      dsimp [H, hv_lin]
      have hterm : ∀ a : OtherStrategies S i,
          (Y' (combineAction i k a) - Y' (combineAction i l a)) * tensorSlice p i k a =
            (Y₀ (combineAction i k a) - Y₀ (combineAction i l a)) * tensorSlice p i k a +
              ((if sliceCond p i k = w₁ then (1 : ℝ) else 0) -
                (if sliceCond p i l = w₁ then (1 : ℝ) else 0)) *
                (δ * (v a * tensorSlice p i k a)) := by
        intro a
        dsimp [Y']
        simp only [combineAction_self]
        have ha_eq : (fun j : {j : ι // j ≠ i} ↦ combineAction i k a j.1) = a :=
          funext fun j ↦ combineAction_ne i k a j.2
        have ha_eq' : (fun j : {j : ι // j ≠ i} ↦ combineAction i l a j.1) = a :=
          funext fun j ↦ combineAction_ne i l a j.2
        rw [ha_eq, ha_eq']
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hstrict_keep : ∀ k l : S i, 0 < H Y₀ k l →
        δ * |hv_lin k| < H Y₀ k l := by
      intro k l hH
      have hterm_le : (|hv_lin k| + 1) / H Y₀ k l ≤
          ∑ k' : S i, ∑ l' : S i,
            if 0 < H Y₀ k' l' then (|hv_lin k'| + 1) / H Y₀ k' l' else 0 := by
        have hinner : (|hv_lin k| + 1) / H Y₀ k l ≤
            ∑ l' : S i, if 0 < H Y₀ k l' then (|hv_lin k| + 1) / H Y₀ k l' else 0 := by
          have hs := Finset.single_le_sum (f := fun l' : S i ↦
            if 0 < H Y₀ k l' then (|hv_lin k| + 1) / H Y₀ k l' else 0)
            (fun l' _ ↦ by split_ifs <;> positivity) (Finset.mem_univ l)
          simpa [hH] using hs
        refine hinner.trans (Finset.single_le_sum (f := fun k' : S i ↦
            ∑ l' : S i, if 0 < H Y₀ k' l' then (|hv_lin k'| + 1) / H Y₀ k' l' else 0)
          (fun k' _ ↦ Finset.sum_nonneg fun l' _ ↦ by split_ifs <;> positivity)
          (Finset.mem_univ k))
      have h1 : 0 ≤ (∑ a : OtherStrategies S i, |v a|) / (ε / 2) :=
        div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
      have hlt : (|hv_lin k| + 1) / H Y₀ k l < bound := by
        dsimp [bound]; linarith
      have hmul : |hv_lin k| + 1 < bound * H Y₀ k l := (div_lt_iff₀ hH).mp hlt
      dsimp [δ]
      rw [inv_mul_lt_iff₀ hbound_pos]
      linarith
    have hge' : ∀ k l : S i, 0 ≤ H Y' k l := by
      intro k l
      rw [hY'_eq k l]
      by_cases hk : sliceCond p i k = w₁ <;> by_cases hl : sliceCond p i l = w₁
      · simp only [hk, hl, ↓reduceIte, sub_self, zero_mul, add_zero]
        exact hge k l
      · have hpos := mul_pos hδ_pos (hv_k_pos k hk)
        simp only [hk, hl, ↓reduceIte, sub_zero, one_mul]
        linarith [hge k l]
      · by_cases hk0 : tensorSlice p i k = 0
        · have hka : ∀ a, tensorSlice p i k a = 0 := fun a ↦ congr_fun hk0 a
          have hH0 : H Y₀ k l = 0 := by simp only [H, hka, mul_zero, Finset.sum_const_zero]
          have hv0 : hv_lin k = 0 := by simp only [hv_lin, hka, mul_zero, Finset.sum_const_zero]
          simp [hk, hl, hH0, hv0]
        · by_cases hmem : sliceCond p i k ∈ W
          · have hneg := hv_k_neg k hk0 hmem hk
            have hpos : 0 < -(δ * hv_lin k) := neg_pos.mpr (mul_neg_of_pos_of_neg hδ_pos hneg)
            simp only [hk, hl, ↓reduceIte, zero_sub, neg_one_mul]
            linarith [hge k l]
          · have hHpos := hstrict k l hk0 hmem fun heq ↦ hk (heq.trans hl)
            have hkeep := hstrict_keep k l hHpos
            have hle : δ * hv_lin k ≤ δ * |hv_lin k| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hδ_pos.le
            simp only [hk, hl, ↓reduceIte, zero_sub, neg_one_mul]
            linarith
      · simp only [hk, hl, ↓reduceIte, sub_self, zero_mul, add_zero]
        exact hge k l
    have hstrict' : ∀ k l : S i, tensorSlice p i k ≠ 0 → sliceCond p i k ∉ W.erase w₁ →
        sliceCond p i k ≠ sliceCond p i l → 0 < H Y' k l := by
      intro k l hk0 hnot hne
      rw [hY'_eq k l]
      by_cases hk : sliceCond p i k = w₁
      · have hl : sliceCond p i l ≠ w₁ := fun h ↦ hne (hk.trans h.symm)
        have hpos := mul_pos hδ_pos (hv_k_pos k hk)
        simp only [hk, hl, ↓reduceIte, sub_zero, one_mul]
        linarith [hge k l]
      · have hnotW : sliceCond p i k ∉ W := fun hw ↦ hnot (Finset.mem_erase.mpr ⟨hk, hw⟩)
        have hHpos := hstrict k l hk0 hnotW hne
        by_cases hl : sliceCond p i l = w₁
        · have hkeep := hstrict_keep k l hHpos
          have hle : δ * hv_lin k ≤ δ * |hv_lin k| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hδ_pos.le
          simp only [hk, hl, ↓reduceIte, zero_sub, neg_one_mul]
          linarith
        · simp only [hk, hl, ↓reduceIte, sub_self, zero_mul, add_zero]
          exact hHpos
    have hcard' : (W.erase w₁).card = m := by
      have := Finset.card_erase_of_mem hw₁_mem
      omega
    obtain ⟨Y₁, hY₁_close, hY₁_ge, hY₁_strict⟩ :=
      ih (W.erase w₁) hcard' (fun w hw ↦ hW w (Finset.mem_of_mem_erase hw))
        Y' (ε / 2) (by positivity) hge' hstrict'
    refine ⟨Y₁, fun a ↦ ?_, hY₁_ge, hY₁_strict⟩
    calc |Y₁ a - Y₀ a|
        = |(Y₁ a - Y' a) + (Y' a - Y₀ a)| := by ring_nf
      _ ≤ |Y₁ a - Y' a| + |Y' a - Y₀ a| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hY₁_close a) (hY'_close a)
      _ = ε := add_halves ε

/-- **Proposition (`PropositionBalancing`)**: for any game `X`, correlated equilibrium `p ∈ P_G`,
and `ε > 0`, there exists a payoff tensor `Y` with `dist Y X < ε` such that `p ∈ P_Y` and
`p` is balanced for `Y`. -/
theorem propositionBalancing {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) {p : (∀ j, S j) → ℝ}
    (hp : p ∈ correlatedPolytope X) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ι → (∀ j, S j) → ℝ, dist Y X < ε ∧ p ∈ correlatedPolytope Y ∧ IsBalanced Y p := by
  classical
  have hp' := mem_correlatedPolytope_iff.mp hp
  have hp_nn : ∀ a, 0 ≤ p a := (mem_simplexWeights_iff.mp hp'.1).1
  have hplayer : ∀ i : ι, ∃ Y_i : (∀ j, S j) → ℝ,
      (∀ a, |Y_i a - X i a| < ε) ∧
      (∀ k l : S i, 0 ≤ ∑ a, (Y_i (combineAction i k a) - Y_i (combineAction i l a)) *
        tensorSlice p i k a) ∧
      (∀ k l : S i, tensorSlice p i k ≠ 0 → sliceCond p i k ≠ sliceCond p i l →
        0 < ∑ a, (Y_i (combineAction i k a) - Y_i (combineAction i l a)) *
          tensorSlice p i k a) := by
    intro i
    let W : Finset (OtherStrategies S i → ℝ) :=
      (Finset.univ.filter fun k : S i ↦ tensorSlice p i k ≠ 0).image (sliceCond p i)
    refine balance_player_step p hp_nn i W.card W rfl ?_ (X i) ε hε
      (fun k l ↦ by simpa [incentiveForm_apply] using hp'.2 i k l) ?_
    · intro w hw
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
      exact sliceCond_mem_simplexWeights hp_nn (Finset.mem_filter.mp hk).2
    · intro k l hk0 hnot
      exact absurd (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0⟩)) hnot
  choose Y hY_close hY_ge hY_strict using hplayer
  have hp_Y : p ∈ correlatedPolytope Y := by
    rw [mem_correlatedPolytope_iff]
    refine ⟨hp'.1, fun i k l ↦ ?_⟩
    simpa [incentiveForm_apply] using hY_ge i k l
  refine ⟨Y, ?_, hp_Y, ?_⟩
  · rw [dist_pi_lt_iff hε]
    intro i
    rw [dist_pi_lt_iff hε]
    intro a
    rw [Real.dist_eq]
    exact hY_close i a
  · rw [isBalanced_iff_incentive_pos hp_Y]
    intro i k l hk hne
    simpa [incentiveForm_apply] using hY_strict i k l hk hne

end BestResponseAndBalancing

end Papers.arxiv_2608_04924

end
