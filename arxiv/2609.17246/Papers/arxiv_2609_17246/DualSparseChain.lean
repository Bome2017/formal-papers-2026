module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sheldy Ombrosi and Guillermo Rey,
"Improved weighted bounds for the strong maximal function", arXiv:2609.17246 (v1),
https://arxiv.org/abs/2609.17246. Original paper copyright (c) 2026 Sheldy Ombrosi and
Guillermo Rey, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.StrongMaximal.StrongWeight
public import Papers.arxiv_2609_17246.IntervalMass
public import Papers.arxiv_2609_17246.PairwiseIntersections

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Order-Interval Chains and Dual Sparse-Chain Inequality for $(P_2)$ Families

This module formalizes the order-interval chain property and the dual `L^q(σ)` sparse-chain
inequality in the proof of Theorem 2.6 of Ombrosi–Rey
(`arXiv:2609.17246v1`, Section 2, lines 862–943):

1. **Order-interval chain property for $(P_2)$ dyadic rectangle families (`orderInterval2`)**:
   for a finite $(P_2)$ family `𝒢` of two-dimensional dyadic rectangles and `P, Q ∈ 𝒢` with
   `dyadicRect2LE P Q`, every `R ∈ orderInterval2 𝒢 P Q` contains `P ∩ Q ≠ ∅`, so dyadicity and
   the antichain property of `𝒢` make `orderInterval2 𝒢 P Q` a finite total chain under
   `dyadicRect2LE` with subintervals `[R, S]` agreeing with `orderInterval2 𝒢 R S`.
2. **Dual sparse-chain inequality (`lintegral_rpow_sum_indicator_withDensity_dual_le`)**:
   for `1 < p`, `q = p / (p - 1)`, `σ = w ^ (-(1 / (p - 1)))`, and nonnegative coefficients `c` on
   `𝒢`, partitioning `rectShadow 𝒢` into the pairwise disjoint good parts `pairGoodPart 𝒢 P Q`,
   applying discrete Hölder with conjugate exponents `(q + 1) / (q - 1)` and `(q + 1) / 2`,
   invoking the finite-chain interval-mass bound `sum_chain_intervalMass_rpow_le`, exchanging
   summation via `inter_eq_biUnion_pairGoodPart`, and applying the `1 / 4`-hiding-spot bound
   `volume_pairGoodPart_ge_quarter` with dual weight concentration yields
   `∫⁻ (∑_{R ∈ 𝒢} c_R 1_R)^q dσ ≤ C_dual(p) [w]_{A_p(ℛ_2)}^{(q - 1)^2 / 2}` times
   `∑_{R ∈ 𝒢} c_R^q σ(R)`.

## Main declarations

* `Papers.arxiv_2609_17246.orderInterval2`,
  `Papers.arxiv_2609_17246.dyadicRect2LE_total_on_orderInterval2`,
  `Papers.arxiv_2609_17246.orderInterval2_filter_eq`,
  `Papers.arxiv_2609_17246.sum_orderInterval2_rpow_le`.
* `Papers.arxiv_2609_17246.dualSparseChainConst`,
  `Papers.arxiv_2609_17246.dualSparseChainConst_pos`,
  `Papers.arxiv_2609_17246.lintegral_rpow_sum_indicator_withDensity_dual_le`.

## Source correspondence

* `\label{weak:dyadic:2dim}` (`arXiv:2609.17246v1`, Section 2, Theorem 2.6, lines 862–943):
  `Papers.arxiv_2609_17246.orderInterval2`,
  `Papers.arxiv_2609_17246.dyadicRect2LE_total_on_orderInterval2`,
  `Papers.arxiv_2609_17246.lintegral_rpow_sum_indicator_withDensity_dual_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_17246

/-! ### 1. Order-Interval Chain Property for $(P_2)$ Dyadic Rectangle Families -/

section OrderIntervalChain

/-- The order interval `[P, Q] = {R ∈ 𝒢 | P ≼ R ∧ R ≼ Q}` inside a finite family `𝒢` of
subsets of `Fin 2 → ℝ` with respect to `dyadicRect2LE`. -/
noncomputable def orderInterval2 (𝒢 : Finset (Set (Fin 2 → ℝ)))
    (P Q : Set (Fin 2 → ℝ)) : Finset (Set (Fin 2 → ℝ)) := by
  classical
  exact 𝒢.filter fun R ↦ dyadicRect2LE P R ∧ dyadicRect2LE R Q

theorem orderInterval2_def (𝒢 : Finset (Set (Fin 2 → ℝ))) (P Q : Set (Fin 2 → ℝ)) :
    orderInterval2 𝒢 P Q =
      (by
        classical
        exact 𝒢.filter fun R ↦ dyadicRect2LE P R ∧ dyadicRect2LE R Q) :=
  rfl

@[simp]
theorem mem_orderInterval2_iff {𝒢 : Finset (Set (Fin 2 → ℝ))}
    {P Q R : Set (Fin 2 → ℝ)} :
    R ∈ orderInterval2 𝒢 P Q ↔ R ∈ 𝒢 ∧ dyadicRect2LE P R ∧ dyadicRect2LE R Q := by
  classical
  rw [orderInterval2_def, Finset.mem_filter]

/-- Every member of `orderInterval2 𝒢 P Q` belongs to `𝒢`. -/
theorem orderInterval2_subset (𝒢 : Finset (Set (Fin 2 → ℝ))) (P Q : Set (Fin 2 → ℝ)) :
    orderInterval2 𝒢 P Q ⊆ 𝒢 := by
  intro R hR
  exact (mem_orderInterval2_iff.mp hR).1

/-- Whenever `P` and `Q` are two-dimensional dyadic rectangles with `dyadicRect2LE P Q`, their
intersection `P ∩ Q` is nonempty. -/
theorem inter_nonempty_of_dyadicRect2LE {𝒟 : Fin 2 → DyadicGrid}
    {P Q : Set (Fin 2 → ℝ)} (hP : IsDyadicRect 𝒟 P) (hQ : IsDyadicRect 𝒟 Q)
    (hPQ : dyadicRect2LE P Q) :
    (P ∩ Q).Nonempty := by
  obtain ⟨z₀, hz₀P⟩ := hP.nonempty
  obtain ⟨z₁, hz₁Q⟩ := hQ.nonempty
  obtain ⟨w₀, hw₀Q, hw₀_eq⟩ := hPQ.1 (mem_image_of_mem _ hz₀P)
  obtain ⟨w₁, hw₁P, hw₁_eq⟩ := hPQ.2 (mem_image_of_mem _ hz₁Q)
  obtain ⟨kP, mP, rfl⟩ := (isDyadicRect_def 𝒟 P).mp hP
  obtain ⟨kQ, mQ, rfl⟩ := (isDyadicRect_def 𝒟 Q).mp hQ
  refine ⟨![z₀ 0, z₁ 1], ?_, ?_⟩
  · rw [mem_dyadicRect_iff] at hz₀P hw₁P ⊢
    intro i
    fin_cases i
    · exact hz₀P 0
    · dsimp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← hw₁_eq]
      exact hw₁P 1
  · rw [mem_dyadicRect_iff] at hz₁Q hw₀Q ⊢
    intro i
    fin_cases i
    · dsimp only [Matrix.cons_val_zero]
      rw [← hw₀_eq]
      exact hw₀Q 0
    · exact hz₁Q 1

/-- Every `𝒟`-dyadic rectangle `R` satisfying `dyadicRect2LE P R` and `dyadicRect2LE R Q`
contains `P ∩ Q`. -/
theorem inter_subset_of_dyadicRect2LE {𝒟 : Fin 2 → DyadicGrid}
    {P Q R : Set (Fin 2 → ℝ)} (hR : IsDyadicRect 𝒟 R)
    (hPR : dyadicRect2LE P R) (hRQ : dyadicRect2LE R Q) :
    P ∩ Q ⊆ R := by
  rintro z ⟨hzP, hzQ⟩
  obtain ⟨w₀, hw₀R, hw₀_eq⟩ := hPR.1 (mem_image_of_mem _ hzP)
  obtain ⟨w₁, hw₁R, hw₁_eq⟩ := hRQ.2 (mem_image_of_mem _ hzQ)
  obtain ⟨kR, mR, rfl⟩ := (isDyadicRect_def 𝒟 R).mp hR
  rw [mem_dyadicRect_iff] at hw₀R hw₁R ⊢
  intro i
  fin_cases i
  · change (𝒟 0).index (kR 0) (z 0) = mR 0
    rw [← hw₀_eq]
    exact hw₀R 0
  · change (𝒟 1).index (kR 1) (z 1) = mR 1
    rw [← hw₁_eq]
    exact hw₁R 1

/-- **Order-interval chain property for $(P_2)$ dyadic rectangle families.** If `𝒢` is a finite
$(P_2)$ family of two-dimensional `𝒟`-dyadic rectangles and `P, Q ∈ 𝒢` satisfy `dyadicRect2LE P Q`,
then any two elements of `orderInterval2 𝒢 P Q` are comparable under `dyadicRect2LE`. -/
theorem dyadicRect2LE_total_on_orderInterval2 {𝒟 : Fin 2 → DyadicGrid}
    {𝒢 : Finset (Set (Fin 2 → ℝ))}
    (hP2 : IsP2Family volume 𝒢) (h𝒢 : ∀ T ∈ 𝒢, IsDyadicRect 𝒟 T)
    {P Q : Set (Fin 2 → ℝ)} (hP : P ∈ 𝒢) (hQ : Q ∈ 𝒢) (hPQ : dyadicRect2LE P Q) :
    ∀ R₁ ∈ orderInterval2 𝒢 P Q, ∀ R₂ ∈ orderInterval2 𝒢 P Q,
      dyadicRect2LE R₁ R₂ ∨ dyadicRect2LE R₂ R₁ := by
  have hantichain := hP2.isAntichain_of_isDyadicRect h𝒢
  obtain ⟨z, hzPQ⟩ := inter_nonempty_of_dyadicRect2LE (h𝒢 P hP) (h𝒢 Q hQ) hPQ
  intro R₁ hR₁ R₂ hR₂
  obtain ⟨hR₁𝒢, hPR₁, hR₁Q⟩ := mem_orderInterval2_iff.mp hR₁
  obtain ⟨hR₂𝒢, hPR₂, hR₂Q⟩ := mem_orderInterval2_iff.mp hR₂
  have hzR₁ : z ∈ R₁ := inter_subset_of_dyadicRect2LE (h𝒢 R₁ hR₁𝒢) hPR₁ hR₁Q hzPQ
  have hzR₂ : z ∈ R₂ := inter_subset_of_dyadicRect2LE (h𝒢 R₂ hR₂𝒢) hPR₂ hR₂Q hzPQ
  exact dyadicRect2LE_or_symm_of_isAntichain hantichain h𝒢 hR₁𝒢 hR₂𝒢 ⟨z, hzR₁, hzR₂⟩

/-- **Subinterval identity on `orderInterval2`.** For `R, S ∈ orderInterval2 𝒢 P Q` with
`dyadicRect2LE R S`, filtering `orderInterval2 𝒢 P Q` to `{K | R ≼ K ∧ K ≼ S}` recovers
`orderInterval2 𝒢 R S`. -/
theorem orderInterval2_filter_eq {𝒢 : Finset (Set (Fin 2 → ℝ))}
    {P Q R S : Set (Fin 2 → ℝ)}
    (hR : R ∈ orderInterval2 𝒢 P Q) (hS : S ∈ orderInterval2 𝒢 P Q) :
    (let _ := Classical.decPred fun K : Set (Fin 2 → ℝ) ↦
      dyadicRect2LE R K ∧ dyadicRect2LE K S
     (orderInterval2 𝒢 P Q).filter (fun K ↦ dyadicRect2LE R K ∧ dyadicRect2LE K S)) =
      orderInterval2 𝒢 R S := by
  classical
  obtain ⟨_, hPR, _⟩ := mem_orderInterval2_iff.mp hR
  obtain ⟨_, _, hSQ⟩ := mem_orderInterval2_iff.mp hS
  ext K
  simp only [Finset.mem_filter, mem_orderInterval2_iff]
  exact ⟨fun ⟨⟨hK𝒢, _, _⟩, hRK, hKS⟩ ↦ ⟨hK𝒢, hRK, hKS⟩,
    fun ⟨hK𝒢, hRK, hKS⟩ ↦ ⟨⟨hK𝒢, hPR.trans hRK, hKS.trans hSQ⟩, hRK, hKS⟩⟩

/-- **Finite-chain interval-mass bound on `orderInterval2 𝒢 P Q`.** Specializes
`sum_chain_intervalMass_rpow_le` to the total chain `(orderInterval2 𝒢 P Q, dyadicRect2LE)`. -/
theorem sum_orderInterval2_rpow_le {𝒟 : Fin 2 → DyadicGrid}
    {𝒢 : Finset (Set (Fin 2 → ℝ))}
    (hP2 : IsP2Family volume 𝒢) (h𝒢 : ∀ T ∈ 𝒢, IsDyadicRect 𝒟 T)
    {P Q : Set (Fin 2 → ℝ)} (hP : P ∈ 𝒢) (hQ : Q ∈ 𝒢) (hPQ : dyadicRect2LE P Q)
    {c : Set (Fin 2 → ℝ) → ℝ} (hc : ∀ R ∈ 𝒢, 0 ≤ c R) {q : ℝ} (hq : 1 < q) :
    (∑ R ∈ orderInterval2 𝒢 P Q, c R) ^ (q + 2 * q.conjExponent) /
        (∑ R ∈ orderInterval2 𝒢 P Q, c R ^ q) ^ (2 * q.conjExponent / q) ≤
      (2 : ℝ) ^ (q + 4 * q.conjExponent) *
        (let _ := Classical.decPred fun v : Set (Fin 2 → ℝ) × Set (Fin 2 → ℝ) ↦
          dyadicRect2LE v.1 v.2
         ∑ v ∈ ((orderInterval2 𝒢 P Q) ×ˢ (orderInterval2 𝒢 P Q)).filter
             (fun v ↦ dyadicRect2LE v.1 v.2),
           (∑ K ∈ orderInterval2 𝒢 v.1 v.2, c K) ^ q) := by
  classical
  have hchain := sum_chain_intervalMass_rpow_le
    (S := orderInterval2 𝒢 P Q) (le := dyadicRect2LE)
    (fun R _ ↦ dyadicRect2LE_refl R)
    (fun R₁ hR₁ R₂ hR₂ h12 h21 ↦
      h12.antisymm_of_isDyadicRect (h𝒢 R₁ (orderInterval2_subset 𝒢 P Q hR₁))
        (h𝒢 R₂ (orderInterval2_subset 𝒢 P Q hR₂)) h21)
    (fun _ _ _ _ _ _ h12 h23 ↦ h12.trans h23)
    (dyadicRect2LE_total_on_orderInterval2 hP2 h𝒢 hP hQ hPQ)
    (fun R hR ↦ hc R (orderInterval2_subset 𝒢 P Q hR)) hq
  refine hchain.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  obtain ⟨hv_prod, _⟩ := Finset.mem_filter.mp hv
  obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv_prod
  have hsub := orderInterval2_filter_eq hv1 hv2
  dsimp only at hsub
  congr 1
  congr 1
  convert hsub

end OrderIntervalChain

/-! ### 2. Dual Sparse-Chain Inequality on $\sigma = w^{-1/(p-1)}$ -/

section DualSparseChain

/-- Explicit constant `C_dual(p) > 0` in the dual sparse-chain `L^q(σ)` inequality for `1 < p`,
where `q = p / (p - 1)`. -/
noncomputable def dualSparseChainConst (p : ℝ) : ℝ :=
  let q : ℝ := p / (p - 1)
  ((2 : ℝ) ^ (q + 4 * p) * (4 : ℝ) ^ q) ^ ((q - 1) / 2)

theorem dualSparseChainConst_def (p : ℝ) :
    dualSparseChainConst p =
      let q : ℝ := p / (p - 1)
      ((2 : ℝ) ^ (q + 4 * p) * (4 : ℝ) ^ q) ^ ((q - 1) / 2) :=
  rfl

/-- Positivity of `dualSparseChainConst p` for `1 < p`. -/
theorem dualSparseChainConst_pos {p : ℝ} (hp : 1 < p) : 0 < dualSparseChainConst p := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hq1 : 0 < p / (p - 1) - 1 := hpq.symm.sub_one_pos
  rw [dualSparseChainConst_def]
  dsimp only
  positivity

private lemma mem_orderInterval2_iff_mem_of_mem_pairGoodPart {𝒟 : Fin 2 → DyadicGrid}
    {𝒢 : Finset (Set (Fin 2 → ℝ))}
    (hP2 : IsP2Family volume 𝒢) (h𝒢 : ∀ T ∈ 𝒢, IsDyadicRect 𝒟 T)
    {P Q R : Set (Fin 2 → ℝ)} (hP : P ∈ 𝒢) (hQ : Q ∈ 𝒢) (hR : R ∈ 𝒢)
    {x : Fin 2 → ℝ} (hx : x ∈ pairGoodPart 𝒢 P Q) :
    x ∈ R ↔ R ∈ orderInterval2 𝒢 P Q := by
  have hantichain := hP2.isAntichain_of_isDyadicRect h𝒢
  obtain ⟨hx_dir2, hx_dir1⟩ := mem_pairGoodPart_iff.mp hx
  obtain ⟨hxP, hx_not2⟩ := mem_dirGood2_iff.mp hx_dir2
  obtain ⟨hxQ, hx_not1⟩ := mem_dirGood1_iff.mp hx_dir1
  constructor
  · intro hxR
    refine mem_orderInterval2_iff.mpr ⟨hR, ?_, ?_⟩
    · rcases dyadicRect2LE_or_symm_of_isAntichain hantichain h𝒢 hP hR ⟨x, hxP, hxR⟩ with
        hPR | hRP
      · exact hPR
      · by_cases hEq : R = P
        · rw [hEq]
          exact dyadicRect2LE_refl P
        · exfalso
          exact hx_not2 (mem_rectShadow_iff.mpr
            ⟨R, mem_dirNeighbor2_iff.mpr ⟨hEq, hR, hRP.2⟩, hxR⟩)
    · rcases dyadicRect2LE_or_symm_of_isAntichain hantichain h𝒢 hR hQ ⟨x, hxR, hxQ⟩ with
        hRQ | hQR
      · exact hRQ
      · by_cases hEq : R = Q
        · rw [hEq]
          exact dyadicRect2LE_refl Q
        · exfalso
          exact hx_not1 (mem_rectShadow_iff.mpr
            ⟨R, mem_dirNeighbor1_iff.mpr ⟨hEq, hR, hQR.1⟩, hxR⟩)
  · intro hR_int
    obtain ⟨_, hPR, hRQ⟩ := mem_orderInterval2_iff.mp hR_int
    exact inter_subset_of_dyadicRect2LE (h𝒢 R hR) hPR hRQ ⟨hxP, hxQ⟩

private lemma sum_indicator_eq_sum_orderInterval2_of_mem_pairGoodPart
    {𝒟 : Fin 2 → DyadicGrid} {𝒢 : Finset (Set (Fin 2 → ℝ))}
    (hP2 : IsP2Family volume 𝒢) (h𝒢 : ∀ T ∈ 𝒢, IsDyadicRect 𝒟 T)
    {P Q : Set (Fin 2 → ℝ)} (hP : P ∈ 𝒢) (hQ : Q ∈ 𝒢)
    {M : Type*} [AddCommMonoid M] (f : Set (Fin 2 → ℝ) → M)
    {x : Fin 2 → ℝ} (hx : x ∈ pairGoodPart 𝒢 P Q) :
    ∑ R ∈ 𝒢, R.indicator (fun _ ↦ f R) x = ∑ R ∈ orderInterval2 𝒢 P Q, f R := by
  classical
  have hfilter :
      ∑ R ∈ 𝒢, R.indicator (fun _ ↦ f R) x = ∑ R ∈ 𝒢.filter (fun R ↦ x ∈ R), f R := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    by_cases hxR : x ∈ R <;> simp [hxR]
  rw [hfilter]
  congr 1
  ext R
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hR, hxR⟩ ↦
      (mem_orderInterval2_iff_mem_of_mem_pairGoodPart hP2 h𝒢 hP hQ hR hx).mp hxR,
    fun hR_int ↦ ⟨orderInterval2_subset 𝒢 P Q hR_int,
      (mem_orderInterval2_iff_mem_of_mem_pairGoodPart hP2 h𝒢 hP hQ
        (orderInterval2_subset 𝒢 P Q hR_int) hx).mpr hR_int⟩⟩

private lemma withDensity_pairGoodPart_lt_top {𝒟 : Fin 2 → DyadicGrid}
    {q : ℝ} (hq : 1 < q) {σ : (Fin 2 → ℝ) → ℝ≥0∞}
    (hσ : IsDyadicStrongMuckenhouptWeight 𝒟 q σ)
    (𝒢 : Finset (Set (Fin 2 → ℝ))) {P Q : Set (Fin 2 → ℝ)} (hP : IsDyadicRect 𝒟 P) :
    (volume.withDensity σ) (pairGoodPart 𝒢 P Q) < ∞ := by
  obtain ⟨k, m, rfl⟩ := (isDyadicRect_def 𝒟 P).mp hP
  exact (measure_mono ((pairGoodPart_subset_inter 𝒢 _ Q).trans Set.inter_subset_left)).trans_lt
    (hσ.withDensity_dyadicRect_lt_top hq k m)

private lemma measurableSet_pairGoodPart_of_isDyadicRect {𝒟 : Fin 2 → DyadicGrid}
    {𝒢 : Finset (Set (Fin 2 → ℝ))} (h𝒢 : ∀ T ∈ 𝒢, IsDyadicRect 𝒟 T)
    {P Q : Set (Fin 2 → ℝ)} (hP : IsDyadicRect 𝒟 P) (hQ : IsDyadicRect 𝒟 Q) :
    MeasurableSet (pairGoodPart 𝒢 P Q) := by
  rw [pairGoodPart_def, dirGood2_def, dirGood1_def]
  exact (hP.measurableSet.diff
      (measurableSet_rectShadow fun T hT ↦
        (h𝒢 T (mem_dirNeighbor2_iff.mp hT).2.1).measurableSet)).inter
    (hQ.measurableSet.diff
      (measurableSet_rectShadow fun T hT ↦
        (h𝒢 T (mem_dirNeighbor1_iff.mp hT).2.1).measurableSet))

private lemma inter_isDyadicRect_of_dyadicRect2LE {𝒟 : Fin 2 → DyadicGrid}
    {R S : Set (Fin 2 → ℝ)} (hR : IsDyadicRect 𝒟 R) (hS : IsDyadicRect 𝒟 S)
    (hRS : dyadicRect2LE R S) :
    ∃ k m : Fin 2 → ℤ, R ∩ S = dyadicRect 𝒟 k m := by
  obtain ⟨kR, mR, rfl⟩ := (isDyadicRect_def 𝒟 R).mp hR
  obtain ⟨kS, mS, rfl⟩ := (isDyadicRect_def 𝒟 S).mp hS
  refine ⟨![kR 0, kS 1], ![mR 0, mS 1], ?_⟩
  ext z
  simp only [mem_inter_iff, mem_dyadicRect_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨fun ⟨⟨hz0, _⟩, ⟨_, hz1⟩⟩ ↦ ⟨hz0, hz1⟩, fun ⟨hz0, hz1⟩ ↦ ?_⟩
  have hptR : ![z 0, (𝒟 1).origin (kR 1) + (mR 1 : ℝ) * (2 : ℝ) ^ (kR 1)] ∈
      dyadicRect 𝒟 kR mR := by
    refine mem_dyadicRect_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact hz0
    · change (𝒟 1).index (kR 1) ((𝒟 1).origin (kR 1) + (mR 1 : ℝ) * (2 : ℝ) ^ (kR 1)) = mR 1
      rw [DyadicGrid.index_def, add_sub_cancel_left,
        mul_div_cancel_right₀ _ (zpow_ne_zero _ two_ne_zero), Int.floor_intCast]
  have hptS : ![(𝒟 0).origin (kS 0) + (mS 0 : ℝ) * (2 : ℝ) ^ (kS 0), z 1] ∈
      dyadicRect 𝒟 kS mS := by
    refine mem_dyadicRect_iff.mpr fun i ↦ ?_
    fin_cases i
    · change (𝒟 0).index (kS 0) ((𝒟 0).origin (kS 0) + (mS 0 : ℝ) * (2 : ℝ) ^ (kS 0)) = mS 0
      rw [DyadicGrid.index_def, add_sub_cancel_left,
        mul_div_cancel_right₀ _ (zpow_ne_zero _ two_ne_zero), Int.floor_intCast]
    · exact hz1
  obtain ⟨w₀, hw₀S, hw₀_eq⟩ := hRS.1 ⟨_, hptR, rfl⟩
  obtain ⟨w₁, hw₁R, hw₁_eq⟩ := hRS.2 ⟨_, hptS, rfl⟩
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hw₀_eq hw₁_eq
  refine ⟨⟨hz0, ?_⟩, ⟨?_, hz1⟩⟩
  · rw [← hw₁_eq]
    exact (mem_dyadicRect_iff.mp hw₁R) 1
  · rw [← hw₀_eq]
    exact (mem_dyadicRect_iff.mp hw₀S) 0

private lemma withDensity_inter_le_four_rpow_mul_pairGoodPart {𝒟 : Fin 2 → DyadicGrid}
    {q : ℝ} (hq : 1 < q) {σ : (Fin 2 → ℝ) → ℝ≥0∞}
    (hσ : IsDyadicStrongMuckenhouptWeight 𝒟 q σ)
    {𝒢 : Finset (Set (Fin 2 → ℝ))}
    (hP2 : IsP2Family volume 𝒢) (h𝒢 : ∀ T ∈ 𝒢, IsDyadicRect 𝒟 T)
    {R S : Set (Fin 2 → ℝ)} (hR : R ∈ 𝒢) (hS : S ∈ 𝒢) (hRS : dyadicRect2LE R S) :
    (volume.withDensity σ) (R ∩ S) ≤
      ENNReal.ofReal ((4 : ℝ) ^ q) * dyadicStrongMuckenhouptConst 𝒟 q σ *
        (volume.withDensity σ) (pairGoodPart 𝒢 R S) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  obtain ⟨k, m, hinter_eq⟩ := inter_isDyadicRect_of_dyadicRect2LE (h𝒢 R hR) (h𝒢 S hS) hRS
  have hvol0 : 0 < volume (R ∩ S) := hinter_eq ▸ volume_dyadicRect_pos 𝒟 k m
  have hvol_top : volume (R ∩ S) ≠ ∞ := hinter_eq ▸ volume_dyadicRect_ne_top 𝒟 k m
  have hquarter : (1 / 4 : ℝ≥0∞) ≤ volume (pairGoodPart 𝒢 R S) / volume (R ∩ S) := by
    rw [ENNReal.le_div_iff_mul_le (.inl hvol0.ne') (.inl hvol_top), one_div,
      ← ENNReal.div_eq_inv_mul]
    exact volume_pairGoodPart_ge_quarter hP2 h𝒢 hR hS hRS
  have hpow : (1 / 4 : ℝ≥0∞) ^ q ≤ (volume (pairGoodPart 𝒢 R S) / volume (R ∩ S)) ^ q :=
    ENNReal.rpow_le_rpow hquarter hq_pos.le
  have hconc :
      (volume (pairGoodPart 𝒢 R S) / volume (R ∩ S)) ^ q * (volume.withDensity σ) (R ∩ S) ≤
        dyadicStrongMuckenhouptConst 𝒟 q σ * (volume.withDensity σ) (pairGoodPart 𝒢 R S) := by
    rw [hinter_eq]
    exact hσ.rpow_div_volume_mul_withDensity_le hq k m
      (measurableSet_pairGoodPart_of_isDyadicRect h𝒢 (h𝒢 R hR) (h𝒢 S hS))
      (hinter_eq ▸ pairGoodPart_subset_inter 𝒢 R S)
  have hcancel : ENNReal.ofReal ((4 : ℝ) ^ q) * (1 / 4 : ℝ≥0∞) ^ q = 1 := by
    have hqtr : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat, one_div]
    rw [hqtr, ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      ← ENNReal.ofReal_mul (by positivity),
      ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  calc (volume.withDensity σ) (R ∩ S)
    _ = (ENNReal.ofReal ((4 : ℝ) ^ q) * (1 / 4 : ℝ≥0∞) ^ q) *
          (volume.withDensity σ) (R ∩ S) := by
        rw [hcancel, one_mul]
    _ = ENNReal.ofReal ((4 : ℝ) ^ q) *
          ((1 / 4 : ℝ≥0∞) ^ q * (volume.withDensity σ) (R ∩ S)) := by
        rw [mul_assoc]
    _ ≤ ENNReal.ofReal ((4 : ℝ) ^ q) *
          ((volume (pairGoodPart 𝒢 R S) / volume (R ∩ S)) ^ q *
            (volume.withDensity σ) (R ∩ S)) :=
        mul_le_mul_right (mul_le_mul_left hpow _) _
    _ ≤ ENNReal.ofReal ((4 : ℝ) ^ q) *
          (dyadicStrongMuckenhouptConst 𝒟 q σ * (volume.withDensity σ) (pairGoodPart 𝒢 R S)) :=
        mul_le_mul_right hconc _
    _ = ENNReal.ofReal ((4 : ℝ) ^ q) * dyadicStrongMuckenhouptConst 𝒟 q σ *
          (volume.withDensity σ) (pairGoodPart 𝒢 R S) := by
        rw [mul_assoc]

/-- **Dual sparse-chain inequality on `σ = w ^ (-(1 / (p - 1)))`** (`arXiv:2609.17246v1`,
Section 2, proof of Theorem 2.6, lines 851–943). For `1 < p`, `q = p / (p - 1)`,
`w ∈ IsDyadicStrongMuckenhouptWeight 𝒟 p`, `σ = w ^ (-(1 / (p - 1)))`, any finite $(P_2)$ family
`𝒢` of two-dimensional `𝒟`-dyadic rectangles, and `c : Set (Fin 2 → ℝ) → ℝ` nonnegative on `𝒢`,
`∫⁻ x, ENNReal.ofReal (∑ R ∈ 𝒢, R.indicator (fun _ ↦ c R) x) ^ q ∂(volume.withDensity σ) ≤
ENNReal.ofReal (dualSparseChainConst p) * dyadicStrongMuckenhouptConst 𝒟 p w ^ ((q - 1) ^ 2 / 2) *
∑ R ∈ 𝒢, ENNReal.ofReal (c R) ^ q * (volume.withDensity σ) R`. -/
theorem lintegral_rpow_sum_indicator_withDensity_dual_le {𝒟 : Fin 2 → DyadicGrid}
    {p : ℝ} (hp : 1 < p) {w : (Fin 2 → ℝ) → ℝ≥0∞}
    (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w)
    {𝒢 : Finset (Set (Fin 2 → ℝ))}
    (hP2 : IsP2Family volume 𝒢) (h𝒢 : ∀ T ∈ 𝒢, IsDyadicRect 𝒟 T)
    {c : Set (Fin 2 → ℝ) → ℝ} (hc : ∀ R ∈ 𝒢, 0 ≤ c R) :
    let q : ℝ := p / (p - 1)
    let σ : (Fin 2 → ℝ) → ℝ≥0∞ := fun x ↦ w x ^ (-(1 / (p - 1)))
    ∫⁻ x, ENNReal.ofReal (∑ R ∈ 𝒢, R.indicator (fun _ ↦ c R) x) ^ q ∂(volume.withDensity σ) ≤
      ENNReal.ofReal (dualSparseChainConst p) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ ((q - 1) ^ 2 / 2) *
        ∑ R ∈ 𝒢, ENNReal.ofReal (c R) ^ q * (volume.withDensity σ) R := by
  classical
  dsimp only
  set q : ℝ := p / (p - 1)
  set σ : (Fin 2 → ℝ) → ℝ≥0∞ := fun x ↦ w x ^ (-(1 / (p - 1)))
  set μσ : Measure (Fin 2 → ℝ) := volume.withDensity σ
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hq : 1 < q := hpq.symm.lt
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := hpq.symm.sub_one_pos
  have hq_conj : q.conjExponent = p := hpq.symm.conjExponent_eq
  have hσ : IsDyadicStrongMuckenhouptWeight 𝒟 q σ :=
    (isDyadicStrongMuckenhouptWeight_dual_iff 𝒟 hpq hw.1 hw.2.1).mpr hw
  set pairs : Finset (Set (Fin 2 → ℝ) × Set (Fin 2 → ℝ)) :=
    (𝒢 ×ˢ 𝒢).filter fun u ↦ dyadicRect2LE u.1 u.2
  have hpairs_disj : (pairs : Set (Set (Fin 2 → ℝ) × Set (Fin 2 → ℝ))).PairwiseDisjoint
      fun u ↦ pairGoodPart 𝒢 u.1 u.2 := by
    convert pairGoodPart_pairwiseDisjoint hP2 h𝒢
  have hpairs_cov : (⋃ u ∈ pairs, pairGoodPart 𝒢 u.1 u.2) = rectShadow 𝒢 := by
    convert biUnion_pairGoodPart_eq_rectShadow hP2 h𝒢
  have hpairs_meas : ∀ u ∈ pairs, MeasurableSet (pairGoodPart 𝒢 u.1 u.2) := by
    intro u hu
    obtain ⟨hu_prod, _⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp hu_prod
    exact measurableSet_pairGoodPart_of_isDyadicRect h𝒢 (h𝒢 u.1 hu1) (h𝒢 u.2 hu2)
  let σE : Set (Fin 2 → ℝ) × Set (Fin 2 → ℝ) → ℝ :=
    fun u ↦ (μσ (pairGoodPart 𝒢 u.1 u.2)).toReal
  let S₁ : Set (Fin 2 → ℝ) × Set (Fin 2 → ℝ) → ℝ :=
    fun u ↦ ∑ R ∈ orderInterval2 𝒢 u.1 u.2, c R
  let Sq : Set (Fin 2 → ℝ) × Set (Fin 2 → ℝ) → ℝ :=
    fun u ↦ ∑ R ∈ orderInterval2 𝒢 u.1 u.2, c R ^ q
  have hσE_nonneg : ∀ u, 0 ≤ σE u := fun _ ↦ ENNReal.toReal_nonneg
  have hσE_ofReal : ∀ u ∈ pairs, ENNReal.ofReal (σE u) = μσ (pairGoodPart 𝒢 u.1 u.2) := by
    intro u hu
    obtain ⟨hu_prod, _⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu1, _⟩ := Finset.mem_product.mp hu_prod
    exact ENNReal.ofReal_toReal (withDensity_pairGoodPart_lt_top hq hσ 𝒢 (h𝒢 u.1 hu1)).ne
  have hS₁_nonneg : ∀ u, 0 ≤ S₁ u := fun u ↦
    Finset.sum_nonneg fun R hR ↦ hc R (orderInterval2_subset 𝒢 u.1 u.2 hR)
  have hSq_nonneg : ∀ u, 0 ≤ Sq u := fun u ↦
    Finset.sum_nonneg fun R hR ↦ Real.rpow_nonneg (hc R (orderInterval2_subset 𝒢 u.1 u.2 hR)) q
  set X_real : ℝ := ∑ u ∈ pairs, σE u * S₁ u ^ q
  set Y_real : ℝ := ∑ u ∈ pairs, σE u * Sq u
  have hX_nonneg : 0 ≤ X_real :=
    Finset.sum_nonneg fun u _ ↦ mul_nonneg (hσE_nonneg u) (Real.rpow_nonneg (hS₁_nonneg u) q)
  have hY_nonneg : 0 ≤ Y_real :=
    Finset.sum_nonneg fun u _ ↦ mul_nonneg (hσE_nonneg u) (hSq_nonneg u)
  have hlhs_eq :
      ∫⁻ x, ENNReal.ofReal (∑ R ∈ 𝒢, R.indicator (fun _ ↦ c R) x) ^ q ∂μσ =
        ENNReal.ofReal X_real := by
    have hsupp :
        ∫⁻ x, ENNReal.ofReal (∑ R ∈ 𝒢, R.indicator (fun _ ↦ c R) x) ^ q ∂μσ =
          ∫⁻ x in rectShadow 𝒢,
            ENNReal.ofReal (∑ R ∈ 𝒢, R.indicator (fun _ ↦ c R) x) ^ q ∂μσ := by
      have hsh_meas : MeasurableSet (rectShadow 𝒢) :=
        MeasurableSet.biUnion 𝒢.countable_toSet fun R hR ↦ (h𝒢 R hR).measurableSet
      rw [← lintegral_indicator hsh_meas]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ rectShadow 𝒢
      · simp [hx]
      · have hzero : ∀ R ∈ 𝒢, R.indicator (fun _ ↦ c R) x = 0 := fun R hR ↦
          Set.indicator_of_notMem (fun hxR ↦ hx (subset_rectShadow hR hxR)) _
        simp [hx, Finset.sum_eq_zero hzero, ENNReal.zero_rpow_of_pos hq_pos]
    rw [hsupp, ← hpairs_cov, lintegral_biUnion_finset hpairs_disj hpairs_meas,
      ENNReal.ofReal_sum_of_nonneg fun u _ ↦
        mul_nonneg (hσE_nonneg u) (Real.rpow_nonneg (hS₁_nonneg u) q)]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    obtain ⟨hu_prod, _⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp hu_prod
    have hcongr :
        ∫⁻ x in pairGoodPart 𝒢 u.1 u.2,
            ENNReal.ofReal (∑ R ∈ 𝒢, R.indicator (fun _ ↦ c R) x) ^ q ∂μσ =
          ∫⁻ _ in pairGoodPart 𝒢 u.1 u.2, ENNReal.ofReal (S₁ u) ^ q ∂μσ := by
      refine setLIntegral_congr_fun (hpairs_meas u hu) fun x hx ↦ ?_
      rw [sum_indicator_eq_sum_orderInterval2_of_mem_pairGoodPart hP2 h𝒢 hu1 hu2 c hx]
    rw [hcongr, setLIntegral_const,
      ENNReal.ofReal_rpow_of_nonneg (hS₁_nonneg u) hq_pos.le,
      ← hσE_ofReal u hu, mul_comm, ← ENNReal.ofReal_mul (hσE_nonneg u)]
  have hrhs_eq :
      ∑ R ∈ 𝒢, ENNReal.ofReal (c R) ^ q * μσ R = ENNReal.ofReal Y_real := by
    have hsum_int :
        ∑ R ∈ 𝒢, ENNReal.ofReal (c R) ^ q * μσ R =
          ∫⁻ x, ENNReal.ofReal (∑ R ∈ 𝒢, R.indicator (fun _ ↦ c R ^ q) x) ∂μσ := by
      have hterm : ∀ R ∈ 𝒢,
          ENNReal.ofReal (c R) ^ q * μσ R =
            ∫⁻ x, R.indicator (fun _ ↦ ENNReal.ofReal (c R ^ q)) x ∂μσ := by
        intro R hR
        rw [lintegral_indicator (h𝒢 R hR).measurableSet, setLIntegral_const,
          ENNReal.ofReal_rpow_of_nonneg (hc R hR) hq_pos.le, mul_comm]
      have hlin_sum :
          ∀ s : Finset (Set (Fin 2 → ℝ)),
            (∀ R ∈ s, Measurable (R.indicator fun _ : Fin 2 → ℝ ↦ ENNReal.ofReal (c R ^ q))) →
            ∑ R ∈ s, ∫⁻ x, R.indicator (fun _ ↦ ENNReal.ofReal (c R ^ q)) x ∂μσ =
              ∫⁻ x, ∑ R ∈ s, R.indicator (fun _ ↦ ENNReal.ofReal (c R ^ q)) x ∂μσ := by
        intro s
        induction s using Finset.induction with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hm
          rw [Finset.sum_insert ha, ih fun R hR ↦ hm R (Finset.mem_insert_of_mem hR),
            ← lintegral_add_left (hm a (Finset.mem_insert_self a s))]
          refine lintegral_congr fun x ↦ ?_
          rw [Finset.sum_insert ha]
      rw [Finset.sum_congr rfl hterm,
        hlin_sum 𝒢 fun R hR ↦ measurable_const.indicator (h𝒢 R hR).measurableSet]
      refine lintegral_congr fun x ↦ ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun R hR ↦
        Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (hc R hR) q) x]
      refine Finset.sum_congr rfl fun R _ ↦ ?_
      by_cases hxR : x ∈ R <;> simp [hxR]
    have hsupp :
        ∫⁻ x, ENNReal.ofReal (∑ R ∈ 𝒢, R.indicator (fun _ ↦ c R ^ q) x) ∂μσ =
          ∫⁻ x in rectShadow 𝒢,
            ENNReal.ofReal (∑ R ∈ 𝒢, R.indicator (fun _ ↦ c R ^ q) x) ∂μσ := by
      have hsh_meas : MeasurableSet (rectShadow 𝒢) :=
        MeasurableSet.biUnion 𝒢.countable_toSet fun R hR ↦ (h𝒢 R hR).measurableSet
      rw [← lintegral_indicator hsh_meas]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ rectShadow 𝒢
      · simp [hx]
      · have hzero : ∀ R ∈ 𝒢, R.indicator (fun _ ↦ c R ^ q) x = 0 := fun R hR ↦
          Set.indicator_of_notMem (fun hxR ↦ hx (subset_rectShadow hR hxR)) _
        simp [hx, Finset.sum_eq_zero hzero]
    rw [hsum_int, hsupp, ← hpairs_cov, lintegral_biUnion_finset hpairs_disj hpairs_meas,
      ENNReal.ofReal_sum_of_nonneg fun u _ ↦ mul_nonneg (hσE_nonneg u) (hSq_nonneg u)]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    obtain ⟨hu_prod, _⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp hu_prod
    have hcongr :
        ∫⁻ x in pairGoodPart 𝒢 u.1 u.2,
            ENNReal.ofReal (∑ R ∈ 𝒢, R.indicator (fun _ ↦ c R ^ q) x) ∂μσ =
          ∫⁻ _ in pairGoodPart 𝒢 u.1 u.2, ENNReal.ofReal (Sq u) ∂μσ := by
      refine setLIntegral_congr_fun (hpairs_meas u hu) fun x hx ↦ ?_
      rw [sum_indicator_eq_sum_orderInterval2_of_mem_pairGoodPart hP2 h𝒢 hu1 hu2
        (fun R ↦ c R ^ q) hx]
    rw [hcongr, setLIntegral_const, ENNReal.ofReal_mul (hσE_nonneg u), hσE_ofReal u hu, mul_comm]
  have hX_real_bound :
      X_real ≤
        dualSparseChainConst p *
          (dyadicStrongMuckenhouptConst 𝒟 p w).toReal ^ ((q - 1) ^ 2 / 2) * Y_real := by
    let r₁ : ℝ := (q + 1) / (q - 1)
    let r₂ : ℝ := (q + 1) / 2
    have hr₁_gt : 1 < r₁ := by
      dsimp [r₁]
      rw [one_lt_div hq1]
      linarith
    have hr₂_gt : 1 < r₂ := by
      dsimp [r₂]
      rw [one_lt_div two_pos]
      linarith
    have hr₁r₂ : r₁.HolderConjugate r₂ := by
      refine Real.holderConjugate_iff.mpr ⟨hr₁_gt, ?_⟩
      dsimp [r₁, r₂]
      field_simp [hq1.ne', show q + 1 ≠ 0 by linarith]
      ring
    let A : Set (Fin 2 → ℝ) × Set (Fin 2 → ℝ) → ℝ := fun u ↦
      σE u ^ ((q - 1) / (q + 1)) *
        (S₁ u ^ (q + 2 * q.conjExponent) / Sq u ^ (2 * q.conjExponent / q)) ^
          ((q - 1) / (q + 1))
    let B : Set (Fin 2 → ℝ) × Set (Fin 2 → ℝ) → ℝ := fun u ↦
      σE u ^ (2 / (q + 1)) * Sq u ^ (2 / (q + 1))
    have hA_nonneg : ∀ u, 0 ≤ A u := fun u ↦
      mul_nonneg (Real.rpow_nonneg (hσE_nonneg u) _)
        (Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg (hS₁_nonneg u) _)
          (Real.rpow_nonneg (hSq_nonneg u) _)) _)
    have hB_nonneg : ∀ u, 0 ≤ B u := fun u ↦
      mul_nonneg (Real.rpow_nonneg (hσE_nonneg u) _) (Real.rpow_nonneg (hSq_nonneg u) _)
    have hAB_eq : ∀ u, A u * B u = σE u * S₁ u ^ q := by
      intro u
      by_cases hSq0 : Sq u = 0
      · have hS₁0 : S₁ u = 0 := by
          refine Finset.sum_eq_zero fun R hR ↦ ?_
          have hcq0 : c R ^ q = 0 :=
            le_antisymm (hSq0 ▸ Finset.single_le_sum
              (fun K hK ↦ Real.rpow_nonneg (hc K (orderInterval2_subset 𝒢 u.1 u.2 hK)) q) hR)
              (Real.rpow_nonneg (hc R (orderInterval2_subset 𝒢 u.1 u.2 hR)) q)
          exact (Real.rpow_eq_zero (hc R (orderInterval2_subset 𝒢 u.1 u.2 hR)) hq_pos.ne').mp hcq0
        have hB0 : B u = 0 := by
          dsimp [B]
          rw [hSq0, Real.zero_rpow (by positivity), mul_zero]
        rw [hB0, mul_zero, hS₁0, Real.zero_rpow hq_pos.ne', mul_zero]
      · have hSq_pos : 0 < Sq u := (hSq_nonneg u).lt_of_ne' hSq0
        by_cases hσ0 : σE u = 0
        · simp [A, B, hσ0, Real.zero_rpow (by positivity : (q - 1) / (q + 1) ≠ 0)]
        · have hσ_pos : 0 < σE u := (hσE_nonneg u).lt_of_ne' hσ0
          have hexp1 : (q + 2 * q.conjExponent) * ((q - 1) / (q + 1)) = q := by
            rw [hq_conj]
            dsimp [q]
            field_simp [hp1.ne', show p / (p - 1) - 1 ≠ 0 by
              have : p / (p - 1) - 1 = 1 / (p - 1) := by field_simp [hp1.ne']; ring
              rw [this]; positivity,
              show p / (p - 1) + 1 ≠ 0 by positivity]
            ring
          have hexp2 : (2 * q.conjExponent / q) * ((q - 1) / (q + 1)) = 2 / (q + 1) := by
            rw [hq_conj]
            dsimp [q]
            field_simp [hp_pos.ne', hp1.ne', show p / (p - 1) - 1 ≠ 0 by
              have : p / (p - 1) - 1 = 1 / (p - 1) := by field_simp [hp1.ne']; ring
              rw [this]; positivity,
              show p / (p - 1) + 1 ≠ 0 by positivity]
            ring
          dsimp [A, B]
          rw [Real.div_rpow (Real.rpow_nonneg (hS₁_nonneg u) _) (Real.rpow_nonneg hSq_pos.le _),
            ← Real.rpow_mul (hS₁_nonneg u), hexp1, ← Real.rpow_mul hSq_pos.le, hexp2]
          calc σE u ^ ((q - 1) / (q + 1)) * (S₁ u ^ q / Sq u ^ (2 / (q + 1))) *
                (σE u ^ (2 / (q + 1)) * Sq u ^ (2 / (q + 1)))
              = (σE u ^ ((q - 1) / (q + 1)) * σE u ^ (2 / (q + 1))) *
                  (Sq u ^ (2 / (q + 1)) / Sq u ^ (2 / (q + 1))) * S₁ u ^ q := by ring
            _ = σE u * 1 * S₁ u ^ q := by
                rw [← Real.rpow_add hσ_pos,
                  show (q - 1) / (q + 1) + 2 / (q + 1) = 1 by
                    field_simp [show q + 1 ≠ 0 by linarith]; ring,
                  Real.rpow_one,
                  div_self (Real.rpow_pos_of_pos hSq_pos _).ne']
            _ = σE u * S₁ u ^ q := by ring
    have hhold :
        X_real ≤ (∑ u ∈ pairs, A u ^ r₁) ^ (1 / r₁) * (∑ u ∈ pairs, B u ^ r₂) ^ (1 / r₂) := by
      have h := Real.inner_le_Lp_mul_Lq pairs A B hr₁r₂
      have hinner : ∑ u ∈ pairs, A u * B u = X_real := Finset.sum_congr rfl fun u _ ↦ hAB_eq u
      have hAr : ∑ u ∈ pairs, |A u| ^ r₁ = ∑ u ∈ pairs, A u ^ r₁ :=
        Finset.sum_congr rfl fun u _ ↦ by rw [abs_of_nonneg (hA_nonneg u)]
      have hBr : ∑ u ∈ pairs, |B u| ^ r₂ = ∑ u ∈ pairs, B u ^ r₂ :=
        Finset.sum_congr rfl fun u _ ↦ by rw [abs_of_nonneg (hB_nonneg u)]
      rwa [hinner, hAr, hBr] at h
    have hBr_eq : ∑ u ∈ pairs, B u ^ r₂ = Y_real := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp [B, r₂]
      rw [Real.mul_rpow (Real.rpow_nonneg (hσE_nonneg u) _) (Real.rpow_nonneg (hSq_nonneg u) _),
        ← Real.rpow_mul (hσE_nonneg u), ← Real.rpow_mul (hSq_nonneg u),
        show (2 / (q + 1)) * ((q + 1) / 2) = 1 by
          field_simp [show q + 1 ≠ 0 by linarith],
        Real.rpow_one, Real.rpow_one]
    have hAr_eq :
        ∑ u ∈ pairs, A u ^ r₁ =
          ∑ u ∈ pairs,
            σE u * (S₁ u ^ (q + 2 * q.conjExponent) / Sq u ^ (2 * q.conjExponent / q)) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp [A, r₁]
      rw [Real.mul_rpow (Real.rpow_nonneg (hσE_nonneg u) _)
          (Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg (hS₁_nonneg u) _)
            (Real.rpow_nonneg (hSq_nonneg u) _)) _),
        ← Real.rpow_mul (hσE_nonneg u),
        ← Real.rpow_mul (div_nonneg (Real.rpow_nonneg (hS₁_nonneg u) _)
          (Real.rpow_nonneg (hSq_nonneg u) _)),
        show ((q - 1) / (q + 1)) * ((q + 1) / (q - 1)) = 1 by
          field_simp [hq1.ne', show q + 1 ≠ 0 by linarith],
        Real.rpow_one, Real.rpow_one]
    let A_w : ℝ := (dyadicStrongMuckenhouptConst 𝒟 p w).toReal
    have hAw_ge1 : 1 ≤ A_w := by
      have h1 := one_le_dyadicStrongMuckenhouptConst (𝒟 := 𝒟) hp hw.1 hw.2.1
      have h1' := (ENNReal.toReal_le_toReal ENNReal.one_ne_top hw.2.2.ne).mpr h1
      simpa [A_w] using h1'
    have hAw_pos : 0 < A_w := zero_lt_one.trans_le hAw_ge1
    let K₁ : ℝ := (2 : ℝ) ^ (q + 4 * p) * (4 : ℝ) ^ q
    have hK₁_pos : 0 < K₁ := by dsimp [K₁]; positivity
    have hAr_bound : ∑ u ∈ pairs, A u ^ r₁ ≤ K₁ * A_w ^ (q - 1) * X_real := by
      rw [hAr_eq]
      have hstep1 :
          ∑ u ∈ pairs, σE u * (S₁ u ^ (q + 2 * q.conjExponent) / Sq u ^ (2 * q.conjExponent / q)) ≤
            (2 : ℝ) ^ (q + 4 * p) *
              ∑ u ∈ pairs, σE u *
                ∑ v ∈ pairs.filter (fun v ↦ dyadicRect2LE u.1 v.1 ∧ dyadicRect2LE v.2 u.2),
                  S₁ v ^ q := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun u hu ↦ ?_
        obtain ⟨hu_prod, hu_le⟩ := Finset.mem_filter.mp hu
        obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp hu_prod
        have hch := sum_orderInterval2_rpow_le hP2 h𝒢 hu1 hu2 hu_le hc hq
        rw [hq_conj] at hch
        dsimp only at hch
        have hfilt_eq :
            ((orderInterval2 𝒢 u.1 u.2) ×ˢ (orderInterval2 𝒢 u.1 u.2)).filter
                (fun v ↦ dyadicRect2LE v.1 v.2) =
              pairs.filter (fun v ↦ dyadicRect2LE u.1 v.1 ∧ dyadicRect2LE v.2 u.2) := by
          ext v
          simp only [pairs, Finset.mem_filter, Finset.mem_product, mem_orderInterval2_iff]
          exact ⟨fun ⟨⟨⟨hv1𝒢, hu1v1, _⟩, ⟨hv2𝒢, _, hv2u2⟩⟩, hv12⟩ ↦
              ⟨⟨⟨hv1𝒢, hv2𝒢⟩, hv12⟩, hu1v1, hv2u2⟩,
            fun ⟨⟨⟨hv1𝒢, hv2𝒢⟩, hv12⟩, hu1v1, hv2u2⟩ ↦
              ⟨⟨⟨hv1𝒢, hu1v1, hv12.trans hv2u2⟩, ⟨hv2𝒢, hu1v1.trans hv12, hv2u2⟩⟩, hv12⟩⟩
        rw [hfilt_eq] at hch
        rw [hq_conj]
        calc σE u * (S₁ u ^ (q + 2 * p) / Sq u ^ (2 * p / q))
          _ ≤ σE u * ((2 : ℝ) ^ (q + 4 * p) *
                ∑ v ∈ pairs.filter (fun v ↦ dyadicRect2LE u.1 v.1 ∧ dyadicRect2LE v.2 u.2),
                  S₁ v ^ q) :=
              mul_le_mul_of_nonneg_left hch (hσE_nonneg u)
          _ = (2 : ℝ) ^ (q + 4 * p) * (σE u *
                ∑ v ∈ pairs.filter (fun v ↦ dyadicRect2LE u.1 v.1 ∧ dyadicRect2LE v.2 u.2),
                  S₁ v ^ q) := by ring
      have hswap :
          ∑ u ∈ pairs, σE u *
              ∑ v ∈ pairs.filter (fun v ↦ dyadicRect2LE u.1 v.1 ∧ dyadicRect2LE v.2 u.2),
                S₁ v ^ q =
            ∑ v ∈ pairs, S₁ v ^ q *
              ∑ u ∈ pairs.filter (fun u ↦ dyadicRect2LE u.1 v.1 ∧ dyadicRect2LE v.2 u.2),
                σE u := by
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        split_ifs <;> ring
      have hinter_sum :
          ∀ v ∈ pairs,
            (∑ u ∈ pairs.filter (fun u ↦ dyadicRect2LE u.1 v.1 ∧ dyadicRect2LE v.2 u.2), σE u) ≤
              (4 : ℝ) ^ q * A_w ^ (q - 1) * σE v := by
        intro v hv
        obtain ⟨hv_prod, hv_le⟩ := Finset.mem_filter.mp hv
        obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv_prod
        set subpairs : Finset (Set (Fin 2 → ℝ) × Set (Fin 2 → ℝ)) :=
          (𝒢 ×ˢ 𝒢).filter fun u ↦
            dyadicRect2LE u.1 v.1 ∧ dyadicRect2LE v.1 v.2 ∧ dyadicRect2LE v.2 u.2
        have hsubpairs_eq :
            pairs.filter (fun u ↦ dyadicRect2LE u.1 v.1 ∧ dyadicRect2LE v.2 u.2) = subpairs := by
          ext u
          simp only [pairs, subpairs, Finset.mem_filter, Finset.mem_product]
          exact ⟨fun ⟨⟨hu_prod, _⟩, hu1v1, hv2u2⟩ ↦ ⟨hu_prod, hu1v1, hv_le, hv2u2⟩,
            fun ⟨hu_prod, hu1v1, _, hv2u2⟩ ↦
              ⟨⟨hu_prod, hu1v1.trans (hv_le.trans hv2u2)⟩, hu1v1, hv2u2⟩⟩
        have hsubpairs_sub : subpairs ⊆ pairs := by
          intro u hu
          obtain ⟨hu_prod, hu1v1, _, hv2u2⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨hu_prod, hu1v1.trans (hv_le.trans hv2u2)⟩
        have hcov_inter : v.1 ∩ v.2 = ⋃ u ∈ subpairs, pairGoodPart 𝒢 u.1 u.2 := by
          convert inter_eq_biUnion_pairGoodPart hP2 h𝒢 hv1 hv2 hv_le
        have hmeas_inter :
            μσ (v.1 ∩ v.2) = ∑ u ∈ subpairs, μσ (pairGoodPart 𝒢 u.1 u.2) := by
          rw [hcov_inter, measure_biUnion_finset (hpairs_disj.subset hsubpairs_sub)
            fun u hu ↦ hpairs_meas u (hsubpairs_sub hu)]
        have hsum_eq_toReal :
            ∑ u ∈ subpairs, σE u = (μσ (v.1 ∩ v.2)).toReal := by
          rw [hmeas_inter, ENNReal.toReal_sum fun u hu ↦ by
            obtain ⟨hu_prod, _⟩ := Finset.mem_filter.mp (hsubpairs_sub hu)
            obtain ⟨hu1, _⟩ := Finset.mem_product.mp hu_prod
            exact (withDensity_pairGoodPart_lt_top hq hσ 𝒢 (h𝒢 u.1 hu1)).ne]
        rw [hsubpairs_eq, hsum_eq_toReal]
        have hhid := withDensity_inter_le_four_rpow_mul_pairGoodPart hq hσ hP2 h𝒢 hv1 hv2 hv_le
        rw [dyadicStrongMuckenhouptConst_dual_eq 𝒟 hpq hw.2.1] at hhid
        have hσv_lt : μσ (pairGoodPart 𝒢 v.1 v.2) < ∞ :=
          withDensity_pairGoodPart_lt_top hq hσ 𝒢 (h𝒢 v.1 hv1)
        have hrhs_ne_top :
            ENNReal.ofReal ((4 : ℝ) ^ q) *
                dyadicStrongMuckenhouptConst 𝒟 p w ^ (q - 1) *
                μσ (pairGoodPart 𝒢 v.1 v.2) ≠ ∞ :=
          ENNReal.mul_ne_top
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (ENNReal.rpow_ne_top_of_nonneg hq1.le hw.2.2.ne))
            hσv_lt.ne
        have htoReal := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hrhs_ne_top hhid)
          hrhs_ne_top).mpr hhid
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (Real.rpow_nonneg (by norm_num) _)] at htoReal
        exact htoReal.trans_eq (by rw [ENNReal.toReal_rpow])
      calc ∑ u ∈ pairs, σE u * (S₁ u ^ (q + 2 * q.conjExponent) / Sq u ^ (2 * q.conjExponent / q))
        _ ≤ (2 : ℝ) ^ (q + 4 * p) *
              ∑ v ∈ pairs, S₁ v ^ q *
                ∑ u ∈ pairs.filter (fun u ↦ dyadicRect2LE u.1 v.1 ∧ dyadicRect2LE v.2 u.2),
                  σE u := by
            rw [← hswap]
            exact hstep1
        _ ≤ (2 : ℝ) ^ (q + 4 * p) *
              ∑ v ∈ pairs, S₁ v ^ q * ((4 : ℝ) ^ q * A_w ^ (q - 1) * σE v) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv ↦ ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left (hinter_sum v hv) (Real.rpow_nonneg (hS₁_nonneg v) q)
        _ = K₁ * A_w ^ (q - 1) * X_real := by
            dsimp [K₁, X_real]
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ by ring
    by_cases hX0 : X_real = 0
    · rw [hX0]
      exact mul_nonneg
        (mul_nonneg (dualSparseChainConst_pos hp).le (Real.rpow_nonneg hAw_pos.le _))
        hY_nonneg
    · have hX_pos : 0 < X_real := hX_nonneg.lt_of_ne' hX0
      have h1r₁ : 1 / r₁ = (q - 1) / (q + 1) := by
        dsimp [r₁]
        rw [one_div_div]
      have h1r₂ : 1 / r₂ = 2 / (q + 1) := by
        dsimp [r₂]
        rw [one_div_div]
      have hAr_nonneg : 0 ≤ ∑ u ∈ pairs, A u ^ r₁ :=
        Finset.sum_nonneg fun u _ ↦ Real.rpow_nonneg (hA_nonneg u) _
      have hX_self :
          X_real ≤
            (K₁ * A_w ^ (q - 1) * X_real) ^ ((q - 1) / (q + 1)) * Y_real ^ (2 / (q + 1)) := by
        calc X_real
          _ ≤ (∑ u ∈ pairs, A u ^ r₁) ^ (1 / r₁) * (∑ u ∈ pairs, B u ^ r₂) ^ (1 / r₂) := hhold
          _ = (∑ u ∈ pairs, A u ^ r₁) ^ ((q - 1) / (q + 1)) * Y_real ^ (2 / (q + 1)) := by
              rw [hBr_eq, h1r₁, h1r₂]
          _ ≤ (K₁ * A_w ^ (q - 1) * X_real) ^ ((q - 1) / (q + 1)) * Y_real ^ (2 / (q + 1)) := by
              gcongr
      rw [Real.mul_rpow (mul_nonneg hK₁_pos.le (Real.rpow_nonneg hAw_pos.le _)) hX_pos.le]
        at hX_self
      have hX_pow :
          X_real ^ (2 / (q + 1)) ≤
            (K₁ * A_w ^ (q - 1)) ^ ((q - 1) / (q + 1)) * Y_real ^ (2 / (q + 1)) := by
        have hsplit : X_real = X_real ^ ((q - 1) / (q + 1)) * X_real ^ (2 / (q + 1)) := by
          rw [← Real.rpow_add hX_pos,
            show (q - 1) / (q + 1) + 2 / (q + 1) = 1 by
              field_simp [show q + 1 ≠ 0 by linarith]; ring,
            Real.rpow_one]
        have hpos_pow : 0 < X_real ^ ((q - 1) / (q + 1)) := Real.rpow_pos_of_pos hX_pos _
        have hle' :
            X_real ^ ((q - 1) / (q + 1)) * X_real ^ (2 / (q + 1)) ≤
              X_real ^ ((q - 1) / (q + 1)) *
                ((K₁ * A_w ^ (q - 1)) ^ ((q - 1) / (q + 1)) * Y_real ^ (2 / (q + 1))) := by
          calc X_real ^ ((q - 1) / (q + 1)) * X_real ^ (2 / (q + 1))
            _ = X_real := hsplit.symm
            _ ≤ (K₁ * A_w ^ (q - 1)) ^ ((q - 1) / (q + 1)) * X_real ^ ((q - 1) / (q + 1)) *
                  Y_real ^ (2 / (q + 1)) := hX_self
            _ = X_real ^ ((q - 1) / (q + 1)) *
                  ((K₁ * A_w ^ (q - 1)) ^ ((q - 1) / (q + 1)) * Y_real ^ (2 / (q + 1))) := by ring
        exact le_of_mul_le_mul_left hle' hpos_pow
      have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg hX_pos.le _) hX_pow
        (by positivity : 0 ≤ (q + 1) / 2)
      rw [← Real.rpow_mul hX_pos.le,
        show (2 / (q + 1)) * ((q + 1) / 2) = 1 by
          field_simp [show q + 1 ≠ 0 by linarith],
        Real.rpow_one,
        Real.mul_rpow (Real.rpow_nonneg (mul_nonneg hK₁_pos.le
          (Real.rpow_nonneg hAw_pos.le _)) _) (Real.rpow_nonneg hY_nonneg _),
        ← Real.rpow_mul (mul_nonneg hK₁_pos.le (Real.rpow_nonneg hAw_pos.le _)),
        ← Real.rpow_mul hY_nonneg,
        show ((q - 1) / (q + 1)) * ((q + 1) / 2) = (q - 1) / 2 by
          field_simp [show q + 1 ≠ 0 by linarith],
        show (2 / (q + 1)) * ((q + 1) / 2) = 1 by
          field_simp [show q + 1 ≠ 0 by linarith],
        Real.rpow_one,
        Real.mul_rpow hK₁_pos.le (Real.rpow_nonneg hAw_pos.le _),
        ← Real.rpow_mul hAw_pos.le,
        show (q - 1) * ((q - 1) / 2) = (q - 1) ^ 2 / 2 by ring] at hfinal
      exact hfinal
  rw [hlhs_eq, hrhs_eq]
  refine (ENNReal.ofReal_le_ofReal hX_real_bound).trans_eq ?_
  have hAw_ge1_ennreal : 1 ≤ dyadicStrongMuckenhouptConst 𝒟 p w :=
    one_le_dyadicStrongMuckenhouptConst hp hw.1 hw.2.1
  have hAw_pos_real : 0 < (dyadicStrongMuckenhouptConst 𝒟 p w).toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le hAw_ge1_ennreal).ne' hw.2.2.ne
  rw [ENNReal.ofReal_mul (mul_nonneg (dualSparseChainConst_pos hp).le
      (Real.rpow_nonneg hAw_pos_real.le _)),
    ENNReal.ofReal_mul (dualSparseChainConst_pos hp).le,
    ← ENNReal.ofReal_rpow_of_pos hAw_pos_real,
    ENNReal.ofReal_toReal hw.2.2.ne]

end DualSparseChain


end Papers.arxiv_2609_17246
