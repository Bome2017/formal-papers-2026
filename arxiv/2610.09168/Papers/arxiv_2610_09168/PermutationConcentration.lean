module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiahua Chen,
"Low-Order Inclusion Probabilities Do Not Determine Asymptotic Normality",
arXiv:2610.09168 (v1), https://arxiv.org/abs/2610.09168v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Statistics.SurveySampling.BlockDesign
public import Papers.arxiv_2610_09168.ExponentialQuantile
public import Papers.arxiv_2610_09168.ProjectivePlaneBIBD

import PaperLib.Probability.Concentration.Serfling
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Permuted Projective-Plane Populations, Serfling Concentration, and Numerical Demonstration

This module formalizes Subsections 4.2–4.3 and Section 5 of Jiahua Chen,
*Low-Order Inclusion Probabilities Do Not Determine Asymptotic Normality* (`arXiv:2610.09168v1`).

Over any finite field `F` of cardinality `q = Fintype.card F` with projective-plane size
`N = q ^ 2 + q + 1` and block/sample size `n = q + 1`, we construct the family of permuted finite
populations $\mathbf{y}_\tau = q^{-1} A^\top \tau(\mathbf{w}_N)$ on `Projectivization F (Fin 3 → F)`
and establish:

1. **Uniform permutation pushforward to SRSWOR (`ProbabilityTheory.uniformPermMeasure`)**:
   - Equipping `Equiv.Perm α` with the discrete measurable space, `uniformPermMeasure N` is the
     uniform probability measure on `Equiv.Perm (Fin N)`.
   - `map_finsetMap_uniformPermMeasure`: for any subset `C : Finset (Fin N)` of size `#C = s`,
     pushing `uniformPermMeasure N` forward along `τ ↦ C.map τ.toEmbedding` yields the exact
     simple random sampling without replacement law `uniformSubsetMeasure (Fin N) s`.
2. **Permuted finite populations, BIBD law invariance, and exact SRSWOR variance
   (Subsection 4.2)**:
   - `pg2EquivFin`, `pg2PermutedTotals`, and `pg2PermutedPop`: for any point/line labeling
     `e : Projectivization F (Fin 3 → F) ≃ Fin N` and permutation `τ : Equiv.Perm (Fin N)`,
     `pg2PermutedPop e τ` satisfies exact incidence recovery `A *ᵥ y_τ = τ(w_N)`
     (`pg2IncidenceMatrix_mulVec_pg2PermutedPop`), blockwise sample-total recovery
     (`sampleTotal_pg2LineBlock_pg2PermutedPop`), exact centering `∑ P, y_τ P = 0`
     (`sum_pg2PermutedPop`), and squared norm `∑ P, (y_τ P) ^ 2 = q⁻¹ * ∑ i, w_{N, i} ^ 2`
     (`sum_sq_pg2PermutedPop`).
   - `map_sampleTotal_uniformBlockMeasure_pg2PermutedPop`: for every `e` and every `τ`, the BIBD
     sample-total distribution equals `empiricalExpQuantileMeasure N`.
   - `variance_sampleTotal_srswor_pg2PermutedPop_eq_mean_sq` and
     `variance_sampleTotal_bibd_pg2PermutedPop_eq_mean_sq`: exact algebraic cancellation of the
     finite-population SRSWOR variance factor `n (N - n) / (N (N - 1)) = q / N` against `q⁻¹`,
     giving `Var[T_SRS] = Var[T_BIBD] = N⁻¹ * ∑ i, w_{N, i} ^ 2` identically for every `F`, `e`,
     and `τ`.
   - `map_pg2PermutedPop_uniformPermMeasure`, `map_joint_pg2PermutedPop_uniformOn`, and
     `map_rescaled_joint_pg2PermutedPop_uniformOn`: under uniform random `τ` (both for fixed `P`
     and jointly over `(P, τ)`), `y_{P, τ}` has the exact law of `((q + 1) / q)` times the SRSWOR
     sample mean of size `q + 1` from `expQuantileVec N`.
3. **Serfling tail bound, union bound, non-dominating permutations, and Lindeberg condition
   (Subsection 4.3)**:
   - `prob_abs_pg2PermutedPop_gt_le` and `prob_exists_abs_pg2PermutedPop_gt_le`: without-replacement
     exponential tail inequality with explicit constant `c = 1 / 4` and union bound over all `N`
     projective points.
   - `pg2MaxThreshold`: explicit threshold `2 * √3 * (log N) ^ (3 / 2) / √q`, satisfying
     `prob_exists_abs_pg2PermutedPop_gt_threshold_le` (`≤ 2 / N ^ 2`), complement bound
     `one_sub_two_div_sq_le_prob_forall_abs_pg2PermutedPop_le` (`≥ 1 - 2 / N ^ 2`), unconditional
     existence `exists_perm_forall_abs_pg2PermutedPop_le` for every finite field `F`, chosen
     witnesses `pg2GoodPerm` and `pg2CounterexamplePop` (`abs_pg2CounterexamplePop_le`), and
     asymptotic vanishing `tendsto_pg2MaxThreshold_atTop`.
   - `tendsto_variance_sampleTotal_srswor_pg2PermutedPop`,
     `tendsto_lindeberg_denom_pg2PermutedPop`, and `tendsto_lindeberg_ratio_pg2CounterexamplePop`:
     along any sequence of finite fields with `Fintype.card (F k) → ∞`, the SRSWOR variance and
     normalized quadratic denominator converge to `1` while the finite-population Lindeberg ratio
     converges to `0`.
4. **Numerical demonstration (`\label{sec:numerical}`, Section 5)**:
   - Concrete specialization to `GaloisField 2 10` (`q = 1024`, `N = 1049601`, `n = 1025`):
     cardinalities (`card_galoisField_two_ten`, `card_pg2_galoisField_two_ten`,
     `card_pg2LineBlock_galoisField_two_ten`), symmetric `(1049601, 1025, 1)`-BIBD and cyclic
     Singer difference set (`isSymmetricBIBD_pg2Blocks_galoisField_two_ten`,
     `exists_cyclic_singer_pg2Blocks_galoisField_two_ten`), single-random-permutation concentration
     guarantee `≥ 1 - 2 / 1049601 ^ 2` (`prob_forall_abs_pg2PermutedPop_galoisField_two_ten_ge`),
     and exact BIBD sample-total law `empiricalExpQuantileMeasure 1049601` for every `τ`
     (`map_sampleTotal_bibd_galoisField_two_ten`).

## Main declarations

* `ProbabilityTheory.instMeasurableSpacePerm`,
  `ProbabilityTheory.instMeasurableSingletonClassPerm`,
  `ProbabilityTheory.uniformPermMeasure`, `ProbabilityTheory.uniformPermMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureUniformPermMeasure`,
  `ProbabilityTheory.map_finsetMap_uniformPermMeasure`,
  `ProbabilityTheory.map_finsetMap_uniformPermMeasure_card`.
* `Projectivization.instMeasurableSpaceProjectivization`,
  `Projectivization.instMeasurableSingletonClassProjectivization`,
  `Projectivization.pg2EquivFin`, `Projectivization.pg2EquivFin_def`,
  `Projectivization.pg2PermutedTotals`, `Projectivization.pg2PermutedTotals_def`,
  `Projectivization.pg2PermutedTotals_apply`, `Projectivization.sum_pg2PermutedTotals`,
  `Projectivization.pg2PermutedPop`, `Projectivization.pg2PermutedPop_def`,
  `Projectivization.pg2PermutedPop_apply`,
  `Projectivization.pg2IncidenceMatrix_mulVec_pg2PermutedPop`,
  `Projectivization.sampleTotal_pg2LineBlock_pg2PermutedPop`,
  `Projectivization.map_sampleTotal_uniformBlockMeasure_pg2PermutedPop`,
  `Projectivization.sum_pg2PermutedPop`, `Projectivization.sum_sq_pg2PermutedPop`,
  `Projectivization.integral_sampleTotal_srswor_pg2PermutedPop`,
  `Projectivization.integral_sampleTotal_bibd_pg2PermutedPop`,
  `Projectivization.variance_sampleTotal_srswor_pg2PermutedPop_eq_mean_sq`,
  `Projectivization.variance_sampleTotal_bibd_pg2PermutedPop_eq_mean_sq`.
* `Projectivization.pg2PermutedPop_eq_mul_subsetSampleMean`,
  `Projectivization.map_pg2PermutedPop_uniformPermMeasure`,
  `Projectivization.map_joint_pg2PermutedPop_uniformOn`,
  `Projectivization.map_rescaled_joint_pg2PermutedPop_uniformOn`.
* `Projectivization.prob_abs_pg2PermutedPop_gt_le`,
  `Projectivization.prob_exists_abs_pg2PermutedPop_gt_le`,
  `Projectivization.pg2MaxThreshold`, `Projectivization.pg2MaxThreshold_def`,
  `Projectivization.pg2MaxThreshold_nonneg`, `Projectivization.pg2MaxThreshold_pos`,
  `Projectivization.pg2MaxThreshold_eq_mul_sqrt`,
  `Projectivization.prob_exists_abs_pg2PermutedPop_gt_threshold_le`,
  `Projectivization.one_sub_two_div_sq_le_prob_forall_abs_pg2PermutedPop_le`,
  `Projectivization.exists_perm_forall_abs_pg2PermutedPop_le`,
  `Projectivization.pg2GoodPerm`, `Projectivization.pg2GoodPerm_def`,
  `Projectivization.abs_pg2PermutedPop_pg2GoodPerm_le`,
  `Projectivization.pg2CounterexamplePop`, `Projectivization.pg2CounterexamplePop_def`,
  `Projectivization.abs_pg2CounterexamplePop_le`,
  `Projectivization.sum_pg2CounterexamplePop`, `Projectivization.sum_sq_pg2CounterexamplePop`,
  `Projectivization.map_sampleTotal_uniformBlockMeasure_pg2CounterexamplePop`,
  `Projectivization.variance_sampleTotal_srswor_pg2CounterexamplePop_eq_mean_sq`,
  `Projectivization.variance_sampleTotal_bibd_pg2CounterexamplePop_eq_mean_sq`,
  `Projectivization.tendsto_pg2MaxThreshold_atTop`,
  `Projectivization.tendsto_sup_abs_pg2CounterexamplePop`,
  `Projectivization.tendsto_variance_sampleTotal_srswor_pg2PermutedPop`,
  `Projectivization.tendsto_lindeberg_denom_pg2PermutedPop`,
  `Projectivization.tendsto_lindeberg_ratio_pg2PermutedPop_of_tendsto_zero`,
  `Projectivization.tendsto_lindeberg_ratio_pg2CounterexamplePop`.
* `GaloisField.instFintypeGaloisField`,
  `Projectivization.card_galoisField_two_ten`, `Projectivization.card_pg2_galoisField_two_ten`,
  `Projectivization.card_pg2LineBlock_galoisField_two_ten`,
  `Projectivization.isSymmetricBIBD_pg2Blocks_galoisField_two_ten`,
  `Projectivization.exists_cyclic_singer_pg2Blocks_galoisField_two_ten`,
  `Projectivization.prob_forall_abs_pg2PermutedPop_galoisField_two_ten_ge`,
  `Projectivization.map_sampleTotal_bibd_galoisField_two_ten`,
  `Projectivization.variance_sampleTotal_srswor_galoisField_two_ten`.

## Source correspondence

* `main_2026Oct6.tex` (`arXiv:2610.09168v1`):
  - Section 4, Subsection 4.2 (*The SRSWOR requirement*):
    `uniformPermMeasure`, `map_finsetMap_uniformPermMeasure`, `pg2EquivFin`, `pg2PermutedTotals`,
    `pg2PermutedPop`, `pg2IncidenceMatrix_mulVec_pg2PermutedPop`,
    `sampleTotal_pg2LineBlock_pg2PermutedPop`,
    `map_sampleTotal_uniformBlockMeasure_pg2PermutedPop`, `sum_pg2PermutedPop`,
    `sum_sq_pg2PermutedPop`, `variance_sampleTotal_srswor_pg2PermutedPop_eq_mean_sq`,
    `pg2PermutedPop_eq_mul_subsetSampleMean`, `map_pg2PermutedPop_uniformPermMeasure`,
    `map_joint_pg2PermutedPop_uniformOn`, `map_rescaled_joint_pg2PermutedPop_uniformOn`,
    `tendsto_lindeberg_denom_pg2PermutedPop`,
    `tendsto_lindeberg_ratio_pg2PermutedPop_of_tendsto_zero`.
  - Section 4, Subsection 4.3 (*Existence of a suitable permutation*):
    `prob_abs_pg2PermutedPop_gt_le`, `prob_exists_abs_pg2PermutedPop_gt_le`, `pg2MaxThreshold`,
    `pg2MaxThreshold_eq_mul_sqrt`, `prob_exists_abs_pg2PermutedPop_gt_threshold_le`,
    `one_sub_two_div_sq_le_prob_forall_abs_pg2PermutedPop_le`,
    `exists_perm_forall_abs_pg2PermutedPop_le`, `pg2GoodPerm`, `pg2CounterexamplePop`,
    `abs_pg2CounterexamplePop_le`, `tendsto_pg2MaxThreshold_atTop`,
    `tendsto_sup_abs_pg2CounterexamplePop`, `tendsto_lindeberg_ratio_pg2CounterexamplePop`.
  - Section 5 (`\label{sec:numerical}`, *A numerical demonstration*):
    `card_galoisField_two_ten`, `card_pg2_galoisField_two_ten`,
    `card_pg2LineBlock_galoisField_two_ten`, `isSymmetricBIBD_pg2Blocks_galoisField_two_ten`,
    `exists_cyclic_singer_pg2Blocks_galoisField_two_ten`,
    `prob_forall_abs_pg2PermutedPop_galoisField_two_ten_ge`,
    `map_sampleTotal_bibd_galoisField_two_ten`,
    `variance_sampleTotal_srswor_galoisField_two_ten`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function Matrix MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2610_09168

open ProbabilityTheory Projectivization GaloisField
open scoped Papers.arxiv_2610_09168

/-! ### 1. Uniform Permutation Measure and SRSWOR Subset Pushforward -/

/-- Discrete measurable space structure on the symmetric group `Equiv.Perm α`. -/
scoped instance instMeasurableSpacePerm (α : Type*) : MeasurableSpace (Equiv.Perm α) := ⊤

/-- Singleton measurability on `Equiv.Perm α` equipped with the discrete σ-algebra. -/
scoped instance instMeasurableSingletonClassPerm (α : Type*) :
    MeasurableSingletonClass (Equiv.Perm α) :=
  ⟨fun _ ↦ trivial⟩

/-- Uniform probability distribution on the symmetric group `Equiv.Perm (Fin N)` of all `N!`
permutations of `Fin N`. -/
noncomputable def uniformPermMeasure (N : ℕ) : Measure (Equiv.Perm (Fin N)) :=
  uniformOn (Set.univ : Set (Equiv.Perm (Fin N)))

/-- Definitional unfolding of `ProbabilityTheory.uniformPermMeasure`. -/
theorem uniformPermMeasure_def (N : ℕ) :
    uniformPermMeasure N = uniformOn (Set.univ : Set (Equiv.Perm (Fin N))) := rfl

/-- `ProbabilityTheory.uniformPermMeasure N` is a probability measure for every `N : ℕ`
(including `N = 0`, where `Equiv.Perm (Fin 0)` has `0! = 1` element). -/
instance instIsProbabilityMeasureUniformPermMeasure (N : ℕ) :
    IsProbabilityMeasure (uniformPermMeasure N) := by
  rw [uniformPermMeasure_def]
  exact isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

private def permFiberEquiv {N : ℕ} (C Q : Finset (Fin N)) :
    {τ : Equiv.Perm (Fin N) // C.map τ.toEmbedding = Q} ≃
      ({x : Fin N // x ∈ C} ≃ {y : Fin N // y ∈ Q}) ×
        ({x : Fin N // x ∉ C} ≃ {y : Fin N // y ∉ Q}) where
  toFun := fun ⟨τ, hτ⟩ ↦
    have hmem : ∀ x : Fin N, τ x ∈ Q ↔ x ∈ C := fun x ↦ by
      rw [← hτ, Finset.mem_map_equiv, τ.symm_apply_apply]
    have hsymm : ∀ y : Fin N, τ.symm y ∈ C ↔ y ∈ Q := fun y ↦ by
      rw [← hmem (τ.symm y), τ.apply_symm_apply]
    ( { toFun := fun ⟨x, hx⟩ ↦ ⟨τ x, (hmem x).mpr hx⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨τ.symm y, (hsymm y).mpr hy⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (τ.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (τ.apply_symm_apply y) },
      { toFun := fun ⟨x, hx⟩ ↦ ⟨τ x, mt (hmem x).mp hx⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨τ.symm y, mt (hsymm y).mp hy⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (τ.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (τ.apply_symm_apply y) } )
  invFun := fun ⟨e₁, e₂⟩ ↦
    let τ : Equiv.Perm (Fin N) :=
      (Equiv.sumCompl (· ∈ C)).symm.trans
        ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ Q)))
    ⟨τ, by
      ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hsum : (Equiv.sumCompl (· ∈ C)).symm x = Sum.inl ⟨x, hx⟩ := by
          simp [Equiv.sumCompl_symm_apply_of_pos hx]
        simp [τ, hsum]
      · intro hy
        let x := e₁.symm ⟨y, hy⟩
        refine ⟨x.1, x.2, ?_⟩
        have hsum : (Equiv.sumCompl (· ∈ C)).symm x.1 = Sum.inl x := by
          simp [Equiv.sumCompl_symm_apply_of_pos x.2]
        simp [τ, hsum, x]⟩
  left_inv := fun ⟨τ, _⟩ ↦ by
    ext x
    by_cases hx : x ∈ C
    · simp [Equiv.sumCompl_symm_apply_of_pos hx]
    · simp [Equiv.sumCompl_symm_apply_of_neg hx]
  right_inv := fun ⟨e₁, e₂⟩ ↦ by
    ext ⟨x, hx⟩
    · simp
    · simp

private lemma card_filter_perm_map_eq {N : ℕ} (C Q : Finset (Fin N)) (hcard : #Q = #C) :
    #(Finset.univ.filter fun τ : Equiv.Perm (Fin N) ↦ C.map τ.toEmbedding = Q) =
      (#C).factorial * (N - #C).factorial := by
  have hsub :
      Fintype.card {τ : Equiv.Perm (Fin N) // C.map τ.toEmbedding = Q} =
        #(Finset.univ.filter fun τ : Equiv.Perm (Fin N) ↦ C.map τ.toEmbedding = Q) := by
    rw [Fintype.card_subtype]
  rw [← hsub, Fintype.card_congr (permFiberEquiv C Q), Fintype.card_prod]
  have hc1 : Fintype.card {x : Fin N // x ∈ C} = #C := Fintype.card_coe C
  have hq1 : Fintype.card {y : Fin N // y ∈ Q} = #C := (Fintype.card_coe Q).trans hcard
  have hc2 : Fintype.card {x : Fin N // x ∉ C} = N - #C := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hq2 : Fintype.card {y : Fin N // y ∉ Q} = N - #C := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hcard]
  have he1 : Fintype.card ({x : Fin N // x ∈ C} ≃ {y : Fin N // y ∈ Q}) = (#C).factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq hc1)
      (Fintype.equivFinOfCardEq hq1)), Fintype.card_perm, Fintype.card_fin]
  have he2 :
      Fintype.card ({x : Fin N // x ∉ C} ≃ {y : Fin N // y ∉ Q}) = (N - #C).factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq hc2)
      (Fintype.equivFinOfCardEq hq2)), Fintype.card_perm, Fintype.card_fin]
  rw [he1, he2]

/-- **Uniform permutation pushforward equals SRSWOR**: for any subset `C : Finset (Fin N)` of
cardinality `#C = s`, pushing `uniformPermMeasure N` forward along `τ ↦ C.map τ.toEmbedding`
yields `uniformSubsetMeasure (Fin N) s`. -/
theorem map_finsetMap_uniformPermMeasure {N s : ℕ} (C : Finset (Fin N)) (hC : #C = s) :
    (uniformPermMeasure N).map (fun τ : Equiv.Perm (Fin N) ↦ C.map τ.toEmbedding) =
      uniformSubsetMeasure (Fin N) s := by
  have hsN : s ≤ N := by
    have hle := C.card_le_univ
    rwa [hC, Fintype.card_fin] at hle
  let f : Equiv.Perm (Fin N) → Finset (Fin N) := fun τ ↦ C.map τ.toEmbedding
  have hf_meas : Measurable f := measurable_of_finite f
  refine Measure.ext_of_singleton fun Q ↦ ?_
  rw [Measure.map_apply hf_meas (measurableSet_singleton Q), uniformSubsetMeasure_def,
    Finset.uniformOn_coe_finset_apply_singleton]
  have hpre : f ⁻¹' {Q} =
      ((Finset.univ.filter fun τ : Equiv.Perm (Fin N) ↦ f τ = Q :
        Finset (Equiv.Perm (Fin N))) : Set (Equiv.Perm (Fin N))) := by
    ext τ; simp
  rw [uniformPermMeasure_def, hpre, ← Finset.coe_univ, uniformOn_apply_finset,
    Finset.univ_inter, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  by_cases hQ : Q ∈ (Finset.univ : Finset (Fin N)).powersetCard s
  · have hQ_card : #Q = #C := ((Finset.mem_powersetCard.mp hQ).2).trans hC.symm
    rw [ite_eq_left hQ, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      card_filter_perm_map_eq C Q hQ_card, hC]
    have hch_eq : N.choose s * (s.factorial * (N - s).factorial) = N.factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial hsN
      linarith
    have hfac_ne : ((s.factorial * (N - s).factorial : ℕ) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero s)
        (Nat.factorial_ne_zero (N - s)))
    have hfac_top : ((s.factorial * (N - s).factorial : ℕ) : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.natCast_ne_top _
    have hch_ne : (N.choose s : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hsN).ne'
    have hch_top : (N.choose s : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [← hch_eq, Nat.cast_mul (N.choose s), ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl hch_ne) (Or.inl hch_top), mul_assoc,
      ENNReal.inv_mul_cancel hfac_ne hfac_top, mul_one]
  · rw [ite_eq_right hQ]
    have hemp : (Finset.univ.filter fun τ : Equiv.Perm (Fin N) ↦ f τ = Q) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro τ _ hτQ
      apply hQ
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ Q, by rw [← hτQ, Finset.card_map, hC]⟩
    simp [hemp]

/-- Cardinality-unconstrained form of `ProbabilityTheory.map_finsetMap_uniformPermMeasure`. -/
theorem map_finsetMap_uniformPermMeasure_card {N : ℕ} (C : Finset (Fin N)) :
    (uniformPermMeasure N).map (fun τ : Equiv.Perm (Fin N) ↦ C.map τ.toEmbedding) =
      uniformSubsetMeasure (Fin N) #C :=
  map_finsetMap_uniformPermMeasure C rfl

/-! ### 2. Permuted Projective-Plane Populations, BIBD Law Invariance, and SRSWOR Variance -/

/-- Discrete measurable space structure on `Projectivization K V`. -/
scoped instance instMeasurableSpaceProjectivization {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] : MeasurableSpace (Projectivization K V) := ⊤

/-- Singleton measurability on `Projectivization K V` equipped with the discrete σ-algebra. -/
scoped instance instMeasurableSingletonClassProjectivization {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] : MeasurableSingletonClass (Projectivization K V) :=
  ⟨fun _ ↦ trivial⟩

section PermutedPopulations

variable {F : Type*} [Field F] [Fintype F]

variable (F) in
/-- Canonical equivalence `Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 +
Fintype.card F + 1)` witnessing `card_pg2`. -/
noncomputable def pg2EquivFin :
    Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1) :=
  Fintype.equivFinOfCardEq card_pg2

variable (F) in
/-- Definitional unfolding of `Projectivization.pg2EquivFin`. -/
theorem pg2EquivFin_def :
    pg2EquivFin F = Fintype.equivFinOfCardEq card_pg2 := rfl

/-- Permuted prescribed block-total vector `L ↦ w_{N, τ(e L)}` on `PG(2, F)` for a point/line
labeling `e` and permutation `τ : Equiv.Perm (Fin N)` (`N = q ^ 2 + q + 1`). -/
noncomputable def pg2PermutedTotals
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1))
    (τ : Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1)))
    (L : Projectivization F (Fin 3 → F)) : ℝ :=
  expQuantileVec (Fintype.card F ^ 2 + Fintype.card F + 1) (τ (e L))

/-- Function-level unfolding of `Projectivization.pg2PermutedTotals`. -/
theorem pg2PermutedTotals_def
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1))
    (τ : Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1))) :
    pg2PermutedTotals e τ =
      fun L ↦ expQuantileVec (Fintype.card F ^ 2 + Fintype.card F + 1) (τ (e L)) := rfl

@[simp, grind =]
theorem pg2PermutedTotals_apply
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1))
    (τ : Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1)))
    (L : Projectivization F (Fin 3 → F)) :
    pg2PermutedTotals e τ L =
      expQuantileVec (Fintype.card F ^ 2 + Fintype.card F + 1) (τ (e L)) := rfl

/-- Exact centering of `pg2PermutedTotals e τ` for every labeling `e` and permutation `τ`. -/
@[grind =]
theorem sum_pg2PermutedTotals
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1))
    (τ : Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1))) :
    ∑ L : Projectivization F (Fin 3 → F), pg2PermutedTotals e τ L = 0 := by
  simpa only [pg2PermutedTotals_apply, Equiv.trans_apply] using
    (e.trans τ).sum_comp (expQuantileVec (Fintype.card F ^ 2 + Fintype.card F + 1)) |>.trans
      (sum_expQuantileVec _)

/-- Permuted finite-population response vector `y_τ = q⁻¹ • (Aᵀ *ᵥ τ(w))` on `PG(2, F)`
realized as `pg2PrescribedPop (pg2PermutedTotals e τ)`. -/
noncomputable def pg2PermutedPop
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1))
    (τ : Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1))) :
    Projectivization F (Fin 3 → F) → ℝ :=
  pg2PrescribedPop (pg2PermutedTotals e τ)

/-- Definitional unfolding of `Projectivization.pg2PermutedPop`. -/
theorem pg2PermutedPop_def
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1))
    (τ : Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1))) :
    pg2PermutedPop e τ = pg2PrescribedPop (pg2PermutedTotals e τ) := rfl

/-- Coordinate evaluation of `pg2PermutedPop e τ P` as `q⁻¹` times the sum of `w_{N, τ(e L)}`
over the `q + 1` blocks `L ∈ pg2LineBlock P` containing `P`. -/
@[simp, grind =]
theorem pg2PermutedPop_apply
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1))
    (τ : Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1)))
    (P : Projectivization F (Fin 3 → F)) :
    pg2PermutedPop e τ P =
      (Fintype.card F : ℝ)⁻¹ *
        ∑ L ∈ pg2LineBlock P,
          expQuantileVec (Fintype.card F ^ 2 + Fintype.card F + 1) (τ (e L)) := by
  rw [pg2PermutedPop_def, pg2PrescribedPop_apply_pg2LineBlock]
  rfl

/-- Exact incidence-matrix inversion `A *ᵥ y_τ = τ(w)` for every `e` and `τ`. -/
theorem pg2IncidenceMatrix_mulVec_pg2PermutedPop
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1))
    (τ : Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1))) :
    pg2IncidenceMatrix F *ᵥ pg2PermutedPop e τ = pg2PermutedTotals e τ :=
  pg2IncidenceMatrix_mulVec_pg2PrescribedPop (sum_pg2PermutedTotals e τ)

/-- The unweighted sample total of `pg2PermutedPop e τ` on any projective line block
`pg2LineBlock L` recovers the assigned coordinate `w_{N, τ(e L)}`. -/
@[grind =]
theorem sampleTotal_pg2LineBlock_pg2PermutedPop
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1))
    (τ : Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1)))
    (L : Projectivization F (Fin 3 → F)) :
    sampleTotal id (pg2PermutedPop e τ) (pg2LineBlock L) =
      expQuantileVec (Fintype.card F ^ 2 + Fintype.card F + 1) (τ (e L)) := by
  rw [sampleTotal_apply, id_eq, pg2PermutedPop_def,
    sum_pg2LineBlock_pg2PrescribedPop (sum_pg2PermutedTotals e τ), pg2PermutedTotals_apply]

/-- **Permutation invariance of the BIBD sample-total distribution**: for every labeling `e` and
every permutation `τ`, the distribution of `sampleTotal id (pg2PermutedPop e τ)` under
`uniformBlockMeasure (pg2Blocks F)` equals `empiricalExpQuantileMeasure N`. -/
theorem map_sampleTotal_uniformBlockMeasure_pg2PermutedPop
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1))
    (τ : Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1))) :
    (uniformBlockMeasure (pg2Blocks F)).map (sampleTotal id (pg2PermutedPop e τ)) =
      empiricalExpQuantileMeasure (Fintype.card F ^ 2 + Fintype.card F + 1) := by
  let blockEquiv : Projectivization F (Fin 3 → F) ≃ {β // β ∈ pg2Blocks F} :=
    Equiv.ofBijective (fun L ↦ ⟨pg2LineBlock L, pg2LineBlock_mem_pg2Blocks L⟩)
      ⟨fun L₁ L₂ h ↦ pg2LineBlock_injective (congrArg Subtype.val h),
        fun ⟨β, hβ⟩ ↦ by
          obtain ⟨L, rfl⟩ := mem_pg2Blocks_iff.mp hβ
          exact ⟨L, rfl⟩⟩
  rw [uniformBlockMeasure_def]
  refine map_uniformOn_perm_eq_empiricalExpQuantileMeasure (pg2Blocks F)
    (sampleTotal id (pg2PermutedPop e τ)) (e.symm.trans blockEquiv) τ fun i ↦ ?_
  change sampleTotal id (pg2PermutedPop e τ) (pg2LineBlock (e.symm i)) = _
  rw [sampleTotal_pg2LineBlock_pg2PermutedPop, e.apply_symm_apply]

/-- Every permuted projective-plane population `pg2PermutedPop e τ` has exact sum `0`
(hence population mean `0`). -/
@[grind =]
theorem sum_pg2PermutedPop
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1))
    (τ : Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1))) :
    ∑ P : Projectivization F (Fin 3 → F), pg2PermutedPop e τ P = 0 :=
  sum_pg2PrescribedPop (sum_pg2PermutedTotals e τ)

/-- Exact squared Euclidean norm identity `∑ P, (y_τ P)^2 = q⁻¹ * ∑ i, w_{N, i}^2` for every
`e` and `τ`. -/
theorem sum_sq_pg2PermutedPop
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1))
    (τ : Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1))) :
    ∑ P : Projectivization F (Fin 3 → F), (pg2PermutedPop e τ P) ^ 2 =
      (Fintype.card F : ℝ)⁻¹ *
        ∑ i : Fin (Fintype.card F ^ 2 + Fintype.card F + 1),
          (expQuantileVec (Fintype.card F ^ 2 + Fintype.card F + 1) i) ^ 2 := by
  rw [pg2PermutedPop_def, sum_sq_pg2PrescribedPop (sum_pg2PermutedTotals e τ)]
  congr 1
  simpa only [pg2PermutedTotals_apply, Equiv.trans_apply] using
    (e.trans τ).sum_comp
      (fun i : Fin (Fintype.card F ^ 2 + Fintype.card F + 1) ↦
        (expQuantileVec (Fintype.card F ^ 2 + Fintype.card F + 1) i) ^ 2)

private lemma pg2_card_bounds :
    2 ≤ Fintype.card F ∧
      7 ≤ Fintype.card F ^ 2 + Fintype.card F + 1 ∧
      Fintype.card F + 1 ≤ Fintype.card F ^ 2 + Fintype.card F + 1 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact ⟨hq, by nlinarith, by nlinarith⟩

/-- Under SRSWOR of size `q + 1`, the sample total of `pg2PermutedPop e τ` has expectation `0`. -/
theorem integral_sampleTotal_srswor_pg2PermutedPop
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1))
    (τ : Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1))) :
    ∫ S, sampleTotal id (pg2PermutedPop e τ) S
      ∂(uniformSubsetMeasure (Projectivization F (Fin 3 → F)) (Fintype.card F + 1)) = 0 := by
  obtain ⟨hq, _, hle⟩ := pg2_card_bounds (F := F)
  have hcard : Fintype.card F + 1 ≤ Fintype.card (Projectivization F (Fin 3 → F)) := by
    rw [card_pg2]; exact hle
  rw [integral_sampleTotal_uniformSubsetMeasure (by omega) hcard, sum_pg2PermutedPop, mul_zero]

/-- Under uniform sampling from `pg2Blocks F`, the sample total of `pg2PermutedPop e τ` has
expectation `0`. -/
theorem integral_sampleTotal_bibd_pg2PermutedPop
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1))
    (τ : Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1))) :
    ∫ S, sampleTotal id (pg2PermutedPop e τ) S ∂(uniformBlockMeasure (pg2Blocks F)) = 0 := by
  obtain ⟨_, hN7, _⟩ := pg2_card_bounds (F := F)
  rw [integral_sampleTotal_uniformBlockMeasure_eq_uniformSubsetMeasure isBIBD_pg2Blocks
    (by omega), integral_sampleTotal_srswor_pg2PermutedPop]

/-- **Exact SRSWOR sample-total variance cancellation**: for every finite field `F`, labeling `e`,
and permutation `τ`, the variance of the SRSWOR sample total of size `q + 1` on
`pg2PermutedPop e τ` equals `N⁻¹ * ∑ i : Fin N, w_{N, i}^2` identically (`N = q ^ 2 + q + 1`). -/
theorem variance_sampleTotal_srswor_pg2PermutedPop_eq_mean_sq
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1))
    (τ : Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1))) :
    Var[sampleTotal id (pg2PermutedPop e τ);
        uniformSubsetMeasure (Projectivization F (Fin 3 → F)) (Fintype.card F + 1)] =
      ((Fintype.card F ^ 2 + Fintype.card F + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin (Fintype.card F ^ 2 + Fintype.card F + 1),
          (expQuantileVec (Fintype.card F ^ 2 + Fintype.card F + 1) i) ^ 2 := by
  obtain ⟨hq, hN7, hle⟩ := pg2_card_bounds (F := F)
  have hcard : Fintype.card F + 1 ≤ Fintype.card (Projectivization F (Fin 3 → F)) := by
    rw [card_pg2]; exact hle
  rw [variance_sampleTotal_uniformSubsetMeasure (by rw [card_pg2]; omega) (by omega) hcard,
    card_pg2, sum_pg2PermutedPop, sum_sq_pg2PermutedPop]
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr (by omega)
  have hq1_pos : 0 < q + 1 := by linarith
  have hN_pos : 0 < q ^ 2 + q + 1 := by positivity
  have hN_cast : ((Fintype.card F ^ 2 + Fintype.card F + 1 : ℕ) : ℝ) = q ^ 2 + q + 1 := by
    push_cast; rfl
  have hn_cast : ((Fintype.card F + 1 : ℕ) : ℝ) = q + 1 := by push_cast; rfl
  rw [hN_cast, hn_cast]
  have hsub1 : q ^ 2 + q + 1 - 1 = q * (q + 1) := by ring
  have hsubn : q ^ 2 + q + 1 - (q + 1) = q ^ 2 := by ring
  rw [hsub1, hsubn]
  field_simp [hq_pos.ne', hq1_pos.ne', hN_pos.ne']
  ring

/-- The BIBD sample-total variance on `pg2PermutedPop e τ` also equals
`N⁻¹ * ∑ i : Fin N, w_{N, i}^2` identically. -/
theorem variance_sampleTotal_bibd_pg2PermutedPop_eq_mean_sq
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1))
    (τ : Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1))) :
    Var[sampleTotal id (pg2PermutedPop e τ); uniformBlockMeasure (pg2Blocks F)] =
      ((Fintype.card F ^ 2 + Fintype.card F + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin (Fintype.card F ^ 2 + Fintype.card F + 1),
          (expQuantileVec (Fintype.card F ^ 2 + Fintype.card F + 1) i) ^ 2 := by
  obtain ⟨_, hN7, _⟩ := pg2_card_bounds (F := F)
  rw [variance_sampleTotal_uniformBlockMeasure_eq_uniformSubsetMeasure isBIBD_pg2Blocks (by omega),
    variance_sampleTotal_srswor_pg2PermutedPop_eq_mean_sq]

end PermutedPopulations

/-! ### 3. SRSWOR Sample-Mean Law of Permuted Coordinates (Subsection 4.2) -/

section CoordinateDistribution

variable {F : Type*} [Field F] [Fintype F]

/-- Pointwise identity expressing `pg2PermutedPop e τ P` as `((q + 1) / q)` times the sample mean
of `expQuantileVec N` over the `(q + 1)`-subset `((pg2LineBlock P).map e.toEmbedding).map
τ.toEmbedding`. -/
theorem pg2PermutedPop_eq_mul_subsetSampleMean
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1))
    (τ : Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1)))
    (P : Projectivization F (Fin 3 → F)) :
    pg2PermutedPop e τ P =
      (((Fintype.card F : ℝ) + 1) / (Fintype.card F : ℝ)) *
        subsetSampleMean id (expQuantileVec (Fintype.card F ^ 2 + Fintype.card F + 1))
          (((pg2LineBlock P).map e.toEmbedding).map τ.toEmbedding) := by
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq1 : (Fintype.card F : ℝ) + 1 ≠ 0 := by positivity
  rw [pg2PermutedPop_apply, subsetSampleMean_apply, id_eq, Finset.card_map, Finset.card_map,
    card_pg2LineBlock, Finset.sum_map, Finset.sum_map, Nat.cast_add, Nat.cast_one]
  simp only [Equiv.coe_toEmbedding]
  field_simp [hq0, hq1]

/-- **Exact SRSWOR distribution of a single permuted coordinate `y_{P, τ}`**: for any fixed
projective point `P`, as `τ` ranges uniformly over `Equiv.Perm (Fin N)`, `pg2PermutedPop e τ P`
has the exact law of `((q + 1) / q) * subsetSampleMean id (expQuantileVec N) S` under
`uniformSubsetMeasure (Fin N) (q + 1)`. -/
theorem map_pg2PermutedPop_uniformPermMeasure
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1))
    (P : Projectivization F (Fin 3 → F)) :
    (uniformPermMeasure (Fintype.card F ^ 2 + Fintype.card F + 1)).map
        (fun τ ↦ pg2PermutedPop e τ P) =
      (uniformSubsetMeasure (Fin (Fintype.card F ^ 2 + Fintype.card F + 1))
          (Fintype.card F + 1)).map
        (fun S ↦ (((Fintype.card F : ℝ) + 1) / (Fintype.card F : ℝ)) *
          subsetSampleMean id (expQuantileVec (Fintype.card F ^ 2 + Fintype.card F + 1)) S) := by
  let C : Finset (Fin (Fintype.card F ^ 2 + Fintype.card F + 1)) :=
    (pg2LineBlock P).map e.toEmbedding
  have hC : #C = Fintype.card F + 1 := by
    rw [Finset.card_map, card_pg2LineBlock]
  have hfun : (fun τ : Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1)) ↦
      pg2PermutedPop e τ P) =
      (fun S ↦ (((Fintype.card F : ℝ) + 1) / (Fintype.card F : ℝ)) *
        subsetSampleMean id (expQuantileVec (Fintype.card F ^ 2 + Fintype.card F + 1)) S) ∘
      (fun τ : Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1)) ↦
        C.map τ.toEmbedding) := by
    ext τ
    exact pg2PermutedPop_eq_mul_subsetSampleMean e τ P
  rw [hfun, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
    map_finsetMap_uniformPermMeasure C hC]

/-- **Joint `(P, τ)` multiset law on `PG(2, F) × Equiv.Perm (Fin N)`**: selecting a population
unit `P` and permutation `τ` uniformly at random produces the exact law of `((q + 1) / q)` times
the SRSWOR sample mean of size `q + 1` from `expQuantileVec N`. -/
theorem map_joint_pg2PermutedPop_uniformOn
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    (uniformOn (Set.univ :
        Set (Projectivization F (Fin 3 → F) ×
          Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1))))).map
        (fun p ↦ pg2PermutedPop e p.2 p.1) =
      (uniformSubsetMeasure (Fin (Fintype.card F ^ 2 + Fintype.card F + 1))
          (Fintype.card F + 1)).map
        (fun S ↦ (((Fintype.card F : ℝ) + 1) / (Fintype.card F : ℝ)) *
          subsetSampleMean id (expQuantileVec (Fintype.card F ^ 2 + Fintype.card F + 1)) S) := by
  classical
  let N := Fintype.card F ^ 2 + Fintype.card F + 1
  let U := Projectivization F (Fin 3 → F)
  let G := Equiv.Perm (Fin N)
  have _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (U × G))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  obtain ⟨_, _, hle⟩ := pg2_card_bounds (F := F)
  have _ : IsProbabilityMeasure (uniformSubsetMeasure (Fin N) (Fintype.card F + 1)) :=
    isProbabilityMeasure_uniformSubsetMeasure (by rw [Fintype.card_fin]; exact hle)
  let g : Finset (Fin N) → ℝ := fun S ↦
    (((Fintype.card F : ℝ) + 1) / (Fintype.card F : ℝ)) *
      subsetSampleMean id (expQuantileVec N) S
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply (measurable_of_finite _) hB,
    Measure.map_apply (measurable_of_finite _) hB,
    ← ofReal_measureReal (measure_ne_top _ _),
    ← ofReal_measureReal (measure_ne_top _ _)]
  congr 1
  have h1 : (uniformOn (Set.univ : Set (U × G))).real ((fun p ↦ pg2PermutedPop e p.2 p.1) ⁻¹' B) =
      (Fintype.card U : ℝ)⁻¹ *
        ∑ P : U, (uniformPermMeasure N).real ((fun τ : G ↦ pg2PermutedPop e τ P) ⁻¹' B) := by
    rw [← map_measureReal_apply (measurable_of_finite _) hB, ← Finset.coe_univ,
      Finset.measureReal_map_uniformOn_finset_apply _ _ hB, Finset.card_univ, Fintype.card_prod,
      Nat.cast_mul]
    have hcard_prod : ((Finset.univ.filter fun p : U × G ↦ pg2PermutedPop e p.2 p.1 ∈ B).card : ℝ) =
        ∑ P : U, ((Finset.univ.filter fun τ : G ↦ pg2PermutedPop e τ P ∈ B).card : ℝ) := by
      simp only [Finset.card_filter, Fintype.sum_prod_type, Nat.cast_sum]
    rw [hcard_prod]
    have hterm : ∀ P : U,
        (uniformPermMeasure N).real ((fun τ : G ↦ pg2PermutedPop e τ P) ⁻¹' B) =
          ((Finset.univ.filter fun τ : G ↦ pg2PermutedPop e τ P ∈ B).card : ℝ) /
            (Fintype.card G : ℝ) := fun P ↦ by
      rw [← map_measureReal_apply (measurable_of_finite _) hB, uniformPermMeasure_def,
        ← Finset.coe_univ, Finset.measureReal_map_uniformOn_finset_apply _ _ hB, Finset.card_univ]
    simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul]
    ring
  have hconst : ∀ P : U,
      (uniformPermMeasure N).real ((fun τ : G ↦ pg2PermutedPop e τ P) ⁻¹' B) =
        (uniformSubsetMeasure (Fin N) (Fintype.card F + 1)).real (g ⁻¹' B) := fun P ↦ by
    rw [← map_measureReal_apply (measurable_of_finite _) hB,
      ← map_measureReal_apply (measurable_of_finite _) hB,
      map_pg2PermutedPop_uniformPermMeasure e P]
  have hU_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [h1, Finset.sum_congr rfl fun P _ ↦ hconst P, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hU_ne, one_mul]

/-- Rescaling `pg2PermutedPop e p.2 p.1` by `q / (q + 1)` on the joint uniform space
`PG(2, F) × Equiv.Perm (Fin N)` yields the exact distribution of the SRSWOR sample mean of size
`q + 1` from `expQuantileVec N`. -/
theorem map_rescaled_joint_pg2PermutedPop_uniformOn
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    (uniformOn (Set.univ :
        Set (Projectivization F (Fin 3 → F) ×
          Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1))))).map
        (fun p ↦ ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) + 1)) *
          pg2PermutedPop e p.2 p.1) =
      (uniformSubsetMeasure (Fin (Fintype.card F ^ 2 + Fintype.card F + 1))
          (Fintype.card F + 1)).map
        (subsetSampleMean id (expQuantileVec (Fintype.card F ^ 2 + Fintype.card F + 1))) := by
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq1 : (Fintype.card F : ℝ) + 1 ≠ 0 := by positivity
  have hcomp :
      (fun p : Projectivization F (Fin 3 → F) ×
          Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1)) ↦
        ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) + 1)) * pg2PermutedPop e p.2 p.1) =
      (fun y : ℝ ↦ ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) + 1)) * y) ∘
        (fun p ↦ pg2PermutedPop e p.2 p.1) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (measurable_of_finite _),
    map_joint_pg2PermutedPop_uniformOn e, Measure.map_map (by fun_prop) (measurable_of_finite _)]
  congr 1
  ext S
  simp only [Function.comp_apply]
  field_simp [hq0, hq1]

end CoordinateDistribution

/-! ### 4. Serfling Tail Bound, Union Bound, Non-Dominating Permutations, and Lindeberg Limit -/

section SerflingAndGoodPermutations

/-- Explicit non-dominance threshold `2 * √3 * (log (q ^ 2 + q + 1)) ^ (3 / 2) / √q`
attaining union-bound failure probability `≤ 2 / N ^ 2` with Serfling constant `c = 1 / 4`. -/
noncomputable def pg2MaxThreshold (q : ℕ) : ℝ :=
  2 * Real.sqrt 3 * (Real.log ((q ^ 2 + q + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) / Real.sqrt (q : ℝ)

/-- Definitional unfolding of `Projectivization.pg2MaxThreshold`. -/
theorem pg2MaxThreshold_def (q : ℕ) :
    pg2MaxThreshold q =
      2 * Real.sqrt 3 * (Real.log ((q ^ 2 + q + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) /
        Real.sqrt (q : ℝ) := rfl

/-- `pg2MaxThreshold q` is nonnegative for every `q : ℕ`. -/
theorem pg2MaxThreshold_nonneg (q : ℕ) : 0 ≤ pg2MaxThreshold q := by
  rw [pg2MaxThreshold_def]
  have hlog : 0 ≤ Real.log ((q ^ 2 + q + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q ^ 2 + q + 1))
  exact div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hlog _)) (Real.sqrt_nonneg _)

/-- Square-root product form of `pg2MaxThreshold q`:
`2 * √3 * log(q ^ 2 + q + 1) * √(log(q ^ 2 + q + 1)) / √q`. -/
theorem pg2MaxThreshold_eq_mul_sqrt (q : ℕ) :
    pg2MaxThreshold q =
      2 * Real.sqrt 3 * Real.log ((q ^ 2 + q + 1 : ℕ) : ℝ) *
        Real.sqrt (Real.log ((q ^ 2 + q + 1 : ℕ) : ℝ)) / Real.sqrt (q : ℝ) := by
  rw [pg2MaxThreshold_def]
  set L : ℝ := Real.log ((q ^ 2 + q + 1 : ℕ) : ℝ)
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q ^ 2 + q + 1))
  have hrpow : L ^ (3 / 2 : ℝ) = L * Real.sqrt L := by
    rcases eq_or_lt_of_le hL0 with h0 | hpos
    · rw [← h0, Real.zero_rpow (by norm_num), zero_mul]
    · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
  rw [hrpow]
  ring

/-- `pg2MaxThreshold q` is strictly positive for `1 ≤ q`. -/
theorem pg2MaxThreshold_pos {q : ℕ} (hq : 1 ≤ q) : 0 < pg2MaxThreshold q := by
  rw [pg2MaxThreshold_eq_mul_sqrt]
  have hN1 : (1 : ℝ) < ((q ^ 2 + q + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by nlinarith : 1 < q ^ 2 + q + 1)
  have hlog : 0 < Real.log ((q ^ 2 + q + 1 : ℕ) : ℝ) := Real.log_pos hN1
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  positivity

section FixedFieldConcentration

variable {F : Type*} [Field F] [Fintype F]

/-- **Serfling exponential tail bound for a single coordinate `y_{P, τ}`**: for any point `P` and
threshold `t ≥ 0`,
`P_τ(|y_{P, τ}| > t) ≤ 2 * exp(-(1 / 4) * q * t ^ 2 / (log N) ^ 2)`. -/
theorem prob_abs_pg2PermutedPop_gt_le
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1))
    (P : Projectivization F (Fin 3 → F)) {t : ℝ} (ht : 0 ≤ t) :
    (uniformPermMeasure (Fintype.card F ^ 2 + Fintype.card F + 1)).real
        {τ | t < |pg2PermutedPop e τ P|} ≤
      2 * Real.exp (-(1 / 4) * (Fintype.card F : ℝ) * t ^ 2 /
        (Real.log ((Fintype.card F ^ 2 + Fintype.card F + 1 : ℕ) : ℝ)) ^ 2) := by
  let q : ℕ := Fintype.card F
  let N : ℕ := q ^ 2 + q + 1
  obtain ⟨hq2, hN7, hle⟩ := pg2_card_bounds (F := F)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let C : Finset (Fin N) := (pg2LineBlock P).map e.toEmbedding
  have hC : #C = q + 1 := by rw [Finset.card_map, card_pg2LineBlock]
  let A : Finset (Fin N) := Finset.univ
  have hA : #A = N := by simp [A]
  have hpre : {τ : Equiv.Perm (Fin N) | t < |pg2PermutedPop e τ P|} =
      (fun τ : Equiv.Perm (Fin N) ↦ C.map τ.toEmbedding) ⁻¹'
        {Q : Finset (Fin N) |
          (q : ℝ) * t <
            |(∑ u ∈ Q, expQuantileVec N u) -
              ((q + 1 : ℕ) : ℝ) * ((∑ u ∈ A, expQuantileVec N u) / (#A : ℝ))|} := by
    ext τ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, sum_expQuantileVec, zero_div, mul_zero,
      sub_zero]
    have hval : pg2PermutedPop e τ P =
        (∑ u ∈ C.map τ.toEmbedding, expQuantileVec N u) / (q : ℝ) := by
      rw [pg2PermutedPop_apply, Finset.sum_map, Finset.sum_map, div_eq_inv_mul]
      rfl
    rw [hval, abs_div, abs_of_pos hq_pos, lt_div_iff₀ hq_pos, mul_comm]
  have hmap_real :
      (uniformPermMeasure N).real {τ | t < |pg2PermutedPop e τ P|} =
        (uniformOn (A.powersetCard (q + 1) : Set (Finset (Fin N)))).real
          {Q : Finset (Fin N) |
            (q : ℝ) * t <
              |(∑ u ∈ Q, expQuantileVec N u) -
                ((q + 1 : ℕ) : ℝ) * ((∑ u ∈ A, expQuantileVec N u) / (#A : ℝ))|} := by
    rw [hpre, ← map_measureReal_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
      map_finsetMap_uniformPermMeasure C hC, uniformSubsetMeasure_def]
  change (uniformPermMeasure N).real {τ | t < |pg2PermutedPop e τ P|} ≤
    2 * Real.exp (-(1 / 4) * (q : ℝ) * t ^ 2 / (Real.log (N : ℝ)) ^ 2)
  rw [hmap_real]
  set a : ℝ := -expQuantileMean N
  set b : ℝ := Real.log (2 * (N : ℝ)) - expQuantileMean N
  have hba_eq : b - a = Real.log (2 * (N : ℝ)) := by dsimp [a, b]; ring
  have hN7' : (7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN7
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by linarith)
  have hab : a ≤ b := by linarith
  have hserf := powersetCard_serfling_tail_lt (A := A) (s := q + 1) (by omega)
    (by rw [hA]; exact hle) hab (fun u _ ↦ expQuantileVec_mem_Icc u) (mul_nonneg hq_pos.le ht)
  refine hserf.trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  set D : ℝ := ((q + 1 : ℕ) : ℝ) * (b - a) ^ 2 * (1 - (((q + 1 : ℕ) : ℝ) - 1) / (#A : ℝ))
  have hfac_pos : 0 < 1 - (((q + 1 : ℕ) : ℝ) - 1) / (#A : ℝ) := by
    rw [hA, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, sub_pos, div_lt_one hN_pos]
    exact_mod_cast (by omega : q < N)
  have hfac_le : 1 - (((q + 1 : ℕ) : ℝ) - 1) / (#A : ℝ) ≤ 1 := by
    rw [hA, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    linarith [div_nonneg hq_pos.le hN_pos.le]
  have hD_pos : 0 < D := by
    dsimp [D]
    rw [hba_eq]
    positivity
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hba_le : b - a ≤ 2 * Real.log (N : ℝ) := by
    rw [hba_eq]
    have hle_sq : 2 * (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hlog := Real.log_le_log (by positivity) hle_sq
    rwa [Real.log_pow, Nat.cast_ofNat] at hlog
  have hba_sq_le : (b - a) ^ 2 ≤ 4 * (Real.log (N : ℝ)) ^ 2 := by
    have h1 : (b - a) ^ 2 ≤ (2 * Real.log (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by rw [hba_eq]; exact hlog2N_pos.le) hba_le 2
    linarith
  have hq1_le : ((q + 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  have hD_le : D ≤ 8 * (q : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    calc D
        ≤ ((q + 1 : ℕ) : ℝ) * (b - a) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hfac_le (by positivity)
      _ = ((q + 1 : ℕ) : ℝ) * (b - a) ^ 2 := mul_one _
      _ ≤ (2 * (q : ℝ)) * (4 * (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul hq1_le hba_sq_le (sq_nonneg _) (by positivity)
      _ = 8 * (q : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
  have hdiv_le :
      2 * ((q : ℝ) * t) ^ 2 / (8 * (q : ℝ) * (Real.log (N : ℝ)) ^ 2) ≤
        2 * ((q : ℝ) * t) ^ 2 / D :=
    div_le_div_of_nonneg_left (by positivity) hD_pos hD_le
  have hsimp :
      2 * ((q : ℝ) * t) ^ 2 / (8 * (q : ℝ) * (Real.log (N : ℝ)) ^ 2) =
        (1 / 4) * (q : ℝ) * t ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
    field_simp [hq_pos.ne', hlogN_pos.ne']
    ring
  have hneg : -2 * ((q : ℝ) * t) ^ 2 / D = -(2 * ((q : ℝ) * t) ^ 2 / D) := by ring
  have hneg_rhs :
      -(1 / 4) * (q : ℝ) * t ^ 2 / (Real.log (N : ℝ)) ^ 2 =
        -((1 / 4) * (q : ℝ) * t ^ 2 / (Real.log (N : ℝ)) ^ 2) := by ring
  rw [hneg, hneg_rhs]
  linarith

/-- **Union bound over all `N` projective points**: for any `t ≥ 0`,
`P_τ(∃ P, |y_{P, τ}| > t) ≤ 2 * N * exp(-(1 / 4) * q * t ^ 2 / (log N) ^ 2)`. -/
theorem prob_exists_abs_pg2PermutedPop_gt_le
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1))
    {t : ℝ} (ht : 0 ≤ t) :
    (uniformPermMeasure (Fintype.card F ^ 2 + Fintype.card F + 1)).real
        {τ | ∃ P, t < |pg2PermutedPop e τ P|} ≤
      2 * ((Fintype.card F ^ 2 + Fintype.card F + 1 : ℕ) : ℝ) *
        Real.exp (-(1 / 4) * (Fintype.card F : ℝ) * t ^ 2 /
          (Real.log ((Fintype.card F ^ 2 + Fintype.card F + 1 : ℕ) : ℝ)) ^ 2) := by
  have hunion :
      {τ : Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1)) |
        ∃ P, t < |pg2PermutedPop e τ P|} =
      ⋃ P ∈ (Finset.univ : Finset (Projectivization F (Fin 3 → F))),
        {τ | t < |pg2PermutedPop e τ P|} := by
    ext τ; simp
  rw [hunion]
  calc (uniformPermMeasure (Fintype.card F ^ 2 + Fintype.card F + 1)).real
          (⋃ P ∈ (Finset.univ : Finset (Projectivization F (Fin 3 → F))),
            {τ | t < |pg2PermutedPop e τ P|})
      ≤ ∑ P ∈ (Finset.univ : Finset (Projectivization F (Fin 3 → F))),
          (uniformPermMeasure (Fintype.card F ^ 2 + Fintype.card F + 1)).real
            {τ | t < |pg2PermutedPop e τ P|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _P ∈ (Finset.univ : Finset (Projectivization F (Fin 3 → F))),
          2 * Real.exp (-(1 / 4) * (Fintype.card F : ℝ) * t ^ 2 /
            (Real.log ((Fintype.card F ^ 2 + Fintype.card F + 1 : ℕ) : ℝ)) ^ 2) :=
        Finset.sum_le_sum fun P _ ↦ prob_abs_pg2PermutedPop_gt_le e P ht
    _ = 2 * ((Fintype.card F ^ 2 + Fintype.card F + 1 : ℕ) : ℝ) *
          Real.exp (-(1 / 4) * (Fintype.card F : ℝ) * t ^ 2 /
            (Real.log ((Fintype.card F ^ 2 + Fintype.card F + 1 : ℕ) : ℝ)) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, card_pg2, nsmul_eq_mul]
        ring

/-- **Explicit `2 / N ^ 2` tail bound at `pg2MaxThreshold`**: under a uniformly random permutation
`τ`, the probability that any coordinate `|pg2PermutedPop e τ P|` exceeds
`pg2MaxThreshold (Fintype.card F)` is at most `2 / N ^ 2`. -/
theorem prob_exists_abs_pg2PermutedPop_gt_threshold_le
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    (uniformPermMeasure (Fintype.card F ^ 2 + Fintype.card F + 1)).real
        {τ | ∃ P, pg2MaxThreshold (Fintype.card F) < |pg2PermutedPop e τ P|} ≤
      2 / ((Fintype.card F ^ 2 + Fintype.card F + 1 : ℕ) : ℝ) ^ 2 := by
  let q : ℕ := Fintype.card F
  let N : ℕ := q ^ 2 + q + 1
  obtain ⟨hq2, hN7, _⟩ := pg2_card_bounds (F := F)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  refine (prob_exists_abs_pg2PermutedPop_gt_le e (pg2MaxThreshold_nonneg q)).trans_eq ?_
  change 2 * (N : ℝ) * Real.exp (-(1 / 4) * (q : ℝ) * (pg2MaxThreshold q) ^ 2 /
      (Real.log (N : ℝ)) ^ 2) = 2 / (N : ℝ) ^ 2
  have hsq : (pg2MaxThreshold q) ^ 2 = 12 * (Real.log (N : ℝ)) ^ 3 / (q : ℝ) := by
    rw [pg2MaxThreshold_eq_mul_sqrt, div_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt hlogN_pos.le, Real.sq_sqrt hq_pos.le]
    change (2 ^ 2 * 3 * (Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ)) / (q : ℝ) = _
    ring
  have hexp_arg :
      -(1 / 4) * (q : ℝ) * (pg2MaxThreshold q) ^ 2 / (Real.log (N : ℝ)) ^ 2 =
        Real.log (((N : ℝ) ^ 3)⁻¹) := by
    rw [hsq, Real.log_inv, Real.log_pow, Nat.cast_ofNat]
    field_simp [hq_pos.ne', hlogN_pos.ne']
    ring
  rw [hexp_arg, Real.exp_log (by positivity)]
  field_simp [hN_pos.ne']

/-- **High-probability uniform coordinate bound**: a uniformly chosen permutation `τ` satisfies
`∀ P, |pg2PermutedPop e τ P| ≤ pg2MaxThreshold (Fintype.card F)` with probability at least
`1 - 2 / N ^ 2`. -/
theorem one_sub_two_div_sq_le_prob_forall_abs_pg2PermutedPop_le
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    1 - 2 / ((Fintype.card F ^ 2 + Fintype.card F + 1 : ℕ) : ℝ) ^ 2 ≤
      (uniformPermMeasure (Fintype.card F ^ 2 + Fintype.card F + 1)).real
        {τ | ∀ P, |pg2PermutedPop e τ P| ≤ pg2MaxThreshold (Fintype.card F)} := by
  let S : Set (Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1))) :=
    {τ | ∃ P, pg2MaxThreshold (Fintype.card F) < |pg2PermutedPop e τ P|}
  have hcompl :
      {τ : Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1)) |
        ∀ P, |pg2PermutedPop e τ P| ≤ pg2MaxThreshold (Fintype.card F)} = Sᶜ := by
    ext τ
    simp [S, not_lt]
  have hreal_compl :
      (uniformPermMeasure (Fintype.card F ^ 2 + Fintype.card F + 1)).real Sᶜ =
        1 - (uniformPermMeasure (Fintype.card F ^ 2 + Fintype.card F + 1)).real S := by
    rw [measureReal_def, prob_compl_eq_one_sub (Set.toFinite S).measurableSet,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, measureReal_def]
  rw [hcompl, hreal_compl]
  linarith [prob_exists_abs_pg2PermutedPop_gt_threshold_le e]

/-- **Unconditional existence of a non-dominating permutation**: for every finite field `F` and
every point/line labeling `e`, there exists a permutation `τ` such that
`|pg2PermutedPop e τ P| ≤ pg2MaxThreshold (Fintype.card F)` for all `P ∈ PG(2, F)`. -/
theorem exists_perm_forall_abs_pg2PermutedPop_le
    (e : Projectivization F (Fin 3 → F) ≃ Fin (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    ∃ τ : Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1)),
      ∀ P : Projectivization F (Fin 3 → F),
        |pg2PermutedPop e τ P| ≤ pg2MaxThreshold (Fintype.card F) := by
  obtain ⟨_, hN7, _⟩ := pg2_card_bounds (F := F)
  have hN_sq : (49 : ℝ) ≤ ((Fintype.card F ^ 2 + Fintype.card F + 1 : ℕ) : ℝ) ^ 2 := by
    have : (7 : ℝ) ≤ ((Fintype.card F ^ 2 + Fintype.card F + 1 : ℕ) : ℝ) := by exact_mod_cast hN7
    nlinarith
  have hdiv : 2 / ((Fintype.card F ^ 2 + Fintype.card F + 1 : ℕ) : ℝ) ^ 2 < 1 := by
    have hle : 2 / ((Fintype.card F ^ 2 + Fintype.card F + 1 : ℕ) : ℝ) ^ 2 ≤ 2 / 49 :=
      div_le_div_of_nonneg_left zero_le_two (by norm_num) hN_sq
    linarith
  have hprob_pos :
      0 < (uniformPermMeasure (Fintype.card F ^ 2 + Fintype.card F + 1)).real
        {τ | ∀ P, |pg2PermutedPop e τ P| ≤ pg2MaxThreshold (Fintype.card F)} :=
    lt_of_lt_of_le (by linarith) (one_sub_two_div_sq_le_prob_forall_abs_pg2PermutedPop_le e)
  by_contra hall
  have hemp :
      {τ : Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1)) |
        ∀ P, |pg2PermutedPop e τ P| ≤ pg2MaxThreshold (Fintype.card F)} = ∅ := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hτ ↦ hall ⟨τ, hτ⟩
  rw [hemp, measureReal_empty] at hprob_pos
  exact lt_irrefl 0 hprob_pos

variable (F) in
/-- Chosen non-dominating permutation `τ_F` on `Fin (q ^ 2 + q + 1)` satisfying the uniform
coordinate bound `pg2MaxThreshold (Fintype.card F)` relative to `pg2EquivFin F`. -/
noncomputable def pg2GoodPerm :
    Equiv.Perm (Fin (Fintype.card F ^ 2 + Fintype.card F + 1)) :=
  (exists_perm_forall_abs_pg2PermutedPop_le (pg2EquivFin F)).choose

variable (F) in
/-- Definitional unfolding of `Projectivization.pg2GoodPerm`. -/
theorem pg2GoodPerm_def :
    pg2GoodPerm F = (exists_perm_forall_abs_pg2PermutedPop_le (pg2EquivFin F)).choose := rfl

/-- Specification of `pg2GoodPerm F`: every coordinate of
`pg2PermutedPop (pg2EquivFin F) (pg2GoodPerm F)` has absolute value at most
`pg2MaxThreshold (Fintype.card F)`. -/
theorem abs_pg2PermutedPop_pg2GoodPerm_le (P : Projectivization F (Fin 3 → F)) :
    |pg2PermutedPop (pg2EquivFin F) (pg2GoodPerm F) P| ≤ pg2MaxThreshold (Fintype.card F) :=
  (exists_perm_forall_abs_pg2PermutedPop_le (pg2EquivFin F)).choose_spec P

variable (F) in
/-- Chosen finite-population response `y_F = q⁻¹ • (Aᵀ *ᵥ τ_F(w))` on `PG(2, F)` with
simultaneously prescribed exponential-quantile BIBD totals and `pg2MaxThreshold`-bounded
coordinates. -/
noncomputable def pg2CounterexamplePop : Projectivization F (Fin 3 → F) → ℝ :=
  pg2PermutedPop (pg2EquivFin F) (pg2GoodPerm F)

variable (F) in
/-- Definitional unfolding of `Projectivization.pg2CounterexamplePop`. -/
theorem pg2CounterexamplePop_def :
    pg2CounterexamplePop F = pg2PermutedPop (pg2EquivFin F) (pg2GoodPerm F) := rfl

/-- Uniform sup-norm bound on `pg2CounterexamplePop F`:
`∀ P, |pg2CounterexamplePop F P| ≤ pg2MaxThreshold (Fintype.card F)`. -/
theorem abs_pg2CounterexamplePop_le (P : Projectivization F (Fin 3 → F)) :
    |pg2CounterexamplePop F P| ≤ pg2MaxThreshold (Fintype.card F) :=
  abs_pg2PermutedPop_pg2GoodPerm_le P

/-- Exact centering `∑ P, pg2CounterexamplePop F P = 0`. -/
@[simp, grind =]
theorem sum_pg2CounterexamplePop :
    ∑ P : Projectivization F (Fin 3 → F), pg2CounterexamplePop F P = 0 :=
  sum_pg2PermutedPop (pg2EquivFin F) (pg2GoodPerm F)

/-- Exact squared Euclidean norm `∑ P, (pg2CounterexamplePop F P) ^ 2 = q⁻¹ * ∑ i, w_{N, i} ^ 2`. -/
theorem sum_sq_pg2CounterexamplePop :
    ∑ P : Projectivization F (Fin 3 → F), (pg2CounterexamplePop F P) ^ 2 =
      (Fintype.card F : ℝ)⁻¹ *
        ∑ i : Fin (Fintype.card F ^ 2 + Fintype.card F + 1),
          (expQuantileVec (Fintype.card F ^ 2 + Fintype.card F + 1) i) ^ 2 :=
  sum_sq_pg2PermutedPop (pg2EquivFin F) (pg2GoodPerm F)

/-- Under uniform sampling from `pg2Blocks F`, the sample total of `pg2CounterexamplePop F` has
exact distribution `empiricalExpQuantileMeasure N`. -/
theorem map_sampleTotal_uniformBlockMeasure_pg2CounterexamplePop :
    (uniformBlockMeasure (pg2Blocks F)).map (sampleTotal id (pg2CounterexamplePop F)) =
      empiricalExpQuantileMeasure (Fintype.card F ^ 2 + Fintype.card F + 1) :=
  map_sampleTotal_uniformBlockMeasure_pg2PermutedPop (pg2EquivFin F) (pg2GoodPerm F)

/-- Exact SRSWOR sample-total variance on `pg2CounterexamplePop F`:
`Var[T_SRS] = N⁻¹ * ∑ i : Fin N, w_{N, i} ^ 2`. -/
theorem variance_sampleTotal_srswor_pg2CounterexamplePop_eq_mean_sq :
    Var[sampleTotal id (pg2CounterexamplePop F);
        uniformSubsetMeasure (Projectivization F (Fin 3 → F)) (Fintype.card F + 1)] =
      ((Fintype.card F ^ 2 + Fintype.card F + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin (Fintype.card F ^ 2 + Fintype.card F + 1),
          (expQuantileVec (Fintype.card F ^ 2 + Fintype.card F + 1) i) ^ 2 :=
  variance_sampleTotal_srswor_pg2PermutedPop_eq_mean_sq (pg2EquivFin F) (pg2GoodPerm F)

/-- Exact BIBD sample-total variance on `pg2CounterexamplePop F`:
`Var[T_BIBD] = N⁻¹ * ∑ i : Fin N, w_{N, i} ^ 2`. -/
theorem variance_sampleTotal_bibd_pg2CounterexamplePop_eq_mean_sq :
    Var[sampleTotal id (pg2CounterexamplePop F); uniformBlockMeasure (pg2Blocks F)] =
      ((Fintype.card F ^ 2 + Fintype.card F + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin (Fintype.card F ^ 2 + Fintype.card F + 1),
          (expQuantileVec (Fintype.card F ^ 2 + Fintype.card F + 1) i) ^ 2 :=
  variance_sampleTotal_bibd_pg2PermutedPop_eq_mean_sq (pg2EquivFin F) (pg2GoodPerm F)

end FixedFieldConcentration

private lemma tendsto_pow_log_div_sqrt_atTop (m : ℕ) :
    Tendsto (fun q : ℕ ↦ (Real.log (q : ℝ)) ^ m / Real.sqrt (q : ℝ)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun q : ℕ ↦ Real.sqrt (q : ℝ)) atTop atTop := by
    refine Filter.tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil ((max B 0) ^ 2))] with q hq
    have hq_real : (max B 0) ^ 2 ≤ (q : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hq)
    calc B ≤ max B 0 := le_max_left _ _
      _ = Real.sqrt ((max B 0) ^ 2) := (Real.sqrt_sq (le_max_right B 0)).symm
      _ ≤ Real.sqrt (q : ℝ) := Real.sqrt_le_sqrt hq_real
  have hbase : Tendsto (fun u : ℝ ↦ (2 ^ m : ℝ) * ((Real.log u) ^ m / u)) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero, mul_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 m one_ne_zero).const_mul (2 ^ m : ℝ)
  refine (hbase.comp hsqrt).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  dsimp only [Function.comp_def]
  have hlog : Real.log (q : ℝ) = 2 * Real.log (Real.sqrt (q : ℝ)) := by
    conv_lhs => rw [← Real.sq_sqrt hq0]
    rw [Real.log_pow, Nat.cast_ofNat]
  rw [hlog, mul_pow, mul_div_assoc]

/-- **Asymptotic vanishing of `pg2MaxThreshold`**:
`pg2MaxThreshold q = 2 * √3 * (log(q ^ 2 + q + 1)) ^ (3 / 2) / √q → 0` as `q → ∞`. -/
theorem tendsto_pg2MaxThreshold_atTop : Tendsto pg2MaxThreshold atTop (𝓝 0) := by
  have hupper : Tendsto
      (fun q : ℕ ↦ 18 * Real.sqrt 3 * ((Real.log (q : ℝ)) ^ 2 / Real.sqrt (q : ℝ)) +
        6 * Real.sqrt 3 * ((Real.log (q : ℝ)) ^ 1 / Real.sqrt (q : ℝ)))
      atTop (𝓝 0) := by
    simpa using
      ((tendsto_pow_log_div_sqrt_atTop 2).const_mul (18 * Real.sqrt 3)).add
        ((tendsto_pow_log_div_sqrt_atTop 1).const_mul (6 * Real.sqrt 3))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall pg2MaxThreshold_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2] with q hq
  rw [pg2MaxThreshold_eq_mul_sqrt]
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hN_le_cube : ((q ^ 2 + q + 1 : ℕ) : ℝ) ≤ (q : ℝ) ^ 3 := by
    push_cast
    have hcube : 2 * (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_right hq2 (sq_nonneg (q : ℝ))
      linarith
    have hquad : (q : ℝ) + 1 ≤ (q : ℝ) ^ 2 := by nlinarith
    linarith
  have hlogN_nonneg : 0 ≤ Real.log ((q ^ 2 + q + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q ^ 2 + q + 1))
  have hlogN_le : Real.log ((q ^ 2 + q + 1 : ℕ) : ℝ) ≤ 3 * Real.log (q : ℝ) := by
    have h := Real.log_le_log (by positivity) hN_le_cube
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hsqrt_log_le :
      Real.sqrt (Real.log ((q ^ 2 + q + 1 : ℕ) : ℝ)) ≤ 3 * Real.log (q : ℝ) + 1 := by
    have hlogq_nonneg : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
    refine (Real.sqrt_le_sqrt hlogN_le).trans ?_
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  calc 2 * Real.sqrt 3 * Real.log ((q ^ 2 + q + 1 : ℕ) : ℝ) *
          Real.sqrt (Real.log ((q ^ 2 + q + 1 : ℕ) : ℝ)) / Real.sqrt (q : ℝ)
      ≤ 2 * Real.sqrt 3 * (3 * Real.log (q : ℝ)) * (3 * Real.log (q : ℝ) + 1) /
          Real.sqrt (q : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hsqrt_pos.le
        have h1 : 2 * Real.sqrt 3 * Real.log ((q ^ 2 + q + 1 : ℕ) : ℝ) ≤
            2 * Real.sqrt 3 * (3 * Real.log (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogN_le (by positivity)
        exact mul_le_mul h1 hsqrt_log_le (Real.sqrt_nonneg _)
          (mul_nonneg (by positivity) (by linarith))
    _ = 18 * Real.sqrt 3 * ((Real.log (q : ℝ)) ^ 2 / Real.sqrt (q : ℝ)) +
          6 * Real.sqrt 3 * ((Real.log (q : ℝ)) ^ 1 / Real.sqrt (q : ℝ)) := by
        field_simp [hsqrt_pos.ne']
        ring

/-- Along any family of finite fields `F k` with `Fintype.card (F k) → ∞`, the maximum absolute
coordinate `sup'_P |pg2CounterexamplePop (F k) P|` converges to `0`. -/
theorem tendsto_sup_abs_pg2CounterexamplePop {ι : Type*} {l : Filter ι}
    {F : ι → Type*} [∀ k, Field (F k)] [∀ k, Fintype (F k)]
    (hq : Tendsto (fun k ↦ Fintype.card (F k)) l atTop) :
    Tendsto
      (fun k ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun P : Projectivization (F k) (Fin 3 → F k) ↦ |pg2CounterexamplePop (F k) P|))
      l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pg2MaxThreshold_atTop.comp hq) ?_ ?_
  · exact Eventually.of_forall fun k ↦
      (abs_nonneg _).trans
        (Finset.le_sup' (fun P ↦ |pg2CounterexamplePop (F k) P|)
          (Finset.mem_univ (Classical.arbitrary _)))
  · exact Eventually.of_forall fun k ↦
      Finset.sup'_le Finset.univ_nonempty _ fun P _ ↦ abs_pg2CounterexamplePop_le P

/-- Along any family of finite fields `F k` with `Fintype.card (F k) → ∞`, the SRSWOR sample-total
variance on `pg2PermutedPop (e k) (τ k)` converges to `1` for every choice of `e k` and `τ k`. -/
theorem tendsto_variance_sampleTotal_srswor_pg2PermutedPop {ι : Type*} {l : Filter ι}
    {F : ι → Type*} [∀ k, Field (F k)] [∀ k, Fintype (F k)]
    (e : ∀ k, Projectivization (F k) (Fin 3 → F k) ≃
      Fin (Fintype.card (F k) ^ 2 + Fintype.card (F k) + 1))
    (τ : ∀ k, Equiv.Perm (Fin (Fintype.card (F k) ^ 2 + Fintype.card (F k) + 1)))
    (hq : Tendsto (fun k ↦ Fintype.card (F k)) l atTop) :
    Tendsto
      (fun k ↦ Var[sampleTotal id (pg2PermutedPop (e k) (τ k));
        uniformSubsetMeasure (Projectivization (F k) (Fin 3 → F k))
          (Fintype.card (F k) + 1)])
      l (𝓝 1) := by
  have hN : Tendsto (fun k ↦ Fintype.card (F k) ^ 2 + Fintype.card (F k) + 1) l atTop :=
    tendsto_atTop_mono (fun k ↦ by nlinarith) hq
  simpa only [variance_sampleTotal_srswor_pg2PermutedPop_eq_mean_sq] using
    tendsto_mean_sq_expQuantileVec_comp hN

/-- Along any family of finite fields `F k` with `Fintype.card (F k) → ∞`, the SRSWOR Lindeberg
denominator `n_k⁻¹ * ∑ P, (y_{P, τ_k} - Ȳ_{N_k}) ^ 2` converges to `1` for every `e k` and
`τ k`. -/
theorem tendsto_lindeberg_denom_pg2PermutedPop {ι : Type*} {l : Filter ι}
    {F : ι → Type*} [∀ k, Field (F k)] [∀ k, Fintype (F k)]
    (e : ∀ k, Projectivization (F k) (Fin 3 → F k) ≃
      Fin (Fintype.card (F k) ^ 2 + Fintype.card (F k) + 1))
    (τ : ∀ k, Equiv.Perm (Fin (Fintype.card (F k) ^ 2 + Fintype.card (F k) + 1)))
    (hq : Tendsto (fun k ↦ Fintype.card (F k)) l atTop) :
    Tendsto
      (fun k ↦ ((Fintype.card (F k) + 1 : ℕ) : ℝ)⁻¹ *
        ∑ P : Projectivization (F k) (Fin 3 → F k),
          (pg2PermutedPop (e k) (τ k) P -
            (Fintype.card (Projectivization (F k) (Fin 3 → F k)) : ℝ)⁻¹ *
              ∑ Q : Projectivization (F k) (Fin 3 → F k), pg2PermutedPop (e k) (τ k) Q) ^ 2)
      l (𝓝 1) := by
  let N : ι → ℕ := fun k ↦ Fintype.card (F k) ^ 2 + Fintype.card (F k) + 1
  have hN : Tendsto N l atTop := tendsto_atTop_mono (fun k ↦ by dsimp [N]; nlinarith) hq
  have hprod_atTop : Tendsto
      (fun k ↦ (((Fintype.card (F k) + 1 : ℕ) : ℝ) * (Fintype.card (F k) : ℝ))) l atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) (tendsto_natCast_atTop_atTop.comp hq)
    dsimp only [Function.comp_def]
    have h1 : (1 : ℝ) ≤ ((Fintype.card (F k) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_left 1 (Fintype.card (F k))
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) h1
  have hrat : Tendsto
      (fun k ↦ 1 + (((Fintype.card (F k) + 1 : ℕ) : ℝ) * (Fintype.card (F k) : ℝ))⁻¹)
      l (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hprod_atTop)
  have hlim : Tendsto
      (fun k ↦ (1 + (((Fintype.card (F k) + 1 : ℕ) : ℝ) * (Fintype.card (F k) : ℝ))⁻¹) *
        ((N k : ℝ)⁻¹ * ∑ i : Fin (N k), (expQuantileVec (N k) i) ^ 2))
      l (𝓝 1) := by
    simpa using hrat.mul (tendsto_mean_sq_expQuantileVec_comp hN)
  refine hlim.congr fun k ↦ ?_
  obtain ⟨hq2, _, _⟩ := pg2_card_bounds (F := F k)
  have hqk : (Fintype.card (F k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq1k : ((Fintype.card (F k) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNk : (N k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [N]; omega)
  simp only [sum_pg2PermutedPop, mul_zero, sub_zero, sum_sq_pg2PermutedPop]
  have hN_cast : (N k : ℝ) = ((Fintype.card (F k) + 1 : ℕ) : ℝ) * (Fintype.card (F k) : ℝ) + 1 := by
    dsimp [N]; push_cast; ring
  field_simp [hqk, hq1k, hNk]
  rw [hN_cast]

/-- General SRSWOR Lindeberg ratio convergence: for any choices `e k` and `τ k` whose maximum
coordinate `sup'_P |pg2PermutedPop (e k) (τ k) P|` converges to `0` as `Fintype.card (F k) → ∞`,
the finite-population Lindeberg ratio `(max_P (y_P - Ȳ_N)^2) / (n⁻¹ * ∑_P (y_P - Ȳ_N)^2)`
converges to `0`. -/
theorem tendsto_lindeberg_ratio_pg2PermutedPop_of_tendsto_zero {ι : Type*} {l : Filter ι}
    {F : ι → Type*} [∀ k, Field (F k)] [∀ k, Fintype (F k)]
    (e : ∀ k, Projectivization (F k) (Fin 3 → F k) ≃
      Fin (Fintype.card (F k) ^ 2 + Fintype.card (F k) + 1))
    (τ : ∀ k, Equiv.Perm (Fin (Fintype.card (F k) ^ 2 + Fintype.card (F k) + 1)))
    (hq : Tendsto (fun k ↦ Fintype.card (F k)) l atTop)
    (hmax : Tendsto
      (fun k ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun P : Projectivization (F k) (Fin 3 → F k) ↦ |pg2PermutedPop (e k) (τ k) P|))
      l (𝓝 0)) :
    Tendsto
      (fun k ↦
        (Finset.univ.sup' Finset.univ_nonempty
          (fun P : Projectivization (F k) (Fin 3 → F k) ↦
            (pg2PermutedPop (e k) (τ k) P -
              (Fintype.card (Projectivization (F k) (Fin 3 → F k)) : ℝ)⁻¹ *
                ∑ Q : Projectivization (F k) (Fin 3 → F k), pg2PermutedPop (e k) (τ k) Q) ^ 2)) /
        (((Fintype.card (F k) + 1 : ℕ) : ℝ)⁻¹ *
          ∑ P : Projectivization (F k) (Fin 3 → F k),
            (pg2PermutedPop (e k) (τ k) P -
              (Fintype.card (Projectivization (F k) (Fin 3 → F k)) : ℝ)⁻¹ *
                ∑ Q : Projectivization (F k) (Fin 3 → F k), pg2PermutedPop (e k) (τ k) Q) ^ 2))
      l (𝓝 0) := by
  let g := fun k (P : Projectivization (F k) (Fin 3 → F k)) ↦
    (pg2PermutedPop (e k) (τ k) P -
      (Fintype.card (Projectivization (F k) (Fin 3 → F k)) : ℝ)⁻¹ *
        ∑ Q : Projectivization (F k) (Fin 3 → F k), pg2PermutedPop (e k) (τ k) Q) ^ 2
  have hnum : Tendsto (fun k ↦ Finset.univ.sup' Finset.univ_nonempty (g k)) l (𝓝 0) := by
    have hsq0 : Tendsto
        (fun k ↦ (Finset.univ.sup' Finset.univ_nonempty
          (fun P : Projectivization (F k) (Fin 3 → F k) ↦ |pg2PermutedPop (e k) (τ k) P|)) ^ 2)
        l (𝓝 0) := by
      simpa using hmax.pow 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq0
      (Eventually.of_forall fun k ↦
        (sq_nonneg _).trans
          (Finset.le_sup' (g k) (Finset.mem_univ (Classical.arbitrary _))))
      (Eventually.of_forall fun k ↦ ?_)
    refine Finset.sup'_le Finset.univ_nonempty _ fun P _ ↦ ?_
    dsimp [g]
    rw [sum_pg2PermutedPop, mul_zero, sub_zero, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (Finset.le_sup' (fun R ↦ |pg2PermutedPop (e k) (τ k) R|) (Finset.mem_univ P)) 2
  have hdiv := hnum.div (tendsto_lindeberg_denom_pg2PermutedPop e τ hq) one_ne_zero
  rw [zero_div] at hdiv
  exact hdiv

/-- **SRSWOR Lindeberg condition for `pg2CounterexamplePop`**: along any family of finite fields
`F k` with `Fintype.card (F k) → ∞`, the finite-population Lindeberg ratio of
`pg2CounterexamplePop (F k)` converges to `0`. -/
theorem tendsto_lindeberg_ratio_pg2CounterexamplePop {ι : Type*} {l : Filter ι}
    {F : ι → Type*} [∀ k, Field (F k)] [∀ k, Fintype (F k)]
    (hq : Tendsto (fun k ↦ Fintype.card (F k)) l atTop) :
    Tendsto
      (fun k ↦
        (Finset.univ.sup' Finset.univ_nonempty
          (fun P : Projectivization (F k) (Fin 3 → F k) ↦
            (pg2CounterexamplePop (F k) P -
              (Fintype.card (Projectivization (F k) (Fin 3 → F k)) : ℝ)⁻¹ *
                ∑ Q : Projectivization (F k) (Fin 3 → F k), pg2CounterexamplePop (F k) Q) ^ 2)) /
        (((Fintype.card (F k) + 1 : ℕ) : ℝ)⁻¹ *
          ∑ P : Projectivization (F k) (Fin 3 → F k),
            (pg2CounterexamplePop (F k) P -
              (Fintype.card (Projectivization (F k) (Fin 3 → F k)) : ℝ)⁻¹ *
                ∑ Q : Projectivization (F k) (Fin 3 → F k), pg2CounterexamplePop (F k) Q) ^ 2))
      l (𝓝 0) :=
  tendsto_lindeberg_ratio_pg2PermutedPop_of_tendsto_zero
    (fun k ↦ pg2EquivFin (F k)) (fun k ↦ pg2GoodPerm (F k)) hq
    (tendsto_sup_abs_pg2CounterexamplePop hq)

end SerflingAndGoodPermutations

/-! ### 5. Numerical Demonstration (`GaloisField 2 10`, $q = 1024, N = 1{,}049{,}601$) -/

/-- Canonical `Fintype` instance on `GaloisField p m` induced by `GaloisField`'s finiteness over
`ZMod p`. -/
noncomputable scoped instance instFintypeGaloisField (p m : ℕ) [Fact p.Prime] :
    Fintype (GaloisField p m) :=
  Fintype.ofFinite (GaloisField p m)

/-- The finite field `GF(2 ^ 10) = GaloisField 2 10` has cardinality `1024`. -/
theorem card_galoisField_two_ten : Fintype.card (GaloisField 2 10) = 1024 := by
  rw [Fintype.card_eq_nat_card, card_galoisField 2 10 (by norm_num)]
  norm_num

/-- The projective plane `PG(2, GF(2 ^ 10))` contains `1024 ^ 2 + 1024 + 1 = 1049601` points. -/
theorem card_pg2_galoisField_two_ten :
    Fintype.card (Projectivization (GaloisField 2 10) (Fin 3 → GaloisField 2 10)) = 1049601 := by
  rw [card_pg2, card_galoisField_two_ten]
  norm_num

/-- Every projective line block in `PG(2, GF(2 ^ 10))` has size `1025`. -/
theorem card_pg2LineBlock_galoisField_two_ten
    (L : Projectivization (GaloisField 2 10) (Fin 3 → GaloisField 2 10)) :
    #(pg2LineBlock L) = 1025 := by
  rw [card_pg2LineBlock, card_galoisField_two_ten]

/-- The line blocks `pg2Blocks (GaloisField 2 10)` form a symmetric `(1049601, 1025, 1)`-BIBD. -/
theorem isSymmetricBIBD_pg2Blocks_galoisField_two_ten :
    (pg2Blocks (GaloisField 2 10)).IsSymmetricBIBD 1049601 1025 1 := by
  have h := isSymmetricBIBD_pg2Blocks_galoisField 2 10 (by norm_num)
  exact h

/-- Cyclic Singer difference-set representation for Section 5 (`q = 1024, N = 1049601, n = 1025`):
there exist a cyclic point labeling `e : ZMod 1049601 ≃ PG(2, GF(2 ^ 10))` and a Singer
`(1049601, 1025, 1)`-difference set `D : Finset (ZMod 1049601)` whose cyclic translates generate
`pg2Blocks (GaloisField 2 10)`. -/
theorem exists_cyclic_singer_pg2Blocks_galoisField_two_ten :
    ∃ (e : ZMod 1049601 ≃
        Projectivization (GaloisField 2 10) (Fin 3 → GaloisField 2 10))
      (D : Finset (ZMod 1049601)),
      D.IsDifferenceSet 1049601 1025 1 ∧
      D.differenceSetDevelopment.map (Finset.mapEmbedding e.toEmbedding).toEmbedding =
        pg2Blocks (GaloisField 2 10) :=
  exists_cyclic_singer_pg2Blocks_galoisField 2 10 (by norm_num)

/-- **Section 5 single-random-permutation concentration guarantee**: for `GaloisField 2 10`
(`q = 1024, N = 1049601`), a single uniformly random permutation `τ` satisfies
`∀ P, |pg2PermutedPop (pg2EquivFin _) τ P| ≤ pg2MaxThreshold 1024` with probability at least
`1 - 2 / 1049601 ^ 2`. -/
theorem prob_forall_abs_pg2PermutedPop_galoisField_two_ten_ge :
    1 - 2 / (1049601 : ℝ) ^ 2 ≤
      (uniformPermMeasure
        (Fintype.card (GaloisField 2 10) ^ 2 + Fintype.card (GaloisField 2 10) + 1)).real
        {τ | ∀ P,
          |pg2PermutedPop (pg2EquivFin (GaloisField 2 10)) τ P| ≤ pg2MaxThreshold 1024} := by
  have h := one_sub_two_div_sq_le_prob_forall_abs_pg2PermutedPop_le
    (pg2EquivFin (GaloisField 2 10))
  have hN : ((Fintype.card (GaloisField 2 10) ^ 2 + Fintype.card (GaloisField 2 10) + 1 : ℕ) : ℝ) =
      (1049601 : ℝ) := by
    rw [card_galoisField_two_ten]
    norm_num
  rw [← hN, ← show pg2MaxThreshold (Fintype.card (GaloisField 2 10)) = pg2MaxThreshold 1024 by
    rw [card_galoisField_two_ten]]
  exact h

/-- **Section 5 exact BIBD sample-total distribution**: for every permutation `τ`, the sample total
of `pg2PermutedPop (pg2EquivFin (GaloisField 2 10)) τ` under uniform block sampling from
`pg2Blocks (GaloisField 2 10)` has exact law `empiricalExpQuantileMeasure 1049601`. -/
theorem map_sampleTotal_bibd_galoisField_two_ten
    (τ : Equiv.Perm
      (Fin (Fintype.card (GaloisField 2 10) ^ 2 + Fintype.card (GaloisField 2 10) + 1))) :
    (uniformBlockMeasure (pg2Blocks (GaloisField 2 10))).map
        (sampleTotal id (pg2PermutedPop (pg2EquivFin (GaloisField 2 10)) τ)) =
      empiricalExpQuantileMeasure 1049601 := by
  rw [map_sampleTotal_uniformBlockMeasure_pg2PermutedPop, card_galoisField_two_ten]
  norm_num

/-- **Section 5 exact SRSWOR sample-total variance**: for every permutation `τ`, the variance of
the size-`1025` SRSWOR sample total on `pg2PermutedPop (pg2EquivFin (GaloisField 2 10)) τ` equals
`1049601⁻¹ * ∑ i : Fin 1049601, (expQuantileVec 1049601 i) ^ 2`. -/
theorem variance_sampleTotal_srswor_galoisField_two_ten
    (τ : Equiv.Perm
      (Fin (Fintype.card (GaloisField 2 10) ^ 2 + Fintype.card (GaloisField 2 10) + 1))) :
    Var[sampleTotal id (pg2PermutedPop (pg2EquivFin (GaloisField 2 10)) τ);
        uniformSubsetMeasure
          (Projectivization (GaloisField 2 10) (Fin 3 → GaloisField 2 10)) 1025] =
      (1049601 : ℝ)⁻¹ * ∑ i : Fin 1049601, (expQuantileVec 1049601 i) ^ 2 := by
  have hn : Fintype.card (GaloisField 2 10) + 1 = 1025 := by
    rw [card_galoisField_two_ten]
  have hN : Fintype.card (GaloisField 2 10) ^ 2 + Fintype.card (GaloisField 2 10) + 1 =
      1049601 := by
    rw [card_galoisField_two_ten]
    norm_num
  rw [← hn, variance_sampleTotal_srswor_pg2PermutedPop_eq_mean_sq,
    ← variance_id_empiricalExpQuantileMeasure, hN, variance_id_empiricalExpQuantileMeasure]
  norm_num

end Papers.arxiv_2610_09168
