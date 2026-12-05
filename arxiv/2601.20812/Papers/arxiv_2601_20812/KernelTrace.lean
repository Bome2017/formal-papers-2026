module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Alegría, John Gómez, Jorge Mateu,
   Ronny Vallejos, "Effective Sample Size for Functional Spatial Data", arXiv:2601.20812 (v1),
   https://arxiv.org/abs/2601.20812. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20812.FunctionalSpace
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic

/-!
# Separable Hilbert Basis, Kernel Integral Operators, and Covariance Trace Class

This module establishes the functional-analytic and operator-ideal infrastructure on
`FunctionalSpace = Lp ℝ 2 unitIntervalMeas` needed for Subsection 2.2 and Section 3.3 of
*Effective Sample Size for Functional Spatial Data* (`arXiv:2601.20812v1`):

1. **Infinite-dimensionality and $\mathbb{N}$-indexed orthonormal basis**:
   constructs Haar-dyadic orthonormal families on `[0, 1]` to prove
   `not_finiteDimensional_functionalSpace` and `exists_hilbertBasis_nat_functionalSpace`.
2. **Continuous-kernel Hilbert–Schmidt integral operators**:
   defines `kernelIntegralCLM` ($T_\sigma(f)(t) = \int_0^1 \sigma(t, u) f(u)\,\mathrm{d}u$) and
   proves its iterated integral pairing (`inner_kernelIntegralCLM_eq`), dyadic projection trace
   approximation (`operatorTrace_kernelIntegralCLM_eq_integral_diag_of_nuclearENorm_lt_top`), and
   nuclear/trace-class membership of covariance operators (`nuclearENorm_covOperator_lt_top`,
   `covOperator_mem_traceClass`).
3. **Kernel identification for covariance operators**:
   proves `covOperator_eq_kernelIntegralCLM_of_inner_eq` and
   `covOperator_eq_kernelIntegralCLM_of_inner_eq_intervalIntegral`.

## Main declarations (in `Papers.arxiv_2601_20812`)

- `not_finiteDimensional_functionalSpace`, `exists_hilbertBasis_nat_functionalSpace`.
- `kernelIntegralCLM`, `kernelIntegralCLM_def`, `inner_kernelIntegralCLM_eq`.
- `lintegral_tsum_enorm_sq_inner`, `nuclearENorm_covOperator_lt_top`, `covOperator_mem_traceClass`,
  `covOperator_eq_kernelIntegralCLM_of_inner_eq`,
  `covOperator_eq_kernelIntegralCLM_of_inner_eq_intervalIntegral`.

## Source correspondence (`main.tex`, lines 254–294)

- Subsection 2.2 (lines 254–269): `not_finiteDimensional_functionalSpace`,
  `exists_hilbertBasis_nat_functionalSpace`, `kernelIntegralCLM`, `inner_kernelIntegralCLM_eq`,
  `covOperator_eq_kernelIntegralCLM_of_inner_eq`,
  `covOperator_eq_kernelIntegralCLM_of_inner_eq_intervalIntegral`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2601_20812

/-! ### Dyadic orthonormal families, infinite-dimensionality, and Hilbert basis -/

section DyadicAndHilbertBasis

private lemma coe_image_preimage_eq_of_subset {s t : Set ℝ} (hst : t ⊆ s) :
    (Subtype.val : s → ℝ) '' (Subtype.val ⁻¹' t) = t := by
  ext x
  simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hst h, h⟩⟩

private def dyadicSubinterval (n k : ℕ) : Set (Set.Icc (0 : ℝ) 1) :=
  Subtype.val ⁻¹' Set.Ico ((k : ℝ) / (2 ^ n : ℝ)) (((k : ℝ) + 1) / (2 ^ n : ℝ))

private lemma measurableSet_dyadicSubinterval (n k : ℕ) :
    MeasurableSet (dyadicSubinterval n k) :=
  measurableSet_Ico.preimage measurable_subtype_coe

private lemma dyadicSubinterval_subset_Icc {n k : ℕ} (hk : k < 2 ^ n) :
    Set.Ico ((k : ℝ) / (2 ^ n : ℝ)) (((k : ℝ) + 1) / (2 ^ n : ℝ)) ⊆ Set.Icc 0 1 :=
  fun _ hx ↦ ⟨le_trans (by positivity) hx.1,
    hx.2.le.trans ((div_le_one (by positivity)).2 (by exact_mod_cast hk))⟩

private lemma unitIntervalMeas_real_dyadicSubinterval {n k : ℕ} (hk : k < 2 ^ n) :
    unitIntervalMeas.real (dyadicSubinterval n k) = 1 / (2 ^ n : ℝ) := by
  rw [measureReal_def, unitIntervalMeas_def, dyadicSubinterval,
    comap_subtype_coe_apply measurableSet_Icc,
    coe_image_preimage_eq_of_subset (dyadicSubinterval_subset_Icc hk), Real.volume_Ico,
    ENNReal.toReal_ofReal (by ring_nf; positivity)]
  ring

private lemma pairwise_disjoint_dyadicSubinterval (n : ℕ) :
    Pairwise (Disjoint on fun k : Fin (2 ^ n) ↦ dyadicSubinterval n k.1) := by
  intro j k hjk; rw [Function.onFun, Set.disjoint_left]; intro t htj htk
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hlt
  · exact (htj.2.trans_le
      (div_le_div_of_nonneg_right (by exact_mod_cast hlt) (by positivity))).not_ge htk.1
  · exact (htk.2.trans_le
      (div_le_div_of_nonneg_right (by exact_mod_cast hlt) (by positivity))).not_ge htj.1

private lemma inner_indicatorConstLp_eq_zero_of_disjoint {s₁ s₂ : Set (Set.Icc (0 : ℝ) 1)}
    (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂) (hdisj : Disjoint s₁ s₂) (c₁ c₂ : ℝ) :
    ⟪indicatorConstLp 2 hs₁ (measure_ne_top unitIntervalMeas s₁) c₁,
      indicatorConstLp 2 hs₂ (measure_ne_top unitIntervalMeas s₂) c₂⟫_ℝ = 0 := by
  rw [L2.inner_def]; refine integral_eq_zero_of_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := unitIntervalMeas) (hs := hs₁)
      (hμs := measure_ne_top unitIntervalMeas s₁) (c := c₁),
    indicatorConstLp_coeFn (p := 2) (μ := unitIntervalMeas) (hs := hs₂)
      (hμs := measure_ne_top unitIntervalMeas s₂) (c := c₂)] with t ht₁ ht₂
  rw [RCLike.inner_apply, conj_trivial, ht₁, ht₂, Pi.zero_apply]
  by_cases h1 : t ∈ s₁ <;> simp [h1, (Set.disjoint_left.1 hdisj ·)]

private def dyadicUnitVec (n : ℕ) (k : Fin (2 ^ n)) : FunctionalSpace :=
  indicatorConstLp 2 (measurableSet_dyadicSubinterval n k.1)
    (measure_ne_top unitIntervalMeas (dyadicSubinterval n k.1)) (Real.sqrt (2 ^ n))

private lemma orthonormal_dyadicUnitVec (n : ℕ) : Orthonormal ℝ (dyadicUnitVec n) := by
  refine ⟨fun k ↦ ?_, fun j k hjk ↦ ?_⟩
  · rw [dyadicUnitVec, norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top,
      unitIntervalMeas_real_dyadicSubinterval k.2, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    rw [show (1 : ℝ) / (2 : ℝ≥0∞).toReal = 1 / 2 by norm_num, one_div, Real.inv_rpow h2pos.le,
      ← Real.sqrt_eq_rpow, mul_inv_cancel₀ (Real.sqrt_pos.2 h2pos).ne']
  · exact inner_indicatorConstLp_eq_zero_of_disjoint
      (measurableSet_dyadicSubinterval n j.1) (measurableSet_dyadicSubinterval n k.1)
      (pairwise_disjoint_dyadicSubinterval n hjk) _ _

/-- The Hilbert space `FunctionalSpace = L²([0, 1])` is infinite-dimensional. -/
theorem not_finiteDimensional_functionalSpace : ¬ FiniteDimensional ℝ FunctionalSpace := by
  intro hfin
  have hcard :=
    (orthonormal_dyadicUnitVec (Module.finrank ℝ FunctionalSpace + 1)).linearIndependent
      |>.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  exact ((Nat.lt_succ_self _).trans (Nat.lt_pow_self (by norm_num : 1 < 2))).not_ge hcard

private lemma countable_of_orthonormal {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H] {v : ι → H}
    (hv : Orthonormal ℝ v) : Countable ι :=
  (by
    intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
    have htri := dist_triangle (v i) x (v j); rw [dist_comm x (v j)] at htri
    have h1 : dist (v i) x < 1 / 2 := by simpa [dist_comm] using Metric.mem_ball.1 hxi
    have h2 : dist (v j) x < 1 / 2 := by simpa [dist_comm] using Metric.mem_ball.1 hxj
    have hdist : (1 : ℝ) ≤ dist (v i) (v j) := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hij,
        ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith : Pairwise (Function.onFun Disjoint fun i ↦ Metric.ball (v i) (1 / 2)))
    |>.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
      (fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩)

private lemma infinite_of_hilbertBasis {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hinf : ¬ FiniteDimensional ℝ H) (b : HilbertBasis ι ℝ H) :
    Infinite ι := by
  by_contra hnotinf; have : Finite ι := not_infinite_iff_finite.1 hnotinf
  exact hinf (Module.Finite.of_injective
    ({ toFun := fun x i ↦ b.repr x i
       map_add' := fun x y ↦ by ext i; simp
       map_smul' := fun c x ↦ by ext i; simp } : H →ₗ[ℝ] (ι → ℝ))
    fun _ _ hxy ↦ b.repr.injective (lp.ext (funext fun i ↦ funext_iff.1 hxy i)))

/-- The separable infinite-dimensional Hilbert space `FunctionalSpace` admits an
$\mathbb{N}$-indexed orthonormal Hilbert basis. -/
theorem exists_hilbertBasis_nat_functionalSpace : Nonempty (HilbertBasis ℕ ℝ FunctionalSpace) := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : SecondCountableTopology FunctionalSpace := inferInstance
  let _ : TopologicalSpace.SeparableSpace FunctionalSpace := inferInstance
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ FunctionalSpace
  have : Countable w := countable_of_orthonormal b.orthonormal
  have : Infinite w := infinite_of_hilbertBasis not_finiteDimensional_functionalSpace b
  let _ : Encodable w := Encodable.ofCountable w
  let _ : Denumerable w := Denumerable.ofEncodableOfInfinite w
  let e : w ≃ ℕ := Denumerable.eqv w
  exact ⟨HilbertBasis.mk (b.orthonormal.comp _ e.symm.injective)
    (by rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]; exact b.dense_span.ge)⟩

end DyadicAndHilbertBasis

/-! ### Continuous-kernel integral operators and covariance trace identity -/

section KernelTrace

/-- Continuous-kernel Hilbert–Schmidt integral operator
$T_\sigma(f)(t) = \int_0^1 \sigma(t, u) f(u)\,\mathrm{d}u$ on `FunctionalSpace`. -/
def kernelIntegralCLM (σ : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ)) :
    FunctionalSpace →L[ℝ] FunctionalSpace :=
  hilbertSchmidtIntegralCLM (σ.toLp 2 (unitIntervalMeas.prod unitIntervalMeas) ℝ)

/-- Definitional characterization of `kernelIntegralCLM`. -/
theorem kernelIntegralCLM_def (σ : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ)) :
    kernelIntegralCLM σ =
      hilbertSchmidtIntegralCLM (σ.toLp 2 (unitIntervalMeas.prod unitIntervalMeas) ℝ) := rfl

/-- Iterated integral pairing identity for `kernelIntegralCLM`:
$\langle T_\sigma f, g \rangle = \int_0^1 \left(\int_0^1 \sigma(t, u) f(u)\,\mathrm{d}u\right)
g(t)\,\mathrm{d}t$. -/
theorem inner_kernelIntegralCLM_eq (σ : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ))
    (f g : FunctionalSpace) :
    ⟪kernelIntegralCLM σ f, g⟫_ℝ =
      ∫ t : Set.Icc (0 : ℝ) 1,
        (∫ u : Set.Icc (0 : ℝ) 1, σ (t, u) * f u ∂unitIntervalMeas) * g t ∂unitIntervalMeas := by
  rw [kernelIntegralCLM_def, real_inner_comm g _, inner_hilbertSchmidtIntegralCLM_right]
  have hprod_int : Integrable
      (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ (σ p * f p.2) * g p.1)
      (unitIntervalMeas.prod unitIntervalMeas) :=
    (memLp_one_iff_integrable.1
      ((σ.memLp (p := 2) (μ := unitIntervalMeas.prod unitIntervalMeas) ℝ).mul
        ((Lp.memLp g).mul_prod (Lp.memLp f)))).congr
      (.of_forall fun p ↦ by dsimp only [Pi.mul_apply]; ring)
  rw [show (∫ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
      starRingEnd ℝ (g p.1) * (σ.toLp 2 (unitIntervalMeas.prod unitIntervalMeas) ℝ) p * f p.2
      ∂(unitIntervalMeas.prod unitIntervalMeas)) =
      ∫ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
        (σ p * f p.2) * g p.1 ∂(unitIntervalMeas.prod unitIntervalMeas) by
      refine integral_congr_ae ?_
      filter_upwards [σ.coeFn_toLp (p := 2)
        (μ := unitIntervalMeas.prod unitIntervalMeas) (𝕜 := ℝ)] with p hp
      rw [hp, starRingEnd_apply, star_trivial]; ring,
    integral_prod _ hprod_int]
  refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only; exact integral_mul_const _ _

private def dyadicProj (n : ℕ) : FunctionalSpace →L[ℝ] FunctionalSpace :=
  ∑ k : Fin (2 ^ n), InnerProductSpace.rankOne ℝ (dyadicUnitVec n k) (dyadicUnitVec n k)

private lemma dyadicProj_apply (n : ℕ) (f : FunctionalSpace) :
    dyadicProj n f = ∑ k : Fin (2 ^ n), ⟪dyadicUnitVec n k, f⟫_ℝ • dyadicUnitVec n k := by
  simp [dyadicProj, InnerProductSpace.rankOne_apply]

private lemma dyadicProj_adjoint (n : ℕ) : (dyadicProj n).adjoint = dyadicProj n := by
  simp only [dyadicProj, map_sum, InnerProductSpace.adjoint_rankOne]

private lemma inner_dyadicProj_sub_self (n : ℕ) (f : FunctionalSpace) :
    ⟪dyadicProj n f, f - dyadicProj n f⟫_ℝ = 0 := by
  have horth := orthonormal_iff_ite.1 (orthonormal_dyadicUnitVec n)
  rw [dyadicProj_apply, inner_sub_right, sum_inner]
  have h1 : (∑ k : Fin (2 ^ n), ⟪⟪dyadicUnitVec n k, f⟫_ℝ • dyadicUnitVec n k, f⟫_ℝ) =
      ∑ k : Fin (2 ^ n), ⟪dyadicUnitVec n k, f⟫_ℝ ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_left, conj_trivial, sq]
  have h2 : (∑ k : Fin (2 ^ n), ⟪⟪dyadicUnitVec n k, f⟫_ℝ • dyadicUnitVec n k,
      ∑ j : Fin (2 ^ n), ⟪dyadicUnitVec n j, f⟫_ℝ • dyadicUnitVec n j⟫_ℝ) =
      ∑ k : Fin (2 ^ n), ⟪dyadicUnitVec n k, f⟫_ℝ ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [inner_sum]; simp [inner_smul_left, inner_smul_right, horth k, sq]
  rw [sum_inner, h1, h2, sub_self]

private lemma norm_sub_dyadicProj_le (n : ℕ) (f : FunctionalSpace) (c : Fin (2 ^ n) → ℝ) :
    ‖f - dyadicProj n f‖ ≤ ‖f - ∑ k : Fin (2 ^ n), c k • dyadicUnitVec n k‖ := by
  let g : FunctionalSpace := ∑ k : Fin (2 ^ n), c k • dyadicUnitVec n k
  have horth_g : ⟪dyadicProj n f - g, f - dyadicProj n f⟫_ℝ = 0 := by
    have hbasis_orth : ∀ k : Fin (2 ^ n), ⟪dyadicUnitVec n k, f - dyadicProj n f⟫_ℝ = 0 := by
      intro k; have horth := orthonormal_iff_ite.1 (orthonormal_dyadicUnitVec n)
      rw [inner_sub_right, dyadicProj_apply, inner_sum]; simp [inner_smul_right, horth k]
    rw [show dyadicProj n f - g =
        ∑ k : Fin (2 ^ n), (⟪dyadicUnitVec n k, f⟫_ℝ - c k) • dyadicUnitVec n k by
      rw [dyadicProj_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (sub_smul _ _ _).symm, sum_inner]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [inner_smul_left, conj_trivial, hbasis_orth k, mul_zero]
  have hsq : ‖f - g‖ ^ 2 = ‖f - dyadicProj n f‖ ^ 2 + ‖dyadicProj n f - g‖ ^ 2 := by
    rw [show f - g = (f - dyadicProj n f) + (dyadicProj n f - g) by abel,
      norm_add_sq_real, (real_inner_comm _ _).trans horth_g]; ring
  nlinarith [sq_nonneg ‖dyadicProj n f - g‖, norm_nonneg (f - dyadicProj n f), norm_nonneg (f - g)]

private lemma norm_dyadicProj_le_norm (n : ℕ) (f : FunctionalSpace) : ‖dyadicProj n f‖ ≤ ‖f‖ := by
  have hsq : ‖f‖ ^ 2 = ‖dyadicProj n f‖ ^ 2 + ‖f - dyadicProj n f‖ ^ 2 := by
    nth_rw 1 [show f = dyadicProj n f + (f - dyadicProj n f) by abel]
    rw [norm_add_sq_real, inner_dyadicProj_sub_self]; ring
  nlinarith [sq_nonneg ‖f - dyadicProj n f‖, norm_nonneg (dyadicProj n f), norm_nonneg f]

private lemma ae_mem_iUnion_dyadicSubinterval (n : ℕ) :
    ∀ᵐ t : Set.Icc (0 : ℝ) 1 ∂unitIntervalMeas,
      t ∈ ⋃ k : Fin (2 ^ n), dyadicSubinterval n k.1 := by
  let topPt : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hnull : unitIntervalMeas ({topPt} : Set (Set.Icc (0 : ℝ) 1)) = 0 := by
    rw [unitIntervalMeas_def, comap_subtype_coe_apply measurableSet_Icc, Set.image_singleton,
      Real.volume_singleton]
  have hsub :
      (⋃ k : Fin (2 ^ n), dyadicSubinterval n k.1)ᶜ ⊆ ({topPt} : Set (Set.Icc (0 : ℝ) 1)) := by
    intro t ht; rw [Set.mem_compl_iff, Set.mem_iUnion] at ht; push Not at ht
    rcases lt_or_eq_of_le t.2.2 with ht1 | ht1
    · have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      have hmul_nn : 0 ≤ t.1 * (2 ^ n : ℝ) := mul_nonneg t.2.1 h2pos.le
      exfalso; exact ht ⟨Nat.floor (t.1 * (2 ^ n : ℝ)), (Nat.floor_lt hmul_nn).2
        (by exact_mod_cast (mul_lt_iff_lt_one_left h2pos).2 ht1)⟩
        ⟨(div_le_iff₀ h2pos).2 (Nat.floor_le hmul_nn),
          (lt_div_iff₀ h2pos).2 (Nat.lt_floor_add_one _)⟩
    · exact Set.mem_singleton_iff.2 (Subtype.ext ht1)
  rw [ae_iff]; exact measure_mono_null hsub hnull

private lemma coeFn_finset_sum_lp {ι : Type*} (s : Finset ι) (g : ι → FunctionalSpace) :
    ((∑ k ∈ s, g k : FunctionalSpace) : Set.Icc (0 : ℝ) 1 → ℝ) =ᵐ[unitIntervalMeas]
      ∑ k ∈ s, (g k : Set.Icc (0 : ℝ) 1 → ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 unitIntervalMeas
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ k ∈ s, g k), ih] with t hadd hrest
    simp only [Pi.add_apply] at hadd ⊢; rw [hadd, hrest]

private lemma tendsto_norm_sub_dyadicProj_continuous (φ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    Tendsto
      (fun n ↦ ‖φ.toLp 2 unitIntervalMeas ℝ - dyadicProj n (φ.toLp 2 unitIntervalMeas ℝ)‖)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := (Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous φ.continuous)) (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  let pt : Fin (2 ^ n) → Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨(k.1 : ℝ) / (2 ^ n : ℝ), by positivity, (div_le_one h2pos).2 (by exact_mod_cast k.2.le)⟩
  let c : Fin (2 ^ n) → ℝ := fun k ↦ φ (pt k) / Real.sqrt (2 ^ n)
  let g : FunctionalSpace := ∑ k : Fin (2 ^ n), c k • dyadicUnitVec n k
  have hae_bound : ∀ᵐ t ∂unitIntervalMeas, ‖(φ.toLp 2 unitIntervalMeas ℝ - g) t‖ ≤ ε / 2 := by
    have hae_terms : ∀ᵐ t ∂unitIntervalMeas, ∀ k : Fin (2 ^ n),
        (c k • dyadicUnitVec n k) t =
          (dyadicSubinterval n k.1).indicator (fun _ ↦ φ (pt k)) t :=
      ae_all_iff.2 fun k ↦ by
        filter_upwards [Lp.coeFn_smul (c k) (dyadicUnitVec n k),
          indicatorConstLp_coeFn (p := 2) (μ := unitIntervalMeas)
            (hs := measurableSet_dyadicSubinterval n k.1)
            (hμs := measure_ne_top unitIntervalMeas (dyadicSubinterval n k.1))
            (c := Real.sqrt (2 ^ n))] with t h1 h2
        dsimp only [dyadicUnitVec] at h1 ⊢; rw [h1, Pi.smul_apply, h2]
        by_cases ht : t ∈ dyadicSubinterval n k.1
        · simp [ht, c, smul_eq_mul, div_mul_cancel₀ _ (Real.sqrt_pos.2 h2pos).ne']
        · simp [ht]
    filter_upwards [Lp.coeFn_sub (φ.toLp 2 unitIntervalMeas ℝ) g,
      φ.coeFn_toLp (p := 2) (μ := unitIntervalMeas) (𝕜 := ℝ),
      coeFn_finset_sum_lp Finset.univ (fun k ↦ c k • dyadicUnitVec n k),
      hae_terms, ae_mem_iUnion_dyadicSubinterval n] with t hsub hφ hsum hterms ht_mem
    rw [hsub, Pi.sub_apply, hφ, hsum, Real.norm_eq_abs]; simp only [Finset.sum_apply, hterms]
    obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.1 ht_mem
    have hsum_k₀ : (∑ k : Fin (2 ^ n),
        (dyadicSubinterval n k.1).indicator (fun _ ↦ φ (pt k)) t) = φ (pt k₀) :=
      (Finset.sum_eq_single k₀ (fun k _ hk_ne ↦ Set.indicator_of_notMem
        (Set.disjoint_left.1 (pairwise_disjoint_dyadicSubinterval n hk_ne.symm) hk₀) _)
        (fun hnot ↦ (hnot (Finset.mem_univ k₀)).elim)).trans (Set.indicator_of_mem hk₀ _)
    rw [hsum_k₀, ← Real.dist_eq]; refine (hδ_uc ?_).le; change |t.1 - (pt k₀).1| < δ
    have hhi : t.1 - (pt k₀).1 < 1 / (2 ^ n : ℝ) := by
      have hlt : t.1 < ((k₀.1 : ℝ) + 1) / (2 ^ n : ℝ) := hk₀.2
      rw [add_div] at hlt; exact sub_lt_iff_lt_add'.2 hlt
    rw [abs_of_nonneg (sub_nonneg.2 hk₀.1)]
    exact hhi.trans ((one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hn)).trans_lt (by simpa [one_div] using hN))
  have huniv : (measureUnivNNReal unitIntervalMeas : ℝ) = 1 := by
    change (unitIntervalMeas Set.univ).toReal = 1
    rw [unitIntervalMeas_def, comap_subtype_coe_apply measurableSet_Icc, Set.image_univ,
      Subtype.range_coe_subtype, Set.ofPred_mem_eq, Real.volume_Icc]; norm_num
  have hnorm_g := Lp.norm_le_of_ae_bound (f := φ.toLp 2 unitIntervalMeas ℝ - g) (by positivity)
    hae_bound
  rw [huniv, Real.one_rpow, one_mul] at hnorm_g
  exact ((norm_sub_dyadicProj_le n (φ.toLp 2 unitIntervalMeas ℝ) c).trans hnorm_g).trans_lt
    (half_lt_self hε)

private lemma tendsto_norm_sub_dyadicProj (f : FunctionalSpace) :
    Tendsto (fun n ↦ ‖f - dyadicProj n f‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨φ, hφ⟩ := Metric.mem_closure_range_iff.1
    ((ContinuousMap.toLp_denseRange (E := ℝ) (𝕜 := ℝ) (p := 2) (μ := unitIntervalMeas)
      (hp := ENNReal.ofNat_ne_top)) f)
    (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (tendsto_norm_sub_dyadicProj_continuous φ)
    (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hφ_cont :
      ‖φ.toLp 2 unitIntervalMeas ℝ - dyadicProj n (φ.toLp 2 unitIntervalMeas ℝ)‖ < ε / 3 := by
    have h := hN n hn; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
  generalize φ.toLp 2 unitIntervalMeas ℝ = φLp at hφ hφ_cont; rw [dist_eq_norm] at hφ
  have hproj_err : ‖dyadicProj n (φLp - f)‖ ≤ ‖f - φLp‖ :=
    (norm_sub_rev f φLp) ▸ norm_dyadicProj_le_norm n (φLp - f)
  have hsplit : f - dyadicProj n f =
      (f - φLp) + (φLp - dyadicProj n φLp) + dyadicProj n (φLp - f) := by rw [map_sub]; abel
  have h1 := norm_add_le (f - φLp) (φLp - dyadicProj n φLp)
  have h2 := norm_add_le ((f - φLp) + (φLp - dyadicProj n φLp)) (dyadicProj n (φLp - f))
  rw [← hsplit] at h2; linarith

private lemma operatorTrace_sum_finset {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (s : Finset ι) (T : ι → H →L[ℝ] H)
    (hT : ∀ i ∈ s,
      T i ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    (∑ i ∈ s, T i).operatorTrace = ∑ i ∈ s, (T i).operatorTrace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ContinuousLinearMap.operatorTrace_add_of_mem_traceClass
      (hT a (Finset.mem_insert_self a s))
      (Submodule.sum_mem _ fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))).trans
      (congrArg _ (ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)))

private lemma operatorTrace_dyadicProj_comp (T : FunctionalSpace →L[ℝ] FunctionalSpace) (n : ℕ) :
    (dyadicProj n ∘L T).operatorTrace =
      ∑ k : Fin (2 ^ n), ⟪dyadicUnitVec n k, T (dyadicUnitVec n k)⟫_ℝ := by
  have hcomp : dyadicProj n ∘L T = ∑ k : Fin (2 ^ n),
      InnerProductSpace.rankOne ℝ (dyadicUnitVec n k) (T.adjoint (dyadicUnitVec n k)) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [dyadicProj, ContinuousLinearMap.comp_apply, sum_apply, sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
        ContinuousLinearMap.adjoint_inner_left]
  rw [hcomp, operatorTrace_sum_finset _ _ fun k _ ↦ ContinuousLinearMap.rankOne_mem_traceClass _ _]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [ContinuousLinearMap.operatorTrace_rankOne, ContinuousLinearMap.adjoint_inner_left]

private lemma sq_hilbertSchmidtNorm_eq_tsum_nat (U : FunctionalSpace →L[ℝ] FunctionalSpace)
    (b : HilbertBasis ℕ ℝ FunctionalSpace) :
    U.hilbertSchmidtNorm ^ 2 = ∑' i : ℕ, ‖U (b i)‖ ^ 2 := by
  rw [U.hilbertSchmidtNorm_eq_sqrt b, Real.sq_sqrt ENNReal.toReal_nonneg,
    ContinuousLinearMap.hilbertSchmidtEnergy_def,
    ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.pow_ne_top eNorm_ne_top)]
  exact tsum_congr fun i ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg (U (b i))),
      ENNReal.toReal_ofReal (sq_nonneg (‖U (b i)‖))]

private lemma tendsto_operatorTrace_dyadicProj_comp
    {T : FunctionalSpace →L[ℝ] FunctionalSpace} (hT : T.nuclearENorm < ⊤) :
    Tendsto (fun n ↦ (dyadicProj n ∘L T).operatorTrace) atTop (𝓝 T.operatorTrace) := by
  have hT_mem : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
      FunctionalSpace FunctionalSpace).finiteSubmodule := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule (E := FunctionalSpace) (F := FunctionalSpace),
      TauCeti.OperatorIdealFamily.operatorGauge_apply, TauCeti.OperatorIdealFamily.gauge_traceClass]
  obtain ⟨S₁, S₂, hS₁, hS₂, hfac, -, -, -⟩ :=
    ContinuousLinearMap.exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hT_mem
  obtain ⟨b⟩ := exists_hilbertBasis_nat_functionalSpace
  let Q : ℕ → FunctionalSpace →L[ℝ] FunctionalSpace :=
    fun n ↦ ContinuousLinearMap.id ℝ FunctionalSpace - dyadicProj n
  have hhs_tendsto : Tendsto (fun n ↦ (Q n ∘L S₁.adjoint).hilbertSchmidtNorm ^ 2) atTop (𝓝 0) := by
    have hsq_eq : ∀ n, (Q n ∘L S₁.adjoint).hilbertSchmidtNorm ^ 2 =
        ∑' i : ℕ, ‖S₁.adjoint (b i) - dyadicProj n (S₁.adjoint (b i))‖ ^ 2 := fun n ↦ by
      rw [sq_hilbertSchmidtNorm_eq_tsum_nat _ b]; exact tsum_congr fun i ↦ by simp [Q]
    simp_rw [hsq_eq]
    exact (tendsto_tsum_of_dominated_convergence (hS₁.adjoint.summable_norm_sq_apply b)
      (fun i ↦ by simpa using (tendsto_norm_sub_dyadicProj (S₁.adjoint (b i))).pow 2)
      (Eventually.of_forall fun n i ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_sq, abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (norm_nonneg _)]
        exact (norm_sub_dyadicProj_le n (S₁.adjoint (b i)) (fun _ ↦ 0)).trans_eq
          (by simp))).trans_eq (by simp)
  have hhs_norm_tendsto :
      Tendsto (fun n ↦ (Q n ∘L S₁.adjoint).hilbertSchmidtNorm) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)] using hhs_tendsto.sqrt
  rw [Metric.tendsto_atTop]; intro ε hε; let M : ℝ := S₂.adjoint.hilbertSchmidtNorm + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
    zero_lt_one
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hhs_norm_tendsto (ε / M) (div_pos hε hM_pos)
  refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq, abs_sub_comm]
  have hproj_mem := ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hT
    (dyadicProj n)
  have htr_sub : T.operatorTrace - (dyadicProj n ∘L T).operatorTrace =
      (S₂.adjoint ∘L (S₁ ∘L Q n)).operatorTrace := by
    have hdiff_op : T + -(dyadicProj n ∘L T) = Q n ∘L T := by ext x; simp [Q, sub_eq_add_neg]
    rw [sub_eq_add_neg, ← ContinuousLinearMap.operatorTrace_neg,
      ← ContinuousLinearMap.operatorTrace_add_of_mem_traceClass
        hT_mem (Submodule.neg_mem _ hproj_mem),
      hdiff_op, ContinuousLinearMap.operatorTrace_comp_comm hT]
    nth_rw 1 [hfac]; rw [ContinuousLinearMap.comp_assoc]
  have hrem_hs : (S₁ ∘L Q n).IsHilbertSchmidt := hS₁.comp_right _
  have hnorm_adj : (S₁ ∘L Q n).hilbertSchmidtNorm = (Q n ∘L S₁.adjoint).hilbertSchmidtNorm := by
    rw [← ContinuousLinearMap.hilbertSchmidtNorm_adjoint, ContinuousLinearMap.adjoint_comp,
      map_sub, ContinuousLinearMap.adjoint_id, dyadicProj_adjoint]
  have h_toReal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hnorm_adj ▸ hS₂.adjoint.nuclearENorm_comp_le_ofReal hrem_hs)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)))
  have h_lt : (Q n ∘L S₁.adjoint).hilbertSchmidtNorm < ε / M := by
    have h := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)]
      at h
  calc |T.operatorTrace - (dyadicProj n ∘L T).operatorTrace|
      = ‖(S₂.adjoint ∘L (S₁ ∘L Q n)).operatorTrace‖ := by rw [htr_sub, Real.norm_eq_abs]
    _ ≤ (S₂.adjoint ∘L (S₁ ∘L Q n)).nuclearENorm.toReal :=
        ContinuousLinearMap.norm_operatorTrace_le_nuclearENorm
          (hS₂.adjoint.comp_mem_traceClass hrem_hs)
    _ ≤ M * (Q n ∘L S₁.adjoint).hilbertSchmidtNorm := h_toReal.trans
        (mul_le_mul_of_nonneg_right (by linarith) (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
    _ < ε := (mul_lt_mul_of_pos_left h_lt hM_pos).trans_eq (mul_div_cancel₀ ε hM_pos.ne')

private lemma inner_dyadicUnitVec_kernelIntegralCLM
    (σ : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ)) (n : ℕ) (k : Fin (2 ^ n)) :
    ⟪dyadicUnitVec n k, kernelIntegralCLM σ (dyadicUnitVec n k)⟫_ℝ =
      (2 ^ n : ℝ) * ∫ p in dyadicSubinterval n k.1 ×ˢ dyadicSubinterval n k.1,
        σ p ∂(unitIntervalMeas.prod unitIntervalMeas) := by
  let S := dyadicSubinterval n k.1; have hS := measurableSet_dyadicSubinterval n k.1
  rw [kernelIntegralCLM_def, inner_hilbertSchmidtIntegralCLM_right]
  have hint_eq : (∫ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
      starRingEnd ℝ (dyadicUnitVec n k p.1) *
        (σ.toLp 2 (unitIntervalMeas.prod unitIntervalMeas) ℝ) p *
        dyadicUnitVec n k p.2 ∂(unitIntervalMeas.prod unitIntervalMeas)) =
      ∫ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
        (S ×ˢ S).indicator (fun q ↦ (2 ^ n : ℝ) * σ q) p
        ∂(unitIntervalMeas.prod unitIntervalMeas) := by
    refine integral_congr_ae ?_
    filter_upwards [σ.coeFn_toLp (p := 2) (μ := unitIntervalMeas.prod unitIntervalMeas) (𝕜 := ℝ),
      Measure.quasiMeasurePreserving_fst (μ := unitIntervalMeas) (ν := unitIntervalMeas)
        |>.ae_eq_comp (indicatorConstLp_coeFn (p := 2) (μ := unitIntervalMeas) (hs := hS)
          (hμs := measure_ne_top unitIntervalMeas S) (c := Real.sqrt (2 ^ n))),
      Measure.quasiMeasurePreserving_snd (μ := unitIntervalMeas) (ν := unitIntervalMeas)
        |>.ae_eq_comp (indicatorConstLp_coeFn (p := 2) (μ := unitIntervalMeas) (hs := hS)
          (hμs := measure_ne_top unitIntervalMeas S) (c := Real.sqrt (2 ^ n)))]
      with p hpK hp1 hp2
    dsimp only [dyadicUnitVec, Function.comp_apply] at hp1 hp2 ⊢
    rw [hpK, hp1, hp2, conj_trivial]
    have hsq : Real.sqrt (2 ^ n) * Real.sqrt (2 ^ n) = (2 ^ n : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S
    · have hp_mem : p ∈ S ×ˢ S := ⟨h1, h2⟩
      simp only [S, hp_mem, h1, h2, Set.indicator_of_mem]; rw [mul_comm, ← mul_assoc, hsq]
    · simp [S, h1, h2, show p ∉ S ×ˢ S from fun h ↦ h2 h.2]
    · simp [S, h1, h2, show p ∉ S ×ˢ S from fun h ↦ h1 h.1]
    · simp [S, h1, h2, show p ∉ S ×ˢ S from fun h ↦ h1 h.1]
  rw [hint_eq, integral_indicator (hS.prod hS), integral_const_mul]

private lemma tendsto_sum_inner_dyadicUnitVec_kernelIntegralCLM
    (σ : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ)) :
    Tendsto (fun n ↦ ∑ k : Fin (2 ^ n),
      ⟪dyadicUnitVec n k, kernelIntegralCLM σ (dyadicUnitVec n k)⟫_ℝ)
      atTop (𝓝 (∫ t : Set.Icc (0 : ℝ) 1, σ (t, t) ∂unitIntervalMeas)) := by
  have hdiag_cont : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ σ (t, t)) :=
    σ.continuous.comp (continuous_id.prodMk continuous_id)
  have hdiag_int := hdiag_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := unitIntervalMeas)
  have hσ_int := σ.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := unitIntervalMeas.prod unitIntervalMeas)
  have hσ1_int : Integrable (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ σ (p.1, p.1))
      (unitIntervalMeas.prod unitIntervalMeas) :=
    (hdiag_cont.comp continuous_fst).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := (Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous σ.continuous)) (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun n hn ↦ ?_⟩; have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hdiag_sum : ∫ t : Set.Icc (0 : ℝ) 1, σ (t, t) ∂unitIntervalMeas =
      ∑ k : Fin (2 ^ n), ∫ t in dyadicSubinterval n k.1, σ (t, t) ∂unitIntervalMeas := by
    rw [← setIntegral_univ,
      ← setIntegral_congr_set (ae_eq_univ.2 (ae_mem_iUnion_dyadicSubinterval n))]
    exact integral_iUnion_fintype (fun k ↦ measurableSet_dyadicSubinterval n k.1)
      (pairwise_disjoint_dyadicSubinterval n) fun _ ↦ hdiag_int.integrableOn
  have hterm_diff : ∀ k : Fin (2 ^ n),
      |⟪dyadicUnitVec n k, kernelIntegralCLM σ (dyadicUnitVec n k)⟫_ℝ -
        ∫ t in dyadicSubinterval n k.1, σ (t, t) ∂unitIntervalMeas| ≤ (ε / 2) / (2 ^ n : ℝ) := by
    intro k; let S := dyadicSubinterval n k.1; have hS := measurableSet_dyadicSubinterval n k.1
    have hS_real := unitIntervalMeas_real_dyadicSubinterval k.2
    have hdiag_prod : ∫ t in S, σ (t, t) ∂unitIntervalMeas =
        (2 ^ n : ℝ) * ∫ p in S ×ˢ S, σ (p.1, p.1) ∂(unitIntervalMeas.prod unitIntervalMeas) := by
      have hfub : ∫ p in S ×ˢ S, σ (p.1, p.1) ∂(unitIntervalMeas.prod unitIntervalMeas) =
          (∫ t in S, σ (t, t) ∂unitIntervalMeas) * unitIntervalMeas.real S := by
        simpa using setIntegral_prod_mul (μ := unitIntervalMeas) (ν := unitIntervalMeas)
          (s := S) (t := S) (fun t ↦ σ (t, t)) (fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ))
      rw [hfub, hS_real]; field_simp [h2pos.ne']
    rw [inner_dyadicUnitVec_kernelIntegralCLM, hdiag_prod, ← mul_sub,
      ← integral_sub hσ_int.integrableOn hσ1_int.integrableOn, abs_mul, abs_of_pos h2pos]
    have hprod_real : (unitIntervalMeas.prod unitIntervalMeas).real (S ×ˢ S) =
        (1 / (2 ^ n : ℝ)) ^ 2 := by
      rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, hS_real, sq]
    have hint_abs : |∫ p in S ×ˢ S, (σ p - σ (p.1, p.1))
        ∂(unitIntervalMeas.prod unitIntervalMeas)| ≤ (ε / 2) * (1 / (2 ^ n : ℝ)) ^ 2 := by
      have hconst :
          IntegrableOn (fun _ ↦ ε / 2) (S ×ˢ S) (unitIntervalMeas.prod unitIntervalMeas) :=
        integrableOn_const (measure_ne_top (unitIntervalMeas.prod unitIntervalMeas) (S ×ˢ S))
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
        (hσ_int.integrableOn.sub hσ1_int.integrableOn).norm
        hconst (hS.prod hS) fun p hp ↦ ?_).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, hprod_real, mul_comm]))
      have hp_dist : dist p (p.1, p.1) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; change |p.2.1 - p.1.1| < δ
        have hlt1 : p.2.1 < ((k.1 : ℝ) + 1) / (2 ^ n : ℝ) := hp.2.2
        have hlt2 : p.1.1 < ((k.1 : ℝ) + 1) / (2 ^ n : ℝ) := hp.1.2
        rw [add_div] at hlt1 hlt2
        exact (abs_le.2 ⟨neg_le_sub_iff_le_add.2 (hlt2.le.trans (add_le_add hp.2.1 le_rfl)),
          sub_le_iff_le_add'.2 (hlt1.le.trans (add_le_add hp.1.1 le_rfl))⟩).trans_lt
          ((one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_right₀ (by norm_num) hn)).trans_lt (by simpa [one_div] using hN))
      exact (Real.norm_eq_abs _ ▸ (Real.dist_eq _ _ ▸ (hδ_uc hp_dist).le))
    exact (mul_le_mul_of_nonneg_left hint_abs h2pos.le).trans_eq (by field_simp [h2pos.ne'])
  rw [Real.dist_eq, hdiag_sum, ← Finset.sum_sub_distrib]
  have hsum_le : |∑ k : Fin (2 ^ n), (⟪dyadicUnitVec n k, kernelIntegralCLM σ (dyadicUnitVec n k)⟫_ℝ
        - ∫ t in dyadicSubinterval n k.1, σ (t, t) ∂unitIntervalMeas)| ≤ ε / 2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ hterm_diff k).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; field_simp [h2pos.ne']))
  exact hsum_le.trans_lt (half_lt_self hε)

private lemma operatorTrace_kernelIntegralCLM_eq_integral_diag_of_nuclearENorm_lt_top
    (σ : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ))
    (hσ : (kernelIntegralCLM σ).nuclearENorm < ⊤) :
    (kernelIntegralCLM σ).operatorTrace = ∫ t : Set.Icc (0 : ℝ) 1, σ (t, t) ∂unitIntervalMeas :=
  tendsto_nhds_unique (tendsto_operatorTrace_dyadicProj_comp hσ)
    (by simp_rw [operatorTrace_dyadicProj_comp]
        exact tendsto_sum_inner_dyadicUnitVec_kernelIntegralCLM σ)

private def innerCLMOfMemLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → FunctionalSpace} (hY : MemLp Y 2 P) : FunctionalSpace →L[ℝ] Lp ℝ 2 P :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_inner_const hY f).toLp (fun ω ↦ ⟪Y ω, f⟫_ℝ)
      map_add' := fun f₁ f₂ ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_forall fun ω ↦ by simp [inner_add_right])
      map_smul' := fun c f ↦ by
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_forall fun ω ↦ by simp [inner_smul_right]) }
    ‖hY.toLp Y‖
    (fun f ↦ by
      have hnorm_eq : ‖(memLp_inner_const hY f).toLp (fun ω ↦ ⟪Y ω, f⟫_ℝ)‖ =
          (eLpNorm (fun ω ↦ ⟪Y ω, f⟫_ℝ) 2 P).toReal := Lp.norm_toLp _ _
      have hle : eLpNorm (fun ω ↦ ⟪Y ω, f⟫_ℝ) 2 P ≤ eLpNorm (fun ω ↦ ‖f‖ * ‖Y ω‖) 2 P :=
        eLpNorm_mono (memLp_inner_const hY f).aestronglyMeasurable fun ω ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg f) (norm_nonneg (Y ω))), mul_comm]
          exact norm_inner_le_norm (Y ω) f
      have hmul : eLpNorm (fun ω ↦ ‖f‖ * ‖Y ω‖) 2 P = ‖f‖ₑ * eLpNorm Y 2 P := by
        rw [show (fun ω ↦ ‖f‖ * ‖Y ω‖) = ‖f‖ • (fun ω ↦ ‖Y ω‖) by rfl,
          eLpNorm_const_smul ‖f‖ (fun ω ↦ ‖Y ω‖) 2 P, eLpNorm_norm Y hY.aestronglyMeasurable,
          eNorm_norm]
      have hle_toReal := ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top hY.eLpNorm_ne_top)
        (hle.trans_eq hmul)
      rwa [ENNReal.toReal_mul, toReal_eNorm, ← Lp.norm_toLp Y hY, mul_comm, ← hnorm_eq]
        at hle_toReal)

/-- Parseval identity in `ℝ≥0∞` for second moments along a Hilbert basis:
$\sum_{k=0}^\infty \mathbb{E}[\langle Y, b_k \rangle^2] = \mathbb{E}[\|Y\|^2]$
whenever `Y ∈ L²(P; FunctionalSpace)`. -/
theorem lintegral_tsum_enorm_sq_inner {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → FunctionalSpace} (hY : MemLp Y 2 P) (b : HilbertBasis ℕ ℝ FunctionalSpace) :
    (∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal (⟪Y ω, b k⟫_ℝ ^ 2) ∂P) =
      ENNReal.ofReal (∫ ω, ‖Y ω‖ ^ 2 ∂P) := by
  rw [← lintegral_tsum fun k ↦
    ((memLp_inner_const hY (b k)).integrable_sq.aemeasurable.ennreal_ofReal),
    show (fun ω ↦ ∑' k : ℕ, ENNReal.ofReal (⟪Y ω, b k⟫_ℝ ^ 2)) =
      fun ω ↦ ENNReal.ofReal (‖Y ω‖ ^ 2) from funext fun ω ↦ by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
            (by simpa [Real.norm_eq_abs, sq_abs, real_inner_comm] using
              b.orthonormal.inner_products_summable (x := Y ω)),
          (tsum_congr fun k ↦ by rw [real_inner_comm (b k), sq]).trans
            ((b.tsum_inner_mul_inner (Y ω) (Y ω)).trans (real_inner_self_eq_norm_sq _))]]
  exact (ofReal_integral_eq_lintegral_ofReal hY.norm.integrable_sq
    (.of_forall fun _ ↦ sq_nonneg _)).symm

private lemma isHilbertSchmidt_innerCLMOfMemLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → FunctionalSpace} (hY : MemLp Y 2 P) (b : HilbertBasis ℕ ℝ FunctionalSpace) :
    (innerCLMOfMemLp hY).IsHilbertSchmidt := by
  let S := innerCLMOfMemLp hY; change S.IsHilbertSchmidt
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
    ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hterm : ∀ k : ℕ, ‖S (b k)‖ₑ ^ 2 = ∫⁻ ω, ENNReal.ofReal (⟪Y ω, b k⟫_ℝ ^ 2) ∂P := fun k ↦ by
    have hsq : ‖S (b k)‖ ^ 2 = ∫ ω, ⟪Y ω, b k⟫_ℝ ^ 2 ∂P := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(memLp_inner_const hY (b k)).coeFn_toLp] with ω hω
      change ⟪((memLp_inner_const hY (b k)).toLp (fun ω ↦ ⟪Y ω, b k⟫_ℝ)) ω,
        ((memLp_inner_const hY (b k)).toLp (fun ω ↦ ⟪Y ω, b k⟫_ℝ)) ω⟫_ℝ = _
      rw [hω, RCLike.inner_apply, conj_trivial, sq]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hsq]
    exact ofReal_integral_eq_lintegral_ofReal (memLp_inner_const hY (b k)).integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)
  simp only [hterm]; rw [lintegral_tsum_enorm_sq_inner hY b]; exact ENNReal.ofReal_ne_top

/-- Finiteness of the nuclear norm `(covOperator P χ s₁ s₂).nuclearENorm < ⊤` whenever
$\chi_{\bm{s}_1}, \chi_{\bm{s}_2} \in L^2(P; \mathcal{H})$. -/
theorem nuclearENorm_covOperator_lt_top {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    {s₁ s₂ : EuclideanSpace ℝ (Fin d)} (h₁ : MemLp (χ s₁) 2 P) (h₂ : MemLp (χ s₂) 2 P) :
    (covOperator P χ s₁ s₂).nuclearENorm < ⊤ := by
  let μ₁ := meanFunc P χ s₁; let μ₂ := meanFunc P χ s₂
  have hX : MemLp (fun ω ↦ χ s₁ ω - μ₁) 2 P := h₁.sub (memLp_const μ₁)
  have hY : MemLp (fun ω ↦ χ s₂ ω - μ₂) 2 P := h₂.sub (memLp_const μ₂)
  obtain ⟨b⟩ := exists_hilbertBasis_nat_functionalSpace
  let S₁ := innerCLMOfMemLp hX; let S₂ := innerCLMOfMemLp hY
  have hcov_fac : covOperator P χ s₁ s₂ = S₂.adjoint ∘L S₁ := by
    refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
    rw [inner_covOperator_eq P χ h₁ h₂, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_inner_const hX f).coeFn_toLp,
      (memLp_inner_const hY g).coeFn_toLp] with ω hω₁ hω₂
    change _ = ⟪((memLp_inner_const hX f).toLp (fun ω ↦ ⟪χ s₁ ω - μ₁, f⟫_ℝ)) ω,
      ((memLp_inner_const hY g).toLp (fun ω ↦ ⟪χ s₂ ω - μ₂, g⟫_ℝ)) ω⟫_ℝ
    rw [hω₁, hω₂, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hcov_fac]
  exact (isHilbertSchmidt_innerCLMOfMemLp hY b).adjoint.nuclearENorm_comp_lt_top
    (isHilbertSchmidt_innerCLMOfMemLp hX b)

/-- Trace-class membership of the covariance operator `covOperator P χ s₁ s₂` whenever
$\chi_{\bm{s}_1}, \chi_{\bm{s}_2} \in L^2(P; \mathcal{H})$. -/
theorem covOperator_mem_traceClass {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    {s₁ s₂ : EuclideanSpace ℝ (Fin d)} (h₁ : MemLp (χ s₁) 2 P) (h₂ : MemLp (χ s₂) 2 P) :
    covOperator P χ s₁ s₂ ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        FunctionalSpace FunctionalSpace).finiteSubmodule := by
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule (E := FunctionalSpace) (F := FunctionalSpace),
    TauCeti.OperatorIdealFamily.operatorGauge_apply, TauCeti.OperatorIdealFamily.gauge_traceClass]
  exact nuclearENorm_covOperator_lt_top P χ h₁ h₂

/-- Pointwise continuous-kernel representation of a covariance operator:
if `σ : C([0, 1] × [0, 1], ℝ)` satisfies
$\langle C_{\bm{s}_1, \bm{s}_2} f, g \rangle =
\int_0^1 \left(\int_0^1 \sigma(t, u) f(u)\,\mathrm{d}u\right) g(t)\,\mathrm{d}t$
for all $f, g \in \mathcal{H}$, then $C_{\bm{s}_1, \bm{s}_2} = T_\sigma$ and
$\mathrm{tr}(C_{\bm{s}_1, \bm{s}_2}) = \int_{[0, 1]} \sigma(t, t)\,\mathrm{d}t$. -/
theorem covOperator_eq_kernelIntegralCLM_of_inner_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    {s₁ s₂ : EuclideanSpace ℝ (Fin d)} (h₁ : MemLp (χ s₁) 2 P) (h₂ : MemLp (χ s₂) 2 P)
    (σ : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ))
    (hσ : ∀ f g : FunctionalSpace, ⟪covOperator P χ s₁ s₂ f, g⟫_ℝ =
      ∫ t : Set.Icc (0 : ℝ) 1,
        (∫ u : Set.Icc (0 : ℝ) 1, σ (t, u) * f u ∂unitIntervalMeas) * g t ∂unitIntervalMeas) :
    covOperator P χ s₁ s₂ = kernelIntegralCLM σ ∧
      (covOperator P χ s₁ s₂).operatorTrace =
        ∫ t : Set.Icc (0 : ℝ) 1, σ (t, t) ∂unitIntervalMeas := by
  have hop_eq : covOperator P χ s₁ s₂ = kernelIntegralCLM σ :=
    ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦
      (hσ f g).trans (inner_kernelIntegralCLM_eq σ f g).symm
  exact ⟨hop_eq, hop_eq ▸ operatorTrace_kernelIntegralCLM_eq_integral_diag_of_nuclearENorm_lt_top
    σ (hop_eq ▸ nuclearENorm_covOperator_lt_top P χ h₁ h₂)⟩

/-- Interval-integral form of `covOperator_eq_kernelIntegralCLM_of_inner_eq`:
if `diag : ℝ → ℝ` agrees with `t ↦ σ (t, t)` on `[0, 1]`, then
$\mathrm{tr}(C_{\bm{s}_1, \bm{s}_2}) = \int_0^1 \mathrm{diag}(t)\,\mathrm{d}t$. -/
theorem covOperator_eq_kernelIntegralCLM_of_inner_eq_intervalIntegral
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) [IsFiniteMeasure P]
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    {s₁ s₂ : EuclideanSpace ℝ (Fin d)} (h₁ : MemLp (χ s₁) 2 P) (h₂ : MemLp (χ s₂) 2 P)
    (σ : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ))
    {diag : ℝ → ℝ} (hdiag : ∀ t : Set.Icc (0 : ℝ) 1, σ (t, t) = diag t)
    (hσ : ∀ f g : FunctionalSpace, ⟪covOperator P χ s₁ s₂ f, g⟫_ℝ =
      ∫ t : Set.Icc (0 : ℝ) 1,
        (∫ u : Set.Icc (0 : ℝ) 1, σ (t, u) * f u ∂unitIntervalMeas) * g t ∂unitIntervalMeas) :
    covOperator P χ s₁ s₂ = kernelIntegralCLM σ ∧
      (covOperator P χ s₁ s₂).operatorTrace = ∫ t in (0 : ℝ)..1, diag t :=
  let ⟨hop, htr⟩ := covOperator_eq_kernelIntegralCLM_of_inner_eq P χ h₁ h₂ σ hσ
  ⟨hop, htr.trans (by
    rw [unitIntervalMeas_def]
    exact integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one hdiag)⟩

end KernelTrace

end Papers.arxiv_2601_20812
