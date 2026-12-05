module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Menezes, "A Direct Proof of the
   Locally Dense Graphon Inequality", arXiv:2609.19014, https://arxiv.org/abs/2609.19014.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19014.Continuity
public import Papers.arxiv_2609_19014.RandomRounding

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Kernel Lemma, Locally Dense Graphon Inequality, and Finite-Scale Estimates

This module completes the direct proof of the locally dense graphon inequality via randomized
rounding and dyadic `L^1` approximation under standard Lean axioms, establishes the finite-scale
quantitative estimates, and exhibits a non-degenerate sign-changing graphon witness on an atomless
probability space.

## Main declarations

- `Papers.arxiv_2609_19014.kernelQuadForm_nonneg`,
  `Papers.arxiv_2609_19014.symmKernel_testIntegral_self_nonneg`: the kernel lemma on atomless
  finite measure spaces (`q(1_U) ≥ 0` for all measurable `U` implies `q(f) ≥ 0` for all measurable
  `f : Ω → [0, 1]`).
- `Papers.arxiv_2609_19014.fractional_ineq_of_isLocallyDense`,
  `Papers.arxiv_2609_19014.isLocallyDense_iff_forall_fractional_ineq`: the locally dense graphon
  inequality and full equivalence characterization on atomless probability spaces.
- `Papers.arxiv_2609_19014.finite_scale_ineq_sum_indicator_of_mem_Icc`,
  `Papers.arxiv_2609_19014.finite_scale_ineq_sum_indicator`,
  `Papers.arxiv_2609_19014.finite_scale_ineq_general`: finite-scale quantitative lower bounds for
  disjoint indicator sums and general measurable `[0, 1]`-valued functions.
- `Papers.arxiv_2609_19014.unitIntervalMeasure`,
  `Papers.arxiv_2609_19014.twoBlockGraphon`,
  `Papers.arxiv_2609_19014.isLocallyDense_twoBlockGraphon`,
  `Papers.arxiv_2609_19014.exists_twoBlockGraphon_lt_and_gt`: non-constant `(3 / 4)`-locally
  dense graphon on `([0, 1], volume)` whose shifted kernel changes sign, witnessing joint
  intended-domain non-vacuity of the main theorems.

## Source correspondence

`locally_dense_graphon.tex` (`arXiv:2609.19014`):
- `\label{thm:kernel}`: `kernelQuadForm_nonneg`, `symmKernel_testIntegral_self_nonneg`
- `\label{thm:main}` and equivalence between `\label{eq:local-density}` and `\label{eq:fractional}`:
  `fractional_ineq_of_isLocallyDense`, `isLocallyDense_iff_forall_fractional_ineq`
- `\label{cor:quantitative}`, and `\label{eq:quant-general}`:
  `finite_scale_ineq_sum_indicator_of_mem_Icc`, `finite_scale_ineq_sum_indicator`,
  `finite_scale_ineq_general`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19014

open Function MeasureTheory Set TauCeti.DenseGraphLimits
open scoped ENNReal

/-! ### Kernel lemma and locally dense graphon inequality -/

section MainTheorems

/-- **Kernel lemma**: on an atomless finite measure space `(Ω, μ)`, if `K ∈ L^∞(μ.prod μ)`
satisfies `0 ≤ q(1_U)` for every measurable set `U ⊆ Ω`, then `0 ≤ q(f)` for every measurable
function `f : Ω → [0, 1]`. -/
theorem kernelQuadForm_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [IsAtomless μ] {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ))
    (hind : ∀ U : Set Ω, MeasurableSet U → 0 ≤ kernelQuadForm μ K (U.indicator 1))
    {f : Ω → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ x, f x ∈ Icc 0 1) :
    0 ≤ kernelQuadForm μ K f := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let C : ℝ := 2 * (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal * μ.real univ ^ 2
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  have hsimple : 0 ≤ kernelQuadForm μ K (dyadicFloorApprox N f) := by
    simpa only [coe_dyadicFloorSimpleFunc] using
      kernelQuadForm_simpleFunc_nonneg hK hind
        (f := dyadicFloorSimpleFunc N f hf_meas hf_mem)
        (fun x ↦ by rw [coe_dyadicFloorSimpleFunc]; exact dyadicFloorApprox_mem_Icc hf_mem x)
  have habs := abs_kernelQuadForm_sub_dyadicFloorApprox_le_mul_measureReal_sq hK hf_meas hf_mem N
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hN_lt_pow : (N : ℝ) < (2 : ℝ) ^ N := by
    exact_mod_cast Nat.lt_two_pow_self (n := N)
  have hC_lt : C < (2 : ℝ) ^ N * ε :=
    ((div_lt_iff₀ hε).mp hN).trans_le (mul_le_mul_of_nonneg_right hN_lt_pow.le hε.le)
  have herr_eq :
      (2 : ℝ) ^ (1 - (N : ℤ)) * (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal * μ.real univ ^ 2 =
        C / (2 : ℝ) ^ N := by
    have hz : (2 : ℝ) ^ (1 - (N : ℤ)) = 2 / (2 : ℝ) ^ N := by
      rw [zpow_sub₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
    dsimp only [C]
    rw [hz]
    ring
  have herr_le :
      (2 : ℝ) ^ (1 - (N : ℤ)) * (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal *
          μ.real univ ^ 2 ≤ ε := by
    rw [herr_eq, div_le_iff₀ hpow_pos]
    linarith
  linarith [(abs_le.mp habs).1]

/-- **`SymmKernel` specialization of the kernel lemma**: on an atomless finite measure space
`(Ω, μ)`, if a bounded symmetric kernel `K : SymmKernel Ω μ` satisfies `0 ≤ K.rectIntegral μ U U`
for every measurable set `U`, then `0 ≤ K.testIntegral μ f f` for every measurable
`f : Ω → [0, 1]`. -/
theorem symmKernel_testIntegral_self_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [IsAtomless μ] (K : SymmKernel Ω μ)
    (hind : ∀ U : Set Ω, MeasurableSet U → 0 ≤ K.rectIntegral μ U U)
    {f : Ω → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ x, f x ∈ Icc 0 1) :
    0 ≤ K.testIntegral μ f f := by
  rw [← kernelQuadForm_symmKernel]
  refine kernelQuadForm_nonneg (symmKernel_memLp_uncurry_top K) (fun U hU ↦ ?_) hf_meas hf_mem
  rw [kernelQuadForm_indicator_one μ K hU, kernelRectIntegral_symmKernel]
  exact hind U hU

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : Nonempty Ω := by
  by_contra h
  have : IsEmpty Ω := not_nonempty_iff.mp h
  have huniv : (univ : Set Ω) = ∅ := eq_empty_of_isEmpty univ
  have h1 : μ univ = 1 := measure_univ
  rw [huniv, measure_empty] at h1
  exact zero_ne_one h1

private lemma integrable_of_nonneg_bddAbove {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_bdd : BddAbove (range f)) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hf_bdd
  refine Integrable.of_bound hf_meas.aestronglyMeasurable C (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg x)]
  exact hC (mem_range_self x)

/-- **Locally dense graphon inequality**: on an atomless probability space `(Ω, μ)`, if a graphon
`W` is `p`-locally dense, then every bounded measurable nonnegative function `f : Ω → [0, ∞)`
satisfies `p * ‖f‖_1 ^ 2 ≤ ∫ z, f z.1 * W z.1 z.2 * f z.2 ∂(μ.prod μ)`. -/
theorem fractional_ineq_of_isLocallyDense {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [IsAtomless μ] (W : Graphon Ω μ) {p : ℝ}
    (hW : IsLocallyDense W p) {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_bdd : BddAbove (range f)) :
    p * (eLpNorm f 1 μ).toReal ^ 2 ≤ ∫ z, f z.1 * W z.1 z.2 * f z.2 ∂(μ.prod μ) := by
  let K : SymmKernel Ω μ := shiftedKernel W p
  have hind : ∀ U : Set Ω, MeasurableSet U → 0 ≤ kernelQuadForm μ K (U.indicator 1) :=
    (isLocallyDense_iff_forall_kernelQuadForm_shiftedKernel_indicator_nonneg W p).mp hW
  have hf_int : Integrable f μ := integrable_of_nonneg_bddAbove hf_meas hf_nonneg hf_bdd
  rw [← sub_nonneg, ← kernelQuadForm_shiftedKernel_of_nonneg W p hf_int (ae_of_all _ hf_nonneg)]
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  let M : ℝ := sSup (range f)
  have hle : ∀ x, f x ≤ M := fun x ↦ le_csSup hf_bdd (mem_range_self x)
  have hM_nonneg : 0 ≤ M := (hf_nonneg x₀).trans (hle x₀)
  rcases eq_or_lt_of_le hM_nonneg with hM0 | hMpos
  · have hf0 : f = 0 := by
      ext x
      exact le_antisymm ((hle x).trans hM0.symm.le) (hf_nonneg x)
    rw [hf0, kernelQuadForm_zero]
  · let g : Ω → ℝ := fun x ↦ M⁻¹ * f x
    have hg_meas : Measurable g := hf_meas.const_mul M⁻¹
    have hg_mem : ∀ x, g x ∈ Icc 0 1 := fun x ↦ by
      refine ⟨mul_nonneg (inv_nonneg.mpr hMpos.le) (hf_nonneg x), ?_⟩
      calc
        M⁻¹ * f x ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (hle x) (inv_nonneg.mpr hMpos.le)
        _ = 1 := inv_mul_cancel₀ hMpos.ne'
    have hg_nonneg : 0 ≤ kernelQuadForm μ K g :=
      kernelQuadForm_nonneg (symmKernel_memLp_uncurry_top K) hind hg_meas hg_mem
    have hf_eq : f = fun x ↦ M * g x := by
      ext x
      dsimp only [g]
      rw [mul_inv_cancel_left₀ hMpos.ne']
    rw [hf_eq, kernelQuadForm_const_mul]
    exact mul_nonneg (sq_nonneg M) hg_nonneg

/-- **Characterization of `p`-locally dense graphons on atomless probability spaces**: a graphon
`W` is `p`-locally dense if and only if the fractional quadratic inequality holds for every
bounded measurable nonnegative function `f : Ω → [0, ∞)`. -/
theorem isLocallyDense_iff_forall_fractional_ineq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [IsAtomless μ] (W : Graphon Ω μ) (p : ℝ) :
    IsLocallyDense W p ↔
      ∀ f : Ω → ℝ, Measurable f → (∀ x, 0 ≤ f x) → BddAbove (range f) →
        p * (eLpNorm f 1 μ).toReal ^ 2 ≤ ∫ z, f z.1 * W z.1 z.2 * f z.2 ∂(μ.prod μ) :=
  ⟨fun hW _ hf_meas hf_nonneg hf_bdd ↦
      fractional_ineq_of_isLocallyDense W hW hf_meas hf_nonneg hf_bdd,
    isLocallyDense_of_forall_fractional_ineq W⟩

end MainTheorems

/-! ### Finite-scale quantitative estimates -/

section QuantitativeEstimates

/-- **Finite-scale simple-function estimate**: on an atomless probability space `(Ω, μ)`, if `W`
is `p`-locally dense and `f = ∑ i, a i * 1_{A i} : Ω → [0, 1]` for pairwise disjoint measurable
sets `A i`, then for every `m ≠ 0`,
`p * ‖f‖_1 ^ 2 - (max p (1 - p) / (4 * m)) * ∑ i, μ.real (A i) ^ 2 ≤ ∫∫ f(x) W(x, y) f(y)`. -/
theorem finite_scale_ineq_sum_indicator_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [IsAtomless μ] (W : Graphon Ω μ) {p : ℝ}
    (hW : IsLocallyDense W p) {ι : Type*} [Fintype ι] {A : ι → Set Ω}
    (hA_meas : ∀ i, MeasurableSet (A i)) (hA_disj : Pairwise (Disjoint on A))
    (a : ι → ℝ) (hf_mem : ∀ x, (∑ i, a i * (A i).indicator 1 x) ∈ Icc 0 1)
    {m : ℕ} (hm : m ≠ 0) :
    let f : Ω → ℝ := fun x ↦ ∑ i, a i * (A i).indicator 1 x
    p * (eLpNorm f 1 μ).toReal ^ 2 - max p (1 - p) / (4 * m) * ∑ i, μ.real (A i) ^ 2 ≤
      ∫ z, f z.1 * W z.1 z.2 * f z.2 ∂(μ.prod μ) := by
  classical
  dsimp only
  let f : Ω → ℝ := fun x ↦ ∑ i, a i * (A i).indicator 1 x
  let a' : ι → ℝ := fun i ↦ if (A i).Nonempty then a i else 0
  have ha' : ∀ i, a' i ∈ Icc 0 1 := by
    intro i
    by_cases hne : (A i).Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hne' : (A i).Nonempty := ⟨x, hx⟩
      have hfx : f x = a i := by
        dsimp only [f]
        rw [Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim),
          indicator_of_mem hx, Pi.one_apply, mul_one]
        have hx_not : x ∉ A j := Disjoint.notMem_of_mem_left (hA_disj hj.symm) hx
        simp [indicator_of_notMem hx_not]
      simpa only [a', hne', ↓reduceIte, ← hfx] using hf_mem x
    · simp [a', hne]
  have hf_eq : f = fun x ↦ ∑ i, a' i * (A i).indicator 1 x := by
    ext x
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hne : (A i).Nonempty
    · simp [a', hne]
    · have hAi : A i = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      simp [a', hAi]
  let K : SymmKernel Ω μ := shiftedKernel W p
  have hind : ∀ U : Set Ω, MeasurableSet U → 0 ≤ kernelQuadForm μ K (U.indicator 1) :=
    (isLocallyDense_iff_forall_kernelQuadForm_shiftedKernel_indicator_nonneg W p).mp hW
  have hf_int : Integrable f μ := by
    refine integrable_finsetSum _ fun i _ ↦ ?_
    exact ((integrable_indicator_iff (hA_meas i)).mpr integrableOn_const).const_mul (a i)
  have hq := neg_div_four_mul_sum_sq_le_kernelQuadForm_sum_indicator
    (symmKernel_memLp_uncurry_top K) hind hA_meas hA_disj ha' hm
  have hK_le : (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal ≤ max p (1 - p) :=
    eLpNorm_shiftedKernel_top_toReal_le_max W p
  have hsum_nonneg : 0 ≤ ∑ i, μ.real (A i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbound :
      (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal / (4 * m) * ∑ i, μ.real (A i) ^ 2 ≤
        max p (1 - p) / (4 * m) * ∑ i, μ.real (A i) ^ 2 := by
    gcongr
  have hred := kernelQuadForm_shiftedKernel_of_nonneg W p hf_int (ae_of_all _ fun x ↦ (hf_mem x).1)
  rw [← hf_eq] at hq
  change kernelQuadForm μ K f = _ at hred
  linarith

/-- Coefficient-bounded specialization of `finite_scale_ineq_sum_indicator_of_mem_Icc`: when
`a i ∈ [0, 1]` for every `i` and `A i` are pairwise disjoint measurable sets on an atomless
probability space, every `p`-locally dense graphon `W` and `m ≠ 0` satisfy
`p * ‖f‖_1 ^ 2 - (max p (1 - p) / (4 * m)) * ∑ i, μ.real (A i) ^ 2 ≤ ∫∫ f(x) W(x, y) f(y)`. -/
theorem finite_scale_ineq_sum_indicator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [IsAtomless μ] (W : Graphon Ω μ) {p : ℝ}
    (hW : IsLocallyDense W p) {ι : Type*} [Fintype ι] {A : ι → Set Ω}
    (hA_meas : ∀ i, MeasurableSet (A i)) (hA_disj : Pairwise (Disjoint on A))
    {a : ι → ℝ} (ha : ∀ i, a i ∈ Icc 0 1) {m : ℕ} (hm : m ≠ 0) :
    let f : Ω → ℝ := fun x ↦ ∑ i, a i * (A i).indicator 1 x
    p * (eLpNorm f 1 μ).toReal ^ 2 - max p (1 - p) / (4 * m) * ∑ i, μ.real (A i) ^ 2 ≤
      ∫ z, f z.1 * W z.1 z.2 * f z.2 ∂(μ.prod μ) := by
  refine finite_scale_ineq_sum_indicator_of_mem_Icc W hW hA_meas hA_disj a (fun x ↦ ?_) hm
  by_cases hx : ∃ i, x ∈ A i
  · obtain ⟨i₀, hi₀⟩ := hx
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ ?_) (fun h ↦ (h (Finset.mem_univ i₀)).elim),
      indicator_of_mem hi₀, Pi.one_apply, mul_one]
    · exact ha i₀
    · have hnot : x ∉ A j := Disjoint.notMem_of_mem_left (hA_disj hj.symm) hi₀
      simp [indicator_of_notMem hnot]
  · push Not at hx
    have hzero : (∑ i, a i * (A i).indicator 1 x) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [indicator_of_notMem (hx i)]
    rw [hzero]
    exact ⟨le_rfl, zero_le_one⟩

/-- **Finite-scale general-function estimate**: on an atomless probability space `(Ω, μ)`, if `W`
is `p`-locally dense and `f : Ω → [0, 1]` is measurable, then for every `m ≠ 0` and `N : ℕ`,
`p * ‖f‖_1 ^ 2 - max p (1 - p) * (1 / (4 * m) + 2 ^ (1 - N)) ≤ ∫∫ f(x) W(x, y) f(y)`. -/
theorem finite_scale_ineq_general {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [IsAtomless μ] (W : Graphon Ω μ) {p : ℝ}
    (hW : IsLocallyDense W p) {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf_mem : ∀ x, f x ∈ Icc 0 1) {m : ℕ} (hm : m ≠ 0) (N : ℕ) :
    p * (eLpNorm f 1 μ).toReal ^ 2 -
        max p (1 - p) * (1 / (4 * (m : ℝ)) + (2 : ℝ) ^ (1 - (N : ℤ))) ≤
      ∫ z, f z.1 * W z.1 z.2 * f z.2 ∂(μ.prod μ) := by
  let K : SymmKernel Ω μ := shiftedKernel W p
  have hK : MemLp (uncurry K) ⊤ (μ.prod μ) := symmKernel_memLp_uncurry_top K
  have hind : ∀ U : Set Ω, MeasurableSet U → 0 ≤ kernelQuadForm μ K (U.indicator 1) :=
    (isLocallyDense_iff_forall_kernelQuadForm_shiftedKernel_indicator_nonneg W p).mp hW
  have hsimple :
      -((eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal / (4 * m)) ≤
        kernelQuadForm μ K (dyadicFloorApprox N f) := by
    simpa only [coe_dyadicFloorSimpleFunc] using
      neg_div_four_mul_le_kernelQuadForm_simpleFunc hK hind
        (f := dyadicFloorSimpleFunc N f hf_meas hf_mem)
        (fun x ↦ by rw [coe_dyadicFloorSimpleFunc]; exact dyadicFloorApprox_mem_Icc hf_mem x) hm
  have happrox := kernelQuadForm_dyadicFloorApprox_sub_le hK hf_meas hf_mem N
  have hK_le : (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal ≤ max p (1 - p) :=
    eLpNorm_shiftedKernel_top_toReal_le_max W p
  have hscale_nonneg : 0 ≤ 1 / (4 * (m : ℝ)) + (2 : ℝ) ^ (1 - (N : ℤ)) := by positivity
  have hM_mul :
      (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal *
          (1 / (4 * (m : ℝ)) + (2 : ℝ) ^ (1 - (N : ℤ))) ≤
        max p (1 - p) * (1 / (4 * (m : ℝ)) + (2 : ℝ) ^ (1 - (N : ℤ))) :=
    mul_le_mul_of_nonneg_right hK_le hscale_nonneg
  have hmul_eq :
      (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal *
          (1 / (4 * (m : ℝ)) + (2 : ℝ) ^ (1 - (N : ℤ))) =
        (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal / (4 * m) +
          (2 : ℝ) ^ (1 - (N : ℤ)) * (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal := by
    ring
  have hf_int : Integrable f μ :=
    Integrable.of_mem_Icc 0 1 hf_meas.aemeasurable (ae_of_all _ hf_mem)
  have hred := kernelQuadForm_shiftedKernel_of_nonneg W p hf_int (ae_of_all _ fun x ↦ (hf_mem x).1)
  change kernelQuadForm μ K f = _ at hred
  linarith

end QuantitativeEstimates

/-! ### Non-degenerate intended-domain witness on `([0, 1], volume)` -/

section IntendedDomainWitness

/-- Lebesgue probability measure restricted to `[0, 1] ⊆ ℝ`. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Icc (0 : ℝ) 1)

/-- Defining formula of `unitIntervalMeasure`. -/
theorem unitIntervalMeasure_def :
    unitIntervalMeasure = volume.restrict (Icc (0 : ℝ) 1) := by
  rfl

/-- `unitIntervalMeasure` is a probability measure. -/
instance instIsProbabilityMeasureUnitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := by
    rw [unitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num

/-- `unitIntervalMeasure` is atomless. -/
instance instIsAtomlessUnitIntervalMeasure : IsAtomless unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact IsAtomless.restrict measurableSet_Icc

/-- A non-constant two-block graphon on `(ℝ, unitIntervalMeasure)` taking value `1` on pairs on
the same side of `1 / 2` and value `1 / 2` on pairs on opposite sides of `1 / 2`. -/
noncomputable def twoBlockGraphon : Graphon ℝ unitIntervalMeasure where
  toFun x y := if (x < 1 / 2 ↔ y < 1 / 2) then (1 : ℝ) else 1 / 2
  symm' x y := by simp only [iff_comm]
  meas' := by
    have hs : MeasurableSet {z : ℝ × ℝ | z.1 < 1 / 2 ↔ z.2 < 1 / 2} := by
      have heq : {z : ℝ × ℝ | z.1 < 1 / 2 ↔ z.2 < 1 / 2} =
          (Iio (1 / 2 : ℝ) ×ˢ Iio (1 / 2 : ℝ)) ∪
            ((Iio (1 / 2 : ℝ))ᶜ ×ˢ (Iio (1 / 2 : ℝ))ᶜ) := by
        ext z
        simp only [mem_ofPred_eq, mem_union, mem_prod, mem_Iio, mem_compl_iff]
        tauto
      rw [heq]
      exact (measurableSet_Iio.prod measurableSet_Iio).union
        (measurableSet_Iio.compl.prod measurableSet_Iio.compl)
    exact measurable_const.ite hs measurable_const
  bdd' := ⟨1, fun x y ↦ by split_ifs <;> norm_num⟩
  mem01' x y := by split_ifs <;> norm_num

/-- Pointwise evaluation of `twoBlockGraphon`. -/
@[simp, grind =]
theorem twoBlockGraphon_apply (x y : ℝ) :
    twoBlockGraphon x y = if (x < 1 / 2 ↔ y < 1 / 2) then (1 : ℝ) else 1 / 2 := by
  rfl

/-- `twoBlockGraphon` takes values strictly below and strictly above `3 / 4`, so its shifted
kernel at `p = 3 / 4` genuinely changes sign. -/
theorem exists_twoBlockGraphon_lt_and_gt :
    (∃ x y, twoBlockGraphon x y < 3 / 4) ∧ (∃ x y, 3 / 4 < twoBlockGraphon x y) := by
  refine ⟨⟨0, 1, ?_⟩, ⟨0, 0, ?_⟩⟩
  · rw [twoBlockGraphon_apply]
    norm_num
  · rw [twoBlockGraphon_apply]
    norm_num

/-- `twoBlockGraphon` is `(3 / 4)`-locally dense on the atomless probability space
`(ℝ, unitIntervalMeasure)`. -/
theorem isLocallyDense_twoBlockGraphon : IsLocallyDense twoBlockGraphon (3 / 4) := by
  rw [isLocallyDense_iff]
  intro U hU
  let H : Set ℝ := Iio (1 / 2 : ℝ)
  have hH : MeasurableSet H := measurableSet_Iio
  let B : Bool → Set ℝ := fun b ↦ if b then U ∩ H else U ∩ Hᶜ
  have hB_meas : ∀ b, MeasurableSet (B b) := fun b ↦ by
    cases b
    · exact hU.inter hH.compl
    · exact hU.inter hH
  have hB_disj : Pairwise (Disjoint on B) := by
    intro b₁ b₂ hne
    cases b₁ <;> cases b₂
    · exact (hne rfl).elim
    · exact disjoint_compl_left.mono inter_subset_right inter_subset_right
    · exact disjoint_compl_right.mono inter_subset_right inter_subset_right
    · exact (hne rfl).elim
  have hB_union : (⋃ b, B b) = U := by
    ext x
    simp only [mem_iUnion, Bool.exists_bool, B, ↓reduceIte, Bool.false_eq_true, mem_inter_iff,
      mem_compl_iff]
    tauto
  have hK : MemLp (uncurry (twoBlockGraphon : ℝ → ℝ → ℝ)) ⊤
      (unitIntervalMeasure.prod unitIntervalMeasure) :=
    symmKernel_memLp_uncurry_top twoBlockGraphon.toSymmKernel
  have hrect_const : ∀ b₁ b₂ : Bool,
      kernelRectIntegral unitIntervalMeasure twoBlockGraphon (B b₁) (B b₂) =
        (if b₁ = b₂ then (1 : ℝ) else 1 / 2) *
          (unitIntervalMeasure.real (B b₁) * unitIntervalMeasure.real (B b₂)) := by
    intro b₁ b₂
    rw [kernelRectIntegral_def]
    have hcongr : EqOn (fun z : ℝ × ℝ ↦ twoBlockGraphon z.1 z.2)
        (fun _ ↦ if b₁ = b₂ then (1 : ℝ) else 1 / 2) (B b₁ ×ˢ B b₂) := by
      intro z hz
      rcases hz with ⟨hz1, hz2⟩
      cases b₁ <;> cases b₂
      · simp only [B, Bool.false_eq_true, ↓reduceIte, mem_inter_iff, mem_compl_iff, H,
          mem_Iio] at hz1 hz2
        simp only [twoBlockGraphon_apply, hz1.2, hz2.2, ↓reduceIte]
      · simp only [B, Bool.false_eq_true, ↓reduceIte, mem_inter_iff, mem_compl_iff, H,
          mem_Iio] at hz1 hz2
        simp only [twoBlockGraphon_apply, hz1.2, hz2.2, false_iff, not_true_eq_false, ↓reduceIte,
          Bool.false_eq_true]
      · simp only [B, Bool.false_eq_true, ↓reduceIte, mem_inter_iff, mem_compl_iff, H,
          mem_Iio] at hz1 hz2
        simp only [twoBlockGraphon_apply, hz1.2, hz2.2, true_iff, ↓reduceIte, Bool.true_eq_false]
      · simp only [B, ↓reduceIte, mem_inter_iff, H, mem_Iio] at hz1 hz2
        simp only [twoBlockGraphon_apply, hz1.2, hz2.2, ↓reduceIte]
    rw [setIntegral_congr_fun ((hB_meas b₁).prod (hB_meas b₂)) hcongr, setIntegral_const,
      smul_eq_mul, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, mul_comm]
  have htot :
      (∫ z in U ×ˢ U, twoBlockGraphon z.1 z.2 ∂(unitIntervalMeasure.prod unitIntervalMeasure)) =
        unitIntervalMeasure.real (B true) ^ 2 + unitIntervalMeasure.real (B false) ^ 2 +
          unitIntervalMeasure.real (B true) * unitIntervalMeasure.real (B false) := by
    rw [← kernelRectIntegral_def, ← hB_union,
      kernelRectIntegral_iUnion_left hK hB_meas hB_disj]
    simp_rw [kernelRectIntegral_iUnion_right hK hB_meas hB_disj, hrect_const, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
    ring
  have hmeas_add : unitIntervalMeasure.real U =
      unitIntervalMeasure.real (B true) + unitIntervalMeasure.real (B false) := by
    have hunion2 : U = B true ∪ B false := by
      rw [← hB_union]
      ext x
      simp [Bool.exists_bool, or_comm]
    rw [hunion2, measureReal_union (hB_disj (by decide)) (hB_meas false)]
  rw [htot, hmeas_add]
  nlinarith [sq_nonneg (unitIntervalMeasure.real (B true) - unitIntervalMeasure.real (B false))]

/-- Concrete non-degenerate intended-domain witness of `fractional_ineq_of_isLocallyDense` on the
atomless probability space `(ℝ, unitIntervalMeasure)` with the sign-changing `(3 / 4)`-locally
dense graphon `twoBlockGraphon` and the non-constant bounded nonnegative function
`f(x) = if x < 1 / 2 then 2 else 1`. -/
theorem twoBlockGraphon_fractional_ineq_witness :
    let f : ℝ → ℝ := fun x ↦ if x < 1 / 2 then 2 else 1
    (3 / 4 : ℝ) * (eLpNorm f 1 unitIntervalMeasure).toReal ^ 2 ≤
      ∫ z, f z.1 * twoBlockGraphon z.1 z.2 * f z.2
        ∂(unitIntervalMeasure.prod unitIntervalMeasure) := by
  refine fractional_ineq_of_isLocallyDense twoBlockGraphon isLocallyDense_twoBlockGraphon
    (measurable_const.ite measurableSet_Iio measurable_const)
    (fun x ↦ by split_ifs <;> norm_num)
    ⟨2, forall_mem_range.mpr fun x ↦ by split_ifs <;> norm_num⟩

end IntendedDomainWitness

end Papers.arxiv_2609_19014
