module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tenghao Li, Neha Sangwan, Xiaxin Li, Arya
   Mazumdar, "The Noisy Quantitative Group Testing Problem", arXiv:2601.11797 (v2),
   https://arxiv.org/abs/2601.11797. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11797.Defs

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Linear Estimator Row Decompositions, Expectations, and Variances (`arXiv:2601.11797v2`)

Formalizes the shared probabilistic helper lemmas, row decompositions, expectation identities,
exact single-row score-difference variances, and fourth-moment bounds for the linear estimator
in Sections 4.1–4.3 of Li–Sangwan–Li–Mazumdar (*The Noisy Quantitative Group Testing Problem*,
`arXiv:2601.11797v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_11797.integral_linearScore_noiseless_mem`,
  `Papers.arxiv_2601_11797.integral_linearScore_noiseless_notMem`,
  `Papers.arxiv_2601_11797.integral_linearScore_noiseless`,
  `Papers.arxiv_2601_11797.integral_rowDiff_noiseless`,
  `Papers.arxiv_2601_11797.integral_linearScore_sub_noiseless`: exact expectations and mean
  score gap in the noiseless QGT model (`main.tex:441-456`).
* `Papers.arxiv_2601_11797.integral_rowDiff_gaussian`,
  `Papers.arxiv_2601_11797.integral_linearScore_sub_gaussian`: exact single-row and total mean
  score gaps in the additive Gaussian QGT model (`main.tex:783`).
* `Papers.arxiv_2601_11797.integral_rowDiff_zChannel`,
  `Papers.arxiv_2601_11797.integral_linearScore_sub_zChannel`: exact single-row and total mean
  score gaps in the Z-channel QGT model (`main.tex:1016`).
* `Papers.arxiv_2601_11797.variance_rowDiff_noiseless`,
  `Papers.arxiv_2601_11797.variance_rowDiff_gaussian`,
  `Papers.arxiv_2601_11797.variance_rowDiff_zChannel`,
  `Papers.arxiv_2601_11797.le_variance_rowDiff_zChannel`: exact single-row score-difference
  variances across all three QGT models (`main.tex:462, 789, 1022`).
-/

public section

namespace Papers.arxiv_2601_11797

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal Topology

/-- Real `m × n` measurement matrix space. -/
abbrev BMat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

/-- Product sample space of measurement matrix and additive Gaussian noise vector. -/
abbrev GProd (m n : ℕ) := BMat m n × (Fin m → ℝ)

/-- Product sample space of measurement matrix and Z-channel noise matrix. -/
abbrev ZProd (m n : ℕ) := BMat m n × BMat m n

section AlgebraicAndMeasureHelpers

/-- Absolute difference of two binary real numbers is at most `1`. -/
lemma binary_sub_abs_le_one {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    |a - b| ≤ 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- Monotonicity of `Measure.real` under an almost-everywhere implication on a probability
space. -/
lemma measureReal_mono_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S T : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ S → ω ∈ T) :
    P.real S ≤ P.real T := by
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae h)

/-- Finite union bound for `Measure.real` on a probability space. -/
lemma measureReal_iUnion_finset_le {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (S : Finset α) (E : α → Set Ω) :
    P.real (⋃ a ∈ S, E a) ≤ ∑ a ∈ S, P.real (E a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hu : P.real (E a ∪ ⋃ x ∈ s, E x) ≤ P.real (E a) + P.real (⋃ x ∈ s, E x) := by
      simp only [measureReal_def]
      rw [← ENNReal.toReal_add (measure_ne_top P (E a)) (measure_ne_top P (⋃ x ∈ s, E x))]
      exact ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top P (E a), measure_ne_top P (⋃ x ∈ s, E x)⟩)
        (measure_union_le (E a) (⋃ x ∈ s, E x))
    exact hu.trans (add_le_add le_rfl ih)

private lemma memLp_mul_fun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) : MemLp (fun ω ↦ f ω * g ω) 2 μ :=
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num),
      ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]⟩
  hf.fun_mul hg

private lemma memLp_sq_fun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : MemLp f 4 μ) : MemLp (fun ω ↦ f ω ^ 2) 2 μ := by
  rw [show (fun ω ↦ f ω ^ 2) = fun ω ↦ f ω * f ω by ext ω; ring]; exact memLp_mul_fun hf hf

/-- Fourth power of a function in `L^4` is integrable. -/
lemma integrable_pow_four_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 4 μ) : Integrable (fun ω ↦ f ω ^ 4) μ := by
  rw [show (fun ω ↦ f ω ^ 4) = fun ω ↦ (f ω ^ 2) ^ 2 by ext ω; ring]
  exact (memLp_sq_fun hf).integrable_sq

/-- Coordinatewise pairing of two independent families across a product measure is independent. -/
lemma iIndepFun_prod_pair {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure ν]
    {ι : Type*} {α β : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    {X : ∀ i, Ω₁ → α i} {Y : ∀ i, Ω₂ → β i} (hX : iIndepFun X μ) (hY : iIndepFun Y ν)
    (mX : ∀ i, Measurable (X i)) (mY : ∀ i, Measurable (Y i)) :
    iIndepFun (fun i (p : Ω₁ × Ω₂) ↦ (X i p.1, Y i p.2)) (μ.prod ν) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  let Z : ∀ i, Ω₁ × Ω₂ → α i × β i := fun i p ↦ (X i p.1, Y i p.2)
  have mZ : ∀ i, Measurable (Z i) := fun i ↦
    ((mX i).comp measurable_fst).prodMk ((mY i).comp measurable_snd)
  let sec : ∀ i, α i → Set (β i) := fun i x ↦ if hi : i ∈ S then Prod.mk x ⁻¹' sets i else .univ
  have hsec : ∀ i x, MeasurableSet (sec i x) := fun i x ↦ by
    by_cases hi : i ∈ S <;> simp only [sec, hi, ↓reduceDIte]
    exacts [(hsets i hi).preimage measurable_prodMk_left, MeasurableSet.univ]
  let g : ∀ i, α i → ℝ≥0∞ := fun i x ↦ ν (Y i ⁻¹' sec i x)
  have hg_m : ∀ i, Measurable (g i) := fun i ↦ by
    by_cases hi : i ∈ S <;> simp only [g, sec, hi, ↓reduceDIte]
    · exact measurable_measure_prodMk_left ((hsets i hi).preimage (measurable_id.prodMap (mY i)))
    · simp [measurable_const]
  have h_eval : ∀ a : Ω₁, ν (Prod.mk a ⁻¹' ⋂ i ∈ S, Z i ⁻¹' sets i) = ∏ i ∈ S, g i (X i a) :=
    fun a ↦ by
      have hpre : Prod.mk a ⁻¹' (⋂ i ∈ S, Z i ⁻¹' sets i) = ⋂ i ∈ S, Y i ⁻¹' sec i (X i a) := by
        ext b; simp only [Set.mem_preimage, Set.mem_iInter, Z]
        exact ⟨fun h i hi ↦ by simpa [sec, hi] using h i hi,
          fun h i hi ↦ by simpa [sec, hi] using h i hi⟩
      rw [hpre]; exact hY.measure_inter_preimage_eq_mul S fun i _ ↦ hsec i (X i a)
  rw [Measure.prod_apply (Finset.measurableSet_biInter S fun i hi ↦ (hsets i hi).preimage (mZ i))]
  simp_rw [h_eval, lintegral_prod_eq_prod_lintegral_of_indepFun S (fun i a ↦ g i (X i a))
    (hX.comp g hg_m) (fun i ↦ (hg_m i).comp (mX i))]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Measure.prod_apply ((hsets i hi).preimage (mZ i))]
  exact lintegral_congr fun a ↦ by simp [g, sec, hi, Z, Set.preimage]

/-- Composition of a measurable function with paired row variables across a product measure yields
an independent family of measurable functions. -/
lemma iIndepFun_prod_row_comp {Ω₁ Ω₂ α β γ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure ν]
    {m : ℕ} {X : Fin m → Ω₁ → α} {Y : Fin m → Ω₂ → β} (hX : iIndepFun X μ)
    (hY : iIndepFun Y ν) (mX : ∀ t, Measurable (X t)) (mY : ∀ t, Measurable (Y t))
    {g : α × β → γ} (mg : Measurable g) :
    iIndepFun (fun t (p : Ω₁ × Ω₂) ↦ g (X t p.1, Y t p.2)) (μ.prod ν) ∧
      ∀ t, Measurable (fun p : Ω₁ × Ω₂ ↦ g (X t p.1, Y t p.2)) :=
  ⟨(iIndepFun_prod_pair hX hY mX mY).comp (fun _ ↦ g) (fun _ ↦ mg),
    fun t ↦ mg.comp (((mX t).comp measurable_fst).prodMk ((mY t).comp measurable_snd))⟩

private lemma iIndepFun_sumElim_prod {Ω₁ Ω₂ ι₁ ι₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {X : ι₁ → Ω₁ → ℝ} {Y : ι₂ → Ω₂ → ℝ}
    (hX : iIndepFun X μ) (hY : iIndepFun Y ν) (mX : ∀ i, Measurable (X i))
    (mY : ∀ j, Measurable (Y j)) :
    iIndepFun (Sum.elim (fun i (p : Ω₁ × Ω₂) ↦ X i p.1) (fun j (p : Ω₁ × Ω₂) ↦ Y j p.2))
      (μ.prod ν) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  let S₁ := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ := S.preimage Sum.inr Sum.inr_injective.injOn
  let Z : ι₁ ⊕ ι₂ → Ω₁ × Ω₂ → ℝ := Sum.elim (fun i p ↦ X i p.1) (fun j p ↦ Y j p.2)
  have hpre : (⋂ e ∈ S, Z e ⁻¹' sets e) =
      (⋂ i ∈ S₁, X i ⁻¹' sets (Sum.inl i)) ×ˢ (⋂ j ∈ S₂, Y j ⁻¹' sets (Sum.inr j)) := by
    ext ⟨a, b⟩; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, S₁, S₂,
      Finset.mem_preimage, Z]
    exact ⟨fun h ↦ ⟨fun i hi ↦ h (Sum.inl i) hi, fun j hj ↦ h (Sum.inr j) hj⟩,
      fun ⟨h1, h2⟩ e he ↦ by cases e <;> [exact h1 _ he; exact h2 _ he]⟩
  rw [hpre, Measure.prod_prod,
    hX.measure_inter_preimage_eq_mul S₁ fun i hi ↦ hsets _ (Finset.mem_preimage.mp hi),
    hY.measure_inter_preimage_eq_mul S₂ fun j hj ↦ hsets _ (Finset.mem_preimage.mp hj)]
  have hfst : ∀ i ∈ S₁,
      μ (X i ⁻¹' sets (Sum.inl i)) = (μ.prod ν) (Z (Sum.inl i) ⁻¹' sets (Sum.inl i)) :=
    fun i hi ↦ (measurePreserving_fst.measure_preimage
      ((hsets _ (Finset.mem_preimage.mp hi)).preimage (mX i)).nullMeasurableSet).symm
  have hsnd : ∀ j ∈ S₂,
      ν (Y j ⁻¹' sets (Sum.inr j)) = (μ.prod ν) (Z (Sum.inr j) ⁻¹' sets (Sum.inr j)) :=
    fun j hj ↦ (measurePreserving_snd.measure_preimage
      ((hsets _ (Finset.mem_preimage.mp hj)).preimage (mY j)).nullMeasurableSet).symm
  rw [Finset.prod_congr rfl hfst, Finset.prod_congr rfl hsnd,
    show S = S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S₂.map ⟨Sum.inr, Sum.inr_injective⟩ by
      ext (i | j) <;> simp [S₁, S₂],
    Finset.prod_union (Finset.disjoint_left.mpr (by simp)), Finset.prod_map, Finset.prod_map]; rfl

/-- Fourth-moment bound for finite sums of centered independent random variables in `L^4`. -/
lemma integral_sum_pow_four_le_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : ι → Ω → ℝ} (hY : iIndepFun Y μ) (mY : ∀ i, Measurable (Y i))
    (hL4 : ∀ i, MemLp (Y i) 4 μ) (hmean : ∀ i, ∫ ω, Y i ω ∂μ = 0) (S : Finset ι) :
    ∫ ω, (∑ i ∈ S, Y i ω) ^ 4 ∂μ ≤
      (∑ i ∈ S, ∫ ω, Y i ω ^ 4 ∂μ) + 3 * (∑ i ∈ S, ∫ ω, Y i ω ^ 2 ∂μ) ^ 2 := by
  classical
  have : IsProbabilityMeasure μ := hY.isProbabilityMeasure
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    let X : Ω → ℝ := Y a; let Z : Ω → ℝ := fun ω ↦ ∑ i ∈ s, Y i ω
    have mX : Measurable X := mY a
    have mZ : Measurable Z := Finset.measurable_sum s fun i _ ↦ mY i
    have hXL4 : MemLp X 4 μ := hL4 a
    have hZL4 : MemLp Z 4 μ := memLp_finsetSum s fun i _ ↦ hL4 i
    have hZmean : ∫ ω, Z ω ∂μ = 0 := by
      rw [integral_finsetSum s fun i _ ↦ (hL4 i).integrable (by norm_num)]; simp [hmean]
    have hZ2 : ∫ ω, Z ω ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂μ := by
      rw [← variance_of_integral_eq_zero mZ.aemeasurable hZmean,
        show Z = ∑ i ∈ s, Y i by ext ω; simp [Z],
        IndepFun.variance_sum (fun i _ ↦ (hL4 i).mono_exponent (by norm_num))
          fun _ _ _ _ hne ↦ hY.indepFun hne]
      exact Finset.sum_congr rfl fun i _ ↦
        variance_of_integral_eq_zero (mY i).aemeasurable (hmean i)
    have hXZ_ind : IndepFun X Z μ := by
      convert (hY.indepFun_finsetSum_of_notMem mY ha).symm using 1; ext ω; simp [Z]
    have hind_mul : ∀ {u v : ℝ → ℝ}, Measurable u → Measurable v →
        ∫ ω, u (X ω) * v (Z ω) ∂μ = (∫ ω, u (X ω) ∂μ) * ∫ ω, v (Z ω) ∂μ := fun hu hv ↦ by
      simpa only [Function.comp_apply] using (hXZ_ind.comp hu hv).integral_fun_mul_eq_mul_integral
        (hu.comp mX).aestronglyMeasurable (hv.comp mZ).aestronglyMeasurable
    have hX3Z : ∫ ω, X ω ^ 3 * Z ω ∂μ = 0 := by
      rw [hind_mul (u := fun x ↦ x ^ 3) (v := fun x ↦ x)
        (measurable_id.pow_const 3) measurable_id, hZmean, mul_zero]
    have hXZ3 : ∫ ω, X ω * Z ω ^ 3 ∂μ = 0 := by
      rw [hind_mul (u := fun x ↦ x) (v := fun x ↦ x ^ 3)
        measurable_id (measurable_id.pow_const 3), hmean a, zero_mul]
    have hX2Z2 : ∫ ω, X ω ^ 2 * Z ω ^ 2 ∂μ = (∫ ω, X ω ^ 2 ∂μ) * ∫ ω, Z ω ^ 2 ∂μ :=
      hind_mul (u := fun x ↦ x ^ 2) (v := fun x ↦ x ^ 2)
        (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have hI22 : Integrable (fun ω ↦ 6 * (X ω ^ 2 * Z ω ^ 2)) μ :=
      ((memLp_sq_fun hXL4).integrable_mul (memLp_sq_fun hZL4)).const_mul 6
    have hI31 : Integrable (fun ω ↦ 4 * (X ω ^ 3 * Z ω)) μ := by
      rw [show (fun ω ↦ 4 * (X ω ^ 3 * Z ω)) = fun ω ↦ 4 * (X ω ^ 2 * (X ω * Z ω)) by
        ext ω; ring]
      exact ((memLp_sq_fun hXL4).integrable_mul (memLp_mul_fun hXL4 hZL4)).const_mul 4
    have hI13 : Integrable (fun ω ↦ 4 * (X ω * Z ω ^ 3)) μ := by
      rw [show (fun ω ↦ 4 * (X ω * Z ω ^ 3)) = fun ω ↦ 4 * (Z ω ^ 2 * (X ω * Z ω)) by
        ext ω; ring]
      exact ((memLp_sq_fun hZL4).integrable_mul (memLp_mul_fun hXL4 hZL4)).const_mul 4
    have hI4X := integrable_pow_four_of_memLp hXL4; have hI4Z := integrable_pow_four_of_memLp hZL4
    have hI12 : Integrable (fun ω ↦ X ω ^ 4 + 4 * (X ω ^ 3 * Z ω)) μ := hI4X.add hI31
    have hI34 : Integrable (fun ω ↦ 6 * (X ω ^ 2 * Z ω ^ 2) + 4 * (X ω * Z ω ^ 3)) μ :=
      hI22.add hI13
    have hI1234 : Integrable (fun ω ↦ (X ω ^ 4 + 4 * (X ω ^ 3 * Z ω)) +
        (6 * (X ω ^ 2 * Z ω ^ 2) + 4 * (X ω * Z ω ^ 3))) μ := hI12.add hI34
    rw [show (fun ω ↦ (∑ i ∈ insert a s, Y i ω) ^ 4) = fun ω ↦ ((X ω ^ 4 + 4 * (X ω ^ 3 * Z ω)) +
        (6 * (X ω ^ 2 * Z ω ^ 2) + 4 * (X ω * Z ω ^ 3))) + Z ω ^ 4 by
        ext ω; simp only [Finset.sum_insert ha, X, Z]; ring,
      integral_add hI1234 hI4Z, integral_add hI12 hI34, integral_add hI4X hI31,
      integral_add hI22 hI13, integral_const_mul, integral_const_mul, integral_const_mul,
      hX3Z, hXZ3, hX2Z2, hZ2, Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith only [ih, sq_nonneg (∫ ω, Y a ω ^ 2 ∂μ)]

private lemma cauchy_schwarz_indicator_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : MemLp W 2 P) {S : Set Ω} (hS : MeasurableSet S) :
    (∫ ω, S.indicator W ω ∂P) ^ 2 ≤ (∫ ω, W ω ^ 2 ∂P) * P.real S := by
  set b : ℝ := P.real S
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := P) (s := S)) with hb0 | hb_pos
  · dsimp [b]
    rw [← hb0, integral_indicator hS, setIntegral_measure_zero W
      ((measureReal_eq_zero_iff (measure_ne_top P S)).mp hb0.symm)]
    norm_num
  · set a : ℝ := ∫ ω, S.indicator W ω ∂P
    have hSW := (hW.integrable one_le_two).indicator hS
    have hSW2 := hW.integrable_sq.indicator hS
    have hT1 : Integrable (fun ω ↦ b ^ 2 * S.indicator (fun x ↦ W x ^ 2) ω) P := hSW2.const_mul _
    have hT2 : Integrable (fun ω ↦ 2 * a * b * S.indicator W ω) P := hSW.const_mul _
    have hT12 : Integrable (fun ω ↦ b ^ 2 * S.indicator (fun x ↦ W x ^ 2) ω -
        2 * a * b * S.indicator W ω) P := hT1.sub hT2
    have hT3 : Integrable (fun ω ↦ a ^ 2 * S.indicator (1 : Ω → ℝ) ω) P :=
      ((integrable_const (1 : ℝ)).indicator hS).const_mul _
    have hnonneg : 0 ≤ ∫ ω, (b * S.indicator W ω - a * S.indicator (1 : Ω → ℝ) ω) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [show (fun ω ↦ (b * S.indicator W ω - a * S.indicator (1 : Ω → ℝ) ω) ^ 2) =
        fun ω ↦ (b ^ 2 * S.indicator (fun x ↦ W x ^ 2) ω - 2 * a * b * S.indicator W ω) +
          a ^ 2 * S.indicator (1 : Ω → ℝ) ω by
        ext ω; by_cases hω : ω ∈ S <;>
          simp only [Set.indicator_of_mem, Set.indicator_of_notMem, hω, not_false_eq_true,
            Pi.one_apply] <;> ring,
      integral_add hT12 hT3, integral_sub hT1 hT2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_indicator_one hS]
      at hnonneg
    have hle : ∫ ω, S.indicator (fun x ↦ W x ^ 2) ω ∂P ≤ ∫ ω, W ω ^ 2 ∂P :=
      integral_mono hSW2 hW.integrable_sq fun ω ↦ by by_cases hω : ω ∈ S <;> simp [hω, sq_nonneg]
    have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg b)
    exact le_of_mul_le_mul_right (by linarith only [hnonneg, hmul]) hb_pos

private lemma integral_sq_cubed_le_integral_abs_sq_mul_integral_pow_four
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX4 : MemLp X 4 μ) :
    (∫ ω, X ω ^ 2 ∂μ) ^ 3 ≤ (∫ ω, |X ω| ∂μ) ^ 2 * ∫ ω, X ω ^ 4 ∂μ := by
  let f : Ω → ℝ := fun ω ↦ |X ω| ^ ((2 : ℝ) / 3)
  let g : Ω → ℝ := fun ω ↦ |X ω| ^ ((4 : ℝ) / 3)
  have hpq : ((3 : ℝ) / 2).HolderConjugate 3 := by
    rw [Real.holderConjugate_iff]
    constructor <;> norm_num
  have hf_nn : 0 ≤ᵐ[μ] f := Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hg_nn : 0 ≤ᵐ[μ] g := Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hX1 : MemLp X 1 μ := hX4.mono_exponent (by norm_num)
  have hf_Lp : MemLp f (ENNReal.ofReal (3 / 2)) μ := by
    have h1 := hX1.norm_rpow_div (ENNReal.ofReal (2 / 3))
    have h_exp : (1 : ℝ≥0∞) / ENNReal.ofReal (2 / 3) = ENNReal.ofReal (3 / 2) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (by positivity)]
      norm_num
    have h_toReal : (ENNReal.ofReal (2 / 3)).toReal = 2 / 3 :=
      ENNReal.toReal_ofReal (by positivity)
    rw [h_exp, h_toReal] at h1
    exact h1
  have hg_Lp : MemLp g (ENNReal.ofReal 3) μ := by
    have h1 := hX4.norm_rpow_div (ENNReal.ofReal (4 / 3))
    have h_exp : (4 : ℝ≥0∞) / ENNReal.ofReal (4 / 3) = ENNReal.ofReal 3 := by
      have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
      rw [h4, ← ENNReal.ofReal_div_of_pos (by positivity)]
      norm_num
    have h_toReal : (ENNReal.ofReal (4 / 3)).toReal = 4 / 3 :=
      ENNReal.toReal_ofReal (by positivity)
    rw [h_exp, h_toReal] at h1
    exact h1
  have h_holder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq hf_nn hg_nn hf_Lp hg_Lp
  have h_fg : (fun ω ↦ f ω * g ω) = fun ω ↦ X ω ^ 2 := by
    ext ω
    dsimp [f, g]
    rw [← Real.rpow_add' (abs_nonneg (X ω)) (by norm_num)]
    norm_num [sq_abs]
  have h_fp : (fun ω ↦ f ω ^ ((3 : ℝ) / 2)) = fun ω ↦ |X ω| := by
    ext ω
    dsimp [f]
    rw [← Real.rpow_mul (abs_nonneg (X ω))]
    norm_num
  have h_gq : (fun ω ↦ g ω ^ (3 : ℝ)) = fun ω ↦ X ω ^ 4 := by
    ext ω
    dsimp [g]
    rw [← Real.rpow_mul (abs_nonneg (X ω))]
    have h4 : (4 : ℝ) / 3 * 3 = (4 : ℕ) := by norm_num
    rw [h4, Real.rpow_natCast]
    have habs4 : |X ω| ^ 4 = (|X ω| ^ 2) ^ 2 := by ring
    rw [habs4, sq_abs]
    ring
  rw [h_fg, h_fp, h_gq] at h_holder
  have h_lhs_nn : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg (X ω)
  have h_abs_nn : 0 ≤ ∫ ω, |X ω| ∂μ := integral_nonneg fun ω ↦ abs_nonneg (X ω)
  have h_x4_nn : 0 ≤ ∫ ω, X ω ^ 4 ∂μ := integral_nonneg fun _ ↦ by positivity
  have h_cube := pow_le_pow_left₀ h_lhs_nn h_holder 3
  have h_rhs_cube :
      (((∫ ω, |X ω| ∂μ) ^ (1 / ((3 : ℝ) / 2)) * (∫ ω, X ω ^ 4 ∂μ) ^ (1 / (3 : ℝ))) ^ 3) =
        (∫ ω, |X ω| ∂μ) ^ 2 * ∫ ω, X ω ^ 4 ∂μ := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast ((∫ ω, X ω ^ 4 ∂μ) ^ _),
      ← Real.rpow_mul h_abs_nn, ← Real.rpow_mul h_x4_nn]
    have e1 : 1 / ((3 : ℝ) / 2) * (3 : ℕ) = (2 : ℕ) := by norm_num
    have e2 : 1 / (3 : ℝ) * (3 : ℕ) = 1 := by norm_num
    rw [e1, e2, Real.rpow_natCast, Real.rpow_one]
  rwa [h_rhs_cube] at h_cube

/-- Paley–Zygmund lower-tail bound for sums of zero-mean independent random variables with
uniformly bounded fourth-moment kurtosis. -/
lemma measureReal_sum_lt_neg_ge_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (hm : 1 ≤ m) {Y : Fin m → Ω → ℝ} (hY : iIndepFun Y P)
    (mY : ∀ t, Measurable (Y t)) (hL4 : ∀ t, MemLp (Y t) 4 P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) {v K₁ μ : ℝ} (hv : 0 < v) (hK₁ : 0 < K₁)
    (hvar : ∀ t, ∫ ω, Y t ω ^ 2 ∂P = v) (hfour : ∀ t, ∫ ω, Y t ω ^ 4 ∂P ≤ K₁ * v ^ 2)
    (hμ0 : 0 ≤ μ) (hbudget : 16 * (K₁ + 3) * μ ^ 2 ≤ (m : ℝ) * v) :
    1 / (16 * (K₁ + 3)) ≤ P.real {ω | ∑ t : Fin m, Y t ω < -μ} := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let X : Ω → ℝ := fun ω ↦ ∑ t : Fin m, Y t ω
  have mX : Measurable X := Finset.measurable_sum Finset.univ fun t _ ↦ mY t
  have hXL4 : MemLp X 4 P := memLp_finsetSum Finset.univ fun t _ ↦ hL4 t
  have hXL2 : MemLp X 2 P := hXL4.mono_exponent (by norm_num)
  have hXL1 : Integrable X P := memLp_one_iff_integrable.mp (hXL4.mono_exponent (by norm_num))
  have hXmean : ∫ ω, X ω ∂P = 0 := by
    rw [integral_finsetSum Finset.univ fun t _ ↦ (hL4 t).integrable (by norm_num)]; simp [hmean]
  let V : ℝ := (m : ℝ) * v; have hVpos : 0 < V := mul_pos (Nat.cast_pos.mpr hm) hv
  have hXvar : ∫ ω, X ω ^ 2 ∂P = V := by
    rw [← variance_of_integral_eq_zero mX.aemeasurable hXmean,
      show X = ∑ t : Fin m, Y t by ext ω; simp [X],
      IndepFun.variance_sum (fun t _ ↦ (hL4 t).mono_exponent (by norm_num))
        fun _ _ _ _ hne ↦ hY.indepFun hne]
    simp [variance_of_integral_eq_zero (mY _).aemeasurable (hmean _), hvar, V]
  have hXfour : ∫ ω, X ω ^ 4 ∂P ≤ (K₁ + 3) * V ^ 2 := by
    have h4 := integral_sum_pow_four_le_of_iIndepFun hY mY hL4 hmean Finset.univ
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    have hs4 : ∑ t : Fin m, ∫ ω, Y t ω ^ 4 ∂P ≤ K₁ * V ^ 2 :=
      (Finset.sum_le_sum fun t _ ↦ hfour t).trans (by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, V]
        rw [mul_pow, show K₁ * ((m : ℝ) ^ 2 * v ^ 2) = (m : ℝ) ^ 2 * (K₁ * v ^ 2) by ring]
        exact mul_le_mul_of_nonneg_right (by nlinarith only [hm1]) (by positivity))
    have hs2 : ∑ t : Fin m, ∫ ω, Y t ω ^ 2 ∂P = V := by simp [hvar, V]
    rw [hs2] at h4; linarith only [h4, hs4]
  have hberger := integral_sq_cubed_le_integral_abs_sq_mul_integral_pow_four hXL4
  rw [hXvar] at hberger
  have h_abs_sq : V / (K₁ + 3) ≤ (∫ ω, |X ω| ∂P) ^ 2 := (div_le_iff₀ (by linarith only [hK₁])).mpr
    (le_of_mul_le_mul_right (by linarith only [hberger.trans (mul_le_mul_of_nonneg_left hXfour
      (sq_nonneg _))]) (sq_pos_of_pos hVpos))
  let W : Ω → ℝ := fun ω ↦ max (-X ω) (0 : ℝ)
  have hWL2 : MemLp W 2 P := hXL2.of_le ((mX.neg).max measurable_const).aestronglyMeasurable
    (ae_of_all P fun ω ↦ by
      simp only [W, Real.norm_eq_abs, abs_of_nonneg (le_max_right (-X ω) (0 : ℝ))]
      exact max_le (neg_le_abs _) (abs_nonneg _))
  have hW_int : Integrable W P := hWL2.integrable one_le_two
  have hW_eq : 2 * ∫ ω, W ω ∂P = ∫ ω, |X ω| ∂P := by
    have hpt : (fun ω ↦ 2 * W ω) = fun ω ↦ |X ω| - X ω := by
      ext ω; dsimp [W]; rcases le_total 0 (X ω) with hx | hx
      · rw [max_eq_right (by linarith only [hx]), abs_of_nonneg hx]; ring
      · rw [max_eq_left (by linarith only [hx]), abs_of_nonpos hx]; ring
    rw [← integral_const_mul, hpt, integral_sub hXL1.abs hXL1, hXmean, sub_zero]
  have hW_low : Real.sqrt (V / (4 * (K₁ + 3))) ≤ ∫ ω, W ω ∂P := by
    have hdiv : V / (4 * (K₁ + 3)) = (V / (K₁ + 3)) / 4 := by
      field_simp [(by linarith only [hK₁] : 0 < K₁ + 3).ne']
    have hW_sq : (∫ ω, |X ω| ∂P) ^ 2 = 4 * (∫ ω, W ω ∂P) ^ 2 := by rw [← hW_eq]; ring
    exact Real.sqrt_le_iff.mpr ⟨integral_nonneg fun _ ↦ le_max_right _ _,
      by linarith only [h_abs_sq, hW_sq, hdiv]⟩
  let S : Set Ω := {ω | X ω < -μ}
  have hS : MeasurableSet S := measurableSet_lt mX measurable_const
  have hsplit : ∫ ω, W ω ∂P ≤ (∫ ω, S.indicator W ω ∂P) + μ := by
    have h_rhs : Integrable (fun ω ↦ S.indicator W ω + μ) P :=
      (hW_int.indicator hS).add (integrable_const μ)
    refine (integral_mono hW_int h_rhs fun ω ↦ ?_).trans_eq
      (by rw [integral_add (hW_int.indicator hS) (integrable_const μ),
        integral_const, probReal_univ, one_smul])
    dsimp [W]; by_cases hω : ω ∈ S
    · simp [hω, hμ0]
    · rw [Set.indicator_of_notMem hω, zero_add]
      exact max_le (by linarith only [not_lt.mp (show ¬ X ω < -μ from hω)]) hμ0
  have hμ_le : μ ≤ Real.sqrt (V / (4 * (K₁ + 3))) / 2 := by
    have hsq := (le_div_iff₀ (by positivity : 0 < 4 * (K₁ + 3))).mpr
      (by linarith only [hbudget] : (2 * μ) ^ 2 * (4 * (K₁ + 3)) ≤ V)
    linarith only [Real.le_sqrt_of_sq_le hsq]
  have hW2_le : ∫ ω, W ω ^ 2 ∂P ≤ V := by
    rw [← hXvar]; refine integral_mono hWL2.integrable_sq hXL2.integrable_sq fun ω ↦ ?_
    dsimp [W]; rcases le_total 0 (-X ω) with hx | hx
    · rw [max_eq_left hx, neg_sq]
    · rw [max_eq_right hx]; simp [sq_nonneg]
  have hS_sq : V / (16 * (K₁ + 3)) ≤ P.real S * V := by
    have h1 := (pow_le_pow_left₀ (by positivity) (by linarith only [hW_low, hsplit, hμ_le] :
      Real.sqrt (V / (4 * (K₁ + 3))) / 2 ≤ ∫ ω, S.indicator W ω ∂P) 2).trans
      ((cauchy_schwarz_indicator_nonneg hWL2 hS).trans
        (mul_le_mul_of_nonneg_right hW2_le measureReal_nonneg))
    rw [div_pow, Real.sq_sqrt (by positivity)] at h1
    have hdiv2 : V / (4 * (K₁ + 3)) / 2 ^ 2 = V / (16 * (K₁ + 3)) := by field_simp; ring
    rw [mul_comm (P.real S) V]; linarith only [h1, hdiv2]
  have hS_mul : (1 / (16 * (K₁ + 3))) * V ≤ P.real {ω | ∑ t : Fin m, Y t ω < -μ} * V := by
    dsimp only [S, X] at hS_sq
    linarith only [hS_sq, show (1 / (16 * (K₁ + 3))) * V = V / (16 * (K₁ + 3)) by ring]
  exact le_of_mul_le_mul_right hS_mul hVpos

/-- Fourth moment of a centered real Gaussian distribution `gaussianReal 0 v` equals `3 * v^2`. -/
lemma integral_pow_four_gaussianReal_zero (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  have hm : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v =
      iteratedDeriv 4 (mgf (fun x : ℝ ↦ x) (gaussianReal 0 v)) 0 := by
    simpa using (iteratedDeriv_mgf_zero (X := fun x : ℝ ↦ x) (μ := gaussianReal 0 v)
      (by simp) 4).symm
  rw [hm, mgf_fun_id_gaussianReal]; let c : ℝ := (v : ℝ) / 2
  have h0 : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ rexp (c * x ^ 2))
      ((2 * c * t) * rexp (c * t ^ 2)) t := fun t ↦ by
    convert ((hasDerivAt_pow 2 t).const_mul c).exp using 1; ring
  have h1 : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ (2 * c * x) * rexp (c * x ^ 2))
      ((2 * c + 4 * c ^ 2 * t ^ 2) * rexp (c * t ^ 2)) t := fun t ↦ by
    convert ((hasDerivAt_id' t).const_mul (2 * c) |>.fun_mul (h0 t)) using 1; ring
  have h2 : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ (2 * c + 4 * c ^ 2 * x ^ 2) * rexp (c * x ^ 2))
      ((12 * c ^ 2 * t + 8 * c ^ 3 * t ^ 3) * rexp (c * t ^ 2)) t := fun t ↦ by
    convert ((((hasDerivAt_pow 2 t).const_mul (4 * c ^ 2)).const_add (2 * c)).fun_mul (h0 t))
      using 1; ring
  have h3 : HasDerivAt (fun x : ℝ ↦ (12 * c ^ 2 * x + 8 * c ^ 3 * x ^ 3) * rexp (c * x ^ 2))
      (12 * c ^ 2) 0 := by
    convert ((((hasDerivAt_id' (0 : ℝ)).const_mul (12 * c ^ 2)).add
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (8 * c ^ 3))).fun_mul (h0 0)) using 1; norm_num
  rw [show (fun t : ℝ ↦ rexp (0 * t + (v : ℝ) * t ^ 2 / 2)) = fun t ↦ rexp (c * t ^ 2) by
      ext t; simp only [zero_mul, zero_add, c]; ring, iteratedDeriv_eq_iterate]
  change deriv (deriv (deriv (deriv (fun t : ℝ ↦ rexp (c * t ^ 2))))) 0 = _
  rw [funext fun t ↦ (h0 t).deriv, funext fun t ↦ (h1 t).deriv,
    funext fun t ↦ (h2 t).deriv, h3.deriv]; dsimp [c]; ring

/-- Eventually `A * log n ≤ ⌊√n⌋₊` for every real constant `A`. -/
lemma exists_const_mul_log_le_sqrt (A : ℝ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, A * Real.log n ≤ (Nat.floor (Real.sqrt n) : ℝ) := by
  let B : ℝ := max A 1; have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  refine ⟨max 16 (Nat.ceil ((8 * B) ^ 4) + 1), fun n hn ↦ ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn; have hn_pos : (0 : ℝ) < n := by positivity
  let t : ℝ := Real.sqrt (Real.sqrt n)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)
  have ht2 : t ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg n)
  have ht4 : t ^ 4 = n := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2, Real.sq_sqrt hn_pos.le]
  have hlog : Real.log n ≤ 4 * t := by
    rw [← ht4, Real.log_pow, show ((4 : ℕ) : ℝ) = 4 by norm_num]
    linarith only [Real.log_le_sub_one_of_pos ht_pos]
  have h8B : 8 * B < t := by
    have h1 : (Nat.ceil ((8 * B) ^ 4) : ℝ) + 1 ≤ n := by
      exact_mod_cast le_trans (le_max_right _ _) hn
    have hpow4 : (8 * B) ^ 4 < n := by linarith only [h1, Nat.le_ceil ((8 * B) ^ 4)]
    by_contra! hle; linarith only [hpow4, ht4, pow_le_pow_left₀ ht_pos.le hle 4]
  have hfloor : Real.sqrt n / 2 ≤ (Nat.floor (Real.sqrt n) : ℝ) := by
    have h4 : (4 : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hn16)
    linarith only [h4, Nat.lt_floor_add_one (Real.sqrt n)]
  calc A * Real.log n ≤ B * Real.log n :=
        mul_le_mul_of_nonneg_right (le_max_left A 1) (Real.log_natCast_nonneg n)
    _ ≤ B * (4 * t) := mul_le_mul_of_nonneg_left hlog hB.le
    _ = (4 * B) * t := by ring
    _ ≤ (t / 2) * t := mul_le_mul_of_nonneg_right (by linarith only [h8B]) ht_pos.le
    _ = Real.sqrt n / 2 := by rw [← ht2]; ring
    _ ≤ (Nat.floor (Real.sqrt n) : ℝ) := hfloor

/-- For `c > 1`, `(n - 1) * exp(-c * log n) → 0` as `n → ∞`. -/
lemma tendsto_nat_mul_exp_neg_mul_log {c : ℝ} (hc : 1 < c) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) * Real.exp (-c * Real.log n)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ Real.exp (-(c - 1) * Real.log n)) atTop (𝓝 0) := by
    rw [show (fun n : ℕ ↦ Real.exp (-(c - 1) * Real.log n)) =
        (fun x : ℝ ↦ Real.exp (-x)) ∘ fun n : ℕ ↦ (c - 1) * Real.log n by ext n; congr 1; ring]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (sub_pos.mpr hc))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (by filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        exact mul_nonneg (by linarith only [show (1 : ℝ) ≤ n by exact_mod_cast hn])
          (Real.exp_pos _).le)
    ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  calc ((n : ℝ) - 1) * Real.exp (-c * Real.log n)
      ≤ (n : ℝ) * Real.exp (-c * Real.log n) :=
        mul_le_mul_of_nonneg_right (by linarith only) (Real.exp_pos _).le
    _ = Real.exp (Real.log n) * Real.exp (-c * Real.log n) :=
        by rw [Real.exp_log (Nat.cast_pos.mpr hn)]
    _ = Real.exp (-(c - 1) * Real.log n) := by rw [← Real.exp_add]; congr 1; ring

/-- Upper bound `r ^ ⌈b * log n⌉₊ ≤ exp(-c * log n)` whenever `0 < r ≤ 1` and `r ^ b ≤ exp(-c)`. -/
lemma pow_ceil_le_exp_neg {r c : ℝ} {b n : ℕ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hrb : r ^ b ≤ Real.exp (-c)) :
    r ^ Nat.ceil ((b : ℝ) * Real.log n) ≤ Real.exp (-c * Real.log n) := by
  set m := Nat.ceil ((b : ℝ) * Real.log n)
  have hm_log : (m : ℝ) * Real.log r ≤ -c * Real.log n := calc
    (m : ℝ) * Real.log r ≤ ((b : ℝ) * Real.log n) * Real.log r :=
        mul_le_mul_of_nonpos_right (Nat.le_ceil _) (Real.log_nonpos hr0.le hr1)
    _ = Real.log (r ^ b) * Real.log n := by rw [Real.log_pow]; ring
    _ ≤ (-c) * Real.log n := mul_le_mul_of_nonneg_right
        ((Real.log_le_iff_le_exp (pow_pos hr0 b)).mpr hrb) (Real.log_natCast_nonneg n)
    _ = -c * Real.log n := by ring
  rw [← Real.exp_log (pow_pos hr0 m), Real.log_pow]; exact Real.exp_le_exp.mpr hm_log

/-- Lower bound `log n - log 2 ≤ log (n - 1)` for `n ≥ 4`. -/
lemma log_nat_sub_one_ge {n : ℕ} (hn : 4 ≤ n) :
    Real.log n - Real.log 2 ≤ Real.log ((n : ℝ) - 1) := by
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← Real.log_div (by positivity) (by norm_num)]
  exact Real.log_le_log (by positivity) (by linarith only [h4])

end AlgebraicAndMeasureHelpers

section RowDecompositionAndMoments

/-- Measurability of the `t`-th row projection on `BMat m n`. -/
lemma measurable_row_matrix {m n : ℕ} (t : Fin m) :
    Measurable (fun M : BMat m n ↦ M t) := Measurable.of_eval fun _ ↦ Matrix.measurable_apply

/-- Measurability of the `(t, s)` entry of the first factor on `ZProd m n`. -/
lemma measurable_zProd_fst_entry {m n : ℕ} (t : Fin m) (s : Fin n) :
    Measurable (fun q : ZProd m n ↦ q.1 t s) := Matrix.measurable_apply.comp measurable_fst

/-- Measurability of the `(t, s)` entry of the second factor on `ZProd m n`. -/
lemma measurable_zProd_snd_entry {m n : ℕ} (t : Fin m) (s : Fin n) :
    Measurable (fun q : ZProd m n ↦ q.2 t s) := Matrix.measurable_apply.comp measurable_snd

private lemma memLp_entry_matrixBernoulli {m n : ℕ} (p : unitInterval) (t : Fin m) (s : Fin n)
    (r : ℝ≥0∞) : MemLp (fun M : BMat m n ↦ M t s) r (matrixBernoulliMeasure m n p) := by
  refine MemLp.of_bound Matrix.measurable_apply.aestronglyMeasurable 1 ?_
  filter_upwards [ae_isBinaryMatrix_matrixBernoulliMeasure (m := m) (n := n) p] with M hM
  rw [isBinaryMatrix_iff] at hM; rcases hM t s with h | h <;> simp [h]

/-- Each entry of a `Bernoulli(1/2)` measurement matrix belongs to `L^r`. -/
lemma memLp_entry_bernoulli {m n : ℕ} (t : Fin m) (s : Fin n) (r : ℝ≥0∞) :
    MemLp (fun M : BMat m n ↦ M t s) r (bernoulliMatrixMeasure m n) :=
  bernoulliMatrixMeasure_def m n ▸ memLp_entry_matrixBernoulli halfUnitInterval t s r

private lemma memLp_entry_zChannel {m n : ℕ} (p : unitInterval) (t : Fin m) (s : Fin n)
    (r : ℝ≥0∞) : MemLp (fun M : BMat m n ↦ M t s) r (zChannelNoiseMeasure m n p) :=
  zChannelNoiseMeasure_def m n p ▸ memLp_entry_matrixBernoulli (unitInterval.symm p) t s r

private lemma integral_entry_bernoulli {m n : ℕ} (t : Fin m) (s : Fin n) :
    ∫ M : BMat m n, M t s ∂bernoulliMatrixMeasure m n = 1 / 2 := by
  rw [bernoulliMatrixMeasure_def, ← coe_halfUnitInterval]
  exact TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
    (hasLaw_entry_matrixBernoulliMeasure halfUnitInterval t s)

/-- Expectation of a Z-channel noise matrix entry equals `1 - p`. -/
lemma integral_entry_zChannel {m n : ℕ} (p : unitInterval) (t : Fin m) (s : Fin n) :
    ∫ M : BMat m n, M t s ∂zChannelNoiseMeasure m n p = 1 - (p : ℝ) := by
  rw [zChannelNoiseMeasure_def, ← unitInterval.coe_symm_eq p]
  exact TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
    (hasLaw_entry_matrixBernoulliMeasure (unitInterval.symm p) t s)

private lemma variance_entry_bernoulli {m n : ℕ} (t : Fin m) (s : Fin n) :
    Var[fun M : BMat m n ↦ M t s; bernoulliMatrixMeasure m n] = 1 / 4 := by
  rw [bernoulliMatrixMeasure_def]
  have hv := TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure
    (hasLaw_entry_matrixBernoulliMeasure (m := m) (n := n) halfUnitInterval t s)
  rw [coe_halfUnitInterval] at hv; linarith only [hv]

/-- Almost every measurement matrix under `bernoulliMatrixMeasure` is binary. -/
lemma ae_isBinaryMatrix_bernoulli {m n : ℕ} :
    ∀ᵐ M : BMat m n ∂bernoulliMatrixMeasure m n, IsBinaryMatrix M :=
  bernoulliMatrixMeasure_def m n ▸ ae_isBinaryMatrix_matrixBernoulliMeasure halfUnitInterval

/-- Almost every Z-channel noise matrix under `zChannelNoiseMeasure` is binary. -/
lemma ae_isBinaryMatrix_zChannel {m n : ℕ} (p : unitInterval) :
    ∀ᵐ Z : BMat m n ∂zChannelNoiseMeasure m n p, IsBinaryMatrix Z :=
  zChannelNoiseMeasure_def m n p ▸ ae_isBinaryMatrix_matrixBernoulliMeasure _

private lemma iIndepFun_row_entries_bernoulli {m n : ℕ} (t : Fin m) :
    iIndepFun (fun s (M : BMat m n) ↦ M t s) (bernoulliMatrixMeasure m n) :=
  bernoulliMatrixMeasure_def m n ▸ iIndepFun_row_entries_matrixBernoulliMeasure halfUnitInterval t

/-- Expectation of `(a + b * A t i) * (c + d * A t j)` for distinct columns `i ≠ j`. -/
lemma integral_bernoulli_pair_affine {m n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (t : Fin m) (a b c d : ℝ) :
    ∫ A : BMat m n, (a + b * A t i) * (c + d * A t j) ∂bernoulliMatrixMeasure m n =
      (a + b / 2) * (c + d / 2) := by
  let P := bernoulliMatrixMeasure m n
  have hm : ∀ u v : ℝ, Measurable (fun x : ℝ ↦ u + v * x) := fun _ _ ↦
    measurable_const.add (measurable_id.const_mul _)
  have ha : ∀ u v s, AEStronglyMeasurable (fun A : BMat m n ↦ u + v * A t s) P := fun _ _ _ ↦
    (measurable_const.add (Matrix.measurable_apply.const_mul _)).aestronglyMeasurable
  have hmul : ∫ A : BMat m n, (a + b * A t i) * (c + d * A t j) ∂P =
      (∫ A : BMat m n, a + b * A t i ∂P) * ∫ A : BMat m n, c + d * A t j ∂P := by
    simpa only [Function.comp_apply] using (((iIndepFun_row_entries_bernoulli t).indepFun hij).comp
      (hm a b) (hm c d)).integral_fun_mul_eq_mul_integral (ha a b i) (ha c d j)
  have hlin : ∀ (x y : ℝ) (s : Fin n), ∫ A : BMat m n, x + y * A t s ∂P = x + y / 2 :=
    fun x y s ↦ by
      rw [integral_add (integrable_const x)
        (((memLp_entry_bernoulli t s 2).integrable one_le_two).const_mul y),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_entry_bernoulli]
      ring
  rw [hmul, hlin a b i, hlin c d j]

/-- Expectation of `A t i * (1 - A t j)` equals `1 / 4` for `i ≠ j`. -/
lemma integral_entry_mul_one_sub {m n : ℕ} {i j : Fin n} (hij : i ≠ j) (t : Fin m) :
    ∫ A : BMat m n, A t i * (1 - A t j) ∂bernoulliMatrixMeasure m n = 1 / 4 := by
  rw [show (fun A : BMat m n ↦ A t i * (1 - A t j)) =
      fun A ↦ (0 + 1 * A t i) * (1 + -1 * A t j) by ext A; ring,
    integral_bernoulli_pair_affine hij t 0 1 1 (-1)]; norm_num

/-- Expectation of `(1 - A t i) * A t j` equals `1 / 4` for `i ≠ j`. -/
lemma integral_one_sub_mul_entry {m n : ℕ} {i j : Fin n} (hij : i ≠ j) (t : Fin m) :
    ∫ A : BMat m n, (1 - A t i) * A t j ∂bernoulliMatrixMeasure m n = 1 / 4 := by
  rw [show (fun A : BMat m n ↦ (1 - A t i) * A t j) =
      fun A ↦ (1 + -1 * A t i) * (0 + 1 * A t j) by ext A; ring,
    integral_bernoulli_pair_affine hij t 1 (-1) 0 1]; norm_num

private lemma integral_pair_mul_finsetSum_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ι → Ω → ℝ} (hX : iIndepFun X μ) (mX : ∀ s, Measurable (X s))
    {i j : ι} (hij : i ≠ j) (S : Finset ι) (hiS : i ∉ S) (hjS : j ∉ S)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, f (X i ω, X j ω) * g (∑ s ∈ S, X s ω) ∂μ =
      (∫ ω, f (X i ω, X j ω) ∂μ) * ∫ ω, g (∑ s ∈ S, X s ω) ∂μ := by
  classical
  have hdisj : Disjoint ({i, j} : Finset ι) S := Finset.disjoint_left.mpr fun s hs ↦ by
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact hiS
    · rw [Finset.mem_singleton.mp hs']; exact hjS
  let f₂ : (S → ℝ) → ℝ := fun b ↦ g (∑ s : S, b s)
  have hR : (f₂ ∘ fun ω (s : S) ↦ X s.1 ω) = fun ω ↦ g (∑ s ∈ S, X s ω) := by
    ext ω; exact congrArg g (Finset.sum_attach S fun s ↦ X s ω)
  let i₀ : ({i, j} : Finset ι) := ⟨i, Finset.mem_insert_self i {j}⟩
  let j₀ : ({i, j} : Finset ι) := ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
  have hind : IndepFun (fun ω ↦ f (X i ω, X j ω)) (fun ω ↦ g (∑ s ∈ S, X s ω)) μ := by
    rw [← hR]
    exact (hX.indepFun_finset {i, j} S hdisj mX).comp
      (hf.comp ((measurable_pi_apply i₀).prodMk (measurable_pi_apply j₀)))
      (hg.comp (Finset.measurable_sum (Finset.univ : Finset S) fun s _ ↦ measurable_pi_apply s))
  exact hind.integral_fun_mul_eq_mul_integral
    (hf.comp ((mX i).prodMk (mX j))).aestronglyMeasurable
    (hg.comp (Finset.measurable_sum S fun s _ ↦ mX s)).aestronglyMeasurable

private lemma sum_bernoulli_sub_mean_sq {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) {i : Fin n} (hi : i ∈ D) (t : Fin m) :
    (∫ A : BMat m n, (∑ s ∈ D \ {i}, A t s) ∂bernoulliMatrixMeasure m n = ((k : ℝ) - 1) / 2) ∧
    (∫ A : BMat m n, (∑ s ∈ D \ {i}, A t s) ^ 2 ∂bernoulliMatrixMeasure m n =
      (k : ℝ) * ((k : ℝ) - 1) / 4) := by
  have hk_card : D.card = k := mem_sparseSubsets_iff.mp hD
  have hk1 : 1 ≤ k := hk_card ▸ Finset.card_pos.mpr ⟨i, hi⟩
  let P := bernoulliMatrixMeasure m n; let R : BMat m n → ℝ := fun A ↦ ∑ s ∈ D \ {i}, A t s
  have hmean : ∫ A, R A ∂P = ((k : ℝ) - 1) / 2 := by
    rw [integral_finsetSum (D \ {i}) fun s _ ↦ (memLp_entry_bernoulli t s 2).integrable one_le_two]
    simp_rw [integral_entry_bernoulli, Finset.sum_const, ← Finset.erase_eq,
      Finset.card_erase_of_mem hi, hk_card, nsmul_eq_mul, Nat.cast_sub hk1, Nat.cast_one]; ring
  have hvar : Var[R; P] = ((k : ℝ) - 1) / 4 := by
    rw [show R = ∑ s ∈ D \ {i}, fun A : BMat m n ↦ A t s by ext A; simp [R],
      IndepFun.variance_sum (fun s _ ↦ memLp_entry_bernoulli t s 2)
        fun _ _ _ _ hne ↦ (iIndepFun_row_entries_bernoulli t).indepFun hne]
    simp_rw [variance_entry_bernoulli, Finset.sum_const, ← Finset.erase_eq,
      Finset.card_erase_of_mem hi, hk_card, nsmul_eq_mul, Nat.cast_sub hk1, Nat.cast_one]; ring
  have hsub := variance_eq_sub (memLp_finsetSum (D \ {i}) fun s _ ↦ memLp_entry_bernoulli t s 2)
  change Var[R; P] = ∫ A, R A ^ 2 ∂P - (∫ A, R A ∂P) ^ 2 at hsub
  rw [hvar, hmean] at hsub; exact ⟨hmean, by linarith only [hsub]⟩

private lemma integral_row_mem_noiseless {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) {i : Fin n} (hi : i ∈ D) (t : Fin m) :
    ∫ A : BMat m n, A t i * (∑ s ∈ D, A t s) ∂bernoulliMatrixMeasure m n = ((k : ℝ) + 1) / 4 := by
  let P := bernoulliMatrixMeasure m n; let R : BMat m n → ℝ := fun A ↦ ∑ s ∈ D \ {i}, A t s
  have hsplit : (fun A : BMat m n ↦ A t i * (∑ s ∈ D, A t s)) =ᵐ[P] fun A ↦ A t i + A t i * R A :=
    by filter_upwards [ae_isBinaryMatrix_bernoulli] with A hA; rw [isBinaryMatrix_iff] at hA
       rw [← Finset.add_sum_erase D (fun s ↦ A t s) hi, Finset.erase_eq, mul_add, ← sq]
       rcases hA t i with h0 | h0 <;> rw [h0] <;> ring
  have hind : IndepFun (fun A : BMat m n ↦ A t i) R P := by
    convert (iIndepFun_row_entries_bernoulli (m := m) (n := n) t).indepFun_finsetSum_of_notMem
      (fun _ ↦ Matrix.measurable_apply) (by simp : i ∉ D \ {i}) |>.symm using 1
    ext A; simp [R]
  have hmul_int : Integrable (fun A : BMat m n ↦ A t i * R A) P :=
    (memLp_entry_bernoulli t i 2).integrable_mul
      (memLp_finsetSum (D \ {i}) fun s _ ↦ memLp_entry_bernoulli t s 2)
  rw [integral_congr_ae hsplit,
    integral_add ((memLp_entry_bernoulli t i 2).integrable one_le_two) hmul_int,
    hind.integral_fun_mul_eq_mul_integral Matrix.measurable_apply.aestronglyMeasurable
      (Finset.measurable_sum (D \ {i}) fun s _ ↦ Matrix.measurable_apply).aestronglyMeasurable,
    integral_entry_bernoulli, (sum_bernoulli_sub_mean_sq hD hi t).1]; ring

private lemma integral_row_notMem_noiseless {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) {j : Fin n} (hj : j ∉ D) (t : Fin m) :
    ∫ A : BMat m n, A t j * (∑ s ∈ D, A t s) ∂bernoulliMatrixMeasure m n = (k : ℝ) / 4 := by
  have hind : IndepFun (fun A : BMat m n ↦ A t j) (fun A ↦ ∑ s ∈ D, A t s)
      (bernoulliMatrixMeasure m n) := by
    convert (iIndepFun_row_entries_bernoulli (m := m) (n := n) t).indepFun_finsetSum_of_notMem
      (fun _ ↦ Matrix.measurable_apply) hj |>.symm using 1; ext A; simp
  have hD_val : ∫ A : BMat m n, (∑ s ∈ D, A t s) ∂bernoulliMatrixMeasure m n = (k : ℝ) / 2 := by
    rw [integral_finsetSum D fun s _ ↦ (memLp_entry_bernoulli t s 2).integrable one_le_two]
    simp_rw [integral_entry_bernoulli, Finset.sum_const, mem_sparseSubsets_iff.mp hD,
      nsmul_eq_mul]; ring
  rw [hind.integral_fun_mul_eq_mul_integral Matrix.measurable_apply.aestronglyMeasurable
    (Finset.measurable_sum D fun s _ ↦ Matrix.measurable_apply).aestronglyMeasurable,
    integral_entry_bernoulli, hD_val]; ring

/-- Integrability of a single row's contribution to the noiseless linear score. -/
lemma integrable_noiseless_row_score {m n : ℕ} (D : Finset (Fin n)) (r : Fin n)
    (t : Fin m) :
    Integrable (fun A : BMat m n ↦ A t r * noiselessObs A D t) (bernoulliMatrixMeasure m n) := by
  simp_rw [noiselessObs_apply]
  exact (memLp_entry_bernoulli t r 2).integrable_mul
    (memLp_finsetSum D fun s _ ↦ memLp_entry_bernoulli t s 2)

/-- Mean score of a defective item `i ∈ D` under the noiseless Bernoulli linear estimator. -/
theorem integral_linearScore_noiseless_mem {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) {i : Fin n} (hi : i ∈ D) :
    ∫ A : Matrix (Fin m) (Fin n) ℝ,
      linearScore A (noiselessObs A D) i ∂bernoulliMatrixMeasure m n =
      (m : ℝ) * ((k : ℝ) + 1) / 4 := by
  simp_rw [linearScore_apply]
  rw [integral_finsetSum Finset.univ fun t _ ↦ integrable_noiseless_row_score D i t]
  simp_rw [noiselessObs_apply]
  rw [Finset.sum_congr rfl fun t _ ↦ integral_row_mem_noiseless hD hi t,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Mean score of a non-defective item `j ∉ D` under the noiseless Bernoulli linear estimator. -/
theorem integral_linearScore_noiseless_notMem {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) {j : Fin n} (hj : j ∉ D) :
    ∫ A : Matrix (Fin m) (Fin n) ℝ,
      linearScore A (noiselessObs A D) j ∂bernoulliMatrixMeasure m n =
      (m : ℝ) * (k : ℝ) / 4 := by
  simp_rw [linearScore_apply]
  rw [integral_finsetSum Finset.univ fun t _ ↦ integrable_noiseless_row_score D j t]
  simp_rw [noiselessObs_apply]
  rw [Finset.sum_congr rfl fun t _ ↦ integral_row_notMem_noiseless hD hj t,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Combined mean linear score theorem (`main.tex:441, 451`) under
`bernoulliMatrixMeasure m n`. -/
theorem integral_linearScore_noiseless {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) (i : Fin n) :
    (i ∈ D → ∫ A : Matrix (Fin m) (Fin n) ℝ, linearScore A (noiselessObs A D) i
      ∂bernoulliMatrixMeasure m n = (m : ℝ) * ((k : ℝ) + 1) / 4) ∧
    (i ∉ D → ∫ A : Matrix (Fin m) (Fin n) ℝ, linearScore A (noiselessObs A D) i
      ∂bernoulliMatrixMeasure m n = (m : ℝ) * (k : ℝ) / 4) :=
  ⟨fun hi ↦ integral_linearScore_noiseless_mem hD hi,
    fun hi ↦ integral_linearScore_noiseless_notMem hD hi⟩

/-- Exact single-row score difference expectation (`1 / 4`) in the noiseless model
(`main.tex:455`). -/
theorem integral_rowDiff_noiseless {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) {i j : Fin n} (hi : i ∈ D) (hj : j ∉ D) (t : Fin m) :
    ∫ A : Matrix (Fin m) (Fin n) ℝ,
      (A t i * noiselessObs A D t - A t j * noiselessObs A D t) ∂bernoulliMatrixMeasure m n =
      1 / 4 := by
  rw [integral_sub (integrable_noiseless_row_score D i t) (integrable_noiseless_row_score D j t)]
  simp_rw [noiselessObs_apply]
  rw [integral_row_mem_noiseless hD hi t, integral_row_notMem_noiseless hD hj t]; ring

/-- Mean score gap `𝔼[S_i - S_j] = m / 4` in the noiseless model (`main.tex:455`). -/
theorem integral_linearScore_sub_noiseless {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) {i j : Fin n} (hi : i ∈ D) (hj : j ∉ D) :
    ∫ A : Matrix (Fin m) (Fin n) ℝ,
      (linearScore A (noiselessObs A D) i - linearScore A (noiselessObs A D) j)
      ∂bernoulliMatrixMeasure m n = (m : ℝ) / 4 := by
  have hint : ∀ r : Fin n, Integrable (fun A : BMat m n ↦ linearScore A (noiselessObs A D) r)
      (bernoulliMatrixMeasure m n) := fun r ↦ by
    simp_rw [linearScore_apply]
    exact integrable_finsetSum Finset.univ fun t _ ↦ integrable_noiseless_row_score D r t
  rw [integral_sub (hint i) (hint j), integral_linearScore_noiseless_mem hD hi,
    integral_linearScore_noiseless_notMem hD hj]; ring

/-- Coordinate projections under `gaussianNoiseMeasure m σ` belong to `L^r`. -/
lemma memLp_eval_gaussian {m : ℕ} (σ : ℝ) (t : Fin m) (r : ℝ≥0) :
    MemLp (fun N : Fin m → ℝ ↦ N t) r (gaussianNoiseMeasure m σ) :=
  (hasLaw_eval_gaussianNoiseMeasure σ t).memLp (memLp_id_gaussianReal r)

private lemma integral_eval_gaussian {m : ℕ} (σ : ℝ) (t : Fin m) :
    ∫ N : Fin m → ℝ, N t ∂gaussianNoiseMeasure m σ = 0 := by
  rw [(hasLaw_eval_gaussianNoiseMeasure σ t).integral_eq, integral_id_gaussianReal]

/-- Integrability of a single row's score difference under additive Gaussian noise. -/
lemma integrable_gaussian_rowDiff {m n : ℕ} (D : Finset (Fin n)) (i j : Fin n)
    (σ : ℝ) (t : Fin m) :
    Integrable (fun p : GProd m n ↦
        p.1 t i * gaussianObs p.1 p.2 D t - p.1 t j * gaussianObs p.1 p.2 D t)
      ((bernoulliMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)) := by
  rw [show (fun p : GProd m n ↦
        p.1 t i * gaussianObs p.1 p.2 D t - p.1 t j * gaussianObs p.1 p.2 D t) = fun p ↦
      (p.1 t i * noiselessObs p.1 D t - p.1 t j * noiselessObs p.1 D t) +
        (p.1 t i - p.1 t j) * p.2 t by
      ext ⟨A, N⟩; simp only [gaussianObs_apply, noiselessObs_apply]; ring]
  exact ((measurePreserving_fst (ν := gaussianNoiseMeasure m σ)).integrable_comp_of_integrable
      ((integrable_noiseless_row_score D i t).sub (integrable_noiseless_row_score D j t))).add
    ((((memLp_entry_bernoulli t i 2).integrable one_le_two).sub
      ((memLp_entry_bernoulli t j 2).integrable one_le_two)).mul_prod
      ((memLp_eval_gaussian σ t 2).integrable one_le_two))

/-- Exact single-row score difference expectation (`1 / 4`) in the additive Gaussian noise model
(`main.tex:783`). -/
theorem integral_rowDiff_gaussian {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) {i j : Fin n} (hi : i ∈ D) (hj : j ∉ D) (σ : ℝ) (t : Fin m) :
    ∫ p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ),
      (p.1 t i * gaussianObs p.1 p.2 D t - p.1 t j * gaussianObs p.1 p.2 D t)
      ∂((bernoulliMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)) = 1 / 4 := by
  have h1 : Integrable (fun p : GProd m n ↦
      p.1 t i * noiselessObs p.1 D t - p.1 t j * noiselessObs p.1 D t)
      ((bernoulliMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)) :=
    (measurePreserving_fst (ν := gaussianNoiseMeasure m σ)).integrable_comp_of_integrable
      ((integrable_noiseless_row_score D i t).sub (integrable_noiseless_row_score D j t))
  have h2 : Integrable (fun p : GProd m n ↦ (p.1 t i - p.1 t j) * p.2 t)
      ((bernoulliMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)) :=
    (((memLp_entry_bernoulli t i 2).integrable one_le_two).sub
      ((memLp_entry_bernoulli t j 2).integrable one_le_two)).mul_prod
      ((memLp_eval_gaussian σ t 2).integrable one_le_two)
  rw [show (fun p : GProd m n ↦
        p.1 t i * gaussianObs p.1 p.2 D t - p.1 t j * gaussianObs p.1 p.2 D t) = fun p ↦
      (p.1 t i * noiselessObs p.1 D t - p.1 t j * noiselessObs p.1 D t) +
        (p.1 t i - p.1 t j) * p.2 t by
      ext ⟨A, N⟩; simp only [gaussianObs_apply, noiselessObs_apply]; ring,
    integral_add h1 h2,
    integral_fun_fst (fun A : BMat m n ↦ A t i * noiselessObs A D t - A t j * noiselessObs A D t),
    probReal_univ, one_smul, integral_rowDiff_noiseless hD hi hj t,
    integral_prod_mul (fun A : BMat m n ↦ A t i - A t j) (fun N : Fin m → ℝ ↦ N t),
    integral_eval_gaussian σ t, mul_zero, add_zero]

/-- Mean score gap `𝔼[S_i - S_j] = m / 4` in the additive Gaussian noise model
(`main.tex:783`). -/
theorem integral_linearScore_sub_gaussian {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) {i j : Fin n} (hi : i ∈ D) (hj : j ∉ D) (σ : ℝ) :
    ∫ p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ),
      (linearScore p.1 (gaussianObs p.1 p.2 D) i - linearScore p.1 (gaussianObs p.1 p.2 D) j)
      ∂((bernoulliMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)) = (m : ℝ) / 4 := by
  rw [show (fun p : GProd m n ↦
        linearScore p.1 (gaussianObs p.1 p.2 D) i - linearScore p.1 (gaussianObs p.1 p.2 D) j) =
      fun p ↦ ∑ t : Fin m, (p.1 t i * gaussianObs p.1 p.2 D t - p.1 t j * gaussianObs p.1 p.2 D t)
      by ext ⟨A, N⟩; simp only [linearScore_apply, Finset.sum_sub_distrib],
    integral_finsetSum Finset.univ fun t _ ↦ integrable_gaussian_rowDiff D i j σ t,
    Finset.sum_congr rfl fun t _ ↦ integral_rowDiff_gaussian hD hi hj σ t,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private lemma zChannel_row_sum_indepFun {m n : ℕ} (p : unitInterval) (D : Finset (Fin n))
    (i : Fin n) {j : Fin n} (hj : j ∉ D) (t : Fin m) :
    let P := (bernoulliMatrixMeasure m n).prod (zChannelNoiseMeasure m n p)
    let R := fun q : ZProd m n ↦ ∑ s ∈ D \ {i}, q.1 t s * q.2 t s
    (∫ q, q.2 t i * R q ∂P = (∫ q, q.2 t i ∂P) * ∫ q, R q ∂P) ∧
    ∀ {f g : ℝ × ℝ → ℝ}, Measurable f → Measurable g →
      ∫ q, f (q.1 t i, q.1 t j) * g (q.2 t i, R q) ∂P =
        (∫ q, f (q.1 t i, q.1 t j) ∂P) * ∫ q, g (q.2 t i, R q) ∂P := by
  intro P R
  let E : Fin n ⊕ Fin n → ZProd m n → ℝ := Sum.elim (fun s q ↦ q.1 t s) (fun s q ↦ q.2 t s)
  have hsum : iIndepFun E P := iIndepFun_sumElim_prod (iIndepFun_row_entries_bernoulli t)
    (zChannelNoiseMeasure_def m n p ▸
      iIndepFun_row_entries_matrixBernoulliMeasure (unitInterval.symm p) t)
    (fun _ ↦ Matrix.measurable_apply) (fun _ ↦ Matrix.measurable_apply)
  have mAll : ∀ e, Measurable (E e) := fun e ↦ by
    cases e; exacts [measurable_zProd_fst_entry t _, measurable_zProd_snd_entry t _]
  have mR : Measurable R := Finset.measurable_sum (D \ {i}) fun s _ ↦
    (measurable_zProd_fst_entry t s).mul (measurable_zProd_snd_entry t s)
  let S_D : Finset (Fin n ⊕ Fin n) := (D \ {i}).image Sum.inl ∪ (D \ {i}).image Sum.inr
  have hd1 : Disjoint ({Sum.inr i} : Finset (Fin n ⊕ Fin n)) S_D := by
    rw [Finset.disjoint_left]; simp [S_D]
  have hd2 : Disjoint ({Sum.inl i, Sum.inl j} : Finset (Fin n ⊕ Fin n)) ({Sum.inr i} ∪ S_D) := by
    rw [Finset.disjoint_left]; rintro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [S_D, hj]
  refine ⟨?_, fun {f g} hf hg ↦ ?_⟩
  · let g₂ : (S_D → ℝ) → ℝ := fun b ↦ ∑ s ∈ (D \ {i}).attach,
      b ⟨Sum.inl s.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ s.2)⟩ *
      b ⟨Sum.inr s.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ s.2)⟩
    have hR : (g₂ ∘ fun (q : ZProd m n) (e : S_D) ↦ E e.1 q) = R := by
      ext q; exact Finset.sum_attach (D \ {i}) fun s ↦ q.1 t s * q.2 t s
    have hind : IndepFun (fun q ↦ q.2 t i) R P := by
      rw [← hR]
      exact (hsum.indepFun_finset _ _ hd1 mAll).comp
        (measurable_pi_apply (⟨Sum.inr i, Finset.mem_singleton_self _⟩ :
          ({Sum.inr i} : Finset (Fin n ⊕ Fin n))))
        (Finset.measurable_sum _ fun _ _ ↦ (measurable_pi_apply _).mul (measurable_pi_apply _))
    exact hind.integral_fun_mul_eq_mul_integral
      (measurable_zProd_snd_entry t i).aestronglyMeasurable mR.aestronglyMeasurable
  · let T : Finset (Fin n ⊕ Fin n) := {Sum.inr i} ∪ S_D
    let inlMem (s : ↥(D \ {i})) : T := ⟨Sum.inl s.1,
      Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ s.2))⟩
    let inrMem (s : ↥(D \ {i})) : T := ⟨Sum.inr s.1,
      Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ s.2))⟩
    let inrI : T := ⟨Sum.inr i, Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩
    let inlI : ({Sum.inl i, Sum.inl j} : Finset (Fin n ⊕ Fin n)) :=
      ⟨Sum.inl i, Finset.mem_insert_self _ _⟩
    let inlJ : ({Sum.inl i, Sum.inl j} : Finset (Fin n ⊕ Fin n)) :=
      ⟨Sum.inl j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    let g₂ : (T → ℝ) → ℝ := fun b ↦
      g (b inrI, ∑ s ∈ (D \ {i}).attach, b (inlMem s) * b (inrMem s))
    have hR : (g₂ ∘ fun (q : ZProd m n) e ↦ E e.1 q) = fun q ↦ g (q.2 t i, R q) := by
      ext q; simp only [Function.comp_apply, g₂, R, E, inrI, inlMem, inrMem, Sum.elim_inl,
        Sum.elim_inr]
      congr 2; exact Finset.sum_attach (D \ {i}) fun s ↦ q.1 t s * q.2 t s
    have hind : IndepFun (fun q ↦ f (q.1 t i, q.1 t j)) (fun q ↦ g (q.2 t i, R q)) P := by
      rw [← hR]
      exact (hsum.indepFun_finset _ _ hd2 mAll).comp
        (hf.comp ((measurable_pi_apply inlI).prodMk (measurable_pi_apply inlJ)))
        (hg.comp ((measurable_pi_apply inrI).prodMk (Finset.measurable_sum _ fun s _ ↦
          (measurable_pi_apply (inlMem s)).mul (measurable_pi_apply (inrMem s)))))
    exact hind.integral_fun_mul_eq_mul_integral
      (hf.comp ((measurable_zProd_fst_entry t i).prodMk
        (measurable_zProd_fst_entry t j))).aestronglyMeasurable
      (hg.comp ((measurable_zProd_snd_entry t i).prodMk mR)).aestronglyMeasurable

private lemma memLp_zChannel_entry_prod {m n : ℕ} (p : unitInterval) (t : Fin m) (s : Fin n)
    (r : ℝ≥0∞) :
    MemLp (fun q : ZProd m n ↦ q.1 t s * q.2 t s) r
      ((bernoulliMatrixMeasure m n).prod (zChannelNoiseMeasure m n p)) := by
  refine MemLp.of_bound ((measurable_zProd_fst_entry t s).mul
    (measurable_zProd_snd_entry t s)).aestronglyMeasurable 1 ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_isBinaryMatrix_bernoulli,
    Measure.quasiMeasurePreserving_snd.ae (ae_isBinaryMatrix_zChannel p)] with q hA hZ
  rw [isBinaryMatrix_iff] at hA hZ
  rcases hA t s with h0 | h0 <;> rcases hZ t s with k0 | k0 <;> simp [h0, k0]

/-- Mean, second-moment, and centered fourth-moment bounds for the reduced Z-channel row sum. -/
lemma zChannel_row_moments {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) {i : Fin n} (hi : i ∈ D) (p : unitInterval) (t : Fin m) :
    let P := (bernoulliMatrixMeasure m n).prod (zChannelNoiseMeasure m n p)
    let qR : ℝ := 1 - (p : ℝ)
    let R : ZProd m n → ℝ := fun q ↦ ∑ s ∈ D \ {i}, q.1 t s * q.2 t s
    let μR : ℝ := ((k : ℝ) - 1) * qR / 2
    MemLp R 4 P ∧ ∫ q, R q ∂P = μR ∧
    ∫ q, R q ^ 2 ∂P = ((k : ℝ) - 1) * qR / 2 + ((k : ℝ) - 1) * ((k : ℝ) - 2) * qR ^ 2 / 4 ∧
    ∫ q, (R q - μR) ^ 4 ∂P ≤ ((k : ℝ) - 1) * (qR / 2) + 3 * (((k : ℝ) - 1) * (qR / 2)) ^ 2 := by
  intro P qR R μR
  have hk_card : D.card = k := mem_sparseSubsets_iff.mp hD
  have hk1 : 1 ≤ k := hk_card ▸ Finset.card_pos.mpr ⟨i, hi⟩
  let B : Fin n → ZProd m n → ℝ := fun s q ↦ q.1 t s * q.2 t s
  let Y : Fin n → ZProd m n → ℝ := fun s q ↦ B s q - qR / 2
  have hB_Lp : ∀ s r, MemLp (B s) r P := fun s r ↦ memLp_zChannel_entry_prod p t s r
  have hR_Lp4 : MemLp R 4 P := memLp_finsetSum (D \ {i}) fun s _ ↦ hB_Lp s 4
  have hB_indep : iIndepFun B P := (iIndepFun_prod_pair (iIndepFun_row_entries_bernoulli t)
    (zChannelNoiseMeasure_def m n p ▸
      iIndepFun_row_entries_matrixBernoulliMeasure (unitInterval.symm p) t)
    (fun _ ↦ Matrix.measurable_apply) (fun _ ↦ Matrix.measurable_apply)).comp
    (fun _ x ↦ x.1 * x.2) (fun _ ↦ measurable_fst.mul measurable_snd)
  have hB_mean : ∀ s, ∫ q, B s q ∂P = qR / 2 := fun s ↦ by
    change ∫ q, (fun A : BMat m n ↦ A t s) q.1 * (fun Z : BMat m n ↦ Z t s) q.2 ∂P = _
    rw [integral_prod_mul (fun A : BMat m n ↦ A t s) (fun Z : BMat m n ↦ Z t s),
      integral_entry_bernoulli, integral_entry_zChannel]; dsimp [qR]; ring
  have hB_var : ∀ s, Var[B s; P] = (qR / 2) * (1 - qR / 2) := fun s ↦ by
    have hsq_ae : (fun q ↦ B s q ^ 2) =ᵐ[P] fun q ↦ B s q := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_isBinaryMatrix_bernoulli,
        Measure.quasiMeasurePreserving_snd.ae (ae_isBinaryMatrix_zChannel p)] with q hA hZ
      rw [isBinaryMatrix_iff] at hA hZ; dsimp [B]
      rcases hA t s with h0 | h0 <;> rcases hZ t s with k0 | k0 <;> simp [h0, k0]
    rw [variance_eq_sub (hB_Lp s 2)]; change ∫ q, B s q ^ 2 ∂P - (∫ q, B s q ∂P) ^ 2 = _
    rw [integral_congr_ae hsq_ae, hB_mean s]; ring
  have hcard : ((D \ {i}).card : ℝ) = (k : ℝ) - 1 := by
    rw [← Finset.erase_eq, Finset.card_erase_of_mem hi, hk_card, Nat.cast_sub hk1, Nat.cast_one]
  have hR_mean : ∫ q, R q ∂P = μR := by
    rw [integral_finsetSum (D \ {i}) fun s _ ↦ (hB_Lp s 2).integrable one_le_two]
    simp_rw [hB_mean, Finset.sum_const, nsmul_eq_mul, hcard]; dsimp [μR]; ring
  have hR2 : ∫ q, R q ^ 2 ∂P =
      ((k : ℝ) - 1) * qR / 2 + ((k : ℝ) - 1) * ((k : ℝ) - 2) * qR ^ 2 / 4 := by
    have hR_var : Var[R; P] = ((k : ℝ) - 1) * (qR / 2 * (1 - qR / 2)) := by
      rw [show R = ∑ s ∈ D \ {i}, B s by ext q; simp [R, B],
        IndepFun.variance_sum (fun s _ ↦ hB_Lp s 2) (fun _ _ _ _ hne ↦ hB_indep.indepFun hne)]
      simp_rw [hB_var, Finset.sum_const, nsmul_eq_mul, hcard]
    have hsub := variance_eq_sub (hR_Lp4.mono_exponent (by norm_num))
    change Var[R; P] = ∫ q, R q ^ 2 ∂P - (∫ q, R q ∂P) ^ 2 at hsub
    rw [hR_var, hR_mean] at hsub; dsimp [μR] at hsub; linarith only [hsub]
  have mY : ∀ s, Measurable (Y s) := fun s ↦
    ((measurable_zProd_fst_entry t s).mul (measurable_zProd_snd_entry t s)).sub measurable_const
  have hY_L4 : ∀ s, MemLp (Y s) 4 P := fun s ↦ (hB_Lp s 4).sub (memLp_const (qR / 2))
  have hY_mean : ∀ s, ∫ q, Y s q ∂P = 0 := fun s ↦ by
    rw [integral_sub ((hB_Lp s 2).integrable one_le_two) (integrable_const _), hB_mean s,
      integral_const, probReal_univ, one_smul, sub_self]
  have hY2_le : ∀ s, ∫ q, Y s q ^ 2 ∂P ≤ qR / 2 := fun s ↦ by
    have hv : ∫ q, Y s q ^ 2 ∂P = Var[B s; P] := by
      rw [← variance_of_integral_eq_zero (mY s).aemeasurable (hY_mean s)]
      exact variance_sub_const (hB_Lp s 2).aestronglyMeasurable (qR / 2)
    rw [hv, hB_var s]
    have := sub_nonneg.mpr p.2.2
    exact mul_le_of_le_one_right (by positivity) (by linarith only [this])
  have hY4_le : ∀ s, ∫ q, Y s q ^ 4 ∂P ≤ qR / 2 := fun s ↦ by
    have hae : ∀ᵐ q ∂P, Y s q ^ 4 ≤ Y s q ^ 2 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_isBinaryMatrix_bernoulli,
        Measure.quasiMeasurePreserving_snd.ae (ae_isBinaryMatrix_zChannel p)] with q hA hZ
      rw [isBinaryMatrix_iff] at hA hZ
      have hB01 : 0 ≤ B s q ∧ B s q ≤ 1 := by
        dsimp [B]; rcases hA t s with h0 | h0 <;> rcases hZ t s with k0 | k0 <;> simp [h0, k0]
      have hqR0 : 0 ≤ qR := sub_nonneg.mpr p.2.2; have hqR1 : qR ≤ 1 := sub_le_self _ p.2.1
      have hY_bd : Y s q ^ 2 ≤ 1 := by
        have h1 : -1 ≤ Y s q := by dsimp [Y]; linarith only [hB01.1, hqR1]
        have h2 : Y s q ≤ 1 := by dsimp [Y]; linarith only [hB01.2, hqR0]
        nlinarith only [h1, h2]
      rw [show Y s q ^ 4 = Y s q ^ 2 * Y s q ^ 2 by ring]
      exact mul_le_of_le_one_left (sq_nonneg _) hY_bd
    exact (integral_mono_ae (integrable_pow_four_of_memLp (hY_L4 s))
      ((hY_L4 s).mono_exponent (by norm_num)).integrable_sq hae).trans (hY2_le s)
  have hR4 : ∫ q, (R q - μR) ^ 4 ∂P ≤
      ((k : ℝ) - 1) * (qR / 2) + 3 * (((k : ℝ) - 1) * (qR / 2)) ^ 2 := by
    rw [show (fun q ↦ (R q - μR) ^ 4) = fun q ↦ (∑ s ∈ D \ {i}, Y s q) ^ 4 by
      ext q; simp only [R, Y, B, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
      dsimp [μR]; ring]
    refine (integral_sum_pow_four_le_of_iIndepFun (hB_indep.comp (fun _ x ↦ x - qR / 2)
      (fun _ ↦ measurable_id.sub measurable_const)) mY hY_L4 hY_mean (D \ {i})).trans ?_
    have hs4 : ∑ s ∈ D \ {i}, ∫ q, Y s q ^ 4 ∂P ≤ ((k : ℝ) - 1) * (qR / 2) :=
      (Finset.sum_le_sum fun s _ ↦ hY4_le s).trans_eq (by simp [hcard])
    have hs2 : ∑ s ∈ D \ {i}, ∫ q, Y s q ^ 2 ∂P ≤ ((k : ℝ) - 1) * (qR / 2) :=
      (Finset.sum_le_sum fun s _ ↦ hY2_le s).trans_eq (by simp [hcard])
    exact add_le_add hs4 (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hs2 2)
      (by norm_num))
  exact ⟨hR_Lp4, hR_mean, hR2, hR4⟩

/-- Integrability of a single row's score difference under Z-channel noise. -/
lemma integrable_zChannel_rowDiff {m n : ℕ} (D : Finset (Fin n)) (i j : Fin n)
    (p : unitInterval) (t : Fin m) :
    Integrable (fun q : ZProd m n ↦
        q.1 t i * zChannelObs q.1 q.2 D t - q.1 t j * zChannelObs q.1 q.2 D t)
      ((bernoulliMatrixMeasure m n).prod (zChannelNoiseMeasure m n p)) := by
  let P := (bernoulliMatrixMeasure m n).prod (zChannelNoiseMeasure m n p)
  have hobs : MemLp (fun q : ZProd m n ↦ zChannelObs q.1 q.2 D t) 2 P := by
    simp_rw [zChannelObs_apply]
    exact memLp_finsetSum D fun s _ ↦ memLp_zChannel_entry_prod p t s 2
  exact ((memLp_entry_bernoulli t i 2).comp_measurePreserving
    measurePreserving_fst |>.integrable_mul hobs).sub
    ((memLp_entry_bernoulli t j 2).comp_measurePreserving
      measurePreserving_fst |>.integrable_mul hobs)

/-- Exact single-row score difference expectation `(1 - p) / 4` in the Z-channel model
(`main.tex:1016`). -/
theorem integral_rowDiff_zChannel {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) {i j : Fin n} (hi : i ∈ D) (hj : j ∉ D) (p : unitInterval)
    (t : Fin m) :
    ∫ q : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ,
      (q.1 t i * zChannelObs q.1 q.2 D t - q.1 t j * zChannelObs q.1 q.2 D t)
      ∂((bernoulliMatrixMeasure m n).prod (zChannelNoiseMeasure m n p)) = (1 - (p : ℝ)) / 4 := by
  let P := (bernoulliMatrixMeasure m n).prod (zChannelNoiseMeasure m n p)
  let R : ZProd m n → ℝ := fun q ↦ ∑ s ∈ D \ {i}, q.1 t s * q.2 t s
  have hij : i ≠ j := fun heq ↦ hj (heq ▸ hi)
  have hsplit : (fun q : ZProd m n ↦
        q.1 t i * zChannelObs q.1 q.2 D t - q.1 t j * zChannelObs q.1 q.2 D t) =ᵐ[P]
      fun q ↦ q.1 t i * (1 - q.1 t j) * q.2 t i + (q.1 t i - q.1 t j) * R q := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_isBinaryMatrix_bernoulli] with q hq
    rw [isBinaryMatrix_iff] at hq
    rw [zChannelObs_apply, ← Finset.add_sum_erase D (fun s ↦ q.1 t s * q.2 t s) hi,
      Finset.erase_eq]
    rcases hq t i with h0 | h0 <;> rw [h0] <;> ring
  have hE1 := fun s r ↦ (memLp_entry_bernoulli (m := m) (n := n) t s r).comp_measurePreserving
    (measurePreserving_fst (ν := zChannelNoiseMeasure m n p))
  have h1_int : Integrable (fun q : ZProd m n ↦ q.1 t i * (1 - q.1 t j) * q.2 t i) P :=
    (memLp_mul_fun (hE1 i 4) ((memLp_const 1).sub (hE1 j 4))).integrable_mul
      ((memLp_entry_zChannel p t i 2).comp_measurePreserving measurePreserving_snd)
  have h2_int : Integrable (fun q : ZProd m n ↦ (q.1 t i - q.1 t j) * R q) P :=
    ((hE1 i 2).sub (hE1 j 2)).integrable_mul
      ((zChannel_row_moments hD hi p t).1.mono_exponent (by norm_num) : MemLp R 2 P)
  obtain ⟨_, hind2⟩ := zChannel_row_sum_indepFun p D i hj t
  have hsub_eq : ∫ q : ZProd m n, (q.1 t i - q.1 t j) ∂P = 0 := by
    rw [integral_fun_fst (fun A : BMat m n ↦ A t i - A t j), probReal_univ, one_smul,
      integral_sub ((memLp_entry_bernoulli t i 2).integrable one_le_two)
        ((memLp_entry_bernoulli t j 2).integrable one_le_two)]
    simp_rw [integral_entry_bernoulli]; ring
  rw [integral_congr_ae hsplit, integral_add h1_int h2_int,
    hind2 (f := fun a : ℝ × ℝ ↦ a.1 * (1 - a.2)) (g := fun b : ℝ × ℝ ↦ b.1)
      (measurable_fst.mul (measurable_const.sub measurable_snd)) measurable_fst,
    hind2 (f := fun a : ℝ × ℝ ↦ a.1 - a.2) (g := fun b : ℝ × ℝ ↦ b.2)
      (measurable_fst.sub measurable_snd) measurable_snd,
    integral_fun_fst (fun A : BMat m n ↦ A t i * (1 - A t j)),
    integral_fun_snd (fun Z : BMat m n ↦ Z t i)]; simp_rw [probReal_univ, one_smul]
  rw [integral_entry_mul_one_sub hij t, integral_entry_zChannel, hsub_eq, zero_mul, add_zero]
  ring

/-- Mean score gap `𝔼[S_i - S_j] = (1 - p) * m / 4` in the Z-channel model
(`main.tex:1016`). -/
theorem integral_linearScore_sub_zChannel {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) {i j : Fin n} (hi : i ∈ D) (hj : j ∉ D) (p : unitInterval) :
    ∫ q : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ,
      (linearScore q.1 (zChannelObs q.1 q.2 D) i - linearScore q.1 (zChannelObs q.1 q.2 D) j)
      ∂((bernoulliMatrixMeasure m n).prod (zChannelNoiseMeasure m n p)) =
      (1 - (p : ℝ)) * (m : ℝ) / 4 := by
  rw [show (fun q : ZProd m n ↦
        linearScore q.1 (zChannelObs q.1 q.2 D) i - linearScore q.1 (zChannelObs q.1 q.2 D) j) =
      fun q ↦ ∑ t : Fin m, (q.1 t i * zChannelObs q.1 q.2 D t - q.1 t j * zChannelObs q.1 q.2 D t)
      by ext ⟨A, Z⟩; simp only [linearScore_apply, Finset.sum_sub_distrib],
    integral_finsetSum Finset.univ fun t _ ↦ integrable_zChannel_rowDiff D i j p t,
    Finset.sum_congr rfl fun t _ ↦ integral_rowDiff_zChannel hD hi hj p t,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Exact single-row score-difference variance in the noiseless model (`main.tex:462`):
`Var[z_t] = (k^2 + k) / 8 - 1 / 16`. -/
theorem variance_rowDiff_noiseless {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) {i j : Fin n} (hi : i ∈ D) (hj : j ∉ D) (t : Fin m) :
    Var[fun A : Matrix (Fin m) (Fin n) ℝ ↦
        A t i * noiselessObs A D t - A t j * noiselessObs A D t; bernoulliMatrixMeasure m n] =
      ((k : ℝ) ^ 2 + k) / 8 - 1 / 16 := by
  let P := bernoulliMatrixMeasure m n
  let Z : BMat m n → ℝ := fun A ↦ A t i * noiselessObs A D t - A t j * noiselessObs A D t
  let R : BMat m n → ℝ := fun A ↦ ∑ s ∈ D \ {i}, A t s
  have hij : i ≠ j := fun heq ↦ hj (heq ▸ hi)
  have hobs : MemLp (fun A : BMat m n ↦ noiselessObs A D t) 4 P := by
    simp_rw [noiselessObs_apply]; exact memLp_finsetSum D fun s _ ↦ memLp_entry_bernoulli t s 4
  have hZ_Lp : MemLp Z 2 P := (memLp_mul_fun (memLp_entry_bernoulli t i 4) hobs).sub
    (memLp_mul_fun (memLp_entry_bernoulli t j 4) hobs)
  have hsq_ae : (fun A ↦ Z A ^ 2) =ᵐ[P]
      fun A ↦ A t i * (1 - A t j) * (1 + R A) ^ 2 + (1 - A t i) * A t j * R A ^ 2 := by
    filter_upwards [ae_isBinaryMatrix_bernoulli] with A hA; rw [isBinaryMatrix_iff] at hA
    have hsum : noiselessObs A D t = A t i + R A := by
      rw [noiselessObs_apply, ← Finset.add_sum_erase D (fun s ↦ A t s) hi, Finset.erase_eq]
    dsimp [Z]; rw [hsum]
    rcases hA t i with h0 | h0 <;> rcases hA t j with k0 | k0 <;> rw [h0, k0] <;> ring
  have mE : ∀ s : Fin n, Measurable (fun A : BMat m n ↦ A t s) := fun _ ↦ Matrix.measurable_apply
  have hR_Lp4 : MemLp R 4 P := memLp_finsetSum (D \ {i}) fun s _ ↦ memLp_entry_bernoulli t s 4
  have ht1 : Integrable (fun A : BMat m n ↦ A t i * (1 - A t j) * (1 + R A) ^ 2) P :=
    (memLp_mul_fun (memLp_entry_bernoulli t i 4)
      ((memLp_const 1).sub (memLp_entry_bernoulli t j 4))).integrable_mul
      (memLp_sq_fun ((memLp_const (1 : ℝ) : MemLp (fun _ : BMat m n ↦ (1 : ℝ)) 4 P).add hR_Lp4))
  have ht2 : Integrable (fun A : BMat m n ↦ (1 - A t i) * A t j * R A ^ 2) P :=
    (memLp_mul_fun ((memLp_const 1).sub (memLp_entry_bernoulli t i 4))
      (memLp_entry_bernoulli t j 4)).integrable_mul (memLp_sq_fun hR_Lp4)
  have h1R2 : ∫ A, (1 + R A) ^ 2 ∂P = ((k : ℝ) ^ 2 + 3 * k) / 4 := by
    have hR2 : MemLp R 2 P := hR_Lp4.mono_exponent (by norm_num)
    rw [show (fun A ↦ (1 + R A) ^ 2) = fun A ↦ ((1 : ℝ) + 2 * R A) + R A ^ 2 by ext A; ring,
      integral_add (f := fun A : BMat m n ↦ (1 : ℝ) + 2 * R A)
        ((integrable_const 1).add ((hR2.integrable one_le_two).const_mul 2))
        hR2.integrable_sq,
      integral_add (f := fun _ : BMat m n ↦ (1 : ℝ)) (g := fun A : BMat m n ↦ 2 * R A)
        (integrable_const 1) ((hR2.integrable one_le_two).const_mul 2),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      (sum_bernoulli_sub_mean_sq hD hi t).1, (sum_bernoulli_sub_mean_sq hD hi t).2]; ring
  rw [variance_eq_sub hZ_Lp]; change ∫ A, Z A ^ 2 ∂P - (∫ A, Z A ∂P) ^ 2 = _
  rw [integral_congr_ae hsq_ae, integral_add ht1 ht2,
    integral_pair_mul_finsetSum_of_iIndepFun (iIndepFun_row_entries_bernoulli t) mE hij
      (D \ {i}) (by simp) (by simp [hj])
      (f := fun p : ℝ × ℝ ↦ p.1 * (1 - p.2)) (g := fun x : ℝ ↦ (1 + x) ^ 2)
      (measurable_fst.mul (measurable_const.sub measurable_snd))
      ((measurable_const.add measurable_id).pow_const 2),
    integral_pair_mul_finsetSum_of_iIndepFun (iIndepFun_row_entries_bernoulli t) mE hij
      (D \ {i}) (by simp) (by simp [hj])
      (f := fun p : ℝ × ℝ ↦ (1 - p.1) * p.2) (g := fun x : ℝ ↦ x ^ 2)
      ((measurable_const.sub measurable_fst).mul measurable_snd)
      (measurable_id.pow_const 2),
    integral_entry_mul_one_sub hij t, integral_one_sub_mul_entry hij t, h1R2,
    (sum_bernoulli_sub_mean_sq hD hi t).2, integral_rowDiff_noiseless hD hi hj t]; ring

/-- Exact single-row score-difference variance in the additive Gaussian noise model
(`main.tex:789`): `Var[z_t] = (k^2 + k) / 8 - 1 / 16 + σ^2 / 2`. -/
theorem variance_rowDiff_gaussian {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) {i j : Fin n} (hi : i ∈ D) (hj : j ∉ D) (σ : ℝ) (t : Fin m) :
    Var[fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦
        p.1 t i * gaussianObs p.1 p.2 D t - p.1 t j * gaussianObs p.1 p.2 D t;
      (bernoulliMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)] =
      ((k : ℝ) ^ 2 + k) / 8 - 1 / 16 + σ ^ 2 / 2 := by
  let μ := bernoulliMatrixMeasure m n; let ν := gaussianNoiseMeasure m σ; let P := μ.prod ν
  let Z₀ : BMat m n → ℝ := fun A ↦ A t i * noiselessObs A D t - A t j * noiselessObs A D t
  let D_A : BMat m n → ℝ := fun A ↦ A t i - A t j
  let Z : GProd m n → ℝ :=
    fun p ↦ p.1 t i * gaussianObs p.1 p.2 D t - p.1 t j * gaussianObs p.1 p.2 D t
  have hobs : MemLp (fun A : BMat m n ↦ noiselessObs A D t) 4 μ := by
    simp_rw [noiselessObs_apply]; exact memLp_finsetSum D fun s _ ↦ memLp_entry_bernoulli t s 4
  have hZ₀_Lp : MemLp Z₀ 2 μ := (memLp_mul_fun (memLp_entry_bernoulli t i 4) hobs).sub
    (memLp_mul_fun (memLp_entry_bernoulli t j 4) hobs)
  have hDA_Lp : MemLp D_A 4 μ := (memLp_entry_bernoulli t i 4).sub (memLp_entry_bernoulli t j 4)
  have hNt_Lp : MemLp (fun N : Fin m → ℝ ↦ N t) 4 ν := memLp_eval_gaussian σ t 4
  have hZ_Lp : MemLp Z 2 P := by
    rw [show Z = fun p ↦ Z₀ p.1 + D_A p.1 * p.2 t by
      ext ⟨A, N⟩; simp only [Z, Z₀, D_A, gaussianObs_apply, noiselessObs_apply]; ring]
    exact (hZ₀_Lp.comp_measurePreserving measurePreserving_fst).add
      (memLp_mul_fun (hDA_Lp.comp_measurePreserving measurePreserving_fst)
        (hNt_Lp.comp_measurePreserving measurePreserving_snd))
  have ht1 : Integrable (fun p : GProd m n ↦ (Z₀ p.1 - 1 / 4) ^ 2) P :=
    (measurePreserving_fst (ν := ν)).integrable_comp_of_integrable
      (hZ₀_Lp.sub (memLp_const (1 / 4))).integrable_sq
  have ht2 : Integrable (fun p : GProd m n ↦ 2 * ((Z₀ p.1 - 1 / 4) * D_A p.1) * p.2 t) P :=
    (((hZ₀_Lp.sub (memLp_const (1 / 4))).integrable_mul
      (hDA_Lp.mono_exponent (by norm_num) : MemLp D_A 2 μ)).const_mul 2).mul_prod
      (hNt_Lp.integrable (by norm_num))
  have ht3 : Integrable (fun p : GProd m n ↦ D_A p.1 ^ 2 * p.2 t ^ 2) P :=
    ((hDA_Lp.mono_exponent (by norm_num) : MemLp D_A 2 μ).integrable_sq).mul_prod
      ((hNt_Lp.mono_exponent (by norm_num) :
        MemLp (fun N : Fin m → ℝ ↦ N t) 2 ν).integrable_sq)
  have hN1 : ∫ N : Fin m → ℝ, N t ∂ν = 0 := integral_eval_gaussian σ t
  have hN2 : ∫ N : Fin m → ℝ, N t ^ 2 ∂ν = σ ^ 2 := by
    have hv : Var[fun N : Fin m → ℝ ↦ N t; ν] = σ ^ 2 := by
      rw [(hasLaw_eval_gaussianNoiseMeasure (m := m) σ t).variance_eq, variance_id_gaussianReal,
        Real.coe_toNNReal _ (sq_nonneg σ)]
    rw [← hv, variance_of_integral_eq_zero (measurable_pi_apply t).aemeasurable hN1]
  have hDA2 : ∫ A, D_A A ^ 2 ∂μ = 1 / 2 := by
    have hij : i ≠ j := fun heq ↦ hj (heq ▸ hi)
    have h_ae : (fun A ↦ D_A A ^ 2) =ᵐ[μ] fun A ↦ (A t i - 2 * (A t i * A t j)) + A t j := by
      filter_upwards [ae_isBinaryMatrix_bernoulli] with A hA; rw [isBinaryMatrix_iff] at hA
      dsimp [D_A]
      rcases hA t i with h0 | h0 <;> rcases hA t j with k0 | k0 <;> rw [h0, k0] <;> ring
    have hi_int : Integrable (fun A : BMat m n ↦ A t i) μ :=
      (memLp_entry_bernoulli (m := m) (n := n) t i 2).integrable one_le_two
    have hj_int : Integrable (fun A : BMat m n ↦ A t j) μ :=
      (memLp_entry_bernoulli (m := m) (n := n) t j 2).integrable one_le_two
    have hij_int : Integrable (fun A : BMat m n ↦ 2 * (A t i * A t j)) μ :=
      ((memLp_entry_bernoulli t i 2).integrable_mul (memLp_entry_bernoulli t j 2)).const_mul 2
    rw [integral_congr_ae h_ae,
      integral_add (f := fun A : BMat m n ↦ A t i - 2 * (A t i * A t j))
        (hi_int.sub hij_int) hj_int,
      integral_sub (f := fun A : BMat m n ↦ A t i) (g := fun A : BMat m n ↦ 2 * (A t i * A t j))
        hi_int hij_int,
      integral_const_mul,
      ((iIndepFun_row_entries_bernoulli (m := m) (n := n) t).indepFun hij)
        |>.integral_fun_mul_eq_mul_integral Matrix.measurable_apply.aestronglyMeasurable
        Matrix.measurable_apply.aestronglyMeasurable]
    dsimp only [μ]; simp_rw [integral_entry_bernoulli]; norm_num
  have ht12 : Integrable (fun p : GProd m n ↦
      (Z₀ p.1 - 1 / 4) ^ 2 + 2 * ((Z₀ p.1 - 1 / 4) * D_A p.1) * p.2 t) P := ht1.add ht2
  rw [variance_eq_integral hZ_Lp.aemeasurable, integral_rowDiff_gaussian hD hi hj σ t,
    show (fun p : GProd m n ↦ (Z p - 1 / 4) ^ 2) = fun p ↦
      ((Z₀ p.1 - 1 / 4) ^ 2 + 2 * ((Z₀ p.1 - 1 / 4) * D_A p.1) * p.2 t) +
        D_A p.1 ^ 2 * p.2 t ^ 2 by
      ext ⟨A, N⟩; simp only [Z, Z₀, D_A, gaussianObs_apply, noiselessObs_apply]; ring,
    integral_add ht12 ht3, integral_add ht1 ht2,
    integral_fun_fst (fun A ↦ (Z₀ A - 1 / 4) ^ 2), probReal_univ, one_smul,
    integral_prod_mul (fun A ↦ 2 * ((Z₀ A - 1 / 4) * D_A A)) (fun N : Fin m → ℝ ↦ N t),
    hN1, mul_zero, add_zero,
    ← integral_rowDiff_noiseless hD hi hj t, ← variance_eq_integral hZ₀_Lp.aemeasurable,
    variance_rowDiff_noiseless hD hi hj t,
    integral_prod_mul (fun A ↦ D_A A ^ 2) (fun N : Fin m → ℝ ↦ N t ^ 2), hDA2, hN2]; ring

/-- Exact single-row score-difference variance in the Z-channel model (`main.tex:1022`):
`Var[δ_t] = k * (1 - p) / 4 + k * (k - 1) * (1 - p)^2 / 8 - (1 - p)^2 / 16`. -/
theorem variance_rowDiff_zChannel {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) {i j : Fin n} (hi : i ∈ D) (hj : j ∉ D) (p : unitInterval)
    (t : Fin m) :
    Var[fun q : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ↦
        q.1 t i * zChannelObs q.1 q.2 D t - q.1 t j * zChannelObs q.1 q.2 D t;
      (bernoulliMatrixMeasure m n).prod (zChannelNoiseMeasure m n p)] =
      (k : ℝ) * (1 - (p : ℝ)) / 4 +
        (k : ℝ) * ((k : ℝ) - 1) * (1 - (p : ℝ)) ^ 2 / 8 - (1 - (p : ℝ)) ^ 2 / 16 := by
  let P := (bernoulliMatrixMeasure m n).prod (zChannelNoiseMeasure m n p)
  let qR : ℝ := 1 - (p : ℝ); have hij : i ≠ j := fun heq ↦ hj (heq ▸ hi)
  let δ : ZProd m n → ℝ :=
    fun q ↦ q.1 t i * zChannelObs q.1 q.2 D t - q.1 t j * zChannelObs q.1 q.2 D t
  let R : ZProd m n → ℝ := fun q ↦ ∑ s ∈ D \ {i}, q.1 t s * q.2 t s
  have hE1 := fun s r ↦ (memLp_entry_bernoulli (m := m) (n := n) t s r).comp_measurePreserving
    (measurePreserving_fst (ν := zChannelNoiseMeasure m n p))
  have hE2 := fun s r ↦ (memLp_entry_zChannel (m := m) (n := n) p t s r).comp_measurePreserving
    (measurePreserving_snd (μ := bernoulliMatrixMeasure m n))
  obtain ⟨hR_Lp4, hR_mean, hR2, _⟩ := zChannel_row_moments hD hi p t
  have hR_Lp2 : MemLp R 2 P := hR_Lp4.mono_exponent (by norm_num)
  have hδ_Lp2 : MemLp δ 2 P := by
    have hobs : MemLp (fun q : ZProd m n ↦ zChannelObs q.1 q.2 D t) 4 P := by
      simp_rw [zChannelObs_apply]
      exact memLp_finsetSum D fun s _ ↦ memLp_zChannel_entry_prod p t s 4
    exact (memLp_mul_fun (hE1 i 4) hobs).sub (memLp_mul_fun (hE1 j 4) hobs)
  obtain ⟨hind1, hind2⟩ := zChannel_row_sum_indepFun p D i hj t
  have hsq_ae : (fun q ↦ δ q ^ 2) =ᵐ[P] fun q ↦
      q.1 t i * (1 - q.1 t j) * (q.2 t i + R q) ^ 2 + (1 - q.1 t i) * q.1 t j * R q ^ 2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_isBinaryMatrix_bernoulli] with q hA
    rw [isBinaryMatrix_iff] at hA
    have hδ_eq : δ q = q.1 t i * (q.1 t i * q.2 t i + R q) -
        q.1 t j * (q.1 t i * q.2 t i + R q) := by
      dsimp only [δ, R]
      rw [zChannelObs_apply, ← Finset.add_sum_erase D (fun s ↦ q.1 t s * q.2 t s) hi,
        Finset.erase_eq]
    rw [hδ_eq]
    rcases hA t i with h0 | h0 <;> rcases hA t j with k0 | k0 <;> rw [h0, k0] <;> ring
  have hw_mean : ∫ q : ZProd m n, q.2 t i ∂P = qR := by
    rw [integral_fun_snd (fun Z : BMat m n ↦ Z t i), probReal_univ, one_smul,
      integral_entry_zChannel]
  have hw2_mean : ∫ q : ZProd m n, q.2 t i ^ 2 ∂P = qR := by
    have haeZ : ∀ᵐ q ∂P, q.2 t i ^ 2 = q.2 t i := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_isBinaryMatrix_zChannel p)]
        with q hZ
      rw [isBinaryMatrix_iff] at hZ; rcases hZ t i with h0 | h0 <;> rw [h0] <;> norm_num
    rw [integral_congr_ae haeZ, hw_mean]
  have hwR_sq : ∫ q, (q.2 t i + R q) ^ 2 ∂P =
      ((k : ℝ) + 1) * qR / 2 + ((k : ℝ) - 1) * ((k : ℝ) + 2) * qR ^ 2 / 4 := by
    have h1 : Integrable (fun q : ZProd m n ↦ q.2 t i ^ 2) P := (hE2 i 2).integrable_sq
    have h2 : Integrable (fun q : ZProd m n ↦ 2 * (q.2 t i * R q)) P :=
      ((hE2 i 2).integrable_mul hR_Lp2).const_mul 2
    have h12 : Integrable (fun q : ZProd m n ↦ q.2 t i ^ 2 + 2 * (q.2 t i * R q)) P := h1.add h2
    rw [show (fun q : ZProd m n ↦ (q.2 t i + R q) ^ 2) =
        fun q ↦ (q.2 t i ^ 2 + 2 * (q.2 t i * R q)) + R q ^ 2 by ext q; ring,
      integral_add h12 hR_Lp2.integrable_sq, integral_add h1 h2,
      integral_const_mul, hind1, hw2_mean, hw_mean, hR_mean, hR2]; ring
  have ht1 : Integrable (fun q : ZProd m n ↦ q.1 t i * (1 - q.1 t j) * (q.2 t i + R q) ^ 2) P :=
    (memLp_mul_fun (hE1 i 4) ((memLp_const 1).sub (hE1 j 4))).integrable_mul
      (memLp_sq_fun ((hE2 i 4).add hR_Lp4))
  have ht2 : Integrable (fun q : ZProd m n ↦ (1 - q.1 t i) * q.1 t j * R q ^ 2) P :=
    (memLp_mul_fun ((memLp_const 1).sub (hE1 i 4)) (hE1 j 4)).integrable_mul
      (memLp_sq_fun hR_Lp4)
  rw [variance_eq_sub hδ_Lp2]; change ∫ q, δ q ^ 2 ∂P - (∫ q, δ q ∂P) ^ 2 = _
  rw [integral_congr_ae hsq_ae, integral_add ht1 ht2,
    hind2 (f := fun a : ℝ × ℝ ↦ a.1 * (1 - a.2)) (g := fun b : ℝ × ℝ ↦ (b.1 + b.2) ^ 2)
      (measurable_fst.mul (measurable_const.sub measurable_snd))
      ((measurable_fst.add measurable_snd).pow_const 2),
    hind2 (f := fun a : ℝ × ℝ ↦ (1 - a.1) * a.2) (g := fun b : ℝ × ℝ ↦ b.2 ^ 2)
      ((measurable_const.sub measurable_fst).mul measurable_snd) (measurable_snd.pow_const 2),
    integral_fun_fst (fun A : BMat m n ↦ A t i * (1 - A t j)),
    integral_fun_fst (fun A : BMat m n ↦ (1 - A t i) * A t j), probReal_univ, one_smul,
    integral_entry_mul_one_sub hij t, integral_one_sub_mul_entry hij t, hwR_sq, hR2,
    integral_rowDiff_zChannel hD hi hj p t]; dsimp [qR]; ring

/-- Lower bound on the single-row score-difference variance in the Z-channel model:
`(1 - p)^2 * ((k^2 + k) / 8 - 1 / 16) ≤ Var[δ_t]`. -/
theorem le_variance_rowDiff_zChannel {m n k : ℕ} {D : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) {i j : Fin n} (hi : i ∈ D) (hj : j ∉ D) (p : unitInterval)
    (t : Fin m) :
    (1 - (p : ℝ)) ^ 2 * (((k : ℝ) ^ 2 + k) / 8 - 1 / 16) ≤
      Var[fun q : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ↦
          q.1 t i * zChannelObs q.1 q.2 D t - q.1 t j * zChannelObs q.1 q.2 D t;
        (bernoulliMatrixMeasure m n).prod (zChannelNoiseMeasure m n p)] := by
  rw [variance_rowDiff_zChannel hD hi hj p t]
  have hp0 := p.2.1; have hp1 := sub_nonneg.mpr p.2.2
  linarith only [show 0 ≤ (k : ℝ) * (p : ℝ) * (1 - (p : ℝ)) / 4 by positivity]

end RowDecompositionAndMoments

end Papers.arxiv_2601_11797
