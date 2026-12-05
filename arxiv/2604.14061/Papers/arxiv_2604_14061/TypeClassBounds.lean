module

public import Papers.arxiv_2604_14061.MethodOfTypes

import PaperLib.Probability.LargeDeviations.Sanov

/-!
# Type Class Cardinality Bounds and Polynomial Bound on Empirical Types

This module formalizes Lemma 1 (`\label{lem_t2}`) and the polynomial bound on the number of
$N$-integer empirical types in Jingbo Liu, *Two-Sided Bounds for Entropic Optimal Transport via a
Rate-Distortion Integral* (`arXiv:2604.14061v1`, `CC0 1.0`).

## Main declarations

* `Papers.«arxiv-2604.14061».card_seqTypeClass_le_exp`
* `Papers.«arxiv-2604.14061».inv_pow_mul_exp_le_card_seqTypeClass`
* `Papers.«arxiv-2604.14061».card_seqTypeClass_bounds`
* `Papers.«arxiv-2604.14061».card_condSeqTypeClass_div_card_seqTypeClass_bounds`
* `Papers.«arxiv-2604.14061».empTypesFinset`
* `Papers.«arxiv-2604.14061».card_empTypesFinset_le_pow`

## Source correspondence

* `ISIT2026.tex`:
  - Lemma 1 (`\label{lem_t2}`, lines 224–244):
    `card_condSeqTypeClass_div_card_seqTypeClass_bounds`.
  - Polynomial bound on the number of types (lines 438 and 584):
    `empTypesFinset`, `card_empTypesFinset_le_pow`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_14061

section TypeClassCardinalityBounds

variable {α 𝒳 𝒴 : Type*}

/-- The finite set of all empirical types `empWeight x` of length-`N` sequences `x : Fin N → α`. -/
def empTypesFinset [Fintype α] [DecidableEq α] (N : ℕ) : Finset (α → ℝ) := by
  classical
  exact (Finset.univ : Finset (Fin N → α)).image empWeight

/-- Definitional unfolding of `empTypesFinset`. -/
theorem empTypesFinset_def [Fintype α] [DecidableEq α] (N : ℕ) :
    empTypesFinset (α := α) N =
      (by classical exact (Finset.univ : Finset (Fin N → α)).image empWeight) := by
  rfl

/-- For `N > 0`, a distribution `p : α → ℝ` belongs to `empTypesFinset N` iff
`IsIntMultiplePMF N p`. -/
theorem mem_empTypesFinset_iff [Fintype α] [DecidableEq α] {N : ℕ} (hN : 0 < N) {p : α → ℝ} :
    p ∈ empTypesFinset N ↔ IsIntMultiplePMF N p := by
  classical
  rw [empTypesFinset_def, Finset.mem_image]
  refine ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ isIntMultiplePMF_empWeight hN x, fun hp ↦ ?_⟩
  obtain ⟨x, hx⟩ := (seqTypeClass_nonempty_iff hN).mpr hp
  exact ⟨x, Finset.mem_univ x, funext (mem_seqTypeClass_iff.mp hx)⟩

/-- **Polynomial bound on the number of empirical types**: for `N > 0`, the number of $N$-integer
distributions on `α` is at most `(N + 1) ^ Fintype.card α`. -/
theorem card_empTypesFinset_le_pow [Fintype α] [DecidableEq α] {N : ℕ} (hN : 0 < N) :
    (empTypesFinset (α := α) N).card ≤ (N + 1) ^ Fintype.card α := by
  classical
  let f : (p : empTypesFinset (α := α) N) → α → Fin (N + 1) := fun p a ↦
    let x := ((seqTypeClass_nonempty_iff hN).mpr ((mem_empTypesFinset_iff hN).mp p.2)).choose
    ⟨empCount x a, Nat.lt_succ_of_le (empCount_le x a)⟩
  have hinj : Function.Injective f := fun p₁ p₂ h12 ↦ Subtype.ext <| funext fun a ↦ by
    have hx₁ := mem_seqTypeClass_iff.mp
      ((seqTypeClass_nonempty_iff hN).mpr ((mem_empTypesFinset_iff hN).mp p₁.2)).choose_spec a
    have hx₂ := mem_seqTypeClass_iff.mp
      ((seqTypeClass_nonempty_iff hN).mpr ((mem_empTypesFinset_iff hN).mp p₂.2)).choose_spec a
    have hc : ((f p₁ a).1 : ℝ) = ((f p₂ a).1 : ℝ) := by rw [congrFun h12 a]
    rw [← hx₁, ← hx₂, empWeight_def, empWeight_def]
    exact congrArg (· / (N : ℝ)) hc
  have hcard := Fintype.card_le_of_injective f hinj
  simpa [Fintype.card_coe, Fintype.card_pi, Fintype.card_fin] using hcard

private lemma prod_apply_eq_prod_pow_empCount [Fintype α] [DecidableEq α] {N : ℕ}
    (f : α → ℝ) (z : Fin N → α) :
    ∏ i : Fin N, f (z i) = ∏ a : α, (f a) ^ (empCount z a) := by
  conv_lhs => rw [show (Finset.univ : Finset (Fin N)) =
    Finset.univ.biUnion fun a : α ↦ Finset.univ.filter fun i ↦ z i = a by ext i; simp]
  rw [Finset.prod_biUnion fun a₁ _ a₂ _ hne ↦ Finset.disjoint_left.mpr fun i h1 h2 ↦
    hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)]
  exact Finset.prod_congr rfl fun a _ ↦
    (Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]).trans
      (by simp [empCount_def])

private lemma card_le_exp_of_prod_eq [Fintype α] {N : ℕ} {S : Finset (Fin N → α)}
    (W : Fin N → α → ℝ) (hW0 : ∀ i a, 0 ≤ W i a) (hW1 : ∀ i, ∑ a : α, W i a = 1) {E : ℝ}
    (hprod : ∀ y ∈ S, ∏ i : Fin N, W i (y i) = Real.exp (-E)) :
    (S.card : ℝ) ≤ Real.exp E := by
  have hsum : (S.card : ℝ) * Real.exp (-E) ≤ 1 := by
    calc (S.card : ℝ) * Real.exp (-E) = ∑ y ∈ S, ∏ i : Fin N, W i (y i) := by
          rw [Finset.sum_congr rfl hprod, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y : Fin N → α, ∏ i : Fin N, W i (y i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ ↦
            Finset.prod_nonneg fun i _ ↦ hW0 i (y i)
      _ = ∏ i : Fin N, ∑ a : α, W i a := (Fintype.prod_sum W).symm
      _ = 1 := by simp [hW1]
  calc (S.card : ℝ) = (S.card : ℝ) * Real.exp (-E) * Real.exp E := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ 1 * Real.exp E := mul_le_mul_of_nonneg_right hsum (Real.exp_nonneg _)
    _ = Real.exp E := one_mul _

/-- Non-asymptotic single-type cardinality upper bound: for any $N$-integer distribution
`p : α → ℝ`, `((seqTypeClass N p).card : ℝ) ≤ Real.exp ((N : ℝ) * discreteEntropy p)`. -/
theorem card_seqTypeClass_le_exp [Fintype α] [DecidableEq α] {N : ℕ} {p : α → ℝ}
    (hp : IsIntMultiplePMF N p) :
    ((seqTypeClass N p).card : ℝ) ≤ Real.exp ((N : ℝ) * discreteEntropy p) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
  refine card_le_exp_of_prod_eq (fun _ ↦ p) (fun _ ↦ hp.isWeightVec.nonneg)
    (fun _ ↦ hp.isWeightVec.sum_eq_one) fun x hx ↦ ?_
  rw [mem_seqTypeClass_iff] at hx
  rw [prod_apply_eq_prod_pow_empCount, ← neg_mul, discreteEntropy_def, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  by_cases hc : empCount x a = 0
  · have hp0 : p a = 0 := by rw [← hx a, empWeight_def, hc]; simp
    simp [hc, hp0]
  · have hpa_pos : 0 < p a := by
      rw [← hx a, empWeight_def]
      exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)) (Nat.cast_pos.mpr hp.pos)
    have hcount : (empCount x a : ℝ) = (N : ℝ) * p a := by
      rw [← hx a, empWeight_def, mul_div_cancel₀ _ hN_ne]
    rw [← Real.exp_log (pow_pos hpa_pos (empCount x a)), Real.log_pow, hcount, Real.negMulLog]
    congr 1; ring

/-- Non-asymptotic single-type cardinality lower bound: for any $N$-integer distribution
`p : α → ℝ`, `((N + 1 : ℝ)) ^ (- (Fintype.card α : ℝ)) * Real.exp ((N : ℝ) * discreteEntropy p) ≤
((seqTypeClass N p).card : ℝ)`. -/
theorem inv_pow_mul_exp_le_card_seqTypeClass [Fintype α] [DecidableEq α] {N : ℕ} {p : α → ℝ}
    (hp : IsIntMultiplePMF N p) :
    ((N + 1 : ℝ)) ^ (-(Fintype.card α : ℝ)) * Real.exp ((N : ℝ) * discreteEntropy p) ≤
      ((seqTypeClass N p).card : ℝ) := by
  have _ : Nonempty α := hp.isWeightVec.nonempty
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.pos.ne'
  obtain ⟨x₀, hx₀⟩ := (seqTypeClass_nonempty_iff hp.pos).mpr hp
  let ν : ProbabilityMeasure α := TauCeti.Probability.empiricalMeasureOfFintype x₀
  have hemp_sing (x : Fin (n + 1) → α) (a : α) :
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) {a} =
        ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (empCount x a : ℝ≥0∞) := by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_apply (measurableSet_singleton a),
      Fintype.card_fin]
    congr 1; rw [empCount_def, Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : x i = a <;> simp [h]
  have hemp_real (x : Fin (n + 1) → α) (a : α) :
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α).real {a} = empWeight x a := by
    rw [measureReal_def, hemp_sing, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, empWeight_def, div_eq_inv_mul]
  have hH : TauCeti.Probability.finiteShannonEntropy ν = discreteEntropy p := by
    rw [TauCeti.Probability.finiteShannonEntropy_def, discreteEntropy_def]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hemp_real x₀ a, (mem_seqTypeClass_iff.mp hx₀) a]
  have htc : (seqTypeClass (n + 1) p : Set (Fin (n + 1) → α)) =
      TauCeti.Probability.typeClass n ν := by
    ext x; simp only [Finset.mem_coe, mem_seqTypeClass_iff, TauCeti.Probability.mem_typeClass_iff]
    refine ⟨fun hx ↦ ProbabilityMeasure.toMeasure_injective <| Measure.ext_of_singleton fun a ↦ ?_,
      fun hx a ↦ ?_⟩
    · have h1 := (hx a).trans ((mem_seqTypeClass_iff.mp hx₀) a).symm
      rw [empWeight_def, empWeight_def, div_left_inj₀ (by positivity)] at h1
      rw [hemp_sing, hemp_sing, Nat.cast_injective h1]
    · have h1 : (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α).real {a} =
          (ν : Measure α).real {a} := by rw [hx]
      rwa [hemp_real, hemp_real, (mem_seqTypeClass_iff.mp hx₀) a] at h1
  have hpi_tc : Measure.pi (fun _ : Fin (n + 1) ↦ (ν : Measure α))
      (TauCeti.Probability.typeClass n ν) = ENNReal.ofReal (((seqTypeClass (n + 1) p).card : ℝ) *
        Real.exp (-((n + 1 : ℕ) : ℝ) * discreteEntropy p)) := by
    rw [← htc, ← sum_measure_singleton]
    have hterm : ∀ x ∈ seqTypeClass (n + 1) p,
        Measure.pi (fun _ : Fin (n + 1) ↦ (ν : Measure α)) {x} =
          ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) : ℝ) * discreteEntropy p)) := fun x hx ↦ by
      have hx_eq : TauCeti.Probability.empiricalMeasureOfFintype x = ν := by
        rw [← TauCeti.Probability.mem_typeClass_iff, ← htc]; exact hx
      have hsing := (TauCeti.Probability.pi_singleton_eq_exp_neg_mul_entropy_add_sanovRate ν
        (x := x) (by rw [hx_eq])).2
      rw [hx_eq, TauCeti.Probability.sanovRate_self, hH, EReal.coe_ennreal_zero, add_zero,
        show (-((n + 1 : ℝ) : EReal) * (discreteEntropy p : EReal)) =
          ((-((n + 1 : ℕ) : ℝ) * discreteEntropy p : ℝ) : EReal) by push_cast; rfl,
        EReal.exp_coe] at hsing; exact hsing
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hlow := TauCeti.Probability.inv_pow_mul_exp_neg_mul_sanovRate_le_pi_typeClass ν
    (ν := ν) ⟨x₀, rfl⟩
  rw [TauCeti.Probability.sanovRate_self, EReal.coe_ennreal_zero, mul_zero, EReal.exp_zero,
    mul_one, hpi_tc] at hlow
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlow
  rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)),
    ENNReal.toReal_inv, ENNReal.toReal_pow,
    show (n + 2 : ℝ≥0∞).toReal = ((n + 1 : ℕ) + 1 : ℝ) by
      rw [show (n + 2 : ℝ≥0∞) = ((n + 2 : ℕ) : ℝ≥0∞) by push_cast; rfl, ENNReal.toReal_natCast]
      push_cast; ring, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)] at htr
  refine (mul_le_mul_of_nonneg_right htr (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

/-- Two-sided single-type cardinality bounds for any $N$-integer distribution `p : α → ℝ`. -/
theorem card_seqTypeClass_bounds [Fintype α] [DecidableEq α] {N : ℕ} {p : α → ℝ}
    (hp : IsIntMultiplePMF N p) :
    ((N + 1 : ℝ)) ^ (-(Fintype.card α : ℝ)) * Real.exp ((N : ℝ) * discreteEntropy p) ≤
        ((seqTypeClass N p).card : ℝ) ∧
      ((seqTypeClass N p).card : ℝ) ≤ Real.exp ((N : ℝ) * discreteEntropy p) :=
  ⟨inv_pow_mul_exp_le_card_seqTypeClass hp, card_seqTypeClass_le_exp hp⟩

private lemma card_condSeqTypeClass_eq_of_mem_seqTypeClass [Fintype 𝒳] [Fintype 𝒴]
    [DecidableEq 𝒳] [DecidableEq 𝒴] {N : ℕ} (P : 𝒳 × 𝒴 → ℝ) (hN : 0 < N)
    {x₁ x₂ : Fin N → 𝒳} (hx₁ : x₁ ∈ seqTypeClass N (marginalFst P))
    (hx₂ : x₂ ∈ seqTypeClass N (marginalFst P)) :
    (condSeqTypeClass N P x₁).card = (condSeqTypeClass N P x₂).card := by
  have hcount : ∀ a : 𝒳, empCount x₁ a = empCount x₂ a := fun a ↦ by
    have h1 := ((mem_seqTypeClass_iff.mp hx₁) a).trans ((mem_seqTypeClass_iff.mp hx₂) a).symm
    rw [empWeight_def, empWeight_def, div_left_inj₀ (Nat.cast_ne_zero.mpr hN.ne')] at h1
    exact Nat.cast_injective h1
  let fibEquiv (z : Fin N → 𝒳) : Fin N ≃ Σ a : 𝒳, {i : Fin N // z i = a} :=
    ⟨fun i ↦ ⟨z i, i, rfl⟩, fun ⟨_, i, _⟩ ↦ i, fun _ ↦ rfl, fun ⟨_, _, h⟩ ↦ by subst h; rfl⟩
  let e (a : 𝒳) : {i : Fin N // x₁ i = a} ≃ {i : Fin N // x₂ i = a} := Fintype.equivOfCardEq (by
    rw [Fintype.card_of_subtype (Finset.univ.filter fun i ↦ x₁ i = a) (by simp),
      Fintype.card_of_subtype (Finset.univ.filter fun i ↦ x₂ i = a) (by simp),
      ← empCount_def, ← empCount_def]
    exact hcount a)
  let σ : Fin N ≃ Fin N :=
    (fibEquiv x₁).trans ((Equiv.sigmaCongrRight e).trans (fibEquiv x₂).symm)
  have hσ : ∀ i : Fin N, x₂ (σ i) = x₁ i := fun i ↦ (e (x₁ i) ⟨i, rfl⟩).2
  have hemp_comp (y : Fin N → 𝒴) (ab : 𝒳 × 𝒴) :
      empCount (fun i ↦ (x₁ i, y (σ i))) ab = empCount (fun j ↦ (x₂ j, y j)) ab := by
    simp only [empCount_def, Finset.card_filter]
    rw [← σ.sum_comp (fun j : Fin N ↦ if (x₂ j, y j) = ab then 1 else 0)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [hσ i]
  refine Finset.card_bij (fun y _ ↦ y ∘ σ.symm)
    (fun y hy ↦ mem_condSeqTypeClass_iff.mpr fun ab ↦ by
      have hcomp : empCount (fun j ↦ (x₂ j, y (σ.symm j))) ab =
          empCount (fun i ↦ (x₁ i, y i)) ab := by simpa using (hemp_comp (y ∘ σ.symm) ab).symm
      rw [empWeight_def, Function.comp_def, hcomp, ← empWeight_def,
        (mem_condSeqTypeClass_iff.mp hy) ab])
    (fun y₁ _ y₂ _ h12 ↦ funext fun i ↦ by simpa using congrFun h12 (σ i))
    (fun y hy ↦ ⟨y ∘ σ, mem_condSeqTypeClass_iff.mpr fun ab ↦ by
      rw [empWeight_def, Function.comp_def, hemp_comp y ab, ← empWeight_def,
        (mem_condSeqTypeClass_iff.mp hy) ab], by funext j; simp⟩)

private lemma card_seqTypeClass_prod_eq_mul [Fintype 𝒳] [Fintype 𝒴]
    [DecidableEq 𝒳] [DecidableEq 𝒴] {N : ℕ} (P : 𝒳 × 𝒴 → ℝ) (hN : 0 < N)
    {x : Fin N → 𝒳} (hx : x ∈ seqTypeClass N (marginalFst P)) :
    (seqTypeClass N P).card =
      (seqTypeClass N (marginalFst P)).card * (condSeqTypeClass N P x).card := by
  have hbij : (seqTypeClass N P).card =
      ((seqTypeClass N (marginalFst P)).sigma (condSeqTypeClass N P)).card :=
    Finset.card_bij (fun z _ ↦ ⟨fun i ↦ (z i).1, fun i ↦ (z i).2⟩)
      (fun z hz ↦ by
        rw [mem_seqTypeClass_iff] at hz
        rw [Finset.mem_sigma, mem_seqTypeClass_iff, mem_condSeqTypeClass_iff]
        exact ⟨fun a ↦ by
          rw [← marginalFst_empWeight (fun i ↦ (z i).1) (fun i ↦ (z i).2) a]; simp [hz],
          fun ab ↦ by simpa using hz ab⟩)
      (fun z₁ _ z₂ _ h12 ↦ by
        rw [Sigma.mk.inj_iff] at h12
        exact funext fun i ↦ Prod.ext (congrFun h12.1 i) (congrFun (eq_of_heq h12.2) i))
      (fun ⟨x', y'⟩ hxy ↦ by
        rw [Finset.mem_sigma, mem_condSeqTypeClass_iff] at hxy
        exact ⟨fun i ↦ (x' i, y' i), mem_seqTypeClass_iff.mpr hxy.2, rfl⟩)
  rw [hbij, Finset.card_sigma,
    Finset.sum_congr rfl fun x' hx' ↦ card_condSeqTypeClass_eq_of_mem_seqTypeClass P hN hx' hx,
    Finset.sum_const, smul_eq_mul]

private lemma card_condSeqTypeClass_le_exp [Fintype 𝒳] [Fintype 𝒴]
    [DecidableEq 𝒳] [DecidableEq 𝒴] {N : ℕ} {P : 𝒳 × 𝒴 → ℝ}
    (hP : IsIntMultiplePMF N P) {x : Fin N → 𝒳} (hx : x ∈ seqTypeClass N (marginalFst P)) :
    ((condSeqTypeClass N P x).card : ℝ) ≤
      Real.exp ((N : ℝ) * (discreteEntropy P - discreteEntropy (marginalFst P))) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.pos.ne'
  let W (a : 𝒳) (b : 𝒴) : ℝ := if marginalFst P a = 0 then 0 else P (a, b) / marginalFst P a
  have hW0 (i : Fin N) (b : 𝒴) : 0 ≤ W (x i) b := by
    dsimp only [W]; split_ifs
    · exact le_rfl
    · exact div_nonneg (hP.isWeightVec.nonneg (x i, b))
        ((IsWeightVec.marginalFst hP.isWeightVec).nonneg (x i))
  have hW1 (i : Fin N) : ∑ b : 𝒴, W (x i) b = 1 := by
    have hcount_pos : 0 < empCount x (x i) := by
      rw [empCount_def]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    have hX_pos : 0 < marginalFst P (x i) := by
      rw [← (mem_seqTypeClass_iff.mp hx) (x i), empWeight_def]
      exact div_pos (Nat.cast_pos.mpr hcount_pos) (Nat.cast_pos.mpr hP.pos)
    simp only [W, hX_pos.ne', ↓reduceIte, ← Finset.sum_div, ← marginalFst_apply]
    exact div_self hX_pos.ne'
  refine card_le_exp_of_prod_eq (fun i ↦ W (x i)) hW0 hW1 fun y hy ↦ ?_
  rw [mem_condSeqTypeClass_iff] at hy
  have hbi := prod_apply_eq_prod_pow_empCount (fun ab : 𝒳 × 𝒴 ↦ W ab.1 ab.2) (fun i ↦ (x i, y i))
  have hsum_ent : -((N : ℝ) * (discreteEntropy P - discreteEntropy (marginalFst P))) =
      ∑ ab : 𝒳 × 𝒴, (N : ℝ) * (-Real.negMulLog (P ab) - P ab * Real.log (marginalFst P ab.1)) := by
    have hX : discreteEntropy (marginalFst P) =
        ∑ ab : 𝒳 × 𝒴, -P ab * Real.log (marginalFst P ab.1) := by
      rw [Fintype.sum_prod_type, discreteEntropy_def]
      exact Finset.sum_congr rfl fun a _ ↦ by
        simp [neg_mul, ← Finset.sum_mul, ← marginalFst_apply, Real.negMulLog]
    rw [hX, discreteEntropy_def P, ← Finset.sum_sub_distrib, ← neg_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ab _ ↦ by ring
  rw [hbi, hsum_ent, Real.exp_sum]
  refine Finset.prod_congr rfl fun ⟨a, b⟩ _ ↦ ?_
  by_cases hc : empCount (fun i ↦ (x i, y i)) (a, b) = 0
  · have hP0 : P (a, b) = 0 := by rw [← hy (a, b), empWeight_def, hc]; simp
    simp [hc, hP0]
  · have hP_pos : 0 < P (a, b) := by
      rw [← hy (a, b), empWeight_def]
      exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)) (Nat.cast_pos.mpr hP.pos)
    have hX_pos : 0 < marginalFst P a := by
      rw [marginalFst_apply]
      exact hP_pos.trans_le (Finset.single_le_sum (fun b' _ ↦ hP.isWeightVec.nonneg (a, b'))
        (Finset.mem_univ b))
    have hW_pos : 0 < W a b := by simp only [W, hX_pos.ne', ↓reduceIte]; exact div_pos hP_pos hX_pos
    have hcount : (empCount (fun i ↦ (x i, y i)) (a, b) : ℝ) = (N : ℝ) * P (a, b) := by
      rw [← hy (a, b), empWeight_def, mul_div_cancel₀ _ hN_ne]
    rw [← Real.exp_log (pow_pos hW_pos _), Real.log_pow, hcount]
    simp only [W, hX_pos.ne', ↓reduceIte, Real.negMulLog]
    rw [Real.log_div hP_pos.ne' hX_pos.ne']; congr 1; ring

/-- **Lemma 1 (`\label{lem_t2}`): Conditional type class cardinality ratio bounds**: for any
$N$-integer joint distribution `P : 𝒳 × 𝒴 → ℝ` and any `x ∈ seqTypeClass N (marginalFst P)`,
`𝒞 = seqTypeClass N (marginalSnd P)` has positive cardinality and `𝒞(x) = condSeqTypeClass N P x`
satisfies $(N + 1)^{-|\mathcal{X}||\mathcal{Y}|} \exp(-N I(X; Y)) \le |\mathcal{C}(x)| /
|\mathcal{C}| \le (N + 1)^{|\mathcal{Y}|} \exp(-N I(X; Y))$. -/
theorem card_condSeqTypeClass_div_card_seqTypeClass_bounds [Fintype 𝒳] [Fintype 𝒴]
    [DecidableEq 𝒳] [DecidableEq 𝒴] {N : ℕ} {P : 𝒳 × 𝒴 → ℝ}
    (hP : IsIntMultiplePMF N P) {x : Fin N → 𝒳} (hx : x ∈ seqTypeClass N (marginalFst P)) :
    0 < (seqTypeClass N (marginalSnd P)).card ∧
      ((N + 1 : ℝ)) ^ (-((Fintype.card 𝒳 : ℝ) * (Fintype.card 𝒴 : ℝ))) *
          Real.exp (-(N : ℝ) * discreteMutualInfo P) ≤
        ((condSeqTypeClass N P x).card : ℝ) / ((seqTypeClass N (marginalSnd P)).card : ℝ) ∧
      ((condSeqTypeClass N P x).card : ℝ) / ((seqTypeClass N (marginalSnd P)).card : ℝ) ≤
        ((N + 1 : ℝ)) ^ (Fintype.card 𝒴 : ℝ) * Real.exp (-(N : ℝ) * discreteMutualInfo P) := by
  have hY_pos : 0 < (seqTypeClass N (marginalSnd P)).card :=
    Finset.Nonempty.card_pos ((seqTypeClass_nonempty_iff hP.pos).mpr hP.marginalSnd)
  have hY_pos_real : (0 : ℝ) < ((seqTypeClass N (marginalSnd P)).card : ℝ) :=
    Nat.cast_pos.mpr hY_pos
  have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  refine ⟨hY_pos, ?_, ?_⟩
  · have h_prod := card_seqTypeClass_prod_eq_mul P hP.pos hx
    have hP_low := inv_pow_mul_exp_le_card_seqTypeClass hP
    rw [Fintype.card_prod, Nat.cast_mul] at hP_low
    have hX_up := card_seqTypeClass_le_exp hP.marginalFst
    have hY_up := card_seqTypeClass_le_exp hP.marginalSnd
    rw [le_div_iff₀ hY_pos_real]
    refine le_of_mul_le_mul_left ?_ (Real.exp_pos ((N : ℝ) * discreteEntropy (marginalFst P)))
    calc Real.exp ((N : ℝ) * discreteEntropy (marginalFst P)) *
          (((N + 1 : ℝ)) ^ (-((Fintype.card 𝒳 : ℝ) * (Fintype.card 𝒴 : ℝ))) *
            Real.exp (-(N : ℝ) * discreteMutualInfo P) *
            ((seqTypeClass N (marginalSnd P)).card : ℝ))
        ≤ Real.exp ((N : ℝ) * discreteEntropy (marginalFst P)) *
          (((N + 1 : ℝ)) ^ (-((Fintype.card 𝒳 : ℝ) * (Fintype.card 𝒴 : ℝ))) *
            Real.exp (-(N : ℝ) * discreteMutualInfo P) *
            Real.exp ((N : ℝ) * discreteEntropy (marginalSnd P))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY_up (by positivity))
            (Real.exp_nonneg _)
      _ = ((N + 1 : ℝ)) ^ (-((Fintype.card 𝒳 : ℝ) * (Fintype.card 𝒴 : ℝ))) *
            Real.exp ((N : ℝ) * discreteEntropy P) := by
          rw [mul_assoc ((N + 1 : ℝ) ^ _), mul_left_comm (Real.exp _), ← Real.exp_add,
            ← Real.exp_add, discreteMutualInfo_def]; congr 2; ring
      _ ≤ ((seqTypeClass N P).card : ℝ) := hP_low
      _ = ((seqTypeClass N (marginalFst P)).card : ℝ) * ((condSeqTypeClass N P x).card : ℝ) := by
          exact_mod_cast h_prod
      _ ≤ Real.exp ((N : ℝ) * discreteEntropy (marginalFst P)) *
            ((condSeqTypeClass N P x).card : ℝ) :=
          mul_le_mul_of_nonneg_right hX_up (Nat.cast_nonneg _)
  · have hcond_up := card_condSeqTypeClass_le_exp hP hx
    have hY_low := inv_pow_mul_exp_le_card_seqTypeClass hP.marginalSnd
    rw [div_le_iff₀ hY_pos_real]
    calc ((condSeqTypeClass N P x).card : ℝ)
        ≤ Real.exp ((N : ℝ) * (discreteEntropy P - discreteEntropy (marginalFst P))) := hcond_up
      _ = (((N + 1 : ℝ)) ^ (Fintype.card 𝒴 : ℝ) * Real.exp (-(N : ℝ) * discreteMutualInfo P)) *
            (((N + 1 : ℝ)) ^ (-(Fintype.card 𝒴 : ℝ)) *
              Real.exp ((N : ℝ) * discreteEntropy (marginalSnd P))) := by
          rw [mul_mul_mul_comm, ← Real.rpow_add hN1_pos, add_neg_cancel, Real.rpow_zero, one_mul,
            ← Real.exp_add, discreteMutualInfo_def]; congr 1; ring
      _ ≤ (((N + 1 : ℝ)) ^ (Fintype.card 𝒴 : ℝ) * Real.exp (-(N : ℝ) * discreteMutualInfo P)) *
            ((seqTypeClass N (marginalSnd P)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hY_low (by positivity)

end TypeClassCardinalityBounds

end Papers.arxiv_2604_14061

end
