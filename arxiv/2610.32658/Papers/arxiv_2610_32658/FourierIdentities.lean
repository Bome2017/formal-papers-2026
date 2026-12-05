module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Tesio, "How much do increasing
   events occur disjointly?", arXiv:2610.32658, https://arxiv.org/abs/2610.32658. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32658.SectionIdentities

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Fourier, Pivotality, and Diagonal Orthonormality Identities

This module develops the biased orthonormal systems `rademacherBias` on the Boolean cube and
`diagChar` on the product cube, their mutual independence and finite Bessel inequalities, the
pivotality and harmonic identities for increasing events, and the diagonal Fourier identity and
Bessel bound for the product-space defect event `defectEvent A B`. All results are proved under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.32658».integral_rademacherBias_eq_zero`,
  `Papers.«arxiv-2610.32658».integral_rademacherBias_mul_self`,
  `Papers.«arxiv-2610.32658».integral_rademacherBias_mul_ne`,
  `Papers.«arxiv-2610.32658».iIndepFun_rademacherBias`,
  `Papers.«arxiv-2610.32658».bessel_rademacherBias`,
  `Papers.«arxiv-2610.32658».bessel_rademacherBias_event`.
- `Papers.«arxiv-2610.32658».one_le_max_odds`,
  `Papers.«arxiv-2610.32658».abs_diagChar_le`,
  `Papers.«arxiv-2610.32658».integral_diagChar_eq_zero`,
  `Papers.«arxiv-2610.32658».integral_diagChar_mul_self`,
  `Papers.«arxiv-2610.32658».integral_diagChar_mul_ne`,
  `Papers.«arxiv-2610.32658».iIndepFun_diagChar`,
  `Papers.«arxiv-2610.32658».bessel_diagChar_centered_event`.
- `Papers.«arxiv-2610.32658».setIntegral_rademacherBias_eq_coordSection_sub`,
  `Papers.«arxiv-2610.32658».setIntegral_rademacherBias_isUpperSet`,
  `Papers.«arxiv-2610.32658».setIntegral_rademacherBias_sensitiveSet`,
  `Papers.«arxiv-2610.32658».setIntegral_rademacherBias_sensitiveSet_last`,
  `Papers.«arxiv-2610.32658».pq_mul_sum_sq_coordInf_le`,
  `Papers.«arxiv-2610.32658».pq_mul_totalInfProduct_le_sqrt_mul`.
- `Papers.«arxiv-2610.32658».setIntegral_defectEvent_diagChar`,
  `Papers.«arxiv-2610.32658».pq_mul_rhoL2Norm_le`,
  `Papers.«arxiv-2610.32658».pq_mul_rhoL2Norm_le_sqrt_mul`.

## Source correspondence

- `abkt.tex` (`arXiv:2610.32658`):
  `abkt.tex:711-758, 2140-2175, 2468-2501, 3072-3121` (`eq:pivotality-identity-2`,
  `eq:harmonic-identity`, Bessel influence bounds), and
  `abkt.tex:1348-1538` (`prop:diagonal-fourier`, `cor:diagonal-bessel`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_32658

open MeasureTheory ProbabilityTheory
open scoped unitInterval

section PrivateHelpers

private lemma measurableSet_boolFun {ι : Type*} [Finite ι] (A : Set (ι → Bool)) :
    MeasurableSet A := by rw [measurableSpace_pi_bool_eq_top]; trivial

private lemma measurableSet_prod_boolFun {ι : Type*} [Finite ι]
    (E : Set ((ι → Bool) × (ι → Bool))) : MeasurableSet E :=
  Set.Countable.measurableSet (Set.to_countable E)

private noncomputable def rademacherBool (p : ℝ) (b : Bool) : ℝ :=
  ((if b then (1 : ℝ) else 0) - p) / Real.sqrt (p * (1 - p))

private lemma rademacherBias_eq_comp {ι : Type*} (p : ℝ) (i : ι) (x : ι → Bool) :
    rademacherBias p i x = rademacherBool p (x i) := by
  rw [rademacherBias_def, rademacherBool]

private lemma measurable_rademacherBias {ι : Type*} (p : ℝ) (i : ι) :
    Measurable (rademacherBias p i) := by
  have heq : rademacherBias p i = rademacherBool p ∘ (fun x : ι → Bool ↦ x i) := by
    ext x; exact rademacherBias_eq_comp p i x
  rw [heq]; exact (measurable_of_countable _).comp (measurable_pi_apply i)

private lemma integrable_comp_eval_hom {ι : Type*} (p : unitInterval) (i : ι) (g : Bool → ℝ) :
    Integrable (fun x : ι → Bool ↦ g (x i)) (bernoulliHomMeasure ι p) := by
  refine Integrable.of_bound
    (((measurable_of_countable g).comp (measurable_pi_apply i)).aestronglyMeasurable)
    (max |g false| |g true|) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]; cases x i <;> [exact le_max_left _ _; exact le_max_right _ _]

private lemma integral_comp_eval_hom {ι : Type*} (p : unitInterval) (i : ι) (g : Bool → ℝ) :
    ∫ x, g (x i) ∂(bernoulliHomMeasure ι p) = (1 - (p : ℝ)) * g false + (p : ℝ) * g true := by
  let μ := bernoulliHomMeasure ι p
  let S : Set (ι → Bool) := {x | x i = true}
  have hS : MeasurableSet S := (measurableSet_singleton true).preimage (measurable_pi_apply i)
  have hSc : Sᶜ = {x : ι → Bool | x i = false} := by ext x; cases x i <;> simp [S]
  have hadd := integral_add_compl hS (integrable_comp_eval_hom p i g)
  have ht : ∫ x in S, g (x i) ∂μ = (p : ℝ) * g true := by
    have hc : ∫ x in S, g (x i) ∂μ = ∫ _ in S, g true ∂μ :=
      setIntegral_congr_fun hS fun x hx ↦ by simp [S] at hx; simp [hx]
    rw [hc, setIntegral_const, smul_eq_mul]; simp [μ, S, bernoulliHomMeasure_def]
  have hf : ∫ x in Sᶜ, g (x i) ∂μ = (1 - (p : ℝ)) * g false := by
    rw [hSc]
    have hc : ∫ x in {x : ι → Bool | x i = false}, g (x i) ∂μ =
        ∫ _ in {x : ι → Bool | x i = false}, g false ∂μ :=
      setIntegral_congr_fun (hSc ▸ hS.compl) fun x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx; simp [hx]
    rw [hc, setIntegral_const, smul_eq_mul]; simp [μ, bernoulliHomMeasure_def]
  rw [← hadd, ht, hf, add_comm]

private lemma integrable_sum {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) {g : α → Ω → ℝ} (hg : ∀ a ∈ s, Integrable (g a) μ) :
    Integrable (fun x ↦ ∑ a ∈ s, g a x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma integral_sum {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) {g : α → Ω → ℝ} (hg : ∀ a ∈ s, Integrable (g a) μ) :
    ∫ x, ∑ a ∈ s, g a x ∂μ = ∑ a ∈ s, ∫ x, g a x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_sum s fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)]

private lemma bessel_of_orthonormal {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (e : ι → Ω → ℝ) (f : Ω → ℝ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hfe : ∀ i, Integrable (fun x ↦ f x * e i x) μ)
    (hee : ∀ i j, Integrable (fun x ↦ e i x * e j x) μ)
    (hnorm : ∀ i, ∫ x, e i x * e i x ∂μ = 1)
    (horth : ∀ i j, i ≠ j → ∫ x, e i x * e j x ∂μ = 0) :
    ∑ i : ι, (∫ x, f x * e i x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  classical
  let c : ι → ℝ := fun i ↦ ∫ x, f x * e i x ∂μ
  have hsq_exp : ∀ x, (f x - ∑ i : ι, c i * e i x) ^ 2 =
      f x ^ 2 - 2 * ∑ i : ι, c i * (f x * e i x) +
        ∑ i : ι, ∑ j : ι, (c i * c j) * (e i x * e j x) := fun x ↦ by
    have h1 : (∑ i : ι, c i * e i x) ^ 2 =
        ∑ i : ι, ∑ j : ι, (c i * c j) * (e i x * e j x) := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : f x * ∑ i : ι, c i * e i x = ∑ i : ι, c i * (f x * e i x) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith [sub_sq (f x) (∑ i : ι, c i * e i x), h1, h2]
  have hint1 : Integrable (fun x ↦ 2 * ∑ i : ι, c i * (f x * e i x)) μ :=
    (integrable_sum Finset.univ fun i _ ↦ (hfe i).const_mul (c i)).const_mul 2
  have hint2 : Integrable (fun x ↦ ∑ i : ι, ∑ j : ι, (c i * c j) * (e i x * e j x)) μ :=
    integrable_sum Finset.univ fun i _ ↦
      integrable_sum Finset.univ fun j _ ↦ (hee i j).const_mul (c i * c j)
  have hnonneg : 0 ≤ ∫ x, (f x - ∑ i : ι, c i * e i x) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  simp_rw [hsq_exp] at hnonneg
  rw [integral_add (f := fun x ↦ f x ^ 2 - 2 * ∑ i, c i * (f x * e i x))
      (g := fun x ↦ ∑ i, ∑ j, (c i * c j) * (e i x * e j x)) (hf2.sub hint1) hint2,
    integral_sub (f := fun x ↦ f x ^ 2)
      (g := fun x ↦ 2 * ∑ i, c i * (f x * e i x)) hf2 hint1,
    integral_const_mul, integral_sum Finset.univ fun i _ ↦ (hfe i).const_mul (c i),
    integral_sum Finset.univ fun i _ ↦
      integrable_sum Finset.univ fun j _ ↦ (hee i j).const_mul (c i * c j)] at hnonneg
  have hterm1 : ∑ i : ι, ∫ x, c i * (f x * e i x) ∂μ = ∑ i : ι, c i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, sq]
  have hterm2 : ∑ i : ι, ∫ x, (∑ j : ι, (c i * c j) * (e i x * e j x)) ∂μ =
      ∑ i : ι, c i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_sum Finset.univ fun j _ ↦ (hee i j).const_mul (c i * c j)]
    have hinner : ∑ j : ι, ∫ x, (c i * c j) * (e i x * e j x) ∂μ =
        ∑ j : ι, if j = i then c i ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]
      by_cases hji : j = i
      · subst hji; simp [hnorm, sq]
      · rw [horth i j (Ne.symm hji), mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hji]
    rw [hinner, Finset.sum_ite_eq' Finset.univ i (fun _ ↦ c i ^ 2)]; simp
  rw [hterm1, hterm2] at hnonneg; linarith

private lemma diagChar_of_true_true {ι : Type*} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {i : ι} {z : (ι → Bool) × (ι → Bool)} (h1 : z.1 i = true) (h2 : z.2 i = true) :
    diagChar p i z = (1 - p) / p := by
  rw [diagChar_def, rademacherBias_of_true hp0 hp1 h1, rademacherBias_of_true hp0 hp1 h2,
    Real.mul_self_sqrt (div_nonneg (sub_pos.mpr hp1).le hp0.le)]

private lemma diagChar_of_false_false {ι : Type*} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {i : ι} {z : (ι → Bool) × (ι → Bool)} (h1 : z.1 i = false) (h2 : z.2 i = false) :
    diagChar p i z = p / (1 - p) := by
  rw [diagChar_def, rademacherBias_of_false hp0 hp1 h1, rademacherBias_of_false hp0 hp1 h2,
    neg_mul_neg, Real.mul_self_sqrt (div_nonneg hp0.le (sub_pos.mpr hp1).le)]

private lemma diagChar_of_true_false {ι : Type*} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {i : ι} {z : (ι → Bool) × (ι → Bool)} (h1 : z.1 i = true) (h2 : z.2 i = false) :
    diagChar p i z = -1 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [diagChar_def, rademacherBias_of_true hp0 hp1 h1, rademacherBias_of_false hp0 hp1 h2,
    mul_neg, ← Real.sqrt_mul (div_nonneg h1p.le hp0.le),
    show (1 - p) / p * (p / (1 - p)) = 1 by field_simp [hp0.ne', h1p.ne'], Real.sqrt_one]

private lemma diagChar_of_false_true {ι : Type*} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {i : ι} {z : (ι → Bool) × (ι → Bool)} (h1 : z.1 i = false) (h2 : z.2 i = true) :
    diagChar p i z = -1 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [diagChar_def, rademacherBias_of_false hp0 hp1 h1, rademacherBias_of_true hp0 hp1 h2,
    neg_mul, ← Real.sqrt_mul (div_nonneg hp0.le h1p.le),
    show p / (1 - p) * ((1 - p) / p) = 1 by field_simp [hp0.ne', h1p.ne'], Real.sqrt_one]

private lemma measurePreserving_piCongrLeft_hom {α ι : Type*} (p : unitInterval) (e : α ≃ ι) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e)
      (bernoulliHomMeasure α p) (bernoulliHomMeasure ι p) := by
  rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def]
  exact ⟨(MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e).measurable,
    map_piCongrLeft_bernoulliProdMeasure (fun _ ↦ p) e⟩

private lemma measurePreserving_piCongrLeft_prod_hom {α ι : Type*} (p : unitInterval)
    (e : α ≃ ι) :
    MeasurePreserving
      ((MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e).prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e))
      ((bernoulliHomMeasure α p).prod (bernoulliHomMeasure α p))
      ((bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p)) :=
  (measurePreserving_piCongrLeft_hom p e).prod (measurePreserving_piCongrLeft_hom p e)

end PrivateHelpers

/-! ### Orthonormality, independence, and Bessel bounds for `rademacherBias` -/

section RademacherBasis

/-- Every biased coordinate function $r_i$ has mean zero under $\mu_p$. -/
theorem integral_rademacherBias_eq_zero {ι : Type*} (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (i : ι) :
    ∫ x, rademacherBias (p : ℝ) i x ∂(bernoulliHomMeasure ι p) = 0 := by
  simp_rw [rademacherBias_eq_comp]
  rw [integral_comp_eval_hom]
  have hsq : Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hp0 (sub_pos.mpr hp1))).ne'
  simp only [rademacherBool, Bool.false_eq_true, ite_false, ite_true]
  field_simp [hsq]; ring

/-- Every biased coordinate function $r_i$ has unit $L^2(\mu_p)$-norm. -/
theorem integral_rademacherBias_mul_self {ι : Type*} (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (i : ι) :
    ∫ x, rademacherBias (p : ℝ) i x * rademacherBias (p : ℝ) i x
      ∂(bernoulliHomMeasure ι p) = 1 := by
  simp_rw [rademacherBias_eq_comp]
  rw [integral_comp_eval_hom p i (fun b ↦ rademacherBool (p : ℝ) b * rademacherBool (p : ℝ) b)]
  have hpq : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  have hsq : Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) ≠ 0 := (Real.sqrt_pos.mpr hpq).ne'
  simp only [rademacherBool, Bool.false_eq_true, ite_false, ite_true]
  rw [div_mul_div_comm, div_mul_div_comm, Real.mul_self_sqrt hpq.le]
  field_simp [hpq.ne', hsq]; ring

/-- The coordinate functions $r_i$ are mutually independent under $\mu_p$. -/
theorem iIndepFun_rademacherBias {ι : Type*} (p : unitInterval) :
    iIndepFun (fun i x ↦ rademacherBias (p : ℝ) i x) (bernoulliHomMeasure ι p) := by
  have heq : (fun i x ↦ rademacherBias (p : ℝ) i x) =
      fun i ↦ rademacherBool (p : ℝ) ∘ (fun x : ι → Bool ↦ x i) := by
    ext i x; exact rademacherBias_eq_comp (p : ℝ) i x
  rw [heq, bernoulliHomMeasure_def]
  exact (iIndepFun_eval_bernoulliProdMeasure (fun _ : ι ↦ p)).comp
    (fun _ ↦ rademacherBool (p : ℝ)) (fun _ ↦ measurable_of_countable _)

/-- Distinct biased coordinate functions $r_i, r_j$ ($i \ne j$) are orthogonal in $L^2(\mu_p)$. -/
theorem integral_rademacherBias_mul_ne {ι : Type*} (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {i j : ι} (hij : i ≠ j) :
    ∫ x, rademacherBias (p : ℝ) i x * rademacherBias (p : ℝ) j x
      ∂(bernoulliHomMeasure ι p) = 0 := by
  rw [((iIndepFun_rademacherBias p).indepFun hij).integral_fun_mul_eq_mul_integral
    (measurable_rademacherBias (p : ℝ) i).aestronglyMeasurable
    (measurable_rademacherBias (p : ℝ) j).aestronglyMeasurable,
    integral_rademacherBias_eq_zero p hp0 hp1 i, zero_mul]

/-- Finite Bessel inequality for the orthonormal family $\{r_i\}_{i \in \iota}$ in
$L^2(\mu_p)$. -/
theorem bessel_rademacherBias {ι : Type*} [Fintype ι] (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (f : (ι → Bool) → ℝ) :
    ∑ i : ι, (∫ x, f x * rademacherBias (p : ℝ) i x ∂(bernoulliHomMeasure ι p)) ^ 2 ≤
      ∫ x, f x ^ 2 ∂(bernoulliHomMeasure ι p) :=
  bessel_of_orthonormal (fun i ↦ rademacherBias (p : ℝ) i) f
    Integrable.of_finite (fun _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
    (fun i ↦ integral_rademacherBias_mul_self p hp0 hp1 i)
    (fun _ _ hij ↦ integral_rademacherBias_mul_ne p hp0 hp1 hij)

/-- Bessel inequality applied to the indicator of an event
$A \subseteq (\iota \to \mathrm{Bool})$. -/
theorem bessel_rademacherBias_event {ι : Type*} [Fintype ι] (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (A : Set (ι → Bool)) :
    ∑ i : ι, (∫ x in A, rademacherBias (p : ℝ) i x ∂(bernoulliHomMeasure ι p)) ^ 2 ≤
      (bernoulliHomMeasure ι p).real A := by
  have h := bessel_rademacherBias p hp0 hp1 (A.indicator (1 : (ι → Bool) → ℝ))
  have hlhs : ∀ i : ι,
      ∫ x, A.indicator (1 : (ι → Bool) → ℝ) x * rademacherBias (p : ℝ) i x
        ∂(bernoulliHomMeasure ι p) =
      ∫ x in A, rademacherBias (p : ℝ) i x ∂(bernoulliHomMeasure ι p) := fun i ↦ by
    have hfun : (fun x ↦ A.indicator (1 : (ι → Bool) → ℝ) x * rademacherBias (p : ℝ) i x) =
        A.indicator (rademacherBias (p : ℝ) i) := by ext x; by_cases hx : x ∈ A <;> simp [hx]
    rw [hfun, integral_indicator (measurableSet_boolFun A)]
  have hrhs : ∫ x, A.indicator (1 : (ι → Bool) → ℝ) x ^ 2 ∂(bernoulliHomMeasure ι p) =
      (bernoulliHomMeasure ι p).real A := by
    have hfun : (fun x ↦ A.indicator (1 : (ι → Bool) → ℝ) x ^ 2) =
        A.indicator (1 : (ι → Bool) → ℝ) := by ext x; by_cases hx : x ∈ A <;> simp [hx]
    rw [hfun, integral_indicator_one (measurableSet_boolFun A)]
  simpa only [hlhs, hrhs] using h

end RademacherBasis

/-! ### Orthonormality, range, independence, and Bessel bound for `diagChar` -/

section DiagCharBasis

/-- The maximum odds ratio $\max(p/(1-p), (1-p)/p)$ is at least $1$ for $p \in (0, 1)$. -/
theorem one_le_max_odds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 ≤ max (p / (1 - p)) ((1 - p) / p) := by
  by_cases h : p ≤ 1 - p
  · exact le_trans ((one_le_div hp0).mpr h) (le_max_right _ _)
  · exact le_trans ((one_le_div (sub_pos.mpr hp1)).mpr (le_of_not_ge h)) (le_max_left _ _)

/-- Uniform $L^\infty$ bound on the diagonal character $\chi_i(x, y) = r_i(x) r_i(y)$. -/
theorem abs_diagChar_le {ι : Type*} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (i : ι) (z : (ι → Bool) × (ι → Bool)) :
    |diagChar p i z| ≤ max (p / (1 - p)) ((1 - p) / p) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  cases h1 : z.1 i <;> cases h2 : z.2 i
  · rw [diagChar_of_false_false hp0 hp1 h1 h2, abs_of_pos (div_pos hp0 h1p)]
    exact le_max_left _ _
  · rw [diagChar_of_false_true hp0 hp1 h1 h2, abs_neg, abs_one]
    exact one_le_max_odds hp0 hp1
  · rw [diagChar_of_true_false hp0 hp1 h1 h2, abs_neg, abs_one]
    exact one_le_max_odds hp0 hp1
  · rw [diagChar_of_true_true hp0 hp1 h1 h2, abs_of_pos (div_pos h1p hp0)]
    exact le_max_right _ _

/-- Every diagonal character $\chi_i$ has mean zero under $\mu_p \otimes \mu_p$. -/
theorem integral_diagChar_eq_zero {ι : Type*} (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (i : ι) :
    ∫ z, diagChar (p : ℝ) i z ∂((bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p)) =
      0 := by
  simp_rw [diagChar_def]
  rw [integral_prod_mul, integral_rademacherBias_eq_zero p hp0 hp1 i, zero_mul]

/-- Every diagonal character $\chi_i$ has unit $L^2(\mu_p \otimes \mu_p)$-norm. -/
theorem integral_diagChar_mul_self {ι : Type*} (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (i : ι) :
    ∫ z, diagChar (p : ℝ) i z * diagChar (p : ℝ) i z
      ∂((bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p)) = 1 := by
  have heq : (fun z : (ι → Bool) × (ι → Bool) ↦ diagChar (p : ℝ) i z * diagChar (p : ℝ) i z) =
      fun z ↦ (rademacherBias (p : ℝ) i z.1 * rademacherBias (p : ℝ) i z.1) *
        (rademacherBias (p : ℝ) i z.2 * rademacherBias (p : ℝ) i z.2) := by
    ext z; simp only [diagChar_def]; ring
  rw [heq, integral_prod_mul (fun x ↦ rademacherBias (p : ℝ) i x * rademacherBias (p : ℝ) i x)
    (fun y ↦ rademacherBias (p : ℝ) i y * rademacherBias (p : ℝ) i y),
    integral_rademacherBias_mul_self p hp0 hp1 i, mul_one]

/-- Distinct diagonal characters $\chi_i, \chi_j$ ($i \ne j$) are orthogonal in
$L^2(\mu_p \otimes \mu_p)$. -/
theorem integral_diagChar_mul_ne {ι : Type*} (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {i j : ι} (hij : i ≠ j) :
    ∫ z, diagChar (p : ℝ) i z * diagChar (p : ℝ) j z
      ∂((bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p)) = 0 := by
  have heq : (fun z : (ι → Bool) × (ι → Bool) ↦ diagChar (p : ℝ) i z * diagChar (p : ℝ) j z) =
      fun z ↦ (rademacherBias (p : ℝ) i z.1 * rademacherBias (p : ℝ) j z.1) *
        (rademacherBias (p : ℝ) i z.2 * rademacherBias (p : ℝ) j z.2) := by
    ext z; simp only [diagChar_def]; ring
  rw [heq, integral_prod_mul (fun x ↦ rademacherBias (p : ℝ) i x * rademacherBias (p : ℝ) j x)
    (fun y ↦ rademacherBias (p : ℝ) i y * rademacherBias (p : ℝ) j y),
    integral_rademacherBias_mul_ne p hp0 hp1 hij, zero_mul]

/-- The diagonal characters $\chi_i$ are mutually independent under $\mu_p \otimes \mu_p$. -/
theorem iIndepFun_diagChar {ι : Type*} (p : unitInterval) :
    iIndepFun (fun i z ↦ diagChar (p : ℝ) i z)
      ((bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p)) := by
  classical
  let μ := bernoulliHomMeasure ι p
  let ν := μ.prod μ
  have hpair : iIndepFun (fun i (z : (ι → Bool) × (ι → Bool)) ↦ (z.1 i, z.2 i)) ν := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    let _ : Countable S := Finite.to_countable
    let F : Finset (∀ i : S, Bool × Bool) := Fintype.piFinset fun i : S ↦ (sets i).toFinset
    have hpre_set : ∀ i : ι,
        (fun z : (ι → Bool) × (ι → Bool) ↦ (z.1 i, z.2 i)) ⁻¹' sets i =
          ⋃ b ∈ (sets i).toFinset, {x : ι → Bool | x i = b.1} ×ˢ {y : ι → Bool | y i = b.2} :=
      fun i ↦ by ext ⟨x, y⟩; simp
    have hinter_eq :
        (⋂ i ∈ S, (fun z : (ι → Bool) × (ι → Bool) ↦ (z.1 i, z.2 i)) ⁻¹' sets i) =
          ⋃ c ∈ F, (⋂ i : S, {x : ι → Bool | x i = (c i).1}) ×ˢ
            (⋂ i : S, {y : ι → Bool | y i = (c i).2}) := by
      ext ⟨x, y⟩
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_iUnion, Set.mem_prod,
        F, Fintype.mem_piFinset, Set.mem_toFinset]
      refine ⟨fun h ↦ ⟨fun i ↦ (x i, y i), fun i ↦ h i i.2, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        fun ⟨c, hc, hx, hy⟩ i hi ↦ ?_⟩
      have hxy : (x i, y i) = c ⟨i, hi⟩ := Prod.ext (hx ⟨i, hi⟩) (hy ⟨i, hi⟩)
      exact hxy ▸ hc ⟨i, hi⟩
    have hdisjF : Set.PairwiseDisjoint (F : Set (∀ i : S, Bool × Bool)) fun c ↦
        (⋂ i : S, {x : ι → Bool | x i = (c i).1}) ×ˢ
          (⋂ i : S, {y : ι → Bool | y i = (c i).2}) := by
      intro c₁ _ c₂ _ hne
      change Disjoint _ _; rw [Set.disjoint_left]
      rintro ⟨x, y⟩ ⟨hx₁, hy₁⟩ ⟨hx₂, hy₂⟩
      exact hne <| funext fun i ↦ Prod.ext
        ((Set.mem_iInter.mp hx₁ i).symm.trans (Set.mem_iInter.mp hx₂ i))
        ((Set.mem_iInter.mp hy₁ i).symm.trans (Set.mem_iInter.mp hy₂ i))
    have hmeas_piece : ∀ c : ∀ i : S, Bool × Bool,
        MeasurableSet ((⋂ i : S, {x : ι → Bool | x i = (c i).1}) ×ˢ
          (⋂ i : S, {y : ι → Bool | y i = (c i).2})) := by
      intro c
      have hfin : ∀ g : S → Bool, MeasurableSet (⋂ i : S, {x : ι → Bool | x i = g i}) := by
        intro g
        have heq : (⋂ i : S, {x : ι → Bool | x i = g i}) =
            ⋂ i ∈ (Finset.univ : Finset S), {x : ι → Bool | x (i : ι) = g i} := by
          ext x; simp
        rw [heq]
        exact MeasurableSet.biInter (Finset.countable_toSet (Finset.univ : Finset S)) fun i _ ↦
          (measurableSet_singleton _).preimage (measurable_pi_apply (i : ι))
      exact (hfin fun i ↦ (c i).1).prod (hfin fun i ↦ (c i).2)
    have hcoord_prod : ∀ g : S → Bool,
        μ (⋂ i : S, {x : ι → Bool | x i = g i}) = ∏ i : S, μ {x : ι → Bool | x i = g i} := by
      intro g
      have hS : (⋂ i : S, {x : ι → Bool | x i = g i}) =
          ⋂ i ∈ S, (fun x : ι → Bool ↦ x i) ⁻¹'
            (if hi : i ∈ S then {g ⟨i, hi⟩} else Set.univ) := by
        ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_preimage]
        exact ⟨fun h i hi ↦ by simpa [hi] using h ⟨i, hi⟩,
          fun h ⟨i, hi⟩ ↦ by simpa [hi] using h i hi⟩
      have hind := iIndepFun_iff_measure_inter_preimage_eq_mul.mp
        (iIndepFun_eval_bernoulliProdMeasure (fun _ : ι ↦ p))
      rw [hS]
      change bernoulliHomMeasure ι p _ = _
      rw [bernoulliHomMeasure_def,
        hind S fun _ _ ↦ Set.Countable.measurableSet (Set.to_countable _),
        ← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [μ, bernoulliHomMeasure_def, i.2, ↓reduceDIte]
      rfl
    have hterm : ∀ c : ∀ i : S, Bool × Bool,
        ν ((⋂ i : S, {x : ι → Bool | x i = (c i).1}) ×ˢ
          (⋂ i : S, {y : ι → Bool | y i = (c i).2})) =
        ∏ i : S, (μ {x : ι → Bool | x i = (c i).1} * μ {y : ι → Bool | y i = (c i).2}) := by
      intro c
      rw [Measure.prod_prod, hcoord_prod (fun i ↦ (c i).1), hcoord_prod (fun i ↦ (c i).2),
        ← Finset.prod_mul_distrib]
    have hrhs_i : ∀ i : S,
        ν ((fun z : (ι → Bool) × (ι → Bool) ↦ (z.1 i, z.2 i)) ⁻¹' sets i) =
          ∑ b ∈ (sets i).toFinset,
            μ {x : ι → Bool | x i = b.1} * μ {y : ι → Bool | y i = b.2} := by
      intro i
      rw [hpre_set i, measure_biUnion_finset]
      · exact Finset.sum_congr rfl fun b _ ↦ Measure.prod_prod _ _
      · intro b₁ _ b₂ _ hne
        change Disjoint _ _; rw [Set.disjoint_left]
        rintro ⟨x, y⟩ ⟨hx₁, hy₁⟩ ⟨hx₂, hy₂⟩
        exact hne (Prod.ext (hx₁.symm.trans hx₂) (hy₁.symm.trans hy₂))
      · intro b _
        exact ((measurableSet_singleton b.1).preimage (measurable_pi_apply (i : ι))).prod
          ((measurableSet_singleton b.2).preimage (measurable_pi_apply (i : ι)))
    rw [hinter_eq, measure_biUnion_finset hdisjF (fun c _ ↦ hmeas_piece c)]
    simp_rw [hterm]
    rw [← Finset.prod_coe_sort S]
    simp_rw [hrhs_i]
    exact (Finset.prod_univ_sum (t := fun i : S ↦ (sets i).toFinset)
      (f := fun (i : S) (b : Bool × Bool) ↦
        μ {x : ι → Bool | x i = b.1} * μ {y : ι → Bool | y i = b.2})).symm
  have heq : (fun i z ↦ diagChar (p : ℝ) i z) =
      fun i ↦ (fun b : Bool × Bool ↦ rademacherBool (p : ℝ) b.1 * rademacherBool (p : ℝ) b.2) ∘
        (fun z : (ι → Bool) × (ι → Bool) ↦ (z.1 i, z.2 i)) := by
    ext i z; simp only [Function.comp_apply, diagChar_def, rademacherBias_eq_comp]
  rw [heq]
  exact hpair.comp
    (fun _ b ↦ rademacherBool (p : ℝ) b.1 * rademacherBool (p : ℝ) b.2)
    (fun _ ↦ measurable_of_countable _)

/-- Centered Bessel inequality for the diagonal orthonormal family $\{\chi_i\}_{i \in \iota}$
applied to any event $E$ on the product cube. -/
theorem bessel_diagChar_centered_event {ι : Type*} [Fintype ι] (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (E : Set ((ι → Bool) × (ι → Bool))) :
    ∑ i : ι, (∫ z in E, diagChar (p : ℝ) i z
        ∂((bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p))) ^ 2 ≤
      ((bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p)).real E *
        (1 - ((bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p)).real E) := by
  let ν := (bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p)
  let c : ℝ := ν.real E
  let f : ((ι → Bool) × (ι → Bool)) → ℝ := fun z ↦ E.indicator 1 z - c
  have h := bessel_of_orthonormal (μ := ν) (fun i ↦ diagChar (p : ℝ) i) f
    Integrable.of_finite (fun _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
    (fun i ↦ integral_diagChar_mul_self p hp0 hp1 i)
    (fun _ _ hij ↦ integral_diagChar_mul_ne p hp0 hp1 hij)
  have hlhs : ∀ i : ι,
      ∫ z, f z * diagChar (p : ℝ) i z ∂ν = ∫ z in E, diagChar (p : ℝ) i z ∂ν := fun i ↦ by
    have hsplit : (fun z ↦ f z * diagChar (p : ℝ) i z) =
        fun z ↦ E.indicator (diagChar (p : ℝ) i) z - c * diagChar (p : ℝ) i z := by
      ext z; simp only [f]; by_cases hz : z ∈ E <;> simp [hz, sub_mul]
    rw [hsplit, integral_sub Integrable.of_finite Integrable.of_finite,
      integral_indicator (measurableSet_prod_boolFun E), integral_const_mul,
      integral_diagChar_eq_zero p hp0 hp1 i, mul_zero, sub_zero]
  have hrhs : ∫ z, f z ^ 2 ∂ν = c * (1 - c) := by
    have hsq : (fun z ↦ f z ^ 2) =
        fun z ↦ (1 - 2 * c) * E.indicator (1 : ((ι → Bool) × (ι → Bool)) → ℝ) z + c ^ 2 := by
      ext z; simp only [f]; by_cases hz : z ∈ E <;> simp [hz]; ring
    rw [hsq, integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_indicator_one (measurableSet_prod_boolFun E), integral_const, smul_eq_mul,
      probReal_univ, one_mul]
    change (1 - 2 * c) * c + c ^ 2 = c * (1 - c); ring
  simpa only [hlhs, hrhs] using h

end DiagCharBasis

/-! ### Pivotality, harmonic, and Bessel influence identities -/

section PivotalityAndHarmonic

/-- Set integral of $r_i$ over any event $A$ in terms of its coordinate sections. -/
theorem setIntegral_rademacherBias_eq_coordSection_sub {ι : Type*} [Finite ι]
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (A : Set (ι → Bool)) (i : ι) :
    ∫ x in A, rademacherBias (p : ℝ) i x ∂(bernoulliHomMeasure ι p) =
      Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) *
        ((bernoulliHomMeasure ι p).real (coordSection A i true) -
          (bernoulliHomMeasure ι p).real (coordSection A i false)) := by
  let μ := bernoulliHomMeasure ι p
  have hunion : A = (A ∩ {x : ι → Bool | x i = true}) ∪ (A ∩ {x : ι → Bool | x i = false}) := by
    ext x; cases hxi : x i <;> simp [hxi]
  have hdisj : Disjoint (A ∩ {x : ι → Bool | x i = true})
      (A ∩ {x : ι → Bool | x i = false}) :=
    Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h0⟩ ↦ Bool.false_ne_true (h0.symm.trans h1)
  have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hsqp : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
  have hsq1p : Real.sqrt (1 - (p : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
  have ht : ∫ x in A ∩ {x : ι → Bool | x i = true}, rademacherBias (p : ℝ) i x ∂μ =
      Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) * μ.real (coordSection A i true) := by
    have hc : ∫ x in A ∩ {x : ι → Bool | x i = true}, rademacherBias (p : ℝ) i x ∂μ =
        ∫ _ in A ∩ {x : ι → Bool | x i = true}, Real.sqrt ((1 - (p : ℝ)) / (p : ℝ)) ∂μ :=
      setIntegral_congr_fun (measurableSet_boolFun _) fun _ hx ↦
        rademacherBias_of_true hp0 hp1 hx.2
    rw [hc, setIntegral_const, smul_eq_mul,
      bernoulliHomMeasure_real_inter_eval_eq_coordSection p (measurableSet_boolFun A) i true]
    simp only [ite_true]; rw [Real.sqrt_div h1p.le, Real.sqrt_mul hp0.le]
    field_simp [hsqp]; rw [Real.sq_sqrt hp0.le]
  have hf : ∫ x in A ∩ {x : ι → Bool | x i = false}, rademacherBias (p : ℝ) i x ∂μ =
      -(Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) * μ.real (coordSection A i false)) := by
    have hc : ∫ x in A ∩ {x : ι → Bool | x i = false}, rademacherBias (p : ℝ) i x ∂μ =
        ∫ _ in A ∩ {x : ι → Bool | x i = false}, -Real.sqrt ((p : ℝ) / (1 - (p : ℝ))) ∂μ :=
      setIntegral_congr_fun (measurableSet_boolFun _) fun _ hx ↦
        rademacherBias_of_false hp0 hp1 hx.2
    rw [hc, setIntegral_const, smul_eq_mul,
      bernoulliHomMeasure_real_inter_eval_eq_coordSection p (measurableSet_boolFun A) i false]
    simp only [Bool.false_eq_true, ite_false]; rw [Real.sqrt_div hp0.le, Real.sqrt_mul hp0.le]
    field_simp [hsq1p]; rw [Real.sq_sqrt h1p.le]
  nth_rw 1 [hunion]
  rw [setIntegral_union hdisj (measurableSet_boolFun _)
    Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn, ht, hf]; ring

/-- Pivotality identity for an increasing event $A$:
$\int_A r_i\,d\mu_p = \sqrt{p(1 - p)}\,\mathrm{Inf}_i(A)$. -/
theorem setIntegral_rademacherBias_isUpperSet {ι : Type*} [Finite ι]
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {A : Set (ι → Bool)} (hA : IsUpperSet A) (i : ι) :
    ∫ x in A, rademacherBias (p : ℝ) i x ∂(bernoulliHomMeasure ι p) =
      Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) * coordInf p A i := by
  rw [setIntegral_rademacherBias_eq_coordSection_sub p hp0 hp1 A i,
    coordInf_eq_coordSection_sub p hA i]

/-- Harmonic identity on the pivotal set $\mathrm{Piv}(k, A)$ of an increasing event $A$:
$\int_{\mathrm{Piv}(k, A)} r_i\,d\mu_p = \sqrt{p(1-p)}(\mathrm{Inf}_i(A_1^{(k)}) -
\mathrm{Inf}_i(A_0^{(k)}))$. -/
theorem setIntegral_rademacherBias_sensitiveSet {ι : Type*} [Finite ι]
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {A : Set (ι → Bool)} (hA : IsUpperSet A) (k i : ι) :
    ∫ x in sensitiveSet A k, rademacherBias (p : ℝ) i x ∂(bernoulliHomMeasure ι p) =
      Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) *
        (coordInf p (coordSection A k true) i - coordInf p (coordSection A k false) i) := by
  let μ := bernoulliHomMeasure ι p
  have hunion : coordSection A k true = sensitiveSet A k ∪ coordSection A k false := by
    rw [sensitiveSet_eq_coordSection_sdiff_of_isUpperSet hA k,
      Set.sdiff_union_of_subset (coordSection_false_subset_true_of_isUpperSet hA k)]
  have hdisj : Disjoint (sensitiveSet A k) (coordSection A k false) := by
    rw [sensitiveSet_eq_coordSection_sdiff_of_isUpperSet hA k]; exact disjoint_sdiff_self_left
  have hadd : ∫ x in coordSection A k true, rademacherBias (p : ℝ) i x ∂μ =
      (∫ x in sensitiveSet A k, rademacherBias (p : ℝ) i x ∂μ) +
        ∫ x in coordSection A k false, rademacherBias (p : ℝ) i x ∂μ := by
    nth_rw 1 [hunion]
    exact setIntegral_union hdisj (measurableSet_boolFun _)
      Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn
  linarith [setIntegral_rademacherBias_isUpperSet p hp0 hp1 (isUpperSet_coordSection hA k true) i,
    setIntegral_rademacherBias_isUpperSet p hp0 hp1 (isUpperSet_coordSection hA k false) i]

/-- Harmonic identity along the last coordinate in terms of `lastSection`:
$\int_{\mathrm{Piv}(n, A)} r_i\,d\mu_p = \sqrt{p(1-p)}(\mathrm{Inf}_i(A_1) - \mathrm{Inf}_i(A_0))$
for $i < n$. -/
theorem setIntegral_rademacherBias_sensitiveSet_last {n : ℕ} (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {A : Set (Fin (n + 1) → Bool)} (hA : IsUpperSet A) (i : Fin n) :
    ∫ x in sensitiveSet A (Fin.last n), rademacherBias (p : ℝ) i.castSucc x
      ∂(bernoulliHomMeasure (Fin (n + 1)) p) =
      Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) *
        (coordInf p (lastSection A true) i - coordInf p (lastSection A false) i) := by
  have hcoord : ∀ b : Bool,
      coordInf p (coordSection A (Fin.last n) b) i.castSucc = coordInf p (lastSection A b) i := by
    intro b
    have hls : ∀ b' : Bool, lastSection (coordSection A (Fin.last n) b) b' = lastSection A b := by
      intro b'; ext x
      have hsnoc :
          setCoord (Fin.snoc x b' : Fin (n + 1) → Bool) (Fin.last n) b = Fin.snoc x b := by
        ext k; refine Fin.lastCases (by simp) (fun j ↦ ?_) k
        rw [setCoord_of_ne _ _ (Fin.castSucc_ne_last j), Fin.snoc_castSucc, Fin.snoc_castSucc]
      rw [mem_lastSection, mem_coordSection, hsnoc, mem_lastSection]
    rw [coordInf_castSucc_eq_lastSection, hls false, hls true]; ring
  rw [setIntegral_rademacherBias_sensitiveSet p hp0 hp1 hA (Fin.last n) i.castSucc,
    hcoord true, hcoord false]

/-- Bessel bound on the sum of squared coordinate influences of an increasing event:
$p(1 - p) \sum_i \mathrm{Inf}_i(A)^2 \le \mu_p(A)$. -/
theorem pq_mul_sum_sq_coordInf_le {ι : Type*} [Fintype ι] (p : unitInterval)
    {A : Set (ι → Bool)} (hA : IsUpperSet A) :
    (p : ℝ) * (1 - (p : ℝ)) * ∑ i : ι, coordInf p A i ^ 2 ≤
      (bernoulliHomMeasure ι p).real A := by
  rcases p.2.1.eq_or_lt with hp0 | hp0
  · rw [← hp0]; simp [measureReal_nonneg]
  rcases p.2.2.eq_or_lt with hp1 | hp1
  · rw [hp1]; simp [measureReal_nonneg]
  have hterm : ∀ i : ι,
      (∫ x in A, rademacherBias (p : ℝ) i x ∂(bernoulliHomMeasure ι p)) ^ 2 =
        (p : ℝ) * (1 - (p : ℝ)) * coordInf p A i ^ 2 := fun i ↦ by
    rw [setIntegral_rademacherBias_isUpperSet p hp0 hp1 hA i, mul_pow,
      Real.sq_sqrt (mul_pos hp0 (sub_pos.mpr hp1)).le]
  simpa only [hterm, ← Finset.mul_sum] using bessel_rademacherBias_event p hp0 hp1 A

/-- Cauchy–Schwarz and Bessel bound on the total influence product:
$p(1 - p)\,\mathcal{I}(A, B) \le \sqrt{\mu_p(A)\,\mu_p(B)}$. -/
theorem pq_mul_totalInfProduct_le_sqrt_mul {ι : Type*} [Fintype ι] (p : unitInterval)
    {A B : Set (ι → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    (p : ℝ) * (1 - (p : ℝ)) * totalInfProduct p A B ≤
      Real.sqrt ((bernoulliHomMeasure ι p).real A * (bernoulliHomMeasure ι p).real B) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hpq : 0 ≤ (p : ℝ) * (1 - (p : ℝ)) := mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (coordInf p A) (coordInf p B)
  calc ((p : ℝ) * (1 - (p : ℝ)) * totalInfProduct p A B) ^ 2
      = ((p : ℝ) * (1 - (p : ℝ))) ^ 2 *
          (∑ i : ι, coordInf p A i * coordInf p B i) ^ 2 := by rw [totalInfProduct_def, mul_pow]
    _ ≤ ((p : ℝ) * (1 - (p : ℝ))) ^ 2 *
          ((∑ i : ι, coordInf p A i ^ 2) * (∑ i : ι, coordInf p B i ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = ((p : ℝ) * (1 - (p : ℝ)) * ∑ i : ι, coordInf p A i ^ 2) *
          ((p : ℝ) * (1 - (p : ℝ)) * ∑ i : ι, coordInf p B i ^ 2) := by ring
    _ ≤ (bernoulliHomMeasure ι p).real A * (bernoulliHomMeasure ι p).real B :=
        mul_le_mul (pq_mul_sum_sq_coordInf_le p hA) (pq_mul_sum_sq_coordInf_le p hB)
          (mul_nonneg hpq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) measureReal_nonneg

end PivotalityAndHarmonic

/-! ### Diagonal Fourier identity and diagonal Bessel bound -/

section DiagonalFourier

private lemma prod_bernoulliHomMeasure_real_inter_last {n : ℕ} (p : unitInterval)
    (E : Set ((Fin (n + 1) → Bool) × (Fin (n + 1) → Bool))) (b₁ b₂ : Bool) :
    ((bernoulliHomMeasure (Fin (n + 1)) p).prod (bernoulliHomMeasure (Fin (n + 1)) p)).real
        (E ∩ {z | z.1 (Fin.last n) = b₁ ∧ z.2 (Fin.last n) = b₂}) =
      (if b₁ then (p : ℝ) else 1 - (p : ℝ)) * (if b₂ then (p : ℝ) else 1 - (p : ℝ)) *
        ((bernoulliHomMeasure (Fin n) p).prod (bernoulliHomMeasure (Fin n) p)).real
          (prodLastSection E b₁ b₂) := by
  have hsec : ∀ c₁ c₂ : Bool,
      prodLastSection (E ∩ {z | z.1 (Fin.last n) = b₁ ∧ z.2 (Fin.last n) = b₂}) c₁ c₂ =
        if c₁ = b₁ ∧ c₂ = b₂ then prodLastSection E b₁ b₂ else ∅ := fun c₁ c₂ ↦ by
    ext ⟨x, y⟩
    by_cases h : c₁ = b₁ ∧ c₂ = b₂
    · rcases h with ⟨rfl, rfl⟩; simp [mem_prodLastSection]
    · simp only [mem_prodLastSection, Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.snoc_last,
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' h), Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hc1 hc2; exact h ⟨hc1, hc2⟩
  rw [prod_bernoulliHomMeasure_real_eq_prodLastSection, hsec false false, hsec true false,
    hsec false true, hsec true true]
  cases b₁ <;> cases b₂ <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true,
      and_false, and_true, measureReal_empty, mul_zero, zero_add, add_zero] <;>
    ring

private lemma setIntegral_diagChar_last {n : ℕ} (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (E : Set ((Fin (n + 1) → Bool) × (Fin (n + 1) → Bool))) :
    ∫ z in E, diagChar (p : ℝ) (Fin.last n) z
      ∂((bernoulliHomMeasure (Fin (n + 1)) p).prod (bernoulliHomMeasure (Fin (n + 1)) p)) =
      (p : ℝ) * (1 - (p : ℝ)) *
        (((bernoulliHomMeasure (Fin n) p).prod (bernoulliHomMeasure (Fin n) p)).real
            (prodLastSection E false false) -
          ((bernoulliHomMeasure (Fin n) p).prod (bernoulliHomMeasure (Fin n) p)).real
            (prodLastSection E true false) -
          ((bernoulliHomMeasure (Fin n) p).prod (bernoulliHomMeasure (Fin n) p)).real
            (prodLastSection E false true) +
          ((bernoulliHomMeasure (Fin n) p).prod (bernoulliHomMeasure (Fin n) p)).real
            (prodLastSection E true true)) := by
  let νn1 := (bernoulliHomMeasure (Fin (n + 1)) p).prod (bernoulliHomMeasure (Fin (n + 1)) p)
  let νn := (bernoulliHomMeasure (Fin n) p).prod (bernoulliHomMeasure (Fin n) p)
  let piece : Bool → Bool → Set ((Fin (n + 1) → Bool) × (Fin (n + 1) → Bool)) :=
    fun b₁ b₂ ↦ E ∩ {z | z.1 (Fin.last n) = b₁ ∧ z.2 (Fin.last n) = b₂}
  have hunion : E = (piece false false ∪ piece true false) ∪
      (piece false true ∪ piece true true) := by
    ext ⟨x, y⟩; cases hx : x (Fin.last n) <;> cases hy : y (Fin.last n) <;> simp [piece, hx, hy]
  have hdisj_piece : ∀ {a₁ a₂ b₁ b₂ : Bool}, (a₁, a₂) ≠ (b₁, b₂) →
      Disjoint (piece a₁ a₂) (piece b₁ b₂) := fun hne ↦ Set.disjoint_left.mpr fun _ ha hb ↦
    hne (Prod.ext (ha.2.1.symm.trans hb.2.1) (ha.2.2.symm.trans hb.2.2))
  have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hff : ∫ z in piece false false, diagChar (p : ℝ) (Fin.last n) z ∂νn1 =
      (p : ℝ) * (1 - (p : ℝ)) * νn.real (prodLastSection E false false) := by
    have hc : ∫ z in piece false false, diagChar (p : ℝ) (Fin.last n) z ∂νn1 =
        ∫ _ in piece false false, (p : ℝ) / (1 - (p : ℝ)) ∂νn1 :=
      setIntegral_congr_fun (measurableSet_prod_boolFun _) fun _ hz ↦
        diagChar_of_false_false hp0 hp1 hz.2.1 hz.2.2
    rw [hc, setIntegral_const, smul_eq_mul, prod_bernoulliHomMeasure_real_inter_last]
    simp only [Bool.false_eq_true, ite_false]; field_simp [h1p.ne']; ring
  have htf : ∫ z in piece true false, diagChar (p : ℝ) (Fin.last n) z ∂νn1 =
      -((p : ℝ) * (1 - (p : ℝ)) * νn.real (prodLastSection E true false)) := by
    have hc : ∫ z in piece true false, diagChar (p : ℝ) (Fin.last n) z ∂νn1 =
        ∫ _ in piece true false, (-1 : ℝ) ∂νn1 :=
      setIntegral_congr_fun (measurableSet_prod_boolFun _) fun _ hz ↦
        diagChar_of_true_false hp0 hp1 hz.2.1 hz.2.2
    rw [hc, setIntegral_const, smul_eq_mul, prod_bernoulliHomMeasure_real_inter_last]
    simp only [ite_true, Bool.false_eq_true, ite_false]; ring
  have hft : ∫ z in piece false true, diagChar (p : ℝ) (Fin.last n) z ∂νn1 =
      -((p : ℝ) * (1 - (p : ℝ)) * νn.real (prodLastSection E false true)) := by
    have hc : ∫ z in piece false true, diagChar (p : ℝ) (Fin.last n) z ∂νn1 =
        ∫ _ in piece false true, (-1 : ℝ) ∂νn1 :=
      setIntegral_congr_fun (measurableSet_prod_boolFun _) fun _ hz ↦
        diagChar_of_false_true hp0 hp1 hz.2.1 hz.2.2
    rw [hc, setIntegral_const, smul_eq_mul, prod_bernoulliHomMeasure_real_inter_last]
    simp only [ite_true, Bool.false_eq_true, ite_false]; ring
  have htt : ∫ z in piece true true, diagChar (p : ℝ) (Fin.last n) z ∂νn1 =
      (p : ℝ) * (1 - (p : ℝ)) * νn.real (prodLastSection E true true) := by
    have hc : ∫ z in piece true true, diagChar (p : ℝ) (Fin.last n) z ∂νn1 =
        ∫ _ in piece true true, (1 - (p : ℝ)) / (p : ℝ) ∂νn1 :=
      setIntegral_congr_fun (measurableSet_prod_boolFun _) fun _ hz ↦
        diagChar_of_true_true hp0 hp1 hz.2.1 hz.2.2
    rw [hc, setIntegral_const, smul_eq_mul, prod_bernoulliHomMeasure_real_inter_last]
    simp only [ite_true]; field_simp [hp0.ne']; ring
  nth_rw 1 [hunion]
  rw [setIntegral_union ((hdisj_piece (by decide)).union_left (hdisj_piece (by decide))
      |>.union_right ((hdisj_piece (by decide)).union_left (hdisj_piece (by decide))))
      (measurableSet_prod_boolFun _) Integrable.of_finite.integrableOn
      Integrable.of_finite.integrableOn,
    setIntegral_union (hdisj_piece (by decide)) (measurableSet_prod_boolFun _)
      Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn,
    setIntegral_union (hdisj_piece (by decide)) (measurableSet_prod_boolFun _)
      Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn,
    hff, htf, hft, htt]; ring

private lemma setIntegral_defectEvent_diagChar_last {n : ℕ} (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {A B : Set (Fin (n + 1) → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    ∫ z in defectEvent A B, diagChar (p : ℝ) (Fin.last n) z
      ∂((bernoulliHomMeasure (Fin (n + 1)) p).prod (bernoulliHomMeasure (Fin (n + 1)) p)) =
      (p : ℝ) * (1 - (p : ℝ)) * rhoCoord p A B (Fin.last n) := by
  let μn := bernoulliHomMeasure (Fin n) p
  let νn := μn.prod μn
  have hdef_sec : ∀ b₁ b₂ : Bool,
      νn.real (prodLastSection (defectEvent A B) b₁ b₂) =
        μn.real (lastSection A b₁) * μn.real (lastSection B b₂) -
          νn.real (prodLastSection (disjointTestimony A B) b₁ b₂) := fun b₁ b₂ ↦ by
    have heq : prodLastSection (defectEvent A B) b₁ b₂ =
        (lastSection A b₁ ×ˢ lastSection B b₂) \
          prodLastSection (disjointTestimony A B) b₁ b₂ := by
      ext ⟨x, y⟩
      simp [mem_prodLastSection, mem_defectEvent, Set.mem_prod, mem_lastSection, and_assoc]
    have hsub : prodLastSection (disjointTestimony A B) b₁ b₂ ⊆
        lastSection A b₁ ×ˢ lastSection B b₂ := fun _ hxy ↦ by
      have hprod := disjointTestimony_subset_prod A B (mem_prodLastSection.mp hxy)
      exact ⟨mem_lastSection.mpr hprod.1, mem_lastSection.mpr hprod.2⟩
    rw [heq, measureReal_sdiff hsub (measurableSet_prod_boolFun _) (measure_ne_top _ _),
      measureReal_prod_prod]
  let X00 := disjointTestimony (lastSection A false) (lastSection B false)
  let X10 := disjointTestimony (lastSection A true) (lastSection B false)
  let X01 := disjointTestimony (lastSection A false) (lastSection B true)
  have h00_sub : X00 ⊆ X10 ∩ X01 := Set.subset_inter
    (disjointTestimony_mono (lastSection_false_subset_true_of_isUpperSet hA) Set.Subset.rfl)
    (disjointTestimony_mono Set.Subset.rfl (lastSection_false_subset_true_of_isUpperSet hB))
  have hsdp : symmDisjointPivotProb p A B (Fin.last n) = νn.real (X10 ∩ X01) - νn.real X00 := by
    rw [symmDisjointPivotProb_last_eq p hA hB]
    exact measureReal_sdiff h00_sub (measurableSet_prod_boolFun _) (measure_ne_top _ _)
  have hunion_ie : νn.real (X10 ∪ X01) = νn.real X10 + νn.real X01 - νn.real (X10 ∩ X01) := by
    linarith [measureReal_union_add_inter (μ := νn) (s := X10) (t := X01)
      (measurableSet_prod_boolFun _) (measure_ne_top _ _) (measure_ne_top _ _)]
  rw [setIntegral_diagChar_last p hp0 hp1 (defectEvent A B),
    hdef_sec false false, hdef_sec true false, hdef_sec false true, hdef_sec true true,
    prodLastSection_disjointTestimony_ff hA hB, prodLastSection_disjointTestimony_tf hA hB,
    prodLastSection_disjointTestimony_ft hA hB, prodLastSection_disjointTestimony_tt hA hB,
    rhoCoord_def, coordInf_last_eq_lastSection_sub p hA, coordInf_last_eq_lastSection_sub p hB]
  change (p : ℝ) * (1 - (p : ℝ)) *
      (μn.real (lastSection A false) * μn.real (lastSection B false) - νn.real X00 -
        (μn.real (lastSection A true) * μn.real (lastSection B false) - νn.real X10) -
        (μn.real (lastSection A false) * μn.real (lastSection B true) - νn.real X01) +
        (μn.real (lastSection A true) * μn.real (lastSection B true) - νn.real (X10 ∪ X01))) = _
  rw [hsdp, hunion_ie]; ring

/-- Diagonal Fourier identity for the defect event $\mathcal{E}(A, B)$ of increasing events:
$\int_{\mathcal{E}(A, B)} \chi_i\,d(\mu_p \otimes \mu_p) = p(1 - p)\,\rho_i(A, B)$. -/
theorem setIntegral_defectEvent_diagChar {ι : Type*} [Finite ι] (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) (i : ι) :
    ∫ z in defectEvent A B, diagChar (p : ℝ) i z
      ∂((bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p)) =
      (p : ℝ) * (1 - (p : ℝ)) * rhoCoord p A B i := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  let e0 : Fin (n + 1) ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  let e : Fin (n + 1) ≃ ι := (Equiv.swap (Fin.last n) (e0.symm i)).trans e0
  have he_last : e (Fin.last n) = i := by simp [e]
  let me := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e
  let me2 := me.prodCongr me
  have hpre : defectEvent (relabelEvent e A) (relabelEvent e B) = me2 ⁻¹' defectEvent A B := by
    ext ⟨x, y⟩; change _ ↔ (me x, me y) ∈ defectEvent A B
    simp only [mem_defectEvent, mem_relabelEvent, mem_disjointTestimony_relabelEvent,
      me, MeasurableEquiv.coe_piCongrLeft]
  have hchi : ∀ z : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool),
      diagChar (p : ℝ) (Fin.last n) z = diagChar (p : ℝ) i (me2 z) := fun ⟨x, y⟩ ↦ by
    have h1 : me x i = x (Fin.last n) := by
      rw [← he_last]; simp [me, MeasurableEquiv.coe_piCongrLeft]
    have h2 : me y i = y (Fin.last n) := by
      rw [← he_last]; simp [me, MeasurableEquiv.coe_piCongrLeft]
    change _ = diagChar (p : ℝ) i (me x, me y)
    simp only [diagChar_def, rademacherBias_def, h1, h2]
  have hint :
      ∫ z in defectEvent (relabelEvent e A) (relabelEvent e B),
        diagChar (p : ℝ) (Fin.last n) z
        ∂((bernoulliHomMeasure (Fin (n + 1)) p).prod (bernoulliHomMeasure (Fin (n + 1)) p)) =
      ∫ z in defectEvent A B, diagChar (p : ℝ) i z
        ∂((bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p)) := by
    simp_rw [hchi]; rw [hpre]
    exact (measurePreserving_piCongrLeft_prod_hom p e).setIntegral_preimage_emb
      me2.measurableEmbedding (diagChar (p : ℝ) i) (defectEvent A B)
  rw [← hint,
    setIntegral_defectEvent_diagChar_last p hp0 hp1
      (isUpperSet_relabelEvent e hA) (isUpperSet_relabelEvent e hB),
    rhoCoord_relabelEvent, he_last]

/-- Diagonal Bessel inequality for increasing events:
$p(1 - p)\,\|\rho(A, B)\|_2 \le \sqrt{D(A, B)(1 - D(A, B))}$. -/
theorem pq_mul_rhoL2Norm_le {ι : Type*} [Fintype ι] (p : unitInterval)
    {A B : Set (ι → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    (p : ℝ) * (1 - (p : ℝ)) * rhoL2Norm p A B ≤
      Real.sqrt (productGap p A B * (1 - productGap p A B)) := by
  rcases p.2.1.eq_or_lt with hp0 | hp0
  · rw [← hp0]; simp [Real.sqrt_nonneg]
  rcases p.2.2.eq_or_lt with hp1 | hp1
  · rw [hp1]; simp [Real.sqrt_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  have hb := bessel_diagChar_centered_event p hp0 hp1 (defectEvent A B)
  rw [← productGap_eq_defectEvent_measureReal p A B] at hb
  have hsum : ((p : ℝ) * (1 - (p : ℝ)) * rhoL2Norm p A B) ^ 2 =
      ∑ i : ι, (∫ z in defectEvent A B, diagChar (p : ℝ) i z
        ∂((bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p))) ^ 2 := by
    rw [mul_pow, rhoL2Norm_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [setIntegral_defectEvent_diagChar p hp0 hp1 hA hB i]; ring
  rw [hsum]; exact hb

/-- Consequence of the diagonal Bessel inequality:
$p(1 - p)\,\|\rho(A, B)\|_2 \le \sqrt{\mu_p(A)\,\mu_p(B)}$. -/
theorem pq_mul_rhoL2Norm_le_sqrt_mul {ι : Type*} [Fintype ι] (p : unitInterval)
    {A B : Set (ι → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    (p : ℝ) * (1 - (p : ℝ)) * rhoL2Norm p A B ≤
      Real.sqrt ((bernoulliHomMeasure ι p).real A * (bernoulliHomMeasure ι p).real B) := by
  refine (pq_mul_rhoL2Norm_le p hA hB).trans (Real.sqrt_le_sqrt ?_)
  have hD0 : 0 ≤ productGap p A B := productGap_nonneg p A B
  have hDle : productGap p A B ≤
      (bernoulliHomMeasure ι p).real A * (bernoulliHomMeasure ι p).real B :=
    productGap_le_mul p A B
  nlinarith

end DiagonalFourier

end Papers.arxiv_2610_32658
