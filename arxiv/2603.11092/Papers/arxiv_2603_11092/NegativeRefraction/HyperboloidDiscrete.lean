module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haokun Sui, Feida Jiang, "Far field refraction problem with loss of energy in negative
refractive index material", arXiv:2603.11092 (v1), https://arxiv.org/abs/2603.11092v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2603_11092.NegativeRefraction.HyperboloidMeasure

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.Filter.ENNReal

/-!
# Discrete Hyperboloid Refractors and Measure Continuity (`κ < -1`)

Formalizes discrete hyperboloid refractors `discreteHyperboloid`, their supporting-direction and
trace-map properties, the admissible parameter set `hyperboloidDiscreteSet`, uniform Lipschitz
and convergence bounds, and continuity of discrete refractor measures in the negative-refraction
regime `κ < -1`, following Section 3.4 of Haokun Sui and Feida Jiang (`arXiv:2603.11092v1`).

## Main declarations

* **Discrete hyperboloid refractors**: `Papers.arxiv_2603_11092.discreteHyperboloid`,
  `Papers.arxiv_2603_11092.discreteHyperboloid_def`,
  `Papers.arxiv_2603_11092.le_discreteHyperboloid`,
  `Papers.arxiv_2603_11092.exists_eq_discreteHyperboloid`,
  `Papers.arxiv_2603_11092.continuousOn_hyperboloidRadius`,
  `Papers.arxiv_2603_11092.isHyperboloidRefractor_discreteHyperboloid`,
  `Papers.arxiv_2603_11092.discreteHyperboloid_mem_traceMap_of_eq`,
  `Papers.arxiv_2603_11092.discreteHyperboloid_traceMap_subset_range`,
  `Papers.arxiv_2603_11092.discreteHyperboloid_traceMap_iUnion_eq`.
* **Admissible parameter set, uniform convergence, and continuity**:
  `Papers.arxiv_2603_11092.hyperboloidDiscreteSet`,
  `Papers.arxiv_2603_11092.mem_hyperboloidDiscreteSet_iff`,
  `Papers.arxiv_2603_11092.mem_hyperboloidDiscreteSet_default`,
  `Papers.arxiv_2603_11092.hyperboloidDiscreteSet_nonempty`,
  `Papers.arxiv_2603_11092.sum_hyperboloidRefractorMeasureVal_discreteHyperboloid`,
  `Papers.arxiv_2603_11092.hyperboloidDiscreteSet_coord_lt`,
  `Papers.arxiv_2603_11092.dist_discreteHyperboloid_le`,
  `Papers.arxiv_2603_11092.tendstoUniformlyOn_discreteHyperboloid`,
  `Papers.arxiv_2603_11092.continuousOn_discreteHyperboloidMeasureVal`.

## Source correspondence

Formalizes `manuscript.tex` (`arXiv:2603.11092v1`), Section 3.4:
Remark `\label{rem3.6}`, Lemmas `\label{lem3.8}`–`\label{lem3.10}`, and equations
`(3.11)`–`(3.15)`.

## Source notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

noncomputable section

namespace Papers.arxiv_2603_11092

/-! ### Discrete Hyperboloid Refractors -/

/-- Discrete hyperboloid refractor radial function `ρ(x) = max_i b_i / (1 - κ * ⟪m_i, x⟫_ℝ)`. -/
def discreteHyperboloid {n l : ℕ} [NeZero l] (κ : ℝ)
    (m : Fin l → UnitSphere n) (b : Fin l → ℝ) (x : UnitSphere n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ hyperboloidRadius κ (m i) (b i) x)

/-- Definitional unfolding of `discreteHyperboloid`. -/
theorem discreteHyperboloid_def {n l : ℕ} [NeZero l] (κ : ℝ)
    (m : Fin l → UnitSphere n) (b : Fin l → ℝ) (x : UnitSphere n) :
    discreteHyperboloid κ m b x =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ hyperboloidRadius κ (m i) (b i) x) := rfl

/-- Each component semi-hyperboloid lies below the discrete hyperboloid refractor. -/
theorem le_discreteHyperboloid {n l : ℕ} [NeZero l] (κ : ℝ) (m : Fin l → UnitSphere n)
    (b : Fin l → ℝ) (i : Fin l) (x : UnitSphere n) :
    hyperboloidRadius κ (m i) (b i) x ≤ discreteHyperboloid κ m b x :=
  Finset.le_sup' (fun j ↦ hyperboloidRadius κ (m j) (b j) x) (Finset.mem_univ i)

/-- At every point `x`, the discrete hyperboloid refractor attains one of its component radii. -/
theorem exists_eq_discreteHyperboloid {n l : ℕ} [NeZero l] (κ : ℝ) (m : Fin l → UnitSphere n)
    (b : Fin l → ℝ) (x : UnitSphere n) :
    ∃ i : Fin l, discreteHyperboloid κ m b x = hyperboloidRadius κ (m i) (b i) x := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j ↦ hyperboloidRadius κ (m j) (b j) x)
  exact ⟨i, hi⟩

/-- Continuity on `S` of a single semi-hyperboloid radial function `hyperboloidRadius κ m b`
for `m ∈ Sstar` under the separation condition. -/
theorem continuousOn_hyperboloidRadius {n : ℕ} {κ ε : ℝ} (hκ : κ < 0) (hε : 0 < ε)
    {S Sstar : Set (UnitSphere n)}
    (hsep : ∀ x ∈ S, ∀ m' ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {m : UnitSphere n} (hm : m ∈ Sstar) (b : ℝ) :
    ContinuousOn (hyperboloidRadius κ m b) S := by
  have hfun : hyperboloidRadius κ m b = fun x : UnitSphere n ↦ b /
      (1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) :=
    funext (hyperboloidRadius_def κ m b)
  rw [hfun]
  refine continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul
    (continuousOn_const.inner continuous_subtype_val.continuousOn))) fun x hx ↦ ?_
  have hinner := hsep x hx m hm; rw [real_inner_comm] at hinner
  exact (one_sub_mul_inner_pos_of_inv_add_le hκ hε hinner).ne'

/-- A discrete hyperboloid radial function with positive parameters and directions in `Sstar`
defines a hyperboloid refractor on `S`. -/
theorem isHyperboloidRefractor_discreteHyperboloid {n l : ℕ} [NeZero l] {κ ε : ℝ}
    (hκ : κ < 0) (hε : 0 < ε) {S Sstar : Set (UnitSphere n)}
    (hsep : ∀ x ∈ S, ∀ m' ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {m : Fin l → UnitSphere n} (hm : ∀ i, m i ∈ Sstar) {b : Fin l → ℝ} (hb : ∀ i, 0 < b i) :
    IsHyperboloidRefractor κ S Sstar (discreteHyperboloid κ m b) := by
  refine ⟨?_, fun x₀ _ ↦ ?_⟩
  · have hcont : ∀ (s : Finset (Fin l)) (hs : s.Nonempty),
        ContinuousOn (fun x ↦ s.sup' hs (fun i ↦ hyperboloidRadius κ (m i) (b i) x)) S := by
      intro s
      induction s using Finset.induction with
      | empty => intro hs; exact False.elim (Finset.not_nonempty_empty hs)
      | @insert a t _ ih =>
        intro _
        rcases t.eq_empty_or_nonempty with rfl | ht
        · simpa using continuousOn_hyperboloidRadius hκ hε hsep (hm a) (b a)
        · have heq : (fun x ↦ (insert a t).sup' (Finset.insert_nonempty a t)
              (fun i ↦ hyperboloidRadius κ (m i) (b i) x)) =
              fun x ↦ hyperboloidRadius κ (m a) (b a) x ⊔
                t.sup' ht (fun i ↦ hyperboloidRadius κ (m i) (b i) x) := by
            ext x; exact Finset.sup'_insert ht _
          rw [heq]
          exact (continuousOn_hyperboloidRadius hκ hε hsep (hm a) (b a)).sup (ih ht)
    exact hcont Finset.univ Finset.univ_nonempty
  · obtain ⟨i, hi⟩ := exists_eq_discreteHyperboloid κ m b x₀
    exact ⟨m i, hm i, b i, hb i, hi, fun x _ ↦ le_discreteHyperboloid κ m b i x⟩

/-- If the discrete hyperboloid attains the `i`-th component at `x ∈ S`, then `x` lies in the
trace preimage of `{m i}`. -/
theorem discreteHyperboloid_mem_traceMap_of_eq {n l : ℕ} [NeZero l] {κ : ℝ}
    {S Sstar : Set (UnitSphere n)} {m : Fin l → UnitSphere n} {b : Fin l → ℝ} {i : Fin l}
    (hm : m i ∈ Sstar) (hb : 0 < b i) {x : UnitSphere n} (hx : x ∈ S)
    (heq : discreteHyperboloid κ m b x = hyperboloidRadius κ (m i) (b i) x) :
    x ∈ hyperboloidTraceMap κ S Sstar (discreteHyperboloid κ m b) {m i} :=
  ⟨hx, m i, rfl, hm, b i, hb, heq, fun y _ ↦ le_discreteHyperboloid κ m b i y⟩

/-- Every supporting direction at a nonsingular point of a discrete hyperboloid refractor belongs
to the finite direction family `{m i}`. -/
theorem discreteHyperboloid_traceMap_subset_range {n l : ℕ} [NeZero l] {κ : ℝ}
    {S Sstar : Set (UnitSphere n)} {m : Fin l → UnitSphere n} {b : Fin l → ℝ}
    (hm : ∀ i, m i ∈ Sstar) (hb : ∀ i, 0 < b i) {x m' : UnitSphere n}
    (hx : x ∈ S \ hyperboloidSingularSet κ S Sstar (discreteHyperboloid κ m b))
    (hm' : m' ∈ hyperboloidRefractorMap κ S Sstar (discreteHyperboloid κ m b) x) :
    ∃ i : Fin l, m' = m i := by
  obtain ⟨i, hi⟩ := exists_eq_discreteHyperboloid κ m b x
  have hmi : m i ∈ hyperboloidRefractorMap κ S Sstar (discreteHyperboloid κ m b) x :=
    ⟨hm i, b i, hb i, hi, fun y _ ↦ le_discreteHyperboloid κ m b i y⟩
  refine ⟨i, ?_⟩
  by_contra hne
  exact hx.2 ⟨hx.1, m', hm', m i, hmi, hne⟩

/-- The trace preimages of the finite direction family `{m i}` cover the domain `S`. -/
theorem discreteHyperboloid_traceMap_iUnion_eq {n l : ℕ} [NeZero l] {κ : ℝ}
    {S Sstar : Set (UnitSphere n)} {m : Fin l → UnitSphere n} {b : Fin l → ℝ}
    (hm : ∀ i, m i ∈ Sstar) (hb : ∀ i, 0 < b i) :
    ⋃ i : Fin l, hyperboloidTraceMap κ S Sstar (discreteHyperboloid κ m b) {m i} = S := by
  refine Subset.antisymm (iUnion_subset fun i ↦ hyperboloidTraceMap_subset _ _ _ _ _) fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := exists_eq_discreteHyperboloid κ m b x
  exact mem_iUnion.mpr ⟨i, discreteHyperboloid_mem_traceMap_of_eq (hm i) (hb i) hx hi⟩

/-! ### Admissible Parameter Set, Uniform Convergence, and Continuity -/

/-- Admissible parameter set `W` of focal vectors `b : Fin l → ℝ` normalized by `b 0 = 1` with
positive entries and refractor measure bounded by `g i` at each direction `m i` (`i ≠ 0`). -/
def hyperboloidDiscreteSet {n l : ℕ} [NeZero l] (κ σ α β : ℝ) (S Sstar : Set (UnitSphere n))
    (f : UnitSphere n → ℝ) (m : Fin l → UnitSphere n) (g : Fin l → ℝ) : Set (Fin l → ℝ) :=
  {b | b 0 = 1 ∧ (∀ i, 0 < b i) ∧
    ∀ i, i ≠ 0 → hyperboloidRefractorMeasureVal κ σ α β S Sstar (discreteHyperboloid κ m b) f
      {m i} ≤ g i}

@[simp]
theorem mem_hyperboloidDiscreteSet_iff {n l : ℕ} [NeZero l] (κ σ α β : ℝ)
    (S Sstar : Set (UnitSphere n)) (f : UnitSphere n → ℝ) (m : Fin l → UnitSphere n)
    (g : Fin l → ℝ) (b : Fin l → ℝ) :
    b ∈ hyperboloidDiscreteSet κ σ α β S Sstar f m g ↔
      b 0 = 1 ∧ (∀ i, 0 < b i) ∧ ∀ i, i ≠ 0 →
        hyperboloidRefractorMeasureVal κ σ α β S Sstar (discreteHyperboloid κ m b) f {m i} ≤ g i :=
  Iff.rfl

private lemma hyperboloidTraceMap_discreteHyperboloid_subset_singular_of_lt {n l : ℕ} [NeZero l]
    {κ ε : ℝ} (hκ : κ < 0) (hε : 0 < ε) {S Sstar : Set (UnitSphere n)}
    (hsep : ∀ x ∈ S, ∀ m' ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {m : Fin l → UnitSphere n} (hm : ∀ j, m j ∈ Sstar) (hm_inj : Function.Injective m)
    {b : Fin l → ℝ} (hb0 : b 0 = 1) (hb_pos : ∀ j, 0 < b j) {i : Fin l}
    (hbi : b i < (-κ * ε) / (1 - κ)) :
    hyperboloidTraceMap κ S Sstar (discreteHyperboloid κ m b) {m i} ⊆
      hyperboloidSingularSet κ S Sstar (discreteHyperboloid κ m b) := by
  rintro x₀ ⟨hx₀S, m', hm'sing, hm'Map⟩
  rw [mem_singleton_iff] at hm'sing; subst hm'sing
  obtain ⟨_, b', hb'_supp⟩ := hm'Map
  have hinner0 := hsep x₀ hx₀S (m 0) (hm 0)
  have hinneri := hsep x₀ hx₀S (m i) (hm i)
  rw [real_inner_comm] at hinner0 hinneri
  have hd0_pos := one_sub_mul_inner_pos_of_inv_add_le hκ hε hinner0
  have hεk_pos : 0 < -ε * κ := by
    rw [show -ε * κ = ε * (-κ) by ring]; exact mul_pos hε (neg_pos.mpr hκ)
  have h1κ_pos : 0 < 1 - κ := by linarith
  have hlo : 1 / (1 - κ) ≤ discreteHyperboloid κ m b x₀ := by
    calc 1 / (1 - κ) ≤ 1 / (1 - κ * ⟪(m 0 : EuclideanSpace ℝ (Fin n)),
          (x₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ) :=
          div_le_div_of_nonneg_left zero_le_one hd0_pos (one_sub_mul_inner_le hκ (m 0) x₀)
      _ = hyperboloidRadius κ (m 0) (b 0) x₀ := by rw [hyperboloidRadius_def, hb0]
      _ ≤ discreteHyperboloid κ m b x₀ := le_discreteHyperboloid κ m b 0 x₀
  have hhi : discreteHyperboloid κ m b x₀ ≤ b' / (-ε * κ) := by
    rw [hb'_supp.2.1, hyperboloidRadius_def]
    exact div_le_div_of_nonneg_left hb'_supp.1.le hεk_pos (one_sub_mul_inner_ge_neg_mul hκ hinneri)
  have hb'_ge : (-κ * ε) / (1 - κ) ≤ b' := by
    have hdiv : 1 / (1 - κ) ≤ b' / (-ε * κ) := hlo.trans hhi
    rw [div_le_div_iff₀ h1κ_pos hεk_pos, one_mul] at hdiv
    rw [div_le_iff₀ h1κ_pos]; linarith
  have hbi_lt : b i < b' := hbi.trans_le hb'_ge
  obtain ⟨k, hk⟩ := exists_eq_discreteHyperboloid κ m b x₀
  have hk_supp : IsSupportingHyperboloid κ S (discreteHyperboloid κ m b) x₀ (m k) (b k) :=
    ⟨hb_pos k, hk, fun y _ ↦ le_discreteHyperboloid κ m b k y⟩
  have hki : k ≠ i := by
    rintro rfl
    have heq := supporting_b_eq hκ hε (hsep x₀ hx₀S (m k) (hm k)) hk_supp hb'_supp
    linarith
  exact ⟨hx₀S, m i, ⟨hm i, b', hb'_supp⟩, m k, ⟨hm k, b k, hk_supp⟩,
    fun hEq ↦ hki (hm_inj hEq.symm)⟩

/-- The default low-parameter vector belongs to `hyperboloidDiscreteSet` whenever `g` is
everywhere positive. -/
theorem mem_hyperboloidDiscreteSet_default {n l : ℕ} [NeZero l] {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hε : 0 < ε) {S Sstar : Set (UnitSphere n)} (hS : IsClosed S)
    (hS_null : sphereMeasure n (S \ interior S) = 0)
    (hsep : ∀ x ∈ S, ∀ m' ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {f : UnitSphere n → ℝ} {m : Fin l → UnitSphere n} (hm : ∀ i, m i ∈ Sstar)
    (hm_inj : Function.Injective m) {g : Fin l → ℝ} (hg : ∀ i, 0 < g i) :
    (fun i : Fin l ↦ if i = 0 then (1 : ℝ) else (-κ * ε) / (2 * (1 - κ))) ∈
      hyperboloidDiscreteSet κ σ α β S Sstar f m g := by
  classical
  let b : Fin l → ℝ := fun i ↦ if i = 0 then 1 else (-κ * ε) / (2 * (1 - κ))
  have hκ0 : κ < 0 := by linarith
  have h1κ_pos : 0 < 1 - κ := by linarith
  have hnum_pos : 0 < -κ * ε := mul_pos (neg_pos.mpr hκ0) hε
  have hb0 : b 0 = 1 := by simp [b]
  have hb_pos : ∀ i, 0 < b i := fun i ↦ by
    dsimp [b]; split_ifs
    · exact zero_lt_one
    · exact div_pos hnum_pos (by linarith)
  have hρ := isHyperboloidRefractor_discreteHyperboloid hκ0 hε hsep hm hb_pos
  refine ⟨hb0, hb_pos, fun i hi ↦ ?_⟩
  have hbi_lt : b i < (-κ * ε) / (1 - κ) := by
    simp only [b, hi, ↓reduceIte]
    rw [div_lt_div_iff₀ (by linarith : 0 < 2 * (1 - κ)) h1κ_pos]; nlinarith
  have hnull :
      sphereMeasure n (hyperboloidTraceMap κ S Sstar (discreteHyperboloid κ m b) {m i}) = 0 :=
    measure_mono_null (hyperboloidTraceMap_discreteHyperboloid_subset_singular_of_lt
      hκ0 hε hsep hm hm_inj hb0 hb_pos hbi_lt)
      (sphereMeasure_hyperboloidSingularSet_eq_zero hκ hε hS.isCompact hS_null hsep hρ)
  rw [hyperboloidRefractorMeasureVal_def, Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
  exact (hg i).le

/-- Nonemptiness of the admissible parameter set `hyperboloidDiscreteSet`. -/
theorem hyperboloidDiscreteSet_nonempty {n l : ℕ} [NeZero l] {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hε : 0 < ε) {S Sstar : Set (UnitSphere n)} (hS : IsClosed S)
    (hS_null : sphereMeasure n (S \ interior S) = 0)
    (hsep : ∀ x ∈ S, ∀ m' ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {f : UnitSphere n → ℝ} {m : Fin l → UnitSphere n} (hm : ∀ i, m i ∈ Sstar)
    (hm_inj : Function.Injective m) {g : Fin l → ℝ} (hg : ∀ i, 0 < g i) :
    (hyperboloidDiscreteSet κ σ α β S Sstar f m g).Nonempty :=
  ⟨_, mem_hyperboloidDiscreteSet_default hκ hε hS hS_null hsep hm hm_inj hg⟩

/-- Total refractor energy conservation identity summing `hyperboloidRefractorMeasureVal` over
all target directions `{m i}` of a discrete hyperboloid refractor. -/
theorem sum_hyperboloidRefractorMeasureVal_discreteHyperboloid {n l : ℕ} [NeZero l]
    {κ σ ε α β : ℝ} (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β = 1) {S Sstar : Set (UnitSphere n)} (hS : IsClosed S) (hSstar : IsClosed Sstar)
    (hS_null : sphereMeasure n (S \ interior S) = 0)
    (hsep : ∀ x ∈ S, ∀ m' ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {f : UnitSphere n → ℝ} (hf_int : IntegrableOn f S (sphereMeasure n))
    (hf_nn : ∀ x ∈ S, 0 ≤ f x) {m : Fin l → UnitSphere n} (hm : ∀ i, m i ∈ Sstar)
    (hm_inj : Function.Injective m) {b : Fin l → ℝ} (hb_pos : ∀ i, 0 < b i) :
    ∑ i : Fin l, hyperboloidRefractorMeasureVal κ σ α β S Sstar (discreteHyperboloid κ m b) f
        {m i} =
      ∫ x in S, f x * hyperboloidFresnelTransmit κ σ α β S Sstar (discreteHyperboloid κ m b) x
        ∂(sphereMeasure n) := by
  have hρ := isHyperboloidRefractor_discreteHyperboloid (by linarith) hε hsep hm hb_pos
  let G := hyperboloidRefractorMeasure hκ hε hS.isCompact hSstar hS_null hsep hρ σ α β f
  have hG_sing : ∀ i : Fin l, G {m i} = ENNReal.ofReal
      (hyperboloidRefractorMeasureVal κ σ α β S Sstar (discreteHyperboloid κ m b) f {m i}) :=
    fun i ↦ hyperboloidRefractorMeasure_eq_ofReal_val hκ hε hS.isCompact hSstar hS_null hsep hρ
      hσ hα hβ hαβ hf_int hf_nn (measurableSet_singleton (m i))
  have hG_union : G (⋃ i : Fin l, ({m i} : Set (UnitSphere n))) = ∑ i : Fin l, G {m i} := by
    rw [measure_iUnion (fun i j hij ↦ disjoint_singleton.mpr (fun h ↦ hij (hm_inj h)))
      (fun i ↦ measurableSet_singleton (m i)), tsum_fintype]
  have hG_range : G (⋃ i : Fin l, ({m i} : Set (UnitSphere n))) =
      ENNReal.ofReal (∫ x in S, f x *
        hyperboloidFresnelTransmit κ σ α β S Sstar (discreteHyperboloid κ m b) x
          ∂(sphereMeasure n)) := by
    have hmeas : MeasurableSet (⋃ i : Fin l, ({m i} : Set (UnitSphere n))) :=
      MeasurableSet.iUnion fun i ↦ measurableSet_singleton (m i)
    rw [hyperboloidRefractorMeasure_eq_ofReal_val hκ hε hS.isCompact hSstar hS_null hsep hρ
      hσ hα hβ hαβ hf_int hf_nn hmeas, hyperboloidRefractorMeasureVal_def,
      hyperboloidTraceMap_iUnion, discreteHyperboloid_traceMap_iUnion_eq hm hb_pos]
  have hsum_nn : ∀ i : Fin l, 0 ≤ hyperboloidRefractorMeasureVal κ σ α β S Sstar
      (discreteHyperboloid κ m b) f {m i} := fun i ↦
    hyperboloidRefractorMeasureVal_nonneg hκ hσ hε hα hβ hαβ hS.isCompact hsep hρ hf_nn {m i}
  have hint_nn : 0 ≤ ∫ x in S, f x *
      hyperboloidFresnelTransmit κ σ α β S Sstar (discreteHyperboloid κ m b) x
        ∂(sphereMeasure n) :=
    setIntegral_nonneg hS.measurableSet fun x hx ↦ mul_nonneg (hf_nn x hx)
      (hyperboloidFresnelTransmit_nonneg hκ hσ hε hα hβ hαβ hsep hρ hx)
  refine (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun i _ ↦ hsum_nn i) hint_nn).mp ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hsum_nn i), ← hG_range, hG_union]
  exact Finset.sum_congr rfl fun i _ ↦ (hG_sing i).symm

/-- Lower bound at the reference direction `m 0` and strict uniform upper bound on all other
coordinates `b i` (`i ≠ 0`) for any admissible parameter vector `b ∈ hyperboloidDiscreteSet`. -/
theorem hyperboloidDiscreteSet_coord_lt {n l : ℕ} [NeZero l] {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hS : IsClosed S) (hSstar : IsClosed Sstar)
    (hS_null : sphereMeasure n (S \ interior S) = 0)
    (hsep : ∀ x ∈ S, ∀ m' ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {f : UnitSphere n → ℝ} (hf_int : IntegrableOn f S (sphereMeasure n))
    (hf_nn : ∀ x ∈ S, 0 ≤ f x) {m : Fin l → UnitSphere n} (hm : ∀ i, m i ∈ Sstar)
    (hm_inj : Function.Injective m) {g : Fin l → ℝ} (hg : ∀ i, 0 < g i)
    (henergy : ∑ i : Fin l, g i ≤
      (1 - fresnelBoundLtNegOne κ σ ε) * (∫ x in S, f x ∂(sphereMeasure n)))
    {b : Fin l → ℝ} (hb : b ∈ hyperboloidDiscreteSet κ σ α β S Sstar f m g) :
    g 0 ≤ hyperboloidRefractorMeasureVal κ σ α β S Sstar (discreteHyperboloid κ m b) f {m 0} ∧
      ∀ i : Fin l, i ≠ 0 → b i < (1 - κ) / (-ε * κ) := by
  classical
  rcases hb with ⟨hb0, hb_pos, hble⟩
  have hκ0 : κ < 0 := by linarith
  have hρ := isHyperboloidRefractor_discreteHyperboloid hκ0 hε hsep hm hb_pos
  have hsum_eq := sum_hyperboloidRefractorMeasureVal_discreteHyperboloid hκ hσ hε hα hβ hαβ
    hS hSstar hS_null hsep hf_int hf_nn hm hm_inj hb_pos
  have htot_ge : (1 - fresnelBoundLtNegOne κ σ ε) * (∫ x in S, f x ∂(sphereMeasure n)) ≤
      ∑ i : Fin l, hyperboloidRefractorMeasureVal κ σ α β S Sstar (discreteHyperboloid κ m b) f
        {m i} := by
    rw [hsum_eq, ← integral_const_mul]
    refine setIntegral_mono_on (hf_int.const_mul _)
      (integrableOn_mul_hyperboloidFresnelTransmit hκ hσ hε hα hβ hαβ hS.isCompact hSstar
        hS_null hsep hρ hf_int) hS.measurableSet fun x hx ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (hyperboloidFresnelTransmit_mem_Icc hκ hσ hε hα hβ hαβ hsep hρ hx).1 (hf_nn x hx)
  have hsum_ge := henergy.trans htot_ge
  have hg0_le : g 0 ≤ hyperboloidRefractorMeasureVal κ σ α β S Sstar
      (discreteHyperboloid κ m b) f {m 0} := by
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ (0 : Fin l)),
      ← Finset.add_sum_erase Finset.univ (fun i ↦ hyperboloidRefractorMeasureVal κ σ α β S Sstar
        (discreteHyperboloid κ m b) f {m i}) (Finset.mem_univ (0 : Fin l))] at hsum_ge
    have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin l),
        hyperboloidRefractorMeasureVal κ σ α β S Sstar (discreteHyperboloid κ m b) f {m i} ≤
        ∑ i ∈ Finset.univ.erase (0 : Fin l), g i :=
      Finset.sum_le_sum fun i hi ↦ hble i (Finset.ne_of_mem_erase hi)
    linarith
  refine ⟨hg0_le, fun i hi ↦ ?_⟩
  have hnot_sub : ¬ (hyperboloidTraceMap κ S Sstar (discreteHyperboloid κ m b) {m 0} ⊆
      hyperboloidSingularSet κ S Sstar (discreteHyperboloid κ m b)) := by
    intro hsub
    have hnull := measure_mono_null hsub
      (sphereMeasure_hyperboloidSingularSet_eq_zero hκ hε hS.isCompact hS_null hsep hρ)
    have hzero : hyperboloidRefractorMeasureVal κ σ α β S Sstar (discreteHyperboloid κ m b) f
        {m 0} = 0 := by
      rw [hyperboloidRefractorMeasureVal_def, Measure.restrict_eq_zero.mpr hnull,
        integral_zero_measure]
    linarith [hg 0]
  obtain ⟨x₀, hx₀T, hx₀E⟩ := Set.not_subset.mp hnot_sub
  have hx₀S : x₀ ∈ S := hx₀T.1
  have hm0_map : m 0 ∈ hyperboloidRefractorMap κ S Sstar (discreteHyperboloid κ m b) x₀ :=
    ((hyperboloidTraceMap_singleton_iff _ _ _ _ _ _).mp hx₀T).2
  obtain ⟨k, hk⟩ := exists_eq_discreteHyperboloid κ m b x₀
  have hmk_map : m k ∈ hyperboloidRefractorMap κ S Sstar (discreteHyperboloid κ m b) x₀ :=
    ⟨hm k, b k, hb_pos k, hk, fun y _ ↦ le_discreteHyperboloid κ m b k y⟩
  have hk0 : k = 0 := by
    by_contra hkne; exact hx₀E ⟨hx₀S, m k, hmk_map, m 0, hm0_map, fun hEq ↦ hkne (hm_inj hEq)⟩
  subst hk0
  have hlt_rad : hyperboloidRadius κ (m i) (b i) x₀ < hyperboloidRadius κ (m 0) (b 0) x₀ := by
    refine lt_of_le_of_ne (hk ▸ le_discreteHyperboloid κ m b i x₀) fun heq ↦ ?_
    have hmi_map : m i ∈ hyperboloidRefractorMap κ S Sstar (discreteHyperboloid κ m b) x₀ :=
      ⟨hm i, b i, hb_pos i, hk.trans heq.symm, fun y _ ↦ le_discreteHyperboloid κ m b i y⟩
    exact hx₀E ⟨hx₀S, m i, hmi_map, m 0, hm0_map, fun hEq ↦ hi (hm_inj hEq)⟩
  have hinner0 := hsep x₀ hx₀S (m 0) (hm 0); have hinneri := hsep x₀ hx₀S (m i) (hm i)
  rw [real_inner_comm] at hinner0 hinneri
  have hd0_pos := one_sub_mul_inner_pos_of_inv_add_le hκ0 hε hinner0
  have hdi_pos := one_sub_mul_inner_pos_of_inv_add_le hκ0 hε hinneri
  have hεk_pos : 0 < -ε * κ := by
    rw [show -ε * κ = ε * (-κ) by ring]; exact mul_pos hε (neg_pos.mpr hκ0)
  rw [hyperboloidRadius_def, hyperboloidRadius_def, hb0, div_lt_div_iff₀ hdi_pos hd0_pos,
    one_mul] at hlt_rad
  exact ((lt_div_iff₀ hd0_pos).mpr hlt_rad).trans_le
    (div_le_div₀ (by linarith) (one_sub_mul_inner_le hκ0 (m i) x₀) hεk_pos
      (one_sub_mul_inner_ge_neg_mul hκ0 hinner0))

/-- Quantitative uniform Lipschitz bound for `b ↦ discreteHyperboloid κ m b` on `S`. -/
theorem dist_discreteHyperboloid_le {n l : ℕ} [NeZero l] {κ ε : ℝ} (hκ : κ < 0) (hε : 0 < ε)
    {S Sstar : Set (UnitSphere n)}
    (hsep : ∀ x ∈ S, ∀ m' ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {m : Fin l → UnitSphere n} (hm : ∀ i, m i ∈ Sstar) (b₁ b₂ : Fin l → ℝ)
    {x : UnitSphere n} (hx : x ∈ S) :
    |discreteHyperboloid κ m b₁ x - discreteHyperboloid κ m b₂ x| ≤ dist b₁ b₂ / (-κ * ε) := by
  have hεk_pos : 0 < -κ * ε := mul_pos (neg_pos.mpr hκ) hε
  have hsub : ∀ u v : Fin l → ℝ, discreteHyperboloid κ m u x - discreteHyperboloid κ m v x ≤
      dist u v / (-κ * ε) := fun u v ↦ by
    obtain ⟨i, hi⟩ := exists_eq_discreteHyperboloid κ m u x
    have hinner := hsep x hx (m i) (hm i); rw [real_inner_comm] at hinner
    have hden_ge : -κ * ε ≤ 1 - κ * ⟪(m i : EuclideanSpace ℝ (Fin n)),
        (x : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
      have h := one_sub_mul_inner_ge_neg_mul hκ hinner; linarith
    have hden_pos := lt_of_lt_of_le hεk_pos hden_ge
    calc discreteHyperboloid κ m u x - discreteHyperboloid κ m v x
        ≤ hyperboloidRadius κ (m i) (u i) x - hyperboloidRadius κ (m i) (v i) x := by
          rw [hi]; exact sub_le_sub_left (le_discreteHyperboloid κ m v i x) _
      _ = (u i - v i) / (1 - κ * ⟪(m i : EuclideanSpace ℝ (Fin n)),
          (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) := by
          rw [hyperboloidRadius_def, hyperboloidRadius_def, sub_div]
      _ ≤ |u i - v i| / (1 - κ * ⟪(m i : EuclideanSpace ℝ (Fin n)),
          (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) :=
          div_le_div_of_nonneg_right (le_abs_self _) hden_pos.le
      _ ≤ dist u v / (-κ * ε) :=
          div_le_div₀ dist_nonneg (by simpa [Real.dist_eq] using dist_le_pi_dist u v i)
            hεk_pos hden_ge
  rw [abs_le]
  exact ⟨by have h := hsub b₂ b₁; rw [dist_comm] at h; linarith, hsub b₁ b₂⟩

/-- Uniform convergence on `S` of discrete hyperboloid refractors along any convergent sequence of
parameter vectors. -/
theorem tendstoUniformlyOn_discreteHyperboloid {n l : ℕ} [NeZero l] {κ ε : ℝ}
    (hκ : κ < 0) (hε : 0 < ε) {S Sstar : Set (UnitSphere n)}
    (hsep : ∀ x ∈ S, ∀ m' ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {m : Fin l → UnitSphere n} (hm : ∀ i, m i ∈ Sstar)
    {bSeq : ℕ → Fin l → ℝ} {b₀ : Fin l → ℝ} (hb_lim : Tendsto bSeq atTop (𝓝 b₀)) :
    TendstoUniformlyOn (fun k ↦ discreteHyperboloid κ m (bSeq k))
      (discreteHyperboloid κ m b₀) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hεk_pos : 0 < -κ * ε := mul_pos (neg_pos.mpr hκ) hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hb_lim (δ * (-κ * ε)) (mul_pos hδ hεk_pos)
  refine eventually_atTop.mpr ⟨N, fun k hk x hx ↦ ?_⟩
  rw [Real.dist_eq]
  calc |discreteHyperboloid κ m b₀ x - discreteHyperboloid κ m (bSeq k) x|
      ≤ dist b₀ (bSeq k) / (-κ * ε) := dist_discreteHyperboloid_le hκ hε hsep hm b₀ (bSeq k) hx
    _ = dist (bSeq k) b₀ / (-κ * ε) := by rw [dist_comm]
    _ < (δ * (-κ * ε)) / (-κ * ε) := div_lt_div_of_pos_right (hN k hk) hεk_pos
    _ = δ := mul_div_cancel_right₀ δ hεk_pos.ne'

/-- Continuity of the discrete refractor measure `b ↦ G_{Γ(b)}({m i})` on the positive region
`R_τ = {b | b 0 = 1 ∧ ∀ j ≠ 0, 0 < b j ∧ b j ≤ τ}`. -/
theorem continuousOn_discreteHyperboloidMeasureVal {n l : ℕ} [NeZero l] {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hS : IsClosed S) (hSstar : IsClosed Sstar)
    (hS_null : sphereMeasure n (S \ interior S) = 0)
    (hsep : ∀ x ∈ S, ∀ m' ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {f : UnitSphere n → ℝ} (hf_int : IntegrableOn f S (sphereMeasure n))
    (hf_nn : ∀ x ∈ S, 0 ≤ f x) {m : Fin l → UnitSphere n} (hm : ∀ j, m j ∈ Sstar)
    (τ : ℝ) (i : Fin l) :
    ContinuousOn (fun b ↦ hyperboloidRefractorMeasureVal κ σ α β S Sstar
        (discreteHyperboloid κ m b) f {m i})
      {b : Fin l → ℝ | b 0 = 1 ∧ ∀ j, j ≠ 0 → 0 < b j ∧ b j ≤ τ} := by
  classical
  let R : Set (Fin l → ℝ) := {b | b 0 = 1 ∧ ∀ j, j ≠ 0 → 0 < b j ∧ b j ≤ τ}
  have hR_pos : ∀ b ∈ R, ∀ j, 0 < b j := fun b hb j ↦ by
    by_cases hj : j = 0
    · rw [hj, hb.1]; exact zero_lt_one
    · exact (hb.2 j hj).1
  let U : Set (UnitSphere n) :=
    ((Finset.univ.filter fun j : Fin l ↦ m j ≠ m i).image m : Set (UnitSphere n))ᶜ
  have hU_open : IsOpen U := (Finset.finite_toSet _).isClosed.isOpen_compl
  have hmi_U : m i ∈ U := by
    intro hmem
    rw [Finset.mem_coe, Finset.mem_image] at hmem
    obtain ⟨j, hj, hmj⟩ := hmem
    exact (Finset.mem_filter.mp hj).2 hmj
  have hU_eq : ∀ (b : Fin l → ℝ) (hb_pos : ∀ j, 0 < b j),
      hyperboloidRefractorMeasure hκ hε hS.isCompact hSstar hS_null hsep
        (isHyperboloidRefractor_discreteHyperboloid (by linarith) hε hsep hm hb_pos) σ α β f U =
      hyperboloidRefractorMeasure hκ hε hS.isCompact hSstar hS_null hsep
        (isHyperboloidRefractor_discreteHyperboloid (by linarith) hε hsep hm hb_pos) σ α β f
          {m i} := by
    intro b hb_pos
    let ρ := discreteHyperboloid κ m b
    have hρ := isHyperboloidRefractor_discreteHyperboloid (by linarith) hε hsep hm hb_pos
    refine le_antisymm ?_ (measure_mono (singleton_subset_iff.mpr hmi_U))
    rw [hyperboloidRefractorMeasure_apply hκ hε hS.isCompact hSstar hS_null hsep hρ σ α β f
        hU_open.measurableSet,
      hyperboloidRefractorMeasure_apply hκ hε hS.isCompact hSstar hS_null hsep hρ σ α β f
        (measurableSet_singleton (m i))]
    have hsub : hyperboloidTraceMap κ S Sstar ρ U ⊆
        hyperboloidTraceMap κ S Sstar ρ {m i} ∪ hyperboloidSingularSet κ S Sstar ρ := by
      intro x hx
      by_cases hxE : x ∈ hyperboloidSingularSet κ S Sstar ρ
      · exact Or.inr hxE
      · left
        obtain ⟨hxS, m', hm'U, hm'Map⟩ := hx
        obtain ⟨j, rfl⟩ := discreteHyperboloid_traceMap_subset_range hm hb_pos ⟨hxS, hxE⟩ hm'Map
        have hmj : m j = m i := by
          by_contra hne
          exact hm'U (Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩, rfl⟩))
        exact ⟨hxS, m i, rfl, hmj ▸ hm'Map⟩
    have hE_null := sphereMeasure_hyperboloidSingularSet_eq_zero hκ hε hS.isCompact hS_null hsep hρ
    have hres_le : (sphereMeasure n).restrict (hyperboloidTraceMap κ S Sstar ρ U) ≤
        (sphereMeasure n).restrict (hyperboloidTraceMap κ S Sstar ρ {m i}) := by
      refine (Measure.restrict_mono hsub le_rfl).trans (le_trans (Measure.restrict_union_le _ _) ?_)
      rw [Measure.restrict_eq_zero.mpr hE_null, add_zero]
    exact lintegral_mono' hres_le le_rfl
  intro b₀ hb₀
  rw [ContinuousWithinAt, Filter.tendsto_iff_seq_tendsto]
  intro bSeq hbSeq
  obtain ⟨hb_lim, hb_ev⟩ := tendsto_nhdsWithin_iff.mp hbSeq
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb_ev
  rw [← tendsto_add_atTop_iff_nat N]
  let bSeq' : ℕ → Fin l → ℝ := fun k ↦ bSeq (k + N)
  have hbSeq'_R : ∀ k, bSeq' k ∈ R := fun k ↦ hN (k + N) (Nat.le_add_left N k)
  have hbSeq'_lim : Tendsto bSeq' atTop (𝓝 b₀) := hb_lim.comp (tendsto_add_atTop_nat N)
  let ρSeq : ℕ → UnitSphere n → ℝ := fun k ↦ discreteHyperboloid κ m (bSeq' k)
  let ρ₀ : UnitSphere n → ℝ := discreteHyperboloid κ m b₀
  have hρSeq : ∀ k, IsHyperboloidRefractor κ S Sstar (ρSeq k) := fun k ↦
    isHyperboloidRefractor_discreteHyperboloid (by linarith) hε hsep hm (hR_pos _ (hbSeq'_R k))
  have hρ₀ : IsHyperboloidRefractor κ S Sstar ρ₀ :=
    isHyperboloidRefractor_discreteHyperboloid (by linarith) hε hsep hm (hR_pos _ hb₀)
  have hunif := tendstoUniformlyOn_discreteHyperboloid (by linarith) hε hsep hm hbSeq'_lim
  have hpt : ∀ x ∈ S, Tendsto (fun k ↦ ρSeq k x) atTop (𝓝 (ρ₀ x)) := fun x hx ↦ hunif.tendsto_at hx
  have hlimsup := limsup_hyperboloidRefractorMeasure_le hκ hσ hε hα hβ hαβ hS.isCompact hSstar
    hS_null hsep hρSeq hρ₀ hpt hf_int hf_nn (isCompact_singleton (x := m i))
  have hliminf := le_liminf_hyperboloidRefractorMeasure (α := α) (β := β) hκ hσ hε hS.isCompact
    hSstar hS_null hsep hρSeq hρ₀ hpt hf_int hf_nn hU_open
  rw [hU_eq b₀ (hR_pos _ hb₀)] at hliminf
  have hliminf' : hyperboloidRefractorMeasure hκ hε hS.isCompact hSstar hS_null hsep hρ₀
        σ α β f {m i} ≤
      Filter.liminf (fun k ↦ hyperboloidRefractorMeasure hκ hε hS.isCompact hSstar hS_null hsep
        (hρSeq k) σ α β f {m i}) atTop := by
    simpa only [hU_eq (bSeq' _) (hR_pos _ (hbSeq'_R _))] using hliminf
  have htend_enn : Tendsto (fun k ↦ hyperboloidRefractorMeasure hκ hε hS.isCompact hSstar hS_null
      hsep (hρSeq k) σ α β f {m i}) atTop
      (𝓝 (hyperboloidRefractorMeasure hκ hε hS.isCompact hSstar hS_null hsep hρ₀ σ α β f
        {m i})) := tendsto_of_le_liminf_of_limsup_le hliminf' hlimsup
  have : IsFiniteMeasure (hyperboloidRefractorMeasure hκ hε hS.isCompact hSstar hS_null
      hsep hρ₀ σ α β f) :=
    isFiniteMeasure_hyperboloidRefractorMeasure hκ hε hS.isCompact hSstar hS_null hsep hρ₀
      hσ hα hβ hαβ hf_int
  have htend_real := (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp htend_enn
  simpa only [Function.comp_def, hyperboloidRefractorMeasure_toReal_eq_val hκ hε hS.isCompact
    hSstar hS_null hsep _ hσ hα hβ hαβ hf_int hf_nn (measurableSet_singleton (m i))]
    using htend_real

end Papers.arxiv_2603_11092
