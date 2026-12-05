module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haokun Sui, Feida Jiang, "Far field refraction problem with loss of energy in negative
refractive index material", arXiv:2603.11092 (v1), https://arxiv.org/abs/2603.11092v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2603_11092.NegativeRefraction.EllipsoidMeasure

/-!
# Discrete Ellipsoid Refractors and Measure Continuity (`-1 < κ < 0`)

Formalization of discrete ellipsoid refractors, their trace partition properties, the admissible
parameter set `ellipsoidDiscreteSet` with its nonemptiness and coordinate lower bounds, uniform
convergence under parameter convergence, and continuity of the discrete refractor measure
`b ↦ G_{Γ(b)}({m i})` in Section 4.4 of Haokun Sui and Feida Jiang, *Far field refraction problem
with loss of energy in negative refractive index material* (`arXiv:2603.11092v1`).

## Main declarations

* **Separation and Dirac-measure helpers**: `hadm_of_add_eps`, `denom_ge_one_sub_sq`,
  `finset_sum_smul_dirac_apply`.
* **Discrete ellipsoid refractors**: `discreteEllipsoid`, `discreteEllipsoid_def`,
  `discreteEllipsoid_le`, `exists_eq_discreteEllipsoid`, `isEllipsoidRefractor_discreteEllipsoid`,
  `discreteEllipsoid_mem_traceMap_of_eq`, `discreteEllipsoid_traceMap_subset_range`,
  `discreteEllipsoid_traceMap_iUnion_eq`.
* **Admissible parameter set and continuity**: `ellipsoidDiscreteSet`,
  `ellipsoidDiscreteSet_nonempty`, `sum_discreteEllipsoidMeasureVal_eq`,
  `ellipsoidDiscreteSet_coord_gt`, `tendstoUniformlyOn_discreteEllipsoid`,
  `continuousOn_discreteEllipsoidMeasureVal`.

## Source correspondence

`manuscript.tex` (`arXiv:2603.11092v1`):
`\label{rem4.5}` (`(4.8)`), `\label{lem4.10}`
(`(4.9)`–`(4.13)`).

## Source notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

noncomputable section

namespace Papers.arxiv_2603_11092

/-! ### Separation, Denominator, and Atomic Measure Helpers -/

/-- Weakening `κ + ε ≤ ⟪x, m⟫_ℝ` with `0 < ε` to `κ ≤ ⟪x, m⟫_ℝ`. -/
theorem hadm_of_add_eps {n : ℕ} {κ ε : ℝ} (hε : 0 < ε) {S Sstar : Set (UnitSphere n)}
    (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ) :
    ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
  fun x hx m hm ↦ by linarith [hadm x hx m hm]

/-- Lower bound `1 - κ ^ 2 ≤ 1 - κ * ⟪m, x⟫_ℝ` for `κ < 0` and `κ ≤ ⟪x, m⟫_ℝ`. -/
theorem denom_ge_one_sub_sq {n : ℕ} {κ : ℝ} (hκ₂ : κ < 0) {x m : UnitSphere n}
    (hxm : κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ) :
    1 - κ ^ 2 ≤ 1 - κ * ⟪(m : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
  real_inner_comm (m : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) ▸
    one_sub_mul_inner_ge_sub_sq hκ₂ le_rfl (by simpa using hxm)

/-- Evaluation of a finite weighted sum of Dirac measures on a measurable set `ω`. -/
theorem finset_sum_smul_dirac_apply {n l : ℕ} (m : Fin l → UnitSphere n) (w : Fin l → ℝ≥0∞)
    {ω : Set (UnitSphere n)} (hω : MeasurableSet ω) :
    (∑ i : Fin l, w i • Measure.dirac (m i)) ω = ∑ i : Fin l, w i * ω.indicator 1 (m i) := by
  have hsum : ∀ s : Finset (Fin l), (∑ i ∈ s, w i • Measure.dirac (m i)) ω =
      ∑ i ∈ s, (w i • Measure.dirac (m i)) ω := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hω]

/-! ### Section 4.4: Discrete Ellipsoid Refractors and Admissible Parameter Set -/

/-- Discrete ellipsoid refractor `ρ(x) = min_{i : Fin l} b_i / (1 - κ ⟪m_i, x⟫_ℝ)` associated
with directions `m : Fin l → UnitSphere n` and positive parameters `b : Fin l → ℝ`. -/
def discreteEllipsoid {n l : ℕ} [NeZero l] (κ : ℝ) (m : Fin l → UnitSphere n) (b : Fin l → ℝ)
    (x : UnitSphere n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ellipsoidRadius κ (m i) (b i) x)

/-- Definitional unfolding of `discreteEllipsoid`. -/
theorem discreteEllipsoid_def {n l : ℕ} [NeZero l] (κ : ℝ) (m : Fin l → UnitSphere n)
    (b : Fin l → ℝ) (x : UnitSphere n) :
    discreteEllipsoid κ m b x =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ellipsoidRadius κ (m i) (b i) x) := rfl

/-- Pointwise upper bound `discreteEllipsoid κ m b x ≤ ellipsoidRadius κ (m i) (b i) x`. -/
theorem discreteEllipsoid_le {n l : ℕ} [NeZero l] (κ : ℝ) (m : Fin l → UnitSphere n)
    (b : Fin l → ℝ) (i : Fin l) (x : UnitSphere n) :
    discreteEllipsoid κ m b x ≤ ellipsoidRadius κ (m i) (b i) x :=
  Finset.inf'_le (fun j ↦ ellipsoidRadius κ (m j) (b j) x) (Finset.mem_univ i)

/-- At every `x`, `discreteEllipsoid κ m b x` attains `ellipsoidRadius κ (m i) (b i) x` for some
index `i : Fin l`. -/
theorem exists_eq_discreteEllipsoid {n l : ℕ} [NeZero l] (κ : ℝ) (m : Fin l → UnitSphere n)
    (b : Fin l → ℝ) (x : UnitSphere n) :
    ∃ i : Fin l, discreteEllipsoid κ m b x = ellipsoidRadius κ (m i) (b i) x := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j ↦ ellipsoidRadius κ (m j) (b j) x)
  exact ⟨i, hi⟩

/-- For `-1 < κ < 0`, positive parameters `b`, and directions `m` in `Sstar`, `discreteEllipsoid`
is an ellipsoid refractor on `S`. -/
theorem isEllipsoidRefractor_discreteEllipsoid {n l : ℕ} [NeZero l] {κ : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) {S Sstar : Set (UnitSphere n)} {m : Fin l → UnitSphere n} {b : Fin l → ℝ}
    (hm : ∀ i, m i ∈ Sstar) (hb : ∀ i, 0 < b i) :
    IsEllipsoidRefractor κ S Sstar (discreteEllipsoid κ m b) := by
  refine ⟨?_, fun x₀ _ ↦ ?_⟩
  · have hcont_fin : ∀ (s : Finset (Fin l)) (hs : s.Nonempty),
        Continuous (fun x ↦ s.inf' hs (fun i ↦ ellipsoidRadius κ (m i) (b i) x)) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton i => simpa using continuous_ellipsoidRadius hκ₁ hκ₂ (m i) (b i)
      | cons i s hi hs ih =>
        simpa [Finset.cons_eq_insert, Finset.inf'_insert hs] using
          (continuous_ellipsoidRadius hκ₁ hκ₂ (m i) (b i)).min ih
    exact (hcont_fin Finset.univ Finset.univ_nonempty).continuousOn
  · obtain ⟨i, hi⟩ := exists_eq_discreteEllipsoid κ m b x₀
    exact ⟨m i, hm i, b i, hb i, hi, fun x _ ↦ discreteEllipsoid_le κ m b i x⟩

/-- If `x ∈ S` achieves the discrete minimum at index `i`, then `x` lies in the trace set of
`{m i}`. -/
theorem discreteEllipsoid_mem_traceMap_of_eq {n l : ℕ} [NeZero l] {κ : ℝ}
    {S Sstar : Set (UnitSphere n)} {m : Fin l → UnitSphere n} {b : Fin l → ℝ}
    (hm : ∀ i, m i ∈ Sstar) (hb : ∀ i, 0 < b i) {i : Fin l} {x : UnitSphere n} (hx : x ∈ S)
    (heq : discreteEllipsoid κ m b x = ellipsoidRadius κ (m i) (b i) x) :
    x ∈ ellipsoidTraceMap κ S Sstar (discreteEllipsoid κ m b) {m i} :=
  ⟨hx, m i, Set.mem_singleton _, hm i, b i, hb i, heq, fun y _ ↦ discreteEllipsoid_le κ m b i y⟩

/-- For a discrete ellipsoid refractor, every nonsingular point in the trace of a set `F` has a
supporting direction among `{m i | i : Fin l} ∩ F`. -/
theorem discreteEllipsoid_traceMap_subset_range {n l : ℕ} [NeZero l] {κ : ℝ}
    {S Sstar : Set (UnitSphere n)} {m : Fin l → UnitSphere n} {b : Fin l → ℝ}
    (hm : ∀ i, m i ∈ Sstar) (hb : ∀ i, 0 < b i) (F : Set (UnitSphere n)) :
    ellipsoidTraceMap κ S Sstar (discreteEllipsoid κ m b) F ⊆
      ellipsoidTraceMap κ S Sstar (discreteEllipsoid κ m b) (F ∩ Set.range m) ∪
        ellipsoidSingularSet κ S Sstar (discreteEllipsoid κ m b) := by
  rintro x ⟨hxS, m', hm'F, hm'N⟩
  obtain ⟨i, hi⟩ := exists_eq_discreteEllipsoid κ m b x
  have hmiN : m i ∈ ellipsoidRefractorMap κ S Sstar (discreteEllipsoid κ m b) x :=
    ⟨hm i, b i, hb i, hi, fun y _ ↦ discreteEllipsoid_le κ m b i y⟩
  by_cases hEq : m' = m i
  · exact Or.inl ⟨hxS, m', ⟨hm'F, i, hEq.symm⟩, hm'N⟩
  · exact Or.inr ⟨hxS, m', hm'N, m i, hmiN, hEq⟩

/-- The trace sets of the singletons `{m i}` cover the entire domain `S`. -/
theorem discreteEllipsoid_traceMap_iUnion_eq {n l : ℕ} [NeZero l] {κ : ℝ}
    {S Sstar : Set (UnitSphere n)} {m : Fin l → UnitSphere n} {b : Fin l → ℝ}
    (hm : ∀ i, m i ∈ Sstar) (hb : ∀ i, 0 < b i) :
    ⋃ i : Fin l, ellipsoidTraceMap κ S Sstar (discreteEllipsoid κ m b) {m i} = S := by
  ext x; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨_, hx⟩ ↦ hx.1, fun hxS ↦ ?_⟩
  obtain ⟨i, hi⟩ := exists_eq_discreteEllipsoid κ m b x
  exact ⟨i, discreteEllipsoid_mem_traceMap_of_eq hm hb hxS hi⟩

/-- Admissible parameter set `W` for a discrete ellipsoid refractor: parameter vectors `b`
normalized by `b 0 = 1`, strictly positive, and satisfying `G_{Γ(b)}({m i}) ≤ g i` for `i ≠ 0`. -/
def ellipsoidDiscreteSet {n l : ℕ} [NeZero l] (κ σ α β : ℝ) (S Sstar : Set (UnitSphere n))
    (f : UnitSphere n → ℝ) (m : Fin l → UnitSphere n) (g : Fin l → ℝ) : Set (Fin l → ℝ) :=
  {b | b 0 = 1 ∧ (∀ i, 0 < b i) ∧
    ∀ i, i ≠ 0 → ellipsoidRefractorMeasureVal κ σ α β S Sstar (discreteEllipsoid κ m b) f {m i} ≤
      g i}

/-- Nonemptiness of `ellipsoidDiscreteSet`: setting `b 0 = 1` and `b i = 2 / (1 + κ)` for `i ≠ 0`
places every trace set `T(b, {m i})` (`i ≠ 0`) inside the singular set, giving `G(b, {m i}) = 0`.
-/
theorem ellipsoidDiscreteSet_nonempty {n l : ℕ} [NeZero l] {κ σ α β : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) {S Sstar : Set (UnitSphere n)} (hS : IsClosed S)
    (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S, ∀ m' ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {m : Fin l → UnitSphere n} (hm : ∀ i, m i ∈ Sstar) (hm_inj : Function.Injective m)
    {g : Fin l → ℝ} (hg : ∀ i, 0 < g i) (f : UnitSphere n → ℝ) :
    (fun i : Fin l ↦ if i = 0 then (1 : ℝ) else 2 / (1 + κ)) ∈
      ellipsoidDiscreteSet κ σ α β S Sstar f m g := by
  let b : Fin l → ℝ := fun i ↦ if i = 0 then 1 else 2 / (1 + κ)
  have h1k : 0 < 1 + κ := by linarith
  have hb_pos : ∀ i, 0 < b i := fun i ↦ by
    dsimp only [b]; split_ifs
    · exact zero_lt_one
    · exact div_pos two_pos h1k
  have hρ := isEllipsoidRefractor_discreteEllipsoid hκ₁ hκ₂ (S := S) hm hb_pos
  refine ⟨by simp, hb_pos, fun i hi0 ↦ ?_⟩
  have hsub : ellipsoidTraceMap κ S Sstar (discreteEllipsoid κ m b) {m i} ⊆
      ellipsoidSingularSet κ S Sstar (discreteEllipsoid κ m b) := by
    rintro x₀ ⟨hx₀S, m', hm'eq, hm'N⟩
    rw [Set.mem_singleton_iff] at hm'eq; subst hm'eq
    obtain ⟨j, hj⟩ := exists_eq_discreteEllipsoid κ m b x₀
    have hmjN : m j ∈ ellipsoidRefractorMap κ S Sstar (discreteEllipsoid κ m b) x₀ :=
      ⟨hm j, b j, hb_pos j, hj, fun y _ ↦ discreteEllipsoid_le κ m b j y⟩
    have hji : j ≠ i := by
      intro hEq; subst hEq
      have hle0 := hj ▸ discreteEllipsoid_le κ m b 0 x₀
      have hsq_pos : 0 < 1 - κ ^ 2 := by nlinarith
      have h1 : (2 / (1 + κ)) / (1 - κ) ≤ ellipsoidRadius κ (m j) (b j) x₀ := by
        rw [ellipsoidRadius_def, show b j = 2 / (1 + κ) from ite_eq_right hi0]
        exact div_le_div_of_nonneg_left (div_pos two_pos h1k).le
          (one_sub_mul_inner_pos_of_neg_one_lt_unit hκ₁ hκ₂ (m j) x₀)
          (one_sub_mul_inner_le hκ₂ (m j) x₀)
      have h2 : ellipsoidRadius κ (m 0) (b 0) x₀ ≤ 1 / (1 - κ ^ 2) := by
        rw [ellipsoidRadius_def, show b 0 = 1 from ite_eq_left rfl]
        exact div_le_div_of_nonneg_left zero_le_one hsq_pos
          (denom_ge_one_sub_sq hκ₂ (hadm x₀ hx₀S (m 0) (hm 0)))
      have h3 : (2 / (1 + κ)) / (1 - κ) = 2 / (1 - κ ^ 2) := by
        have h1m : 1 - κ ≠ 0 := by linarith
        have h1p : 1 + κ ≠ 0 := by linarith
        field_simp; ring
      have := (div_le_div_iff_of_pos_right hsq_pos).mp (h3 ▸ h1.trans (hle0.trans h2))
      linarith
    exact ⟨hx₀S, m i, hm'N, m j, hmjN, fun heq ↦ hji (hm_inj heq.symm)⟩
  rw [ellipsoidRefractorMeasureVal_eq_zero_of_subset_singular σ α β hκ₁ hκ₂ hS hbd hadm hρ f hsub]
  exact (hg i).le

/-- Total discrete refractor energy identity: summing `G_{Γ(b)}({m i})` over `i : Fin l` equals
the full integral `∫ x in S, f x * t_{Γ(b)}(x) ∂(sphereMeasure n)`. -/
theorem sum_discreteEllipsoidMeasureVal_eq {n l : ℕ} [NeZero l] {κ σ α β : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hS : IsClosed S) (hSstar : IsClosed Sstar)
    (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S, ∀ m' ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {m : Fin l → UnitSphere n} (hm : ∀ i, m i ∈ Sstar) (hm_inj : Function.Injective m)
    {b : Fin l → ℝ} (hb : ∀ i, 0 < b i) {f : UnitSphere n → ℝ} (hf_nonneg : ∀ x ∈ S, 0 ≤ f x)
    (hf_int : IntegrableOn f S (sphereMeasure n)) :
    ∑ i : Fin l, ellipsoidRefractorMeasureVal κ σ α β S Sstar (discreteEllipsoid κ m b) f {m i} =
      ∫ x in S, f x * ellipsoidFresnelTransmit κ σ α β S Sstar (discreteEllipsoid κ m b) x
        ∂(sphereMeasure n) := by
  have hρ := isEllipsoidRefractor_discreteEllipsoid hκ₁ hκ₂ (S := S) hm hb
  let G := ellipsoidRefractorMeasure κ σ α β S Sstar (discreteEllipsoid κ m b) f
    hκ₁ hκ₂ hS.isCompact hSstar hbd hadm hρ
  have hG_fin : IsFiniteMeasure G :=
    isFiniteMeasure_ellipsoidRefractorMeasure hκ₁ hκ₂ hσ hα hβ hαβ hS.isCompact hSstar hbd hadm
      hρ hf_int
  have hsum_enn : ∑ i : Fin l, G {m i} = G (⋃ i : Fin l, {m i}) := by
    have hunion : (⋃ i : Fin l, ({m i} : Set (UnitSphere n))) =
        ⋃ i ∈ (Finset.univ : Finset (Fin l)), {m i} := by simp
    rw [hunion, measure_biUnion_finset
      (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr (fun h ↦ hij (hm_inj h)))
      (fun _ _ ↦ measurableSet_singleton _)]
  have hG_iUnion : G (⋃ i : Fin l, {m i}) = ENNReal.ofReal (∫ x in S, f x *
      ellipsoidFresnelTransmit κ σ α β S Sstar (discreteEllipsoid κ m b) x ∂(sphereMeasure n)) := by
    rw [ellipsoidRefractorMeasure_eq_ofReal hκ₁ hκ₂ hσ hα hβ hαβ hS.isCompact hSstar hbd hadm hρ
        hf_nonneg hf_int (MeasurableSet.iUnion fun _ ↦ measurableSet_singleton _),
      ellipsoidRefractorMeasureVal_def, ellipsoidTraceMap_iUnion,
      discreteEllipsoid_traceMap_iUnion_eq hm hb]
  have hS_nn : 0 ≤ ∫ x in S, f x *
      ellipsoidFresnelTransmit κ σ α β S Sstar (discreteEllipsoid κ m b) x ∂(sphereMeasure n) := by
    have h := ellipsoidRefractorMeasureVal_nonneg hκ₁ hκ₂ hσ hα hβ hαβ hS hadm hρ hf_nonneg
      (⋃ i : Fin l, {m i})
    rwa [ellipsoidRefractorMeasureVal_def, ellipsoidTraceMap_iUnion,
      discreteEllipsoid_traceMap_iUnion_eq hm hb] at h
  calc ∑ i : Fin l, ellipsoidRefractorMeasureVal κ σ α β S Sstar (discreteEllipsoid κ m b) f {m i}
      = ∑ i : Fin l, (G {m i}).toReal := Finset.sum_congr rfl fun i _ ↦
          (ellipsoidRefractorMeasure_toReal_eq hκ₁ hκ₂ hσ hα hβ hαβ hS.isCompact hSstar hbd hadm
            hρ hf_nonneg hf_int (measurableSet_singleton _)).symm
    _ = (∑ i : Fin l, G {m i}).toReal := (ENNReal.toReal_sum fun i _ ↦ measure_ne_top G _).symm
    _ = (G (⋃ i : Fin l, {m i})).toReal := by rw [hsum_enn]
    _ = ∫ x in S, f x * ellipsoidFresnelTransmit κ σ α β S Sstar (discreteEllipsoid κ m b) x
          ∂(sphereMeasure n) := by rw [hG_iUnion, ENNReal.toReal_ofReal hS_nn]

/-- Uniform lower bound on the parameter coordinates of `ellipsoidDiscreteSet`: every `b ∈ W`
satisfies `g 0 ≤ G(b, {m 0})` and `1 + κ < b i` for all `i ≠ 0`. -/
theorem ellipsoidDiscreteSet_coord_gt {n l : ℕ} [NeZero l] {κ σ ε α β : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) (hε : 0 < ε) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hS : IsClosed S) (hSstar : IsClosed Sstar)
    (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S, ∀ m' ∈ Sstar,
      κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {m : Fin l → UnitSphere n} (hm : ∀ i, m i ∈ Sstar) (hm_inj : Function.Injective m)
    {g : Fin l → ℝ} (hg : ∀ i, 0 < g i) {f : UnitSphere n → ℝ} (hf_nonneg : ∀ x ∈ S, 0 ≤ f x)
    (hf_int : IntegrableOn f S (sphereMeasure n))
    (henergy : ∑ i : Fin l, g i ≤
      (1 - fresnelBoundNegOneLt κ σ ε) * ∫ x in S, f x ∂(sphereMeasure n))
    {b : Fin l → ℝ} (hb_mem : b ∈ ellipsoidDiscreteSet κ σ α β S Sstar f m g) :
    g 0 ≤ ellipsoidRefractorMeasureVal κ σ α β S Sstar (discreteEllipsoid κ m b) f {m 0} ∧
      ∀ i : Fin l, i ≠ 0 → 1 + κ < b i := by
  obtain ⟨hb0, hb_pos, hble⟩ := hb_mem
  have hadm₀ := hadm_of_add_eps hε hadm
  have hρ := isEllipsoidRefractor_discreteEllipsoid hκ₁ hκ₂ (S := S) hm hb_pos
  have hsum_eq := sum_discreteEllipsoidMeasureVal_eq hκ₁ hκ₂ hσ hα hβ hαβ hS hSstar hbd hadm₀
    hm hm_inj hb_pos hf_nonneg hf_int
  have hbounds := ellipsoidFresnel_bounds hκ₁ hκ₂ hε hσ hα hβ hαβ hadm hρ
  have htotal_ge : (1 - fresnelBoundNegOneLt κ σ ε) * ∫ x in S, f x ∂(sphereMeasure n) ≤
      ∫ x in S, f x * ellipsoidFresnelTransmit κ σ α β S Sstar (discreteEllipsoid κ m b) x
        ∂(sphereMeasure n) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hf_int.const_mul _)
      (integrableOn_mul_ellipsoidFresnelTransmit hκ₁ hκ₂ hσ hα hβ hαβ hS.isCompact hSstar hbd
        hadm₀ hρ hf_int) ?_
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    exact (mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_left (hbounds.2.2 x hx).2.1 (hf_nonneg x hx))
  have hg0_le :
      g 0 ≤ ellipsoidRefractorMeasureVal κ σ α β S Sstar (discreteEllipsoid κ m b) f {m 0} := by
    have hsum_le : ∑ i : Fin l, g i ≤ ∑ i : Fin l,
        ellipsoidRefractorMeasureVal κ σ α β S Sstar (discreteEllipsoid κ m b) f {m i} :=
      henergy.trans (htotal_ge.trans_eq hsum_eq.symm)
    have hsplit_g := Finset.add_sum_erase Finset.univ g (Finset.mem_univ (0 : Fin l))
    have hsplit_G := Finset.add_sum_erase Finset.univ
      (fun i ↦ ellipsoidRefractorMeasureVal κ σ α β S Sstar (discreteEllipsoid κ m b) f {m i})
      (Finset.mem_univ (0 : Fin l))
    have herase : ∑ i ∈ Finset.univ.erase (0 : Fin l),
        ellipsoidRefractorMeasureVal κ σ α β S Sstar (discreteEllipsoid κ m b) f {m i} ≤
        ∑ i ∈ Finset.univ.erase (0 : Fin l), g i :=
      Finset.sum_le_sum fun i hi ↦ hble i (Finset.ne_of_mem_erase hi)
    linarith
  refine ⟨hg0_le, fun i hi0 ↦ ?_⟩
  have hnot_sub : ¬ ellipsoidTraceMap κ S Sstar (discreteEllipsoid κ m b) {m 0} ⊆
      ellipsoidSingularSet κ S Sstar (discreteEllipsoid κ m b) := fun hsub ↦ by
    have hzero := ellipsoidRefractorMeasureVal_eq_zero_of_subset_singular σ α β hκ₁ hκ₂ hS hbd
      hadm₀ hρ f hsub
    linarith [hg 0]
  obtain ⟨x₀, hx₀T, hx₀E⟩ := Set.not_subset.mp hnot_sub
  obtain ⟨j, hj⟩ := exists_eq_discreteEllipsoid κ m b x₀
  have hmjN : m j ∈ ellipsoidRefractorMap κ S Sstar (discreteEllipsoid κ m b) x₀ :=
    ⟨hm j, b j, hb_pos j, hj, fun y _ ↦ discreteEllipsoid_le κ m b j y⟩
  have hm0N : m 0 ∈ ellipsoidRefractorMap κ S Sstar (discreteEllipsoid κ m b) x₀ := by
    obtain ⟨_, m', hm'eq, hm'N⟩ := hx₀T; rw [Set.mem_singleton_iff] at hm'eq; exact hm'eq ▸ hm'N
  have hj0 : j = 0 := by
    by_contra hne; exact hx₀E ⟨hx₀T.1, m j, hmjN, m 0, hm0N, fun heq ↦ hne (hm_inj heq)⟩
  have hρ0 : discreteEllipsoid κ m b x₀ = ellipsoidRadius κ (m 0) 1 x₀ := by rw [hj, hj0, hb0]
  have hlt : ellipsoidRadius κ (m 0) 1 x₀ < ellipsoidRadius κ (m i) (b i) x₀ := by
    refine lt_of_le_of_ne (hρ0 ▸ discreteEllipsoid_le κ m b i x₀) fun heq ↦ ?_
    have hmiN : m i ∈ ellipsoidRefractorMap κ S Sstar (discreteEllipsoid κ m b) x₀ :=
      ⟨hm i, b i, hb_pos i, hρ0.trans heq, fun y _ ↦ discreteEllipsoid_le κ m b i y⟩
    exact hx₀E ⟨hx₀T.1, m i, hmiN, m 0, hm0N, fun hmeq ↦ hi0 (hm_inj hmeq)⟩
  rw [ellipsoidRadius_def, ellipsoidRadius_def] at hlt
  have hd0_pos := one_sub_mul_inner_pos_of_neg_one_lt_unit hκ₁ hκ₂ (m 0) x₀
  have hdi_pos := one_sub_mul_inner_pos_of_neg_one_lt_unit hκ₁ hκ₂ (m i) x₀
  have hbi_gt : (1 - κ * ⟪(m i : EuclideanSpace ℝ (Fin n)), (x₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ) /
      (1 - κ * ⟪(m 0 : EuclideanSpace ℝ (Fin n)), (x₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ) < b i := by
    rw [div_lt_iff₀ hd0_pos]
    linarith [(div_lt_div_iff₀ hd0_pos hdi_pos).mp hlt]
  have hratio : 1 + κ ≤ (1 - κ * ⟪(m i : EuclideanSpace ℝ (Fin n)),
      (x₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ) /
      (1 - κ * ⟪(m 0 : EuclideanSpace ℝ (Fin n)), (x₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ) := by
    have h1 := div_le_div₀ hdi_pos.le (denom_ge_one_sub_sq hκ₂ (hadm₀ x₀ hx₀T.1 (m i) (hm i)))
      hd0_pos (one_sub_mul_inner_le hκ₂ (m 0) x₀)
    have h2 : (1 - κ ^ 2) / (1 - κ) = 1 + κ := by
      have : 1 - κ ≠ 0 := by linarith
      field_simp; ring
    exact h2 ▸ h1
  exact hratio.trans_lt hbi_gt

/-- Uniform convergence of discrete ellipsoid refractors on `S` when their parameter vectors
converge in `Fin l → ℝ`. -/
theorem tendstoUniformlyOn_discreteEllipsoid {n l : ℕ} [NeZero l] {κ : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) {S Sstar : Set (UnitSphere n)} (hadm : ∀ x ∈ S, ∀ m' ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {m : Fin l → UnitSphere n} (hm : ∀ i, m i ∈ Sstar) {b_seq : ℕ → Fin l → ℝ} {b₀ : Fin l → ℝ}
    (hb_tend : Tendsto b_seq atTop (𝓝 b₀)) :
    TendstoUniformlyOn (fun k ↦ discreteEllipsoid κ m (b_seq k))
      (discreteEllipsoid κ m b₀) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hsq_pos : 0 < 1 - κ ^ 2 := by nlinarith
  have hstep : ∀ k, ∀ x ∈ S, |discreteEllipsoid κ m (b_seq k) x - discreteEllipsoid κ m b₀ x| ≤
      dist (b_seq k) b₀ / (1 - κ ^ 2) := by
    intro k x hx
    have hhalf : ∀ a₁ a₂ : Fin l → ℝ, discreteEllipsoid κ m a₁ x - discreteEllipsoid κ m a₂ x ≤
        dist a₁ a₂ / (1 - κ ^ 2) := fun a₁ a₂ ↦ by
      obtain ⟨i, hi⟩ := exists_eq_discreteEllipsoid κ m a₂ x
      calc discreteEllipsoid κ m a₁ x - discreteEllipsoid κ m a₂ x
          ≤ ellipsoidRadius κ (m i) (a₁ i) x - ellipsoidRadius κ (m i) (a₂ i) x := by
            rw [hi]; exact sub_le_sub_right (discreteEllipsoid_le κ m a₁ i x) _
        _ = (a₁ i - a₂ i) / (1 - κ * ⟪(m i : EuclideanSpace ℝ (Fin n)),
              (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) := by
            rw [ellipsoidRadius_def, ellipsoidRadius_def, sub_div]
        _ ≤ |a₁ i - a₂ i| / (1 - κ * ⟪(m i : EuclideanSpace ℝ (Fin n)),
              (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) :=
            div_le_div_of_nonneg_right (le_abs_self _)
              (one_sub_mul_inner_pos_of_neg_one_lt_unit hκ₁ hκ₂ (m i) x).le
        _ ≤ dist a₁ a₂ / (1 - κ ^ 2) :=
            div_le_div₀ dist_nonneg (Real.dist_eq .. ▸ dist_le_pi_dist a₁ a₂ i) hsq_pos
              (denom_ge_one_sub_sq hκ₂ (hadm x hx (m i) (hm i)))
    rw [abs_sub_le_iff]
    exact ⟨hhalf (b_seq k) b₀, (hhalf b₀ (b_seq k)).trans_eq (by rw [dist_comm])⟩
  have hev := (Metric.tendsto_atTop.mp hb_tend) (δ * (1 - κ ^ 2)) (mul_pos hδ hsq_pos)
  filter_upwards [Filter.eventually_atTop.mpr hev] with k hk x hx
  rw [Real.dist_eq, abs_sub_comm]
  exact (hstep k x hx).trans_lt ((div_lt_iff₀ hsq_pos).mpr hk)

/-- Continuity of the discrete refractor measure `b ↦ G_{Γ(b)}({m i})` on the region
`R_τ = {b | b 0 = 1 ∧ ∀ j ≠ 0, τ < b j}` for any `τ > 0`. -/
theorem continuousOn_discreteEllipsoidMeasureVal {n l : ℕ} [NeZero l] {κ σ α β τ : ℝ}
    (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    (hτ : 0 < τ) {S Sstar : Set (UnitSphere n)} (hS : IsClosed S) (hSstar : IsClosed Sstar)
    (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S, ∀ m' ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m' : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {m : Fin l → UnitSphere n} (hm : ∀ i, m i ∈ Sstar)
    {f : UnitSphere n → ℝ} (hf_nonneg : ∀ x ∈ S, 0 ≤ f x)
    (hf_int : IntegrableOn f S (sphereMeasure n)) (i : Fin l) :
    ContinuousOn (fun b : Fin l → ℝ ↦
        ellipsoidRefractorMeasureVal κ σ α β S Sstar (discreteEllipsoid κ m b) f {m i})
      {b : Fin l → ℝ | b 0 = 1 ∧ ∀ j, j ≠ 0 → τ < b j} := by
  classical
  let Rτ : Set (Fin l → ℝ) := {b : Fin l → ℝ | b 0 = 1 ∧ ∀ j, j ≠ 0 → τ < b j}
  let φ : (Fin l → ℝ) → ℝ := fun b ↦
    ellipsoidRefractorMeasureVal κ σ α β S Sstar (discreteEllipsoid κ m b) f {m i}
  have hpos_R : ∀ b ∈ Rτ, ∀ j, 0 < b j := fun b hb j ↦ by
    by_cases hj : j = 0
    · subst hj; linarith [hb.1]
    · exact hτ.trans (hb.2 j hj)
  let G : Set (UnitSphere n) :=
    ((Finset.univ.filter fun j : Fin l ↦ m j ≠ m i).image m : Set (UnitSphere n))ᶜ
  have hG_open : IsOpen G := (Finset.finite_toSet _).isClosed.isOpen_compl
  have hmi_G : m i ∈ G := by
    intro hmem
    rw [Finset.mem_coe, Finset.mem_image] at hmem
    obtain ⟨j, hj, hmj⟩ := hmem
    exact (Finset.mem_filter.mp hj).2 hmj
  have hG_eq : ∀ b ∈ Rτ,
      ellipsoidRefractorMeasureVal κ σ α β S Sstar (discreteEllipsoid κ m b) f G = φ b := by
    intro b hb
    have hρ := isEllipsoidRefractor_discreteEllipsoid hκ₁ hκ₂ (S := S) hm (hpos_R b hb)
    have hE_null := sphereMeasure_ellipsoidSingularSet_eq_zero hκ₁ hκ₂ hS.isCompact hbd hadm hρ
    have hsub2 : ellipsoidTraceMap κ S Sstar (discreteEllipsoid κ m b) G ⊆
        ellipsoidTraceMap κ S Sstar (discreteEllipsoid κ m b) {m i} ∪
          ellipsoidSingularSet κ S Sstar (discreteEllipsoid κ m b) := fun x hx ↦ by
      rcases discreteEllipsoid_traceMap_subset_range hm (hpos_R b hb) G hx with
        ⟨hxS, m', ⟨hm'G, j, rfl⟩, hm'N⟩ | hxE
      · have hmj : m j = m i := by
          by_contra hne
          exact hm'G (Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩, rfl⟩))
        exact Or.inl ⟨hxS, m j, Set.mem_singleton_iff.mpr hmj, hm'N⟩
      · exact Or.inr hxE
    have hae : ellipsoidTraceMap κ S Sstar (discreteEllipsoid κ m b) G =ᵐ[sphereMeasure n]
        ellipsoidTraceMap κ S Sstar (discreteEllipsoid κ m b) {m i} := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun x ⟨hxG, hxnot⟩ ↦ (hsub2 hxG).resolve_left hxnot) hE_null,
        measure_mono_null (fun x ⟨⟨hxS, m', hm'eq, hm'N⟩, hxnot⟩ ↦
          hxnot ⟨hxS, m', (Set.mem_singleton_iff.mp hm'eq) ▸ hmi_G, hm'N⟩) measure_empty⟩
    simp only [φ, ellipsoidRefractorMeasureVal_def, Measure.restrict_congr_set hae]
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_seqContinuous.mpr fun u b₀ hu ↦ ?_
  have htend_unif := tendstoUniformlyOn_discreteEllipsoid hκ₁ hκ₂ hadm hm
    (continuous_subtype_val.continuousAt.tendsto.comp hu)
  have hbound : ∀ k, ∀ x ∈ S, min 1 τ / (1 - κ) ≤ discreteEllipsoid κ m (u k) x := fun k x _ ↦ by
    obtain ⟨j, hj⟩ := exists_eq_discreteEllipsoid κ m (u k) x
    rw [hj, ellipsoidRadius_def]
    have hbj : min 1 τ ≤ (u k : Fin l → ℝ) j := by
      by_cases hj0 : j = 0
      · subst hj0; rw [(u k).2.1]; exact min_le_left _ _
      · exact (min_le_right _ _).trans ((u k).2.2 j hj0).le
    exact div_le_div₀ ((lt_min zero_lt_one hτ).le.trans hbj) hbj
      (one_sub_mul_inner_pos_of_neg_one_lt_unit hκ₁ hκ₂ (m j) x) (one_sub_mul_inner_le hκ₂ (m j) x)
  have hrefr : ∀ k, IsEllipsoidRefractor κ S Sstar (discreteEllipsoid κ m (u k)) :=
    fun k ↦ isEllipsoidRefractor_discreteEllipsoid hκ₁ hκ₂ hm (hpos_R (u k) (u k).2)
  have hls := limsup_ellipsoidRefractorMeasureVal_le_of_isCompact hκ₁ hκ₂ hσ hα hβ hαβ hS hSstar
    hbd hadm isCompact_singleton (Set.singleton_subset_iff.mpr (hm i))
    (div_pos (lt_min zero_lt_one hτ) (by linarith)) hbound hrefr htend_unif hf_nonneg hf_int
  have hli := ellipsoidRefractorMeasureVal_le_liminf_of_isOpen hκ₁ hκ₂ hσ hα hβ hαβ hS hSstar
    hbd hadm hG_open (div_pos (lt_min zero_lt_one hτ) (by linarith)) hbound hrefr htend_unif
    hf_nonneg hf_int
  rw [hG_eq b₀.1 b₀.2, show (fun k ↦ ENNReal.ofReal (ellipsoidRefractorMeasureVal κ σ α β S Sstar
      (discreteEllipsoid κ m (u k)) f G)) = fun k ↦ ENNReal.ofReal (φ (u k)) from
      funext fun k ↦ by rw [hG_eq (u k).1 (u k).2]] at hli
  have henn := tendsto_of_le_liminf_of_limsup_le hli hls
  have hnn : ∀ k, 0 ≤ φ (u k) := fun k ↦
    ellipsoidRefractorMeasureVal_nonneg hκ₁ hκ₂ hσ hα hβ hαβ hS hadm (hrefr k) hf_nonneg _
  have hnn₀ : 0 ≤ φ b₀ := ellipsoidRefractorMeasureVal_nonneg hκ₁ hκ₂ hσ hα hβ hαβ hS hadm
    (isEllipsoidRefractor_discreteEllipsoid hκ₁ hκ₂ hm (hpos_R b₀.1 b₀.2)) hf_nonneg _
  simpa [Function.comp_def, ENNReal.toReal_ofReal (hnn _), ENNReal.toReal_ofReal hnn₀] using
    (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp henn

end Papers.arxiv_2603_11092
