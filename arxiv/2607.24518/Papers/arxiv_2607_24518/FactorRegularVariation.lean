module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Ghita, Dhruv Desai, Jake Goldberg,
   Roman Yokunda Enzmann, "Low-Rank Dependence Decomposition via Accelerated Symmetric
   Non-negative Matrix Factorization", arXiv:2607.24518 (v1), https://arxiv.org/abs/2607.24518.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2607_24518.VagueConvergence

/-!
# Multivariate Regular Variation and Linear Factor Model Propagation

Formalizes multivariate regular variation $\bm{X} \in RV_+^n(\alpha)$, its characterization via
vague convergence on the punctured positive orthant, closure under non-negative scalar
multiplication and independent summation, rank-one scalar loadings, and linear factor model
propagation $\bm{X} = A \bm{Z}$ from Section 3.2 and Appendix A of Lavinia Ghita, Dhruv Desai,
Jake Goldberg, and Roman Yokunda Enzmann, *"Low-Rank Dependence Decomposition via Accelerated
Symmetric Non-negative Matrix Factorization"* (`arXiv:2607.24518v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.24518».empiricalScaledMeasure`,
  `Papers.«arxiv-2607.24518».IsMultivariateRegularlyVarying`,
  `Papers.«arxiv-2607.24518».IsMultivariateRegularlyVarying.tendsto_angularTailMeasure`,
  `Papers.«arxiv-2607.24518».isMultivariateRegularlyVarying_iff_tendstoVaguely`,
  `Papers.«arxiv-2607.24518».IsMultivariateRegularlyVarying.tendstoVaguely`:
  multivariate regular variation predicate and vague-convergence equivalence.
* `Papers.«arxiv-2607.24518».isMultivariateRegularlyVarying_zero`,
  `Papers.«arxiv-2607.24518».isMultivariateRegularlyVarying_smul`,
  `Papers.«arxiv-2607.24518».isMultivariateRegularlyVarying_add`,
  `Papers.«arxiv-2607.24518».isMultivariateRegularlyVarying_scalar_smul`,
  `Papers.«arxiv-2607.24518».eq_angularMeasure_scalar_smul`: algebraic closure laws and rank-one
  angular measure uniqueness.
* `Papers.«arxiv-2607.24518».factorColLp`, `Papers.«arxiv-2607.24518».factorAngularMeasure`,
  `Papers.«arxiv-2607.24518».factorAngularMeasure_univ_real`,
  `Papers.«arxiv-2607.24518».isMultivariateRegularlyVarying_factorModel`: discrete factor angular
  measure and linear factor model propagation.

## Source correspondence

* Section 3.2 (`\label{regvar}`, `\label{max_regvar}`, lines 339–360): multivariate regular
  variation.
* Appendix A (`\label{proofs}`, `\label{prop:sum}`, `\label{prop:prod}`, `\label{cor:scalar}`,
  `\label{cor}`, lines 1053–1115): sum, scalar-product, rank-one, and linear factor model laws.
-/
public section
namespace Papers.arxiv_2607_24518
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology
/-! ## Multivariate Regular Variation and Linear Factor Model Propagation -/
private theorem sup'_mul_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) : s.sup' hs (fun i ↦ c * f i) = c * s.sup' hs f := by
  rcases eq_or_lt_of_le hc with rfl | hcp
  · simp only [zero_mul, Finset.sup'_const]
  · refine le_antisymm
      (Finset.sup'_le hs _ fun i hi ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) hc)
      ((le_div_iff₀' hcp).mp <| Finset.sup'_le hs _ fun i hi ↦
        (le_div_iff₀' hcp).mpr (Finset.le_sup' (fun j ↦ c * f j) hi))
private theorem rpow_finset_sup'_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) {α : ℝ} (hα : 0 < α) :
    (s.sup' hs f) ^ α = s.sup' hs (fun i ↦ (f i) ^ α) := by
  rcases hs with ⟨i₀, hi₀⟩
  have h_sup : 0 ≤ s.sup' ⟨i₀, hi₀⟩ f := le_trans (hf i₀ hi₀) (Finset.le_sup' f hi₀)
  have h_pow : 0 ≤ s.sup' ⟨i₀, hi₀⟩ (fun i ↦ (f i) ^ α) :=
    le_trans (Real.rpow_nonneg (hf i₀ hi₀) α) (Finset.le_sup' (fun i ↦ (f i) ^ α) hi₀)
  refine le_antisymm ?_
    (Finset.sup'_le _ _ fun i hi ↦ Real.rpow_le_rpow (hf i hi) (Finset.le_sup' f hi) hα.le)
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg h_sup α) h_pow (inv_pos.mpr hα),
    ← Real.rpow_mul h_sup, mul_inv_cancel₀ hα.ne', Real.rpow_one]
  refine Finset.sup'_le _ _ fun i hi ↦ ?_
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (hf i hi) α)
    (Finset.le_sup' (fun j ↦ (f j) ^ α) hi) (inv_pos.mpr hα).le
  rwa [← Real.rpow_mul (hf i hi), mul_inv_cancel₀ hα.ne', Real.rpow_one] at h1
/-- Scaled empirical pushforward measure $N \mathbb{P}(b_N^{-1} \bm{X} \in \cdot)$. -/
noncomputable def empiricalScaledMeasure {Ω n : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ n) (b : ℕ → ℝ) (N : ℕ) :
    Measure (EuclideanSpace ℝ n) := ENNReal.ofReal (N : ℝ) • P.map (fun ω ↦ (b N)⁻¹ • X ω)
theorem empiricalScaledMeasure_def {Ω n : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ n) (b : ℕ → ℝ) (N : ℕ) : empiricalScaledMeasure P X b N =
      ENNReal.ofReal (N : ℝ) • P.map (fun ω ↦ (b N)⁻¹ • X ω) := by rfl
/-- Multivariate regular variation $\bm{X} \in RV_+^n(\alpha)$ with measure $\mathcal{H}$. -/
structure IsMultivariateRegularlyVarying {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [Nonempty n]
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ n) (α : ℝ) (b : ℕ → ℝ)
    (H : Measure (EuclideanSpace ℝ n)) : Prop where
  /-- Positivity of the tail index $\alpha > 0$. -/
  α_pos : 0 < α
  /-- Borel measurability of $\bm{X}$. -/
  measurable : Measurable X
  /-- Coordinatewise non-negativity $\bm{X}(\omega) \in \mathbb{R}_+^n$. -/
  nonneg : ∀ ω i, 0 ≤ X ω i
  /-- Positivity of the normalizing sequence $b_N > 0$. -/
  b_pos : ∀ N, 0 < b N
  /-- Finiteness of the spectral (angular) measure $\mathcal{H}$. -/
  finite_angular : IsFiniteMeasure H
  /-- Concentration of $\mathcal{H}$ on $\mathbb{S}_+^{n-1}$. -/
  support_sphere : H (posOrthantSphere n)ᶜ = 0
  /-- Upper-corner tail convergence for all $\bm{x} > 0$. -/
  tendsto_tail : ∀ x : n → ℝ, (∀ i, 0 < x i) →
    Tendsto (fun N : ℕ ↦ (N : ℝ) * P.real {ω | (b N)⁻¹ • X ω ∈ upperCornerSet x})
      atTop (𝓝 ((polarExponentMeasure H α).real (upperCornerSet x)))
/-- Upper-corner tail convergence expressed via `angularTailMeasure H α x`. -/
theorem IsMultivariateRegularlyVarying.tendsto_angularTailMeasure {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] [Nonempty n] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ n} {α : ℝ} {b : ℕ → ℝ}
    {H : Measure (EuclideanSpace ℝ n)} (hX : IsMultivariateRegularlyVarying P X α b H)
    {x : n → ℝ} (hx : ∀ i, 0 < x i) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * P.real {ω | (b N)⁻¹ • X ω ∈ upperCornerSet x})
      atTop (𝓝 (angularTailMeasure H α x)) := by
  have _ := hX.finite_angular
  simpa only [polarExponentMeasure_upperCornerSet hX.support_sphere hX.α_pos hx] using
    hX.tendsto_tail x hx
/-- Characterization of `IsMultivariateRegularlyVarying` via `MeasureTheory.TendstoVaguely`. -/
theorem isMultivariateRegularlyVarying_iff_tendstoVaguely {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] [Nonempty n] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ n}
    (hX_meas : Measurable X) (hX_nn : ∀ ω i, 0 ≤ X ω i) {α : ℝ} (hα : 0 < α) {b : ℕ → ℝ}
    (hb : ∀ N, 0 < b N) {H : Measure (EuclideanSpace ℝ n)} [IsFiniteMeasure H]
    (hH : H (posOrthantSphere n)ᶜ = 0) : IsMultivariateRegularlyVarying P X α b H ↔
      MeasureTheory.TendstoVaguely (fun N ↦ toPuncturedMeasure (empiricalScaledMeasure P X b N))
        atTop (toPuncturedMeasure (polarExponentMeasure H α)) ∧
      ∀ ε > 0, ∃ M > 0, ∀ᶠ N : ℕ in atTop,
        (N : ℝ) * P.real {ω | (b N)⁻¹ • X ω ∈ upperCornerSet (fun _ ↦ M)} < ε := by
  have hXm (N : ℕ) : Measurable (fun ω ↦ (b N)⁻¹ • X ω) := by fun_prop
  have h_emp (N : ℕ) (x : n → ℝ) : (empiricalScaledMeasure P X b N).real (upperCornerSet x) =
      (N : ℝ) * P.real {ω | (b N)⁻¹ • X ω ∈ upperCornerSet x} := by
    rw [empiricalScaledMeasure_def, Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Nat.cast_nonneg N),
      Measure.map_apply (hXm N) (measurableSet_upperCornerSet x)]; rfl
  have hiff := tendsto_upperCornerSet_iff_tendstoVaguely
    (μs := empiricalScaledMeasure P X b) hH hα
    (fun N ↦ by
      rw [empiricalScaledMeasure_def, smul_apply,
        Measure.map_apply (hXm N) measurableSet_not_nonneg]
      have hemp : (fun ω ↦ (b N)⁻¹ • X ω) ⁻¹' {y | ¬ ∀ i, 0 ≤ y i} = ∅ := by
        ext ω; simp only [mem_preimage, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul,
          mem_empty_iff_false, iff_false, not_not]
        exact fun i ↦ mul_nonneg (inv_nonneg.mpr (hb N).le) (hX_nn ω i)
      rw [hemp, measure_empty, smul_zero])
    (fun N x _ ↦ by
      rw [empiricalScaledMeasure_def, smul_apply, smul_eq_mul]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne)
  simp_rw [h_emp] at hiff
  exact ⟨fun h ↦ hiff.mp h.tendsto_tail,
    fun h ↦ ⟨hα, hX_meas, hX_nn, hb, inferInstance, hH, hiff.mpr h⟩⟩
/-- Every $\bm{X} \in RV_+^n(\alpha)$ on a finite space satisfies
`MeasureTheory.TendstoVaguely`. -/
theorem IsMultivariateRegularlyVarying.tendstoVaguely {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] [Nonempty n] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ n}
    {α : ℝ} {b : ℕ → ℝ} {H : Measure (EuclideanSpace ℝ n)}
    (hX : IsMultivariateRegularlyVarying P X α b H) :
    MeasureTheory.TendstoVaguely (fun N ↦ toPuncturedMeasure (empiricalScaledMeasure P X b N))
      atTop (toPuncturedMeasure (polarExponentMeasure H α)) := by
  have _ := hX.finite_angular
  exact ((isMultivariateRegularlyVarying_iff_tendstoVaguely hX.measurable hX.nonneg
    hX.α_pos hX.b_pos hX.support_sphere).mp hX).1
/-- Zero random vector base case: $0 \in RV_+^n(\alpha)$ with zero angular measure. -/
theorem isMultivariateRegularlyVarying_zero {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    [Nonempty n] (P : Measure Ω) {α : ℝ} (hα : 0 < α) {b : ℕ → ℝ} (hb : ∀ N, 0 < b N) :
    IsMultivariateRegularlyVarying P (fun _ : Ω ↦ (0 : EuclideanSpace ℝ n)) α b 0 :=
  { α_pos := hα, measurable := measurable_const, nonneg := fun _ _ ↦ le_rfl, b_pos := hb,
    finite_angular := inferInstance, support_sphere := by simp,
    tendsto_tail := fun x hx ↦ by
      have hemp (N : ℕ) : {ω : Ω | (b N)⁻¹ • (0 : EuclideanSpace ℝ n) ∈ upperCornerSet x} = ∅ := by
        ext ω; simp only [smul_zero, mem_ofPred_eq, mem_upperCornerSet_iff, PiLp.zero_apply,
          mem_empty_iff_false, iff_false, not_exists, not_lt]; exact fun i ↦ (hx i).le
      simp_rw [hemp]; simp }
/-- Non-negative scalar multiplication closure: $a \bm{X} \in RV_+^n(\alpha)$ for all $a \ge 0$. -/
theorem isMultivariateRegularlyVarying_smul {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    [Nonempty n] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ n} {α : ℝ} {b : ℕ → ℝ}
    {H : Measure (EuclideanSpace ℝ n)} (hX : IsMultivariateRegularlyVarying P X α b H)
    {a : ℝ} (ha : 0 ≤ a) :
    IsMultivariateRegularlyVarying P (fun ω ↦ a • X ω) α b (ENNReal.ofReal (a ^ α) • H) := by
  have _ := hX.finite_angular; rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [Real.zero_rpow hX.α_pos.ne', ENNReal.ofReal_zero, zero_smul]
    simpa only [zero_smul] using isMultivariateRegularlyVarying_zero P hX.α_pos hX.b_pos
  · have hfin_s : IsFiniteMeasure (ENNReal.ofReal (a ^ α) • H) := ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top H univ)⟩
    have hsupp_s : (ENNReal.ofReal (a ^ α) • H) (posOrthantSphere n)ᶜ = 0 := by
      simp [hX.support_sphere]
    refine ⟨hX.α_pos, by have := hX.measurable; fun_prop, fun ω i ↦ mul_nonneg ha (hX.nonneg ω i),
      hX.b_pos, hfin_s, hsupp_s, fun x hx ↦ ?_⟩
    have hset (N : ℕ) : {ω | (b N)⁻¹ • (a • X ω) ∈ upperCornerSet x} =
        {ω | (b N)⁻¹ • X ω ∈ upperCornerSet (fun i ↦ a⁻¹ * x i)} := by
      ext ω; simp only [mem_ofPred_eq, mem_upperCornerSet_iff, PiLp.smul_apply, smul_eq_mul]
      exact exists_congr fun i ↦ by
        rw [← mul_assoc, mul_comm (b N)⁻¹ a, mul_assoc, inv_mul_lt_iff₀ ha_pos]
    simp_rw [hset]
    have hlim := hX.tendsto_angularTailMeasure (fun i ↦ mul_pos (inv_pos.mpr ha_pos) (hx i))
    rw [angularTailMeasure_smul_vec H α hx (inv_pos.mpr ha_pos), Real.inv_rpow ha, Real.rpow_neg ha,
      inv_inv] at hlim
    rwa [polarExponentMeasure_upperCornerSet hsupp_s hX.α_pos hx, angularTailMeasure_def,
      integral_smul_measure, ENNReal.toReal_ofReal (Real.rpow_nonneg ha α), smul_eq_mul,
      ← angularTailMeasure_def]
/-- Sum of independent $\bm{X}_1, \bm{X}_2 \in RV_+^n(\alpha)$ has angular measure
$\mathcal{H}_1 + \mathcal{H}_2$. -/
theorem isMultivariateRegularlyVarying_add {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    [Nonempty n] {P : Measure Ω} [IsProbabilityMeasure P] {X₁ X₂ : Ω → EuclideanSpace ℝ n}
    {α : ℝ} {b : ℕ → ℝ} {H₁ H₂ : Measure (EuclideanSpace ℝ n)}
    (hX₁ : IsMultivariateRegularlyVarying P X₁ α b H₁)
    (hX₂ : IsMultivariateRegularlyVarying P X₂ α b H₂) (h_indep : IndepFun X₁ X₂ P) :
    IsMultivariateRegularlyVarying P (X₁ + X₂) α b (H₁ + H₂) := by
  have _ := hX₁.finite_angular; have _ := hX₂.finite_angular
  have hsupp : (H₁ + H₂) (posOrthantSphere n)ᶜ = 0 := by
    simp [hX₁.support_sphere, hX₂.support_sphere]
  refine ⟨hX₁.α_pos, hX₁.measurable.add hX₂.measurable,
    fun ω i ↦ add_nonneg (hX₁.nonneg ω i) (hX₂.nonneg ω i), hX₁.b_pos, inferInstance, hsupp,
    fun x hx ↦ ?_⟩
  rw [polarExponentMeasure_upperCornerSet hsupp hX₁.α_pos hx, angularTailMeasure_def,
    integral_add_measure (integrable_angularTailIntegrand hX₁.support_sphere hX₁.α_pos hx)
      (integrable_angularTailIntegrand hX₂.support_sphere hX₁.α_pos hx),
    ← angularTailMeasure_def, ← angularTailMeasure_def]
  let L₁ := angularTailMeasure H₁ α x; let L₂ := angularTailMeasure H₂ α x
  let S_pre (z : n → ℝ) (N : ℕ) : Set (EuclideanSpace ℝ n) :=
    (fun y : EuclideanSpace ℝ n ↦ (b N)⁻¹ • y) ⁻¹' upperCornerSet z
  let A (z : n → ℝ) (N : ℕ) : Set Ω := {ω | (b N)⁻¹ • X₁ ω ∈ upperCornerSet z}
  let B (z : n → ℝ) (N : ℕ) : Set Ω := {ω | (b N)⁻¹ • X₂ ω ∈ upperCornerSet z}
  let C (N : ℕ) : Set Ω := {ω | (b N)⁻¹ • (X₁ ω + X₂ ω) ∈ upperCornerSet x}
  have h_pre (z : n → ℝ) (N : ℕ) : MeasurableSet (S_pre z N) :=
    (continuous_const_smul _).measurable (measurableSet_upperCornerSet z)
  have hAB (z : n → ℝ) (N : ℕ) : P.real (A z N ∩ B z N) = P.real (A z N) * P.real (B z N) := by
    have h_eq : P (A z N ∩ B z N) = P (A z N) * P (B z N) :=
      h_indep.measure_inter_preimage_eq_mul _ _ (h_pre z N) (h_pre z N)
    rw [Measure.real, Measure.real, Measure.real, h_eq, ENNReal.toReal_mul]
  have hz₂ (z : n → ℝ) (hz : ∀ i, 0 < z i) : Tendsto (fun N : ℕ ↦ P.real (B z N)) atTop (𝓝 0) := by
    have hp := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul
      (hX₂.tendsto_angularTailMeasure hz)
    rw [zero_mul] at hp; refine hp.congr' ?_; filter_upwards [eventually_gt_atTop 0] with N hN
    dsimp only [Function.comp_apply]; rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne')]
  rw [tendsto_order]; refine ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · have h_sub (N : ℕ) : A x N ∪ B x N ⊆ C N := fun ω hω ↦ by
      rcases hω with hω₁ | hω₂
      · obtain ⟨i, hi⟩ := mem_upperCornerSet_iff.mp hω₁
        refine mem_upperCornerSet_iff.mpr ⟨i, hi.trans_le ?_⟩
        simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, mul_add]
        exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (hX₁.b_pos N).le) (hX₂.nonneg ω i))
      · obtain ⟨i, hi⟩ := mem_upperCornerSet_iff.mp hω₂
        refine mem_upperCornerSet_iff.mpr ⟨i, hi.trans_le ?_⟩
        simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, mul_add]
        exact le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr (hX₁.b_pos N).le) (hX₁.nonneg ω i))
    have h_lb : Tendsto (fun N : ℕ ↦ (N : ℝ) * P.real (A x N) + (N : ℝ) * P.real (B x N) -
        ((N : ℝ) * P.real (A x N)) * P.real (B x N)) atTop (𝓝 (L₁ + L₂)) := by
      simpa only [mul_zero, sub_zero] using
        ((hX₁.tendsto_angularTailMeasure hx).add (hX₂.tendsto_angularTailMeasure hx)).sub
          ((hX₁.tendsto_angularTailMeasure hx).mul (hz₂ x hx))
    filter_upwards [(tendsto_order.mp h_lb).1 l hl] with N hN
    have hu_eq : P.real (A x N ∪ B x N) =
        P.real (A x N) + P.real (B x N) - P.real (A x N) * P.real (B x N) := by
      have hB_m : MeasurableSet (B x N) := hX₂.measurable (h_pre x N)
      have ha := measureReal_union_add_inter (s := A x N) hB_m (μ := P)
      rw [hAB x N] at ha; linarith
    exact hN.trans_le ((le_of_eq (by rw [hu_eq]; ring)).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono (h_sub N) (measure_ne_top P _))
        (Nat.cast_nonneg N)))
  · have hc : ContinuousAt (fun ε : ℝ ↦ (1 - ε) ^ (-α) * (L₁ + L₂)) 0 :=
      (ContinuousAt.rpow (continuousAt_const.sub continuousAt_id) continuousAt_const
        (Or.inl (by norm_num))).mul continuousAt_const
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hc ((u - (L₁ + L₂)) / 2) (by linarith)
    let ε : ℝ := min (1 / 4) (δ / 2)
    have hε : 0 < ε := lt_min (by norm_num) (half_pos hδ_pos)
    have h1ε : 0 < 1 - ε := by linarith [min_le_left (1 / 4) (δ / 2)]
    have hd := hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos))
    simp only [sub_zero, Real.one_rpow, one_mul, Real.dist_eq] at hd
    have hlt_u : (1 - ε) ^ (-α) * (L₁ + L₂) < u := by linarith [(abs_lt.mp hd).2]
    let x1 : n → ℝ := fun i ↦ (1 - ε) * x i; let x2 : n → ℝ := fun i ↦ ε * x i
    have hx1 : ∀ i, 0 < x1 i := fun i ↦ mul_pos h1ε (hx i)
    have hx2 : ∀ i, 0 < x2 i := fun i ↦ mul_pos hε (hx i)
    have h_cov (N : ℕ) : C N ⊆ (A x1 N ∪ B x1 N) ∪ (A x2 N ∩ B x2 N) := fun ω hω ↦ by
      obtain ⟨i, hi⟩ := mem_upperCornerSet_iff.mp hω
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, mul_add] at hi
      by_cases h1 : x1 i < (b N)⁻¹ * X₁ ω i
      · exact Or.inl (Or.inl (mem_upperCornerSet_iff.mpr ⟨i, h1⟩))
      · by_cases h2 : x1 i < (b N)⁻¹ * X₂ ω i
        · exact Or.inl (Or.inr (mem_upperCornerSet_iff.mpr ⟨i, h2⟩))
        · push Not at h1 h2
          exact Or.inr ⟨mem_upperCornerSet_iff.mpr ⟨i, by dsimp [x1, x2] at h2 ⊢; linarith⟩,
            mem_upperCornerSet_iff.mpr ⟨i, by dsimp [x1, x2] at h1 ⊢; linarith⟩⟩
    have h_ub : Tendsto (fun N : ℕ ↦ (N : ℝ) * P.real (A x1 N) + (N : ℝ) * P.real (B x1 N) +
        ((N : ℝ) * P.real (A x2 N)) * P.real (B x2 N)) atTop (𝓝 ((1 - ε) ^ (-α) * (L₁ + L₂))) := by
      have h := ((hX₁.tendsto_angularTailMeasure hx1).add (hX₂.tendsto_angularTailMeasure hx1)).add
        ((hX₁.tendsto_angularTailMeasure hx2).mul (hz₂ x2 hx2))
      rwa [angularTailMeasure_smul_vec H₁ α hx h1ε, angularTailMeasure_smul_vec H₂ α hx h1ε,
        mul_zero, add_zero, ← mul_add] at h
    filter_upwards [(tendsto_order.mp h_ub).2 u hlt_u] with N hN
    have hle_p : P.real (C N) ≤
        P.real (A x1 N) + P.real (B x1 N) + P.real (A x2 N) * P.real (B x2 N) :=
      (measureReal_mono (h_cov N) (measure_ne_top P _)).trans ((measureReal_union_le _ _).trans
        (by rw [← hAB x2 N]; linarith [measureReal_union_le (A x1 N) (B x1 N) (μ := P)]))
    exact ((mul_le_mul_of_nonneg_left hle_p (Nat.cast_nonneg N)).trans
      (le_of_eq (by ring))).trans_lt hN
/-- Rank-one scalar loading regular variation: $Z \bm{a} \in RV_+^n(\alpha)$. -/
theorem isMultivariateRegularlyVarying_scalar_smul {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    [Nonempty n] {P : Measure Ω} {a : EuclideanSpace ℝ n} (ha_nn : ∀ i, 0 ≤ a i)
    (ha_pos : ∃ i, 0 < a i) {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_nn : ∀ ω, 0 ≤ Z ω) {α : ℝ}
    (hα : 0 < α) {b : ℕ → ℝ} (hb : ∀ N, 0 < b N) (hZ_tail : ∀ z > 0,
      Tendsto (fun N : ℕ ↦ (N : ℝ) * P.real {ω | z < Z ω / b N}) atTop (𝓝 (z ^ (-α)))) :
    IsMultivariateRegularlyVarying P (fun ω ↦ Z ω • a) α b
      (ENNReal.ofReal (‖a‖ ^ α) • Measure.dirac (‖a‖⁻¹ • a)) := by
  have hn_pos : 0 < ‖a‖ := by
    obtain ⟨i₀, hi₀⟩ := ha_pos; exact norm_pos_iff.mpr fun h0 ↦ hi₀.ne' (by simp [h0])
  have hmem : ‖a‖⁻¹ • a ∈ posOrthantSphere n := mem_posOrthantSphere_iff.mpr
    ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hn_pos.le) (ha_nn i), by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_mul_cancel₀ hn_pos.ne']⟩
  have hfin : IsFiniteMeasure (ENNReal.ofReal (‖a‖ ^ α) • Measure.dirac (‖a‖⁻¹ • a)) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have hsupp :
      (ENNReal.ofReal (‖a‖ ^ α) • Measure.dirac (‖a‖⁻¹ • a)) (posOrthantSphere n)ᶜ = 0 := by
    simp [Measure.dirac_apply' _ (measurableSet_posOrthantSphere n).compl, hmem]
  refine ⟨hα, (continuous_id.smul continuous_const).measurable.comp hZ_meas,
    fun ω i ↦ mul_nonneg (hZ_nn ω) (ha_nn i), hb, hfin, hsupp, fun x hx ↦ ?_⟩
  rw [polarExponentMeasure_upperCornerSet hsupp hα hx]
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ a i / x i)
  have hM : 0 < M := by
    obtain ⟨i₀, hi₀⟩ := ha_pos
    exact lt_of_lt_of_le (div_pos hi₀ (hx i₀))
      (Finset.le_sup' (fun i ↦ a i / x i) (Finset.mem_univ i₀))
  have hset (N : ℕ) : {ω | (b N)⁻¹ • (Z ω • a) ∈ upperCornerSet x} = {ω | M⁻¹ < Z ω / b N} := by
    ext ω; simp only [mem_ofPred_eq, mem_upperCornerSet_iff, PiLp.smul_apply, smul_eq_mul]
    rw [inv_lt_iff_one_lt_mul₀' hM, mul_comm M,
      ← sup'_mul_nonneg _ _ _ (div_nonneg (hZ_nn ω) (hb N).le), Finset.lt_sup'_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, ?_⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, ?_⟩⟩
    · have h1 := (div_lt_div_iff_of_pos_right (hx i)).mpr hi
      rw [div_self (hx i).ne'] at h1; exact h1.trans_eq (by ring)
    · apply (div_lt_div_iff_of_pos_right (hx i)).mp
      rw [div_self (hx i).ne']; exact hi.trans_eq (by ring)
  simp_rw [hset]
  have htarget : (M⁻¹) ^ (-α) =
      angularTailMeasure (ENNReal.ofReal (‖a‖ ^ α) • Measure.dirac (‖a‖⁻¹ • a)) α x := by
    rw [Real.inv_rpow hM.le, Real.rpow_neg hM.le, inv_inv, angularTailMeasure_def,
      integral_smul_measure, ENNReal.toReal_ofReal (Real.rpow_nonneg hn_pos.le α), integral_dirac,
      smul_eq_mul, ← sup'_mul_nonneg _ _ _ (Real.rpow_nonneg hn_pos.le α),
      rpow_finset_sup'_nonneg _ _ (fun i _ ↦ div_nonneg (ha_nn i) (hx i).le) hα]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [Real.div_rpow (ha_nn i) (hx i).le, Real.mul_rpow (inv_nonneg.mpr hn_pos.le) (ha_nn i),
      Real.inv_rpow hn_pos.le, ← mul_div_assoc, ← mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hn_pos α).ne', one_mul]
  exact htarget ▸ hZ_tail M⁻¹ (inv_pos.mpr hM)
/-- Uniqueness of the rank-one angular measure for $Z \bm{a} \in RV_+^n(\alpha)$. -/
theorem eq_angularMeasure_scalar_smul {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [Nonempty n]
    {P : Measure Ω} {a : EuclideanSpace ℝ n} (ha_nn : ∀ i, 0 ≤ a i) (ha_pos : ∃ i, 0 < a i)
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_nn : ∀ ω, 0 ≤ Z ω) {α : ℝ} (hα : 0 < α) {b : ℕ → ℝ}
    (hb : ∀ N, 0 < b N) (hZ_tail : ∀ z > 0,
      Tendsto (fun N : ℕ ↦ (N : ℝ) * P.real {ω | z < Z ω / b N}) atTop (𝓝 (z ^ (-α))))
    {H' : Measure (EuclideanSpace ℝ n)}
    (hH' : IsMultivariateRegularlyVarying P (fun ω ↦ Z ω • a) α b H') :
    H' = ENNReal.ofReal (‖a‖ ^ α) • Measure.dirac (‖a‖⁻¹ • a) := by
  have hc := isMultivariateRegularlyVarying_scalar_smul ha_nn ha_pos hZ_meas hZ_nn hα hb hZ_tail
  have _ := hH'.finite_angular; have _ := hc.finite_angular
  exact eq_of_angularTailMeasure_eq hH'.support_sphere hc.support_sphere hα fun x hx ↦
    tendsto_nhds_unique (hH'.tendsto_angularTailMeasure hx) (hc.tendsto_angularTailMeasure hx)
/-- Column $j$ of loading matrix $A \in \mathbb{R}^{n \times k}$ in `EuclideanSpace ℝ n`. -/
def factorColLp {n k : Type*} (A : Matrix n k ℝ) (j : k) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (fun i ↦ A i j)
theorem factorColLp_def {n k : Type*} (A : Matrix n k ℝ) (j : k) :
    factorColLp A j = WithLp.toLp 2 (fun i ↦ A i j) := by rfl
@[simp, grind =] theorem factorColLp_apply {n k : Type*} (A : Matrix n k ℝ) (j : k) (i : n) :
    factorColLp A j i = A i j := by rfl
/-- Discrete angular measure $\mathcal{H}_{A\bm{Z}} = \sum_{j=1}^k \|\bm{a}_j\|_2^\alpha
\delta_{\bm{a}_j / \|\bm{a}_j\|_2}$ of the linear factor model $A \bm{Z}$. -/
noncomputable def factorAngularMeasure {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n k ℝ) (α : ℝ) : Measure (EuclideanSpace ℝ n) :=
  ∑ j : k, ENNReal.ofReal (‖factorColLp A j‖ ^ α) •
    Measure.dirac (‖factorColLp A j‖⁻¹ • factorColLp A j)
theorem factorAngularMeasure_def {n k : Type*} [Fintype n] [Fintype k] (A : Matrix n k ℝ) (α : ℝ) :
    factorAngularMeasure A α = ∑ j : k, ENNReal.ofReal (‖factorColLp A j‖ ^ α) •
      Measure.dirac (‖factorColLp A j‖⁻¹ • factorColLp A j) := by rfl
/-- Total mass of `factorAngularMeasure A α` equals $\sum_{j=1}^k \|\bm{a}_j\|_2^\alpha$. -/
theorem factorAngularMeasure_univ_real {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n k ℝ) (α : ℝ) :
    (factorAngularMeasure A α).real univ = ∑ j : k, ‖factorColLp A j‖ ^ α := by
  classical
  let μ_col (j : k) : Measure (EuclideanSpace ℝ n) :=
    ENNReal.ofReal (‖factorColLp A j‖ ^ α) • Measure.dirac (‖factorColLp A j‖⁻¹ • factorColLp A j)
  suffices h : ∀ s : Finset k,
      (∑ j ∈ s, μ_col j) univ = ∑ j ∈ s, ENNReal.ofReal (‖factorColLp A j‖ ^ α) by
    rw [Measure.real, factorAngularMeasure_def, h Finset.univ,
      ENNReal.toReal_sum fun j _ ↦ ENNReal.ofReal_ne_top]
    exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) α)
  intro s; induction s using Finset.induction with
  | empty => simp
  | insert j₀ t hj₀ ih => simp [Finset.sum_insert hj₀, ih, μ_col]
/-- Linear factor model regular variation $A \bm{Z} = \sum_j Z_j \bm{a}_j \in RV_+^n(\alpha)$. -/
theorem isMultivariateRegularlyVarying_factorModel {Ω n k : Type*} [MeasurableSpace Ω] [Fintype n]
    [Nonempty n] [Fintype k] {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix n k ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j) (hA_pos : ∀ j, ∃ i, 0 < A i j) {Z : k → Ω → ℝ}
    (hZ_meas : ∀ j, Measurable (Z j)) (hZ_nn : ∀ j ω, 0 ≤ Z j ω) (hZ_indep : iIndepFun Z P)
    {α : ℝ} (hα : 0 < α) {b : ℕ → ℝ} (hb : ∀ N, 0 < b N) (hZ_tail : ∀ j, ∀ z > 0,
      Tendsto (fun N : ℕ ↦ (N : ℝ) * P.real {ω | z < Z j ω / b N}) atTop (𝓝 (z ^ (-α)))) :
    IsMultivariateRegularlyVarying P (fun ω ↦ ∑ j : k, Z j ω • factorColLp A j) α b
      (factorAngularMeasure A α) := by
  classical
  let Y : k → Ω → EuclideanSpace ℝ n := fun j ω ↦ Z j ω • factorColLp A j
  let H_col : k → Measure (EuclideanSpace ℝ n) := fun j ↦
    ENNReal.ofReal (‖factorColLp A j‖ ^ α) • Measure.dirac (‖factorColLp A j‖⁻¹ • factorColLp A j)
  have hY_rv (j : k) : IsMultivariateRegularlyVarying P (Y j) α b (H_col j) :=
    isMultivariateRegularlyVarying_scalar_smul (fun i ↦ hA_nn i j) (hA_pos j)
      (hZ_meas j) (hZ_nn j) hα hb (hZ_tail j)
  have hY_indep : iIndepFun Y P := hZ_indep.comp (fun j z ↦ z • factorColLp A j)
    fun _ ↦ (continuous_id.smul continuous_const).measurable
  suffices h_fin : ∀ s : Finset k,
      IsMultivariateRegularlyVarying P (fun ω ↦ ∑ j ∈ s, Y j ω) α b (∑ j ∈ s, H_col j) from
    factorAngularMeasure_def A α ▸ h_fin Finset.univ
  intro s; induction s using Finset.induction with
  | empty => simpa using isMultivariateRegularlyVarying_zero P hα hb
  | insert j₀ t hj₀ ih =>
    have h_ind : IndepFun (Y j₀) (fun ω ↦ ∑ j ∈ t, Y j ω) P := by
      have hf := hY_indep.indepFun_finset ({j₀} : Finset k) t
        (Finset.disjoint_singleton_left.mpr hj₀) (fun j ↦ (hY_rv j).measurable)
      have hc := hf.comp ((continuous_apply ⟨j₀, Finset.mem_singleton_self j₀⟩).measurable)
        (Finset.measurable_sum Finset.univ fun j _ ↦ (continuous_apply j).measurable)
      rwa [show ((fun g : t → EuclideanSpace ℝ n ↦ ∑ j : t, g j) ∘ fun ω (j : t) ↦ Y j ω) =
        fun ω ↦ ∑ j ∈ t, Y j ω from funext fun ω ↦ Finset.sum_attach t (fun j ↦ Y j ω)] at hc
    rw [show (fun ω ↦ ∑ j ∈ insert j₀ t, Y j ω) = Y j₀ + fun ω ↦ ∑ j ∈ t, Y j ω from
      funext fun ω ↦ Finset.sum_insert hj₀, Finset.sum_insert hj₀]
    exact isMultivariateRegularlyVarying_add (hY_rv j₀) ih h_ind
end Papers.arxiv_2607_24518
