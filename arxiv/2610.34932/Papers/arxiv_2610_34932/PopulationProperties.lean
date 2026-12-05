module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saparya Suresh, Sudheesh K. Kattumannil,
   Sujit Ghosh, "A new categorical correlation measure", arXiv:2610.34932 (v1),
   https://arxiv.org/abs/2610.34932v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34932.Defs
public import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Univariate Population Properties of the $L_1$ Categorical Covariance Measure

Formalizes the foundational univariate population-level properties of $\mathrm{CM}$ and the
categorical dissimilarity kernel $D(Y_1, Y_2)$ from Section 2.1 and the Appendix of Suresh,
Kattumannil, and Ghosh (`arXiv:2610.34932v1`) under standard Lean axioms:

- **Appendix Lemma**: zero mean and variance $R - 1$ of the categorical dissimilarity kernel
  $D(Y_1, Y_2)$ (`integral_catWeight_eq_zero`, `variance_catWeight_eq_sub_one`).
- **Lemma 1** (`lem:ind`): nonnegativity of univariate $\mathrm{CM}$ and characterization
  $\mathrm{CM}(X, Y) = 0 \iff X \perp Y$ via conditional CDF equality
  (`abs_sub_eq_integral_indicator_sq`, `cmUnivariate_nonneg`, `cmUnivariate_eq_zero_iff_cond_eq`,
  `cmUnivariateRV_eq_zero_iff_indepFun`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_34932

/-! ### 1. Appendix Lemma: Mean and Variance of the Categorical Dissimilarity Weight -/

/-- The category fiber `{w : α × Fin R | w.2 = k}` is measurable. -/
lemma measurableSet_snd_eq {α : Type*} [MeasurableSpace α] {R : ℕ} (k : Fin R) :
    MeasurableSet {w : α × Fin R | w.2 = k} :=
  measurableSet_eq_fun measurable_snd measurable_const

/-- For any joint probability measure `μ` on `α × Fin R`, category probabilities sum to `1`. -/
private lemma sum_catProb_eq_one {α : Type*} [MeasurableSpace α] {R : ℕ}
    (μ : Measure (α × Fin R)) [IsProbabilityMeasure μ] :
    ∑ k : Fin R, catProb μ k = 1 := by
  have hpart : (⋃ k : Fin R, {w : α × Fin R | w.2 = k}) = univ := by ext w; simp
  have hdisj : Pairwise fun i j : Fin R ↦
      Disjoint {w : α × Fin R | w.2 = i} {w : α × Fin R | w.2 = j} :=
    fun i j hij ↦ Set.disjoint_left.mpr fun w hwi hwj ↦ hij (hwi.symm.trans hwj)
  have hunion : μ (⋃ k : Fin R, {w : α × Fin R | w.2 = k}) =
      ∑ k : Fin R, μ {w : α × Fin R | w.2 = k} := by
    rw [measure_iUnion hdisj measurableSet_snd_eq, tsum_fintype]
  rw [hpart, measure_univ] at hunion
  have htoReal := ENNReal.toReal_sum (s := Finset.univ)
    (fun k _ ↦ measure_ne_top μ {w : α × Fin R | w.2 = k})
  rw [← hunion, ENNReal.toReal_one] at htoReal
  simpa [catProb_def, Measure.real] using htoReal.symm

private def catDiagEvent {α : Type*} {R : ℕ} (k : Fin R) : Set ((α × Fin R) × (α × Fin R)) :=
  {z | z.1.2 = k ∧ z.2.2 = k}

private lemma measurableSet_catDiagEvent {α : Type*} [MeasurableSpace α] {R : ℕ} (k : Fin R) :
    MeasurableSet (catDiagEvent (α := α) k) :=
  (measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const).inter
    (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const)

private lemma prod_real_catDiagEvent {α : Type*} [MeasurableSpace α] {R : ℕ}
    (μ : Measure (α × Fin R)) [IsProbabilityMeasure μ] (k : Fin R) :
    (μ.prod μ).real (catDiagEvent k) = catProb μ k * catProb μ k := by
  have heq : catDiagEvent (α := α) k =
      {w : α × Fin R | w.2 = k} ×ˢ {w : α × Fin R | w.2 = k} := rfl
  rw [Measure.real, heq, Measure.prod_prod, ENNReal.toReal_mul]; rfl

private lemma integrable_catDiag_term {α : Type*} [MeasurableSpace α] {R : ℕ}
    (μ : Measure (α × Fin R)) [IsProbabilityMeasure μ] (k : Fin R) (c : ℝ) :
    Integrable
      (fun z : (α × Fin R) × (α × Fin R) ↦ if z.1.2 = k ∧ z.2.2 = k then c else 0)
      (μ.prod μ) := by
  have hind : (fun z : (α × Fin R) × (α × Fin R) ↦ if z.1.2 = k ∧ z.2.2 = k then c else 0) =
      (catDiagEvent k).indicator (fun _ ↦ c) := by
    ext z; by_cases h : z.1.2 = k ∧ z.2.2 = k <;> simp [catDiagEvent, indicator, h]
  rw [hind]
  exact (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator
    (measurableSet_catDiagEvent k)

private lemma integral_catDiag_term {α : Type*} [MeasurableSpace α] {R : ℕ}
    (μ : Measure (α × Fin R)) [IsProbabilityMeasure μ] (k : Fin R) (c : ℝ) :
    (∫ z : (α × Fin R) × (α × Fin R),
      (if z.1.2 = k ∧ z.2.2 = k then c else 0) ∂(μ.prod μ)) =
      c * (catProb μ k * catProb μ k) := by
  have hind : (fun z : (α × Fin R) × (α × Fin R) ↦ if z.1.2 = k ∧ z.2.2 = k then c else 0) =
      (catDiagEvent k).indicator (fun _ ↦ c) := by
    ext z; by_cases h : z.1.2 = k ∧ z.2.2 = k <;> simp [catDiagEvent, indicator, h]
  rw [hind, integral_indicator_const c (measurableSet_catDiagEvent k), smul_eq_mul, mul_comm,
    prod_real_catDiagEvent]

/-- The categorical dissimilarity weight `(z₁, z₂) ↦ catWeight p z₁.2 z₂.2` is measurable. -/
lemma measurable_catWeight {α : Type*} [MeasurableSpace α] {R : ℕ} (p : Fin R → ℝ) :
    Measurable (fun z : (α × Fin R) × (α × Fin R) ↦ catWeight p z.1.2 z.2.2) := by
  simp_rw [catWeight_def]
  exact measurable_const.sub (Finset.measurable_sum _ fun k _ ↦
    Measurable.ite (measurableSet_catDiagEvent k) measurable_const measurable_const)

/-- Uniform pointwise upper bound on `|catWeight p y₁ y₂|`. -/
lemma abs_catWeight_le {R : ℕ} (p : Fin R → ℝ) (y₁ y₂ : Fin R) :
    |catWeight p y₁ y₂| ≤ 1 + ∑ k : Fin R, |(p k)⁻¹| := by
  rw [catWeight_def]
  calc |1 - ∑ k : Fin R, if y₁ = k ∧ y₂ = k then (p k)⁻¹ else 0|
      ≤ |1| + |∑ k : Fin R, if y₁ = k ∧ y₂ = k then (p k)⁻¹ else 0| := abs_sub _ _
    _ ≤ 1 + ∑ k : Fin R, |if y₁ = k ∧ y₂ = k then (p k)⁻¹ else 0| := by
        rw [abs_one]; gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ 1 + ∑ k : Fin R, |(p k)⁻¹| :=
        add_le_add_right (Finset.sum_le_sum fun k _ ↦ by
          by_cases h : y₁ = k ∧ y₂ = k <;> simp [h]) 1

/-- Integrability of `catWeight p` under the product measure `μ.prod μ`. -/
lemma integrable_catWeight {α : Type*} [MeasurableSpace α] {R : ℕ}
    (μ : Measure (α × Fin R)) [IsProbabilityMeasure μ] (p : Fin R → ℝ) :
    Integrable (fun z : (α × Fin R) × (α × Fin R) ↦ catWeight p z.1.2 z.2.2) (μ.prod μ) :=
  Integrable.of_bound (measurable_catWeight p).aestronglyMeasurable
    (1 + ∑ k : Fin R, |(p k)⁻¹|)
    (Filter.Eventually.of_forall fun z ↦ abs_catWeight_le p z.1.2 z.2.2)

/-- **Appendix Lemma (Part 1)**: For i.i.d. copies $(X_1, Y_1), (X_2, Y_2) \sim \mu$ where every
category has positive probability $p_k > 0$, $\mathbb{E}[D(Y_1, Y_2)] = 0$. -/
theorem integral_catWeight_eq_zero {α : Type*} [MeasurableSpace α] {R : ℕ}
    (μ : Measure (α × Fin R)) [IsProbabilityMeasure μ]
    (hp : ∀ k : Fin R, 0 < catProb μ k) :
    ∫ z : (α × Fin R) × (α × Fin R), catWeight (catProb μ) z.1.2 z.2.2 ∂(μ.prod μ) = 0 := by
  have hint_sum : Integrable
      (fun z : (α × Fin R) × (α × Fin R) ↦
        ∑ k : Fin R, if z.1.2 = k ∧ z.2.2 = k then (catProb μ k)⁻¹ else 0) (μ.prod μ) :=
    integrable_finsetSum _ fun k _ ↦ integrable_catDiag_term μ k _
  simp_rw [catWeight_def]
  rw [integral_sub (integrable_const 1) hint_sum,
    integral_finsetSum _ (fun k _ ↦ integrable_catDiag_term μ k _),
    integral_const, probReal_univ, one_smul]
  simp_rw [integral_catDiag_term]
  have hterm : ∀ k : Fin R, (catProb μ k)⁻¹ * (catProb μ k * catProb μ k) = catProb μ k :=
    fun k ↦ by have hk : catProb μ k ≠ 0 := (hp k).ne'; field_simp
  simp_rw [hterm, sum_catProb_eq_one, sub_self]

/-- **Appendix Lemma (Part 2)**: For i.i.d. copies $(X_1, Y_1), (X_2, Y_2) \sim \mu$ where every
category has positive probability $p_k > 0$, $\mathrm{Var}(D(Y_1, Y_2)) = R - 1$. -/
theorem variance_catWeight_eq_sub_one {α : Type*} [MeasurableSpace α] {R : ℕ}
    (μ : Measure (α × Fin R)) [IsProbabilityMeasure μ]
    (hp : ∀ k : Fin R, 0 < catProb μ k) :
    Var[fun z : (α × Fin R) × (α × Fin R) ↦ catWeight (catProb μ) z.1.2 z.2.2; μ.prod μ] =
      (R : ℝ) - 1 := by
  let g : (α × Fin R) × (α × Fin R) → ℝ := fun z ↦ catWeight (catProb μ) z.1.2 z.2.2
  have hg_int0 : (μ.prod μ)[g] = 0 := integral_catWeight_eq_zero μ hp
  rw [variance_of_integral_eq_zero (measurable_catWeight (catProb μ)).aemeasurable hg_int0]
  let S : (α × Fin R) × (α × Fin R) → ℝ :=
    fun z ↦ ∑ k : Fin R, if z.1.2 = k ∧ z.2.2 = k then (catProb μ k)⁻¹ else 0
  have hS_sq : ∀ z, (S z) ^ 2 =
      ∑ k : Fin R, if z.1.2 = k ∧ z.2.2 = k then ((catProb μ k)⁻¹) ^ 2 else 0 := by
    intro z; dsimp [S]; rw [sq, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · split_ifs <;> ring
    · intro l _ hlk; split_ifs with h1 h2
      · exact absurd (h1.1.symm.trans h2.1) hlk
      all_goals simp
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hg_sq : ∀ z, (g z) ^ 2 =
      1 - 2 * S z + ∑ k : Fin R, if z.1.2 = k ∧ z.2.2 = k then ((catProb μ k)⁻¹) ^ 2 else 0 := by
    intro z
    have h1 : g z = 1 - S z := catWeight_def (catProb μ) z.1.2 z.2.2
    calc (g z) ^ 2 = (1 - S z) ^ 2 := by rw [h1]
      _ = 1 - 2 * S z + (S z) ^ 2 := by ring
      _ = _ := by rw [hS_sq]
  have hint_S : Integrable S (μ.prod μ) :=
    integrable_finsetSum _ fun k _ ↦ integrable_catDiag_term μ k _
  have hint_1S : Integrable (fun z ↦ 1 - 2 * S z) (μ.prod μ) :=
    (integrable_const 1).sub (hint_S.const_mul 2)
  have hint_S2 : Integrable
      (fun z : (α × Fin R) × (α × Fin R) ↦
        ∑ k : Fin R, if z.1.2 = k ∧ z.2.2 = k then ((catProb μ k)⁻¹) ^ 2 else 0) (μ.prod μ) :=
    integrable_finsetSum _ fun k _ ↦ integrable_catDiag_term μ k _
  change ∫ z, (g z) ^ 2 ∂(μ.prod μ) = (R : ℝ) - 1
  simp_rw [hg_sq]
  rw [integral_add hint_1S hint_S2, integral_sub (integrable_const 1) (hint_S.const_mul 2),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finsetSum _ (fun k _ ↦ integrable_catDiag_term μ k _),
    integral_finsetSum _ (fun k _ ↦ integrable_catDiag_term μ k _)]
  simp_rw [integral_catDiag_term]
  have hterm1 : ∀ k : Fin R, (catProb μ k)⁻¹ * (catProb μ k * catProb μ k) = catProb μ k :=
    fun k ↦ by have hk : catProb μ k ≠ 0 := (hp k).ne'; field_simp
  have hterm2 : ∀ k : Fin R, ((catProb μ k)⁻¹) ^ 2 * (catProb μ k * catProb μ k) = 1 :=
    fun k ↦ by have hk : catProb μ k ≠ 0 := (hp k).ne'; field_simp
  simp_rw [hterm1, hterm2, sum_catProb_eq_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-! ### 2. Lemma 1: Univariate Nonnegativity and Independence Characterization (Section 2.1) -/

private lemma indicator_Ico_eq_sq_sub_of_le {a b : ℝ} (hab : a ≤ b) :
    (fun t : ℝ ↦ ((if t < a then (1 : ℝ) else 0) - (if t < b then (1 : ℝ) else 0)) ^ 2) =
      (Ico a b).indicator (fun _ ↦ (1 : ℝ)) := by
  ext t; simp only [indicator, mem_Ico]
  by_cases hta : t < a <;> by_cases htb : t < b
  · simp [hta, htb]
  · exact absurd (lt_of_lt_of_le hta hab) htb
  · simp [hta, htb, not_lt.mp hta]
  · simp [hta, htb]

private lemma abs_sub_eq_integral_indicator_sq_of_le {a b : ℝ} (hab : a ≤ b) :
    |a - b| =
      ∫ t : ℝ, ((if t < a then (1 : ℝ) else 0) - (if t < b then (1 : ℝ) else 0)) ^ 2 := by
  rw [indicator_Ico_eq_sq_sub_of_le hab, integral_indicator measurableSet_Ico, setIntegral_const,
    smul_eq_mul, mul_one, Measure.real, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]

/-- **Lemma 1 (Integral identity)**: $|a - b| = \int_{-\infty}^{\infty}
(\mathbf{1}\{t < a\} - \mathbf{1}\{t < b\})^2\,\mathrm{d}t$ for all $a, b \in \mathbb{R}$. -/
theorem abs_sub_eq_integral_indicator_sq (a b : ℝ) :
    |a - b| =
      ∫ t : ℝ, ((if t < a then (1 : ℝ) else 0) - (if t < b then (1 : ℝ) else 0)) ^ 2 := by
  rcases le_total a b with hab | hba
  · exact abs_sub_eq_integral_indicator_sq_of_le hab
  · rw [abs_sub_comm, abs_sub_eq_integral_indicator_sq_of_le hba]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by ring)

private lemma real_Ioi_eq_one_sub_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ) :
    (ν (Ioi t)).toReal = 1 - cdf ν t := by
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top ν _), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one, cdf_eq_real, Measure.real]

private lemma integral_lt_indicator_eq_one_sub_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (t : ℝ) :
    (∫ x : ℝ, (if t < x then (1 : ℝ) else 0) ∂ν) = 1 - cdf ν t := by
  have hind : (fun x : ℝ ↦ if t < x then (1 : ℝ) else 0) =
      (Ioi t).indicator (fun _ ↦ (1 : ℝ)) := by ext x; simp [indicator]
  rw [hind, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, real_Ioi_eq_one_sub_cdf]

private lemma integrable_abs_sub_prod (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (h₁ : Integrable id ν₁) (h₂ : Integrable id ν₂) :
    Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2|) (ν₁.prod ν₂) := by
  simpa [Real.norm_eq_abs] using ((h₁.comp_fst ν₂).sub (h₂.comp_snd ν₁)).norm

private lemma integral_abs_sub_eq_integral_cdf (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (h₁ : Integrable id ν₁) (h₂ : Integrable id ν₂) :
    Integrable (fun t : ℝ ↦ cdf ν₁ t + cdf ν₂ t - 2 * cdf ν₁ t * cdf ν₂ t) volume ∧
      (∫ z : ℝ × ℝ, |z.1 - z.2| ∂(ν₁.prod ν₂)) =
        ∫ t : ℝ, (cdf ν₁ t + cdf ν₂ t - 2 * cdf ν₁ t * cdf ν₂ t) := by
  let Φ : (ℝ × ℝ) × ℝ → ℝ :=
    fun p ↦ ((if p.2 < p.1.1 then (1 : ℝ) else 0) - (if p.2 < p.1.2 then (1 : ℝ) else 0)) ^ 2
  have hΦ_meas : Measurable Φ :=
    ((Measurable.ite (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
      measurable_const measurable_const).sub
      (Measurable.ite (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst))
        measurable_const measurable_const)).pow_const 2
  have hΦ_eq_Ico : ∀ z : ℝ × ℝ, (fun t : ℝ ↦ Φ (z, t)) =
      (Ico (min z.1 z.2) (max z.1 z.2)).indicator (fun _ ↦ (1 : ℝ)) := fun z ↦ by
    rcases le_total z.1 z.2 with h12 | h21
    · rw [min_eq_left h12, max_eq_right h12]; exact indicator_Ico_eq_sq_sub_of_le h12
    · rw [min_eq_right h21, max_eq_left h21, ← indicator_Ico_eq_sq_sub_of_le h21]
      ext t; dsimp [Φ]; ring
  have hnorm_eq : ∀ z t, ‖Φ (z, t)‖ = Φ (z, t) := fun z t ↦ Real.norm_of_nonneg (sq_nonneg _)
  have hΦ_int : Integrable Φ ((ν₁.prod ν₂).prod volume) := by
    rw [integrable_prod_iff hΦ_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun z ↦ ?_, ?_⟩
    · rw [hΦ_eq_Ico z]
      exact (integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator
        measurableSet_Ico
    · have hnorm : (fun z : ℝ × ℝ ↦ ∫ t : ℝ, ‖Φ (z, t)‖) = fun z ↦ |z.1 - z.2| := by
        ext z; simp_rw [hnorm_eq]; exact (abs_sub_eq_integral_indicator_sq z.1 z.2).symm
      rw [hnorm]; exact integrable_abs_sub_prod ν₁ ν₂ h₁ h₂
  have hinner : ∀ t : ℝ, (∫ z : ℝ × ℝ, Φ (z, t) ∂(ν₁.prod ν₂)) =
      cdf ν₁ t + cdf ν₂ t - 2 * cdf ν₁ t * cdf ν₂ t := fun t ↦ by
    have hexp : ∀ z : ℝ × ℝ, Φ (z, t) =
        (if t < z.1 then (1 : ℝ) else 0) + (if t < z.2 then (1 : ℝ) else 0) -
          2 * ((if t < z.1 then (1 : ℝ) else 0) * (if t < z.2 then (1 : ℝ) else 0)) := fun z ↦ by
      dsimp [Φ]; split_ifs <;> norm_num
    have hi0 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
        Integrable (fun x : ℝ ↦ if t < x then (1 : ℝ) else 0) ν := fun ν _ ↦ by
      have hind : (fun x : ℝ ↦ if t < x then (1 : ℝ) else 0) =
          (Ioi t).indicator (fun _ ↦ (1 : ℝ)) := by ext x; simp [indicator]
      rw [hind]
      exact (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator measurableSet_Ioi
    have hi1 : Integrable (fun z : ℝ × ℝ ↦ if t < z.1 then (1 : ℝ) else 0) (ν₁.prod ν₂) :=
      (hi0 ν₁).comp_fst ν₂
    have hi2 : Integrable (fun z : ℝ × ℝ ↦ if t < z.2 then (1 : ℝ) else 0) (ν₁.prod ν₂) :=
      (hi0 ν₂).comp_snd ν₁
    have hi12 : Integrable (fun z : ℝ × ℝ ↦
        (if t < z.1 then (1 : ℝ) else 0) * (if t < z.2 then (1 : ℝ) else 0)) (ν₁.prod ν₂) := by
      have hind : (fun z : ℝ × ℝ ↦
          (if t < z.1 then (1 : ℝ) else 0) * (if t < z.2 then (1 : ℝ) else 0)) =
          (Ioi t ×ˢ Ioi t).indicator (fun _ ↦ (1 : ℝ)) := by
        ext z; simp only [indicator, mem_prod, mem_Ioi]; split_ifs <;> simp_all
      rw [hind]; exact (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator
        (measurableSet_Ioi.prod measurableSet_Ioi)
    have h1 : (∫ z : ℝ × ℝ, (if t < z.1 then (1 : ℝ) else 0) ∂(ν₁.prod ν₂)) = 1 - cdf ν₁ t := by
      simpa [integral_const, probReal_univ, integral_lt_indicator_eq_one_sub_cdf] using
        integral_prod_mul (μ := ν₁) (ν := ν₂) (fun x ↦ if t < x then (1 : ℝ) else 0)
          (fun _ ↦ (1 : ℝ))
    have h2 : (∫ z : ℝ × ℝ, (if t < z.2 then (1 : ℝ) else 0) ∂(ν₁.prod ν₂)) = 1 - cdf ν₂ t := by
      simpa [integral_const, probReal_univ, integral_lt_indicator_eq_one_sub_cdf] using
        integral_prod_mul (μ := ν₁) (ν := ν₂) (fun _ ↦ (1 : ℝ))
          (fun y ↦ if t < y then (1 : ℝ) else 0)
    simp_rw [hexp]
    rw [integral_sub (by exact hi1.add hi2) (hi12.const_mul 2), integral_add hi1 hi2, h1, h2,
      integral_const_mul,
      integral_prod_mul (fun x : ℝ ↦ if t < x then (1 : ℝ) else 0)
        (fun y : ℝ ↦ if t < y then (1 : ℝ) else 0),
      integral_lt_indicator_eq_one_sub_cdf ν₁ t, integral_lt_indicator_eq_one_sub_cdf ν₂ t]
    ring
  have houter_int :
      Integrable (fun t : ℝ ↦ cdf ν₁ t + cdf ν₂ t - 2 * cdf ν₁ t * cdf ν₂ t) volume := by
    have hproj := (integrable_prod_iff' hΦ_meas.aestronglyMeasurable).mp hΦ_int |>.2
    have heq : (fun t : ℝ ↦ ∫ z : ℝ × ℝ, ‖Φ (z, t)‖ ∂(ν₁.prod ν₂)) =
        fun t : ℝ ↦ cdf ν₁ t + cdf ν₂ t - 2 * cdf ν₁ t * cdf ν₂ t := by
      ext t; simp_rw [hnorm_eq]; exact hinner t
    rwa [heq] at hproj
  refine ⟨houter_int, ?_⟩
  have hleft : (∫ z : ℝ × ℝ, (∫ t : ℝ, Φ (z, t)) ∂(ν₁.prod ν₂)) =
      ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(ν₁.prod ν₂) :=
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦
      (abs_sub_eq_integral_indicator_sq z.1 z.2).symm)
  rw [← hleft, ← integral_prod Φ hΦ_int, integral_prod_symm Φ hΦ_int]
  exact integral_congr_ae (Filter.Eventually.of_forall hinner)

private lemma integrable_cdf_sq_diff (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (h₁ : Integrable id ν₁) (h₂ : Integrable id ν₂) :
    Integrable (fun t : ℝ ↦ (cdf ν₁ t - cdf ν₂ t) ^ 2) volume ∧
      2 * (∫ z : ℝ × ℝ, |z.1 - z.2| ∂(ν₁.prod ν₂)) -
        (∫ z : ℝ × ℝ, |z.1 - z.2| ∂(ν₁.prod ν₁)) -
        (∫ z : ℝ × ℝ, |z.1 - z.2| ∂(ν₂.prod ν₂)) =
          2 * ∫ t : ℝ, (cdf ν₁ t - cdf ν₂ t) ^ 2 := by
  obtain ⟨hi12, hm12⟩ := integral_abs_sub_eq_integral_cdf ν₁ ν₂ h₁ h₂
  obtain ⟨hi11, hm11⟩ := integral_abs_sub_eq_integral_cdf ν₁ ν₁ h₁ h₁
  obtain ⟨hi22, hm22⟩ := integral_abs_sub_eq_integral_cdf ν₂ ν₂ h₂ h₂
  let f12 : ℝ → ℝ := fun t ↦ cdf ν₁ t + cdf ν₂ t - 2 * cdf ν₁ t * cdf ν₂ t
  let f11 : ℝ → ℝ := fun t ↦ cdf ν₁ t + cdf ν₁ t - 2 * cdf ν₁ t * cdf ν₁ t
  let f22 : ℝ → ℝ := fun t ↦ cdf ν₂ t + cdf ν₂ t - 2 * cdf ν₂ t * cdf ν₂ t
  have hcomb : (fun t : ℝ ↦ (cdf ν₁ t - cdf ν₂ t) ^ 2) =
      fun t ↦ f12 t - (1 / 2 : ℝ) * f11 t - (1 / 2 : ℝ) * f22 t := by
    ext t; dsimp [f12, f11, f22]; ring
  refine ⟨by rw [hcomb]; exact (hi12.sub (hi11.const_mul (1 / 2))).sub (hi22.const_mul (1 / 2)), ?_⟩
  have hint_eq : (∫ t : ℝ, (cdf ν₁ t - cdf ν₂ t) ^ 2) =
      (∫ t : ℝ, f12 t) - (1 / 2 : ℝ) * (∫ t : ℝ, f11 t) - (1 / 2 : ℝ) * (∫ t : ℝ, f22 t) := by
    rw [hcomb, integral_sub (f := fun t ↦ f12 t - (1 / 2 : ℝ) * f11 t)
        (g := fun t ↦ (1 / 2 : ℝ) * f22 t) (hi12.sub (hi11.const_mul _)) (hi22.const_mul _),
      integral_sub (f := f12) (g := fun t ↦ (1 / 2 : ℝ) * f11 t) hi12 (hi11.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hm12, hm11, hm22, hint_eq]; ring

private noncomputable def condXMeasure {R : ℕ} (μ : Measure (ℝ × Fin R)) (k : Fin R) : Measure ℝ :=
  (μ[|{w : ℝ × Fin R | w.2 = k}]).map Prod.fst

private lemma isProbabilityMeasure_condXMeasure {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] {k : Fin R} (hk : 0 < catProb μ k) :
    IsProbabilityMeasure (condXMeasure μ k) := by
  have hne0 : μ {w : ℝ × Fin R | w.2 = k} ≠ 0 := fun h0 ↦ by
    simp [catProb_def, Measure.real, h0] at hk
  have : IsProbabilityMeasure (μ[|{w : ℝ × Fin R | w.2 = k}]) := cond_isProbabilityMeasure hne0
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance

private lemma integrable_id_condXMeasure {R : ℕ} (μ : Measure (ℝ × Fin R))
    {k : Fin R} (hk : 0 < catProb μ k)
    (hint : Integrable (fun w : ℝ × Fin R ↦ w.1) μ) :
    Integrable id (condXMeasure μ k) := by
  have hne0 : μ {w : ℝ × Fin R | w.2 = k} ≠ 0 := fun h0 ↦ by
    simp [catProb_def, Measure.real, h0] at hk
  rw [condXMeasure, integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable]
  exact hint.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hne0)

private lemma integral_indicator_snd_eq {R : ℕ} (μ : Measure (ℝ × Fin R))
    {k : Fin R} (hk : 0 < catProb μ k) (f : ℝ × Fin R → ℝ) :
    (∫ w : ℝ × Fin R, ({w : ℝ × Fin R | w.2 = k}).indicator f w ∂μ) =
      catProb μ k * ∫ w : ℝ × Fin R, f w ∂(μ[|{w : ℝ × Fin R | w.2 = k}]) := by
  rw [integral_indicator (measurableSet_snd_eq k)]
  have hcond : μ[|{w : ℝ × Fin R | w.2 = k}] =
      (μ {w : ℝ × Fin R | w.2 = k})⁻¹ • μ.restrict {w : ℝ × Fin R | w.2 = k} := rfl
  rw [hcond, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, ← catProb_def,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]

private lemma setIntegral_prod_catBlock {R : ℕ} (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    {i j : Fin R} (hi : 0 < catProb μ i) (hj : 0 < catProb μ j)
    (hint : Integrable (fun w : ℝ × Fin R ↦ w.1) μ) :
    (∫ z : (ℝ × Fin R) × (ℝ × Fin R) in
        {w : ℝ × Fin R | w.2 = i} ×ˢ {w : ℝ × Fin R | w.2 = j}, |z.1.1 - z.2.1| ∂(μ.prod μ)) =
      catProb μ i * catProb μ j *
        ∫ x : ℝ × ℝ, |x.1 - x.2| ∂((condXMeasure μ i).prod (condXMeasure μ j)) := by
  have hne_i : μ {w : ℝ × Fin R | w.2 = i} ≠ 0 := fun h0 ↦ by
    simp [catProb_def, Measure.real, h0] at hi
  have hne_j : μ {w : ℝ × Fin R | w.2 = j} ≠ 0 := fun h0 ↦ by
    simp [catProb_def, Measure.real, h0] at hj
  have : IsProbabilityMeasure (μ[|{w : ℝ × Fin R | w.2 = i}]) := cond_isProbabilityMeasure hne_i
  have : IsProbabilityMeasure (μ[|{w : ℝ × Fin R | w.2 = j}]) := cond_isProbabilityMeasure hne_j
  have hint_prod : Integrable (fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦ |z.1.1 - z.2.1|) (μ.prod μ) := by
    simpa [Real.norm_eq_abs] using ((hint.comp_fst μ).sub (hint.comp_snd μ)).norm
  have hmeas_ij : MeasurableSet ({w : ℝ × Fin R | w.2 = i} ×ˢ {w : ℝ × Fin R | w.2 = j}) :=
    (measurableSet_snd_eq i).prod (measurableSet_snd_eq j)
  rw [← integral_indicator hmeas_ij, integral_prod _ (hint_prod.indicator hmeas_ij)]
  have hcond_eq : (condXMeasure μ i).prod (condXMeasure μ j) =
      ((μ[|{w : ℝ × Fin R | w.2 = i}]).prod (μ[|{w : ℝ × Fin R | w.2 = j}])).map
        (Prod.map Prod.fst Prod.fst) := Measure.map_prod_map _ _ measurable_fst measurable_fst
  have hint_fn : AEStronglyMeasurable (fun x : ℝ × ℝ ↦ |x.1 - x.2|)
      (((μ[|{w : ℝ × Fin R | w.2 = i}]).prod (μ[|{w : ℝ × Fin R | w.2 = j}])).map
        (Prod.map Prod.fst Prod.fst)) :=
    (continuous_abs.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  rw [hcond_eq, integral_map (measurable_fst.prodMap measurable_fst).aemeasurable hint_fn]
  have hint_cond : Integrable (fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦ |z.1.1 - z.2.1|)
      ((μ[|{w : ℝ × Fin R | w.2 = i}]).prod (μ[|{w : ℝ × Fin R | w.2 = j}])) := by
    have hc1 : Integrable (fun w : ℝ × Fin R ↦ w.1) (μ[|{w : ℝ × Fin R | w.2 = i}]) :=
      hint.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hne_i)
    have hc2 : Integrable (fun w : ℝ × Fin R ↦ w.1) (μ[|{w : ℝ × Fin R | w.2 = j}]) :=
      hint.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hne_j)
    simpa [Real.norm_eq_abs] using ((hc1.comp_fst _).sub (hc2.comp_snd _)).norm
  change _ = catProb μ i * catProb μ j *
    ∫ z : (ℝ × Fin R) × (ℝ × Fin R), |z.1.1 - z.2.1|
      ∂((μ[|{w : ℝ × Fin R | w.2 = i}]).prod (μ[|{w : ℝ × Fin R | w.2 = j}]))
  rw [integral_prod _ hint_cond]
  have hinner_eq : ∀ w₁ : ℝ × Fin R,
      (∫ w₂ : ℝ × Fin R,
        ({w : ℝ × Fin R | w.2 = i} ×ˢ {w : ℝ × Fin R | w.2 = j}).indicator
          (fun z ↦ |z.1.1 - z.2.1|) (w₁, w₂) ∂μ) =
      (if w₁.2 = i then catProb μ j *
        ∫ w₂ : ℝ × Fin R, |w₁.1 - w₂.1| ∂(μ[|{w : ℝ × Fin R | w.2 = j}]) else 0) := by
    intro w₁; by_cases hw1 : w₁.2 = i
    · have hind : (fun w₂ : ℝ × Fin R ↦
          ({w : ℝ × Fin R | w.2 = i} ×ˢ {w : ℝ × Fin R | w.2 = j}).indicator
            (fun z ↦ |z.1.1 - z.2.1|) (w₁, w₂)) =
          ({w : ℝ × Fin R | w.2 = j}).indicator (fun w₂ ↦ |w₁.1 - w₂.1|) := by
        ext w₂; simp only [indicator, mem_prod, mem_ofPred_eq, hw1, true_and]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hw1).elim), hind, integral_indicator_snd_eq μ hj]
    · have hind : (fun w₂ : ℝ × Fin R ↦
          ({w : ℝ × Fin R | w.2 = i} ×ˢ {w : ℝ × Fin R | w.2 = j}).indicator
            (fun z ↦ |z.1.1 - z.2.1|) (w₁, w₂)) = 0 := by
        ext w₂; simp [indicator, hw1]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hw1 h).elim), hind]; simp
  simp_rw [hinner_eq]
  have hind_outer :
      (fun w₁ : ℝ × Fin R ↦ if w₁.2 = i then catProb μ j *
        ∫ w₂ : ℝ × Fin R, |w₁.1 - w₂.1| ∂(μ[|{w : ℝ × Fin R | w.2 = j}]) else 0) =
      ({w : ℝ × Fin R | w.2 = i}).indicator
        (fun w₁ ↦ catProb μ j *
          ∫ w₂ : ℝ × Fin R, |w₁.1 - w₂.1| ∂(μ[|{w : ℝ × Fin R | w.2 = j}])) := by
    ext w₁; simp only [indicator, mem_ofPred_eq]
  rw [hind_outer, integral_indicator_snd_eq μ hi, integral_const_mul, mul_assoc]

private lemma cmUnivariate_eq_sum_cdf_sq {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hp : ∀ k : Fin R, 0 < catProb μ k)
    (hint : Integrable (fun w : ℝ × Fin R ↦ w.1) μ) :
    cmUnivariate μ =
      (1 / 2 : ℝ) * ∑ i : Fin R, ∑ j : Fin R,
        catProb μ i * catProb μ j *
          (2 * ∫ t : ℝ, (cdf (condXMeasure μ i) t - cdf (condXMeasure μ j) t) ^ 2) := by
  have hint_prod : Integrable (fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦ |z.1.1 - z.2.1|) (μ.prod μ) := by
    simpa [Real.norm_eq_abs] using ((hint.comp_fst μ).sub (hint.comp_snd μ)).norm
  have hint_full : Integrable
      (fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦
        |z.1.1 - z.2.1| * catWeight (catProb μ) z.1.2 z.2.2) (μ.prod μ) := by
    simpa [mul_comm] using Integrable.bdd_mul hint_prod
      (measurable_catWeight (catProb μ)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ abs_catWeight_le _ _ _)
  let B : Fin R × Fin R → Set ((ℝ × Fin R) × (ℝ × Fin R)) :=
    fun ij ↦ {w : ℝ × Fin R | w.2 = ij.1} ×ˢ {w : ℝ × Fin R | w.2 = ij.2}
  have hB_part : (⋃ ij ∈ (Finset.univ : Finset (Fin R × Fin R)), B ij) = univ := by ext z; simp [B]
  have hB_disj :
      ((Finset.univ : Finset (Fin R × Fin R)) : Set (Fin R × Fin R)).PairwiseDisjoint B :=
    fun a _ b _ hab ↦ Set.disjoint_left.mpr fun z hza hzb ↦
      hab (Prod.ext (hza.1.symm.trans hzb.1) (hza.2.symm.trans hzb.2))
  have hB_meas : ∀ ij : Fin R × Fin R, MeasurableSet (B ij) :=
    fun ij ↦ (measurableSet_snd_eq ij.1).prod (measurableSet_snd_eq ij.2)
  rw [cmUnivariate_def, cmUnivariateWithProbs_def, ← setIntegral_univ, ← hB_part,
    integral_biUnion_finset Finset.univ (fun ij _ ↦ hB_meas ij) hB_disj
      (fun _ _ ↦ hint_full.integrableOn), Fintype.sum_prod_type]
  let m : Fin R → Fin R → ℝ := fun i j ↦
    ∫ x : ℝ × ℝ, |x.1 - x.2| ∂((condXMeasure μ i).prod (condXMeasure μ j))
  have hblock : ∀ i j : Fin R,
      (∫ z in B (i, j), |z.1.1 - z.2.1| * catWeight (catProb μ) z.1.2 z.2.2 ∂(μ.prod μ)) =
        catProb μ i * catProb μ j * m i j * catWeight (catProb μ) i j := by
    intro i j
    have hcongr : EqOn
        (fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦
          |z.1.1 - z.2.1| * catWeight (catProb μ) z.1.2 z.2.2)
        (fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦
          |z.1.1 - z.2.1| * catWeight (catProb μ) i j) (B (i, j)) := by
      intro z hz; simp only [B, mem_prod, mem_ofPred_eq] at hz; dsimp only; rw [hz.1, hz.2]
    rw [setIntegral_congr_fun (hB_meas (i, j)) hcongr, integral_mul_const,
      setIntegral_prod_catBlock μ (hp i) (hp j) hint]
  simp_rw [hblock]
  have hsum_expand :
      (∑ i : Fin R, ∑ j : Fin R,
        catProb μ i * catProb μ j * m i j * catWeight (catProb μ) i j) =
      (∑ i : Fin R, ∑ j : Fin R, catProb μ i * catProb μ j * m i j) -
        ∑ i : Fin R, catProb μ i * m i i := by
    have hsplit : ∀ i j : Fin R,
        catProb μ i * catProb μ j * m i j * catWeight (catProb μ) i j =
          catProb μ i * catProb μ j * m i j - if i = j then catProb μ i * m i i else 0 := by
      intro i j; by_cases hij : i = j
      · subst hij; simp only [catWeight_eq_one_sub_inv, ↓reduceIte]
        have hi_ne : catProb μ i ≠ 0 := (hp i).ne'; field_simp
      · rw [catWeight_eq_one_of_ne _ hij, ite_eq_right_iff.mpr (fun h ↦ (hij h).elim)]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp
  have hsymm :
      (∑ i : Fin R, ∑ j : Fin R, catProb μ i * catProb μ j * m i j) -
        ∑ i : Fin R, catProb μ i * m i i =
      (1 / 2 : ℝ) * ∑ i : Fin R, ∑ j : Fin R,
        catProb μ i * catProb μ j * (2 * m i j - m i i - m j j) := by
    have hrow : ∀ a : Fin R → ℝ,
        (∑ i : Fin R, ∑ j : Fin R, catProb μ i * catProb μ j * a i) =
          ∑ i : Fin R, catProb μ i * a i := fun a ↦
      Finset.sum_congr rfl fun i _ ↦ by
        have hfac : (∑ j : Fin R, catProb μ i * catProb μ j * a i) =
            (catProb μ i * a i) * ∑ j : Fin R, catProb μ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hfac, sum_catProb_eq_one, mul_one]
    have h1 := hrow (fun i ↦ m i i)
    have h2 : (∑ i : Fin R, ∑ j : Fin R, catProb μ i * catProb μ j * m j j) =
        ∑ j : Fin R, catProb μ j * m j j := by
      rw [Finset.sum_comm]
      simp_rw [mul_comm (catProb μ _) (catProb μ _)]
      exact hrow (fun j ↦ m j j)
    have hdist : (∑ i : Fin R, ∑ j : Fin R,
        catProb μ i * catProb μ j * (2 * m i j - m i i - m j j)) =
      2 * (∑ i : Fin R, ∑ j : Fin R, catProb μ i * catProb μ j * m i j) -
        (∑ i : Fin R, ∑ j : Fin R, catProb μ i * catProb μ j * m i i) -
        (∑ i : Fin R, ∑ j : Fin R, catProb μ i * catProb μ j * m j j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; refine congrArg₂ (· - ·) ?_ rfl
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdist, h1, h2]; ring
  rw [hsum_expand, hsymm]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have : IsProbabilityMeasure (condXMeasure μ i) := isProbabilityMeasure_condXMeasure μ (hp i)
  have : IsProbabilityMeasure (condXMeasure μ j) := isProbabilityMeasure_condXMeasure μ (hp j)
  rw [(integrable_cdf_sq_diff (condXMeasure μ i) (condXMeasure μ j)
    (integrable_id_condXMeasure μ (hp i) hint) (integrable_id_condXMeasure μ (hp j) hint)).2]

/-- **Lemma 1 (Nonnegativity)**: For any joint probability measure $\mu$ on
$\mathbb{R} \times \mathrm{Fin}\,R$ with $p_k > 0$ and $\mathbb{E}|X| < \infty$,
$\mathrm{CM}(\mu) \ge 0$. -/
theorem cmUnivariate_nonneg {R : ℕ} (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hp : ∀ k : Fin R, 0 < catProb μ k)
    (hint : Integrable (fun w : ℝ × Fin R ↦ w.1) μ) :
    0 ≤ cmUnivariate μ := by
  rw [cmUnivariate_eq_sum_cdf_sq μ hp hint]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (mul_nonneg (hp i).le (hp j).le)
    (mul_nonneg (by norm_num) (integral_nonneg fun t ↦ sq_nonneg _))

private lemma stieltjes_eq_of_ae_eq (f g : StieltjesFunction ℝ) (h : (f : ℝ → ℝ) =ᵐ[volume] g) :
    f = g := by
  ext x; by_contra hne
  have hcont : ContinuousWithinAt (fun t : ℝ ↦ f t - g t) (Ici x) x :=
    (f.right_continuous x).sub (g.right_continuous x)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont |f x - g x|
    (abs_pos.mpr (sub_ne_zero.mpr hne))
  have hsub : Ioo x (x + δ) ⊆ {t : ℝ | f t ≠ g t} := by
    intro t ht hfg
    have hdist : dist t x < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2]
    have hb := hball (le_of_lt ht.1) hdist
    rw [hfg, sub_self, Real.dist_eq, zero_sub, abs_neg] at hb; exact lt_irrefl _ hb
  have hvol0 : volume (Ioo x (x + δ)) = 0 := measure_mono_null hsub (ae_iff.mp h)
  rw [Real.volume_Ioo] at hvol0; simp at hvol0; linarith

/-- **Lemma 1 (Conditional law characterization)**: $\mathrm{CM}(\mu) = 0$ if and only if all
conditional distributions $\mathcal{L}(X \mid Y = k)$ coincide across $k \in \mathrm{Fin}\,R$. -/
theorem cmUnivariate_eq_zero_iff_cond_eq {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hp : ∀ k : Fin R, 0 < catProb μ k)
    (hint : Integrable (fun w : ℝ × Fin R ↦ w.1) μ) :
    cmUnivariate μ = 0 ↔
      ∀ i j : Fin R,
        (μ[|{w : ℝ × Fin R | w.2 = i}]).map Prod.fst =
          (μ[|{w : ℝ × Fin R | w.2 = j}]).map Prod.fst := by
  change cmUnivariate μ = 0 ↔ ∀ i j : Fin R, condXMeasure μ i = condXMeasure μ j
  have hnn : ∀ i j : Fin R, 0 ≤ catProb μ i * catProb μ j *
      (2 * ∫ t : ℝ, (cdf (condXMeasure μ i) t - cdf (condXMeasure μ j) t) ^ 2) := fun i j ↦
    mul_nonneg (mul_nonneg (hp i).le (hp j).le)
      (mul_nonneg (by norm_num) (integral_nonneg fun t ↦ sq_nonneg _))
  rw [cmUnivariate_eq_sum_cdf_sq μ hp hint, mul_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn i j)]
  constructor
  · intro hall i j
    have hij := hall i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ hnn i j')] at hij
    have hterm := hij j (Finset.mem_univ j)
    have hint0 : ∫ t : ℝ, (cdf (condXMeasure μ i) t - cdf (condXMeasure μ j) t) ^ 2 = 0 :=
      (mul_eq_zero.mp (by linarith : (catProb μ i * catProb μ j * 2) *
        ∫ t : ℝ, (cdf (condXMeasure μ i) t - cdf (condXMeasure μ j) t) ^ 2 = 0)).resolve_left
        (mul_pos (mul_pos (hp i) (hp j)) (by norm_num)).ne'
    have : IsProbabilityMeasure (condXMeasure μ i) := isProbabilityMeasure_condXMeasure μ (hp i)
    have : IsProbabilityMeasure (condXMeasure μ j) := isProbabilityMeasure_condXMeasure μ (hp j)
    have hsq_int := (integrable_cdf_sq_diff (condXMeasure μ i) (condXMeasure μ j)
      (integrable_id_condXMeasure μ (hp i) hint)
      (integrable_id_condXMeasure μ (hp j) hint)).1
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun t ↦ sq_nonneg _) hsq_int).mp hint0
    exact Measure.eq_of_cdf _ _ (stieltjes_eq_of_ae_eq _ _
      (hae0.mono fun t ht ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp ht)))
  · intro hcond i _
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hnn i j)]
    intro j _; rw [hcond i j]; simp

/-- **Lemma 1 (Independence characterization)**: For real-valued $X$ and categorical $Y$ on a
probability space $P$ with $\mathbb{E}|X| < \infty$ and $\mathbb{P}(Y = k) > 0$ for all $k$,
$\mathrm{CM}(X, Y) = 0 \iff X \perp Y$. -/
theorem cmUnivariateRV_eq_zero_iff_indepFun {Ω : Type*} [MeasurableSpace Ω] {R : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} {Y : Ω → Fin R}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_int : Integrable X P) (hp : ∀ k : Fin R, 0 < P.real {ω | Y ω = k}) :
    cmUnivariateRV P X Y = 0 ↔ IndepFun X Y P := by
  classical
  let μ : Measure (ℝ × Fin R) := P.map fun ω ↦ (X ω, Y ω)
  have hXY_meas : Measurable (fun ω ↦ (X ω, Y ω)) := hX_meas.prodMk hY_meas
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hXY_meas.aemeasurable).mpr inferInstance
  have hpμ : ∀ k : Fin R, 0 < catProb μ k := fun k ↦ by
    have hpre : (fun ω ↦ (X ω, Y ω)) ⁻¹' {w : ℝ × Fin R | w.2 = k} = {ω | Y ω = k} := rfl
    rw [catProb_def, Measure.real, Measure.map_apply hXY_meas (measurableSet_snd_eq k), hpre]
    exact hp k
  have hintμ : Integrable (fun w : ℝ × Fin R ↦ w.1) μ := by
    rw [integrable_map_measure measurable_fst.aestronglyMeasurable hXY_meas.aemeasurable]
    exact hX_int
  rw [cmUnivariateRV_def]
  change cmUnivariate μ = 0 ↔ IndepFun X Y P
  rw [cmUnivariate_eq_zero_iff_cond_eq μ hpμ hintμ, indepFun_iff_measure_inter_preimage_eq_mul]
  have hmap_apply : ∀ (A : Set ℝ) (B : Set (Fin R)),
      MeasurableSet A → MeasurableSet B → P (X ⁻¹' A ∩ Y ⁻¹' B) = μ (A ×ˢ B) :=
    fun A B hA hB ↦ (Measure.map_apply hXY_meas (hA.prod hB)).symm
  have hmapX : ∀ A : Set ℝ, MeasurableSet A → P (X ⁻¹' A) = μ (A ×ˢ univ) :=
    fun A hA ↦ by simpa using hmap_apply A univ hA MeasurableSet.univ
  have hmapY : ∀ B : Set (Fin R), MeasurableSet B → P (Y ⁻¹' B) = μ (univ ×ˢ B) :=
    fun B hB ↦ by simpa using hmap_apply univ B MeasurableSet.univ hB
  have hcond_k : ∀ k : Fin R, μ[|{w : ℝ × Fin R | w.2 = k}] =
      (μ {w : ℝ × Fin R | w.2 = k})⁻¹ • μ.restrict {w : ℝ × Fin R | w.2 = k} := fun _ ↦ rfl
  have hinter : ∀ (A : Set ℝ) (k : Fin R),
      Prod.fst ⁻¹' A ∩ {w : ℝ × Fin R | w.2 = k} = A ×ˢ {k} := fun A k ↦ by
    ext w; simp [and_comm]
  constructor
  · intro hcond A B hA hB
    have hnonempty : Nonempty (Fin R) := by
      by_contra hempty
      have : IsEmpty (Fin R) := not_nonempty_iff.mp hempty
      have huniv : (univ : Set Ω) = ∅ := by ext ω; exact isEmptyElim (Y ω)
      exact zero_ne_one (α := ℝ≥0∞) (by simpa [huniv] using (measure_univ (μ := P)))
    obtain ⟨k₀⟩ := hnonempty
    have hcond_val : ∀ k : Fin R, μ (A ×ˢ {k}) = μ {w : ℝ × Fin R | w.2 = k} *
        ((μ[|{w : ℝ × Fin R | w.2 = k₀}]).map Prod.fst) A := fun k ↦ by
      rw [← hcond k k₀, Measure.map_apply measurable_fst hA, hcond_k, smul_apply, smul_eq_mul,
        Measure.restrict_apply (measurable_fst hA), hinter]
      have hne0 : μ {w : ℝ × Fin R | w.2 = k} ≠ 0 := fun h0 ↦ by
        have hk := hpμ k; simp [catProb_def, Measure.real, h0] at hk
      rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 (measure_ne_top μ _), one_mul]
    have hdisj : Pairwise fun i j : Fin R ↦ Disjoint (A ×ˢ ({i} : Set (Fin R))) (A ×ˢ {j}) :=
      fun i j hij ↦ Set.disjoint_left.mpr fun w hwi hwj ↦ hij (hwi.2.symm.trans hwj.2)
    have hdisj' : Pairwise fun i j : Fin R ↦
        Disjoint {w : ℝ × Fin R | w.2 = i} {w : ℝ × Fin R | w.2 = j} :=
      fun i j hij ↦ Set.disjoint_left.mpr fun w hwi hwj ↦ hij (hwi.symm.trans hwj)
    have hsum_univ : μ (A ×ˢ univ) =
        ((μ[|{w : ℝ × Fin R | w.2 = k₀}]).map Prod.fst) A := by
      have hunion : (A ×ˢ univ : Set (ℝ × Fin R)) = ⋃ k : Fin R, A ×ˢ {k} := by ext w; simp
      rw [hunion, measure_iUnion hdisj (fun k ↦ hA.prod (measurableSet_singleton k)), tsum_fintype]
      simp_rw [hcond_val, ← Finset.sum_mul]
      have htot : (∑ k : Fin R, μ {w : ℝ × Fin R | w.2 = k}) = 1 := by
        have hpart : (⋃ k : Fin R, {w : ℝ × Fin R | w.2 = k}) = univ := by ext w; simp
        have hu : μ (⋃ k : Fin R, {w : ℝ × Fin R | w.2 = k}) =
            ∑ k : Fin R, μ {w : ℝ × Fin R | w.2 = k} := by
          rw [measure_iUnion hdisj' measurableSet_snd_eq, tsum_fintype]
        rw [hpart, measure_univ] at hu; exact hu.symm
      rw [htot, one_mul]
    let sB : Finset (Fin R) := Finset.univ.filter (fun k ↦ k ∈ B)
    have hunionB : (A ×ˢ B : Set (ℝ × Fin R)) = ⋃ k ∈ sB, A ×ˢ {k} := by ext w; simp [sB]
    have hunionB' : (univ ×ˢ B : Set (ℝ × Fin R)) = ⋃ k ∈ sB, {w : ℝ × Fin R | w.2 = k} := by
      ext w; simp [sB]
    rw [hmap_apply A B hA hB, hmapX A hA, hmapY B hB, hsum_univ, hunionB,
      measure_biUnion_finset (fun _ _ _ _ hij ↦ hdisj hij)
        (fun k _ ↦ hA.prod (measurableSet_singleton k)),
      hunionB', measure_biUnion_finset (fun _ _ _ _ hij ↦ hdisj' hij)
        (fun k _ ↦ measurableSet_snd_eq k)]
    simp_rw [hcond_val, ← Finset.sum_mul, mul_comm]
  · intro hindep i j
    ext A hA
    rw [Measure.map_apply measurable_fst hA, Measure.map_apply measurable_fst hA]
    have hcond_eq : ∀ k : Fin R,
        (μ[|{w : ℝ × Fin R | w.2 = k}]) (Prod.fst ⁻¹' A) = P (X ⁻¹' A) := fun k ↦ by
      rw [hcond_k, smul_apply, smul_eq_mul, Measure.restrict_apply (measurable_fst hA), hinter]
      have hsetk : {w : ℝ × Fin R | w.2 = k} = univ ×ˢ ({k} : Set (Fin R)) := by ext w; simp
      rw [← hmap_apply A {k} hA (measurableSet_singleton k),
        hindep A {k} hA (measurableSet_singleton k), hsetk,
        ← hmapY {k} (measurableSet_singleton k)]
      have hne0 : P (Y ⁻¹' {k}) ≠ 0 := fun h0 ↦ by
        change P {ω | Y ω = k} = 0 at h0
        have hk := hp k; simp [Measure.real, h0] at hk
      rw [mul_left_comm, ENNReal.inv_mul_cancel hne0 (measure_ne_top P _), mul_one]
    rw [hcond_eq i, hcond_eq j]

end Papers.arxiv_2610_34932
