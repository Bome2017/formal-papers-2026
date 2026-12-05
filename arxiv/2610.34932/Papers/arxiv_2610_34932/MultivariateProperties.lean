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

public import Papers.arxiv_2610_34932.PopulationProperties

import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Multivariate Population Properties of the $L_1$ Categorical Covariance Measure

Formalizes Section 2.2 (Lemma 2) of Suresh, Kattumannil, and Ghosh (`arXiv:2610.34932v1`) and the
associated $p = 2, R = 2$ counterexamples to joint-independence sufficiency under standard Lean
axioms:

- **Lemma 2** (`cmMultivariate_eq_sum_coord`, `cmMultivariateRV_nonneg`,
  `cmMultivariateRV_eq_zero_iff_forall_coord_indepFun`,
  `cmMultivariateRV_eq_zero_iff_indepFun_fin_one`): additive coordinate decomposition
  $\mathrm{CM}(\mathbf{X}, Y) = \sum_{j=1}^p \mathrm{CM}(X_j, Y)$, nonnegativity, exact equivalence
  with coordinate-wise independence $\forall j,\, X_j \perp Y$, and joint independence when $p = 1$.
- **Counterexamples for $p \ge 2$** (`exists_cmMultivariate_eq_zero_and_not_indepFun`,
  `exists_nullSingleton_cmMultivariate_eq_zero_and_not_indepFun`): a finite $6$-atom witness and an
  atomless uniform-mixture witness (`NullSingletonClass` on the joint and coordinate $X$-marginals)
  on $\mathbb{R}^2 \times \mathrm{Fin}\,2$ with $\mathrm{CM} = 0$ and $X_1 \perp Y$, $X_2 \perp Y$,
  yet $(X_1, X_2) \not\perp Y$.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_34932

/-! ### Lemma 2: Multivariate Decomposition and $p = 2$ Counterexample (Section 2.2) -/

private lemma catProb_map_coord {p R : ℕ} (μ : Measure ((Fin p → ℝ) × Fin R)) (j : Fin p) :
    catProb (μ.map fun w : (Fin p → ℝ) × Fin R ↦ (w.1 j, w.2)) = catProb μ := by
  ext k
  have hmeas : Measurable (fun w : (Fin p → ℝ) × Fin R ↦ (w.1 j, w.2)) :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
  have hpre : (fun w : (Fin p → ℝ) × Fin R ↦ (w.1 j, w.2)) ⁻¹' {u : ℝ × Fin R | u.2 = k} =
      {w : (Fin p → ℝ) × Fin R | w.2 = k} := rfl
  rw [catProb_def, catProb_def, Measure.real, Measure.real,
    Measure.map_apply hmeas (measurableSet_snd_eq k), hpre]

/-- **Lemma 2 (Additive coordinate decomposition)**: For $\mathbf{X} \in \mathbb{R}^p$ with
integrable coordinates, $\mathrm{CM}(\mathbf{X}, Y) = \sum_{j=1}^p \mathrm{CM}(X_j, Y)$. -/
theorem cmMultivariate_eq_sum_coord {p R : ℕ} (μ : Measure ((Fin p → ℝ) × Fin R))
    [IsProbabilityMeasure μ]
    (hint : ∀ j : Fin p, Integrable (fun w : (Fin p → ℝ) × Fin R ↦ w.1 j) μ) :
    cmMultivariate μ = ∑ j : Fin p, cmUnivariate (μ.map fun w ↦ (w.1 j, w.2)) := by
  have hint_coord : ∀ j : Fin p,
      Integrable
        (fun z : ((Fin p → ℝ) × Fin R) × ((Fin p → ℝ) × Fin R) ↦
          |z.1.1 j - z.2.1 j| * catWeight (catProb μ) z.1.2 z.2.2) (μ.prod μ) := by
    intro j
    have habs : Integrable
        (fun z : ((Fin p → ℝ) × Fin R) × ((Fin p → ℝ) × Fin R) ↦ |z.1.1 j - z.2.1 j|)
        (μ.prod μ) := by
      simpa [Real.norm_eq_abs] using (((hint j).comp_fst μ).sub ((hint j).comp_snd μ)).norm
    simpa [mul_comm] using Integrable.bdd_mul habs
      (measurable_catWeight (catProb μ)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ abs_catWeight_le _ _ _)
  have hcoord_eq : ∀ j : Fin p,
      cmUnivariate (μ.map fun w : (Fin p → ℝ) × Fin R ↦ (w.1 j, w.2)) =
        ∫ z : ((Fin p → ℝ) × Fin R) × ((Fin p → ℝ) × Fin R),
          |z.1.1 j - z.2.1 j| * catWeight (catProb μ) z.1.2 z.2.2 ∂(μ.prod μ) := by
    intro j
    let φ : (Fin p → ℝ) × Fin R → ℝ × Fin R := fun w ↦ (w.1 j, w.2)
    have hφ : Measurable φ := ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
    have hmap_prod : (μ.map φ).prod (μ.map φ) = (μ.prod μ).map (Prod.map φ φ) :=
      Measure.map_prod_map μ μ hφ hφ
    have hint_tgt :
        AEStronglyMeasurable
          (fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦
            |z.1.1 - z.2.1| * catWeight (catProb μ) z.1.2 z.2.2)
          ((μ.prod μ).map (Prod.map φ φ)) :=
      (((continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable.comp
        (measurable_fst.prodMap measurable_fst)).mul
        (measurable_catWeight (catProb μ))).aestronglyMeasurable
    rw [cmUnivariate_def, cmUnivariateWithProbs_def, catProb_map_coord, hmap_prod,
      integral_map (hφ.prodMap hφ).aemeasurable hint_tgt]
    rfl
  simp_rw [hcoord_eq]
  rw [← integral_finsetSum _ (fun j _ ↦ hint_coord j), cmMultivariate_def,
    cmMultivariateWithProbs_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [l1Dist_def, Finset.sum_mul]

private lemma map_coord_eq_rv {Ω : Type*} [MeasurableSpace Ω] {p R : ℕ}
    (P : Measure Ω) {X : Ω → Fin p → ℝ} {Y : Ω → Fin R}
    (hX_meas : Measurable X) (hY_meas : Measurable Y) (j : Fin p) :
    (P.map fun ω ↦ (X ω, Y ω)).map (fun w : (Fin p → ℝ) × Fin R ↦ (w.1 j, w.2)) =
      P.map fun ω ↦ (X ω j, Y ω) := by
  have hXY : Measurable (fun ω ↦ (X ω, Y ω)) := hX_meas.prodMk hY_meas
  have hφ : Measurable (fun w : (Fin p → ℝ) × Fin R ↦ (w.1 j, w.2)) :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_map hφ hXY]
  rfl

private lemma cmUnivariate_coord_nonneg {Ω : Type*} [MeasurableSpace Ω] {p R : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → Fin p → ℝ} {Y : Ω → Fin R}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_int : ∀ j : Fin p, Integrable (fun ω ↦ X ω j) P)
    (hp : ∀ k : Fin R, 0 < P.real {ω | Y ω = k}) (j : Fin p) :
    0 ≤ cmUnivariate ((P.map fun ω ↦ (X ω, Y ω)).map fun w ↦ (w.1 j, w.2)) := by
  rw [map_coord_eq_rv P hX_meas hY_meas j]
  let ν := P.map fun ω ↦ (X ω j, Y ω)
  have hmeas : Measurable (fun ω ↦ (X ω j, Y ω)) :=
    ((measurable_pi_apply j).comp hX_meas).prodMk hY_meas
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  refine cmUnivariate_nonneg ν ?_ ?_
  · intro k
    rw [catProb_def, Measure.real, Measure.map_apply hmeas (measurableSet_snd_eq k)]
    exact hp k
  · rw [integrable_map_measure measurable_fst.aestronglyMeasurable hmeas.aemeasurable]
    exact hX_int j

private lemma integrable_coord_map_joint {Ω : Type*} [MeasurableSpace Ω] {p R : ℕ}
    (P : Measure Ω) {X : Ω → Fin p → ℝ} {Y : Ω → Fin R}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_int : ∀ j : Fin p, Integrable (fun ω ↦ X ω j) P) (j : Fin p) :
    Integrable (fun w : (Fin p → ℝ) × Fin R ↦ w.1 j) (P.map fun ω ↦ (X ω, Y ω)) := by
  change Integrable ((fun v : Fin p → ℝ ↦ v j) ∘ Prod.fst) (P.map fun ω ↦ (X ω, Y ω))
  rw [integrable_map_measure ((measurable_pi_apply j).comp measurable_fst).aestronglyMeasurable
    (hX_meas.prodMk hY_meas).aemeasurable]
  exact hX_int j

/-- **Lemma 2 (Nonnegativity)**: For $\mathbf{X} \in \mathbb{R}^p$ with integrable coordinates
and $p_k > 0$, $\mathrm{CM}(\mathbf{X}, Y) \ge 0$. -/
theorem cmMultivariateRV_nonneg {Ω : Type*} [MeasurableSpace Ω] {p R : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → Fin p → ℝ} {Y : Ω → Fin R}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_int : ∀ j : Fin p, Integrable (fun ω ↦ X ω j) P)
    (hp : ∀ k : Fin R, 0 < P.real {ω | Y ω = k}) :
    0 ≤ cmMultivariateRV P X Y := by
  let μ : Measure ((Fin p → ℝ) × Fin R) := P.map fun ω ↦ (X ω, Y ω)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas.prodMk hY_meas).aemeasurable).mpr inferInstance
  rw [cmMultivariateRV_def]
  change 0 ≤ cmMultivariate μ
  rw [cmMultivariate_eq_sum_coord μ (integrable_coord_map_joint P hX_meas hY_meas hX_int)]
  exact Finset.sum_nonneg fun j _ ↦ cmUnivariate_coord_nonneg P hX_meas hY_meas hX_int hp j

/-- **Lemma 2 (Coordinate-wise independence characterization)**:
$\mathrm{CM}(\mathbf{X}, Y) = 0$ if and only if each coordinate $X_j$ is independent of $Y$. -/
theorem cmMultivariateRV_eq_zero_iff_forall_coord_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {p R : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → Fin p → ℝ} {Y : Ω → Fin R}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_int : ∀ j : Fin p, Integrable (fun ω ↦ X ω j) P)
    (hp : ∀ k : Fin R, 0 < P.real {ω | Y ω = k}) :
    cmMultivariateRV P X Y = 0 ↔ ∀ j : Fin p, IndepFun (fun ω ↦ X ω j) Y P := by
  let μ : Measure ((Fin p → ℝ) × Fin R) := P.map fun ω ↦ (X ω, Y ω)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas.prodMk hY_meas).aemeasurable).mpr inferInstance
  rw [cmMultivariateRV_def]
  change cmMultivariate μ = 0 ↔ ∀ j : Fin p, IndepFun (fun ω ↦ X ω j) Y P
  rw [cmMultivariate_eq_sum_coord μ (integrable_coord_map_joint P hX_meas hY_meas hX_int),
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
      cmUnivariate_coord_nonneg P hX_meas hY_meas hX_int hp j)]
  refine ⟨fun h j ↦ ?_, fun h j _ ↦ ?_⟩
  · have hj := h j (Finset.mem_univ j)
    change cmUnivariate ((P.map fun ω ↦ (X ω, Y ω)).map fun w ↦ (w.1 j, w.2)) = 0 at hj
    rw [map_coord_eq_rv P hX_meas hY_meas j] at hj
    exact (cmUnivariateRV_eq_zero_iff_indepFun P ((measurable_pi_apply j).comp hX_meas)
      hY_meas (hX_int j) hp).mp hj
  · change cmUnivariate ((P.map fun ω ↦ (X ω, Y ω)).map fun w ↦ (w.1 j, w.2)) = 0
    rw [map_coord_eq_rv P hX_meas hY_meas j]
    exact (cmUnivariateRV_eq_zero_iff_indepFun P ((measurable_pi_apply j).comp hX_meas)
      hY_meas (hX_int j) hp).mpr (h j)

/-- **Lemma 2 ($p = 1$ equivalence)**: When $p = 1$, $\mathrm{CM}(\mathbf{X}, Y) = 0$ is
equivalent to joint independence $\mathbf{X} \perp Y$. -/
theorem cmMultivariateRV_eq_zero_iff_indepFun_fin_one {Ω : Type*} [MeasurableSpace Ω] {R : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → Fin 1 → ℝ} {Y : Ω → Fin R}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_int : ∀ j : Fin 1, Integrable (fun ω ↦ X ω j) P)
    (hp : ∀ k : Fin R, 0 < P.real {ω | Y ω = k}) :
    cmMultivariateRV P X Y = 0 ↔ IndepFun X Y P := by
  rw [cmMultivariateRV_eq_zero_iff_forall_coord_indepFun P hX_meas hY_meas hX_int hp,
    Fin.forall_fin_one]
  constructor
  · intro h0
    have hcomp : (fun ω ↦ (fun _ : Fin 1 ↦ X ω 0)) = X := by
      ext ω j; fin_cases j; rfl
    rw [← hcomp]
    exact h0.comp (measurable_pi_iff.mpr fun _ ↦ measurable_id) measurable_id
  · intro hXY
    exact hXY.comp (measurable_pi_apply 0) measurable_id

private def pairVec (x y : ℝ) : Fin 2 → ℝ := fun i ↦ if i = 0 then x else y

@[simp]
private lemma pairVec_zero (x y : ℝ) : pairVec x y 0 = x := rfl

@[simp]
private lemma pairVec_one (x y : ℝ) : pairVec x y 1 = y := rfl

private lemma pairVec_ne_of_fst_ne {x₁ y₁ x₂ y₂ : ℝ} (hx : x₁ ≠ x₂) :
    pairVec x₁ y₁ ≠ pairVec x₂ y₂ := fun h ↦ hx (congr_fun h 0)

private lemma pairVec_ne_of_snd_ne {x₁ y₁ x₂ y₂ : ℝ} (hy : y₁ ≠ y₂) :
    pairVec x₁ y₁ ≠ pairVec x₂ y₂ := fun h ↦ hy (congr_fun h 1)

/-- **Counterexample for $p \ge 2$**: On $\mathbb{R}^2 \times \mathrm{Fin}\,2$, there exists a
joint probability law $\mu$ with strictly positive category probabilities and integrable
coordinates such that $\mathrm{CM}(\mu) = 0$ (both coordinates are marginally independent of $Y$)
yet $(\mathbf{X}, Y)$ are not jointly independent. -/
theorem exists_cmMultivariate_eq_zero_and_not_indepFun :
    ∃ μ : Measure ((Fin 2 → ℝ) × Fin 2),
      IsProbabilityMeasure μ ∧
      (∀ k : Fin 2, 0 < catProb μ k) ∧
      (∀ j : Fin 2, Integrable (fun w : (Fin 2 → ℝ) × Fin 2 ↦ w.1 j) μ) ∧
      cmMultivariate μ = 0 ∧
      ¬ IndepFun Prod.fst Prod.snd μ := by
  let p00 : (Fin 2 → ℝ) × Fin 2 := (pairVec 1 1, 0)
  let p01 : (Fin 2 → ℝ) × Fin 2 := (pairVec 1 (-1), 0)
  let p10 : (Fin 2 → ℝ) × Fin 2 := (pairVec (-1) 1, 0)
  let p11 : (Fin 2 → ℝ) × Fin 2 := (pairVec (-1) (-1), 0)
  let q0 : (Fin 2 → ℝ) × Fin 2 := (pairVec 1 1, 1)
  let q1 : (Fin 2 → ℝ) × Fin 2 := (pairVec (-1) (-1), 1)
  let μ : Measure ((Fin 2 → ℝ) × Fin 2) :=
    ((8 : ℝ≥0∞)⁻¹) •
      (Measure.dirac p00 + Measure.dirac p01 + Measure.dirac p10 + Measure.dirac p11 +
        (2 : ℝ≥0∞) • Measure.dirac q0 + (2 : ℝ≥0∞) • Measure.dirac q1)
  have hμ_apply : ∀ S : Set ((Fin 2 → ℝ) × Fin 2),
      μ S = ((8 : ℝ≥0∞)⁻¹) *
        (S.indicator 1 p00 + S.indicator 1 p01 +
          S.indicator 1 p10 + S.indicator 1 p11 +
          2 * S.indicator 1 q0 + 2 * S.indicator 1 q1) := by
    intro S
    simp [μ, smul_apply, add_apply, Measure.dirac_apply, smul_eq_mul, add_assoc, mul_add]
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [hμ_apply univ]
    simp only [indicator_univ, Pi.one_apply]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
  have : IsProbabilityMeasure μ := hprob
  have hp : ∀ k : Fin 2, 0 < catProb μ k := by
    intro k
    fin_cases k <;>
    · rw [catProb_def, Measure.real, hμ_apply]
      dsimp only [p00, p01, p10, p11, q0, q1]
      simp only [indicator, Pi.one_apply, mem_ofPred_eq]
      norm_num
  have hint : ∀ j : Fin 2, Integrable (fun w : (Fin 2 → ℝ) × Fin 2 ↦ w.1 j) μ := by
    intro j
    dsimp [μ]
    refine Integrable.smul_measure ?_ (by simp)
    refine (((((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).add_measure
      (integrable_dirac (by simp))).add_measure (integrable_dirac (by simp))).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
  have henn : ∀ a b c : ℝ≥0∞, a ≠ ∞ → b ≠ ∞ → c ≠ ∞ →
      a.toReal = b.toReal * c.toReal → a = b * c := by
    intro a b c ha hb hc h
    rw [← ENNReal.toReal_eq_toReal_iff' ha (ENNReal.mul_ne_top hb hc), ENNReal.toReal_mul]
    exact h
  have hcoord_indep : ∀ j : Fin 2, IndepFun (fun w : (Fin 2 → ℝ) × Fin 2 ↦ w.1 j) Prod.snd μ := by
    intro j
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B _ _
    rw [hμ_apply, hμ_apply, hμ_apply]
    dsimp only [p00, p01, p10, p11, q0, q1]
    fin_cases j <;>
      by_cases hA1 : (1 : ℝ) ∈ A <;> by_cases hAm1 : (-1 : ℝ) ∈ A <;>
      by_cases hB0 : (0 : Fin 2) ∈ B <;> by_cases hB1 : (1 : Fin 2) ∈ B <;>
      simp only [indicator, Pi.one_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        mem_inter_iff, mem_preimage, pairVec_zero, pairVec_one,
        hA1, hAm1, hB0, hB1, and_true, and_false,
        ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add]
    all_goals
      exact henn _ _ _ (by simp [ENNReal.mul_ne_top]) (by simp [ENNReal.mul_ne_top])
        (by simp [ENNReal.mul_ne_top]) (by simp; norm_num)
  have hcm0 : cmMultivariate μ = 0 := by
    simpa [cmMultivariateRV_def] using
      (cmMultivariateRV_eq_zero_iff_forall_coord_indepFun μ measurable_fst measurable_snd
        hint hp).mpr hcoord_indep
  have hnot_indep : ¬ IndepFun Prod.fst Prod.snd μ := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    push Not
    refine ⟨{pairVec 1 (-1)}, {(1 : Fin 2)},
      measurableSet_singleton _, measurableSet_singleton _, ?_⟩
    rw [hμ_apply, hμ_apply, hμ_apply]
    dsimp only [p00, p01, p10, p11, q0, q1]
    have hne00 : pairVec 1 (-1) ≠ pairVec 1 1 := pairVec_ne_of_snd_ne (by norm_num)
    have hne10 : pairVec 1 (-1) ≠ pairVec (-1) 1 := pairVec_ne_of_fst_ne (by norm_num)
    have hne11 : pairVec 1 (-1) ≠ pairVec (-1) (-1) := pairVec_ne_of_fst_ne (by norm_num)
    have hc10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [indicator, Pi.one_apply, mem_inter_iff, mem_preimage, mem_singleton_iff,
      hne00.symm, hne10.symm, hne11.symm, hc10.symm, false_and, and_false, ↓reduceIte]
    intro hcontra
    have hreal := congr_arg ENNReal.toReal hcontra
    simp at hreal; norm_num at hreal
  exact ⟨μ, hprob, hp, hint, hcm0, hnot_indep⟩

private lemma half_uniformNeg_add_uniformPos_eq_uniformFull :
    (2 : ℝ≥0∞)⁻¹ • TauCeti.Probability.uniformMeasure (-1 : ℝ) 0 +
        (2 : ℝ≥0∞)⁻¹ • TauCeti.Probability.uniformMeasure (0 : ℝ) 1 =
      TauCeti.Probability.uniformMeasure (-1 : ℝ) 1 := by
  ext S hS
  have hinter : S ∩ Ioc (-1 : ℝ) 0 ∪ S ∩ Ioc (0 : ℝ) 1 = S ∩ Ioc (-1 : ℝ) 1 := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_Ioc]
    constructor
    · rintro (⟨hxS, h1, h2⟩ | ⟨hxS, h1, h2⟩) <;> exact ⟨hxS, by linarith, by linarith⟩
    · rintro ⟨hxS, h1, h2⟩
      rcases le_or_gt x 0 with hx0 | hx0
      · exact Or.inl ⟨hxS, h1, hx0⟩
      · exact Or.inr ⟨hxS, hx0, h2⟩
  have hdisj : Disjoint (S ∩ Ioc (-1 : ℝ) 0) (S ∩ Ioc (0 : ℝ) 1) :=
    Set.disjoint_left.mpr fun x ⟨_, hx1⟩ ⟨_, hx2⟩ ↦ by linarith [hx1.2, hx2.1]
  have hvol :
      volume (S ∩ Ioc (-1 : ℝ) 1) =
        volume (S ∩ Ioc (-1 : ℝ) 0) + volume (S ∩ Ioc (0 : ℝ) 1) := by
    rw [← hinter, measure_union hdisj (hS.inter measurableSet_Ioc)]
  simp only [add_apply, smul_apply, smul_eq_mul, TauCeti.Probability.uniformMeasure_apply]
  have hc1 : (ENNReal.ofReal ((0 : ℝ) - (-1)))⁻¹ = 1 := by norm_num
  have hc2 : (ENNReal.ofReal ((1 : ℝ) - 0))⁻¹ = 1 := by norm_num
  have hc3 : (ENNReal.ofReal ((1 : ℝ) - (-1)))⁻¹ = (2 : ℝ≥0∞)⁻¹ := by norm_num
  rw [hc1, hc2, hc3, one_mul, one_mul, hvol, mul_add]

/-- **Continuous atomless counterexample for $p \ge 2$ (`main.tex`, Section 2.2, Lemma 2)**:
there exists a joint probability measure $\mu$ on $\mathbb{R}^2 \times \mathrm{Fin}\,2$ with
atomless continuous $X$-marginal (`NullSingletonClass` on both the joint $X$-marginal and every
coordinate marginal), strictly positive category probabilities $p_0 = p_1 = 1/2$, and integrable
coordinates such that $\mathrm{CM}(\mu) = 0$ (both coordinates are marginally independent of $Y$)
yet $(\mathbf{X}, Y)$ are not jointly independent. -/
theorem exists_nullSingleton_cmMultivariate_eq_zero_and_not_indepFun :
    ∃ μ : Measure ((Fin 2 → ℝ) × Fin 2),
      IsProbabilityMeasure μ ∧
      NullSingletonClass (μ.map Prod.fst) ∧
      (∀ j : Fin 2, NullSingletonClass (μ.map fun w ↦ w.1 j)) ∧
      (∀ k : Fin 2, 0 < catProb μ k) ∧
      (∀ j : Fin 2, Integrable (fun w : (Fin 2 → ℝ) × Fin 2 ↦ w.1 j) μ) ∧
      cmMultivariate μ = 0 ∧
      ¬ IndepFun Prod.fst Prod.snd μ := by
  let uNeg : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 0
  let uPos : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let uFull : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
  have huNeg : IsProbabilityMeasure uNeg :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have huPos : IsProbabilityMeasure uPos :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have huFull : IsProbabilityMeasure uFull :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let pairMap : ℝ × ℝ → Fin 2 → ℝ := fun q ↦ pairVec q.1 q.2
  have hpair_meas : Measurable pairMap := measurable_pi_iff.mpr fun j ↦ by
    fin_cases j
    · exact measurable_fst
    · exact measurable_snd
  let ν00 : Measure (Fin 2 → ℝ) := (uNeg.prod uNeg).map pairMap
  let ν11 : Measure (Fin 2 → ℝ) := (uPos.prod uPos).map pairMap
  have hν00 : IsProbabilityMeasure ν00 :=
    (Measure.isProbabilityMeasure_map_iff hpair_meas.aemeasurable).mpr inferInstance
  have hν11 : IsProbabilityMeasure ν11 :=
    (Measure.isProbabilityMeasure_map_iff hpair_meas.aemeasurable).mpr inferInstance
  let μX0 : Measure (Fin 2 → ℝ) := (2 : ℝ≥0∞)⁻¹ • ν00 + (2 : ℝ≥0∞)⁻¹ • ν11
  let μX1 : Measure (Fin 2 → ℝ) := (uFull.prod uFull).map pairMap
  have hμX0 : IsProbabilityMeasure μX0 :=
    ⟨by simp [μX0, measure_univ, ENNReal.inv_two_add_inv_two]⟩
  have hμX1 : IsProbabilityMeasure μX1 :=
    (Measure.isProbabilityMeasure_map_iff hpair_meas.aemeasurable).mpr inferInstance
  let μ₀ : Measure ((Fin 2 → ℝ) × Fin 2) := μX0.prod (Measure.dirac 0)
  let μ₁ : Measure ((Fin 2 → ℝ) × Fin 2) := μX1.prod (Measure.dirac 1)
  let μ : Measure ((Fin 2 → ℝ) × Fin 2) := (2 : ℝ≥0∞)⁻¹ • μ₀ + (2 : ℝ≥0∞)⁻¹ • μ₁
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by simp [μ, μ₀, μ₁, measure_univ, ENNReal.inv_two_add_inv_two]⟩
  have hμ_apply (S : Set ((Fin 2 → ℝ) × Fin 2)) :
      μ S = (2 : ℝ≥0∞)⁻¹ * μ₀ S + (2 : ℝ≥0∞)⁻¹ * μ₁ S := by
    simp [μ, add_apply, smul_apply, smul_eq_mul]
  have hp : ∀ k : Fin 2, 0 < catProb μ k := fun k ↦ by
    fin_cases k
    · change 0 < catProb μ 0
      rw [catProb_def, Measure.real,
        show {w : (Fin 2 → ℝ) × Fin 2 | w.2 = 0} = univ ×ˢ {(0 : Fin 2)} by ext w; simp,
        hμ_apply, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ]
      simp
    · change 0 < catProb μ 1
      rw [catProb_def, Measure.real,
        show {w : (Fin 2 → ℝ) × Fin 2 | w.2 = 1} = univ ×ˢ {(1 : Fin 2)} by ext w; simp,
        hμ_apply, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ]
      simp
  have hmap_pair_coord (a : Measure ℝ) [IsProbabilityMeasure a] (j : Fin 2) :
      ((a.prod a).map pairMap).map (fun v : Fin 2 → ℝ ↦ v j) = a := by
    rw [Measure.map_map (measurable_pi_apply j) hpair_meas]
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · have hc : ((fun v : Fin 2 → ℝ ↦ v 0) ∘ pairMap) = Prod.fst :=
        funext fun q ↦ by simp [pairMap, pairVec]
      rw [hc, Measure.map_fst_prod, measure_univ, one_smul]
    · have hc : ((fun v : Fin 2 → ℝ ↦ v 1) ∘ pairMap) = Prod.snd :=
        funext fun q ↦ by simp [pairMap, pairVec]
      rw [hc, Measure.map_snd_prod, measure_univ, one_smul]
  have hμX0_coord (j : Fin 2) : μX0.map (fun v : Fin 2 → ℝ ↦ v j) = uFull := by
    have hm : μX0.map (fun v : Fin 2 → ℝ ↦ v j) =
        (2 : ℝ≥0∞)⁻¹ • (ν00.map fun v ↦ v j) + (2 : ℝ≥0∞)⁻¹ • (ν11.map fun v ↦ v j) := by
      dsimp only [μX0]
      rw [Measure.map_add _ _ (measurable_pi_apply j), Measure.map_smul, Measure.map_smul] <;>
        exact (measurable_pi_apply j).aemeasurable
    rw [hm, hmap_pair_coord uNeg j, hmap_pair_coord uPos j]
    exact half_uniformNeg_add_uniformPos_eq_uniformFull
  have hμX1_coord (j : Fin 2) : μX1.map (fun v : Fin 2 → ℝ ↦ v j) = uFull :=
    hmap_pair_coord uFull j
  have hcoord_joint (j : Fin 2) :
      μ.map (fun w : (Fin 2 → ℝ) × Fin 2 ↦ (w.1 j, w.2)) =
        (2 : ℝ≥0∞)⁻¹ • uFull.prod (Measure.dirac 0) +
          (2 : ℝ≥0∞)⁻¹ • uFull.prod (Measure.dirac 1) := by
    let φ : (Fin 2 → ℝ) × Fin 2 → ℝ × Fin 2 := Prod.map (fun v ↦ v j) id
    have hφ : Measurable φ := (measurable_pi_apply j).prodMap measurable_id
    have hm_add : μ.map φ = (2 : ℝ≥0∞)⁻¹ • μ₀.map φ + (2 : ℝ≥0∞)⁻¹ • μ₁.map φ := by
      dsimp only [μ]
      rw [Measure.map_add _ _ hφ, Measure.map_smul, Measure.map_smul] <;> exact hφ.aemeasurable
    have hm0 : μ₀.map φ = uFull.prod (Measure.dirac 0) := by
      dsimp only [μ₀, φ]
      rw [← Measure.map_prod_map μX0 (Measure.dirac 0) (measurable_pi_apply j) measurable_id,
        hμX0_coord j, Measure.map_id]
    have hm1 : μ₁.map φ = uFull.prod (Measure.dirac 1) := by
      dsimp only [μ₁, φ]
      rw [← Measure.map_prod_map μX1 (Measure.dirac 1) (measurable_pi_apply j) measurable_id,
        hμX1_coord j, Measure.map_id]
    change μ.map φ = _
    rw [hm_add, hm0, hm1]
  have hcoord_X (j : Fin 2) : μ.map (fun w : (Fin 2 → ℝ) × Fin 2 ↦ w.1 j) = uFull := by
    have hjm : Measurable (fun w : (Fin 2 → ℝ) × Fin 2 ↦ (w.1 j, w.2)) :=
      ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
    have hcomp : (fun w : (Fin 2 → ℝ) × Fin 2 ↦ w.1 j) =
        Prod.fst ∘ (fun w : (Fin 2 → ℝ) × Fin 2 ↦ (w.1 j, w.2)) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst hjm, hcoord_joint j]
    ext S hS
    have hpre : (Prod.fst ⁻¹' S : Set (ℝ × Fin 2)) = S ×ˢ univ := by ext; simp
    simp only [Measure.map_apply measurable_fst hS, add_apply, smul_apply, smul_eq_mul,
      hpre, Measure.prod_prod, measure_univ, mul_one, ← add_mul,
      ENNReal.inv_two_add_inv_two, one_mul]
  have huFull_null : NullSingletonClass uFull := ⟨fun x ↦ by
    rw [TauCeti.Probability.uniformMeasure_apply,
      measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero]⟩
  have hnull_coord (j : Fin 2) : NullSingletonClass (μ.map fun w ↦ w.1 j) := by
    rw [hcoord_X j]; exact huFull_null
  have hnull_fst : NullSingletonClass (μ.map Prod.fst) := ⟨fun v ↦ by
    have hsub : ({v} : Set (Fin 2 → ℝ)) ⊆ (fun u : Fin 2 → ℝ ↦ u 0) ⁻¹' {v 0} :=
      fun u hu ↦ by simp only [mem_singleton_iff] at hu; simp [hu]
    refine measure_mono_null hsub ?_
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
      Measure.map_map (measurable_pi_apply 0) measurable_fst]
    exact (hnull_coord 0).measure_singleton (v 0)⟩
  have hint : ∀ j : Fin 2, Integrable (fun w : (Fin 2 → ℝ) × Fin 2 ↦ w.1 j) μ := fun j ↦ by
    have hmj : Measurable (fun w : (Fin 2 → ℝ) × Fin 2 ↦ w.1 j) :=
      (measurable_pi_apply j).comp measurable_fst
    rw [show (fun w : (Fin 2 → ℝ) × Fin 2 ↦ w.1 j) = id ∘ fun w ↦ w.1 j from rfl,
      ← integrable_map_measure aestronglyMeasurable_id hmj.aemeasurable, hcoord_X j]
    refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (-1 : ℝ)) (b := 1)]
      with x hx
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hx.1.le, hx.2⟩
  have hcoord_indep (j : Fin 2) : IndepFun (fun w : (Fin 2 → ℝ) × Fin 2 ↦ w.1 j) Prod.snd μ := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    have hjoint_meas : Measurable (fun w : (Fin 2 → ℝ) × Fin 2 ↦ (w.1 j, w.2)) :=
      ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
    have hinter_eq :
        (fun w : (Fin 2 → ℝ) × Fin 2 ↦ w.1 j) ⁻¹' A ∩ Prod.snd ⁻¹' B =
          (fun w : (Fin 2 → ℝ) × Fin 2 ↦ (w.1 j, w.2)) ⁻¹' (A ×ˢ B) := by
      ext w; simp
    have hX_eq : (fun w : (Fin 2 → ℝ) × Fin 2 ↦ w.1 j) ⁻¹' A =
        (fun w : (Fin 2 → ℝ) × Fin 2 ↦ (w.1 j, w.2)) ⁻¹' (A ×ˢ univ) := by
      ext w; simp
    have hY_eq : Prod.snd ⁻¹' B =
        (fun w : (Fin 2 → ℝ) × Fin 2 ↦ (w.1 j, w.2)) ⁻¹' (univ ×ˢ B) := by
      ext w; simp
    rw [hinter_eq, hX_eq, hY_eq, ← Measure.map_apply hjoint_meas (hA.prod hB),
      ← Measure.map_apply hjoint_meas (hA.prod MeasurableSet.univ),
      ← Measure.map_apply hjoint_meas (MeasurableSet.univ.prod hB), hcoord_joint j]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.prod_prod, measure_univ, mul_one]
    rw [← add_mul (2 : ℝ≥0∞)⁻¹ (2 : ℝ≥0∞)⁻¹ (uFull A), ENNReal.inv_two_add_inv_two, one_mul]
    ring
  have hcm0 : cmMultivariate μ = 0 := by
    simpa [cmMultivariateRV_def] using
      (cmMultivariateRV_eq_zero_iff_forall_coord_indepFun μ measurable_fst measurable_snd
        hint hp).mpr hcoord_indep
  have hnot_indep : ¬ IndepFun Prod.fst Prod.snd μ := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    push Not
    let A : Set (Fin 2 → ℝ) := {v : Fin 2 → ℝ | v 0 ∈ Ioc 0 1 ∧ v 1 ∈ Ioc (-1) 0}
    have hA_meas : MeasurableSet A :=
      ((measurable_pi_apply 0) measurableSet_Ioc).inter
        ((measurable_pi_apply 1) measurableSet_Ioc)
    have hpairA : pairMap ⁻¹' A = Ioc (0 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 0 := by
      ext q; simp [A, pairMap]
    have huNeg_pos : uNeg (Ioc (0 : ℝ) 1) = 0 := by
      have hinter : Ioc (0 : ℝ) 1 ∩ Ioc (-1 : ℝ) 0 = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; linarith
      simp [uNeg, TauCeti.Probability.uniformMeasure_apply, hinter]
    have huPos_neg : uPos (Ioc (-1 : ℝ) 0) = 0 := by
      have hinter : Ioc (-1 : ℝ) 0 ∩ Ioc (0 : ℝ) 1 = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; linarith
      simp [uPos, TauCeti.Probability.uniformMeasure_apply, hinter]
    have hμX0_A : μX0 A = 0 := by
      simp [μX0, ν00, ν11, add_apply, smul_apply, Measure.map_apply hpair_meas hA_meas, hpairA,
        Measure.prod_prod, huNeg_pos, huPos_neg]
    have huFull_pos : uFull (Ioc (0 : ℝ) 1) = (2 : ℝ≥0∞)⁻¹ := by
      have hinter : Ioc (0 : ℝ) 1 ∩ Ioc (-1 : ℝ) 1 = Ioc (0 : ℝ) 1 := by
        ext x; simp only [mem_inter_iff, mem_Ioc]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith, h.2⟩⟩
      simp [uFull, TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc]
      norm_num
    have huFull_neg : uFull (Ioc (-1 : ℝ) 0) = (2 : ℝ≥0∞)⁻¹ := by
      have hinter : Ioc (-1 : ℝ) 0 ∩ Ioc (-1 : ℝ) 1 = Ioc (-1 : ℝ) 0 := by
        ext x; simp only [mem_inter_iff, mem_Ioc]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1, by linarith⟩⟩
      simp [uFull, TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc]
      norm_num
    have hμX1_A : μX1 A = (4 : ℝ≥0∞)⁻¹ := by
      rw [show μX1 A = (uFull.prod uFull) (pairMap ⁻¹' A) from Measure.map_apply hpair_meas hA_meas,
        hpairA, Measure.prod_prod, huFull_pos, huFull_neg]
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    refine ⟨A, {(0 : Fin 2)}, hA_meas, measurableSet_singleton 0, ?_⟩
    have hinter_eq : (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' {(0 : Fin 2)}) = A ×ˢ {(0 : Fin 2)} := by
      ext w; simp
    have hX_eq : (Prod.fst ⁻¹' A : Set ((Fin 2 → ℝ) × Fin 2)) = A ×ˢ univ := by ext w; simp
    have hY_eq : (Prod.snd ⁻¹' {(0 : Fin 2)} : Set ((Fin 2 → ℝ) × Fin 2)) = univ ×ˢ {(0 : Fin 2)} :=
      by ext w; simp
    rw [hinter_eq, hX_eq, hY_eq, hμ_apply, hμ_apply, hμ_apply]
    simp only [μ₀, μ₁, Measure.prod_prod, hμX0_A, hμX1_A, measure_univ,
      Measure.dirac_apply' _ (measurableSet_singleton _), mem_singleton_iff,
      Set.indicator_of_mem, Pi.one_apply, mul_one]
    intro hcontra
    have hreal := congr_arg ENNReal.toReal hcontra
    simp [ENNReal.toReal_mul] at hreal
  exact ⟨μ, hμ_prob, hnull_fst, hnull_coord, hp, hint, hcm0, hnot_indep⟩

end Papers.arxiv_2610_34932
