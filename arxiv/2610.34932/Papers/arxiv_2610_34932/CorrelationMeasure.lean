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
public import Papers.arxiv_2610_34932.MultivariateProperties
public import PaperLib.Statistics.Survival.GiniMeanDiff
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Gini Mean Difference Bridge, $\mathrm{CMCor}$ Properties, and $b = 0$ Counterexample

Formalizes Remark 1 (identifying $\mathbb{E}|X_1 - X_2|$ with `ProbabilityTheory.giniMeanDiff`),
Proposition 1 (`prop:properties`) for both univariate and multivariate $\mathrm{CMCor}$, and the
$b = 0$ counterexample to Proposition 1.2 from Suresh, Kattumannil, and Ghosh
(`arXiv:2610.34932v1`) under standard Lean axioms:

- **Remark 1**: `giniMeanDiff_map_fst_eq`, `uStatMean_uKernel_eq_giniMeanDiff`.
- **Proposition 1 (`prop:properties`)**: `cmCorUnivariateRV_nonneg`, `cmCorUnivariateRV_le_one`,
  `cmCorUnivariateRV_eq_zero_iff_indepFun`, `cmCorUnivariateRV_affine_invariant` ($b \ne 0$),
  `cmCorMultivariateRV_nonneg`, `cmCorMultivariateRV_le_one`,
  `cmCorMultivariateRV_eq_zero_iff_forall_coord_indepFun`,
  `cmCorMultivariateRV_affine_invariant` ($b \ne 0$).
- **Erratum 2 ($b = 0$ counterexample)**: `exists_cmCorUnivariateRV_affine_invariant_false_at_zero`,
  `exists_cmCorMultivariateRV_affine_invariant_false_at_zero` (with atomless continuous
  $X$-marginal).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_34932

/-! ### 1. Remark 1: Gini Mean Difference Bridge -/

/-- **Remark 1**: For a joint probability measure $\mu$ on $\mathbb{R} \times \mathrm{Fin}\,R$,
the classical Gini mean difference `ProbabilityTheory.giniMeanDiff` of the $X$-marginal
`μ.map Prod.fst` equals $\mathbb{E}|X_1 - X_2|$. -/
theorem giniMeanDiff_map_fst_eq {R : ℕ} (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ] :
    ProbabilityTheory.giniMeanDiff (μ.map Prod.fst) =
      ∫ z : (ℝ × Fin R) × (ℝ × Fin R), |z.1.1 - z.2.1| ∂(μ.prod μ) := by
  have : IsProbabilityMeasure (μ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  rw [← ProbabilityTheory.integral_abs_sub_prod_self (μ.map Prod.fst),
    Measure.map_prod_map μ μ measurable_fst measurable_fst,
    integral_map (f := fun p : ℝ × ℝ ↦ |p.1 - p.2|)
      (measurable_fst.prodMap measurable_fst).aemeasurable
      (continuous_abs.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable]
  rfl

/-- **Remark 1 ($U$-statistic mean bridge)**: The $U$-statistic population mean `uStatMean` of
`uKernel` equals `ProbabilityTheory.giniMeanDiff (μ.map Prod.fst)`. -/
theorem uStatMean_uKernel_eq_giniMeanDiff {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] :
    uStatMean μ (@uKernel R) = ProbabilityTheory.giniMeanDiff (μ.map Prod.fst) := by
  rw [uStatMean_def]
  have hu : (∫ y : Fin 2 → ℝ × Fin R, uKernel y ∂(Measure.pi fun _ : Fin 2 ↦ μ)) =
      ∫ z : (ℝ × Fin R) × (ℝ × Fin R), |z.1.1 - z.2.1| ∂(μ.prod μ) :=
    (measurePreserving_finTwoArrow μ).integral_comp'
      (g := fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦ |z.1.1 - z.2.1|)
  rw [hu, ← giniMeanDiff_map_fst_eq]

/-! ### 2. Proposition 1: Bounds, Characterization, and Affine Invariance of $\mathrm{CMCor}$ -/

private lemma memLp_absDiff_prod {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    MemLp (fun z : Ω × Ω ↦ |X z.1 - X z.2|) 2 (P.prod P) := by
  simpa [Real.norm_eq_abs] using ((hX.comp_fst P).sub (hX.comp_snd P)).norm

private lemma variance_absDiff_map_eq {Ω : Type*} [MeasurableSpace Ω] {R : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} {Y : Ω → Fin R}
    (hX_meas : Measurable X) (hY_meas : Measurable Y) :
    Var[fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦ |z.1.1 - z.2.1|;
        (P.map fun ω ↦ (X ω, Y ω)).prod (P.map fun ω ↦ (X ω, Y ω))] =
      Var[fun z : Ω × Ω ↦ |X z.1 - X z.2|; P.prod P] := by
  let φ : Ω → ℝ × Fin R := fun ω ↦ (X ω, Y ω)
  have hφ : Measurable φ := hX_meas.prodMk hY_meas
  have hmap_prod : (P.map φ).prod (P.map φ) = (P.prod P).map (Prod.map φ φ) :=
    Measure.map_prod_map P P hφ hφ
  have hvar_map :
      Var[fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦ |z.1.1 - z.2.1|; (P.prod P).map (Prod.map φ φ)] =
        Var[(fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦ |z.1.1 - z.2.1|) ∘ Prod.map φ φ; P.prod P] :=
    variance_map
      ((continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable.comp
        (measurable_fst.prodMap measurable_fst)).aemeasurable
      (hφ.prodMap hφ).aemeasurable
  change Var[fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦ |z.1.1 - z.2.1|; (P.map φ).prod (P.map φ)] = _
  rw [hmap_prod, hvar_map]; rfl

private lemma cm_sq_le_variance_mul {α : Type*} [MeasurableSpace α] {R : ℕ}
    (μ : Measure (α × Fin R)) [IsProbabilityMeasure μ] (hp : ∀ k : Fin R, 0 < catProb μ k)
    (d : α → α → ℝ)
    (hd_lp : MemLp (fun z : (α × Fin R) × (α × Fin R) ↦ d z.1.1 z.2.1) 2 (μ.prod μ)) :
    (∫ z : (α × Fin R) × (α × Fin R),
        d z.1.1 z.2.1 * catWeight (catProb μ) z.1.2 z.2.2 ∂(μ.prod μ)) ^ 2 ≤
      Var[fun z : (α × Fin R) × (α × Fin R) ↦ d z.1.1 z.2.1; μ.prod μ] * ((R : ℝ) - 1) := by
  let ν := μ.prod μ
  let f : (α × Fin R) × (α × Fin R) → ℝ := fun z ↦ d z.1.1 z.2.1
  let g : (α × Fin R) × (α × Fin R) → ℝ := fun z ↦ catWeight (catProb μ) z.1.2 z.2.2
  have hg_lp : MemLp g 2 ν :=
    MemLp.of_bound (measurable_catWeight (catProb μ)).aestronglyMeasurable
      (1 + ∑ k : Fin R, |(catProb μ k)⁻¹|)
      (Filter.Eventually.of_forall fun z ↦ abs_catWeight_le _ _ _)
  have hg_int0 : ∫ z, g z ∂ν = 0 := integral_catWeight_eq_zero μ hp
  let c : ℝ := ν[f]
  have hfc_lp : MemLp (fun z ↦ f z - c) 2 ν := hd_lp.sub (memLp_const c)
  have hcov : (∫ z, f z * g z ∂ν) = ∫ z, (f z - c) * g z ∂ν := by
    have hfg : Integrable (fun z ↦ f z * g z) ν := hd_lp.integrable_mul hg_lp
    have hcg : Integrable (fun z ↦ c * g z) ν := (hg_lp.integrable one_le_two).const_mul c
    have heq : (fun z ↦ (f z - c) * g z) = fun z ↦ f z * g z - c * g z := by ext z; ring
    rw [heq, integral_sub hfg hcg, integral_const_mul, hg_int0, mul_zero, sub_zero]
  have hvar_f : ∫ z, (f z - c) ^ 2 ∂ν = Var[f; ν] :=
    (variance_eq_integral hd_lp.aestronglyMeasurable.aemeasurable).symm
  have hvar_g : ∫ z, (g z) ^ 2 ∂ν = (R : ℝ) - 1 := by
    rw [← variance_of_integral_eq_zero hg_lp.aestronglyMeasurable.aemeasurable hg_int0]
    exact variance_catWeight_eq_sub_one μ hp
  rw [hcov, ← hvar_f, ← hvar_g]
  exact TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hfc_lp hg_lp

private lemma div_sqrt_mul_sqrt_le_one {x V R : ℝ} (hx : 0 ≤ x) (hV : 0 ≤ V)
    (hsq : x ^ 2 ≤ V * (R - 1)) :
    x / (√V * √(R - 1)) ≤ 1 := by
  by_cases hR : R - 1 ≤ 0
  · rw [Real.sqrt_eq_zero_of_nonpos hR, mul_zero, div_zero]; exact zero_le_one
  · push Not at hR
    have hsqrt_le : x ≤ √V * √(R - 1) := by
      calc x = √(x ^ 2) := (Real.sqrt_sq hx).symm
        _ ≤ √(V * (R - 1)) := Real.sqrt_le_sqrt hsq
        _ = √V * √(R - 1) := Real.sqrt_mul hV _
    exact div_le_one_of_le₀ hsqrt_le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma cm_affine_scale {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {R : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {X X' : Ω → α} {Y : Ω → Fin R}
    (hX_meas : Measurable X) (hX'_meas : Measurable X') (hY_meas : Measurable Y)
    (d : α → α → ℝ) (hd_meas : Measurable (fun q : α × α ↦ d q.1 q.2))
    {c : ℝ} (hd_scale : ∀ ω₁ ω₂ : Ω, d (X' ω₁) (X' ω₂) = c * d (X ω₁) (X ω₂)) :
    (∫ z : (α × Fin R) × (α × Fin R),
        d z.1.1 z.2.1 * catWeight (catProb (P.map fun ω ↦ (X' ω, Y ω))) z.1.2 z.2.2
        ∂((P.map fun ω ↦ (X' ω, Y ω)).prod (P.map fun ω ↦ (X' ω, Y ω)))) =
      c * ∫ z : (α × Fin R) × (α × Fin R),
        d z.1.1 z.2.1 * catWeight (catProb (P.map fun ω ↦ (X ω, Y ω))) z.1.2 z.2.2
        ∂((P.map fun ω ↦ (X ω, Y ω)).prod (P.map fun ω ↦ (X ω, Y ω))) := by
  let φ : Ω → α × Fin R := fun ω ↦ (X ω, Y ω)
  let φ' : Ω → α × Fin R := fun ω ↦ (X' ω, Y ω)
  have hφ : Measurable φ := hX_meas.prodMk hY_meas
  have hφ' : Measurable φ' := hX'_meas.prodMk hY_meas
  have hcat : catProb (P.map φ') = catProb (P.map φ) := by
    ext k
    rw [catProb_def, catProb_def, Measure.real, Measure.real,
      Measure.map_apply hφ' (measurableSet_snd_eq k),
      Measure.map_apply hφ (measurableSet_snd_eq k)]; rfl
  have hmap_prod : (P.map φ).prod (P.map φ) = (P.prod P).map (Prod.map φ φ) :=
    Measure.map_prod_map P P hφ hφ
  have hmap_prod' : (P.map φ').prod (P.map φ') = (P.prod P).map (Prod.map φ' φ') :=
    Measure.map_prod_map P P hφ' hφ'
  have hint_meas :
      Measurable (fun z : (α × Fin R) × (α × Fin R) ↦
        d z.1.1 z.2.1 * catWeight (catProb (P.map φ)) z.1.2 z.2.2) :=
    (hd_meas.comp (measurable_fst.prodMap measurable_fst)).mul
      (measurable_catWeight (catProb (P.map φ)))
  change (∫ z, d z.1.1 z.2.1 * catWeight (catProb (P.map φ')) z.1.2 z.2.2
      ∂((P.map φ').prod (P.map φ'))) =
    c * ∫ z, d z.1.1 z.2.1 * catWeight (catProb (P.map φ)) z.1.2 z.2.2
      ∂((P.map φ).prod (P.map φ))
  rw [hcat, hmap_prod', integral_map (hφ'.prodMap hφ').aemeasurable hint_meas.aestronglyMeasurable,
    hmap_prod, integral_map (hφ.prodMap hφ).aemeasurable hint_meas.aestronglyMeasurable,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp [Prod.map, φ, φ']; rw [hd_scale z.1 z.2]; ring

/-- **Proposition 1 (Part 1a, Univariate nonnegativity)**:
$0 \le \mathrm{CMCor}(X, Y)$. -/
theorem cmCorUnivariateRV_nonneg {Ω : Type*} [MeasurableSpace Ω] {R : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} {Y : Ω → Fin R}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_int : Integrable X P) (hp : ∀ k : Fin R, 0 < P.real {ω | Y ω = k}) :
    0 ≤ cmCorUnivariateRV P X Y := by
  have hXY : Measurable (fun ω ↦ (X ω, Y ω)) := hX_meas.prodMk hY_meas
  have : IsProbabilityMeasure (P.map fun ω ↦ (X ω, Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff hXY.aemeasurable).mpr inferInstance
  have hnum : 0 ≤ cmUnivariate (P.map fun ω ↦ (X ω, Y ω)) :=
    cmUnivariate_nonneg _
      (fun k ↦ by
        rw [catProb_def, Measure.real, Measure.map_apply hXY (measurableSet_snd_eq k)]
        exact hp k)
      ((integrable_map_measure measurable_fst.aestronglyMeasurable hXY.aemeasurable).mpr hX_int)
  rw [cmCorUnivariateRV_def, cmCorUnivariate_def]
  exact div_nonneg hnum (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- **Proposition 1 (Part 1b, Univariate upper bound)**:
$\mathrm{CMCor}(X, Y) \le 1$ whenever $X \in L^2(P)$. -/
theorem cmCorUnivariateRV_le_one {Ω : Type*} [MeasurableSpace Ω] {R : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} {Y : Ω → Fin R}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_lp : MemLp X 2 P) (hp : ∀ k : Fin R, 0 < P.real {ω | Y ω = k}) :
    cmCorUnivariateRV P X Y ≤ 1 := by
  let μ : Measure (ℝ × Fin R) := P.map fun ω ↦ (X ω, Y ω)
  have hXY_meas : Measurable (fun ω ↦ (X ω, Y ω)) := hX_meas.prodMk hY_meas
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hXY_meas.aemeasurable).mpr inferInstance
  have hpμ : ∀ k : Fin R, 0 < catProb μ k := fun k ↦ by
    rw [catProb_def, Measure.real, Measure.map_apply hXY_meas (measurableSet_snd_eq k)]
    exact hp k
  have hXμ : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ := by
    rw [memLp_map_measure_iff measurable_fst.aestronglyMeasurable hXY_meas.aemeasurable]
    exact hX_lp
  have hsq : (cmUnivariate μ) ^ 2 ≤
      Var[fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦ |z.1.1 - z.2.1|; μ.prod μ] * ((R : ℝ) - 1) := by
    rw [cmUnivariate_def, cmUnivariateWithProbs_def]
    exact cm_sq_le_variance_mul μ hpμ (fun x y : ℝ ↦ |x - y|) (memLp_absDiff_prod μ hXμ)
  rw [cmCorUnivariateRV_def, cmCorUnivariate_def]
  exact div_sqrt_mul_sqrt_le_one
    (cmUnivariate_nonneg μ hpμ (hXμ.integrable one_le_two)) (variance_nonneg _ _) hsq

/-- **Proposition 1 (Part 1c, Univariate independence characterization)**:
When $R \ge 2$, $X \in L^2(P)$, and $\mathrm{Var}(|X_1 - X_2|) > 0$,
$\mathrm{CMCor}(X, Y) = 0 \iff X \perp Y$. -/
theorem cmCorUnivariateRV_eq_zero_iff_indepFun {Ω : Type*} [MeasurableSpace Ω] {R : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} {Y : Ω → Fin R}
    (hR : 2 ≤ R) (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_lp : MemLp X 2 P) (hp : ∀ k : Fin R, 0 < P.real {ω | Y ω = k})
    (hvar : 0 < Var[fun z : Ω × Ω ↦ |X z.1 - X z.2|; P.prod P]) :
    cmCorUnivariateRV P X Y = 0 ↔ IndepFun X Y P := by
  have hR1 : 0 < (R : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (lt_of_lt_of_le one_lt_two hR))
  have hden :
      √(Var[fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦ |z.1.1 - z.2.1|;
          (P.map fun ω ↦ (X ω, Y ω)).prod (P.map fun ω ↦ (X ω, Y ω))]) *
        √((R : ℝ) - 1) ≠ 0 := by
    rw [variance_absDiff_map_eq P hX_meas hY_meas]
    exact mul_ne_zero (Real.sqrt_pos.mpr hvar).ne' (Real.sqrt_pos.mpr hR1).ne'
  rw [cmCorUnivariateRV_def, cmCorUnivariate_def, div_eq_zero_iff]
  simp only [hden, or_false]
  exact cmUnivariateRV_eq_zero_iff_indepFun P hX_meas hY_meas (hX_lp.integrable one_le_two) hp

/-- **Proposition 1 (Part 2, Univariate affine invariance)**:
For all $a, b \in \mathbb{R}$ with $b \ne 0$,
$\mathrm{CMCor}(a + b X, Y) = \mathrm{CMCor}(X, Y)$. -/
theorem cmCorUnivariateRV_affine_invariant {Ω : Type*} [MeasurableSpace Ω] {R : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} {Y : Ω → Fin R}
    (hX_meas : Measurable X) (hY_meas : Measurable Y) {a b : ℝ} (hb : b ≠ 0) :
    cmCorUnivariateRV P (fun ω ↦ a + b * X ω) Y = cmCorUnivariateRV P X Y := by
  let X' : Ω → ℝ := fun ω ↦ a + b * X ω
  have hX'_meas : Measurable X' := measurable_const.add (measurable_const.mul hX_meas)
  have habs_id : ∀ ω₁ ω₂ : Ω, |X' ω₁ - X' ω₂| = |b| * |X ω₁ - X ω₂| := fun ω₁ ω₂ ↦ by
    have hsub : X' ω₁ - X' ω₂ = b * (X ω₁ - X ω₂) := by dsimp [X']; ring
    rw [hsub, abs_mul]
  have hnum : cmUnivariate (P.map fun ω ↦ (X' ω, Y ω)) =
      |b| * cmUnivariate (P.map fun ω ↦ (X ω, Y ω)) := by
    rw [cmUnivariate_def, cmUnivariateWithProbs_def, cmUnivariate_def, cmUnivariateWithProbs_def]
    exact cm_affine_scale P hX_meas hX'_meas hY_meas (fun x y : ℝ ↦ |x - y|)
      (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable habs_id
  have hvar :
      Var[fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦ |z.1.1 - z.2.1|;
          (P.map fun ω ↦ (X' ω, Y ω)).prod (P.map fun ω ↦ (X' ω, Y ω))] =
        |b| ^ 2 *
          Var[fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦ |z.1.1 - z.2.1|;
              (P.map fun ω ↦ (X ω, Y ω)).prod (P.map fun ω ↦ (X ω, Y ω))] := by
    rw [variance_absDiff_map_eq P hX'_meas hY_meas, variance_absDiff_map_eq P hX_meas hY_meas]
    have hfn : (fun z : Ω × Ω ↦ |X' z.1 - X' z.2|) = fun z ↦ |b| * |X z.1 - X z.2| :=
      funext fun z ↦ habs_id z.1 z.2
    rw [hfn, variance_const_mul]
  rw [cmCorUnivariateRV_def, cmCorUnivariate_def, cmCorUnivariateRV_def, cmCorUnivariate_def,
    hnum, hvar, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg b), mul_assoc,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hb)]

private lemma memLp_l1Dist_prod {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → Fin p → ℝ}
    (hX : ∀ j : Fin p, MemLp (fun ω ↦ X ω j) 2 P) :
    MemLp (fun z : Ω × Ω ↦ l1Dist (X z.1) (X z.2)) 2 (P.prod P) := by
  have heq : (fun z : Ω × Ω ↦ l1Dist (X z.1) (X z.2)) = fun z ↦ ∑ j : Fin p, |X z.1 j - X z.2 j| :=
    funext fun z ↦ l1Dist_def _ _
  rw [heq]
  exact memLp_finsetSum _ fun j _ ↦ memLp_absDiff_prod P (hX j)

private lemma measurable_l1Dist {p : ℕ} :
    Measurable (fun q : (Fin p → ℝ) × (Fin p → ℝ) ↦ l1Dist q.1 q.2) := by
  simp_rw [l1Dist_def]
  exact Finset.measurable_sum _ fun j _ ↦
    continuous_abs.measurable.comp
      (((measurable_pi_apply j).comp measurable_fst).sub
        ((measurable_pi_apply j).comp measurable_snd))

private lemma variance_l1Dist_map_eq {Ω : Type*} [MeasurableSpace Ω] {p R : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → Fin p → ℝ} {Y : Ω → Fin R}
    (hX_meas : Measurable X) (hY_meas : Measurable Y) :
    Var[fun z : ((Fin p → ℝ) × Fin R) × ((Fin p → ℝ) × Fin R) ↦ l1Dist z.1.1 z.2.1;
        (P.map fun ω ↦ (X ω, Y ω)).prod (P.map fun ω ↦ (X ω, Y ω))] =
      Var[fun z : Ω × Ω ↦ l1Dist (X z.1) (X z.2); P.prod P] := by
  let φ : Ω → (Fin p → ℝ) × Fin R := fun ω ↦ (X ω, Y ω)
  have hφ : Measurable φ := hX_meas.prodMk hY_meas
  have hmap_prod : (P.map φ).prod (P.map φ) = (P.prod P).map (Prod.map φ φ) :=
    Measure.map_prod_map P P hφ hφ
  have hvar_map :
      Var[fun z : ((Fin p → ℝ) × Fin R) × ((Fin p → ℝ) × Fin R) ↦ l1Dist z.1.1 z.2.1;
          (P.prod P).map (Prod.map φ φ)] =
        Var[(fun z : ((Fin p → ℝ) × Fin R) × ((Fin p → ℝ) × Fin R) ↦ l1Dist z.1.1 z.2.1) ∘
            Prod.map φ φ; P.prod P] :=
    variance_map (measurable_l1Dist.comp (measurable_fst.prodMap measurable_fst)).aemeasurable
      (hφ.prodMap hφ).aemeasurable
  change Var[fun z : ((Fin p → ℝ) × Fin R) × ((Fin p → ℝ) × Fin R) ↦ l1Dist z.1.1 z.2.1;
      (P.map φ).prod (P.map φ)] = _
  rw [hmap_prod, hvar_map]; rfl

/-- **Proposition 1 (Multivariate nonnegativity)**:
$0 \le \mathrm{CMCor}(\mathbf{X}, Y)$. -/
theorem cmCorMultivariateRV_nonneg {Ω : Type*} [MeasurableSpace Ω] {p R : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → Fin p → ℝ} {Y : Ω → Fin R}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_int : ∀ j : Fin p, Integrable (fun ω ↦ X ω j) P)
    (hp : ∀ k : Fin R, 0 < P.real {ω | Y ω = k}) :
    0 ≤ cmCorMultivariateRV P X Y := by
  rw [cmCorMultivariateRV_def, cmCorMultivariate_def]
  exact div_nonneg (cmMultivariateRV_nonneg P hX_meas hY_meas hX_int hp)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- **Proposition 1 (Multivariate upper bound)**:
$\mathrm{CMCor}(\mathbf{X}, Y) \le 1$ whenever each coordinate $X_j \in L^2(P)$. -/
theorem cmCorMultivariateRV_le_one {Ω : Type*} [MeasurableSpace Ω] {p R : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → Fin p → ℝ} {Y : Ω → Fin R}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_lp : ∀ j : Fin p, MemLp (fun ω ↦ X ω j) 2 P)
    (hp : ∀ k : Fin R, 0 < P.real {ω | Y ω = k}) :
    cmCorMultivariateRV P X Y ≤ 1 := by
  let μ : Measure ((Fin p → ℝ) × Fin R) := P.map fun ω ↦ (X ω, Y ω)
  have hXY_meas : Measurable (fun ω ↦ (X ω, Y ω)) := hX_meas.prodMk hY_meas
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hXY_meas.aemeasurable).mpr inferInstance
  have hpμ : ∀ k : Fin R, 0 < catProb μ k := fun k ↦ by
    rw [catProb_def, Measure.real, Measure.map_apply hXY_meas (measurableSet_snd_eq k)]
    exact hp k
  have hXμ : ∀ j : Fin p, MemLp (fun w : (Fin p → ℝ) × Fin R ↦ w.1 j) 2 μ := fun j ↦ by
    change MemLp ((fun v : Fin p → ℝ ↦ v j) ∘ Prod.fst) 2 μ
    rw [memLp_map_measure_iff
      ((measurable_pi_apply j).comp measurable_fst).aestronglyMeasurable hXY_meas.aemeasurable]
    exact hX_lp j
  have hnum_nonneg : 0 ≤ cmMultivariate μ := by
    simpa [cmMultivariateRV_def] using
      cmMultivariateRV_nonneg P hX_meas hY_meas (fun j ↦ (hX_lp j).integrable one_le_two) hp
  have hsq : (cmMultivariate μ) ^ 2 ≤
      Var[fun z : ((Fin p → ℝ) × Fin R) × ((Fin p → ℝ) × Fin R) ↦ l1Dist z.1.1 z.2.1;
        μ.prod μ] * ((R : ℝ) - 1) := by
    rw [cmMultivariate_def, cmMultivariateWithProbs_def]
    exact cm_sq_le_variance_mul μ hpμ l1Dist (memLp_l1Dist_prod μ hXμ)
  rw [cmCorMultivariateRV_def, cmCorMultivariate_def]
  exact div_sqrt_mul_sqrt_le_one hnum_nonneg (variance_nonneg _ _) hsq

/-- **Proposition 1 (Multivariate zero characterization)**:
When $R \ge 2$, each $X_j \in L^2(P)$, and $\mathrm{Var}(\|\mathbf{X}_1 - \mathbf{X}_2\|_1) > 0$,
$\mathrm{CMCor}(\mathbf{X}, Y) = 0$ if and only if each coordinate $X_j$ is independent of $Y$. -/
theorem cmCorMultivariateRV_eq_zero_iff_forall_coord_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {p R : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → Fin p → ℝ} {Y : Ω → Fin R}
    (hR : 2 ≤ R) (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_lp : ∀ j : Fin p, MemLp (fun ω ↦ X ω j) 2 P)
    (hp : ∀ k : Fin R, 0 < P.real {ω | Y ω = k})
    (hvar : 0 < Var[fun z : Ω × Ω ↦ l1Dist (X z.1) (X z.2); P.prod P]) :
    cmCorMultivariateRV P X Y = 0 ↔ ∀ j : Fin p, IndepFun (fun ω ↦ X ω j) Y P := by
  have hR1 : 0 < (R : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (lt_of_lt_of_le one_lt_two hR))
  have hden :
      √(Var[fun z : ((Fin p → ℝ) × Fin R) × ((Fin p → ℝ) × Fin R) ↦ l1Dist z.1.1 z.2.1;
          (P.map fun ω ↦ (X ω, Y ω)).prod (P.map fun ω ↦ (X ω, Y ω))]) *
        √((R : ℝ) - 1) ≠ 0 := by
    rw [variance_l1Dist_map_eq P hX_meas hY_meas]
    exact mul_ne_zero (Real.sqrt_pos.mpr hvar).ne' (Real.sqrt_pos.mpr hR1).ne'
  rw [cmCorMultivariateRV_def, cmCorMultivariate_def, div_eq_zero_iff]
  simp only [hden, or_false]
  exact cmMultivariateRV_eq_zero_iff_forall_coord_indepFun P hX_meas hY_meas
    (fun j ↦ (hX_lp j).integrable one_le_two) hp

/-- **Proposition 1 (Multivariate affine invariance)**:
For all $\mathbf{a} \in \mathbb{R}^p$ and $b \in \mathbb{R}$ with $b \ne 0$,
$\mathrm{CMCor}(\mathbf{a} + b \mathbf{X}, Y) = \mathrm{CMCor}(\mathbf{X}, Y)$. -/
theorem cmCorMultivariateRV_affine_invariant {Ω : Type*} [MeasurableSpace Ω] {p R : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → Fin p → ℝ} {Y : Ω → Fin R}
    (hX_meas : Measurable X) (hY_meas : Measurable Y) {a : Fin p → ℝ} {b : ℝ} (hb : b ≠ 0) :
    cmCorMultivariateRV P (fun ω j ↦ a j + b * X ω j) Y = cmCorMultivariateRV P X Y := by
  let X' : Ω → Fin p → ℝ := fun ω j ↦ a j + b * X ω j
  have hX'_meas : Measurable X' :=
    measurable_pi_iff.mpr fun j ↦
      measurable_const.add (measurable_const.mul ((measurable_pi_apply j).comp hX_meas))
  have hl1_id : ∀ ω₁ ω₂ : Ω, l1Dist (X' ω₁) (X' ω₂) = |b| * l1Dist (X ω₁) (X ω₂) := fun ω₁ ω₂ ↦ by
    simp only [l1Dist_def, X', Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : (a j + b * X ω₁ j) - (a j + b * X ω₂ j) = b * (X ω₁ j - X ω₂ j) := by ring
    rw [hsub, abs_mul]
  have hnum : cmMultivariate (P.map fun ω ↦ (X' ω, Y ω)) =
      |b| * cmMultivariate (P.map fun ω ↦ (X ω, Y ω)) := by
    rw [cmMultivariate_def, cmMultivariateWithProbs_def, cmMultivariate_def,
      cmMultivariateWithProbs_def]
    exact cm_affine_scale P hX_meas hX'_meas hY_meas l1Dist measurable_l1Dist hl1_id
  have hvar :
      Var[fun z : ((Fin p → ℝ) × Fin R) × ((Fin p → ℝ) × Fin R) ↦ l1Dist z.1.1 z.2.1;
          (P.map fun ω ↦ (X' ω, Y ω)).prod (P.map fun ω ↦ (X' ω, Y ω))] =
        |b| ^ 2 *
          Var[fun z : ((Fin p → ℝ) × Fin R) × ((Fin p → ℝ) × Fin R) ↦ l1Dist z.1.1 z.2.1;
              (P.map fun ω ↦ (X ω, Y ω)).prod (P.map fun ω ↦ (X ω, Y ω))] := by
    rw [variance_l1Dist_map_eq P hX'_meas hY_meas, variance_l1Dist_map_eq P hX_meas hY_meas]
    have hfn : (fun z : Ω × Ω ↦ l1Dist (X' z.1) (X' z.2)) = fun z ↦ |b| * l1Dist (X z.1) (X z.2) :=
      funext fun z ↦ hl1_id z.1 z.2
    rw [hfn, variance_const_mul]
  rw [cmCorMultivariateRV_def, cmCorMultivariate_def, cmCorMultivariateRV_def,
    cmCorMultivariate_def, hnum, hvar, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg b),
    mul_assoc, mul_div_mul_left _ _ (abs_ne_zero.mpr hb)]

/-! ### 3. Counterexample at $b = 0$ to Unqualified Affine Invariance (Proposition 1.2) -/

private lemma uniformMeasure_singleton (a b x : ℝ) :
    TauCeti.Probability.uniformMeasure a b {x} = 0 := by
  rw [TauCeti.Probability.uniformMeasure_apply,
    measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero]

private lemma uniformMeasure_Ioc_self {a b : ℝ} (hab : a < b) :
    TauCeti.Probability.uniformMeasure a b (Ioc a b) = 1 := by
  rw [TauCeti.Probability.uniformMeasure_apply, Set.inter_self, Real.volume_Ioc]
  exact ENNReal.inv_mul_cancel (by simp; linarith) (by simp)

private lemma uniformMeasure_Ioc_disjoint {a₁ b₁ a₂ b₂ : ℝ} (h : b₁ ≤ a₂) :
    TauCeti.Probability.uniformMeasure a₂ b₂ (Ioc a₁ b₁) = 0 := by
  have hinter : Ioc a₁ b₁ ∩ Ioc a₂ b₂ = ∅ := by
    ext x; simp only [mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2; linarith
  rw [TauCeti.Probability.uniformMeasure_apply, hinter, measure_empty, mul_zero]

/-- **Counterexample to Proposition 1.2 at $b = 0$ (univariate)**: There exists a joint
probability measure $\mu$ on $\mathbb{R} \times \mathrm{Fin}\,2$ with atomless continuous
$X$-marginal, positive category probabilities, $X \in L^2(\mu)$, and $\mathrm{CMCor}(X, Y) > 0$,
yet $\mathrm{CMCor}(a + 0 \cdot X, Y) = 0 \ne \mathrm{CMCor}(X, Y)$ for every $a \in \mathbb{R}$. -/
theorem exists_cmCorUnivariateRV_affine_invariant_false_at_zero :
    ∃ (μ : Measure (ℝ × Fin 2)),
      IsProbabilityMeasure μ ∧
      NullSingletonClass (μ.map Prod.fst) ∧
      (∀ k : Fin 2, 0 < catProb μ k) ∧
      MemLp Prod.fst 2 μ ∧
      0 < cmCorUnivariateRV μ Prod.fst Prod.snd ∧
      ∀ a : ℝ, cmCorUnivariateRV μ (fun _ ↦ a) Prod.snd ≠
        cmCorUnivariateRV μ Prod.fst Prod.snd := by
  let u0 := TauCeti.Probability.uniformMeasure 0 1
  let u1 := TauCeti.Probability.uniformMeasure 2 3
  have : IsProbabilityMeasure u0 :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have : IsProbabilityMeasure u1 :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let μ0 : Measure (ℝ × Fin 2) := u0.prod (Measure.dirac 0)
  let μ1 : Measure (ℝ × Fin 2) := u1.prod (Measure.dirac 1)
  let μ : Measure (ℝ × Fin 2) := (1 / 2 : ℝ≥0∞) • μ0 + (1 / 2 : ℝ≥0∞) • μ1
  have hμ_apply : ∀ S : Set (ℝ × Fin 2),
      μ S = (1 / 2 : ℝ≥0∞) * μ0 S + (1 / 2 : ℝ≥0∞) * μ1 S := fun S ↦ by
    simp [μ, smul_apply, add_apply, smul_eq_mul]
  have hhalf : (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 := by
    refine (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp ?_
    rw [ENNReal.toReal_add (by simp) (by simp)]; norm_num
  have hprob : IsProbabilityMeasure μ :=
    ⟨by rw [hμ_apply, measure_univ, measure_univ, mul_one, hhalf]⟩
  have hnull : NullSingletonClass (μ.map Prod.fst) := ⟨fun x ↦ by
    rw [Measure.map_apply measurable_fst (measurableSet_singleton x),
      show Prod.fst ⁻¹' ({x} : Set ℝ) = {x} ×ˢ univ by ext w; simp,
      hμ_apply, Measure.prod_prod, Measure.prod_prod,
      uniformMeasure_singleton, uniformMeasure_singleton]
    simp⟩
  have hp : ∀ k : Fin 2, 0 < catProb μ k := fun k ↦ by
    fin_cases k
    · change 0 < catProb μ (0 : Fin 2)
      rw [catProb_def, Measure.real,
        show {w : ℝ × Fin 2 | w.2 = 0} = univ ×ˢ {(0 : Fin 2)} by ext w; simp,
        hμ_apply, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ]
      simp
    · change 0 < catProb μ (1 : Fin 2)
      rw [catProb_def, Measure.real,
        show {w : ℝ × Fin 2 | w.2 = 1} = univ ×ˢ {(1 : Fin 2)} by ext w; simp,
        hμ_apply, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ]
      simp
  have hX_lp : MemLp (Prod.fst : ℝ × Fin 2 → ℝ) 2 μ := by
    refine MemLp.of_bound measurable_fst.aestronglyMeasurable 3 ?_
    rw [ae_iff]
    have hsub : {w : ℝ × Fin 2 | ¬ ‖w.1‖ ≤ 3} ⊆ ({x : ℝ | ¬ |x| ≤ 3} ×ˢ univ) := fun w hw ↦ by
      simpa [Real.norm_eq_abs] using hw
    refine measure_mono_null hsub ?_
    have hd0 : {x : ℝ | ¬ |x| ≤ 3} ∩ Ioc 0 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, not_le, mem_empty_iff_false,
        iff_false, not_and]; intro hx h0; linarith [abs_of_pos h0]
    have hd1 : {x : ℝ | ¬ |x| ≤ 3} ∩ Ioc 2 3 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, not_le, mem_empty_iff_false,
        iff_false, not_and]; intro hx _; linarith [abs_of_pos (by linarith : 0 < x)]
    rw [hμ_apply, Measure.prod_prod, Measure.prod_prod,
      TauCeti.Probability.uniformMeasure_apply, TauCeti.Probability.uniformMeasure_apply,
      hd0, hd1]
    simp
  have hIoc0 : μ (Ioc 0 1 ×ˢ univ) = 1 / 2 := by
    rw [hμ_apply, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one,
      uniformMeasure_Ioc_self (by norm_num), uniformMeasure_Ioc_disjoint (by norm_num)]
    simp
  have hIoc2 : μ (Ioc 2 3 ×ˢ univ) = 1 / 2 := by
    have hu1_self : u1 (Ioc 2 3) = 1 := uniformMeasure_Ioc_self (by norm_num)
    have hu0_disj : u0 (Ioc 2 3) = 0 := by
      have hinter : Ioc (2 : ℝ) 3 ∩ Ioc 0 1 = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
        intro h23 h01; linarith
      rw [TauCeti.Probability.uniformMeasure_apply, hinter, measure_empty, mul_zero]
    rw [hμ_apply, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one,
      hu0_disj, hu1_self]
    simp
  have hnot_indep : ¬ IndepFun Prod.fst Prod.snd μ := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    push Not
    refine ⟨Ioc 0 1, {(0 : Fin 2)}, measurableSet_Ioc, measurableSet_singleton 0, ?_⟩
    rw [show Prod.fst ⁻¹' Ioc (0 : ℝ) 1 ∩ Prod.snd ⁻¹' {(0 : Fin 2)} = Ioc 0 1 ×ˢ {0} by
      ext w; simp,
      show Prod.fst ⁻¹' Ioc (0 : ℝ) 1 = Ioc 0 1 ×ˢ univ by ext w; simp,
      show Prod.snd ⁻¹' {(0 : Fin 2)} = univ ×ˢ {0} by ext w; simp,
      hIoc0]
    have h0 : μ (Ioc 0 1 ×ˢ {(0 : Fin 2)}) = 1 / 2 := by
      rw [hμ_apply, Measure.prod_prod, Measure.prod_prod, uniformMeasure_Ioc_self (by norm_num),
        uniformMeasure_Ioc_disjoint (by norm_num)]
      simp
    have hu0 : μ (univ ×ˢ {(0 : Fin 2)}) = 1 / 2 := by
      rw [hμ_apply, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ]
      simp
    rw [h0, hu0]
    intro hcontra
    have hreal := congr_arg ENNReal.toReal hcontra
    simp at hreal
  have hvar : 0 < Var[fun z : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ |z.1.1 - z.2.1|; μ.prod μ] := by
    let f : (ℝ × Fin 2) × (ℝ × Fin 2) → ℝ := fun z ↦ |z.1.1 - z.2.1|
    have hf_lp : MemLp f 2 (μ.prod μ) := memLp_absDiff_prod μ hX_lp
    refine lt_of_le_of_ne (variance_nonneg _ _) fun h0 ↦ ?_
    have hae := ae_eq_integral_of_variance_eq_zero hf_lp h0.symm
    have hex : ∀ {E : Set ((ℝ × Fin 2) × (ℝ × Fin 2))},
        (μ.prod μ) E ≠ 0 → ∃ z ∈ E, f z = (μ.prod μ)[f] := by
      intro E hE
      by_contra hnone; push Not at hnone
      exact hE (measure_mono_null (fun z hz ↦ hnone z hz) (ae_iff.mp hae))
    have hE1 : (μ.prod μ) ((Ioc 0 1 ×ˢ univ) ×ˢ (Ioc 0 1 ×ˢ univ)) ≠ 0 := by
      rw [Measure.prod_prod, hIoc0]; norm_num
    have hE2 : (μ.prod μ) ((Ioc 0 1 ×ˢ univ) ×ˢ (Ioc 2 3 ×ˢ univ)) ≠ 0 := by
      rw [Measure.prod_prod, hIoc0, hIoc2]; norm_num
    obtain ⟨z₁, hz₁, hfz₁⟩ := hex hE1
    obtain ⟨z₂, hz₂, hfz₂⟩ := hex hE2
    simp only [mem_prod, mem_univ, and_true, mem_Ioc] at hz₁ hz₂
    have hlt1 : (μ.prod μ)[f] < 1 := by
      rw [← hfz₁]
      exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    have hgt1 : 1 < (μ.prod μ)[f] := by
      rw [← hfz₂]
      exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    linarith
  have hpos : 0 < cmCorUnivariateRV μ Prod.fst Prod.snd := by
    have hge := cmCorUnivariateRV_nonneg μ measurable_fst measurable_snd
      (hX_lp.integrable one_le_two) hp
    have hne : cmCorUnivariateRV μ Prod.fst Prod.snd ≠ 0 :=
      mt (cmCorUnivariateRV_eq_zero_iff_indepFun μ (by norm_num) measurable_fst measurable_snd
        hX_lp hp hvar).mp hnot_indep
    exact lt_of_le_of_ne hge hne.symm
  have hconst_zero : ∀ a : ℝ, cmCorUnivariateRV μ (fun _ ↦ a) Prod.snd = 0 := fun a ↦ by
    let φ : ℝ × Fin 2 → ℝ × Fin 2 := fun w ↦ (a, w.2)
    have hφ : Measurable φ := measurable_const.prodMk measurable_snd
    have hmap_prod : (μ.map φ).prod (μ.map φ) = (μ.prod μ).map (Prod.map φ φ) :=
      Measure.map_prod_map μ μ hφ hφ
    have hnum : cmUnivariate (μ.map φ) = 0 := by
      rw [cmUnivariate_def, cmUnivariateWithProbs_def, hmap_prod,
        integral_map
          (f := fun z : (ℝ × Fin 2) × (ℝ × Fin 2) ↦
            |z.1.1 - z.2.1| * catWeight (catProb (μ.map φ)) z.1.2 z.2.2)
          (hφ.prodMap hφ).aemeasurable
          (((continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable.comp
            (measurable_fst.prodMap measurable_fst)).mul
            (measurable_catWeight (catProb (μ.map φ)))).aestronglyMeasurable]
      simp [φ]
    rw [cmCorUnivariateRV_def, cmCorUnivariate_def]
    change cmUnivariate (μ.map φ) / _ = 0
    rw [hnum, zero_div]
  exact ⟨μ, hprob, hnull, hp, hX_lp, hpos, fun a ↦ by rw [hconst_zero a]; exact hpos.ne⟩

/-- **Counterexample to Proposition 1.2 at $b = 0$ (multivariate, $p = 1$)**: Embedding the
atomless univariate witness into $(\mathrm{Fin}\,1 \to \mathbb{R}) \times \mathrm{Fin}\,2$ shows
that $\mathrm{CMCor}(\mathbf{a} + 0 \cdot \mathbf{X}, Y) = 0 \ne \mathrm{CMCor}(\mathbf{X}, Y)$. -/
theorem exists_cmCorMultivariateRV_affine_invariant_false_at_zero :
    ∃ (μ : Measure ((Fin 1 → ℝ) × Fin 2)),
      IsProbabilityMeasure μ ∧
      NullSingletonClass (μ.map Prod.fst) ∧
      (∀ k : Fin 2, 0 < catProb μ k) ∧
      (∀ j : Fin 1, MemLp (fun w : (Fin 1 → ℝ) × Fin 2 ↦ w.1 j) 2 μ) ∧
      0 < cmCorMultivariateRV μ Prod.fst Prod.snd ∧
      ∀ a : Fin 1 → ℝ, cmCorMultivariateRV μ (fun _ ↦ a) Prod.snd ≠
        cmCorMultivariateRV μ Prod.fst Prod.snd := by
  obtain ⟨μ₀, hprob₀, hnull₀, hp₀, hX_lp₀, hpos₀, _⟩ :=
    exists_cmCorUnivariateRV_affine_invariant_false_at_zero
  let φ : ℝ × Fin 2 → (Fin 1 → ℝ) × Fin 2 := fun w ↦ (fun _ ↦ w.1, w.2)
  have hφ : Measurable φ :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_fst).prodMk measurable_snd
  let μ : Measure ((Fin 1 → ℝ) × Fin 2) := μ₀.map φ
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr hprob₀
  have hnull : NullSingletonClass (μ.map Prod.fst) := ⟨fun v ↦ by
    rw [Measure.map_apply measurable_fst (measurableSet_singleton v),
      Measure.map_apply hφ (measurable_fst (measurableSet_singleton v))]
    have hpre : φ ⁻¹' (Prod.fst ⁻¹' {v}) = Prod.fst ⁻¹' {v 0} := by
      ext w; simp only [mem_preimage, mem_singleton_iff, φ]
      exact ⟨fun h ↦ congr_fun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
    rw [hpre, ← Measure.map_apply measurable_fst (measurableSet_singleton (v 0))]
    exact hnull₀.measure_singleton (v 0)⟩
  have hcat : catProb μ = catProb μ₀ := by
    ext k
    rw [catProb_def, catProb_def, Measure.real, Measure.real,
      Measure.map_apply hφ (measurableSet_snd_eq k)]
    rfl
  have hp : ∀ k : Fin 2, 0 < catProb μ k := fun k ↦ by rw [hcat]; exact hp₀ k
  have hX_lp : ∀ j : Fin 1, MemLp (fun w : (Fin 1 → ℝ) × Fin 2 ↦ w.1 j) 2 μ := fun j ↦ by
    fin_cases j
    change MemLp ((fun v : Fin 1 → ℝ ↦ v 0) ∘ Prod.fst) 2 (μ₀.map φ)
    rw [memLp_map_measure_iff ((measurable_pi_apply 0).comp measurable_fst).aestronglyMeasurable
      hφ.aemeasurable]
    exact hX_lp₀
  have hl1_eq : ∀ x y : ℝ, l1Dist (fun _ : Fin 1 ↦ x) (fun _ : Fin 1 ↦ y) = |x - y| :=
    fun x y ↦ by simp [l1Dist_def]
  have hcm_eq : cmMultivariate μ = cmUnivariate μ₀ := by
    have hmap_prod : μ.prod μ = (μ₀.prod μ₀).map (Prod.map φ φ) :=
      Measure.map_prod_map μ₀ μ₀ hφ hφ
    have hm_int : Measurable (fun z : ((Fin 1 → ℝ) × Fin 2) × ((Fin 1 → ℝ) × Fin 2) ↦
        l1Dist z.1.1 z.2.1 * catWeight (catProb μ) z.1.2 z.2.2) :=
      (measurable_l1Dist.comp (measurable_fst.prodMap measurable_fst)).mul
        (measurable_catWeight (catProb μ))
    rw [cmMultivariate_def, cmMultivariateWithProbs_def, hmap_prod,
      integral_map (hφ.prodMap hφ).aemeasurable hm_int.aestronglyMeasurable,
      cmUnivariate_def, cmUnivariateWithProbs_def, hcat]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp [Prod.map, φ]; rw [hl1_eq]
  have hvar_eq :
      Var[fun z : ((Fin 1 → ℝ) × Fin 2) × ((Fin 1 → ℝ) × Fin 2) ↦ l1Dist z.1.1 z.2.1;
          μ.prod μ] =
        Var[fun z : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ |z.1.1 - z.2.1|; μ₀.prod μ₀] := by
    have hmap_prod : μ.prod μ = (μ₀.prod μ₀).map (Prod.map φ φ) :=
      Measure.map_prod_map μ₀ μ₀ hφ hφ
    rw [hmap_prod, variance_map
      (X := fun z : ((Fin 1 → ℝ) × Fin 2) × ((Fin 1 → ℝ) × Fin 2) ↦ l1Dist z.1.1 z.2.1)
      (measurable_l1Dist.comp (measurable_fst.prodMap measurable_fst)).aemeasurable
      (hφ.prodMap hφ).aemeasurable]
    refine variance_congr (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp [Function.comp, Prod.map, φ]; rw [hl1_eq]
  have hcor_eq :
      cmCorMultivariateRV μ Prod.fst Prod.snd = cmCorUnivariateRV μ₀ Prod.fst Prod.snd := by
    have hmap_id1 : μ.map (fun w : (Fin 1 → ℝ) × Fin 2 ↦ (w.1, w.2)) = μ := Measure.map_id
    have hmap_id0 : μ₀.map (fun w : ℝ × Fin 2 ↦ (w.1, w.2)) = μ₀ := Measure.map_id
    rw [cmCorMultivariateRV_def, cmCorMultivariate_def, hmap_id1, hcm_eq, hvar_eq,
      cmCorUnivariateRV_def, cmCorUnivariate_def, hmap_id0]
  have hpos : 0 < cmCorMultivariateRV μ Prod.fst Prod.snd := by rw [hcor_eq]; exact hpos₀
  have hconst_zero : ∀ a : Fin 1 → ℝ, cmCorMultivariateRV μ (fun _ ↦ a) Prod.snd = 0 := fun a ↦ by
    let ψ : (Fin 1 → ℝ) × Fin 2 → (Fin 1 → ℝ) × Fin 2 := fun w ↦ (a, w.2)
    have hψ : Measurable ψ := measurable_const.prodMk measurable_snd
    have hmap_prod : (μ.map ψ).prod (μ.map ψ) = (μ.prod μ).map (Prod.map ψ ψ) :=
      Measure.map_prod_map μ μ hψ hψ
    have hnum : cmMultivariate (μ.map ψ) = 0 := by
      rw [cmMultivariate_def, cmMultivariateWithProbs_def, hmap_prod,
        integral_map
          (f := fun z : ((Fin 1 → ℝ) × Fin 2) × ((Fin 1 → ℝ) × Fin 2) ↦
            l1Dist z.1.1 z.2.1 * catWeight (catProb (μ.map ψ)) z.1.2 z.2.2)
          (hψ.prodMap hψ).aemeasurable
          ((measurable_l1Dist.comp (measurable_fst.prodMap measurable_fst)).mul
            (measurable_catWeight (catProb (μ.map ψ)))).aestronglyMeasurable]
      simp [ψ, l1Dist_def]
    rw [cmCorMultivariateRV_def, cmCorMultivariate_def]
    change cmMultivariate (μ.map ψ) / _ = 0
    rw [hnum, zero_div]
  exact ⟨μ, hprob, hnull, hp, hX_lp, hpos, fun a ↦ by rw [hconst_zero a]; exact hpos.ne⟩

end Papers.arxiv_2610_34932
