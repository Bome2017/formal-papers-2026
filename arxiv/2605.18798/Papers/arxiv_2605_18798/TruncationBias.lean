module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiki Miyagawa, Akinori F. Ebihara,
   "Accurate Evaluation of Quickest Changepoint Detectors via Non-parametric Survival Analysis",
   arXiv:2605.18798 (v1), https://arxiv.org/abs/2605.18798. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18798.Estimators
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.HasLaw

/-!
# Truncation Bias Bounds for KM-ARL, KM-ADD, LB-ARL, and LB-ADD

This module formalizes Section 4 (`Truncation bias`) and Appendix B.3–B.4 of Miyagawa and
Ebihara, *Accurate Evaluation of Quickest Changepoint Detectors via Non-parametric Survival
Analysis* (`arXiv:2605.18798v1`), proved under standard Lean axioms.

## Main declarations

- `covariance_eq_half_integral_prod`, `monotone_antitone_mul_sub_nonpos`,
  `covariance_monotone_antitone_nonpos`: independent-copy covariance identity and Lemma B.4
  ($\mathrm{Cov}(f(X), h(X)) \le 0$ for monotone $f$ and antitone $h$).
- `measureReal_le_eq_setIntegral_Iic`, `cond_integral_eq_div_setIntegral_Iic`,
  `cond_integral_le_of_indepFun_ae_le`: Tonelli representation and general random-truncation
  inequality $\mathbb{E}[X \mid X \le Y] \le \mathbb{E}[X \mid X \le y_{\max}]$.
- `kmArlTarget_eq_cond_add_survival`, `kmAddTarget_eq_cond_add_survival`: truncated RMST
  conditional decompositions Eq. (38) and its ADD counterpart.
- `lbArlTarget_le_cond_cdfUpperEdge`, `kmArlTruncationBias_bounds`,
  `kmArlTruncationBias_bounds_of_mutualIndep`: Lemma B.3, Theorem 4.3 / B.3
  ($\mathcal{B}_{\mathrm{TR}}(\hat{\mu}_T^{\mathrm{(LB)}}) \le
  \mathcal{B}_{\mathrm{TR}}(\hat{\mu}_T^{\mathrm{(KM)}}) \le 0$ at $a = T_{\max}^*$), and an
  online-QCD mutual-independence corollary.
- `lbAddTarget_le_cond_cdfUpperEdge`, `kmAddTruncationBias_bounds`: Lemma B.5 and Theorem 4.4 / B.4
  ($\mathcal{B}_{\mathrm{TR}}(\hat{M}_T^{\mathrm{(LB)}}) \le
  \mathcal{B}_{\mathrm{TR}}(\hat{M}_T^{\mathrm{(KM)}}) \le 0$ at $b = \Delta T_{\max}^*$).
- `exists_strict_kmArl_and_kmAdd_truncationBias_bounds`: explicit non-degenerate QCD model
  jointly satisfying all hypotheses of Theorems 4.3 and 4.4 with strict inequalities.

## Source correspondence

- `_main.tex` (Section 4, lines 587–616; Appendix B.3–B.4, lines
  1462–1759), `arXiv:2605.18798v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_18798

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Appendix B.3: Independent-Copy Covariance Identity and Lemma B.4 -/

/-- Independent-copy covariance identity: for square-integrable random variables `U, V` on a
probability space `P`, `cov[U, V; P]` equals one half of the product expectation of
`(U p.1 - U p.2) * (V p.1 - V p.2)`. -/
theorem covariance_eq_half_integral_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    cov[U, V; P] =
      (1 / 2 : ℝ) * ∫ p : Ω × Ω, (U p.1 - U p.2) * (V p.1 - V p.2) ∂(P.prod P) := by
  have hU1 : MemLp (fun p : Ω × Ω ↦ U p.1) 2 (P.prod P) := hU.comp_fst P
  have hU2 : MemLp (fun p : Ω × Ω ↦ U p.2) 2 (P.prod P) := hU.comp_snd P
  have hV1 : MemLp (fun p : Ω × Ω ↦ V p.1) 2 (P.prod P) := hV.comp_fst P
  have hV2 : MemLp (fun p : Ω × Ω ↦ V p.2) 2 (P.prod P) := hV.comp_snd P
  have h11 : Integrable (fun p : Ω × Ω ↦ U p.1 * V p.1) (P.prod P) := hU1.integrable_mul hV1
  have h22 : Integrable (fun p : Ω × Ω ↦ U p.2 * V p.2) (P.prod P) := hU2.integrable_mul hV2
  have h12 : Integrable (fun p : Ω × Ω ↦ U p.1 * V p.2) (P.prod P) := hU1.integrable_mul hV2
  have h21 : Integrable (fun p : Ω × Ω ↦ U p.2 * V p.1) (P.prod P) := hU2.integrable_mul hV1
  have hadd1 : Integrable (fun p : Ω × Ω ↦ U p.1 * V p.1 + U p.2 * V p.2) (P.prod P) :=
    h11.add h22
  have hadd2 : Integrable (fun p : Ω × Ω ↦ U p.1 * V p.2 + U p.2 * V p.1) (P.prod P) :=
    h12.add h21
  have hexp :
      (fun p : Ω × Ω ↦ (U p.1 - U p.2) * (V p.1 - V p.2)) =
        fun p : Ω × Ω ↦
          (U p.1 * V p.1 + U p.2 * V p.2) - (U p.1 * V p.2 + U p.2 * V p.1) := by
    ext p; ring
  have hI11 : ∫ p : Ω × Ω, U p.1 * V p.1 ∂(P.prod P) = ∫ ω, U ω * V ω ∂P := by
    rw [integral_fun_fst (fun ω ↦ U ω * V ω), probReal_univ, one_smul]
  have hI22 : ∫ p : Ω × Ω, U p.2 * V p.2 ∂(P.prod P) = ∫ ω, U ω * V ω ∂P := by
    rw [integral_fun_snd (fun ω ↦ U ω * V ω), probReal_univ, one_smul]
  have hI12 : ∫ p : Ω × Ω, U p.1 * V p.2 ∂(P.prod P) = (∫ ω, U ω ∂P) * ∫ ω, V ω ∂P :=
    integral_prod_mul U V
  have hI21 : ∫ p : Ω × Ω, U p.2 * V p.1 ∂(P.prod P) = (∫ ω, V ω ∂P) * ∫ ω, U ω ∂P := by
    have hswap : (fun p : Ω × Ω ↦ U p.2 * V p.1) = fun p : Ω × Ω ↦ V p.1 * U p.2 := by
      ext p; ring
    rw [hswap, integral_prod_mul V U]
  rw [hexp, integral_sub hadd1 hadd2, integral_add h11 h22, integral_add h12 h21,
    hI11, hI22, hI12, hI21, covariance_eq_sub hU hV]
  change (∫ ω, (U * V) ω ∂P) - (∫ ω, U ω ∂P) * (∫ ω, V ω ∂P) = _
  simp only [Pi.mul_apply]
  ring

/-- Composed form of the independent-copy covariance identity (Eq. `eq:covariant_identity`). -/
theorem covariance_fun_eq_half_integral_prod {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α}
    (hX : AEMeasurable X P) {f h : α → ℝ} (hf : MemLp f 2 (P.map X))
    (hh : MemLp h 2 (P.map X)) :
    cov[fun ω ↦ f (X ω), fun ω ↦ h (X ω); P] =
      (1 / 2 : ℝ) *
        ∫ p : Ω × Ω, (f (X p.1) - f (X p.2)) * (h (X p.1) - h (X p.2)) ∂(P.prod P) :=
  covariance_eq_half_integral_prod (hf.comp_of_map hX) (hh.comp_of_map hX)

/-- Pointwise nonpositivity of `(f x - f y) * (h x - h y)` for monotone `f` and antitone `h`
(Eq. (52)). -/
theorem monotone_antitone_mul_sub_nonpos {α : Type*} [LinearOrder α] {f h : α → ℝ}
    (hf : Monotone f) (hh : Antitone h) (x y : α) :
    (f x - f y) * (h x - h y) ≤ 0 := by
  rcases le_total x y with hxy | hyx
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf hxy)) (sub_nonneg.mpr (hh hxy))
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hf hyx)) (sub_nonpos.mpr (hh hyx))

/-- **Lemma B.4**: covariance of a monotone function and an
antitone function of a random variable is nonpositive. -/
theorem covariance_monotone_antitone_nonpos {Ω α : Type*} [MeasurableSpace Ω] [LinearOrder α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {f h : α → ℝ} (hf : Monotone f)
    (hh : Antitone h) (hf_mem : MemLp (fun ω ↦ f (X ω)) 2 P)
    (hh_mem : MemLp (fun ω ↦ h (X ω)) 2 P) :
    cov[fun ω ↦ f (X ω), fun ω ↦ h (X ω); P] ≤ 0 := by
  rw [covariance_eq_half_integral_prod hf_mem hh_mem]
  refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_
  exact integral_nonpos fun p ↦ monotone_antitone_mul_sub_nonpos hf hh (X p.1) (X p.2)

/-- Law-based variant of Lemma B.4 assuming square-integrability under `P.map X`. -/
theorem covariance_monotone_antitone_nonpos_of_memLp_map {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [LinearOrder α] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α}
    (hX : AEMeasurable X P) {f h : α → ℝ} (hf : Monotone f) (hh : Antitone h)
    (hf_mem : MemLp f 2 (P.map X)) (hh_mem : MemLp h 2 (P.map X)) :
    cov[fun ω ↦ f (X ω), fun ω ↦ h (X ω); P] ≤ 0 :=
  covariance_monotone_antitone_nonpos hf hh (hf_mem.comp_of_map hX) (hh_mem.comp_of_map hX)

/-! ### Appendix B.3: General Independent Random-Truncation Inequality (Eq. (41)) -/

private lemma measureReal_le_antitone {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsFiniteMeasure Q] (Y : Ω → ℝ) :
    Antitone (fun x : ℝ ↦ Q.real {ω | x ≤ Y ω}) := by
  intro x₁ x₂ hx
  exact measureReal_mono fun ω (hω : x₂ ≤ Y ω) ↦ hx.trans hω

private lemma measureReal_le_eq_zero_of_gt {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {Y : Ω → ℝ} {ymax x : ℝ} (hY_le : ∀ᵐ ω ∂Q, Y ω ≤ ymax) (hx : ymax < x) :
    Q.real {ω | x ≤ Y ω} = 0 := by
  have hnull : Q {ω | x ≤ Y ω} = 0 := by
    refine measure_mono_null (fun ω (hω : x ≤ Y ω) ↦ ?_) (ae_iff.mp hY_le)
    exact not_le_of_gt (hx.trans_le hω)
  simp [measureReal_def, hnull]

private lemma measure_le_ymax_ne_zero {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {X Y : Ω → ℝ} {ymax : ℝ} (hY_le : ∀ᵐ ω ∂Q, Y ω ≤ ymax)
    (hpos : Q {ω | X ω ≤ Y ω} ≠ 0) :
    Q {ω | X ω ≤ ymax} ≠ 0 := by
  intro hzero
  apply hpos
  refine measure_mono_null (s := {ω | X ω ≤ Y ω})
    (t := {ω | X ω ≤ ymax} ∪ {ω | ¬ Y ω ≤ ymax}) (fun ω hω ↦ ?_) ?_
  · by_cases hY : Y ω ≤ ymax
    · exact Or.inl (le_trans hω hY)
    · exact Or.inr hY
  · exact measure_union_null hzero (ae_iff.mp hY_le)

/-- Tonelli representation Eq. (43): for independent `X, Y` with `Y ≤ ymax` almost surely,
`Q.real {ω | X ω ≤ Y ω} = ∫ x in Set.Iic ymax, Q.real {ω | x ≤ Y ω} ∂(Q.map X)`. -/
theorem measureReal_le_eq_setIntegral_Iic {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hXY : X ⟂ᵢ[Q] Y) {ymax : ℝ} (hY_le : ∀ᵐ ω ∂Q, Y ω ≤ ymax) :
    Q.real {ω | X ω ≤ Y ω} = ∫ x in Set.Iic ymax, Q.real {ω | x ≤ Y ω} ∂(Q.map X) := by
  let S : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_snd
  have hmap_prod : Q.map (fun ω ↦ (X ω, Y ω)) = (Q.map X).prod (Q.map Y) :=
    hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hf_int : Integrable (S.indicator (1 : ℝ × ℝ → ℝ)) ((Q.map X).prod (Q.map Y)) :=
    (integrable_const (1 : ℝ)).indicator hS
  have hLHS :
      Q.real {ω | X ω ≤ Y ω} =
        ∫ p : ℝ × ℝ, S.indicator (1 : ℝ × ℝ → ℝ) p ∂((Q.map X).prod (Q.map Y)) := by
    have hpre : (fun ω ↦ (X ω, Y ω)) ⁻¹' S = {ω | X ω ≤ Y ω} := rfl
    rw [measureReal_def, ← hpre, ← Measure.map_apply (hX.prodMk hY) hS, hmap_prod,
      ← measureReal_def, ← integral_indicator_one hS]
  have hinner : ∀ x : ℝ,
      (∫ y : ℝ, S.indicator (1 : ℝ × ℝ → ℝ) (x, y) ∂(Q.map Y)) = Q.real {ω | x ≤ Y ω} := by
    intro x
    have hind : (fun y : ℝ ↦ S.indicator (1 : ℝ × ℝ → ℝ) (x, y)) =
        (Set.Ici x).indicator (1 : ℝ → ℝ) := by
      ext y; by_cases hxy : x ≤ y <;> simp [S, hxy]
    rw [hind, integral_indicator_one measurableSet_Ici, measureReal_def,
      Measure.map_apply hY measurableSet_Ici, ← measureReal_def]
    rfl
  have hg_zero : ∀ x ∉ Set.Iic ymax, Q.real {ω | x ≤ Y ω} = 0 := fun x hx ↦
    measureReal_le_eq_zero_of_gt hY_le (not_le.mp hx)
  rw [hLHS, integral_prod _ hf_int]
  simp_rw [hinner]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hg_zero).symm

/-- Tonelli representation Eq. (44) numerator: for independent `X, Y` with `0 ≤ X` and `Y ≤ ymax`
almost surely, `∫ ω in {ω | X ω ≤ Y ω}, X ω ∂Q = ∫ x in Set.Iic ymax, x * Q.real {ω | x ≤ Y ω}
∂(Q.map X)`. -/
theorem setIntegral_le_eq_setIntegral_Iic {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hXY : X ⟂ᵢ[Q] Y) (hX_nn : ∀ᵐ ω ∂Q, 0 ≤ X ω) {ymax : ℝ}
    (hY_le : ∀ᵐ ω ∂Q, Y ω ≤ ymax) :
    ∫ ω in {ω | X ω ≤ Y ω}, X ω ∂Q =
      ∫ x in Set.Iic ymax, x * Q.real {ω | x ≤ Y ω} ∂(Q.map X) := by
  let A : Set (ℝ × ℝ) := {p | p.1 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.2 ≤ ymax}
  have hA : MeasurableSet A :=
    (measurableSet_le measurable_fst measurable_snd).inter
      ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_snd measurable_const))
  let h : ℝ × ℝ → ℝ := A.indicator Prod.fst
  have hh_meas : Measurable h := measurable_fst.indicator hA
  have hh_bound : ∀ p : ℝ × ℝ, ‖h p‖ ≤ max ymax 0 := by
    intro p
    by_cases hp : p ∈ A
    · have h0 : 0 ≤ p.1 := hp.2.1
      have h1 : p.1 ≤ ymax := hp.1.trans hp.2.2
      rw [show h p = p.1 from Set.indicator_of_mem hp _, Real.norm_of_nonneg h0]
      exact h1.trans (le_max_left ymax 0)
    · rw [show h p = 0 from Set.indicator_of_notMem hp _, norm_zero]
      exact le_max_right ymax 0
  have hmap_prod : Q.map (fun ω ↦ (X ω, Y ω)) = (Q.map X).prod (Q.map Y) :=
    hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hh_int : Integrable h ((Q.map X).prod (Q.map Y)) :=
    Integrable.of_bound hh_meas.aestronglyMeasurable (max ymax 0) (ae_of_all _ hh_bound)
  have hE : MeasurableSet {ω | X ω ≤ Y ω} := measurableSet_le hX hY
  have hLHS_ae :
      {ω | X ω ≤ Y ω}.indicator X =ᵐ[Q] fun ω ↦ h (X ω, Y ω) := by
    filter_upwards [hX_nn, hY_le] with ω hωX hωY
    by_cases hω : X ω ≤ Y ω
    · have hp : (X ω, Y ω) ∈ A := ⟨hω, hωX, hωY⟩
      rw [Set.indicator_of_mem hω, show h (X ω, Y ω) = X ω from Set.indicator_of_mem hp _]
    · have hp : (X ω, Y ω) ∉ A := fun hmem ↦ hω hmem.1
      rw [Set.indicator_of_notMem hω, show h (X ω, Y ω) = 0 from Set.indicator_of_notMem hp _]
  have hLHS :
      ∫ ω in {ω | X ω ≤ Y ω}, X ω ∂Q =
        ∫ p : ℝ × ℝ, h p ∂((Q.map X).prod (Q.map Y)) := by
    rw [← integral_indicator hE, integral_congr_ae hLHS_ae, ← hmap_prod,
      integral_map (hX.prodMk hY).aemeasurable hh_meas.aestronglyMeasurable]
  have hY_ae : ∀ᵐ y ∂(Q.map Y), y ≤ ymax :=
    (ae_map_iff hY.aemeasurable measurableSet_Iic).mpr hY_le
  have hX_ae : ∀ᵐ x ∂(Q.map X), 0 ≤ x :=
    (ae_map_iff hX.aemeasurable measurableSet_Ici).mpr hX_nn
  have hinner_eq : ∀ x : ℝ, 0 ≤ x → x ≤ ymax →
      (∫ y : ℝ, h (x, y) ∂(Q.map Y)) = x * Q.real {ω | x ≤ Y ω} := by
    intro x hx0 hxy
    have hae : (fun y : ℝ ↦ h (x, y)) =ᵐ[Q.map Y] (Set.Ici x).indicator (fun _ ↦ x) := by
      filter_upwards [hY_ae] with y hy
      by_cases hxy' : x ≤ y
      · have hp : (x, y) ∈ A := ⟨hxy', hx0, hy⟩
        rw [show h (x, y) = x from Set.indicator_of_mem hp _,
          Set.indicator_of_mem (show y ∈ Set.Ici x from hxy')]
      · have hp : (x, y) ∉ A := fun hmem ↦ hxy' hmem.1
        rw [show h (x, y) = 0 from Set.indicator_of_notMem hp _,
          Set.indicator_of_notMem (show y ∉ Set.Ici x from hxy')]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ici, setIntegral_const,
      smul_eq_mul, mul_comm, measureReal_def, Measure.map_apply hY measurableSet_Ici,
      ← measureReal_def]
    rfl
  have hinner_zero : ∀ x : ℝ, ¬ (0 ≤ x ∧ x ≤ ymax) →
      (∫ y : ℝ, h (x, y) ∂(Q.map Y)) = 0 := by
    intro x hx
    have hfun : (fun y : ℝ ↦ h (x, y)) = fun _ ↦ 0 := by
      ext y
      have hp : (x, y) ∉ A := fun hmem ↦ hx ⟨hmem.2.1, hmem.1.trans hmem.2.2⟩
      exact Set.indicator_of_notMem hp _
    simp [hfun]
  have hrhs_ae :
      (fun x : ℝ ↦ ∫ y : ℝ, h (x, y) ∂(Q.map Y)) =ᵐ[Q.map X]
        (Set.Iic ymax).indicator (fun x ↦ x * Q.real {ω | x ≤ Y ω}) := by
    filter_upwards [hX_ae] with x hx0
    by_cases hxy : x ≤ ymax
    · rw [hinner_eq x hx0 hxy, Set.indicator_of_mem (show x ∈ Set.Iic ymax from hxy)]
    · rw [hinner_zero x (fun hpair ↦ hxy hpair.2),
        Set.indicator_of_notMem (show x ∉ Set.Iic ymax from hxy)]
  rw [hLHS, integral_prod _ hh_int, integral_congr_ae hrhs_ae, integral_indicator measurableSet_Iic]

/-- Conditional expectation ratio representation Eq. (44)–(45). -/
theorem cond_integral_eq_div_setIntegral_Iic {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hXY : X ⟂ᵢ[Q] Y) (hX_nn : ∀ᵐ ω ∂Q, 0 ≤ X ω) {ymax : ℝ}
    (hY_le : ∀ᵐ ω ∂Q, Y ω ≤ ymax) :
    ∫ ω, X ω ∂Q[| {ω | X ω ≤ Y ω}] =
      (∫ x in Set.Iic ymax, x * Q.real {ω | x ≤ Y ω} ∂(Q.map X)) /
        (∫ x in Set.Iic ymax, Q.real {ω | x ≤ Y ω} ∂(Q.map X)) := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ← measureReal_def, inv_mul_eq_div, setIntegral_le_eq_setIntegral_Iic hX hY hXY hX_nn hY_le,
    measureReal_le_eq_setIntegral_Iic hX hY hXY hY_le]

/-- **General Independent Random-Truncation Inequality (Eq. (41), (49)–(51))**: if `X, Y` are
independent under probability measure `Q` with `0 ≤ X` and `Y ≤ ymax` almost surely and
`Q {ω | X ω ≤ Y ω} ≠ 0`, then `𝔼[X | X ≤ Y] ≤ 𝔼[X | X ≤ ymax]`. -/
theorem cond_integral_le_of_indepFun_ae_le {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hXY : X ⟂ᵢ[Q] Y) (hX_nn : ∀ᵐ ω ∂Q, 0 ≤ X ω) {ymax : ℝ}
    (hY_le : ∀ᵐ ω ∂Q, Y ω ≤ ymax) (hpos : Q {ω | X ω ≤ Y ω} ≠ 0) :
    ∫ ω, X ω ∂Q[| {ω | X ω ≤ Y ω}] ≤ ∫ ω, X ω ∂Q[| {ω | X ω ≤ ymax}] := by
  let g : ℝ → ℝ := fun x ↦ Q.real {ω | x ≤ Y ω}
  have hg_anti : Antitone g := measureReal_le_antitone Q Y
  have hQ_ymax_ne : Q {ω | X ω ≤ ymax} ≠ 0 := measure_le_ymax_ne_zero hY_le hpos
  have hmap_ne : (Q.map X) (Set.Iic ymax) ≠ 0 := by
    rw [Measure.map_apply hX measurableSet_Iic]
    exact hQ_ymax_ne
  let ν : Measure ℝ := (Q.map X)[| Set.Iic ymax]
  have hν_prob : IsProbabilityMeasure ν := cond_isProbabilityMeasure hmap_ne
  have hm_pos : 0 < (Q.map X).real (Set.Iic ymax) :=
    ENNReal.toReal_pos hmap_ne (measure_ne_top _ _)
  have hX_ae_map : ∀ᵐ x ∂(Q.map X), 0 ≤ x :=
    (ae_map_iff hX.aemeasurable measurableSet_Ici).mpr hX_nn
  have hX_ae_ν : ∀ᵐ x ∂ν, 0 ≤ x := cond_absolutelyContinuous hX_ae_map
  have hIic_ae_ν : ∀ᵐ x ∂ν, x ≤ ymax := ae_cond_mem measurableSet_Iic
  have hid_mem : MemLp id 2 ν := by
    refine MemLp.of_bound aestronglyMeasurable_id (max ymax 0) ?_
    filter_upwards [hX_ae_ν, hIic_ae_ν] with x hx0 hxy
    rw [id_eq, Real.norm_of_nonneg hx0]
    exact hxy.trans (le_max_left ymax 0)
  have hg_mem : MemLp g 2 ν := by
    refine MemLp.of_bound hg_anti.measurable.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hcov : cov[id, g; ν] ≤ 0 :=
    covariance_monotone_antitone_nonpos monotone_id hg_anti hid_mem hg_mem
  rw [covariance_eq_sub hid_mem hg_mem] at hcov
  have hprod_mul :
      (∫ x, id x * g x ∂ν) ≤ (∫ x, id x ∂ν) * ∫ x, g x ∂ν :=
    sub_nonpos.mp hcov
  have hE_den : (∫ x, g x ∂ν) = Q.real {ω | X ω ≤ Y ω} / (Q.map X).real (Set.Iic ymax) := by
    rw [show ν = (Q.map X)[| Set.Iic ymax] from rfl, ProbabilityTheory.cond, integral_smul_measure,
      smul_eq_mul, ENNReal.toReal_inv, ← measureReal_def, inv_mul_eq_div,
      ← measureReal_le_eq_setIntegral_Iic hX hY hXY hY_le]
  have hden_pos : 0 < ∫ x, g x ∂ν := by
    rw [hE_den]
    exact div_pos (ENNReal.toReal_pos hpos (measure_ne_top _ _)) hm_pos
  have hdiv_le : (∫ x, id x * g x ∂ν) / (∫ x, g x ∂ν) ≤ ∫ x, id x ∂ν :=
    (div_le_iff₀ hden_pos).mpr hprod_mul
  have hLHS_eq :
      ∫ ω, X ω ∂Q[| {ω | X ω ≤ Y ω}] = (∫ x, id x * g x ∂ν) / (∫ x, g x ∂ν) := by
    have hnum :
        ∫ x, id x * g x ∂ν =
          (∫ x in Set.Iic ymax, x * g x ∂(Q.map X)) / (Q.map X).real (Set.Iic ymax) := by
      rw [show ν = (Q.map X)[| Set.Iic ymax] from rfl, ProbabilityTheory.cond,
        integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ← measureReal_def, inv_mul_eq_div]
      rfl
    have hden' :
        ∫ x, g x ∂ν =
          (∫ x in Set.Iic ymax, g x ∂(Q.map X)) / (Q.map X).real (Set.Iic ymax) := by
      rw [show ν = (Q.map X)[| Set.Iic ymax] from rfl, ProbabilityTheory.cond,
        integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ← measureReal_def, inv_mul_eq_div]
    rw [cond_integral_eq_div_setIntegral_Iic hX hY hXY hX_nn hY_le, hnum, hden',
      div_div_div_cancel_right₀ hm_pos.ne']
  have hRHS_eq : ∫ ω, X ω ∂Q[| {ω | X ω ≤ ymax}] = ∫ x, id x ∂ν := by
    have hset : X ⁻¹' Set.Iic ymax = {ω | X ω ≤ ymax} := rfl
    have hmap_real : (Q.map X).real (Set.Iic ymax) = Q.real {ω | X ω ≤ ymax} := by
      rw [measureReal_def, Measure.map_apply hX measurableSet_Iic, hset, ← measureReal_def]
    have hint_map : ∫ x in Set.Iic ymax, id x ∂(Q.map X) = ∫ ω in {ω | X ω ≤ ymax}, X ω ∂Q := by
      rw [setIntegral_map measurableSet_Iic aestronglyMeasurable_id hX.aemeasurable, hset]
      rfl
    rw [show ν = (Q.map X)[| Set.Iic ymax] from rfl]
    simp_rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ← measureReal_def]
    rw [hmap_real, hint_map]
  rw [hLHS_eq, hRHS_eq]
  exact hdiv_le

/-! ### Support Upper Endpoints and Truncated RMST Conditional Decompositions (Eq. (38)) -/

/-- Almost-everywhere upper bound `x ≤ cdfUpperEdge μ` for any finite measure `μ` with
`{t : ℝ | cdf μ t = 1}.Nonempty`. -/
theorem ae_le_cdfUpperEdge_of_isFiniteMeasure {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hbdd : {t : ℝ | ProbabilityTheory.cdf μ t = 1}.Nonempty) :
    ∀ᵐ x ∂μ, x ≤ cdfUpperEdge μ := by
  let a := cdfUpperEdge μ
  have hcdf : ProbabilityTheory.cdf μ a = 1 := cdf_cdfUpperEdge_eq_one hbdd
  have hl := ProbabilityTheory.lintegral_condCDF ((Measure.dirac Unit.unit).prod μ) a
  have hfst : ((Measure.dirac Unit.unit).prod μ).fst = (μ Set.univ) • Measure.dirac Unit.unit := by
    ext s hs
    have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set ℝ) := by ext p; simp
    rw [Measure.fst_apply hs, hpre, smul_apply, smul_eq_mul, Measure.prod_prod, mul_comm]
  rw [hfst, lintegral_smul_measure, lintegral_dirac, Measure.prod_prod,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, one_mul] at hl
  change μ Set.univ * ENNReal.ofReal (ProbabilityTheory.cdf μ a) = μ (Set.Iic a) at hl
  have heq : μ Set.univ = μ (Set.Iic a) := by
    simpa [hcdf] using hl
  have hIoi : μ (Set.Ioi a) = 0 := by
    rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top μ _), ← heq, tsub_self]
  rw [ae_iff]
  have hset : {x : ℝ | ¬ x ≤ a} = Set.Ioi a := by ext x; simp [not_le]
  rwa [hset]

/-- Under `[IsFiniteMeasure P]`, `T ≤ cdfUpperEdge (P.map T)` holds `(preChangeCond P ν)`-a.e. -/
theorem ae_le_cdfUpperEdge_preChangeCond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hT : Measurable T)
    (hbdd : {t : ℝ | ProbabilityTheory.cdf (P.map T) t = 1}.Nonempty) :
    ∀ᵐ ω ∂preChangeCond P ν, T ω ≤ cdfUpperEdge (P.map T) := by
  have hmap : ∀ᵐ x ∂(P.map T), x ≤ cdfUpperEdge (P.map T) :=
    ae_le_cdfUpperEdge_of_isFiniteMeasure hbdd
  have hP : ∀ᵐ ω ∂P, T ω ≤ cdfUpperEdge (P.map T) :=
    (ae_map_iff hT.aemeasurable measurableSet_Iic).mp hmap
  rw [preChangeCond_def]
  exact cond_absolutelyContinuous hP

/-- Under `[IsFiniteMeasure P]`, `delayHorizon T ν ≤ cdfUpperEdge (P.map (delayHorizon T ν))`
holds `(postChangeDelayCond P τ ν)`-a.e. -/
theorem ae_le_cdfUpperEdge_postChangeDelayCond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hT : Measurable T)
    (hν : Measurable ν)
    (hbdd : {t : ℝ | ProbabilityTheory.cdf (P.map (delayHorizon T ν)) t = 1}.Nonempty) :
    ∀ᵐ ω ∂postChangeDelayCond P τ ν,
      delayHorizon T ν ω ≤ cdfUpperEdge (P.map (delayHorizon T ν)) := by
  have hΔT : Measurable (delayHorizon T ν) := measurable_delayHorizon hT hν
  have hmap : ∀ᵐ x ∂(P.map (delayHorizon T ν)),
      x ≤ cdfUpperEdge (P.map (delayHorizon T ν)) :=
    ae_le_cdfUpperEdge_of_isFiniteMeasure hbdd
  have hP : ∀ᵐ ω ∂P, delayHorizon T ν ω ≤ cdfUpperEdge (P.map (delayHorizon T ν)) :=
    (ae_map_iff hΔT.aemeasurable measurableSet_Iic).mp hmap
  rw [postChangeDelayCond_def]
  exact cond_absolutelyContinuous hP

private lemma integrableOn_preChange_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ)
    (hP : P {ω | ν ω = ⊤} ≠ 0) (hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω) (a : ℝ) :
    Integrable τ (preChangeCond P ν)[| {ω | τ ω ≤ a}] := by
  have hprob : IsProbabilityMeasure (preChangeCond P ν) := by
    rw [preChangeCond_def]; exact cond_isProbabilityMeasure hP
  have h1 : ∀ᵐ ω ∂(preChangeCond P ν)[| {ω | τ ω ≤ a}], 0 ≤ τ ω :=
    cond_absolutelyContinuous hτ_nn
  have h2 : ∀ᵐ ω ∂(preChangeCond P ν)[| {ω | τ ω ≤ a}], τ ω ≤ a :=
    ae_cond_mem (measurableSet_le hτ measurable_const)
  refine Integrable.of_bound hτ.aestronglyMeasurable a ?_
  filter_upwards [h1, h2] with ω hω0 hωa
  rw [Real.norm_of_nonneg hω0]
  exact hωa

/-- Conditional expectation `𝔼[τ | ν = ∞, τ ≤ a]` never exceeds `a` when `0 ≤ a` and `τ ≥ 0`
almost everywhere on `{ν = ∞}` (handles `P {ν = ∞ ∧ τ ≤ a} = 0` cleanly). -/
theorem cond_le_cutoff_arl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ) (hν : Measurable ν)
    (hP : P {ω | ν ω = ⊤} ≠ 0) (hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω) {a : ℝ}
    (ha : 0 ≤ a) :
    ∫ ω, τ ω ∂P[| {ω | ν ω = ⊤ ∧ τ ω ≤ a}] ≤ a := by
  have hcond_eq : P[| {ω | ν ω = ⊤ ∧ τ ω ≤ a}] = (preChangeCond P ν)[| {ω | τ ω ≤ a}] := by
    rw [preChangeCond_def,
      cond_cond_eq_cond_inter (measurableSet_preChange hν)
        (measurableSet_le hτ measurable_const) P]
    rfl
  rw [hcond_eq]
  by_cases hA : (preChangeCond P ν) {ω | τ ω ≤ a} = 0
  · simp [cond_eq_zero_of_meas_eq_zero hA, ha]
  · have hprob : IsProbabilityMeasure (preChangeCond P ν) := by
      rw [preChangeCond_def]; exact cond_isProbabilityMeasure hP
    have hprobA : IsProbabilityMeasure (preChangeCond P ν)[| {ω | τ ω ≤ a}] :=
      cond_isProbabilityMeasure hA
    have hint : Integrable τ (preChangeCond P ν)[| {ω | τ ω ≤ a}] :=
      integrableOn_preChange_le hτ hP hτ_nn a
    have hae : ∀ᵐ ω ∂(preChangeCond P ν)[| {ω | τ ω ≤ a}], τ ω ≤ a :=
      ae_cond_mem (measurableSet_le hτ measurable_const)
    calc
      ∫ ω, τ ω ∂(preChangeCond P ν)[| {ω | τ ω ≤ a}]
          ≤ ∫ ω, (a : ℝ) ∂(preChangeCond P ν)[| {ω | τ ω ≤ a}] :=
        integral_mono_ae hint (integrable_const a) hae
      _ = a := by simp

private lemma rmst_eq_cond_add_survival_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {X : Ω → ℝ} (hX : Measurable X)
    (hX_nn : ∀ᵐ ω ∂Q, 0 ≤ X ω) {a : ℝ} (ha : 0 ≤ a)
    (hsurv : ProbabilityTheory.survivalFun (Q.map X) a = Q.real {ω | a < X ω}) :
    ProbabilityTheory.rmst (Q.map X) a =
      (∫ ω, X ω ∂Q[| {ω | X ω ≤ a}]) +
        ProbabilityTheory.survivalFun (Q.map X) a * (a - ∫ ω, X ω ∂Q[| {ω | X ω ≤ a}]) := by
  have hmap_prob : IsProbabilityMeasure (Q.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have h0 : (Q.map X) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply hX measurableSet_Iio,
      show X ⁻¹' Set.Iio 0 = {ω | ¬ 0 ≤ X ω} from by ext ω; simp [not_le]]
    exact ae_iff.mp hX_nn
  have hmin_int : Integrable (fun ω ↦ min (X ω) a) Q := by
    refine Integrable.of_bound (hX.min measurable_const).aestronglyMeasurable a ?_
    filter_upwards [hX_nn] with ω hω
    rw [Real.norm_of_nonneg (le_min hω ha)]
    exact min_le_right _ _
  have hrmst : ProbabilityTheory.rmst (Q.map X) a = ∫ ω, min (X ω) a ∂Q := by
    rw [ProbabilityTheory.rmst_eq_integral_min h0 ha, integral_map hX.aemeasurable (by fun_prop)]
  let A₁ : Set Ω := {ω | X ω ≤ a}
  let A₂ : Set Ω := {ω | a < X ω}
  have hA₁ : MeasurableSet A₁ := measurableSet_le hX measurable_const
  have hA₂ : MeasurableSet A₂ := measurableSet_lt measurable_const hX
  have hdisj : Disjoint A₁ A₂ :=
    Set.disjoint_left.mpr fun ω (h1 : X ω ≤ a) (h2 : a < X ω) ↦ not_lt_of_ge h1 h2
  have hunion : A₁ ∪ A₂ = Set.univ := by ext ω; simp [A₁, A₂, le_or_gt]
  have hsplit :
      ∫ ω, min (X ω) a ∂Q = (∫ ω in A₁, min (X ω) a ∂Q) + ∫ ω in A₂, min (X ω) a ∂Q := by
    rw [← setIntegral_univ (f := fun ω ↦ min (X ω) a), ← hunion,
      setIntegral_union hdisj hA₂ hmin_int.integrableOn hmin_int.integrableOn]
  have hI₁ : ∫ ω in A₁, min (X ω) a ∂Q = ∫ ω in A₁, X ω ∂Q :=
    setIntegral_congr_fun hA₁ fun ω hω ↦ min_eq_left hω
  have hI₂ : ∫ ω in A₂, min (X ω) a ∂Q = Q.real A₂ * a := by
    have hcongr : ∫ ω in A₂, min (X ω) a ∂Q = ∫ _ in A₂, a ∂Q :=
      setIntegral_congr_fun hA₂ fun ω hω ↦ min_eq_right (le_of_lt hω)
    rw [hcongr, setIntegral_const, smul_eq_mul]
  have hcompl : A₂ = A₁ᶜ := by ext ω; simp [A₁, A₂, not_le]
  rw [hrmst, hsplit, hI₁, hI₂, hsurv]
  by_cases hQ₁ : Q A₁ = 0
  · have hQ₁_real : Q.real A₁ = 0 := by simp [measureReal_def, hQ₁]
    have hQ₂_real : Q.real A₂ = 1 := by
      rw [hcompl, probReal_compl_eq_one_sub hA₁, hQ₁_real, sub_zero]
    have hset_zero : ∫ ω in A₁, X ω ∂Q = 0 := by
      have hQ₁_meas : Q.restrict A₁ = 0 := Measure.restrict_eq_zero.mpr hQ₁
      simp [hQ₁_meas]
    rw [cond_eq_zero_of_meas_eq_zero hQ₁, hQ₂_real, hset_zero]
    simp
  · have hQ₁_real : Q.real A₁ ≠ 0 := (ENNReal.toReal_pos hQ₁ (measure_ne_top _ _)).ne'
    have hQ₁_sub : Q.real A₁ = 1 - Q.real A₂ := by
      rw [hcompl, probReal_compl_eq_one_sub hA₁, sub_sub_cancel]
    have hset_mul : ∫ ω in A₁, X ω ∂Q = Q.real A₁ * ∫ ω, X ω ∂Q[| A₁] := by
      rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
        ← measureReal_def, mul_inv_cancel_left₀ hQ₁_real]
    rw [hset_mul, hQ₁_sub]
    ring

/-- Truncated RMST conditional decomposition Eq. (38) (`_main.tex:1492-1517`) for all `0 ≤ a`,
handling both `P {ν = ⊤ ∧ τ ≤ a} = 0` and `P {ν = ⊤ ∧ a < τ} = 0`. -/
theorem kmArlTarget_eq_cond_add_survival {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ)
    (hν : Measurable ν) (hP : P {ω | ν ω = ⊤} ≠ 0)
    (hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω) {a : ℝ} (ha : 0 ≤ a) :
    kmArlTarget P τ ν a =
      (∫ ω, τ ω ∂P[| {ω | ν ω = ⊤ ∧ τ ω ≤ a}]) +
        arlSurvival P τ ν a * (a - ∫ ω, τ ω ∂P[| {ω | ν ω = ⊤ ∧ τ ω ≤ a}]) := by
  let Q := preChangeCond P ν
  have hprob : IsProbabilityMeasure Q := by
    rw [show Q = preChangeCond P ν from rfl, preChangeCond_def]; exact cond_isProbabilityMeasure hP
  have hcond_eq : P[| {ω | ν ω = ⊤ ∧ τ ω ≤ a}] = Q[| {ω | τ ω ≤ a}] := by
    rw [show Q = preChangeCond P ν from rfl, preChangeCond_def,
      cond_cond_eq_cond_inter (measurableSet_preChange hν) (measurableSet_le hτ measurable_const) P]
    rfl
  rw [kmArlTarget_def, arlSurvival_def, hcond_eq]
  exact rmst_eq_cond_add_survival_of_ae_nonneg hτ hτ_nn ha
    (by rw [← arlSurvival_def]; exact arlSurvival_eq_cond_real hP hτ.aemeasurable a)

/-- Conditional expectation `𝔼[τ | ν = ∞, τ ≤ a]` never exceeds `kmArlTarget P τ ν a` when
`0 ≤ a`. -/
theorem cond_le_kmArlTarget {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ) (hν : Measurable ν)
    (hP : P {ω | ν ω = ⊤} ≠ 0) (hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω) {a : ℝ}
    (ha : 0 ≤ a) :
    ∫ ω, τ ω ∂P[| {ω | ν ω = ⊤ ∧ τ ω ≤ a}] ≤ kmArlTarget P τ ν a := by
  rw [kmArlTarget_eq_cond_add_survival hτ hν hP hτ_nn ha]
  have hS : 0 ≤ arlSurvival P τ ν a := by rw [arlSurvival_def]; exact survivalFun_nonneg _ a
  have hle : ∫ ω, τ ω ∂P[| {ω | ν ω = ⊤ ∧ τ ω ≤ a}] ≤ a :=
    cond_le_cutoff_arl hτ hν hP hτ_nn ha
  linarith [mul_nonneg hS (sub_nonneg.mpr hle)]

private lemma cond_le_cutoff_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ)
    (hν : Measurable ν) (hP : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ≠ 0) {b : ℝ}
    (hb : 0 ≤ b) :
    ∫ ω, detectionDelay τ ν ω
        ∂P[| {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧ detectionDelay τ ν ω ≤ b}] ≤ b := by
  have hm₁ : MeasurableSet {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} :=
    measurableSet_postChangeDelay hτ hν
  have hm₂ : MeasurableSet {ω | detectionDelay τ ν ω ≤ b} :=
    measurableSet_le (measurable_detectionDelay hτ hν) measurable_const
  have hinter :
      {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ∩ {ω | detectionDelay τ ν ω ≤ b} =
        {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧ detectionDelay τ ν ω ≤ b} := by
    ext ω; simp [and_assoc]
  rw [← hinter, ← cond_cond_eq_cond_inter hm₁ hm₂ P, ← postChangeDelayCond_def]
  by_cases hB : (postChangeDelayCond P τ ν) {ω | detectionDelay τ ν ω ≤ b} = 0
  · simp [cond_eq_zero_of_meas_eq_zero hB, hb]
  · have hprob : IsProbabilityMeasure (postChangeDelayCond P τ ν) := by
      rw [postChangeDelayCond_def]; exact cond_isProbabilityMeasure hP
    have hprobB :
        IsProbabilityMeasure (postChangeDelayCond P τ ν)[| {ω | detectionDelay τ ν ω ≤ b}] :=
      cond_isProbabilityMeasure hB
    have hΔ_nn : ∀ᵐ ω ∂(postChangeDelayCond P τ ν)[| {ω | detectionDelay τ ν ω ≤ b}],
        0 ≤ detectionDelay τ ν ω :=
      cond_absolutelyContinuous (ae_nonneg_detectionDelay_postChangeDelayCond P hτ hν)
    have hΔ_le : ∀ᵐ ω ∂(postChangeDelayCond P τ ν)[| {ω | detectionDelay τ ν ω ≤ b}],
        detectionDelay τ ν ω ≤ b :=
      ae_cond_mem hm₂
    have hint :
        Integrable (detectionDelay τ ν)
          (postChangeDelayCond P τ ν)[| {ω | detectionDelay τ ν ω ≤ b}] := by
      refine Integrable.of_bound (measurable_detectionDelay hτ hν).aestronglyMeasurable b ?_
      filter_upwards [hΔ_nn, hΔ_le] with ω hω0 hωb
      rw [Real.norm_of_nonneg hω0]
      exact hωb
    calc
      ∫ ω, detectionDelay τ ν ω
          ∂(postChangeDelayCond P τ ν)[| {ω | detectionDelay τ ν ω ≤ b}]
          ≤ ∫ ω, (b : ℝ) ∂(postChangeDelayCond P τ ν)[| {ω | detectionDelay τ ν ω ≤ b}] :=
        integral_mono_ae hint (integrable_const b) hΔ_le
      _ = b := by simp

/-- Truncated RMST conditional decomposition for KM-ADD (`_main.tex:1691-1718`) for all `0 ≤ b`,
handling both `P {ν < ⊤ ∧ 0 ≤ Δτ ≤ b} = 0` and `P {ν < ⊤ ∧ 0 ≤ Δτ ∧ b < Δτ} = 0`. -/
theorem kmAddTarget_eq_cond_add_survival {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ)
    (hν : Measurable ν) (hP : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ≠ 0)
    {b : ℝ} (hb : 0 ≤ b) :
    kmAddTarget P τ ν b =
      (∫ ω, detectionDelay τ ν ω
          ∂P[| {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧ detectionDelay τ ν ω ≤ b}]) +
        addSurvival P τ ν b *
          (b - ∫ ω, detectionDelay τ ν ω
            ∂P[| {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧ detectionDelay τ ν ω ≤ b}]) := by
  let Q := postChangeDelayCond P τ ν
  have hΔ_meas : Measurable (detectionDelay τ ν) := measurable_detectionDelay hτ hν
  have hprob : IsProbabilityMeasure Q := by
    rw [show Q = postChangeDelayCond P τ ν from rfl, postChangeDelayCond_def]
    exact cond_isProbabilityMeasure hP
  have hinter :
      {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ∩ {ω | detectionDelay τ ν ω ≤ b} =
        {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧ detectionDelay τ ν ω ≤ b} := by
    ext ω; simp [and_assoc]
  have hcond_eq :
      P[| {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧ detectionDelay τ ν ω ≤ b}] =
        Q[| {ω | detectionDelay τ ν ω ≤ b}] := by
    rw [show Q = postChangeDelayCond P τ ν from rfl, postChangeDelayCond_def,
      cond_cond_eq_cond_inter (measurableSet_postChangeDelay hτ hν)
        (measurableSet_le hΔ_meas measurable_const) P, hinter]
  rw [kmAddTarget_def, addSurvival_def, hcond_eq]
  exact rmst_eq_cond_add_survival_of_ae_nonneg hΔ_meas
    (ae_nonneg_detectionDelay_postChangeDelayCond P hτ hν) hb
    (by rw [← addSurvival_def]; exact addSurvival_eq_cond_real hP hΔ_meas.aemeasurable b)

/-- Conditional expectation `𝔼[Δτ | ν < ∞, 0 ≤ Δτ ≤ b]` never exceeds `kmAddTarget P τ ν b`
when `0 ≤ b`. -/
theorem cond_le_kmAddTarget {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ) (hν : Measurable ν)
    (hP : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ≠ 0) {b : ℝ} (hb : 0 ≤ b) :
    ∫ ω, detectionDelay τ ν ω
        ∂P[| {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧ detectionDelay τ ν ω ≤ b}] ≤
      kmAddTarget P τ ν b := by
  rw [kmAddTarget_eq_cond_add_survival hτ hν hP hb]
  have hS : 0 ≤ addSurvival P τ ν b := by rw [addSurvival_def]; exact survivalFun_nonneg _ b
  have hle := cond_le_cutoff_add hτ hν hP hb
  linarith [mul_nonneg hS (sub_nonneg.mpr hle)]

/-! ### Section 4 & Appendix B.3: Lemma B.3 and Theorem 4.3 / B.3 (KM-ARL Truncation Bias) -/

private lemma preChange_pos_of_inter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hpos : P {ω | ν ω = ⊤ ∧ τ ω ≤ T ω} ≠ 0) :
    P {ω | ν ω = ⊤} ≠ 0 := by
  intro hzero
  exact hpos (measure_mono_null (fun _ hω ↦ hω.1) hzero)

private lemma preChangeCond_le_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hν : Measurable ν)
    (hpos : P {ω | ν ω = ⊤ ∧ τ ω ≤ T ω} ≠ 0) :
    (preChangeCond P ν) {ω | τ ω ≤ T ω} ≠ 0 := by
  rw [preChangeCond_def, cond_apply (measurableSet_preChange hν)]
  have hinter : {ω | ν ω = ⊤} ∩ {ω | τ ω ≤ T ω} = {ω | ν ω = ⊤ ∧ τ ω ≤ T ω} := rfl
  rw [hinter]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top P _)) hpos

private lemma nonneg_cutoff_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {X Y : Ω → ℝ} {c : ℝ} (hpos : Q {ω | X ω ≤ Y ω} ≠ 0) (hX_nn : ∀ᵐ ω ∂Q, 0 ≤ X ω)
    (hY_le : ∀ᵐ ω ∂Q, Y ω ≤ c) :
    0 ≤ c := by
  by_contra hc
  apply hpos
  refine measure_mono_null (t := {ω | ¬ 0 ≤ X ω} ∪ {ω | ¬ Y ω ≤ c}) (fun ω hω ↦ ?_)
    (measure_union_null (ae_iff.mp hX_nn) (ae_iff.mp hY_le))
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
  exact (not_le_of_gt (lt_of_le_of_lt hnot.2 (not_le.mp hc))) (hnot.1.trans hω)

/-- General upper-bound comparison for Lemma B.3: if `T ≤ a` almost everywhere under
`preChangeCond P ν`, then `lbArlTarget P τ T ν ≤ 𝔼[τ | ν = ∞, τ ≤ a]`. -/
theorem lbArlTarget_le_cond_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ)
    (hT : Measurable T) (hν : Measurable ν) (hpos : P {ω | ν ω = ⊤ ∧ τ ω ≤ T ω} ≠ 0)
    (hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω) (hindep : τ ⟂ᵢ[preChangeCond P ν] T) {a : ℝ}
    (ha_le : ∀ᵐ ω ∂preChangeCond P ν, T ω ≤ a) :
    lbArlTarget P τ T ν ≤ ∫ ω, τ ω ∂P[| {ω | ν ω = ⊤ ∧ τ ω ≤ a}] := by
  have hP_pre : P {ω | ν ω = ⊤} ≠ 0 := preChange_pos_of_inter hpos
  have hprob : IsProbabilityMeasure (preChangeCond P ν) := by
    rw [preChangeCond_def]; exact cond_isProbabilityMeasure hP_pre
  have hQ_pos : (preChangeCond P ν) {ω | τ ω ≤ T ω} ≠ 0 := preChangeCond_le_pos hν hpos
  have hineq := cond_integral_le_of_indepFun_ae_le hτ hT hindep hτ_nn ha_le hQ_pos
  have hcond_eq : P[| {ω | ν ω = ⊤ ∧ τ ω ≤ a}] = (preChangeCond P ν)[| {ω | τ ω ≤ a}] := by
    rw [preChangeCond_def,
      cond_cond_eq_cond_inter (measurableSet_preChange hν)
        (measurableSet_le hτ measurable_const) P]
    rfl
  rwa [lbArlTarget_eq_cond_preChangeCond hτ hT hν, hcond_eq]

/-- **Lemma B.3**:
`lbArlTarget P τ T ν ≤ 𝔼[τ | ν = ∞, τ ≤ T_max^*]` for `T_max^* = cdfUpperEdge (P.map T)`. -/
theorem lbArlTarget_le_cond_cdfUpperEdge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ)
    (hT : Measurable T) (hν : Measurable ν) (hpos : P {ω | ν ω = ⊤ ∧ τ ω ≤ T ω} ≠ 0)
    (hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω) (hindep : τ ⟂ᵢ[preChangeCond P ν] T)
    (hbdd : {t : ℝ | ProbabilityTheory.cdf (P.map T) t = 1}.Nonempty) :
    lbArlTarget P τ T ν ≤
      ∫ ω, τ ω ∂P[| {ω | ν ω = ⊤ ∧ τ ω ≤ cdfUpperEdge (P.map T)}] :=
  lbArlTarget_le_cond_of_ae_le hτ hT hν hpos hτ_nn hindep
    (ae_le_cdfUpperEdge_preChangeCond hT hbdd)

/-- Difference form of Lemma B.3 with `T_max^* = cdfUpperEdge (P.map T)`. -/
theorem arl_cond_cdfUpperEdge_sub_lbArlTarget_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ)
    (hT : Measurable T) (hν : Measurable ν) (hpos : P {ω | ν ω = ⊤ ∧ τ ω ≤ T ω} ≠ 0)
    (hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω) (hindep : τ ⟂ᵢ[preChangeCond P ν] T)
    (hbdd : {t : ℝ | ProbabilityTheory.cdf (P.map T) t = 1}.Nonempty) :
    0 ≤
      (∫ ω, τ ω ∂P[| {ω | ν ω = ⊤ ∧ τ ω ≤ cdfUpperEdge (P.map T)}]) -
        lbArlTarget P τ T ν :=
  sub_nonneg.mpr (lbArlTarget_le_cond_cdfUpperEdge hτ hT hν hpos hτ_nn hindep hbdd)

/-- Conditional-law variant of Lemma B.3 using `cdfUpperEdge ((preChangeCond P ν).map T)`. -/
theorem lbArlTarget_le_cond_cdfUpperEdge_preChange {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ)
    (hT : Measurable T) (hν : Measurable ν) (hpos : P {ω | ν ω = ⊤ ∧ τ ω ≤ T ω} ≠ 0)
    (hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω) (hindep : τ ⟂ᵢ[preChangeCond P ν] T)
    (hbdd : {t : ℝ | ProbabilityTheory.cdf ((preChangeCond P ν).map T) t = 1}.Nonempty) :
    lbArlTarget P τ T ν ≤
      ∫ ω, τ ω ∂P[| {ω | ν ω = ⊤ ∧ τ ω ≤ cdfUpperEdge ((preChangeCond P ν).map T)}] := by
  have hP_pre : P {ω | ν ω = ⊤} ≠ 0 := preChange_pos_of_inter hpos
  have hprob : IsProbabilityMeasure (preChangeCond P ν) := by
    rw [preChangeCond_def]; exact cond_isProbabilityMeasure hP_pre
  have hmap_prob : IsProbabilityMeasure ((preChangeCond P ν).map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr hprob
  have ha_le : ∀ᵐ ω ∂preChangeCond P ν, T ω ≤ cdfUpperEdge ((preChangeCond P ν).map T) :=
    (ae_map_iff hT.aemeasurable measurableSet_Iic).mp (ae_le_cdfUpperEdge hbdd)
  exact lbArlTarget_le_cond_of_ae_le hτ hT hν hpos hτ_nn hindep ha_le

/-- Nonpositivity of KM-ARL truncation bias $\mathcal{B}_{\mathrm{TR}}(\hat{\mu}_T^{\mathrm{(KM)}})
\le 0$ for every nonnegative horizon `0 ≤ a`. -/
theorem kmArlTruncationBias_nonpos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} (hP : P {ω | ν ω = ⊤} ≠ 0)
    (hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω) (hint : Integrable τ (preChangeCond P ν))
    {a : ℝ} (ha : 0 ≤ a) :
    kmArlTruncationBias P τ ν a ≤ 0 := by
  rw [kmArlTruncationBias_eq_neg_tail_integral hP hτ_nn hint ha, neg_nonpos]
  refine setIntegral_nonneg measurableSet_Ioi fun t _ ↦ ?_
  rw [arlSurvival_def]; exact survivalFun_nonneg _ t

/-- First inequality of Theorem 4.3 / B.3 (`lbArlTruncationBias ≤ kmArlTruncationBias`) at
$a = T_{\max}^* = \mathrm{cdfUpperEdge}(P \circ T^{-1})$. -/
theorem lbArlTruncationBias_le_kmArlTruncationBias {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ)
    (hT : Measurable T) (hν : Measurable ν) (hpos : P {ω | ν ω = ⊤ ∧ τ ω ≤ T ω} ≠ 0)
    (hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω) (hindep : τ ⟂ᵢ[preChangeCond P ν] T)
    (hbdd : {t : ℝ | ProbabilityTheory.cdf (P.map T) t = 1}.Nonempty) :
    lbArlTruncationBias P τ T ν ≤ kmArlTruncationBias P τ ν (cdfUpperEdge (P.map T)) := by
  have hP_pre : P {ω | ν ω = ⊤} ≠ 0 := preChange_pos_of_inter hpos
  have ha_le : ∀ᵐ ω ∂preChangeCond P ν, T ω ≤ cdfUpperEdge (P.map T) :=
    ae_le_cdfUpperEdge_preChangeCond hT hbdd
  have ha_nn : 0 ≤ cdfUpperEdge (P.map T) :=
    nonneg_cutoff_of_ae_le (preChangeCond_le_pos hν hpos) hτ_nn ha_le
  have h1 := lbArlTarget_le_cond_cdfUpperEdge hτ hT hν hpos hτ_nn hindep hbdd
  have h2 := cond_le_kmArlTarget hτ hν hP_pre hτ_nn ha_nn
  rw [lbArlTruncationBias_def, kmArlTruncationBias_def]
  exact sub_le_sub_right (h1.trans h2) _

/-- **Theorem 4.3 / B.3**:
for $a = T_{\max}^* = \mathrm{cdfUpperEdge}(P \circ T^{-1})$,
$\mathcal{B}_{\mathrm{TR}}(\hat{\mu}_T^{\mathrm{(LB)}}) \le
\mathcal{B}_{\mathrm{TR}}(\hat{\mu}_T^{\mathrm{(KM)}}) \le 0$. -/
theorem kmArlTruncationBias_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ)
    (hT : Measurable T) (hν : Measurable ν) (hpos : P {ω | ν ω = ⊤ ∧ τ ω ≤ T ω} ≠ 0)
    (hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω) (hint : Integrable τ (preChangeCond P ν))
    (hindep : τ ⟂ᵢ[preChangeCond P ν] T)
    (hbdd : {t : ℝ | ProbabilityTheory.cdf (P.map T) t = 1}.Nonempty) :
    lbArlTruncationBias P τ T ν ≤ kmArlTruncationBias P τ ν (cdfUpperEdge (P.map T)) ∧
      kmArlTruncationBias P τ ν (cdfUpperEdge (P.map T)) ≤ 0 :=
  ⟨lbArlTruncationBias_le_kmArlTruncationBias hτ hT hν hpos hτ_nn hindep hbdd,
    kmArlTruncationBias_nonpos (preChange_pos_of_inter hpos) hτ_nn hint
      (nonneg_cutoff_of_ae_le (preChangeCond_le_pos hν hpos) hτ_nn
        (ae_le_cdfUpperEdge_preChangeCond hT hbdd))⟩

/-- Conditional-law variant of Theorem 4.3 / B.3 using
`cdfUpperEdge ((preChangeCond P ν).map T)`. -/
theorem kmArlTruncationBias_bounds_preChange {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ)
    (hT : Measurable T) (hν : Measurable ν) (hpos : P {ω | ν ω = ⊤ ∧ τ ω ≤ T ω} ≠ 0)
    (hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω) (hint : Integrable τ (preChangeCond P ν))
    (hindep : τ ⟂ᵢ[preChangeCond P ν] T)
    (hbdd : {t : ℝ | ProbabilityTheory.cdf ((preChangeCond P ν).map T) t = 1}.Nonempty) :
    lbArlTruncationBias P τ T ν ≤
        kmArlTruncationBias P τ ν (cdfUpperEdge ((preChangeCond P ν).map T)) ∧
      kmArlTruncationBias P τ ν (cdfUpperEdge ((preChangeCond P ν).map T)) ≤ 0 := by
  have hP_pre : P {ω | ν ω = ⊤} ≠ 0 := preChange_pos_of_inter hpos
  have hprob : IsProbabilityMeasure (preChangeCond P ν) := by
    rw [preChangeCond_def]; exact cond_isProbabilityMeasure hP_pre
  have hmap_prob : IsProbabilityMeasure ((preChangeCond P ν).map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr hprob
  have ha_le : ∀ᵐ ω ∂preChangeCond P ν, T ω ≤ cdfUpperEdge ((preChangeCond P ν).map T) :=
    (ae_map_iff hT.aemeasurable measurableSet_Iic).mp (ae_le_cdfUpperEdge hbdd)
  have ha_nn : 0 ≤ cdfUpperEdge ((preChangeCond P ν).map T) :=
    nonneg_cutoff_of_ae_le (preChangeCond_le_pos hν hpos) hτ_nn ha_le
  have h1 := lbArlTarget_le_cond_cdfUpperEdge_preChange hτ hT hν hpos hτ_nn hindep hbdd
  have h2 := cond_le_kmArlTarget hτ hν hP_pre hτ_nn ha_nn
  refine ⟨?_, kmArlTruncationBias_nonpos hP_pre hτ_nn hint ha_nn⟩
  rw [lbArlTruncationBias_def, kmArlTruncationBias_def]
  exact sub_le_sub_right (h1.trans h2) _

/-- When `ν` and `T` are independent under probability measure `P` with `P {ν = ⊤} ≠ 0`, the
conditional distribution of `T` on `{ν = ⊤}` equals `P.map T`. -/
theorem map_preChangeCond_eq_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hT : Measurable T)
    (hν : Measurable ν) (hP : P {ω | ν ω = ⊤} ≠ 0) (hνT : ν ⟂ᵢ[P] T) :
    (preChangeCond P ν).map T = P.map T := by
  ext s hs
  rw [Measure.map_apply hT hs, Measure.map_apply hT hs, preChangeCond_def,
    cond_apply (measurableSet_preChange hν)]
  have hinter : P ({ω | ν ω = ⊤} ∩ T ⁻¹' s) = P {ω | ν ω = ⊤} * P (T ⁻¹' s) := by
    have hpre : {ω | ν ω = ⊤} = ν ⁻¹' {⊤} := rfl
    rw [hpre]
    exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hνT) {⊤} s
      (measurableSet_singleton ⊤) hs
  rw [hinter, ← mul_assoc, ENNReal.inv_mul_cancel hP (measure_ne_top P _), one_mul]

/-- Mutual independence of `(τ, T, ν)` under `P` implies conditional independence of `τ` and `T`
given `{ν = ⊤}`. -/
theorem indepFun_preChangeCond_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hν : Measurable ν)
    (hP : P {ω | ν ω = ⊤} ≠ 0) (hτT : τ ⟂ᵢ[P] T) (hτTν : (fun ω ↦ (τ ω, T ω)) ⟂ᵢ[P] ν) :
    τ ⟂ᵢ[preChangeCond P ν] T := by
  have hprob : IsProbabilityMeasure (preChangeCond P ν) := by
    rw [preChangeCond_def]; exact cond_isProbabilityMeasure hP
  refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun A B hA hB ↦ ?_
  have hS : MeasurableSet {ω | ν ω = ⊤} := measurableSet_preChange hν
  have hν_inv : P {ω | ν ω = ⊤} ≠ ∞ := measure_ne_top P _
  have hmul : ∀ {E : Set (ℝ × ℝ)}, MeasurableSet E →
      (preChangeCond P ν) ((fun ω ↦ (τ ω, T ω)) ⁻¹' E) = P ((fun ω ↦ (τ ω, T ω)) ⁻¹' E) := by
    intro E hE
    rw [preChangeCond_def, cond_apply hS]
    have hinter : {ω | ν ω = ⊤} ∩ (fun ω ↦ (τ ω, T ω)) ⁻¹' E =
        (fun ω ↦ (τ ω, T ω)) ⁻¹' E ∩ ν ⁻¹' {⊤} := by
      ext ω; simp [and_comm]
    have hpre : {ω | ν ω = ⊤} = ν ⁻¹' {⊤} := rfl
    rw [hinter, (indepFun_iff_measure_inter_preimage_eq_mul.mp hτTν) E {⊤} hE
      (measurableSet_singleton ⊤), mul_comm (P ((fun ω ↦ (τ ω, T ω)) ⁻¹' E)), ← hpre,
      ← mul_assoc, ENNReal.inv_mul_cancel hP hν_inv, one_mul]
  have hAB : τ ⁻¹' A ∩ T ⁻¹' B = (fun ω ↦ (τ ω, T ω)) ⁻¹' (A ×ˢ B) := rfl
  have hA' : τ ⁻¹' A = (fun ω ↦ (τ ω, T ω)) ⁻¹' (A ×ˢ Set.univ) := by ext ω; simp
  have hB' : T ⁻¹' B = (fun ω ↦ (τ ω, T ω)) ⁻¹' (Set.univ ×ˢ B) := by ext ω; simp
  rw [hAB, hA', hB', hmul (hA.prod hB), hmul (hA.prod MeasurableSet.univ),
    hmul (MeasurableSet.univ.prod hB), ← hAB, ← hA', ← hB']
  exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hτT) A B hA hB

/-- Online-QCD mutual-independence corollary of Theorem 4.3 / B.3: mutual independence of
`(τ, T, ν)` under a probability measure `P` automatically discharges `τ ⟂ᵢ[preChangeCond P ν] T`
and `(preChangeCond P ν).map T = P.map T`. -/
theorem kmArlTruncationBias_bounds_of_mutualIndep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ)
    (hT : Measurable T) (hν : Measurable ν) (hpos : P {ω | ν ω = ⊤ ∧ τ ω ≤ T ω} ≠ 0)
    (hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω) (hint : Integrable τ (preChangeCond P ν))
    (hτT : τ ⟂ᵢ[P] T) (hτTν : (fun ω ↦ (τ ω, T ω)) ⟂ᵢ[P] ν)
    (hbdd : {t : ℝ | ProbabilityTheory.cdf (P.map T) t = 1}.Nonempty) :
    lbArlTruncationBias P τ T ν ≤ kmArlTruncationBias P τ ν (cdfUpperEdge (P.map T)) ∧
      kmArlTruncationBias P τ ν (cdfUpperEdge (P.map T)) ≤ 0 :=
  kmArlTruncationBias_bounds hτ hT hν hpos hτ_nn hint
    (indepFun_preChangeCond_of_indepFun hν (preChange_pos_of_inter hpos) hτT hτTν) hbdd

/-! ### Section 4 & Appendix B.4: Lemma B.5 and Theorem 4.4 / B.4 (KM-ADD Truncation Bias) -/

private lemma postChangeDelay_pos_of_inter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ}
    (hpos : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧
      detectionDelay τ ν ω ≤ delayHorizon T ν ω} ≠ 0) :
    P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ≠ 0 := by
  intro hzero
  refine hpos (measure_mono_null (t := {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω}) ?_ hzero)
  intro ω hω
  exact ⟨hω.1, hω.2.1⟩

private lemma postChangeDelayCond_le_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ)
    (hν : Measurable ν)
    (hpos : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧
      detectionDelay τ ν ω ≤ delayHorizon T ν ω} ≠ 0) :
    (postChangeDelayCond P τ ν) {ω | detectionDelay τ ν ω ≤ delayHorizon T ν ω} ≠ 0 := by
  rw [postChangeDelayCond_def, cond_apply (measurableSet_postChangeDelay hτ hν)]
  have hinter :
      {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ∩
          {ω | detectionDelay τ ν ω ≤ delayHorizon T ν ω} =
        {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧
          detectionDelay τ ν ω ≤ delayHorizon T ν ω} := by
    ext ω; simp [and_assoc]
  rw [hinter]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top P _)) hpos

/-- General upper-bound comparison for Lemma B.5: if `delayHorizon T ν ≤ b` almost everywhere
under `postChangeDelayCond P τ ν`, then `lbAddTarget P τ T ν ≤ 𝔼[Δτ | ν < ∞, 0 ≤ Δτ ≤ b]`. -/
theorem lbAddTarget_le_cond_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ)
    (hT : Measurable T) (hν : Measurable ν)
    (hpos : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧
      detectionDelay τ ν ω ≤ delayHorizon T ν ω} ≠ 0)
    (hindep : detectionDelay τ ν ⟂ᵢ[postChangeDelayCond P τ ν] delayHorizon T ν) {b : ℝ}
    (hb_le : ∀ᵐ ω ∂postChangeDelayCond P τ ν, delayHorizon T ν ω ≤ b) :
    lbAddTarget P τ T ν ≤
      ∫ ω, detectionDelay τ ν ω
        ∂P[| {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧ detectionDelay τ ν ω ≤ b}] := by
  have hP_post := postChangeDelay_pos_of_inter hpos
  have hprob : IsProbabilityMeasure (postChangeDelayCond P τ ν) := by
    rw [postChangeDelayCond_def]; exact cond_isProbabilityMeasure hP_post
  have hQ_pos : (postChangeDelayCond P τ ν)
      {ω | detectionDelay τ ν ω ≤ delayHorizon T ν ω} ≠ 0 :=
    postChangeDelayCond_le_pos hτ hν hpos
  have hΔ_nn : ∀ᵐ ω ∂postChangeDelayCond P τ ν, 0 ≤ detectionDelay τ ν ω :=
    ae_nonneg_detectionDelay_postChangeDelayCond P hτ hν
  have hineq := cond_integral_le_of_indepFun_ae_le (measurable_detectionDelay hτ hν)
    (measurable_delayHorizon hT hν) hindep hΔ_nn hb_le hQ_pos
  have hm₁ : MeasurableSet {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} :=
    measurableSet_postChangeDelay hτ hν
  have hm₂ : MeasurableSet {ω | detectionDelay τ ν ω ≤ b} :=
    measurableSet_le (measurable_detectionDelay hτ hν) measurable_const
  have hinter :
      {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ∩ {ω | detectionDelay τ ν ω ≤ b} =
        {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧ detectionDelay τ ν ω ≤ b} := by
    ext ω; simp [and_assoc]
  have hcond_eq :
      P[| {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧ detectionDelay τ ν ω ≤ b}] =
        (postChangeDelayCond P τ ν)[| {ω | detectionDelay τ ν ω ≤ b}] := by
    rw [postChangeDelayCond_def, cond_cond_eq_cond_inter hm₁ hm₂ P, hinter]
  rwa [lbAddTarget_eq_cond_postChangeDelayCond hτ hT hν, hcond_eq]

private lemma ae_le_cdfUpperEdge_postChange_self {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hT : Measurable T)
    (hν : Measurable ν) (hP_post : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ≠ 0)
    (hbdd : {t : ℝ | ProbabilityTheory.cdf
      ((postChangeDelayCond P τ ν).map (delayHorizon T ν)) t = 1}.Nonempty) :
    ∀ᵐ ω ∂postChangeDelayCond P τ ν,
      delayHorizon T ν ω ≤
        cdfUpperEdge ((postChangeDelayCond P τ ν).map (delayHorizon T ν)) := by
  have hprob : IsProbabilityMeasure (postChangeDelayCond P τ ν) := by
    rw [postChangeDelayCond_def]; exact cond_isProbabilityMeasure hP_post
  have hmap_prob : IsProbabilityMeasure ((postChangeDelayCond P τ ν).map (delayHorizon T ν)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_delayHorizon hT hν).aemeasurable).mpr hprob
  exact (ae_map_iff (measurable_delayHorizon hT hν).aemeasurable measurableSet_Iic).mp
    (ae_le_cdfUpperEdge hbdd)

/-- **Lemma B.5**:
`lbAddTarget P τ T ν ≤ 𝔼[Δτ | ν < ∞, 0 ≤ Δτ ≤ ΔT_max^*]` for
`ΔT_max^* = cdfUpperEdge ((postChangeDelayCond P τ ν).map (delayHorizon T ν))`. -/
theorem lbAddTarget_le_cond_cdfUpperEdge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ)
    (hT : Measurable T) (hν : Measurable ν)
    (hpos : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧
      detectionDelay τ ν ω ≤ delayHorizon T ν ω} ≠ 0)
    (hindep : detectionDelay τ ν ⟂ᵢ[postChangeDelayCond P τ ν] delayHorizon T ν)
    (hbdd : {t : ℝ | ProbabilityTheory.cdf
      ((postChangeDelayCond P τ ν).map (delayHorizon T ν)) t = 1}.Nonempty) :
    lbAddTarget P τ T ν ≤
      ∫ ω, detectionDelay τ ν ω
        ∂P[| {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧
          detectionDelay τ ν ω ≤
            cdfUpperEdge ((postChangeDelayCond P τ ν).map (delayHorizon T ν))}] :=
  lbAddTarget_le_cond_of_ae_le hτ hT hν hpos hindep
    (ae_le_cdfUpperEdge_postChange_self hT hν (postChangeDelay_pos_of_inter hpos) hbdd)

/-- Difference form of Lemma B.5 using
`cdfUpperEdge ((postChangeDelayCond P τ ν).map (delayHorizon T ν))`. -/
theorem add_cond_cdfUpperEdge_sub_lbAddTarget_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ)
    (hT : Measurable T) (hν : Measurable ν)
    (hpos : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧
      detectionDelay τ ν ω ≤ delayHorizon T ν ω} ≠ 0)
    (hindep : detectionDelay τ ν ⟂ᵢ[postChangeDelayCond P τ ν] delayHorizon T ν)
    (hbdd : {t : ℝ | ProbabilityTheory.cdf
      ((postChangeDelayCond P τ ν).map (delayHorizon T ν)) t = 1}.Nonempty) :
    0 ≤
      (∫ ω, detectionDelay τ ν ω
          ∂P[| {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧
            detectionDelay τ ν ω ≤
              cdfUpperEdge ((postChangeDelayCond P τ ν).map (delayHorizon T ν))}]) -
        lbAddTarget P τ T ν :=
  sub_nonneg.mpr (lbAddTarget_le_cond_cdfUpperEdge hτ hT hν hpos hindep hbdd)

/-- Global-law variant of Lemma B.5 using `cdfUpperEdge (P.map (delayHorizon T ν))`. -/
theorem lbAddTarget_le_cond_cdfUpperEdge_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ)
    (hT : Measurable T) (hν : Measurable ν)
    (hpos : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧
      detectionDelay τ ν ω ≤ delayHorizon T ν ω} ≠ 0)
    (hindep : detectionDelay τ ν ⟂ᵢ[postChangeDelayCond P τ ν] delayHorizon T ν)
    (hbdd : {t : ℝ | ProbabilityTheory.cdf (P.map (delayHorizon T ν)) t = 1}.Nonempty) :
    lbAddTarget P τ T ν ≤
      ∫ ω, detectionDelay τ ν ω
        ∂P[| {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧
          detectionDelay τ ν ω ≤ cdfUpperEdge (P.map (delayHorizon T ν))}] :=
  lbAddTarget_le_cond_of_ae_le hτ hT hν hpos hindep
    (ae_le_cdfUpperEdge_postChangeDelayCond hT hν hbdd)

/-- Nonpositivity of KM-ADD truncation bias $\mathcal{B}_{\mathrm{TR}}(\hat{M}_T^{\mathrm{(KM)}})
\le 0$ for every nonnegative horizon `0 ≤ b`. -/
theorem kmAddTruncationBias_nonpos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ}
    (hP : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ≠ 0) (hτ : Measurable τ)
    (hν : Measurable ν) (hint : Integrable (detectionDelay τ ν) (postChangeDelayCond P τ ν))
    {b : ℝ} (hb : 0 ≤ b) :
    kmAddTruncationBias P τ ν b ≤ 0 := by
  rw [kmAddTruncationBias_eq_neg_tail_integral hP hτ hν hint hb, neg_nonpos]
  refine setIntegral_nonneg measurableSet_Ioi fun t _ ↦ ?_
  rw [addSurvival_def]; exact survivalFun_nonneg _ t

private lemma nonneg_cdfUpperEdge_postChange_self {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ)
    (hT : Measurable T) (hν : Measurable ν)
    (hpos : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧
      detectionDelay τ ν ω ≤ delayHorizon T ν ω} ≠ 0)
    (hbdd : {t : ℝ | ProbabilityTheory.cdf
      ((postChangeDelayCond P τ ν).map (delayHorizon T ν)) t = 1}.Nonempty) :
    0 ≤ cdfUpperEdge ((postChangeDelayCond P τ ν).map (delayHorizon T ν)) :=
  nonneg_cutoff_of_ae_le (postChangeDelayCond_le_pos hτ hν hpos)
    (ae_nonneg_detectionDelay_postChangeDelayCond P hτ hν)
    (ae_le_cdfUpperEdge_postChange_self hT hν (postChangeDelay_pos_of_inter hpos) hbdd)

/-- First inequality of Theorem 4.4 / B.4 (`lbAddTruncationBias ≤ kmAddTruncationBias`) at
`ΔT_max^* = cdfUpperEdge ((postChangeDelayCond P τ ν).map (delayHorizon T ν))`. -/
theorem lbAddTruncationBias_le_kmAddTruncationBias {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ)
    (hT : Measurable T) (hν : Measurable ν)
    (hpos : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧
      detectionDelay τ ν ω ≤ delayHorizon T ν ω} ≠ 0)
    (hindep : detectionDelay τ ν ⟂ᵢ[postChangeDelayCond P τ ν] delayHorizon T ν)
    (hbdd : {t : ℝ | ProbabilityTheory.cdf
      ((postChangeDelayCond P τ ν).map (delayHorizon T ν)) t = 1}.Nonempty) :
    lbAddTruncationBias P τ T ν ≤
      kmAddTruncationBias P τ ν
        (cdfUpperEdge ((postChangeDelayCond P τ ν).map (delayHorizon T ν))) := by
  have hb_nn := nonneg_cdfUpperEdge_postChange_self hτ hT hν hpos hbdd
  have h1 := lbAddTarget_le_cond_cdfUpperEdge hτ hT hν hpos hindep hbdd
  have h2 := cond_le_kmAddTarget hτ hν (postChangeDelay_pos_of_inter hpos) hb_nn
  rw [lbAddTruncationBias_def, kmAddTruncationBias_def]
  exact sub_le_sub_right (h1.trans h2) _

/-- **Theorem 4.4 / B.4**:
for $b = \Delta T_{\max}^* = \mathrm{cdfUpperEdge}((P(\cdot \mid \nu < \infty,
\Delta\tau \ge 0)) \circ \Delta T^{-1})$,
$\mathcal{B}_{\mathrm{TR}}(\hat{M}_T^{\mathrm{(LB)}}) \le
\mathcal{B}_{\mathrm{TR}}(\hat{M}_T^{\mathrm{(KM)}}) \le 0$. -/
theorem kmAddTruncationBias_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ)
    (hT : Measurable T) (hν : Measurable ν)
    (hpos : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧
      detectionDelay τ ν ω ≤ delayHorizon T ν ω} ≠ 0)
    (hint : Integrable (detectionDelay τ ν) (postChangeDelayCond P τ ν))
    (hindep : detectionDelay τ ν ⟂ᵢ[postChangeDelayCond P τ ν] delayHorizon T ν)
    (hbdd : {t : ℝ | ProbabilityTheory.cdf
      ((postChangeDelayCond P τ ν).map (delayHorizon T ν)) t = 1}.Nonempty) :
    lbAddTruncationBias P τ T ν ≤
        kmAddTruncationBias P τ ν
          (cdfUpperEdge ((postChangeDelayCond P τ ν).map (delayHorizon T ν))) ∧
      kmAddTruncationBias P τ ν
        (cdfUpperEdge ((postChangeDelayCond P τ ν).map (delayHorizon T ν))) ≤ 0 :=
  ⟨lbAddTruncationBias_le_kmAddTruncationBias hτ hT hν hpos hindep hbdd,
    kmAddTruncationBias_nonpos (postChangeDelay_pos_of_inter hpos) hτ hν hint
      (nonneg_cdfUpperEdge_postChange_self hτ hT hν hpos hbdd)⟩

/-- Global-law variant of Theorem 4.4 / B.4 using `cdfUpperEdge (P.map (delayHorizon T ν))`. -/
theorem kmAddTruncationBias_bounds_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ)
    (hT : Measurable T) (hν : Measurable ν)
    (hpos : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧
      detectionDelay τ ν ω ≤ delayHorizon T ν ω} ≠ 0)
    (hint : Integrable (detectionDelay τ ν) (postChangeDelayCond P τ ν))
    (hindep : detectionDelay τ ν ⟂ᵢ[postChangeDelayCond P τ ν] delayHorizon T ν)
    (hbdd : {t : ℝ | ProbabilityTheory.cdf (P.map (delayHorizon T ν)) t = 1}.Nonempty) :
    lbAddTruncationBias P τ T ν ≤
        kmAddTruncationBias P τ ν (cdfUpperEdge (P.map (delayHorizon T ν))) ∧
      kmAddTruncationBias P τ ν (cdfUpperEdge (P.map (delayHorizon T ν))) ≤ 0 := by
  have hP_post := postChangeDelay_pos_of_inter hpos
  have hb_le := ae_le_cdfUpperEdge_postChangeDelayCond (τ := τ) hT hν hbdd
  have hb_nn : 0 ≤ cdfUpperEdge (P.map (delayHorizon T ν)) :=
    nonneg_cutoff_of_ae_le (postChangeDelayCond_le_pos hτ hν hpos)
      (ae_nonneg_detectionDelay_postChangeDelayCond P hτ hν) hb_le
  have h1 := lbAddTarget_le_cond_cdfUpperEdge_map hτ hT hν hpos hindep hbdd
  have h2 := cond_le_kmAddTarget hτ hν hP_post hb_nn
  refine ⟨?_, kmAddTruncationBias_nonpos hP_post hτ hν hint hb_nn⟩
  rw [lbAddTruncationBias_def, kmAddTruncationBias_def]
  exact sub_le_sub_right (h1.trans h2) _

/-! ### Intended-Domain Joint Non-Vacuity and Strict Separation -/

private lemma cdfUpperEdge_eq_of_support {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ}
    (hfull : μ (Set.Iic c) = 1) (hstrict : ∀ t < c, μ (Set.Iic t) < 1) :
    cdfUpperEdge μ = c := by
  have hc_cdf : ProbabilityTheory.cdf μ c = 1 := by
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def, hfull, ENNReal.toReal_one]
  rw [cdfUpperEdge_def]
  refine le_antisymm (csInf_le (bddBelow_setOf_cdf_eq_one μ) hc_cdf)
    (le_csInf ⟨c, hc_cdf⟩ fun t ht ↦ ?_)
  by_contra hlt
  have hlt_meas : ProbabilityTheory.cdf μ t < 1 := by
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def]
    have hlt1 := hstrict t (not_le.mp hlt)
    exact (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.one_ne_top).mpr hlt1
      |>.trans_eq ENNReal.toReal_one
  exact hlt_meas.ne ht

private lemma cdf_bdd_and_upperEdge_eq_of_compl_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c : ℝ} (hfull : μ (Set.Iic c) = 1) (hcompl : ∀ t < c, 0 < μ (Set.Iic t)ᶜ) :
    {t : ℝ | ProbabilityTheory.cdf μ t = 1}.Nonempty ∧ cdfUpperEdge μ = c := by
  have hstrict : ∀ t < c, μ (Set.Iic t) < 1 := by
    intro t ht
    by_contra hge
    have h1 : μ (Set.Iic t) = 1 := le_antisymm prob_le_one (not_lt.mp hge)
    have hzero : μ (Set.Iic t)ᶜ = 0 := by
      rw [measure_compl measurableSet_Iic (measure_ne_top μ _), measure_univ, h1, tsub_self]
    exact (hcompl t ht).ne' hzero
  have hc : ProbabilityTheory.cdf μ c = 1 := by
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def, hfull, ENNReal.toReal_one]
  exact ⟨⟨c, hc⟩, cdfUpperEdge_eq_of_support hfull hstrict⟩

private lemma measure_fin3_bool_eq_sum (μ : Measure (Fin 3 × Bool × Bool))
    (s : Set (Fin 3 × Bool × Bool)) [DecidablePred (· ∈ s)] :
    μ s = ∑ ω : Fin 3 × Bool × Bool, if ω ∈ s then μ {ω} else 0 := by
  have hunion : (⋃ ω ∈ Finset.univ.filter (· ∈ s), ({ω} : Set (Fin 3 × Bool × Bool))) = s := by
    ext ω; simp
  conv_lhs => rw [← hunion]
  rw [measure_biUnion_finset (fun ω _ η _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun _ _ ↦ measurableSet_singleton _), Finset.sum_filter]

private lemma ennreal_nat_mul_inv (a b : ℕ) [NeZero a] :
    (a : ℝ≥0∞) * ((a * b : ℕ) : ℝ≥0∞)⁻¹ = (b : ℝ≥0∞)⁻¹ := by
  rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr NeZero.out))
    (Or.inl (ENNReal.natCast_ne_top a)), ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr NeZero.out) (ENNReal.natCast_ne_top a), one_mul]

private lemma cond_fin3_bool_pt_half (P : Measure (Fin 3 × Bool × Bool))
    (hP_pt : ∀ ω, P {ω} = (12 : ℝ≥0∞)⁻¹) {S : Set (Fin 3 × Bool × Bool)}
    (hS_meas : P S = 2⁻¹) (hS : MeasurableSet S) [DecidablePred (· ∈ S)]
    (ω : Fin 3 × Bool × Bool) :
    (P[| S]) {ω} = if ω ∈ S then 6⁻¹ else 0 := by
  rw [cond_apply hS, hS_meas]
  by_cases hω : ω ∈ S
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hω), hP_pt ω,
      ite_eq_left_iff.mpr (fun h ↦ absurd hω h), inv_inv]
    simpa using ennreal_nat_mul_inv 2 6
  · rw [Set.inter_singleton_eq_empty.mpr hω, measure_empty, mul_zero,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hω)]

private lemma cond_real_fin3_bool_pt_quarter (P : Measure (Fin 3 × Bool × Bool))
    (hP_pt : ∀ ω, P {ω} = (12 : ℝ≥0∞)⁻¹) {S : Set (Fin 3 × Bool × Bool)}
    (hS_meas : P S = 4⁻¹) (hS : MeasurableSet S) [DecidablePred (· ∈ S)]
    (ω : Fin 3 × Bool × Bool) :
    (P[| S]).real {ω} = if ω ∈ S then 3⁻¹ else 0 := by
  rw [measureReal_def, cond_apply hS, hS_meas]
  by_cases hω : ω ∈ S
  · have h4 : (4 : ℝ≥0∞) * 12⁻¹ = 3⁻¹ := by simpa using ennreal_nat_mul_inv 4 3
    rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hω), hP_pt ω, inv_inv, h4,
      ite_eq_left_iff.mpr (fun h ↦ absurd hω h), ENNReal.toReal_inv]
    norm_num
  · rw [Set.inter_singleton_eq_empty.mpr hω, measure_empty, mul_zero,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hω), ENNReal.toReal_zero]

private lemma indepFun_fin3_bool_const_mass {Q : Measure (Fin 3 × Bool × Bool)} {b₀ : Bool}
    (hq : ∀ ω : Fin 3 × Bool × Bool, Q {ω} = if ω.2.2 = b₀ then (6⁻¹ : ℝ≥0∞) else 0)
    {X Y : Fin 3 × Bool × Bool → ℝ} (fX : Fin 3 → ℝ) (fY : Bool → ℝ)
    (hX : ∀ i b₁, X (i, b₁, b₀) = fX i) (hY : ∀ i b₁, Y (i, b₁, b₀) = fY b₁) :
    X ⟂ᵢ[Q] Y := by
  classical
  refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun A B _ _ ↦ ?_
  rw [measure_fin3_bool_eq_sum Q (X ⁻¹' A ∩ Y ⁻¹' B), measure_fin3_bool_eq_sum Q (X ⁻¹' A),
    measure_fin3_bool_eq_sum Q (Y ⁻¹' B)]
  have hstep : ∀ (C : Fin 3 × Bool × Bool → Prop) [DecidablePred C],
      (∑ ω : Fin 3 × Bool × Bool, if C ω then Q {ω} else 0) =
        ∑ i : Fin 3, ∑ b₁ : Bool, if C (i, b₁, b₀) then (6⁻¹ : ℝ≥0∞) else 0 := by
    intro C _
    cases b₀ <;> simp [hq, Fintype.sum_prod_type]
  have hif : ∀ (p q : Prop) [Decidable p] [Decidable q],
      (if p ∧ q then (6⁻¹ : ℝ≥0∞) else 0) =
        (if p then (1 : ℝ≥0∞) else 0) * (if q then 1 else 0) * 6⁻¹ := by
    intro p q _ _; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  have hif1 : ∀ (p : Prop) [Decidable p],
      (if p then (6⁻¹ : ℝ≥0∞) else 0) = (if p then (1 : ℝ≥0∞) else 0) * 6⁻¹ := by
    intro p _; by_cases hp : p <;> simp [hp]
  have h6 : (6⁻¹ : ℝ≥0∞) = (6⁻¹ + 6⁻¹) * (6⁻¹ + 6⁻¹ + 6⁻¹) := by
    have h3 : (6⁻¹ + 6⁻¹ : ℝ≥0∞) = 3⁻¹ := by
      rw [show (6⁻¹ + 6⁻¹ : ℝ≥0∞) = 2 * 6⁻¹ by ring]; simpa using ennreal_nat_mul_inv 2 3
    have h2 : (6⁻¹ + 6⁻¹ + 6⁻¹ : ℝ≥0∞) = 2⁻¹ := by
      rw [show (6⁻¹ + 6⁻¹ + 6⁻¹ : ℝ≥0∞) = 3 * 6⁻¹ by ring]; simpa using ennreal_nat_mul_inv 3 2
    rw [h2, h3, ← ENNReal.mul_inv (by norm_num) (by norm_num)]; norm_num
  have hsum_eq : ∀ x0 x1 x2 y0 y1 : ℝ≥0∞,
      x0 * y0 * 6⁻¹ + x0 * y1 * 6⁻¹ + (x1 * y0 * 6⁻¹ + x1 * y1 * 6⁻¹) +
          (x2 * y0 * 6⁻¹ + x2 * y1 * 6⁻¹) =
        (x0 * 6⁻¹ + x0 * 6⁻¹ + (x1 * 6⁻¹ + x1 * 6⁻¹) + (x2 * 6⁻¹ + x2 * 6⁻¹)) *
          (y0 * 6⁻¹ + y1 * 6⁻¹ + (y0 * 6⁻¹ + y1 * 6⁻¹) + (y0 * 6⁻¹ + y1 * 6⁻¹)) := by
    intro x0 x1 x2 y0 y1
    calc
      _ = (x0 + x1 + x2) * (y0 + y1) * 6⁻¹ := by ring
      _ = (x0 + x1 + x2) * (y0 + y1) * ((6⁻¹ + 6⁻¹) * (6⁻¹ + 6⁻¹ + 6⁻¹)) := by rw [← h6]
      _ = _ := by ring
  rw [hstep (fun ω ↦ ω ∈ X ⁻¹' A ∩ Y ⁻¹' B), hstep (fun ω ↦ ω ∈ X ⁻¹' A),
    hstep (fun ω ↦ ω ∈ Y ⁻¹' B)]
  simp only [Set.mem_inter_iff, Set.mem_preimage, hX, hY, Fin.sum_univ_three, Fintype.sum_bool]
  simp_rw [hif, hif1]
  exact hsum_eq _ _ _ _ _

/-- **Intended-Domain Joint Non-Vacuity and Strict Separation**: constructs an explicit
non-degenerate QCD probability model `(Ω, P, τ, T, ν)` with `τ ∈ {1, 2, 3}`, `T ∈ {1, 2}`, and
`ν ∈ {0, ∞}` jointly satisfying all hypotheses of Theorems 4.3 and 4.4 with strict inequalities
$\mathcal{B}_{\mathrm{TR}}(\hat{\mu}_T^{\mathrm{(LB)}}) <
\mathcal{B}_{\mathrm{TR}}(\hat{\mu}_T^{\mathrm{(KM)}}) < 0$ and
$\mathcal{B}_{\mathrm{TR}}(\hat{M}_T^{\mathrm{(LB)}}) <
\mathcal{B}_{\mathrm{TR}}(\hat{M}_T^{\mathrm{(KM)}}) < 0$. -/
theorem exists_strict_kmArl_and_kmAdd_truncationBias_bounds :
    ∃ (P : Measure (Fin 3 × Bool × Bool)) (_ : IsProbabilityMeasure P)
      (τ T : Fin 3 × Bool × Bool → ℝ) (ν : Fin 3 × Bool × Bool → WithTop ℝ),
      Measurable τ ∧ Measurable T ∧ Measurable ν ∧
      P {ω | ν ω = ⊤ ∧ τ ω ≤ T ω} ≠ 0 ∧
      P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧
        detectionDelay τ ν ω ≤ delayHorizon T ν ω} ≠ 0 ∧
      (∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω) ∧
      Integrable τ (preChangeCond P ν) ∧
      Integrable (detectionDelay τ ν) (postChangeDelayCond P τ ν) ∧
      τ ⟂ᵢ[preChangeCond P ν] T ∧
      detectionDelay τ ν ⟂ᵢ[postChangeDelayCond P τ ν] delayHorizon T ν ∧
      {t : ℝ | ProbabilityTheory.cdf (P.map T) t = 1}.Nonempty ∧
      {t : ℝ | ProbabilityTheory.cdf
        ((postChangeDelayCond P τ ν).map (delayHorizon T ν)) t = 1}.Nonempty ∧
      lbArlTruncationBias P τ T ν <
        kmArlTruncationBias P τ ν (cdfUpperEdge (P.map T)) ∧
      kmArlTruncationBias P τ ν (cdfUpperEdge (P.map T)) < 0 ∧
      lbAddTruncationBias P τ T ν <
        kmAddTruncationBias P τ ν
          (cdfUpperEdge ((postChangeDelayCond P τ ν).map (delayHorizon T ν))) ∧
      kmAddTruncationBias P τ ν
        (cdfUpperEdge ((postChangeDelayCond P τ ν).map (delayHorizon T ν))) < 0 := by
  classical
  let μ₃ : Measure (Fin 3) :=
    (3 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2)
  have hμ₃_prob : IsProbabilityMeasure μ₃ := ⟨by
    simp only [μ₃, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [show (1 + 1 + 1 : ℝ≥0∞) = 3 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let μB : Measure Bool :=
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true
  have hμB_prob : IsProbabilityMeasure μB := ⟨by
    simp only [μB, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  let P : Measure (Fin 3 × Bool × Bool) := μ₃.prod (μB.prod μB)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let fτ : Fin 3 → ℝ := fun i ↦ (i : ℝ) + 1
  let fT : Bool → ℝ := fun b ↦ if b then 2 else 1
  let fν : Bool → WithTop ℝ := fun b ↦ if b then ⊤ else ((0 : ℝ) : WithTop ℝ)
  let τ : Fin 3 × Bool × Bool → ℝ := fun ω ↦ fτ ω.1
  let T : Fin 3 × Bool × Bool → ℝ := fun ω ↦ fT ω.2.1
  let ν : Fin 3 × Bool × Bool → WithTop ℝ := fun ω ↦ fν ω.2.2
  have hμ₃_pt : ∀ i : Fin 3, μ₃ {i} = 3⁻¹ := fun i ↦ by
    fin_cases i <;> simp [μ₃, Measure.dirac_apply' _ (measurableSet_singleton _)]
  have hμB_pt : ∀ b : Bool, μB {b} = 2⁻¹ := fun b ↦ by
    cases b <;> simp [μB, Measure.dirac_apply' _ (measurableSet_singleton _)]
  have hP_pt : ∀ ω : Fin 3 × Bool × Bool, P {ω} = (12 : ℝ≥0∞)⁻¹ := by
    rintro ⟨i, b1, b2⟩
    rw [show ({(i, b1, b2)} : Set (Fin 3 × Bool × Bool)) =
        ({i} : Set (Fin 3)) ×ˢ (({b1} : Set Bool) ×ˢ ({b2} : Set Bool)) from by
      ext ⟨x, y, z⟩; simp [Prod.ext_iff], Measure.prod_prod, Measure.prod_prod, hμ₃_pt i,
      hμB_pt b1, hμB_pt b2, ← ENNReal.mul_inv (by norm_num) (by norm_num),
      ← ENNReal.mul_inv (by norm_num) (by norm_num)]
    norm_num
  have hν_false : ∀ i b1, ν (i, b1, false) = ((0 : ℝ) : WithTop ℝ) := fun _ _ ↦ rfl
  have hΔ_false : ∀ i b1, detectionDelay τ ν (i, b1, false) = fτ i := fun i b1 ↦ by
    simp [detectionDelay_of_eq_coe (hν_false i b1), τ]
  have hΔT_false : ∀ i b1, delayHorizon T ν (i, b1, false) = fT b1 := fun i b1 ↦ by
    simp [delayHorizon_of_eq_coe (hν_false i b1), T]
  have hhalf_eq : (3 : ℝ≥0∞) * (2 * 12⁻¹) = 2⁻¹ := by
    rw [show (2 : ℝ≥0∞) * 12⁻¹ = 6⁻¹ from by simpa using ennreal_nat_mul_inv 2 6]
    simpa using ennreal_nat_mul_inv 3 2
  have hP_pre_set : {ω : Fin 3 × Bool × Bool | ν ω = ⊤} = {ω | ω.2.2 = true} := by
    ext ⟨i, b1, b2⟩; cases b2 <;> simp [ν, fν]
  have hP_pre_meas : P {ω | ν ω = ⊤} = 2⁻¹ := by
    rw [hP_pre_set, measure_fin3_bool_eq_sum]
    trans (3 * (2 * (12 : ℝ≥0∞)⁻¹))
    · simp [hP_pt, Fintype.sum_prod_type]
    · exact hhalf_eq
  have hP_pre_ne : P {ω | ν ω = ⊤} ≠ 0 := by rw [hP_pre_meas]; simp
  have hprob_pre : IsProbabilityMeasure (preChangeCond P ν) := by
    rw [preChangeCond_def]; exact cond_isProbabilityMeasure hP_pre_ne
  have hpre_pt : ∀ ω : Fin 3 × Bool × Bool,
      (preChangeCond P ν) {ω} = if ω.2.2 = true then 6⁻¹ else 0 := fun ω ↦ by
    rw [preChangeCond_def, cond_fin3_bool_pt_half P hP_pt hP_pre_meas MeasurableSet.of_discrete]
    simp only [hP_pre_set, Set.mem_ofPred_eq]
  have hP_post_set :
      {ω : Fin 3 × Bool × Bool | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} =
        {ω | ω.2.2 = false} := by
    ext ⟨i, b1, b2⟩
    cases b2
    · simp only [Set.mem_ofPred_eq, iff_true]
      refine ⟨by simp [ν, fν], ?_⟩
      rw [hΔ_false]; fin_cases i <;> norm_num [fτ]
    · simp [ν, fν]
  have hP_post_meas : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} = 2⁻¹ := by
    rw [hP_post_set, measure_fin3_bool_eq_sum]
    trans (3 * (2 * (12 : ℝ≥0∞)⁻¹))
    · simp [hP_pt, Fintype.sum_prod_type]
    · exact hhalf_eq
  have hP_post_ne : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ≠ 0 := by
    rw [hP_post_meas]; simp
  have hprob_post : IsProbabilityMeasure (postChangeDelayCond P τ ν) := by
    rw [postChangeDelayCond_def]; exact cond_isProbabilityMeasure hP_post_ne
  have hpost_pt : ∀ ω : Fin 3 × Bool × Bool,
      (postChangeDelayCond P τ ν) {ω} = if ω.2.2 = false then 6⁻¹ else 0 := fun ω ↦ by
    rw [postChangeDelayCond_def,
      cond_fin3_bool_pt_half P hP_pt hP_post_meas MeasurableSet.of_discrete]
    simp only [hP_post_set, Set.mem_ofPred_eq]
  have hpos_arl : P {ω | ν ω = ⊤ ∧ τ ω ≤ T ω} ≠ 0 := fun hzero ↦ by
    have hmem : (0, false, true) ∈ {ω : Fin 3 × Bool × Bool | ν ω = ⊤ ∧ τ ω ≤ T ω} := by
      simp [ν, fν, τ, fτ, T, fT]
    have h0 := measure_mono_null (Set.singleton_subset_iff.mpr hmem) hzero
    rw [hP_pt] at h0; simp at h0
  have hpos_add : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧
      detectionDelay τ ν ω ≤ delayHorizon T ν ω} ≠ 0 := fun hzero ↦ by
    have hmem : (0, false, false) ∈ {ω : Fin 3 × Bool × Bool | ν ω < ⊤ ∧
        0 ≤ detectionDelay τ ν ω ∧ detectionDelay τ ν ω ≤ delayHorizon T ν ω} := by
      rw [Set.mem_ofPred_eq, hν_false, hΔ_false, hΔT_false]; simp [fτ, fT]
    have h0 := measure_mono_null (Set.singleton_subset_iff.mpr hmem) hzero
    rw [hP_pt] at h0; simp at h0
  have hindep_arl : τ ⟂ᵢ[preChangeCond P ν] T :=
    indepFun_fin3_bool_const_mass hpre_pt fτ fT (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hindep_add : detectionDelay τ ν ⟂ᵢ[postChangeDelayCond P τ ν] delayHorizon T ν :=
    indepFun_fin3_bool_const_mass hpost_pt fτ fT hΔ_false hΔT_false
  have hmap_T_prob : IsProbabilityMeasure (P.map T) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite T).aemeasurable).mpr hP_prob
  have hmap_ΔT_prob : IsProbabilityMeasure ((postChangeDelayCond P τ ν).map (delayHorizon T ν)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr hprob_post
  have ⟨hbdd_arl, hT_edge⟩ :
      {t : ℝ | ProbabilityTheory.cdf (P.map T) t = 1}.Nonempty ∧
        cdfUpperEdge (P.map T) = 2 := by
    refine cdf_bdd_and_upperEdge_eq_of_compl_pos (μ := P.map T) (c := 2) ?_ ?_
    · rw [Measure.map_apply (measurable_of_finite T) measurableSet_Iic,
        show T ⁻¹' Set.Iic 2 = Set.univ from by ext ⟨_, b1, _⟩; cases b1 <;> simp [T, fT],
        measure_univ]
    · intro t ht
      rw [Measure.map_apply (measurable_of_finite T) measurableSet_Iic.compl]
      have hmem : (0, true, false) ∈ T ⁻¹' (Set.Iic t)ᶜ := by simp [T, fT, ht]
      exact lt_of_lt_of_le (by rw [hP_pt]; norm_num)
        (measure_mono (Set.singleton_subset_iff.mpr hmem))
  have ⟨hbdd_add, hΔT_edge⟩ :
      {t : ℝ | ProbabilityTheory.cdf
        ((postChangeDelayCond P τ ν).map (delayHorizon T ν)) t = 1}.Nonempty ∧
        cdfUpperEdge ((postChangeDelayCond P τ ν).map (delayHorizon T ν)) = 2 := by
    refine cdf_bdd_and_upperEdge_eq_of_compl_pos
      (μ := (postChangeDelayCond P τ ν).map (delayHorizon T ν)) (c := 2) ?_ ?_
    · rw [Measure.map_apply (measurable_of_finite _) measurableSet_Iic, postChangeDelayCond_def,
        cond_apply MeasurableSet.of_discrete, hP_post_meas]
      have hinter :
          {ω : Fin 3 × Bool × Bool | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ∩
              delayHorizon T ν ⁻¹' Set.Iic 2 =
            {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} := by
        rw [Set.inter_eq_left]
        intro ⟨i, b1, b2⟩ hmem
        have hb : b2 = false := (Set.ext_iff.mp hP_post_set (i, b1, b2)).mp hmem
        subst hb; rw [Set.mem_preimage, Set.mem_Iic, hΔT_false]; cases b1 <;> norm_num [fT]
      rw [hinter, hP_post_meas, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
    · intro t ht
      rw [Measure.map_apply (measurable_of_finite _) measurableSet_Iic.compl]
      have hmem : (0, true, false) ∈ delayHorizon T ν ⁻¹' (Set.Iic t)ᶜ := by
        simp [hΔT_false, fT, ht]
      exact lt_of_lt_of_le (by rw [hpost_pt]; norm_num)
        (measure_mono (Set.singleton_subset_iff.mpr hmem))
  have harl_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω :=
    ae_of_all _ fun ⟨i, _, _⟩ ↦ by fin_cases i <;> norm_num [τ, fτ]
  have hadd_nn : ∀ᵐ ω ∂postChangeDelayCond P τ ν, 0 ≤ detectionDelay τ ν ω :=
    ae_nonneg_detectionDelay_postChangeDelayCond P (measurable_of_finite τ) (measurable_of_finite ν)
  have hS_arl_set :
      {ω : Fin 3 × Bool × Bool | ν ω = ⊤ ∧ τ ω ≤ T ω} =
        {(0, false, true), (0, true, true), (1, true, true)} := by
    ext ⟨i, b1, b2⟩
    fin_cases i <;> cases b1 <;> cases b2 <;> simp [ν, fν, τ, fτ, T, fT]; norm_num
  have hS_arl_meas : P {ω | ν ω = ⊤ ∧ τ ω ≤ T ω} = 4⁻¹ := by
    rw [hS_arl_set, measure_fin3_bool_eq_sum]
    trans ((12⁻¹ + 12⁻¹ + 12⁻¹ : ℝ≥0∞))
    · simp [hP_pt, Fintype.sum_prod_type, Fin.sum_univ_three]
    · rw [show (12⁻¹ + 12⁻¹ + 12⁻¹ : ℝ≥0∞) = 3 * 12⁻¹ by ring]
      simpa using ennreal_nat_mul_inv 3 4
  have hS_add_set :
      {ω : Fin 3 × Bool × Bool | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧
          detectionDelay τ ν ω ≤ delayHorizon T ν ω} =
        {(0, false, false), (0, true, false), (1, true, false)} := by
    ext ⟨i, b1, b2⟩
    cases b2
    · rw [Set.mem_ofPred_eq, hν_false, hΔ_false, hΔT_false]
      fin_cases i <;> cases b1 <;> simp [fτ, fT]; norm_num
    · simp [ν, fν]
  have hS_add_meas :
      P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω ∧
          detectionDelay τ ν ω ≤ delayHorizon T ν ω} = 4⁻¹ := by
    rw [hS_add_set, measure_fin3_bool_eq_sum]
    trans ((12⁻¹ + 12⁻¹ + 12⁻¹ : ℝ≥0∞))
    · simp [hP_pt, Fintype.sum_prod_type, Fin.sum_univ_three]
    · rw [show (12⁻¹ + 12⁻¹ + 12⁻¹ : ℝ≥0∞) = 3 * 12⁻¹ by ring]
      simpa using ennreal_nat_mul_inv 3 4
  have hpre_real : ∀ ω : Fin 3 × Bool × Bool,
      (preChangeCond P ν).real {ω} = if ω.2.2 = true then 6⁻¹ else 0 := fun ω ↦ by
    rw [measureReal_def, hpre_pt ω]; cases ω.2.2 <;> simp
  have hpost_real : ∀ ω : Fin 3 × Bool × Bool,
      (postChangeDelayCond P τ ν).real {ω} = if ω.2.2 = false then 6⁻¹ else 0 := fun ω ↦ by
    rw [measureReal_def, hpost_pt ω]; cases ω.2.2 <;> simp
  have harl_true_val : arlTrue P τ ν = 2 := by
    rw [arlTrue_def, integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul, hpre_real, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool,
      τ, fτ]; norm_num
  have hlb_arl_val : lbArlTarget P τ T ν = 4 / 3 := by
    rw [lbArlTarget_def, integral_fintype Integrable.of_finite]
    have hreal : ∀ ω : Fin 3 × Bool × Bool,
        (P[| {ω' | ν ω' = ⊤ ∧ τ ω' ≤ T ω'}]).real {ω} =
          if ω ∈ ({(0, false, true), (0, true, true), (1, true, true)} :
              Set (Fin 3 × Bool × Bool)) then 3⁻¹ else 0 := fun ω ↦ by
      rw [cond_real_fin3_bool_pt_quarter P hP_pt hS_arl_meas MeasurableSet.of_discrete]
      simp only [hS_arl_set]
    simp only [smul_eq_mul, hreal, Set.mem_insert_iff, Set.mem_singleton_iff,
      Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, Prod.mk.injEq, Fin.isValue,
      Fin.reduceEq, Bool.false_eq_true, Bool.true_eq_false, τ, fτ]; norm_num
  have hkm_arl_val : kmArlTarget P τ ν 2 = 5 / 3 := by
    have hmap_prob : IsProbabilityMeasure ((preChangeCond P ν).map τ) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_of_finite τ).aemeasurable).mpr hprob_pre
    have h0 : ((preChangeCond P ν).map τ) (Set.Iio 0) = 0 := by
      rw [Measure.map_apply (measurable_of_finite τ) measurableSet_Iio,
        show τ ⁻¹' Set.Iio 0 = {ω | ¬ 0 ≤ τ ω} from by ext ω; simp [not_le]]
      exact ae_iff.mp harl_nn
    rw [kmArlTarget_def, ProbabilityTheory.rmst_eq_integral_min h0 (by norm_num),
      integral_map (measurable_of_finite τ).aemeasurable (by fun_prop),
      integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul, hpre_real, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool,
      τ, fτ]; norm_num
  have hadd_true_val : addTrue P τ ν = 2 := by
    rw [addTrue_def, integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul, hpost_real, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fintype.sum_bool, hΔ_false, fτ]; norm_num
  have hlb_add_val : lbAddTarget P τ T ν = 4 / 3 := by
    rw [lbAddTarget_def, integral_fintype Integrable.of_finite]
    have hreal : ∀ ω : Fin 3 × Bool × Bool,
        (P[| {ω' | ν ω' < ⊤ ∧ 0 ≤ detectionDelay τ ν ω' ∧
            detectionDelay τ ν ω' ≤ delayHorizon T ν ω'}]).real {ω} =
          if ω ∈ ({(0, false, false), (0, true, false), (1, true, false)} :
              Set (Fin 3 × Bool × Bool)) then 3⁻¹ else 0 := fun ω ↦ by
      rw [cond_real_fin3_bool_pt_quarter P hP_pt hS_add_meas MeasurableSet.of_discrete]
      simp only [hS_add_set]
    simp only [smul_eq_mul, hreal, Set.mem_insert_iff, Set.mem_singleton_iff,
      Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, Prod.mk.injEq, Fin.isValue,
      Fin.reduceEq, Bool.false_eq_true, Bool.true_eq_false, hΔ_false, fτ]; norm_num
  have hkm_add_val : kmAddTarget P τ ν 2 = 5 / 3 := by
    have hmap_prob : IsProbabilityMeasure ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr hprob_post
    have h0 : ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) (Set.Iio 0) = 0 := by
      rw [Measure.map_apply (measurable_of_finite _) measurableSet_Iio,
        show detectionDelay τ ν ⁻¹' Set.Iio 0 = {ω | ¬ 0 ≤ detectionDelay τ ν ω} from by
          ext ω; simp [not_le]]
      exact ae_iff.mp hadd_nn
    rw [kmAddTarget_def, ProbabilityTheory.rmst_eq_integral_min h0 (by norm_num),
      integral_map (measurable_of_finite _).aemeasurable (by fun_prop),
      integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul, hpost_real, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fintype.sum_bool, hΔ_false, fτ]; norm_num
  refine ⟨P, hP_prob, τ, T, ν, measurable_of_finite τ, measurable_of_finite T,
    measurable_of_finite ν, hpos_arl, hpos_add, harl_nn, Integrable.of_finite,
    Integrable.of_finite, hindep_arl, hindep_add, hbdd_arl, hbdd_add, ?_, ?_, ?_, ?_⟩
  · rw [lbArlTruncationBias_def, kmArlTruncationBias_def, hT_edge, hlb_arl_val, hkm_arl_val,
      harl_true_val]; norm_num
  · rw [kmArlTruncationBias_def, hT_edge, hkm_arl_val, harl_true_val]; norm_num
  · rw [lbAddTruncationBias_def, kmAddTruncationBias_def, hΔT_edge, hlb_add_val, hkm_add_val,
      hadd_true_val]; norm_num
  · rw [kmAddTruncationBias_def, hΔT_edge, hkm_add_val, hadd_true_val]; norm_num

end Papers.arxiv_2605_18798
