module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roberto Vila and Frederico Almeida,
"Characterizations of independence between order statistics and rank indicators",
arXiv:2608.05428 (v1), https://arxiv.org/abs/2608.05428. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_05428.RightCensoring
public import Papers.arxiv_2608_05428.LeftCensoring

/-!
# Kolmogorov and Normalized Wasserstein Departure Measures for Censoring

Formalization of Subsection 3.3 (`\label{perfMeasures}`, lines 1068–1153) and Subsection 4.3
(lines 1722–1822) of `main.tex` (`arXiv:2608.05428`) under
standard Lean axioms. For both multiple right-censoring and multiple left-censoring, the departure
of the reweighted law $\mathbb{P}^*$ from the independent censored-time survival law is measured by
the Kolmogorov distance $K_d \in [0, 1]$ and the normalized $1$-Wasserstein distance
$W_d^* \in [0, 2]$. Under mutual independence and integrability, vanishing of either measure is
equivalent to independence between the observed censored lifetime $Z$ and the uncensored indicator
$\delta$.

## Main declarations

- `Papers.arxiv_2608_05428.rightKolmogorovDeparture`,
  `Papers.arxiv_2608_05428.rightNormalizedWassersteinDeparture`: Kolmogorov and normalized
  $1$-Wasserstein departure measures for multiple right-censoring, with range bounds
  (`rightKolmogorovDeparture_nonneg`, `rightKolmogorovDeparture_le_one`,
  `rightNormalizedWassersteinDeparture_nonneg`, `rightNormalizedWassersteinDeparture_le_two`),
  denominator ratio-of-expectations bridge (`integral_id_rightReweightedMeasure_eq_div`,
  `rightNormalizedWassersteinDeparture_denom_eq`), independence equivalences
  (`rightKolmogorovDeparture_eq_zero_iff`, `rightKolmogorovDeparture_eq_zero_iff_indepFun`,
  `rightKolmogorovDeparture_eq_zero_imp_rightNormalizedWassersteinDeparture_eq_zero`,
  `rightNormalizedWassersteinDeparture_eq_zero_iff_indepFun`), and the sharp range witness
  `erratum_sec33_rightNormalizedWassersteinDeparture_gt_one`.
- `Papers.arxiv_2608_05428.leftKolmogorovDeparture`,
  `Papers.arxiv_2608_05428.leftNormalizedWassersteinDeparture`: Kolmogorov and normalized
  $1$-Wasserstein departure measures for multiple left-censoring, with range bounds
  (`leftKolmogorovDeparture_nonneg`, `leftKolmogorovDeparture_le_one`,
  `leftNormalizedWassersteinDeparture_nonneg`, `leftNormalizedWassersteinDeparture_le_two`),
  denominator ratio-of-expectations bridge (`integral_id_leftReweightedMeasure_eq_div`,
  `leftNormalizedWassersteinDeparture_denom_eq`), independence equivalences
  (`leftKolmogorovDeparture_eq_zero_iff`, `leftKolmogorovDeparture_eq_zero_iff_indepFun`,
  `leftKolmogorovDeparture_eq_zero_imp_leftNormalizedWassersteinDeparture_eq_zero`,
  `leftNormalizedWassersteinDeparture_eq_zero_iff_indepFun`), and the sharp range witness
  `erratum_sec43_leftNormalizedWassersteinDeparture_gt_one`.

## Source correspondence

- Subsection 3.3 (`\label{perfMeasures}`, `main.tex`, lines 1068–1153):
  `rightKolmogorovDeparture`, `rightNormalizedWassersteinDeparture`,
  `integral_id_rightReweightedMeasure_eq_div`, `rightNormalizedWassersteinDeparture_denom_eq`,
  `rightNormalizedWassersteinDeparture_eq_div`, `rightKolmogorovDeparture_nonneg`,
  `rightKolmogorovDeparture_le_one`, `rightNormalizedWassersteinDeparture_nonneg`,
  `rightNormalizedWassersteinDeparture_le_two`, `rightKolmogorovDeparture_eq_zero_iff`,
  `rightKolmogorovDeparture_eq_zero_iff_indepFun`,
  `rightKolmogorovDeparture_eq_zero_imp_rightNormalizedWassersteinDeparture_eq_zero`,
  `rightNormalizedWassersteinDeparture_eq_zero_iff_indepFun`.
- Subsection 4.3 (`main.tex`, lines 1722–1822):
  `leftKolmogorovDeparture`, `leftNormalizedWassersteinDeparture`,
  `integral_id_leftReweightedMeasure_eq_div`, `leftNormalizedWassersteinDeparture_denom_eq`,
  `leftNormalizedWassersteinDeparture_eq_div`, `leftKolmogorovDeparture_nonneg`,
  `leftKolmogorovDeparture_le_one`, `leftNormalizedWassersteinDeparture_nonneg`,
  `leftNormalizedWassersteinDeparture_le_two`, `leftKolmogorovDeparture_eq_zero_iff`,
  `leftKolmogorovDeparture_eq_zero_iff_indepFun`,
  `leftKolmogorovDeparture_eq_zero_imp_leftNormalizedWassersteinDeparture_eq_zero`,
  `leftNormalizedWassersteinDeparture_eq_zero_iff_indepFun`.

## Formalization Notes

- **Subsections 3.3 and 4.3 (`main.tex`, lines 1144 and 1813)**: Both subsections assert
  $0 \le K_d, W_d^* \le 1$. While $0 \le K_d \le 1$ holds unconditionally, the triangle inequality
  $|S^*(z) - S_Z(z)| \le S^*(z) + S_Z(z)$ yields the sharp universal upper bound $0 \le W_d^* \le 2$
  (`rightNormalizedWassersteinDeparture_le_two`, `leftNormalizedWassersteinDeparture_le_two`), and
  $W_d^*$ can strictly exceed $1$ even under independent nonnegative discrete laws:
  - Right-censoring (`erratum_sec33_rightNormalizedWassersteinDeparture_gt_one`): for $n = 1$,
    $Y \sim \frac{1}{2}\delta_1 + \frac{1}{2}\delta_{10}$, and
    $C_1 \sim \frac{9}{10}\delta_0 + \frac{1}{10}\delta_5$, $W_d^* = 11 / 10 > 1$.
  - Left-censoring (`erratum_sec43_leftNormalizedWassersteinDeparture_gt_one`): for $n = 1$,
    $Y \sim \frac{9}{10}\delta_1 + \frac{1}{10}\delta_{10}$, and
    $C_1 \sim \frac{9}{10}\delta_2 + \frac{1}{10}\delta_{100}$, $W_d^* = 387 / 313 > 1$.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_05428

section AnalyticHelpers

private lemma abs_sub_le_one_of_mem_Icc {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : |a - b| ≤ 1 :=
  abs_le.mpr ⟨by linarith, by linarith⟩

private lemma continuousWithinAt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {t : Set ℝ} {x : ℝ} (hf : ∀ i ∈ s, ContinuousWithinAt (f i) t x) :
    ContinuousWithinAt (fun z ↦ ∏ i ∈ s, f i z) t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousWithinAt_const
  | insert a s ha ih =>
    have hmul := (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hmul.congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ Finset.prod_insert (f := fun i ↦ f i z) ha)
      (Finset.prod_insert (f := fun i ↦ f i x) ha)

private lemma eq_on_Ici_zero_of_ae_eq_Ioi_zero {f g : ℝ → ℝ}
    (hf : ∀ z ≥ 0, ContinuousWithinAt f (Set.Ici z) z)
    (hg : ∀ z ≥ 0, ContinuousWithinAt g (Set.Ici z) z)
    (hae : f =ᵐ[volume.restrict (Set.Ioi 0)] g) : ∀ z ≥ 0, f z = g z := by
  intro z hz
  by_contra hne
  have hdiff_pos : 0 < |f z - g z| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hcont : ContinuousWithinAt (fun t ↦ |f t - g t|) (Set.Ici z) z :=
    ((hf z hz).sub (hg z hz)).abs
  obtain ⟨δ, hδ, hIcc⟩ :=
    mem_nhdsGE_iff_exists_Icc_subset.mp (hcont (Ioi_mem_nhds hdiff_pos))
  have hsub : Set.Ioo z δ ⊆ Set.Ioi 0 ∩ {t | f t ≠ g t} := fun t ht ↦
    ⟨lt_of_le_of_lt hz ht.1, sub_ne_zero.mp (abs_pos.mp (hIcc ⟨ht.1.le, ht.2.le⟩))⟩
  have hnull : (volume.restrict (Set.Ioi 0)) {t | f t ≠ g t} = 0 := ae_iff.mp hae
  rw [Measure.restrict_apply' measurableSet_Ioi, Set.inter_comm] at hnull
  have hvol0 : volume (Set.Ioo z δ) = 0 := measure_mono_null hsub hnull
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0
  linarith

private lemma setIntegral_Ioi_eq_Ioc_of_eq_zero {g : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hint : IntegrableOn g (Set.Ioc 0 c)) (hzero : ∀ z > c, g z = 0) :
    IntegrableOn g (Set.Ioi 0) ∧ ∫ z in Set.Ioi 0, g z = ∫ z in Set.Ioc 0 c, g z := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 c ∪ Set.Ioi c := (Set.Ioc_union_Ioi_eq_Ioi hc).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) c) (Set.Ioi c) := Set.Ioc_disjoint_Ioi_same
  have hint_gt : IntegrableOn g (Set.Ioi c) :=
    (integrableOn_zero (μ := volume) (s := Set.Ioi c)).congr_fun
      (fun z hz ↦ (hzero z hz).symm) measurableSet_Ioi
  refine ⟨by rw [hunion]; exact hint.union hint_gt, ?_⟩
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint hint_gt,
    setIntegral_eq_zero_of_forall_eq_zero (t := Set.Ioi c) fun z hz ↦ hzero z hz, add_zero]

private lemma setIntegral_Ioc_const_of_Ioo {g : ℝ → ℝ} {u v k : ℝ} (huv : u ≤ v)
    (hconst : ∀ z ∈ Set.Ioo u v, g z = k) :
    IntegrableOn g (Set.Ioc u v) ∧ ∫ z in Set.Ioc u v, g z = (v - u) * k := by
  have hae : g =ᵐ[volume.restrict (Set.Ioc u v)] fun _ ↦ k := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hconst)
  refine ⟨(integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun_ae hae.symm, ?_⟩
  rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le huv]

private lemma setIntegral_Ioc_split {g : ℝ → ℝ} {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w)
    (h1 : IntegrableOn g (Set.Ioc u v)) (h2 : IntegrableOn g (Set.Ioc v w)) :
    IntegrableOn g (Set.Ioc u w) ∧
      ∫ z in Set.Ioc u w, g z = (∫ z in Set.Ioc u v, g z) + (∫ z in Set.Ioc v w, g z) := by
  have hunion : Set.Ioc u w = Set.Ioc u v ∪ Set.Ioc v w := (Set.Ioc_union_Ioc_eq_Ioc huv hvw).symm
  refine ⟨by rw [hunion]; exact h1.union h2, ?_⟩
  rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h1 h2]

private lemma setIntegral_Ioi_piecewise2 {g : ℝ → ℝ} (a b : ℝ) {k₁ k₂ : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (h1 : ∀ z ∈ Set.Ioo 0 a, g z = k₁) (h2 : ∀ z ∈ Set.Ioo a b, g z = k₂)
    (h3 : ∀ z > b, g z = 0) :
    ∫ z in Set.Ioi 0, g z = (a - 0) * k₁ + (b - a) * k₂ := by
  obtain ⟨hi1, hv1⟩ := setIntegral_Ioc_const_of_Ioo ha h1
  obtain ⟨hi2, hv2⟩ := setIntegral_Ioc_const_of_Ioo hab h2
  obtain ⟨hi12, hv12⟩ := setIntegral_Ioc_split ha hab hi1 hi2
  rw [(setIntegral_Ioi_eq_Ioc_of_eq_zero (ha.trans hab) hi12 h3).2, hv12, hv1, hv2]

private lemma setIntegral_Ioi_piecewise3 {g : ℝ → ℝ} (a b c : ℝ) {k₁ k₂ k₃ : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : ∀ z ∈ Set.Ioo 0 a, g z = k₁) (h2 : ∀ z ∈ Set.Ioo a b, g z = k₂)
    (h3 : ∀ z ∈ Set.Ioo b c, g z = k₃) (h4 : ∀ z > c, g z = 0) :
    ∫ z in Set.Ioi 0, g z = (a - 0) * k₁ + (b - a) * k₂ + (c - b) * k₃ := by
  obtain ⟨hi1, hv1⟩ := setIntegral_Ioc_const_of_Ioo ha h1
  obtain ⟨hi2, hv2⟩ := setIntegral_Ioc_const_of_Ioo hab h2
  obtain ⟨hi3, hv3⟩ := setIntegral_Ioc_const_of_Ioo hbc h3
  obtain ⟨hi12, hv12⟩ := setIntegral_Ioc_split ha hab hi1 hi2
  obtain ⟨hi123, hv123⟩ := setIntegral_Ioc_split (ha.trans hab) hbc hi12 hi3
  rw [(setIntegral_Ioi_eq_Ioc_of_eq_zero ((ha.trans hab).trans hbc) hi123 h4).2,
    hv123, hv12, hv1, hv2, hv3]

private lemma isProbabilityMeasure_two_dirac {p q : ℝ≥0∞} (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (hpq : p.toReal + q.toReal = 1) (a b : ℝ) :
    IsProbabilityMeasure (p • Measure.dirac a + q • Measure.dirac b) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_toReal hp, ← ENNReal.ofReal_toReal hq,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, hpq, ENNReal.ofReal_one]

private lemma survivalFun_two_dirac {p q : ℝ≥0∞} (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (hpq : p.toReal + q.toReal = 1) (a b z : ℝ) :
    survivalFun (p • Measure.dirac a + q • Measure.dirac b) z =
      (if z < a then p.toReal else 0) + (if z < b then q.toReal else 0) := by
  have inst := isProbabilityMeasure_two_dirac hp hq hpq a b
  have hind_ne : ∀ (s : Set ℝ) (x : ℝ), s.indicator (1 : ℝ → ℝ≥0∞) x ≠ ⊤ := fun s x ↦ by
    classical rw [Set.indicator_apply]; split_ifs <;> simp
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Ioi, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hp (hind_ne _ _))
      (ENNReal.mul_ne_top hq (hind_ne _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  by_cases ha : z < a <;> by_cases hb : z < b <;> simp [ha, hb]

private lemma leftLim_survivalFun_two_dirac {p q : ℝ≥0∞} (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (hpq : p.toReal + q.toReal = 1) (a b y : ℝ) :
    leftLim (survivalFun (p • Measure.dirac a + q • Measure.dirac b)) y =
      (if y ≤ a then p.toReal else 0) + (if y ≤ b then q.toReal else 0) := by
  have inst := isProbabilityMeasure_two_dirac hp hq hpq a b
  have hind_ne : ∀ (s : Set ℝ) (x : ℝ), s.indicator (1 : ℝ → ℝ≥0∞) x ≠ ⊤ := fun s x ↦ by
    classical rw [Set.indicator_apply]; split_ifs <;> simp
  rw [leftLim_survivalFun, measureReal_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Ici, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hp (hind_ne _ _))
      (ENNReal.mul_ne_top hq (hind_ne _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  by_cases ha : y ≤ a <;> by_cases hb : y ≤ b <;> simp [ha, hb]

private lemma integral_two_dirac {p q : ℝ≥0∞} (hp : p ≠ ⊤) (hq : q ≠ ⊤) (a b : ℝ)
    {g : ℝ → ℝ} (hg : StronglyMeasurable g) :
    ∫ x, g x ∂(p • Measure.dirac a + q • Measure.dirac b) = p.toReal * g a + q.toReal * g b := by
  have hint1 : Integrable g (p • Measure.dirac a) :=
    (integrable_dirac (lt_top_iff_ne_top.mpr (by simp))).smul_measure hp
  have hint2 : Integrable g (q • Measure.dirac b) :=
    (integrable_dirac (lt_top_iff_ne_top.mpr (by simp))).smul_measure hq
  rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    integral_dirac' g a hg, integral_dirac' g b hg, smul_eq_mul, smul_eq_mul]

end AnalyticHelpers

/-! ### Right-censoring Kolmogorov and normalized Wasserstein departure measures -/

section RightCensoringDeparture

/-- Kolmogorov departure measure $K_d = \sup_{z \ge 0} |S^*(z) - S_Y(z)\prod_{j=1}^n S_{C_j}(z)|$
quantifying the maximum discrepancy between the reweighted survival function and the independent
right-censored survival function on $[0, \infty)$. -/
@[expose] noncomputable def rightKolmogorovDeparture {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) : ℝ :=
  sSup (Set.range fun z : {z : ℝ // 0 ≤ z} ↦
    |survivalFun (rightReweightedMeasure P Y C) z.1 -
      survivalFun (P.map Y) z.1 * ∏ j : Fin n, survivalFun (P.map (C j)) z.1|)

/-- Definitional expansion of `rightKolmogorovDeparture`. -/
theorem rightKolmogorovDeparture_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) :
    rightKolmogorovDeparture P Y C =
      sSup (Set.range fun z : {z : ℝ // 0 ≤ z} ↦
        |survivalFun (rightReweightedMeasure P Y C) z.1 -
          survivalFun (P.map Y) z.1 * ∏ j : Fin n, survivalFun (P.map (C j)) z.1|) := rfl

/-- Normalized $1$-Wasserstein departure measure $W_d^*$ comparing the reweighted survival
function against the independent right-censored survival function on $(0, \infty)$, normalized by
the larger of the reweighted mean and the integrated independent survival function. -/
@[expose] noncomputable def rightNormalizedWassersteinDeparture {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) : ℝ :=
  (∫ z in Set.Ioi (0 : ℝ),
      |survivalFun (rightReweightedMeasure P Y C) z -
        survivalFun (P.map Y) z * ∏ j : Fin n, survivalFun (P.map (C j)) z|) /
    max (∫ y, y ∂(rightReweightedMeasure P Y C))
      (∫ z in Set.Ioi (0 : ℝ),
        survivalFun (P.map Y) z * ∏ j : Fin n, survivalFun (P.map (C j)) z)

/-- Definitional expansion of `rightNormalizedWassersteinDeparture`. -/
theorem rightNormalizedWassersteinDeparture_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) :
    rightNormalizedWassersteinDeparture P Y C =
      (∫ z in Set.Ioi (0 : ℝ),
          |survivalFun (rightReweightedMeasure P Y C) z -
            survivalFun (P.map Y) z * ∏ j : Fin n, survivalFun (P.map (C j)) z|) /
        max (∫ y, y ∂(rightReweightedMeasure P Y C))
          (∫ z in Set.Ioi (0 : ℝ),
            survivalFun (P.map Y) z * ∏ j : Fin n, survivalFun (P.map (C j)) z) := rfl

/-- Ratio-of-expectations identity for the mean under `rightReweightedMeasure P Y C`. -/
theorem integral_id_rightReweightedMeasure_eq_div {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} (hmeasY : Measurable Y)
    (hpos : 0 < ∫ ω, rightCensoredWeight P C (Y ω) ∂P) :
    ∫ y, y ∂(rightReweightedMeasure P Y C) =
      (∫ y, y * rightCensoredWeight P C y ∂(P.map Y)) /
        (∫ y, rightCensoredWeight P C y ∂(P.map Y)) := by
  have hm_prod : Measurable fun y : ℝ ↦ rightCensoredWeight P C y * y :=
    (measurable_rightCensoredWeight P C).mul measurable_id
  change ∫ y, id y ∂(rightReweightedMeasure P Y C) = _
  rw [integral_rightReweightedMeasure hmeasY hpos measurable_id]
  simp_rw [id_eq]
  rw [← integral_map hmeasY.aemeasurable hm_prod.aestronglyMeasurable,
    ← integral_map hmeasY.aemeasurable (measurable_rightCensoredWeight P C).aestronglyMeasurable]
  simp_rw [mul_comm (rightCensoredWeight P C _)]

/-- Denominator bridge identifying the normalization factor of `rightNormalizedWassersteinDeparture`
with the maximum of the weighted-expectation ratio and the integrated survival function of
`rightCensoredTime Y C`. -/
theorem rightNormalizedWassersteinDeparture_denom_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hpos : 0 < ∫ ω, rightCensoredWeight P C (Y ω) ∂P) :
    max (∫ y, y ∂(rightReweightedMeasure P Y C))
        (∫ z in Set.Ioi (0 : ℝ),
          survivalFun (P.map Y) z * ∏ j : Fin n, survivalFun (P.map (C j)) z) =
      max ((∫ y, y * rightCensoredWeight P C y ∂(P.map Y)) /
            (∫ y, rightCensoredWeight P C y ∂(P.map Y)))
          (∫ z in Set.Ioi (0 : ℝ), survivalFun (P.map (rightCensoredTime Y C)) z) := by
  rw [integral_id_rightReweightedMeasure_eq_div hmeasY hpos]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦
    (survivalFun_map_rightCensoredTime_eq_prod hmeasY hmeasC hindep z).symm

/-- Full integral-ratio representation of `rightNormalizedWassersteinDeparture P Y C` matching
Subsection 3.3 of `arXiv:2608.05428`. -/
theorem rightNormalizedWassersteinDeparture_eq_div {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hpos : 0 < ∫ ω, rightCensoredWeight P C (Y ω) ∂P) :
    rightNormalizedWassersteinDeparture P Y C =
      (∫ z in Set.Ioi (0 : ℝ),
          |(∫ y in Set.Ioi z, rightCensoredWeight P C y ∂(P.map Y)) /
              (∫ y, rightCensoredWeight P C y ∂(P.map Y)) -
            survivalFun (P.map (rightCensoredTime Y C)) z|) /
        max ((∫ y, y * rightCensoredWeight P C y ∂(P.map Y)) /
              (∫ y, rightCensoredWeight P C y ∂(P.map Y)))
            (∫ z in Set.Ioi (0 : ℝ), survivalFun (P.map (rightCensoredTime Y C)) z) := by
  rw [rightNormalizedWassersteinDeparture_def,
    rightNormalizedWassersteinDeparture_denom_eq hmeasY hmeasC hindep hpos]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  rw [survivalFun_rightReweightedMeasure_eq_setIntegral_map_div hmeasY hpos z,
    survivalFun_map_rightCensoredTime_eq_prod hmeasY hmeasC hindep z]

private lemma rightDepartureIntegrand_le_one {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) (z : ℝ) :
    |survivalFun (rightReweightedMeasure P Y C) z -
      survivalFun (P.map Y) z * ∏ j : Fin n, survivalFun (P.map (C j)) z| ≤ 1 :=
  abs_sub_le_one_of_mem_Icc
    (survivalFun_nonneg (rightReweightedMeasure P Y C) z)
    (survivalFun_le_one (rightReweightedMeasure P Y C) z)
    (mul_nonneg (survivalFun_nonneg (P.map Y) z)
      (Finset.prod_nonneg fun j _ ↦ survivalFun_nonneg (P.map (C j)) z))
    ((mul_le_of_le_one_right (survivalFun_nonneg (P.map Y) z)
      (Finset.prod_le_one₀ (fun j _ ↦ survivalFun_nonneg (P.map (C j)) z)
        (fun j _ ↦ survivalFun_le_one (P.map (C j)) z))).trans
      (survivalFun_le_one (P.map Y) z))

private lemma bddAbove_rightKolmogorovDeparture {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) :
    BddAbove (Set.range fun z : {z : ℝ // 0 ≤ z} ↦
      |survivalFun (rightReweightedMeasure P Y C) z.1 -
        survivalFun (P.map Y) z.1 * ∏ j : Fin n, survivalFun (P.map (C j)) z.1|) :=
  ⟨1, by rintro _ ⟨z, rfl⟩; exact rightDepartureIntegrand_le_one P Y C z.1⟩

/-- Nonnegativity of `rightKolmogorovDeparture P Y C`. -/
theorem rightKolmogorovDeparture_nonneg {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) :
    0 ≤ rightKolmogorovDeparture P Y C :=
  (abs_nonneg _).trans
    (le_csSup (bddAbove_rightKolmogorovDeparture P Y C) ⟨⟨0, le_rfl⟩, rfl⟩)

/-- Upper bound `rightKolmogorovDeparture P Y C ≤ 1`. -/
theorem rightKolmogorovDeparture_le_one {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) :
    rightKolmogorovDeparture P Y C ≤ 1 :=
  csSup_le (Set.range_nonempty _)
    (by rintro _ ⟨z, rfl⟩; exact rightDepartureIntegrand_le_one P Y C z.1)

/-- Nonnegativity of `rightNormalizedWassersteinDeparture P Y C`. -/
theorem rightNormalizedWassersteinDeparture_nonneg {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) :
    0 ≤ rightNormalizedWassersteinDeparture P Y C := by
  rw [rightNormalizedWassersteinDeparture_def]
  exact div_nonneg
    (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ abs_nonneg _)
    (le_max_of_le_right (setIntegral_nonneg measurableSet_Ioi fun z _ ↦
      mul_nonneg (survivalFun_nonneg (P.map Y) z)
        (Finset.prod_nonneg fun j _ ↦ survivalFun_nonneg (P.map (C j)) z)))

private lemma integrable_id_rightReweightedMeasure {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} (hmeasY : Measurable Y)
    (hintY : Integrable Y P) (hpos : 0 < ∫ ω, rightCensoredWeight P C (Y ω) ∂P) :
    Integrable id (rightReweightedMeasure P Y C) := by
  have hw_meas : Measurable fun ω ↦ ENNReal.ofReal (rightCensoredWeight P C (Y ω)) :=
    ((measurable_rightCensoredWeight P C).comp hmeasY).ennreal_ofReal
  have hasm : AEStronglyMeasurable
      (fun ω ↦ (ENNReal.ofReal (rightCensoredWeight P C (Y ω))).toReal • (id ∘ Y) ω) P :=
    (((measurable_rightCensoredWeight P C).comp
      hmeasY).ennreal_ofReal.ennreal_toReal).aestronglyMeasurable.smul hintY.aestronglyMeasurable
  rw [rightReweightedMeasure_def,
    integrable_smul_measure (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hpos).ne'),
    integrable_map_measure aestronglyMeasurable_id hmeasY.aemeasurable,
    integrable_withDensity_iff_integrable_smul' hw_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hintY.mono hasm (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Function.comp_apply, id_eq]
  rw [smul_eq_mul, ENNReal.toReal_ofReal (rightCensoredWeight_nonneg P C (Y ω)),
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (rightCensoredWeight_nonneg P C (Y ω))]
  exact mul_le_of_le_one_left (abs_nonneg (Y ω)) (rightCensoredWeight_le_one P C (Y ω))

private lemma integrableOn_rightProdSurvival_Ioi {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (C : Fin n → Ω → ℝ)
    (hmeasY : Measurable Y) (hintY : Integrable Y P) :
    IntegrableOn (fun z : ℝ ↦ survivalFun (P.map Y) z * ∏ j : Fin n, survivalFun (P.map (C j)) z)
      (Set.Ioi 0) := by
  have hmeas_prod : Measurable fun z : ℝ ↦
      survivalFun (P.map Y) z * ∏ j : Fin n, survivalFun (P.map (C j)) z :=
    (measurable_survivalFun (P.map Y)).mul
      (Finset.measurable_prod _ fun j _ ↦ measurable_survivalFun (P.map (C j)))
  have hint_id : Integrable id (P.map Y) :=
    (integrable_map_measure aestronglyMeasurable_id hmeasY.aemeasurable).mpr hintY
  refine (integrableOn_survivalFun_Ioi_zero hint_id).mono' hmeas_prod.aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (survivalFun_nonneg (P.map Y) z)
    (Finset.prod_nonneg fun j _ ↦ survivalFun_nonneg (P.map (C j)) z))]
  exact mul_le_of_le_one_right (survivalFun_nonneg (P.map Y) z)
    (Finset.prod_le_one₀ (fun j _ ↦ survivalFun_nonneg (P.map (C j)) z)
      (fun j _ ↦ survivalFun_le_one (P.map (C j)) z))

/-- Sharp universal upper bound `rightNormalizedWassersteinDeparture P Y C ≤ 2` via the
triangle inequality $|S^*(z) - S_Z(z)| \le S^*(z) + S_Z(z)$ and the tail-integral identity for
nonnegative laws. -/
theorem rightNormalizedWassersteinDeparture_le_two {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    (hmeasY : Measurable Y) (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hintY : Integrable Y P)
    (hpos : 0 < ∫ ω, rightCensoredWeight P C (Y ω) ∂P) :
    rightNormalizedWassersteinDeparture P Y C ≤ 2 := by
  rw [rightNormalizedWassersteinDeparture_def]
  let S₁ : ℝ → ℝ := survivalFun (rightReweightedMeasure P Y C)
  let S₂ : ℝ → ℝ := fun z ↦
    survivalFun (P.map Y) z * ∏ j : Fin n, survivalFun (P.map (C j)) z
  let D : ℝ := max (∫ y, y ∂(rightReweightedMeasure P Y C)) (∫ z in Set.Ioi (0 : ℝ), S₂ z)
  have hleD : ∫ z in Set.Ioi (0 : ℝ), S₂ z ≤ D := le_max_right _ _
  have hD_nonneg : 0 ≤ D := le_trans
    (setIntegral_nonneg measurableSet_Ioi fun z _ ↦
      mul_nonneg (survivalFun_nonneg (P.map Y) z)
        (Finset.prod_nonneg fun j _ ↦ survivalFun_nonneg (P.map (C j)) z)) hleD
  rcases hD_nonneg.eq_or_lt with hD0 | hDpos
  · change (∫ z in Set.Ioi (0 : ℝ), |S₁ z - S₂ z|) / D ≤ 2
    rw [← hD0, div_zero]
    norm_num
  · have instRew : IsProbabilityMeasure (rightReweightedMeasure P Y C) :=
      isProbabilityMeasure_rightReweightedMeasure hmeasY hpos
    have hint_id_rew : Integrable id (rightReweightedMeasure P Y C) :=
      integrable_id_rightReweightedMeasure hmeasY hintY hpos
    have hS1_int : IntegrableOn S₁ (Set.Ioi 0) :=
      integrableOn_survivalFun_Ioi_zero hint_id_rew
    have hS2_int : IntegrableOn S₂ (Set.Ioi 0) :=
      integrableOn_rightProdSurvival_Ioi C hmeasY hintY
    have hS1_eq : ∫ z in Set.Ioi (0 : ℝ), S₁ z = ∫ y, y ∂(rightReweightedMeasure P Y C) :=
      integral_survivalFun_Ioi_zero_eq_integral (rightReweightedMeasure_Iio_zero hmeasY hnnY)
        hint_id_rew
    have hnum_le : ∫ z in Set.Ioi (0 : ℝ), |S₁ z - S₂ z| ≤ 2 * D := by
      calc ∫ z in Set.Ioi (0 : ℝ), |S₁ z - S₂ z|
          ≤ ∫ z in Set.Ioi (0 : ℝ), (S₁ z + S₂ z) := by
            refine setIntegral_mono_on (hS1_int.sub hS2_int).norm (hS1_int.add hS2_int)
              measurableSet_Ioi fun z _ ↦ ?_
            have h1 : 0 ≤ S₁ z := survivalFun_nonneg (rightReweightedMeasure P Y C) z
            have h2 : 0 ≤ S₂ z := mul_nonneg (survivalFun_nonneg (P.map Y) z)
              (Finset.prod_nonneg fun j _ ↦ survivalFun_nonneg (P.map (C j)) z)
            exact abs_le.mpr ⟨by linarith, by linarith⟩
        _ = (∫ z in Set.Ioi (0 : ℝ), S₁ z) + (∫ z in Set.Ioi (0 : ℝ), S₂ z) :=
            integral_add hS1_int hS2_int
        _ = (∫ y, y ∂(rightReweightedMeasure P Y C)) + (∫ z in Set.Ioi (0 : ℝ), S₂ z) := by
            rw [hS1_eq]
        _ ≤ D + D := add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * D := by ring
    exact (div_le_iff₀ hDpos).mpr hnum_le

/-- Counterexample refuting the upper bound $W_d^* \le 1$ in Subsection 3.3 (`main.tex`,
line 1144): for $n = 1$, $Y \sim \frac{1}{2}\delta_1 + \frac{1}{2}\delta_{10}$, and
$C_1 \sim \frac{9}{10}\delta_0 + \frac{1}{10}\delta_5$, $W_d^* = 11 / 10 > 1$. -/
theorem erratum_sec33_rightNormalizedWassersteinDeparture_gt_one :
    let μY : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 10
    let μC : Measure ℝ :=
      (9 / 10 : ℝ≥0∞) • Measure.dirac 0 + (1 / 10 : ℝ≥0∞) • Measure.dirac 5
    let P : Measure (ℝ × ℝ) := μY.prod μC
    let Y : ℝ × ℝ → ℝ := Prod.fst
    let C : Fin 1 → ℝ × ℝ → ℝ := fun _ ↦ Prod.snd
    IsProbabilityMeasure P ∧
      rightNormalizedWassersteinDeparture P Y C = 11 / 10 ∧
      1 < rightNormalizedWassersteinDeparture P Y C := by
  intro μY μC P Y C
  have hpY : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hpC1 : (9 / 10 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hpC2 : (1 / 10 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hsumY : (2⁻¹ : ℝ≥0∞).toReal + (2⁻¹ : ℝ≥0∞).toReal = 1 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
  have hsumC : (9 / 10 : ℝ≥0∞).toReal + (1 / 10 : ℝ≥0∞).toReal = 1 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_div]; norm_num
  have instY : IsProbabilityMeasure μY := isProbabilityMeasure_two_dirac hpY hpY hsumY 1 10
  have instC : IsProbabilityMeasure μC := isProbabilityMeasure_two_dirac hpC1 hpC2 hsumC 0 5
  have instP : IsProbabilityMeasure P := inferInstance
  have hmapY : P.map Y = μY := measurePreserving_fst.map_eq
  have hmapC : P.map (C 0) = μC := measurePreserving_snd.map_eq
  have hW : ∀ y : ℝ, rightCensoredWeight P C y =
      (if y ≤ 0 then 9 / 10 else 0) + (if y ≤ 5 then 1 / 10 else 0) := fun y ↦ by
    rw [rightCensoredWeight_one, hmapC, leftLim_survivalFun_two_dirac hpC1 hpC2 hsumC 0 5 y,
      ENNReal.toReal_div, ENNReal.toReal_div]
    norm_num
  have hintW : ∫ y, rightCensoredWeight P C y ∂(P.map Y) = 1 / 20 := by
    rw [hmapY, integral_two_dirac hpY hpY 1 10
      (measurable_rightCensoredWeight P C).stronglyMeasurable,
      hW 1, hW 10, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hintYW : ∫ y, y * rightCensoredWeight P C y ∂(P.map Y) = 1 / 20 := by
    rw [hmapY, integral_two_dirac (g := fun y ↦ y * rightCensoredWeight P C y) hpY hpY 1 10
      (measurable_id.mul (measurable_rightCensoredWeight P C)).stronglyMeasurable,
      hW 1, hW 10, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hposW : 0 < ∫ ω, rightCensoredWeight P C (Y ω) ∂P := by
    rw [← integral_map measurable_fst.aemeasurable
      (measurable_rightCensoredWeight P C).aestronglyMeasurable, hintW]
    norm_num
  have hmean_rew : ∫ y, y ∂(rightReweightedMeasure P Y C) = 1 := by
    rw [integral_id_rightReweightedMeasure_eq_div measurable_fst hposW, hintYW, hintW]
    norm_num
  have hS_rew : ∀ z : ℝ, survivalFun (rightReweightedMeasure P Y C) z =
      if z < 1 then 1 else 0 := fun z ↦ by
    rw [survivalFun_rightReweightedMeasure_eq_setIntegral_map_div measurable_fst hposW z, hintW,
      hmapY, ← integral_indicator measurableSet_Ioi]
    have hmeas_ind : Measurable fun y : ℝ ↦ (Set.Ioi z).indicator (rightCensoredWeight P C) y :=
      (measurable_rightCensoredWeight P C).indicator measurableSet_Ioi
    rw [integral_two_dirac hpY hpY 1 10 hmeas_ind.stronglyMeasurable,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    by_cases hz : z < 1
    · have h1 : (1 : ℝ) ∈ Set.Ioi z := hz
      have h10 : (10 : ℝ) ∈ Set.Ioi z := by simp only [Set.mem_Ioi]; linarith
      rw [ite_eq_left hz, Set.indicator_of_mem h1, Set.indicator_of_mem h10, hW 1, hW 10]
      norm_num
    · have h1 : (1 : ℝ) ∉ Set.Ioi z := hz
      rw [ite_eq_right hz, Set.indicator_of_notMem h1]
      by_cases hz10 : z < 10
      · simp only [Set.mem_Ioi, hz10, Set.indicator_of_mem]
        rw [hW 10]; norm_num
      · simp only [Set.mem_Ioi, hz10, Set.indicator_of_notMem, not_false_eq_true,
          mul_zero, zero_add, zero_div]
  have hSY : ∀ z : ℝ, survivalFun (P.map Y) z =
      (if z < 1 then 1 / 2 else 0) + (if z < 10 then 1 / 2 else 0) := fun z ↦ by
    rw [hmapY, survivalFun_two_dirac hpY hpY hsumY 1 10 z, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hSC : ∀ z : ℝ, survivalFun (P.map (C 0)) z =
      (if z < 0 then 9 / 10 else 0) + (if z < 5 then 1 / 10 else 0) := fun z ↦ by
    rw [hmapC, survivalFun_two_dirac hpC1 hpC2 hsumC 0 5 z, ENNReal.toReal_div, ENNReal.toReal_div]
    norm_num
  let g_den : ℝ → ℝ := fun z ↦
    survivalFun (P.map Y) z * ∏ j : Fin 1, survivalFun (P.map (C j)) z
  let g_num : ℝ → ℝ := fun z ↦ |survivalFun (rightReweightedMeasure P Y C) z - g_den z|
  have hden_01 : ∀ z ∈ Set.Ioo (0 : ℝ) 1, g_den z = 1 / 10 := fun z hz ↦ by
    dsimp only [g_den]; rw [Fin.prod_univ_one, hSY z, hSC z]
    have h1 : z < 1 := hz.2; have h10 : z < 10 := by linarith
    have h0 : ¬ z < 0 := not_lt.mpr hz.1.le; have h5 : z < 5 := by linarith
    simp [h1, h10, h0, h5]; norm_num
  have hden_15 : ∀ z ∈ Set.Ioo (1 : ℝ) 5, g_den z = 1 / 20 := fun z hz ↦ by
    dsimp only [g_den]; rw [Fin.prod_univ_one, hSY z, hSC z]
    have h1 : ¬ z < 1 := not_lt.mpr hz.1.le; have h10 : z < 10 := by linarith [hz.2]
    have h0 : ¬ z < 0 := not_lt.mpr (by linarith [hz.1]); have h5 : z < 5 := hz.2
    simp [h1, h10, h0, h5]; norm_num
  have hden_gt5 : ∀ z > (5 : ℝ), g_den z = 0 := fun z hz ↦ by
    dsimp only [g_den]; rw [Fin.prod_univ_one, hSC z]
    have h0 : ¬ z < 0 := not_lt.mpr (by linarith); have h5 : ¬ z < 5 := not_lt.mpr hz.le
    simp [h0, h5]
  have hv_den : ∫ z in Set.Ioi (0 : ℝ), g_den z = 3 / 10 := by
    rw [setIntegral_Ioi_piecewise2 1 5 (by norm_num) (by norm_num) hden_01 hden_15 hden_gt5]
    norm_num
  have hv_num : ∫ z in Set.Ioi (0 : ℝ), g_num z = 11 / 10 := by
    rw [setIntegral_Ioi_piecewise2 1 5 (by norm_num) (by norm_num)
      (fun z hz ↦ by dsimp only [g_num]; rw [hS_rew z, ite_eq_left hz.2, hden_01 z hz])
      (fun z hz ↦ by
        dsimp only [g_num]; rw [hS_rew z, ite_eq_right (not_lt.mpr hz.1.le), hden_15 z hz])
      (fun z hz ↦ by
        dsimp only [g_num]; rw [hS_rew z, ite_eq_right (not_lt.mpr (by linarith)), hden_gt5 z hz]
        simp)]
    norm_num
  have hval : rightNormalizedWassersteinDeparture P Y C = 11 / 10 := by
    rw [rightNormalizedWassersteinDeparture_def]
    change (∫ z in Set.Ioi (0 : ℝ), g_num z) /
      max (∫ y, y ∂(rightReweightedMeasure P Y C)) (∫ z in Set.Ioi (0 : ℝ), g_den z) = 11 / 10
    rw [hv_num, hmean_rew, hv_den]
    norm_num
  exact ⟨instP, hval, by linarith⟩

/-- Vanishing of `rightKolmogorovDeparture P Y C` holds if and only if the reweighted survival
function agrees with $S_Y(z)\prod_{j=1}^n S_{C_j}(z)$ everywhere on $[0, \infty)$. -/
theorem rightKolmogorovDeparture_eq_zero_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) :
    rightKolmogorovDeparture P Y C = 0 ↔
      ∀ z ≥ 0, survivalFun (rightReweightedMeasure P Y C) z =
        survivalFun (P.map Y) z * ∏ j : Fin n, survivalFun (P.map (C j)) z := by
  constructor
  · intro hK z hz
    have hle : |survivalFun (rightReweightedMeasure P Y C) z -
        survivalFun (P.map Y) z * ∏ j : Fin n, survivalFun (P.map (C j)) z| ≤ 0 := by
      rw [← hK]
      exact le_csSup (bddAbove_rightKolmogorovDeparture P Y C) ⟨⟨z, hz⟩, rfl⟩
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  · intro hall
    refine le_antisymm ?_ (rightKolmogorovDeparture_nonneg P Y C)
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨z, rfl⟩
    dsimp only
    rw [hall z.1 z.2, sub_self, abs_zero]

/-- Under mutual independence and a.e. nonnegativity, `rightKolmogorovDeparture P Y C = 0` is
equivalent to independence of `rightCensoredTime Y C` and `rightCensoredIndicator Y C`. -/
theorem rightKolmogorovDeparture_eq_zero_iff_indepFun {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω)
    (hpos : 0 < ∫ ω, rightCensoredWeight P C (Y ω) ∂P) :
    rightKolmogorovDeparture P Y C = 0 ↔
      IndepFun (rightCensoredTime Y C) (rightCensoredIndicator Y C) P :=
  (rightKolmogorovDeparture_eq_zero_iff P Y C).trans
    (survivalFun_rightReweightedMeasure_eq_iff_indepFun hmeasY hmeasC hindep hnnY hnnC hpos)

/-- Vanishing of `rightKolmogorovDeparture P Y C` implies vanishing of
`rightNormalizedWassersteinDeparture P Y C`. -/
theorem rightKolmogorovDeparture_eq_zero_imp_rightNormalizedWassersteinDeparture_eq_zero
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    (hK : rightKolmogorovDeparture P Y C = 0) :
    rightNormalizedWassersteinDeparture P Y C = 0 := by
  have hall := (rightKolmogorovDeparture_eq_zero_iff P Y C).mp hK
  rw [rightNormalizedWassersteinDeparture_def]
  have hnum : ∫ z in Set.Ioi (0 : ℝ),
      |survivalFun (rightReweightedMeasure P Y C) z -
        survivalFun (P.map Y) z * ∏ j : Fin n, survivalFun (P.map (C j)) z| = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by rw [hall z hz.le, sub_self, abs_zero]
  rw [hnum, zero_div]

/-- Under mutual independence, a.e. nonnegativity, and integrability of `Y`,
`rightNormalizedWassersteinDeparture P Y C = 0` is equivalent to independence of
`rightCensoredTime Y C` and `rightCensoredIndicator Y C`. -/
theorem rightNormalizedWassersteinDeparture_eq_zero_iff_indepFun {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω) (hintY : Integrable Y P)
    (hpos : 0 < ∫ ω, rightCensoredWeight P C (Y ω) ∂P) :
    rightNormalizedWassersteinDeparture P Y C = 0 ↔
      IndepFun (rightCensoredTime Y C) (rightCensoredIndicator Y C) P := by
  refine ⟨fun hW ↦ ?_, fun hInd ↦
    rightKolmogorovDeparture_eq_zero_imp_rightNormalizedWassersteinDeparture_eq_zero
      ((rightKolmogorovDeparture_eq_zero_iff_indepFun hmeasY hmeasC hindep hnnY hnnC
        hpos).mpr hInd)⟩
  let S₁ : ℝ → ℝ := survivalFun (rightReweightedMeasure P Y C)
  let S₂ : ℝ → ℝ := fun z ↦
    survivalFun (P.map Y) z * ∏ j : Fin n, survivalFun (P.map (C j)) z
  let D : ℝ := max (∫ y, y ∂(rightReweightedMeasure P Y C)) (∫ z in Set.Ioi (0 : ℝ), S₂ z)
  have hS2_rc : ∀ z ≥ 0, ContinuousWithinAt S₂ (Set.Ici z) z := fun z _ ↦
    (rightContinuous_survivalFun _ z).mul
      (continuousWithinAt_finset_prod _ _ fun j _ ↦ rightContinuous_survivalFun _ z)
  have hleD : ∫ z in Set.Ioi (0 : ℝ), S₂ z ≤ D := le_max_right _ _
  have hD_nonneg : 0 ≤ D := le_trans
    (setIntegral_nonneg measurableSet_Ioi fun z _ ↦
      mul_nonneg (survivalFun_nonneg (P.map Y) z)
        (Finset.prod_nonneg fun j _ ↦ survivalFun_nonneg (P.map (C j)) z)) hleD
  rcases hD_nonneg.eq_or_lt with hD0 | hDpos
  · have hS2_int0 : ∫ z in Set.Ioi (0 : ℝ), S₂ z = 0 :=
      le_antisymm (hD0 ▸ hleD)
        (setIntegral_nonneg measurableSet_Ioi fun z _ ↦
          mul_nonneg (survivalFun_nonneg (P.map Y) z)
            (Finset.prod_nonneg fun j _ ↦ survivalFun_nonneg (P.map (C j)) z))
    have hae_S2 : S₂ =ᵐ[volume.restrict (Set.Ioi 0)] fun _ ↦ (0 : ℝ) :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun z ↦
          mul_nonneg (survivalFun_nonneg (P.map Y) z)
            (Finset.prod_nonneg fun j _ ↦ survivalFun_nonneg (P.map (C j)) z))
        (integrableOn_rightProdSurvival_Ioi C hmeasY hintY)).mp hS2_int0
    have hS2_zero : S₂ 0 = 0 :=
      eq_on_Ici_zero_of_ae_eq_Ioi_zero hS2_rc (fun _ _ ↦ continuousWithinAt_const) hae_S2 0 le_rfl
    have hZ_null : (P.map (rightCensoredTime Y C)) (Set.Ioi 0) = 0 := by
      have hS_Z0 : survivalFun (P.map (rightCensoredTime Y C)) 0 = 0 := by
        rw [survivalFun_map_rightCensoredTime_eq_prod hmeasY hmeasC hindep 0]; exact hS2_zero
      rw [survivalFun_eq_measureReal_Ioi, measureReal_def, ENNReal.toReal_eq_zero_iff] at hS_Z0
      exact hS_Z0.resolve_right (measure_ne_top _ _)
    have hZ_iio : (P.map (rightCensoredTime Y C)) (Set.Iio 0) = 0 := by
      have hrc : rightCensoredTime Y C = kthOrderStat (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) 1 :=
        funext (rightCensoredTime_def Y C)
      rw [hrc]
      exact map_kthOrderStat_Iio_zero (Fin.forall_fin_succ.mpr ⟨hmeasY, hmeasC⟩)
        (Fin.forall_fin_succ.mpr ⟨hnnY, hnnC⟩) 1
    have hZ_ae0 : rightCensoredTime Y C =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      have hcompl : (P.map (rightCensoredTime Y C)) ({(0 : ℝ)}ᶜ) = 0 :=
        measure_mono_null (fun _ hx ↦ lt_or_gt_of_ne hx) (measure_union_null hZ_iio hZ_null)
      rw [Measure.map_apply (measurable_rightCensoredTime hmeasY hmeasC)
        (measurableSet_singleton 0).compl] at hcompl
      exact eventuallyEq_iff_exists_mem.mpr
        ⟨{ω | rightCensoredTime Y C ω = 0}, mem_ae_iff.mpr hcompl, fun _ h ↦ h⟩
    exact (indepFun_const_left (0 : ℝ) (rightCensoredIndicator Y C)).congr hZ_ae0.symm
      EventuallyEq.rfl
  · rw [rightNormalizedWassersteinDeparture_def] at hW
    change (∫ z in Set.Ioi (0 : ℝ), |S₁ z - S₂ z|) / D = 0 at hW
    have hnum_zero : ∫ z in Set.Ioi (0 : ℝ), |S₁ z - S₂ z| = 0 :=
      (div_eq_zero_iff.mp hW).resolve_right hDpos.ne'
    have instRew : IsProbabilityMeasure (rightReweightedMeasure P Y C) :=
      isProbabilityMeasure_rightReweightedMeasure hmeasY hpos
    have hS1_int : IntegrableOn S₁ (Set.Ioi 0) :=
      integrableOn_survivalFun_Ioi_zero (integrable_id_rightReweightedMeasure hmeasY hintY hpos)
    have hS2_int : IntegrableOn S₂ (Set.Ioi 0) :=
      integrableOn_rightProdSurvival_Ioi C hmeasY hintY
    have hae_eq : S₁ =ᵐ[volume.restrict (Set.Ioi 0)] S₂ := by
      have hae_abs := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun _ ↦ abs_nonneg _) (hS1_int.sub hS2_int).norm).mp hnum_zero
      exact hae_abs.mono fun z hz ↦ sub_eq_zero.mp (abs_eq_zero.mp hz)
    refine (survivalFun_rightReweightedMeasure_eq_iff_indepFun hmeasY hmeasC hindep
      hnnY hnnC hpos).mp ?_
    exact eq_on_Ici_zero_of_ae_eq_Ioi_zero (fun z _ ↦ rightContinuous_survivalFun _ z)
      hS2_rc hae_eq

end RightCensoringDeparture

/-! ### Left-censoring Kolmogorov and normalized Wasserstein departure measures -/

section LeftCensoringDeparture

/-- Kolmogorov departure measure
$K_d = \sup_{z \ge 0} |S^*(z) - (1 - (1 - S_Y(z))\prod_{j=1}^n (1 - S_{C_j}(z)))|$ quantifying the
maximum discrepancy between the left-censoring reweighted survival function and the independent
maximum survival function on $[0, \infty)$. -/
@[expose] noncomputable def leftKolmogorovDeparture {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) : ℝ :=
  sSup (Set.range fun z : {z : ℝ // 0 ≤ z} ↦
    |survivalFun (leftReweightedMeasure P Y C) z.1 -
      (1 - (1 - survivalFun (P.map Y) z.1) *
        ∏ j : Fin n, (1 - survivalFun (P.map (C j)) z.1))|)

/-- Definitional expansion of `leftKolmogorovDeparture`. -/
theorem leftKolmogorovDeparture_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) :
    leftKolmogorovDeparture P Y C =
      sSup (Set.range fun z : {z : ℝ // 0 ≤ z} ↦
        |survivalFun (leftReweightedMeasure P Y C) z.1 -
          (1 - (1 - survivalFun (P.map Y) z.1) *
            ∏ j : Fin n, (1 - survivalFun (P.map (C j)) z.1))|) := rfl

/-- Normalized $1$-Wasserstein departure measure $W_d^*$ comparing the left-censoring reweighted
survival function against the independent maximum survival function on $(0, \infty)$, normalized
by the larger of the reweighted mean and the integrated independent survival function. -/
@[expose] noncomputable def leftNormalizedWassersteinDeparture {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) : ℝ :=
  (∫ z in Set.Ioi (0 : ℝ),
      |survivalFun (leftReweightedMeasure P Y C) z -
        (1 - (1 - survivalFun (P.map Y) z) *
          ∏ j : Fin n, (1 - survivalFun (P.map (C j)) z))|) /
    max (∫ y, y ∂(leftReweightedMeasure P Y C))
      (∫ z in Set.Ioi (0 : ℝ),
        1 - (1 - survivalFun (P.map Y) z) *
          ∏ j : Fin n, (1 - survivalFun (P.map (C j)) z))

/-- Definitional expansion of `leftNormalizedWassersteinDeparture`. -/
theorem leftNormalizedWassersteinDeparture_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) :
    leftNormalizedWassersteinDeparture P Y C =
      (∫ z in Set.Ioi (0 : ℝ),
          |survivalFun (leftReweightedMeasure P Y C) z -
            (1 - (1 - survivalFun (P.map Y) z) *
              ∏ j : Fin n, (1 - survivalFun (P.map (C j)) z))|) /
        max (∫ y, y ∂(leftReweightedMeasure P Y C))
          (∫ z in Set.Ioi (0 : ℝ),
            1 - (1 - survivalFun (P.map Y) z) *
              ∏ j : Fin n, (1 - survivalFun (P.map (C j)) z)) := rfl

/-- Borel measurability of `leftCensoredWeight P C`. -/
@[fun_prop] theorem measurable_leftCensoredWeight {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (C : Fin n → Ω → ℝ) : Measurable (leftCensoredWeight P C) := by
  have heq : leftCensoredWeight P C =
      fun y ↦ ∏ j : Fin n, (1 - survivalFun (P.map (C j)) y) :=
    funext (leftCensoredWeight_def P C)
  rw [heq]
  exact Finset.measurable_prod _ fun _ _ ↦ measurable_const.sub (measurable_survivalFun _)

/-- Expectation of a measurable function `g : ℝ → ℝ` under `leftReweightedMeasure P Y C`. -/
theorem integral_leftReweightedMeasure {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} (hmeasY : Measurable Y)
    (hpos : 0 < ∫ ω, leftCensoredWeight P C (Y ω) ∂P) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ y, g y ∂(leftReweightedMeasure P Y C) =
      (∫ ω, leftCensoredWeight P C (Y ω) * g (Y ω) ∂P) /
        (∫ ω, leftCensoredWeight P C (Y ω) ∂P) := by
  have hw_meas : Measurable fun ω ↦ ENNReal.ofReal (leftCensoredWeight P C (Y ω)) :=
    ((measurable_leftCensoredWeight P C).comp hmeasY).ennreal_ofReal
  rw [leftReweightedMeasure_def, integral_smul_measure,
    integral_map hmeasY.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le, smul_eq_mul, div_eq_inv_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (leftCensoredWeight_nonneg P C (Y ω))]

/-- When `Y` is measurable and `P`-a.e. nonnegative, `leftReweightedMeasure P Y C` vanishes on
`(-∞, 0)`. -/
theorem leftReweightedMeasure_Iio_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} (hmeasY : Measurable Y)
    (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) : leftReweightedMeasure P Y C (Set.Iio 0) = 0 := by
  rw [leftReweightedMeasure_def, smul_apply, Measure.map_apply hmeasY measurableSet_Iio,
    withDensity_absolutelyContinuous P _
      (measure_eq_zero_iff_ae_notMem.mpr (hnnY.mono fun _ hω hlt ↦ not_lt_of_ge hω hlt)), smul_zero]

/-- Pushforward tail-integral formula for `survivalFun (leftReweightedMeasure P Y C) z`. -/
theorem survivalFun_leftReweightedMeasure_eq_setIntegral_map_div {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    (hmeasY : Measurable Y) (hpos : 0 < ∫ ω, leftCensoredWeight P C (Y ω) ∂P) (z : ℝ) :
    survivalFun (leftReweightedMeasure P Y C) z =
      (∫ y in Set.Ioi z, leftCensoredWeight P C y ∂(P.map Y)) /
        (∫ y, leftCensoredWeight P C y ∂(P.map Y)) := by
  have _ : IsProbabilityMeasure (leftReweightedMeasure P Y C) :=
    isProbabilityMeasure_leftReweightedMeasure hmeasY hpos
  rw [survivalFun_eq_measureReal_Ioi,
    leftReweightedMeasure_real_apply hmeasY hpos measurableSet_Ioi,
    setIntegral_map measurableSet_Ioi (measurable_leftCensoredWeight P C).aestronglyMeasurable
      hmeasY.aemeasurable,
    integral_map hmeasY.aemeasurable (measurable_leftCensoredWeight P C).aestronglyMeasurable]
  congr 1
  change ∫ ω, leftCensoredWeight P C (Y ω) * (Set.Ioi z).indicator 1 (Y ω) ∂P =
    ∫ ω in Y ⁻¹' Set.Ioi z, leftCensoredWeight P C (Y ω) ∂P
  rw [← integral_indicator (hmeasY measurableSet_Ioi)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  by_cases hz : z < Y ω <;> simp [Set.mem_Ioi, hz]

/-- Ratio-of-expectations identity for the mean under `leftReweightedMeasure P Y C`. -/
theorem integral_id_leftReweightedMeasure_eq_div {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} (hmeasY : Measurable Y)
    (hpos : 0 < ∫ ω, leftCensoredWeight P C (Y ω) ∂P) :
    ∫ y, y ∂(leftReweightedMeasure P Y C) =
      (∫ y, y * leftCensoredWeight P C y ∂(P.map Y)) /
        (∫ y, leftCensoredWeight P C y ∂(P.map Y)) := by
  have hm_prod : Measurable fun y : ℝ ↦ leftCensoredWeight P C y * y :=
    (measurable_leftCensoredWeight P C).mul measurable_id
  change ∫ y, id y ∂(leftReweightedMeasure P Y C) = _
  rw [integral_leftReweightedMeasure hmeasY hpos measurable_id]
  simp_rw [id_eq]
  rw [← integral_map hmeasY.aemeasurable hm_prod.aestronglyMeasurable,
    ← integral_map hmeasY.aemeasurable (measurable_leftCensoredWeight P C).aestronglyMeasurable]
  simp_rw [mul_comm (leftCensoredWeight P C _)]

/-- Denominator bridge identifying the normalization factor of `leftNormalizedWassersteinDeparture`
with the maximum of the weighted-expectation ratio and the integrated survival function of
`leftCensoredTime Y C`. -/
theorem leftNormalizedWassersteinDeparture_denom_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hpos : 0 < ∫ ω, leftCensoredWeight P C (Y ω) ∂P) :
    max (∫ y, y ∂(leftReweightedMeasure P Y C))
        (∫ z in Set.Ioi (0 : ℝ),
          1 - (1 - survivalFun (P.map Y) z) *
            ∏ j : Fin n, (1 - survivalFun (P.map (C j)) z)) =
      max ((∫ y, y * leftCensoredWeight P C y ∂(P.map Y)) /
            (∫ y, leftCensoredWeight P C y ∂(P.map Y)))
          (∫ z in Set.Ioi (0 : ℝ), survivalFun (P.map (leftCensoredTime Y C)) z) := by
  rw [integral_id_leftReweightedMeasure_eq_div hmeasY hpos]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦
    (survivalFun_map_leftCensoredTime hmeasY hmeasC hindep z).symm

/-- Full integral-ratio representation of `leftNormalizedWassersteinDeparture P Y C` matching
Subsection 4.3 of `arXiv:2608.05428`. -/
theorem leftNormalizedWassersteinDeparture_eq_div {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hpos : 0 < ∫ ω, leftCensoredWeight P C (Y ω) ∂P) :
    leftNormalizedWassersteinDeparture P Y C =
      (∫ z in Set.Ioi (0 : ℝ),
          |(∫ y in Set.Ioi z, leftCensoredWeight P C y ∂(P.map Y)) /
              (∫ y, leftCensoredWeight P C y ∂(P.map Y)) -
            survivalFun (P.map (leftCensoredTime Y C)) z|) /
        max ((∫ y, y * leftCensoredWeight P C y ∂(P.map Y)) /
              (∫ y, leftCensoredWeight P C y ∂(P.map Y)))
            (∫ z in Set.Ioi (0 : ℝ), survivalFun (P.map (leftCensoredTime Y C)) z) := by
  rw [leftNormalizedWassersteinDeparture_def,
    leftNormalizedWassersteinDeparture_denom_eq hmeasY hmeasC hindep hpos]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  rw [survivalFun_leftReweightedMeasure_eq_setIntegral_map_div hmeasY hpos z,
    survivalFun_map_leftCensoredTime hmeasY hmeasC hindep z]

private lemma leftIndepSurvival_nonneg {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) (z : ℝ) :
    0 ≤ 1 - (1 - survivalFun (P.map Y) z) *
      ∏ j : Fin n, (1 - survivalFun (P.map (C j)) z) := by
  rw [sub_nonneg]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr (survivalFun_le_one (P.map Y) z))
    (Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (survivalFun_le_one (P.map (C j)) z))
      (fun j _ ↦ sub_le_self 1 (survivalFun_nonneg (P.map (C j)) z)))).trans
    (sub_le_self 1 (survivalFun_nonneg (P.map Y) z))

private lemma leftIndepSurvival_le_one {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) (z : ℝ) :
    1 - (1 - survivalFun (P.map Y) z) *
      ∏ j : Fin n, (1 - survivalFun (P.map (C j)) z) ≤ 1 :=
  sub_le_self 1 (mul_nonneg (sub_nonneg.mpr (survivalFun_le_one (P.map Y) z))
    (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (survivalFun_le_one (P.map (C j)) z)))

private lemma leftDepartureIntegrand_le_one {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) (z : ℝ) :
    |survivalFun (leftReweightedMeasure P Y C) z -
      (1 - (1 - survivalFun (P.map Y) z) *
        ∏ j : Fin n, (1 - survivalFun (P.map (C j)) z))| ≤ 1 :=
  abs_sub_le_one_of_mem_Icc
    (survivalFun_nonneg (leftReweightedMeasure P Y C) z)
    (survivalFun_le_one (leftReweightedMeasure P Y C) z)
    (leftIndepSurvival_nonneg P Y C z) (leftIndepSurvival_le_one P Y C z)

private lemma bddAbove_leftKolmogorovDeparture {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) :
    BddAbove (Set.range fun z : {z : ℝ // 0 ≤ z} ↦
      |survivalFun (leftReweightedMeasure P Y C) z.1 -
        (1 - (1 - survivalFun (P.map Y) z.1) *
          ∏ j : Fin n, (1 - survivalFun (P.map (C j)) z.1))|) :=
  ⟨1, by rintro _ ⟨z, rfl⟩; exact leftDepartureIntegrand_le_one P Y C z.1⟩

/-- Nonnegativity of `leftKolmogorovDeparture P Y C`. -/
theorem leftKolmogorovDeparture_nonneg {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) :
    0 ≤ leftKolmogorovDeparture P Y C :=
  (abs_nonneg _).trans
    (le_csSup (bddAbove_leftKolmogorovDeparture P Y C) ⟨⟨0, le_rfl⟩, rfl⟩)

/-- Upper bound `leftKolmogorovDeparture P Y C ≤ 1`. -/
theorem leftKolmogorovDeparture_le_one {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) :
    leftKolmogorovDeparture P Y C ≤ 1 :=
  csSup_le (Set.range_nonempty _)
    (by rintro _ ⟨z, rfl⟩; exact leftDepartureIntegrand_le_one P Y C z.1)

/-- Nonnegativity of `leftNormalizedWassersteinDeparture P Y C`. -/
theorem leftNormalizedWassersteinDeparture_nonneg {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) :
    0 ≤ leftNormalizedWassersteinDeparture P Y C := by
  rw [leftNormalizedWassersteinDeparture_def]
  exact div_nonneg
    (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ abs_nonneg _)
    (le_max_of_le_right (setIntegral_nonneg measurableSet_Ioi fun z _ ↦
      leftIndepSurvival_nonneg P Y C z))

private lemma leftCensoredWeight_le_one {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (C : Fin n → Ω → ℝ) (y : ℝ) : leftCensoredWeight P C y ≤ 1 := by
  rw [leftCensoredWeight_def]
  exact Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (survivalFun_le_one (P.map (C j)) y))
    (fun j _ ↦ sub_le_self 1 (survivalFun_nonneg (P.map (C j)) y))

private lemma integrable_id_leftReweightedMeasure {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} (hmeasY : Measurable Y)
    (hintY : Integrable Y P) (hpos : 0 < ∫ ω, leftCensoredWeight P C (Y ω) ∂P) :
    Integrable id (leftReweightedMeasure P Y C) := by
  have hw_meas : Measurable fun ω ↦ ENNReal.ofReal (leftCensoredWeight P C (Y ω)) :=
    ((measurable_leftCensoredWeight P C).comp hmeasY).ennreal_ofReal
  have hasm : AEStronglyMeasurable
      (fun ω ↦ (ENNReal.ofReal (leftCensoredWeight P C (Y ω))).toReal • (id ∘ Y) ω) P :=
    (((measurable_leftCensoredWeight P C).comp
      hmeasY).ennreal_ofReal.ennreal_toReal).aestronglyMeasurable.smul hintY.aestronglyMeasurable
  rw [leftReweightedMeasure_def,
    integrable_smul_measure (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hpos).ne'),
    integrable_map_measure aestronglyMeasurable_id hmeasY.aemeasurable,
    integrable_withDensity_iff_integrable_smul' hw_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hintY.mono hasm (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Function.comp_apply, id_eq]
  rw [smul_eq_mul, ENNReal.toReal_ofReal (leftCensoredWeight_nonneg P C (Y ω)),
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (leftCensoredWeight_nonneg P C (Y ω))]
  exact mul_le_of_le_one_left (abs_nonneg (Y ω)) (leftCensoredWeight_le_one P C (Y ω))

private lemma integrable_leftCensoredTime {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} (hmeasY : Measurable Y)
    (hmeasC : ∀ j, Measurable (C j)) (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω) (hintY : Integrable Y P)
    (hintC : ∀ j, Integrable (C j) P) : Integrable (leftCensoredTime Y C) P := by
  have hsum_int : Integrable (fun ω ↦ ∑ j : Fin n, C j ω) P := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hintC a).add ih
  refine (hintY.add hsum_int).mono'
    (measurable_leftCensoredTime hmeasY hmeasC).aestronglyMeasurable ?_
  filter_upwards [hnnY, ae_all_iff.mpr hnnC] with ω hY hC
  have hZnn : 0 ≤ leftCensoredTime Y C ω := kthOrderStat_nonneg (Fin.cases hY hC) (n + 1)
  rw [Real.norm_of_nonneg hZnn, leftCensoredTime_le_iff]
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hC j), fun j ↦ ?_⟩
  exact le_add_of_nonneg_of_le hY (Finset.single_le_sum (fun i _ ↦ hC i) (Finset.mem_univ j))

private lemma integrableOn_leftIndepSurvival_Ioi {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω)
    (hintY : Integrable Y P) (hintC : ∀ j, Integrable (C j) P) :
    IntegrableOn (fun z : ℝ ↦
      1 - (1 - survivalFun (P.map Y) z) *
        ∏ j : Fin n, (1 - survivalFun (P.map (C j)) z)) (Set.Ioi 0) := by
  have heq : (fun z : ℝ ↦
      1 - (1 - survivalFun (P.map Y) z) *
        ∏ j : Fin n, (1 - survivalFun (P.map (C j)) z)) =
      survivalFun (P.map (leftCensoredTime Y C)) :=
    funext fun z ↦ (survivalFun_map_leftCensoredTime hmeasY hmeasC hindep z).symm
  rw [heq]
  exact integrableOn_survivalFun_Ioi_zero
    ((integrable_map_measure aestronglyMeasurable_id
      (measurable_leftCensoredTime hmeasY hmeasC).aemeasurable).mpr
      (integrable_leftCensoredTime hmeasY hmeasC hnnY hnnC hintY hintC))

/-- Sharp universal upper bound `leftNormalizedWassersteinDeparture P Y C ≤ 2` via the triangle
inequality $|S^*(z) - S_Z(z)| \le S^*(z) + S_Z(z)$ and the tail-integral identity for
nonnegative laws. -/
theorem leftNormalizedWassersteinDeparture_le_two {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω)
    (hintY : Integrable Y P) (hintC : ∀ j, Integrable (C j) P)
    (hpos : 0 < ∫ ω, leftCensoredWeight P C (Y ω) ∂P) :
    leftNormalizedWassersteinDeparture P Y C ≤ 2 := by
  rw [leftNormalizedWassersteinDeparture_def]
  let S₁ : ℝ → ℝ := survivalFun (leftReweightedMeasure P Y C)
  let S₂ : ℝ → ℝ := fun z ↦
    1 - (1 - survivalFun (P.map Y) z) * ∏ j : Fin n, (1 - survivalFun (P.map (C j)) z)
  let D : ℝ := max (∫ y, y ∂(leftReweightedMeasure P Y C)) (∫ z in Set.Ioi (0 : ℝ), S₂ z)
  have hleD : ∫ z in Set.Ioi (0 : ℝ), S₂ z ≤ D := le_max_right _ _
  have hD_nonneg : 0 ≤ D := le_trans
    (setIntegral_nonneg measurableSet_Ioi fun z _ ↦ leftIndepSurvival_nonneg P Y C z) hleD
  rcases hD_nonneg.eq_or_lt with hD0 | hDpos
  · change (∫ z in Set.Ioi (0 : ℝ), |S₁ z - S₂ z|) / D ≤ 2
    rw [← hD0, div_zero]
    norm_num
  · have instRew : IsProbabilityMeasure (leftReweightedMeasure P Y C) :=
      isProbabilityMeasure_leftReweightedMeasure hmeasY hpos
    have hint_id_rew : Integrable id (leftReweightedMeasure P Y C) :=
      integrable_id_leftReweightedMeasure hmeasY hintY hpos
    have hS1_int : IntegrableOn S₁ (Set.Ioi 0) :=
      integrableOn_survivalFun_Ioi_zero hint_id_rew
    have hS2_int : IntegrableOn S₂ (Set.Ioi 0) :=
      integrableOn_leftIndepSurvival_Ioi hmeasY hmeasC hindep hnnY hnnC hintY hintC
    have hS1_eq : ∫ z in Set.Ioi (0 : ℝ), S₁ z = ∫ y, y ∂(leftReweightedMeasure P Y C) :=
      integral_survivalFun_Ioi_zero_eq_integral (leftReweightedMeasure_Iio_zero hmeasY hnnY)
        hint_id_rew
    have hnum_le : ∫ z in Set.Ioi (0 : ℝ), |S₁ z - S₂ z| ≤ 2 * D := by
      calc ∫ z in Set.Ioi (0 : ℝ), |S₁ z - S₂ z|
          ≤ ∫ z in Set.Ioi (0 : ℝ), (S₁ z + S₂ z) := by
            refine setIntegral_mono_on (hS1_int.sub hS2_int).norm (hS1_int.add hS2_int)
              measurableSet_Ioi fun z _ ↦ ?_
            have h1 : 0 ≤ S₁ z := survivalFun_nonneg (leftReweightedMeasure P Y C) z
            have h2 : 0 ≤ S₂ z := leftIndepSurvival_nonneg P Y C z
            exact abs_le.mpr ⟨by linarith, by linarith⟩
        _ = (∫ z in Set.Ioi (0 : ℝ), S₁ z) + (∫ z in Set.Ioi (0 : ℝ), S₂ z) :=
            integral_add hS1_int hS2_int
        _ = (∫ y, y ∂(leftReweightedMeasure P Y C)) + (∫ z in Set.Ioi (0 : ℝ), S₂ z) := by
            rw [hS1_eq]
        _ ≤ D + D := add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * D := by ring
    exact (div_le_iff₀ hDpos).mpr hnum_le

/-- Counterexample refuting the upper bound $W_d^* \le 1$ in Subsection 4.3 (`main.tex`,
line 1813): for $n = 1$, $Y \sim \frac{9}{10}\delta_1 + \frac{1}{10}\delta_{10}$, and
$C_1 \sim \frac{9}{10}\delta_2 + \frac{1}{10}\delta_{100}$, $W_d^* = 387 / 313 > 1$. -/
theorem erratum_sec43_leftNormalizedWassersteinDeparture_gt_one :
    let μY : Measure ℝ :=
      (9 / 10 : ℝ≥0∞) • Measure.dirac 1 + (1 / 10 : ℝ≥0∞) • Measure.dirac 10
    let μC : Measure ℝ :=
      (9 / 10 : ℝ≥0∞) • Measure.dirac 2 + (1 / 10 : ℝ≥0∞) • Measure.dirac 100
    let P : Measure (ℝ × ℝ) := μY.prod μC
    let Y : ℝ × ℝ → ℝ := Prod.fst
    let C : Fin 1 → ℝ × ℝ → ℝ := fun _ ↦ Prod.snd
    IsProbabilityMeasure P ∧
      leftNormalizedWassersteinDeparture P Y C = 387 / 313 ∧
      1 < leftNormalizedWassersteinDeparture P Y C := by
  intro μY μC P Y C
  have hp9 : (9 / 10 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hp1 : (1 / 10 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hsum : (9 / 10 : ℝ≥0∞).toReal + (1 / 10 : ℝ≥0∞).toReal = 1 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_div]; norm_num
  have instY : IsProbabilityMeasure μY := isProbabilityMeasure_two_dirac hp9 hp1 hsum 1 10
  have instC : IsProbabilityMeasure μC := isProbabilityMeasure_two_dirac hp9 hp1 hsum 2 100
  have instP : IsProbabilityMeasure P := inferInstance
  have hmapY : P.map Y = μY := measurePreserving_fst.map_eq
  have hmapC : P.map (C 0) = μC := measurePreserving_snd.map_eq
  have hSC : ∀ z : ℝ, survivalFun (P.map (C 0)) z =
      (if z < 2 then 9 / 10 else 0) + (if z < 100 then 1 / 10 else 0) := fun z ↦ by
    rw [hmapC, survivalFun_two_dirac hp9 hp1 hsum 2 100 z, ENNReal.toReal_div, ENNReal.toReal_div]
    norm_num
  have hW : ∀ y : ℝ, leftCensoredWeight P C y =
      1 - ((if y < 2 then 9 / 10 else 0) + (if y < 100 then 1 / 10 else 0)) := fun y ↦ by
    rw [leftCensoredWeight_one, hSC y]
  have hintW : ∫ y, leftCensoredWeight P C y ∂(P.map Y) = 9 / 100 := by
    rw [hmapY, integral_two_dirac hp9 hp1 1 10
      (measurable_leftCensoredWeight P C).stronglyMeasurable,
      hW 1, hW 10, ENNReal.toReal_div, ENNReal.toReal_div]
    norm_num
  have hintYW : ∫ y, y * leftCensoredWeight P C y ∂(P.map Y) = 9 / 10 := by
    rw [hmapY, integral_two_dirac (g := fun y ↦ y * leftCensoredWeight P C y) hp9 hp1 1 10
      (measurable_id.mul (measurable_leftCensoredWeight P C)).stronglyMeasurable,
      hW 1, hW 10, ENNReal.toReal_div, ENNReal.toReal_div]
    norm_num
  have hposW : 0 < ∫ ω, leftCensoredWeight P C (Y ω) ∂P := by
    rw [← integral_map measurable_fst.aemeasurable
      (measurable_leftCensoredWeight P C).aestronglyMeasurable, hintW]
    norm_num
  have hmean_rew : ∫ y, y ∂(leftReweightedMeasure P Y C) = 10 := by
    rw [integral_id_leftReweightedMeasure_eq_div measurable_fst hposW, hintYW, hintW]
    norm_num
  have hS_rew : ∀ z : ℝ, survivalFun (leftReweightedMeasure P Y C) z =
      if z < 10 then 1 else 0 := fun z ↦ by
    rw [survivalFun_leftReweightedMeasure_eq_setIntegral_map_div measurable_fst hposW z, hintW,
      hmapY, ← integral_indicator measurableSet_Ioi]
    have hmeas_ind : Measurable fun y : ℝ ↦ (Set.Ioi z).indicator (leftCensoredWeight P C) y :=
      (measurable_leftCensoredWeight P C).indicator measurableSet_Ioi
    rw [integral_two_dirac hp9 hp1 1 10 hmeas_ind.stronglyMeasurable,
      ENNReal.toReal_div, ENNReal.toReal_div]
    by_cases hz : z < 10
    · have h10 : (10 : ℝ) ∈ Set.Ioi z := hz
      rw [ite_eq_left hz, Set.indicator_of_mem h10, hW 10]
      by_cases hz1 : z < 1
      · simp only [Set.mem_Ioi, hz1, Set.indicator_of_mem]
        rw [hW 1]; norm_num
      · simp only [Set.mem_Ioi, hz1, Set.indicator_of_notMem, not_false_eq_true,
          mul_zero, zero_add]
        norm_num
    · have h1 : (1 : ℝ) ∉ Set.Ioi z := fun hlt ↦ hz (lt_trans hlt (by norm_num))
      have h10 : (10 : ℝ) ∉ Set.Ioi z := hz
      rw [ite_eq_right hz, Set.indicator_of_notMem h1, Set.indicator_of_notMem h10]
      norm_num
  have hSY : ∀ z : ℝ, survivalFun (P.map Y) z =
      (if z < 1 then 9 / 10 else 0) + (if z < 10 then 1 / 10 else 0) := fun z ↦ by
    rw [hmapY, survivalFun_two_dirac hp9 hp1 hsum 1 10 z, ENNReal.toReal_div, ENNReal.toReal_div]
    norm_num
  let g_den : ℝ → ℝ := fun z ↦
    1 - (1 - survivalFun (P.map Y) z) * ∏ j : Fin 1, (1 - survivalFun (P.map (C j)) z)
  let g_num : ℝ → ℝ := fun z ↦ |survivalFun (leftReweightedMeasure P Y C) z - g_den z|
  have hden_02 : ∀ z ∈ Set.Ioo (0 : ℝ) 2, g_den z = 1 := fun z hz ↦ by
    dsimp only [g_den]; rw [Fin.prod_univ_one, hSC z]
    have h2 : z < 2 := hz.2; have h100 : z < 100 := by linarith
    simp [h2, h100]; norm_num
  have hden_210 : ∀ z ∈ Set.Ioo (2 : ℝ) 10, g_den z = 19 / 100 := fun z hz ↦ by
    dsimp only [g_den]; rw [Fin.prod_univ_one, hSY z, hSC z]
    have h1 : ¬ z < 1 := not_lt.mpr (by linarith [hz.1]); have h10 : z < 10 := hz.2
    have h2 : ¬ z < 2 := not_lt.mpr hz.1.le; have h100 : z < 100 := by linarith
    simp [h1, h10, h2, h100]; norm_num
  have hden_10100 : ∀ z ∈ Set.Ioo (10 : ℝ) 100, g_den z = 1 / 10 := fun z hz ↦ by
    dsimp only [g_den]; rw [Fin.prod_univ_one, hSY z, hSC z]
    have h1 : ¬ z < 1 := not_lt.mpr (by linarith [hz.1]); have h10 : ¬ z < 10 := not_lt.mpr hz.1.le
    have h2 : ¬ z < 2 := not_lt.mpr (by linarith [hz.1]); have h100 : z < 100 := hz.2
    simp [h1, h10, h2, h100]
  have hden_gt100 : ∀ z > (100 : ℝ), g_den z = 0 := fun z hz ↦ by
    dsimp only [g_den]; rw [Fin.prod_univ_one, hSY z, hSC z]
    have h1 : ¬ z < 1 := not_lt.mpr (by linarith); have h10 : ¬ z < 10 := not_lt.mpr (by linarith)
    have h2 : ¬ z < 2 := not_lt.mpr (by linarith); have h100 : ¬ z < 100 := not_lt.mpr hz.le
    simp [h1, h10, h2, h100]
  have hv_den : ∫ z in Set.Ioi (0 : ℝ), g_den z = 313 / 25 := by
    rw [setIntegral_Ioi_piecewise3 2 10 100 (by norm_num) (by norm_num) (by norm_num)
      hden_02 hden_210 hden_10100 hden_gt100]
    norm_num
  have hv_num : ∫ z in Set.Ioi (0 : ℝ), g_num z = 387 / 25 := by
    rw [setIntegral_Ioi_piecewise3 2 10 100 (by norm_num) (by norm_num) (by norm_num)
      (fun z hz ↦ by
        dsimp only [g_num]; rw [hS_rew z, ite_eq_left (by linarith [hz.2]), hden_02 z hz])
      (fun z hz ↦ by dsimp only [g_num]; rw [hS_rew z, ite_eq_left hz.2, hden_210 z hz])
      (fun z hz ↦ by
        dsimp only [g_num]
        rw [hS_rew z, ite_eq_right (not_lt.mpr hz.1.le), hden_10100 z hz])
      (fun z hz ↦ by
        dsimp only [g_num]
        rw [hS_rew z, ite_eq_right (not_lt.mpr (by linarith)), hden_gt100 z hz]; simp)]
    norm_num
  have hval : leftNormalizedWassersteinDeparture P Y C = 387 / 313 := by
    rw [leftNormalizedWassersteinDeparture_def]
    change (∫ z in Set.Ioi (0 : ℝ), g_num z) /
      max (∫ y, y ∂(leftReweightedMeasure P Y C)) (∫ z in Set.Ioi (0 : ℝ), g_den z) = 387 / 313
    rw [hv_num, hmean_rew, hv_den]
    norm_num
  exact ⟨instP, hval, by linarith⟩

/-- Vanishing of `leftKolmogorovDeparture P Y C` holds if and only if the reweighted survival
function agrees with $1 - (1 - S_Y(z))\prod_{j=1}^n (1 - S_{C_j}(z))$ everywhere on $[0, \infty)$.
-/
theorem leftKolmogorovDeparture_eq_zero_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) :
    leftKolmogorovDeparture P Y C = 0 ↔
      ∀ z ≥ 0, survivalFun (leftReweightedMeasure P Y C) z =
        1 - (1 - survivalFun (P.map Y) z) * ∏ j : Fin n, (1 - survivalFun (P.map (C j)) z) := by
  constructor
  · intro hK z hz
    have hle : |survivalFun (leftReweightedMeasure P Y C) z -
        (1 - (1 - survivalFun (P.map Y) z) *
          ∏ j : Fin n, (1 - survivalFun (P.map (C j)) z))| ≤ 0 := by
      rw [← hK]
      exact le_csSup (bddAbove_leftKolmogorovDeparture P Y C) ⟨⟨z, hz⟩, rfl⟩
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  · intro hall
    refine le_antisymm ?_ (leftKolmogorovDeparture_nonneg P Y C)
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨z, rfl⟩
    dsimp only
    rw [hall z.1 z.2, sub_self, abs_zero]

/-- Under mutual independence and a.e. nonnegativity, `leftKolmogorovDeparture P Y C = 0` is
equivalent to independence of `leftCensoredTime Y C` and `leftCensoredIndicator Y C`. -/
theorem leftKolmogorovDeparture_eq_zero_iff_indepFun {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω)
    (hpos : 0 < ∫ ω, leftCensoredWeight P C (Y ω) ∂P) :
    leftKolmogorovDeparture P Y C = 0 ↔
      IndepFun (leftCensoredTime Y C) (leftCensoredIndicator Y C) P :=
  (leftKolmogorovDeparture_eq_zero_iff P Y C).trans
    (survivalFun_leftReweightedMeasure_eq_iff_indepFun hmeasY hmeasC hindep hnnY hnnC hpos)

/-- Vanishing of `leftKolmogorovDeparture P Y C` implies vanishing of
`leftNormalizedWassersteinDeparture P Y C`. -/
theorem leftKolmogorovDeparture_eq_zero_imp_leftNormalizedWassersteinDeparture_eq_zero
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
    (hK : leftKolmogorovDeparture P Y C = 0) :
    leftNormalizedWassersteinDeparture P Y C = 0 := by
  have hall := (leftKolmogorovDeparture_eq_zero_iff P Y C).mp hK
  rw [leftNormalizedWassersteinDeparture_def]
  have hnum : ∫ z in Set.Ioi (0 : ℝ),
      |survivalFun (leftReweightedMeasure P Y C) z -
        (1 - (1 - survivalFun (P.map Y) z) *
          ∏ j : Fin n, (1 - survivalFun (P.map (C j)) z))| = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by rw [hall z hz.le, sub_self, abs_zero]
  rw [hnum, zero_div]

/-- Under mutual independence, a.e. nonnegativity, and integrability of `Y` and `C j`,
`leftNormalizedWassersteinDeparture P Y C = 0` is equivalent to independence of
`leftCensoredTime Y C` and `leftCensoredIndicator Y C`. -/
theorem leftNormalizedWassersteinDeparture_eq_zero_iff_indepFun {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω)
    (hintY : Integrable Y P) (hintC : ∀ j, Integrable (C j) P)
    (hpos : 0 < ∫ ω, leftCensoredWeight P C (Y ω) ∂P) :
    leftNormalizedWassersteinDeparture P Y C = 0 ↔
      IndepFun (leftCensoredTime Y C) (leftCensoredIndicator Y C) P := by
  refine ⟨fun hW ↦ ?_, fun hInd ↦
    leftKolmogorovDeparture_eq_zero_imp_leftNormalizedWassersteinDeparture_eq_zero
      ((leftKolmogorovDeparture_eq_zero_iff_indepFun hmeasY hmeasC hindep hnnY hnnC hpos).mpr hInd)⟩
  let S₁ : ℝ → ℝ := survivalFun (leftReweightedMeasure P Y C)
  let S₂ : ℝ → ℝ := fun z ↦
    1 - (1 - survivalFun (P.map Y) z) * ∏ j : Fin n, (1 - survivalFun (P.map (C j)) z)
  let D : ℝ := max (∫ y, y ∂(leftReweightedMeasure P Y C)) (∫ z in Set.Ioi (0 : ℝ), S₂ z)
  have hS2_rc : ∀ z ≥ 0, ContinuousWithinAt S₂ (Set.Ici z) z := fun z _ ↦
    continuousWithinAt_const.sub
      ((continuousWithinAt_const.sub (rightContinuous_survivalFun _ z)).mul
        (continuousWithinAt_finset_prod _ _ fun j _ ↦
          continuousWithinAt_const.sub (rightContinuous_survivalFun _ z)))
  have hleD : ∫ z in Set.Ioi (0 : ℝ), S₂ z ≤ D := le_max_right _ _
  have hD_nonneg : 0 ≤ D := le_trans
    (setIntegral_nonneg measurableSet_Ioi fun z _ ↦ leftIndepSurvival_nonneg P Y C z) hleD
  rcases hD_nonneg.eq_or_lt with hD0 | hDpos
  · have hS2_int0 : ∫ z in Set.Ioi (0 : ℝ), S₂ z = 0 :=
      le_antisymm (hD0 ▸ hleD)
        (setIntegral_nonneg measurableSet_Ioi fun z _ ↦ leftIndepSurvival_nonneg P Y C z)
    have hae_S2 : S₂ =ᵐ[volume.restrict (Set.Ioi 0)] fun _ ↦ (0 : ℝ) :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun z ↦ leftIndepSurvival_nonneg P Y C z)
        (integrableOn_leftIndepSurvival_Ioi hmeasY hmeasC hindep hnnY hnnC hintY hintC)).mp hS2_int0
    have hS2_zero : S₂ 0 = 0 :=
      eq_on_Ici_zero_of_ae_eq_Ioi_zero hS2_rc (fun _ _ ↦ continuousWithinAt_const) hae_S2 0 le_rfl
    have hZ_null : (P.map (leftCensoredTime Y C)) (Set.Ioi 0) = 0 := by
      have hS_Z0 : survivalFun (P.map (leftCensoredTime Y C)) 0 = 0 := by
        rw [survivalFun_map_leftCensoredTime hmeasY hmeasC hindep 0]; exact hS2_zero
      rw [survivalFun_eq_measureReal_Ioi, measureReal_def, ENNReal.toReal_eq_zero_iff] at hS_Z0
      exact hS_Z0.resolve_right (measure_ne_top _ _)
    have hZ_iio : (P.map (leftCensoredTime Y C)) (Set.Iio 0) = 0 :=
      map_kthOrderStat_Iio_zero (Fin.forall_fin_succ.mpr ⟨hmeasY, hmeasC⟩)
        (Fin.forall_fin_succ.mpr ⟨hnnY, hnnC⟩) (n + 1)
    have hZ_ae0 : leftCensoredTime Y C =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      have hcompl : (P.map (leftCensoredTime Y C)) ({(0 : ℝ)}ᶜ) = 0 :=
        measure_mono_null (fun _ hx ↦ lt_or_gt_of_ne hx) (measure_union_null hZ_iio hZ_null)
      rw [Measure.map_apply (measurable_leftCensoredTime hmeasY hmeasC)
        (measurableSet_singleton 0).compl] at hcompl
      exact eventuallyEq_iff_exists_mem.mpr
        ⟨{ω | leftCensoredTime Y C ω = 0}, mem_ae_iff.mpr hcompl, fun _ h ↦ h⟩
    exact (indepFun_const_left (0 : ℝ) (leftCensoredIndicator Y C)).congr hZ_ae0.symm
      EventuallyEq.rfl
  · rw [leftNormalizedWassersteinDeparture_def] at hW
    change (∫ z in Set.Ioi (0 : ℝ), |S₁ z - S₂ z|) / D = 0 at hW
    have hnum_zero : ∫ z in Set.Ioi (0 : ℝ), |S₁ z - S₂ z| = 0 :=
      (div_eq_zero_iff.mp hW).resolve_right hDpos.ne'
    have instRew : IsProbabilityMeasure (leftReweightedMeasure P Y C) :=
      isProbabilityMeasure_leftReweightedMeasure hmeasY hpos
    have hS1_int : IntegrableOn S₁ (Set.Ioi 0) :=
      integrableOn_survivalFun_Ioi_zero (integrable_id_leftReweightedMeasure hmeasY hintY hpos)
    have hS2_int : IntegrableOn S₂ (Set.Ioi 0) :=
      integrableOn_leftIndepSurvival_Ioi hmeasY hmeasC hindep hnnY hnnC hintY hintC
    have hae_eq : S₁ =ᵐ[volume.restrict (Set.Ioi 0)] S₂ := by
      have hae_abs := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun _ ↦ abs_nonneg _) (hS1_int.sub hS2_int).norm).mp hnum_zero
      exact hae_abs.mono fun z hz ↦ sub_eq_zero.mp (abs_eq_zero.mp hz)
    refine (survivalFun_leftReweightedMeasure_eq_iff_indepFun hmeasY hmeasC hindep
      hnnY hnnC hpos).mp ?_
    exact eq_on_Ici_zero_of_ae_eq_Ioi_zero (fun z _ ↦ rightContinuous_survivalFun _ z)
      hS2_rc hae_eq

end LeftCensoringDeparture

end Papers.arxiv_2608_05428
