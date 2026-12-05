module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jieming Kong, Karthyek Murthy, "Multiunit
   I.I.D. Prophet Inequalities via Extreme Value Asymptotics", arXiv:2602.18756,
   https://arxiv.org/abs/2602.18756. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2602_18756.Defs
public import Papers.arxiv_2602_18756.RecursionsBasic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Distributions.OrderStatistic.Basic

/-!
# CE Recursions, Gamma Identities, and Prophet Beta Representation

Tail-integral recursions for the certainty-equivalent (CE) value function under a continuous CDF,
an atomic counterexample to the literal unqualified CE recursion (`lem:ce-recursive`), closed-form
Gamma identities, and the Beta order-statistic representation of the prophet value together with the
DP-to-prophet inequality (`arXiv:2602.18756`).

## Main declarations

- `Papers.arxiv_2602_18756.ceValue_le_mul_mean`,
  `Papers.arxiv_2602_18756.ceValue_le_mul_mean_of_le`,
  `Papers.arxiv_2602_18756.ceValue_rec_tailIntegral_of_continuous`,
  `Papers.arxiv_2602_18756.ceValue_rec_tailIntegral_Ioo_of_continuous`,
  `Papers.arxiv_2602_18756.ceValueStrict`, `Papers.arxiv_2602_18756.atomTestLaw`,
  `Papers.arxiv_2602_18756.ceValue_rec_atom_counterexample`: repaired CE recursion under
  continuous CDF and counterexample on an atomic law.
- `Papers.arxiv_2602_18756.ceSeq_eq_closed_sum`,
  `Papers.arxiv_2602_18756.sum_gamma_div_gamma_eq`: closed-form sum for `{w_k}` and Gamma
  telescoping identity.
- `Papers.arxiv_2602_18756.prophetValue_eq_sum_betaMeasure`,
  `Papers.arxiv_2602_18756.prophetValue_eq_integral_iid`,
  `Papers.arxiv_2602_18756.dpValue_le_prophetValue`: Beta representation of `prophetValue` and
  the DP-to-prophet inequality.

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2602.18756`):
- Section 3: prophet order-statistic reward.
- Section 6: CE tail-integral recursion.
- Appendix: closed-form sequences and Gamma sum identities.

## Formalization Notes

Lemma `lem:ce-recursive` in `Main.tex` omits the continuity assumption on the CDF `F` (see
`ceValue_rec_atom_counterexample` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2602_18756

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### 1. CE Recursion, Repaired `lem:ce-recursive`, and Atomic Counterexample -/

private theorem ae_nonneg_of_measure_Iio_zero {μ : Measure ℝ} (hμ0 : μ (Set.Iio 0) = 0) :
    0 ≤ᵐ[μ] (fun x : ℝ ↦ x) := by
  rw [EventuallyLE, ae_iff]
  convert hμ0 using 2
  ext x
  simp

private theorem integral_id_nonneg {μ : Measure ℝ} (hμ0 : μ (Set.Iio 0) = 0) :
    0 ≤ ∫ x : ℝ, x ∂μ :=
  integral_nonneg_of_ae (ae_nonneg_of_measure_Iio_zero hμ0)

theorem ceValue_le_mul_mean (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (t j : ℕ) :
    ceValue μ t j ≤ (t : ℝ) * ∫ x, x ∂μ := by
  have hmean : 0 ≤ ∫ x, x ∂μ := integral_id_nonneg hμ0
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
      cases j with
      | zero =>
          simp only [ceValue_zero_right]
          positivity
      | succ j =>
          rw [ceValue_succ_succ]
          dsimp only
          let q := ceThreshold μ (t + 1) (j + 1)
          have hset : ∫ x in Set.Ici q, x ∂μ ≤ ∫ x, x ∂μ :=
            setIntegral_le_integral hint (ae_nonneg_of_measure_Iio_zero hμ0)
          have hdisj : Disjoint (Set.Ici q) (Set.Iio q) :=
            Set.disjoint_iff.mpr fun _ ⟨hx1, hx2⟩ ↦ not_lt_of_ge hx1 hx2
          have hunion : Set.Ici q ∪ Set.Iio q = Set.univ := by ext x; simp
          have hpart : μ.real (Set.Ici q) + μ.real (Set.Iio q) = 1 := by
            rw [← measureReal_union hdisj measurableSet_Iio, hunion, probReal_univ]
          have hrec : μ.real (Set.Ici q) * ceValue μ t j +
              μ.real (Set.Iio q) * ceValue μ t (j + 1) ≤ (t : ℝ) * ∫ x, x ∂μ := by
            calc
              μ.real (Set.Ici q) * ceValue μ t j + μ.real (Set.Iio q) * ceValue μ t (j + 1)
                ≤ μ.real (Set.Ici q) * ((t : ℝ) * ∫ x, x ∂μ) +
                    μ.real (Set.Iio q) * ((t : ℝ) * ∫ x, x ∂μ) := by
                  gcongr
                  · exact ih j
                  · exact ih (j + 1)
              _ = (μ.real (Set.Ici q) + μ.real (Set.Iio q)) * ((t : ℝ) * ∫ x, x ∂μ) := by ring
              _ = (t : ℝ) * ∫ x, x ∂μ := by rw [hpart, one_mul]
          calc
            (∫ x in Set.Ici q, x ∂μ) + μ.real (Set.Ici q) * ceValue μ t j +
                μ.real (Set.Iio q) * ceValue μ t (j + 1)
              = (∫ x in Set.Ici q, x ∂μ) +
                  (μ.real (Set.Ici q) * ceValue μ t j +
                    μ.real (Set.Iio q) * ceValue μ t (j + 1)) := by ring
            _ ≤ (∫ x, x ∂μ) + (t : ℝ) * ∫ x, x ∂μ := add_le_add hset hrec
            _ = ((t + 1 : ℕ) : ℝ) * ∫ x, x ∂μ := by push_cast; ring

theorem ceValue_le_mul_mean_of_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) {t j : ℕ} (htj : t ≤ j) :
    ceValue μ t j ≤ (j : ℝ) * ∫ x, x ∂μ :=
  (ceValue_le_mul_mean μ hμ0 hint t j).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr htj) (integral_id_nonneg hμ0))

private theorem measure_singleton_eq_zero_of_continuous_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) (x : ℝ) : μ {x} = 0 := by
  have hScont : Continuous (survivalFun μ) := by
    have hfun : survivalFun μ = fun t ↦ 1 - cdf μ t := funext (survivalFun_def μ)
    rw [hfun]
    exact continuous_const.sub hcont
  exact (continuousAt_survivalFun_iff μ x).mp hScont.continuousAt

theorem ceValue_rec_tailIntegral_of_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (hcont : Continuous (cdf μ))
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hn2 : 2 ≤ n) :
    ceValue μ n k =
      ((k : ℝ) / n) * ceValue μ (n - 1) (k - 1) +
        (∫ u in Set.Ioi (ceThreshold μ n k), survivalFun μ u) +
        ceThreshold μ n k * ((k : ℝ) / n) +
        (1 - (k : ℝ) / n) * ceValue μ (n - 1) k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_sub_one, Nat.succ_sub_one, ceValue_succ_succ]
  dsimp only
  let q := ceThreshold μ (t + 1) (j + 1)
  let p : ℝ := 1 - ((j + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)
  have hnoatom : μ {q} = 0 := measure_singleton_eq_zero_of_continuous_cdf hcont q
  have hnoatom_real : μ.real {q} = 0 := by simp [Measure.real, hnoatom]
  have hIio_val : μ.real (Set.Iio q) = p := by
    rcases eq_or_lt_of_le hkn with hkn_eq | hkn_lt
    · have hp0 : p = 0 := by
        dsimp [p]
        have hjt : j = t := Nat.succ.inj hkn_eq
        rw [hjt, div_self (by positivity), sub_self]
      have hq0 : q = 0 := by
        dsimp [q]
        rw [ceThreshold_def]
        exact Measure.quantile_of_nonpos μ hp0.le
      rw [hp0, hq0, Measure.real, hμ0, ENNReal.toReal_zero]
    · have hp0 : 0 < p := by
        dsimp [p]
        rw [sub_pos, div_lt_one (by positivity)]
        exact_mod_cast hkn_lt
      have hp1 : p < 1 := by
        dsimp [p]
        rw [sub_lt_self_iff]
        positivity
      have hcdf_q : cdf μ q = p := by
        dsimp only [q]
        rw [ceThreshold_def]
        exact Measure.cdf_quantile μ hcont hp0 hp1
      have hIic : μ.real (Set.Iic q) = p := by rw [← cdf_eq_real, hcdf_q]
      have hsplit : Set.Iic q = Set.Iio q ∪ {q} := by ext x; simp [le_iff_lt_or_eq]
      have hdisj : Disjoint (Set.Iio q) {q} :=
        Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ ne_of_lt hx1 (Set.mem_singleton_iff.mp hx2)
      rw [hsplit, measureReal_union hdisj (measurableSet_singleton q), hnoatom_real,
        add_zero] at hIic
      exact hIic
  have hIci_val : μ.real (Set.Ici q) = ((j + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ) := by
    have hdisj : Disjoint (Set.Ici q) (Set.Iio q) :=
      Set.disjoint_iff.mpr fun _ ⟨hx1, hx2⟩ ↦ not_lt_of_ge hx1 hx2
    have hunion : Set.Ici q ∪ Set.Iio q = Set.univ := by ext x; simp
    have hpart : μ.real (Set.Ici q) + μ.real (Set.Iio q) = 1 := by
      rw [← measureReal_union hdisj measurableSet_Iio, hunion, probReal_univ]
    rw [hIio_val] at hpart
    dsimp [p] at hpart
    linarith
  have hIoi_val : μ.real (Set.Ioi q) = ((j + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ) := by
    have hsplit : Set.Ici q = Set.Ioi q ∪ {q} := by ext x; simp [le_iff_lt_or_eq, eq_comm]
    have hdisj : Disjoint (Set.Ioi q) {q} :=
      Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ ne_of_gt hx1 (Set.mem_singleton_iff.mp hx2)
    rw [← hIci_val, hsplit, measureReal_union hdisj (measurableSet_singleton q), hnoatom_real,
      add_zero]
  have hsetInt : ∫ x in Set.Ici q, x ∂μ =
      (∫ u in Set.Ioi q, survivalFun μ u) + q * (((j + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)) := by
    have hsplit : Set.Ici q = Set.Ioi q ∪ {q} := by ext x; simp [le_iff_lt_or_eq, eq_comm]
    have hdisj : Disjoint (Set.Ioi q) {q} :=
      Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ ne_of_gt hx1 (Set.mem_singleton_iff.mp hx2)
    have hint_on : IntegrableOn (fun x : ℝ ↦ x) (Set.Ioi q) μ := hint.integrableOn
    have hint_pt : IntegrableOn (fun x : ℝ ↦ x) {q} μ := hint.integrableOn
    have hIci_eq_Ioi : ∫ x in Set.Ici q, x ∂μ = ∫ x in Set.Ioi q, x ∂μ := by
      rw [hsplit, setIntegral_union hdisj (measurableSet_singleton q) hint_on hint_pt,
        setIntegral_measure_zero _ hnoatom, add_zero]
    rw [hIci_eq_Ioi, integral_survivalFun_Ioi_eq_setIntegral_sub hint q]
    have hsub : ∫ x in Set.Ioi q, x ∂μ =
        (∫ x in Set.Ioi q, (x - q) ∂μ) + ∫ _ in Set.Ioi q, q ∂μ := by
      have hint_sub : IntegrableOn (fun x : ℝ ↦ x - q) (Set.Ioi q) μ :=
        hint.integrableOn.sub integrableOn_const
      rw [← integral_add hint_sub integrableOn_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      ring
    rw [hsub, setIntegral_const, smul_eq_mul, hIoi_val, mul_comm _ q]
  rw [hsetInt, hIci_val, hIio_val]
  dsimp [p]
  ring

theorem ceValue_rec_tailIntegral_Ioo_of_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (hcont : Continuous (cdf μ))
    {xStar : ℝ} (hEnd : rightEndpoint μ = (xStar : EReal))
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hn2 : 2 ≤ n) :
    ceValue μ n k =
      ((k : ℝ) / n) * ceValue μ (n - 1) (k - 1) +
        (∫ u in Set.Ioo (ceThreshold μ n k) xStar, survivalFun μ u) +
        ceThreshold μ n k * ((k : ℝ) / n) +
        (1 - (k : ℝ) / n) * ceValue μ (n - 1) k := by
  rw [ceValue_rec_tailIntegral_of_continuous μ hμ0 hint hcont hk1 hkn hn2,
    setIntegral_survivalFun_Ioi_eq_Ioo μ hEnd]

/-- Strict-threshold (`X > q`) variant of the CE heuristic value function. -/
noncomputable def ceValueStrict (μ : Measure ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _, 0 => 0
  | t + 1, j + 1 =>
      let q := ceThreshold μ (t + 1) (j + 1)
      (∫ x in Set.Ioi q, x ∂μ) + μ.real (Set.Ioi q) * ceValueStrict μ t j +
        μ.real (Set.Iic q) * ceValueStrict μ t (j + 1)

@[simp]
theorem ceValueStrict_zero_left (μ : Measure ℝ) (j : ℕ) : ceValueStrict μ 0 j = 0 := by
  cases j <;> rfl

@[simp]
theorem ceValueStrict_zero_right (μ : Measure ℝ) (t : ℕ) : ceValueStrict μ t 0 = 0 := by
  cases t <;> rfl

theorem ceValueStrict_succ_succ (μ : Measure ℝ) (t j : ℕ) :
    ceValueStrict μ (t + 1) (j + 1) =
      let q := ceThreshold μ (t + 1) (j + 1)
      (∫ x in Set.Ioi q, x ∂μ) + μ.real (Set.Ioi q) * ceValueStrict μ t j +
        μ.real (Set.Iic q) * ceValueStrict μ t (j + 1) := by
  rfl

/-- Symmetric two-point atomic distribution `(1/2) δ₁ + (1/2) δ₂` on `{1, 2}`. -/
noncomputable def atomTestLaw : Measure ℝ :=
  (1 / 2 : ENNReal) • Measure.dirac 1 + (1 / 2 : ENNReal) • Measure.dirac 2

theorem atomTestLaw_def :
    atomTestLaw = (1 / 2 : ENNReal) • Measure.dirac 1 + (1 / 2 : ENNReal) • Measure.dirac 2 := by
  rfl

instance isProbabilityMeasure_atomTestLaw : IsProbabilityMeasure atomTestLaw := by
  refine ⟨?_⟩
  rw [atomTestLaw_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  exact ENNReal.add_halves 1

theorem atomTestLaw_Iio_zero : atomTestLaw (Set.Iio 0) = 0 := by
  rw [atomTestLaw_def]
  simp [Measure.dirac_apply' _ measurableSet_Iio]

private theorem half_ennreal_ne_top : (1 / 2 : ENNReal) ≠ ⊤ := by simp

theorem integrable_id_atomTestLaw : Integrable id atomTestLaw := by
  rw [atomTestLaw_def]
  have h1 : Integrable (id : ℝ → ℝ) ((1 / 2 : ENNReal) • Measure.dirac 1) :=
    (integrable_dirac eNorm_lt_top).smul_measure half_ennreal_ne_top
  have h2 : Integrable (id : ℝ → ℝ) ((1 / 2 : ENNReal) • Measure.dirac 2) :=
    (integrable_dirac eNorm_lt_top).smul_measure half_ennreal_ne_top
  exact h1.add_measure h2

private theorem atomTestLaw_real_eq {s : Set ℝ} (hs : MeasurableSet s) :
    atomTestLaw.real s =
      s.indicator (fun _ ↦ (1 / 2 : ℝ)) 1 + s.indicator (fun _ ↦ (1 / 2 : ℝ)) 2 := by
  rw [Measure.real, atomTestLaw_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs]
  have h1 : (1 / 2 : ENNReal) * s.indicator 1 1 ≠ ⊤ :=
    ENNReal.mul_ne_top half_ennreal_ne_top (by by_cases h : (1 : ℝ) ∈ s <;> simp [h])
  have h2 : (1 / 2 : ENNReal) * s.indicator 1 2 ≠ ⊤ :=
    ENNReal.mul_ne_top half_ennreal_ne_top (by by_cases h : (2 : ℝ) ∈ s <;> simp [h])
  rw [ENNReal.toReal_add h1 h2]
  congr 1
  · by_cases h : (1 : ℝ) ∈ s <;> simp [h]
  · by_cases h : (2 : ℝ) ∈ s <;> simp [h]

private theorem setIntegral_id_atomTestLaw {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ x in s, x ∂atomTestLaw =
      s.indicator (fun _ ↦ (1 / 2 : ℝ)) 1 + s.indicator (fun _ ↦ (1 : ℝ)) 2 := by
  rw [← integral_indicator hs, atomTestLaw_def]
  have h1 : Integrable (s.indicator (fun x : ℝ ↦ x)) ((1 / 2 : ENNReal) • Measure.dirac 1) :=
    (integrable_dirac eNorm_lt_top).smul_measure half_ennreal_ne_top
  have h2 : Integrable (s.indicator (fun x : ℝ ↦ x)) ((1 / 2 : ENNReal) • Measure.dirac 2) :=
    (integrable_dirac eNorm_lt_top).smul_measure half_ennreal_ne_top
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac (s.indicator (fun x : ℝ ↦ x)) 1,
    integral_dirac (s.indicator (fun x : ℝ ↦ x)) 2, smul_eq_mul, smul_eq_mul]
  have hhalf : (1 / 2 : ENNReal).toReal = 1 / 2 := by simp
  rw [hhalf]
  by_cases ha : (1 : ℝ) ∈ s <;> by_cases hb : (2 : ℝ) ∈ s <;> simp [ha, hb]

private theorem cdf_atomTestLaw (x : ℝ) :
    cdf atomTestLaw x =
      (if (1 : ℝ) ≤ x then (1 / 2 : ℝ) else 0) + (if (2 : ℝ) ≤ x then (1 / 2 : ℝ) else 0) := by
  rw [cdf_eq_real, atomTestLaw_real_eq measurableSet_Iic]
  simp [Set.indicator_apply]

private theorem quantile_atomTestLaw_eq {p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hle : p ≤ cdf atomTestLaw a) (hlt : ∀ x < a, cdf atomTestLaw x < p) :
    atomTestLaw.quantile p = a := by
  refine le_antisymm ((Measure.quantile_le_iff atomTestLaw hp0 hp1).mpr hle) ?_
  by_contra hlt_q
  rw [not_le] at hlt_q
  exact absurd (Measure.le_cdf_quantile atomTestLaw hp1) (not_le.mpr (hlt _ hlt_q))

theorem ceValue_rec_atom_counterexample :
    (ceValue atomTestLaw 3 1 ≠
      ((1 : ℝ) / 3) * ceValue atomTestLaw 2 0 +
        (∫ u in Set.Ioi (ceThreshold atomTestLaw 3 1), survivalFun atomTestLaw u) +
        ceThreshold atomTestLaw 3 1 * ((1 : ℝ) / 3) +
        (1 - (1 : ℝ) / 3) * ceValue atomTestLaw 2 1) ∧
    (ceValueStrict atomTestLaw 3 1 ≠
      ((1 : ℝ) / 3) * ceValueStrict atomTestLaw 2 0 +
        (∫ u in Set.Ioi (ceThreshold atomTestLaw 3 1), survivalFun atomTestLaw u) +
        ceThreshold atomTestLaw 3 1 * ((1 : ℝ) / 3) +
        (1 - (1 : ℝ) / 3) * ceValueStrict atomTestLaw 2 1) := by
  have hq11 : ceThreshold atomTestLaw 1 1 = 0 := by
    rw [ceThreshold_def]
    exact Measure.quantile_of_nonpos atomTestLaw (by norm_num)
  have hq21 : ceThreshold atomTestLaw 2 1 = 1 := by
    rw [ceThreshold_def]
    refine quantile_atomTestLaw_eq (by norm_num) (by norm_num) ?_ ?_
    · rw [cdf_atomTestLaw]; norm_num
    · intro x hx
      rw [cdf_atomTestLaw]
      have h1 : ¬ ((1 : ℝ) ≤ x) := not_le.mpr hx
      have h2 : ¬ ((2 : ℝ) ≤ x) := not_le.mpr (by linarith)
      simp [h1, h2]; norm_num
  have hq31 : ceThreshold atomTestLaw 3 1 = 2 := by
    rw [ceThreshold_def]
    refine quantile_atomTestLaw_eq (by norm_num) (by norm_num) ?_ ?_
    · rw [cdf_atomTestLaw]; norm_num
    · intro x hx
      rw [cdf_atomTestLaw]
      have h2 : ¬ ((2 : ℝ) ≤ x) := not_le.mpr hx
      by_cases h1 : (1 : ℝ) ≤ x <;> simp [h1, h2] <;> norm_num
  have hce11 : ceValue atomTestLaw 1 1 = 3 / 2 := by
    rw [ceValue_succ_succ]
    dsimp only
    rw [hq11, ceValue_zero_left, ceValue_zero_left, mul_zero, mul_zero, add_zero, add_zero,
      setIntegral_id_atomTestLaw measurableSet_Ici]
    norm_num
  have hce21 : ceValue atomTestLaw 2 1 = 3 / 2 := by
    rw [ceValue_succ_succ]
    dsimp only
    rw [hq21, ceValue_zero_right, mul_zero, add_zero,
      setIntegral_id_atomTestLaw measurableSet_Ici,
      atomTestLaw_real_eq measurableSet_Iio]
    norm_num
  have hce31 : ceValue atomTestLaw 3 1 = 7 / 4 := by
    rw [ceValue_succ_succ]
    dsimp only
    rw [hq31, ceValue_zero_right, mul_zero, add_zero, hce21,
      setIntegral_id_atomTestLaw measurableSet_Ici,
      atomTestLaw_real_eq measurableSet_Iio]
    norm_num
  have hstr11 : ceValueStrict atomTestLaw 1 1 = 3 / 2 := by
    rw [ceValueStrict_succ_succ]
    dsimp only
    rw [hq11, ceValueStrict_zero_left, ceValueStrict_zero_left, mul_zero, mul_zero, add_zero,
      add_zero, setIntegral_id_atomTestLaw measurableSet_Ioi]
    norm_num
  have hstr21 : ceValueStrict atomTestLaw 2 1 = 7 / 4 := by
    rw [ceValueStrict_succ_succ]
    dsimp only
    rw [hq21, ceValueStrict_zero_right, mul_zero, add_zero, hstr11,
      setIntegral_id_atomTestLaw measurableSet_Ioi,
      atomTestLaw_real_eq measurableSet_Iic]
    norm_num
  have hstr31 : ceValueStrict atomTestLaw 3 1 = 7 / 4 := by
    rw [ceValueStrict_succ_succ]
    dsimp only
    rw [hq31, ceValueStrict_zero_right, mul_zero, add_zero, hstr21,
      setIntegral_id_atomTestLaw measurableSet_Ioi,
      atomTestLaw_real_eq measurableSet_Iic]
    norm_num
  have htail : ∫ u in Set.Ioi (ceThreshold atomTestLaw 3 1), survivalFun atomTestLaw u = 0 := by
    rw [hq31]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
    rw [Set.mem_Ioi] at hu
    rw [survivalFun_def, cdf_atomTestLaw]
    have h1 : (1 : ℝ) ≤ u := by linarith
    have h2 : (2 : ℝ) ≤ u := hu.le
    simp [h1, h2]
    norm_num
  constructor
  · rw [hce31, hce21, ceValue_zero_right, htail, hq31]
    norm_num
  · rw [hstr31, hstr21, ceValueStrict_zero_right, htail, hq31]
    norm_num

/-! ### 2. Closed-Form Gamma and Sequence Identities -/

theorem ceSeq_eq_closed_sum {γ : ℝ} (hγ : γ ∈ Set.Ioo (-1) 1) {k : ℕ} (hk : 1 ≤ k) :
    ceSeq γ k =
      (1 - γ)⁻¹ * (Real.Gamma (k + 1) / Real.Gamma (k + 1 + γ)) *
        ∑ r ∈ Finset.Icc 1 k,
          (Real.Gamma (r + γ) / Real.Gamma (r + 1)) * (r : ℝ) ^ (1 - γ) := by
  rcases hγ with ⟨hγ_lo, hγ_hi⟩
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_hi
  induction k, hk using Nat.le_induction with
  | base =>
      rw [ceSeq_one, Finset.Icc_self, Finset.sum_singleton]
      simp only [Nat.cast_one, Real.one_rpow, mul_one]
      have hG1γ : 0 < Real.Gamma (1 + γ) := Real.Gamma_pos_of_pos (by linarith)
      have hG2γ : Real.Gamma (2 + γ) = (1 + γ) * Real.Gamma (1 + γ) := by
        have := Real.Gamma_add_one (by linarith : 1 + γ ≠ 0)
        rwa [show 1 + γ + 1 = 2 + γ by ring] at this
      have hG2 : Real.Gamma 2 = 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
          mul_one]
      rw [show (1 : ℝ) + 1 = 2 by norm_num, hG2γ, hG2]
      have h1γ_add : 1 + γ ≠ 0 := by linarith
      have h1γ2 : 1 - γ ^ 2 ≠ 0 := by nlinarith
      field_simp [h1γ.ne', h1γ_add, h1γ2, hG1γ.ne']
      ring
  | succ m hm ih =>
      rw [ceSeq_succ, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      push_cast
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hmγ_pos : (0 : ℝ) < (m : ℝ) + 1 + γ := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have hGm1 : 0 < Real.Gamma ((m : ℝ) + 1) := Real.Gamma_pos_of_pos hm_pos
      have hGm1γ : 0 < Real.Gamma ((m : ℝ) + 1 + γ) := Real.Gamma_pos_of_pos hmγ_pos
      have hGm2 : Real.Gamma ((m : ℝ) + 1 + 1) =
          ((m : ℝ) + 1) * Real.Gamma ((m : ℝ) + 1) := Real.Gamma_add_one hm_pos.ne'
      have hGm2γ : Real.Gamma ((m : ℝ) + 1 + 1 + γ) =
          ((m : ℝ) + 1 + γ) * Real.Gamma ((m : ℝ) + 1 + γ) := by
        rw [show (m : ℝ) + 1 + 1 + γ = ((m : ℝ) + 1 + γ) + 1 by ring]
        exact Real.Gamma_add_one hmγ_pos.ne'
      rw [hGm2, hGm2γ]
      field_simp [h1γ.ne', hm_pos.ne', hmγ_pos.ne', hGm1.ne', hGm1γ.ne']

theorem sum_gamma_div_gamma_eq {γ : ℝ} (hγ : γ < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∑ r ∈ Finset.Icc 1 k, Real.Gamma (r - γ) / Real.Gamma r =
      Real.Gamma (k + 1 - γ) / ((1 - γ) * Real.Gamma k) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  induction k, hk using Nat.le_induction with
  | base =>
      rw [Finset.Icc_self, Finset.sum_singleton]
      simp only [Nat.cast_one]
      have hG2γ : Real.Gamma (1 + 1 - γ) = (1 - γ) * Real.Gamma (1 - γ) := by
        rw [show (1 : ℝ) + 1 - γ = (1 - γ) + 1 by ring, Real.Gamma_add_one h1γ.ne']
      rw [hG2γ, Real.Gamma_one, mul_one, div_one, mul_div_cancel_left₀ _ h1γ.ne']
  | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
      push_cast
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hm1γ_pos : (0 : ℝ) < (m : ℝ) + 1 - γ := by linarith
      have hGm : 0 < Real.Gamma (m : ℝ) := Real.Gamma_pos_of_pos hm_pos
      have hGm1 : Real.Gamma ((m : ℝ) + 1) = (m : ℝ) * Real.Gamma (m : ℝ) :=
        Real.Gamma_add_one hm_pos.ne'
      have hGm2γ : Real.Gamma ((m : ℝ) + 1 + 1 - γ) =
          ((m : ℝ) + 1 - γ) * Real.Gamma ((m : ℝ) + 1 - γ) := by
        rw [show (m : ℝ) + 1 + 1 - γ = ((m : ℝ) + 1 - γ) + 1 by ring]
        exact Real.Gamma_add_one hm1γ_pos.ne'
      rw [hGm1, hGm2γ]
      field_simp [h1γ.ne', hm_pos.ne', hGm.ne']
      ring

/-! ### 3. Prophet Beta Representation and DP-to-Prophet Bound -/

private theorem integrable_orderStatistic_pi (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {n : ℕ} (idx : Fin n) :
    Integrable (TauCeti.orderStatistic idx) (Measure.pi fun _ : Fin n ↦ μ) := by
  have hdom : Integrable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, |x i|)
      (Measure.pi fun _ : Fin n ↦ μ) := by
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    exact (measurePreserving_eval (fun _ : Fin n ↦ μ) i).integrable_comp_of_integrable hint.abs
  refine hdom.mono' (TauCeti.measurable_orderStatistic idx).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [TauCeti.orderStatistic_def, Real.norm_eq_abs]
  exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (x i)) (Finset.mem_univ _)

private theorem integrable_prophetSampleSum_pi (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (n k : ℕ) :
    Integrable (prophetSampleSum n k) (Measure.pi fun _ : Fin n ↦ μ) := by
  have hfun : prophetSampleSum n k = fun x : Fin n → ℝ ↦
      ∑ j : Fin (min k n), TauCeti.orderStatistic ⟨n - 1 - j, by have := j.isLt; omega⟩ x := by
    ext x; exact prophetSampleSum_def n k x
  rw [hfun]
  exact integrable_finsetSum Finset.univ fun j _ ↦ integrable_orderStatistic_pi μ hint _

theorem prophetValue_eq_sum_betaMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {n k : ℕ} (hkn : k ≤ n) :
    prophetValue μ n k =
      ∑ r ∈ Finset.Icc 1 k,
        ∫ u, μ.quantile (1 - u) ∂betaMeasure (r : ℝ) ((n - r + 1 : ℕ) : ℝ) := by
  rw [prophetValue_def]
  have hfun : (fun x : Fin n → ℝ ↦ prophetSampleSum n k x) = fun x ↦
      ∑ j : Fin (min k n), TauCeti.orderStatistic ⟨n - 1 - j, by have := j.isLt; omega⟩ x := by
    ext x; exact prophetSampleSum_def n k x
  rw [hfun, integral_finsetSum Finset.univ fun j _ ↦ integrable_orderStatistic_pi μ hint _]
  have hterm : ∀ j : Fin (min k n),
      (∫ x, TauCeti.orderStatistic ⟨n - 1 - j, by have := j.isLt; omega⟩ x
        ∂(Measure.pi fun _ : Fin n ↦ μ)) =
      ∫ u, μ.quantile (1 - u) ∂betaMeasure ((j.1 + 1 : ℕ) : ℝ) ((n - (j.1 + 1) + 1 : ℕ) : ℝ) := by
    intro j
    let idx : Fin n := ⟨n - 1 - j, by have := j.isLt; omega⟩
    have hmap1 : ∫ x, TauCeti.orderStatistic idx x ∂(Measure.pi fun _ : Fin n ↦ μ) =
        ∫ y, y ∂((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic idx)) :=
      (integral_map (TauCeti.measurable_orderStatistic idx).aemeasurable
        aestronglyMeasurable_id).symm
    rw [hmap1, TauCeti.Probability.map_orderStatistic_pi_eq_map_betaMeasure_quantile]
    have hj_lt : j.1 < n := lt_of_lt_of_le j.isLt (min_le_right k n)
    have hpar1 : ((idx : ℕ) : ℝ) + 1 = ((n - (j.1 + 1) + 1 : ℕ) : ℝ) := by
      change ((n - 1 - j.1 : ℕ) : ℝ) + 1 = ((n - (j.1 + 1) + 1 : ℕ) : ℝ)
      have h1 : n - 1 - j.1 + 1 = n - (j.1 + 1) + 1 := by omega
      exact_mod_cast h1
    have hpar2 : (n : ℝ) - ((idx : ℕ) : ℝ) = ((j.1 + 1 : ℕ) : ℝ) := by
      change (n : ℝ) - ((n - 1 - j.1 : ℕ) : ℝ) = ((j.1 + 1 : ℕ) : ℝ)
      have hsub : n - (n - 1 - j.1) = j.1 + 1 := by omega
      have hcast : ((n - (n - 1 - j.1) : ℕ) : ℝ) = (n : ℝ) - ((n - 1 - j.1 : ℕ) : ℝ) :=
        Nat.cast_sub (by omega)
      rw [← hcast]
      exact_mod_cast hsub
    have hm_sub : Measurable (fun u : ℝ ↦ 1 - u) := measurable_const.sub measurable_id
    rw [hpar1, hpar2, ← TauCeti.Probability.betaMeasure_map_one_sub ((j.1 + 1 : ℕ) : ℝ)
        ((n - (j.1 + 1) + 1 : ℕ) : ℝ),
      Measure.map_map μ.measurable_quantile hm_sub]
    exact integral_map (μ.measurable_quantile.comp hm_sub).aemeasurable
      aestronglyMeasurable_id
  simp_rw [hterm]
  refine Finset.sum_bij (fun (j : Fin (min k n)) _ ↦ j.1 + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega,
      lt_of_lt_of_le j.isLt (min_le_left k n)⟩)
    (fun a _ b _ hab ↦ Fin.ext (by omega))
    (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
  have hrn : r ≤ n := hrk.trans hkn
  refine ⟨⟨r - 1, lt_min (by omega) (by omega)⟩, Finset.mem_univ _, ?_⟩
  dsimp
  omega

theorem prophetValue_eq_integral_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {n : ℕ} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i : Fin n, HasLaw (X i) μ P) (k : ℕ) :
    ∫ ω, prophetSampleSum n k (fun i ↦ X i ω) ∂P = prophetValue μ n k := by
  have hm_eval : AEMeasurable (fun ω (i : Fin n) ↦ X i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hlaw i).aemeasurable
  have hm_sum : Measurable (prophetSampleSum n k) := by
    have hfun : prophetSampleSum n k = fun x : Fin n → ℝ ↦
        ∑ j : Fin (min k n), TauCeti.orderStatistic ⟨n - 1 - j, by have := j.isLt; omega⟩ x := by
      ext x; exact prophetSampleSum_def n k x
    rw [hfun]
    exact Finset.measurable_sum _ fun j _ ↦ TauCeti.measurable_orderStatistic _
  have hmap : P.map (fun ω (i : Fin n) ↦ X i ω) = Measure.pi fun _ : Fin n ↦ μ := by
    rw [hindep.map_fun_eq_pi_map (fun i ↦ (hlaw i).aemeasurable)]
    congr 1
    funext i
    exact (hlaw i).map_eq
  rw [prophetValue_def, ← hmap, integral_map hm_eval hm_sum.aestronglyMeasurable]

private theorem sum_le_prophetSampleSum {n k : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    {S : Finset (Fin n)} (hS : S.card ≤ k) :
    ∑ i ∈ S, x i ≤ prophetSampleSum n k x := by
  let m := min k n
  have hSm : S.card ≤ m := le_min hS (by simpa using Finset.card_le_univ S)
  let idx : Fin m → Fin n := fun j ↦ ⟨n - 1 - j.1, by have := j.isLt; omega⟩
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    have := congrArg Fin.val hab
    dsimp [idx] at this
    exact Fin.ext (by omega)
  let f : Fin m → Fin n := fun j ↦ Tuple.sort x (idx j)
  have hf_inj : Function.Injective f := (Tuple.sort x).injective.comp hidx_inj
  let T : Finset (Fin n) := Finset.univ.image f
  have hT_card : T.card = m := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hT_sum : ∑ i ∈ T, x i = prophetSampleSum n k x := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ hf_inj hab), prophetSampleSum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TauCeti.orderStatistic_def]
  rw [← hT_sum]
  have hsep : ∀ b ∈ S \ T, ∀ a ∈ T \ S, x b ≤ x a := by
    intro b hb a ha
    rw [Finset.mem_sdiff] at hb ha
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ha.1
    let p : Fin n := (Tuple.sort x).symm b
    let q : Fin n := (Tuple.sort x).symm a
    have hq : q = idx j := by
      dsimp [q]
      rw [← hj]
      exact (Tuple.sort x).symm_apply_apply _
    have hp_lt : p.1 < n - m := by
      by_contra hp_ge
      rw [not_lt] at hp_ge
      have hj' : n - 1 - p.1 < m := by omega
      have hmem : b ∈ T := by
        refine Finset.mem_image.mpr ⟨⟨n - 1 - p.1, hj'⟩, Finset.mem_univ _, ?_⟩
        dsimp [f, idx]
        have heq_val : n - 1 - (n - 1 - p.1) = p.1 := by omega
        have heq : (⟨n - 1 - (n - 1 - p.1), by omega⟩ : Fin n) = p := Fin.ext heq_val
        rw [heq]
        exact (Tuple.sort x).apply_symm_apply b
      exact hb.2 hmem
    have hpq : p ≤ q := by
      change p.1 ≤ q.1
      rw [hq]
      dsimp [idx]
      omega
    have hmono := Tuple.monotone_sort x hpq
    simpa [p, q] using hmono
  have hdiff_card : (S \ T).card ≤ (T \ S).card := by
    have h1 : (S ∩ T).card + (S \ T).card = S.card := Finset.card_inter_add_card_sdiff S T
    have h2 : (S ∩ T).card + (T \ S).card = T.card := by
      rw [Finset.inter_comm]
      exact Finset.card_inter_add_card_sdiff T S
    omega
  rw [← Finset.sum_inter_add_sum_sdiff S T x, ← Finset.sum_inter_add_sum_sdiff T S x,
    Finset.inter_comm T S]
  refine add_le_add (le_refl _) ?_
  by_cases hne : (S \ T).Nonempty
  · obtain ⟨b₀, hb₀, hmax⟩ := Finset.exists_max_image (S \ T) x hne
    have h1 : ∑ b ∈ S \ T, x b ≤ ((S \ T).card : ℝ) * x b₀ := by
      calc
        ∑ b ∈ S \ T, x b ≤ ∑ _ ∈ S \ T, x b₀ := Finset.sum_le_sum fun b hb ↦ hmax b hb
        _ = ((S \ T).card : ℝ) * x b₀ := by simp [nsmul_eq_mul]
    have h2 : ((S \ T).card : ℝ) * x b₀ ≤ ((T \ S).card : ℝ) * x b₀ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdiff_card) (hx b₀)
    have h3 : ((T \ S).card : ℝ) * x b₀ ≤ ∑ a ∈ T \ S, x a := by
      calc
        ((T \ S).card : ℝ) * x b₀ = ∑ _ ∈ T \ S, x b₀ := by simp [nsmul_eq_mul]
        _ ≤ ∑ a ∈ T \ S, x a := Finset.sum_le_sum fun a ha ↦ hsep b₀ hb₀ a ha
    exact h1.trans (h2.trans h3)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty]
    exact Finset.sum_nonneg fun a _ ↦ hx a

theorem dpValue_le_prophetValue (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (n k : ℕ) :
    dpValue μ n k ≤ prophetValue μ n k := by
  obtain ⟨π, hπ⟩ := exists_onlinePolicy_eq_dpValue μ hint n k
  rw [← hπ, onlinePolicyValue_def, prophetValue_def]
  have hae : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ), ∀ i : Fin n, 0 ≤ x i := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    have hpre : {x : Fin n → ℝ | ¬ (0 ≤ x i)} = Function.eval i ⁻¹' Set.Iio 0 := by
      ext x; simp
    rw [hpre, (measurePreserving_eval (fun _ : Fin n ↦ μ) i).measure_preimage
      measurableSet_Iio.nullMeasurableSet, hμ0]
  refine integral_mono_ae (integrable_onlinePolicyReward μ hint n k π)
    (integrable_prophetSampleSum_pi μ hint n k) ?_
  filter_upwards [hae] with x hx
  obtain ⟨S, hcard, hsum⟩ := exists_finset_card_le_onlinePolicyReward_eq n k π x
  rw [hsum]
  exact sum_le_prophetSampleSum hx hcard

end Papers.arxiv_2602_18756
