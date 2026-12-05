module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiechen Zhang, "Threshold Rules for the
   Classical Prophet Inequality", arXiv:2605.19871, https://arxiv.org/abs/2605.19871. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19871.Decomposition
public import Papers.arxiv_2605_19871.RandomThresholds
public import Papers.arxiv_2605_19871.RandomImplementations
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Pointwise Tail Dominance (`arXiv:2605.19871`, Appendix A)

Formalizes Appendix A (`app:tail-dominance`, `eq:tail-dominance`) and the expectation recovery by
integrating tail dominance from Jiechen Zhang, *Threshold Rules for the Classical Prophet
Inequality* (`arXiv:2605.19871`):

* `prefixMax`: prefix maximum $Y_X(i) := \max_{j < i} X_j$ (with empty maximum $0$).
* `sampleMax_pointwise_tail_dominance`, `pointwise_tail_dominance`: pointwise tail dominance
  $\mathbb{P}(\mathsf{ALG}(\tau) > z) \ge \frac{1}{2}\mathbb{P}(\mathsf{M} > z)$ for all $z \ge 0$
  whenever $\tau \overset{d}{=} \mathsf{M}$ is independent of $(X_1, \dots, X_n)$ under no-ties.
* `integral_thresholdAlg_ge_half_of_tail_dominance`: recovering
  $\mathbb{E}[\mathsf{ALG}(\tau)] \ge \frac{1}{2}\mathbb{E}[\mathsf{M}]$ by integrating
  `eq:tail-dominance` over $z \in (0, \infty)$.

## Source correspondence

* `main.tex`:
  * Appendix A (Alternative proof: pointwise tail dominance, lines 461–504): `prefixMax`,
    `sampleMax_pointwise_tail_dominance`, `pointwise_tail_dominance`,
    `integral_thresholdAlg_ge_half_of_tail_dominance`.

## Formalization Notes

* None.
-/

@[expose] public section

namespace Papers.arxiv_2605_19871

open MeasureTheory ProbabilityTheory Finset

section PrefixMax

/-- Prefix maximum $Y_X(i) := \max_{j < i} X_j$, with the empty maximum equal to $0$
(Appendix A, `eq:tail-dominance`). -/
def prefixMax {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω) : ℝ :=
  Finset.fold max 0 (fun j ↦ X j ω) (Finset.Iio i)

theorem prefixMax_def {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω) :
    prefixMax X i ω = Finset.fold max 0 (fun j ↦ X j ω) (Finset.Iio i) :=
  rfl

theorem prefixMax_nonneg {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω) :
    0 ≤ prefixMax X i ω := by
  rw [prefixMax_def]
  induction (Finset.Iio i) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_max_of_le_right ih

theorem le_prefixMax {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) {j i : Fin n}
    (hji : j < i) (ω : Ω) : X j ω ≤ prefixMax X i ω := by
  rw [prefixMax_def]
  have hj : j ∈ Finset.Iio i := Finset.mem_Iio.mpr hji
  revert hj
  induction (Finset.Iio i) using Finset.induction_on with
  | empty =>
    intro hj
    simp at hj
  | insert a s ha ih =>
    intro hj
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hjs)

theorem prefixMax_le_iff {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω)
    {z : ℝ} (hz : 0 ≤ z) :
    prefixMax X i ω ≤ z ↔ ∀ j < i, X j ω ≤ z := by
  constructor
  · intro hle j hji
    exact le_trans (le_prefixMax X hji ω) hle
  · intro hall
    rw [prefixMax_def]
    have hall' : ∀ j ∈ Finset.Iio i, X j ω ≤ z := fun j hj ↦ hall j (Finset.mem_Iio.mp hj)
    revert hall'
    induction (Finset.Iio i) using Finset.induction_on with
    | empty =>
      intro _
      simp [hz]
    | insert a s ha ih =>
      intro hall'
      rw [Finset.fold_insert ha]
      exact max_le
        (hall' a (Finset.mem_insert_self a s))
        (ih fun j hj ↦ hall' j (Finset.mem_insert_of_mem hj))

theorem prefixMax_le_prophetMax {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω) :
    prefixMax X i ω ≤ prophetMax X ω := by
  rw [prefixMax_def]
  induction (Finset.Iio i) using Finset.induction_on with
  | empty => simp [prophetMax_nonneg X ω]
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (le_prophetMax X a ω) ih

theorem measurable_prefixMax {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (i : Fin n) :
    Measurable (prefixMax X i) := by
  have hdef : prefixMax X i = fun ω ↦ Finset.fold max 0 (fun j ↦ X j ω) (Finset.Iio i) :=
    funext (prefixMax_def X i)
  rw [hdef]
  induction (Finset.Iio i) using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert a s ha ih =>
    simp_rw [Finset.fold_insert ha]
    exact (hX_meas a).max ih

end PrefixMax

section TailDominanceHelpers

/-- Coordinate-wise prefix swap on `Bool × Fin n → α` exchanging `(false, j)` and `(true, j)`
for all `j < i`. -/
private def swapPrefixCoords {α : Type*} {n : ℕ} (i : Fin n) (w : Bool × Fin n → α)
    (p : Bool × Fin n) : α :=
  if p.2 < i then w (!p.1, p.2) else w p

private lemma measurable_swapPrefixCoords {α : Type*} [MeasurableSpace α] {n : ℕ} (i : Fin n) :
    Measurable (swapPrefixCoords (α := α) i) := by
  refine measurable_pi_iff.mpr fun p ↦ ?_
  dsimp [swapPrefixCoords]
  split_ifs
  · exact measurable_pi_apply (!p.1, p.2)
  · exact measurable_pi_apply p

private lemma measurePreserving_swapPrefixCoords {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ : Fin n → Measure α) [∀ k, IsProbabilityMeasure (μ k)] (i : Fin n) :
    MeasurePreserving (swapPrefixCoords (α := α) i)
      (Measure.pi (fun p : Bool × Fin n ↦ μ p.2))
      (Measure.pi (fun p : Bool × Fin n ↦ μ p.2)) := by
  refine ⟨measurable_swapPrefixCoords i, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_swapPrefixCoords i) (MeasurableSet.univ_pi hs)]
  have hpre : swapPrefixCoords (α := α) i ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun p : Bool × Fin n ↦ if p.2 < i then s (!p.1, p.2) else s p) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h p
      by_cases hp : p.2 < i
      · have h' := h (!p.1, p.2)
        simpa [swapPrefixCoords, hp] using h'
      · have h' := h p
        simpa [swapPrefixCoords, hp] using h'
    · intro h p
      by_cases hp : p.2 < i
      · have h' := h (!p.1, p.2)
        simpa [swapPrefixCoords, hp] using h'
      · have h' := h p
        simpa [swapPrefixCoords, hp] using h'
  rw [hpre, Measure.pi_pi, Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hk : k < i
  · simp [hk, mul_comm]
  · simp [hk]

/-- Full coordinate swap `(!p.1, p.2)` on `Bool × Fin n → α`. -/
private def swapAllCoords {α : Type*} {n : ℕ} (w : Bool × Fin n → α) (p : Bool × Fin n) : α :=
  w (!p.1, p.2)

private lemma measurable_swapAllCoords {α : Type*} [MeasurableSpace α] {n : ℕ} :
    Measurable (swapAllCoords (α := α) (n := n)) :=
  measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (!p.1, p.2)

private lemma measurePreserving_swapAllCoords {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ : Fin n → Measure α) [∀ k, IsProbabilityMeasure (μ k)] :
    MeasurePreserving (swapAllCoords (α := α) (n := n))
      (Measure.pi (fun p : Bool × Fin n ↦ μ p.2))
      (Measure.pi (fun p : Bool × Fin n ↦ μ p.2)) := by
  refine ⟨measurable_swapAllCoords, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply measurable_swapAllCoords (MeasurableSet.univ_pi hs)]
  have hpre : swapAllCoords (α := α) (n := n) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun p : Bool × Fin n ↦ s (!p.1, p.2)) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_univ_pi, swapAllCoords]
    exact ⟨fun h p ↦ by simpa using h (!p.1, p.2), fun h p ↦ by simpa using h (!p.1, p.2)⟩
  rw [hpre, Measure.pi_pi, Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ by simp [mul_comm]

/-- Helper: if `τ < prophetMax X ω` and `0 ≤ τ ω`, then `τ ω < thresholdAlg X τ ω`. -/
private lemma lt_thresholdAlg_of_lt_prophetMax {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ)
    (τ : Ω → ℝ) (ω : Ω) (hτ_nn : 0 ≤ τ ω) (hlt : τ ω < prophetMax X ω) :
    τ ω < thresholdAlg X τ ω := by
  classical
  have hex : ∃ k : Fin n, τ ω < X k ω := (lt_prophetMax_iff X hτ_nn ω).mp hlt
  let S : Finset (Fin n) := Finset.univ.filter fun k ↦ τ ω < X k ω
  have hSne : S.Nonempty := by
    rcases hex with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let i₀ : Fin n := S.min' hSne
  have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hSne
  have hi₀_gt : τ ω < X i₀ ω := (Finset.mem_filter.mp hi₀_mem).2
  have hprev_le : ∀ j < i₀, X j ω ≤ τ ω := by
    intro j hji
    by_contra hgt
    push Not at hgt
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩
    exact not_lt.mpr (Finset.min'_le S j hjS) hji
  have hstop_i₀ : stopIndicator X τ i₀ ω = 1 := by
    rw [stopIndicator_def]
    exact Set.indicator_of_mem
      (show ω ∈ {ω' | τ ω' < X i₀ ω' ∧ ∀ j < i₀, X j ω' ≤ τ ω'} from ⟨hi₀_gt, hprev_le⟩) _
  have hstop_other : ∀ j : Fin n, j ≠ i₀ → stopIndicator X τ j ω = 0 := by
    intro j hjne
    rw [stopIndicator_def]
    refine Set.indicator_of_notMem (fun h ↦ ?_) _
    rcases h with ⟨hj_gt, hj_prev⟩
    rcases lt_or_gt_of_ne hjne with hlt_j | hgt_j
    · exact not_lt.mpr (hprev_le j hlt_j) hj_gt
    · exact not_lt.mpr (hj_prev i₀ hgt_j) hi₀_gt
  rw [thresholdAlg_def]
  dsimp only
  rw [Finset.sum_eq_single i₀
    (fun j _ hjne ↦ by rw [hstop_other j hjne, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ i₀) h), hstop_i₀, mul_one]
  exact hi₀_gt

/-- Helper: if `prefixMax X i ω ≤ τ ω`, `z < X i ω`, and `τ ω ≤ z`, then
`thresholdAlg X τ ω = X i ω`. -/
private lemma thresholdAlg_eq_of_first_exceed {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ)
    (τ : Ω → ℝ) (i : Fin n) (ω : Ω) {z : ℝ}
    (hpref : prefixMax X i ω ≤ τ ω) (hXi : z < X i ω) (hτz : τ ω ≤ z) :
    thresholdAlg X τ ω = X i ω := by
  have hprev : ∀ j < i, X j ω ≤ τ ω := fun j hji ↦ le_trans (le_prefixMax X hji ω) hpref
  have hXi_gt : τ ω < X i ω := lt_of_le_of_lt hτz hXi
  have hstop_i : stopIndicator X τ i ω = 1 := by
    rw [stopIndicator_def]
    exact Set.indicator_of_mem
      (show ω ∈ {ω' | τ ω' < X i ω' ∧ ∀ j < i, X j ω' ≤ τ ω'} from ⟨hXi_gt, hprev⟩) _
  have hstop_other : ∀ j : Fin n, j ≠ i → stopIndicator X τ j ω = 0 := by
    intro j hjne
    rw [stopIndicator_def]
    refine Set.indicator_of_notMem (fun h ↦ ?_) _
    rcases h with ⟨hj_gt, hj_prev⟩
    rcases lt_or_gt_of_ne hjne with hlt_j | hgt_j
    · exact not_lt.mpr (hprev j hlt_j) hj_gt
    · exact not_lt.mpr (hj_prev i hgt_j) hXi_gt
  rw [thresholdAlg_def]
  dsimp only
  rw [Finset.sum_eq_single i
    (fun j _ hjne ↦ by rw [hstop_other j hjne, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ i) h), hstop_i, mul_one]

/-- Helper representation $\mathbb{E}[Y] = \int_{(0, \infty)} \mathbb{P}(Y > z)\,dz$ for
nonnegative integrable random variables $Y$. -/
private lemma integral_eq_lintegral_tail_toReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_meas : Measurable Y)
    (hY_nn : ∀ ω, 0 ≤ Y ω) (hY_int : Integrable Y P) :
    (∫ ω, Y ω ∂P) = ∫ z in Set.Ioi (0 : ℝ), (P {ω | z < Y ω}).toReal := by
  let ind : Ω → ℝ → ENNReal := fun ω z ↦
    Set.indicator {(ω, z) : Ω × ℝ | z < Y ω} (1 : Ω × ℝ → ENNReal) (ω, z)
  have hind_meas : Measurable (Function.uncurry ind) :=
    measurable_const.indicator (measurableSet_lt measurable_snd (hY_meas.comp measurable_fst))
  have h_enn : (∫⁻ ω, ENNReal.ofReal (Y ω) ∂P) =
      ∫⁻ z in Set.Ioi (0 : ℝ), P {ω | z < Y ω} := by
    have h_inner : ∀ ω, ENNReal.ofReal (Y ω) = ∫⁻ z in Set.Ioi (0 : ℝ), ind ω z ∂volume := by
      intro ω
      have heq : (fun z ↦ ind ω z) = Set.indicator (Set.Iio (Y ω)) (fun _ ↦ (1 : ENNReal)) := by
        ext z
        by_cases hlt : z < Y ω <;> simp [ind, Set.indicator, hlt]
      rw [heq, lintegral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio,
        Set.inter_comm, Set.Ioi_inter_Iio, setLIntegral_const, one_mul, Real.volume_Ioo,
        sub_zero]
    simp_rw [h_inner]
    rw [lintegral_lintegral_swap hind_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    have heq : (fun ω ↦ ind ω z) = Set.indicator (Y ⁻¹' Set.Ioi z) (fun _ ↦ (1 : ENNReal)) := by
      ext ω
      by_cases hlt : z < Y ω <;> simp [ind, Set.indicator, hlt]
    rw [heq, lintegral_indicator (hY_meas measurableSet_Ioi), setLIntegral_const, one_mul]
    rfl
  have h_meas_tail : Measurable (fun z : ℝ ↦ (P {ω | z < Y ω}).toReal) :=
    Antitone.measurable fun a b hab ↦
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω hlt ↦ lt_of_le_of_lt hab hlt)
  have ha := integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall hY_nn) hY_int.aestronglyMeasurable
  have hb := integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) h_meas_tail.aestronglyMeasurable
  rw [ha, hb, h_enn]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  rw [ENNReal.ofReal_toReal (measure_ne_top P _)]

/-- Helper: `z ↦ c * (P {ω | z < Y ω}).toReal` is integrable on `(0, ∞)` for `c ≥ 0` and
nonnegative integrable `Y`. -/
private lemma integrableOn_Ioi_const_mul_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_meas : Measurable Y)
    (hY_nn : ∀ ω, 0 ≤ Y ω) (hY_int : Integrable Y P) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun z : ℝ ↦ c * (P {ω | z < Y ω}).toReal) (Set.Ioi 0) volume := by
  let ind : Ω → ℝ → ENNReal := fun ω z ↦
    Set.indicator {(ω, z) : Ω × ℝ | z < Y ω} (1 : Ω × ℝ → ENNReal) (ω, z)
  have hind_meas : Measurable (Function.uncurry ind) :=
    measurable_const.indicator (measurableSet_lt measurable_snd (hY_meas.comp measurable_fst))
  have h_meas_tail : Measurable (fun z : ℝ ↦ (P {ω | z < Y ω}).toReal) :=
    Antitone.measurable fun a b hab ↦
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω hlt ↦ lt_of_le_of_lt hab hlt)
  refine ⟨(measurable_const.mul h_meas_tail).aestronglyMeasurable, ?_⟩
  have heq_n : ∀ z, ‖c * (P {ω | z < Y ω}).toReal‖ₑ =
      ENNReal.ofReal c * P {ω | z < Y ω} := fun z ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hc ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal (measure_ne_top P _)]
  rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ heq_n z]
  rw [lintegral_const_mul _ (Antitone.measurable fun a b hab ↦
    measure_mono fun ω hlt ↦ lt_of_le_of_lt hab hlt)]
  have h_enn : (∫⁻ z in Set.Ioi (0 : ℝ), P {ω | z < Y ω}) =
      ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P := by
    have h_inner : ∀ ω, ENNReal.ofReal (Y ω) = ∫⁻ z in Set.Ioi (0 : ℝ), ind ω z ∂volume := by
      intro ω
      have heq : (fun z ↦ ind ω z) = Set.indicator (Set.Iio (Y ω)) (fun _ ↦ (1 : ENNReal)) := by
        ext z
        by_cases hlt : z < Y ω <;> simp [ind, Set.indicator, hlt]
      rw [heq, lintegral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio,
        Set.inter_comm, Set.Ioi_inter_Iio, setLIntegral_const, one_mul, Real.volume_Ioo,
        sub_zero]
    simp_rw [h_inner]
    rw [lintegral_lintegral_swap hind_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    have heq : (fun ω ↦ ind ω z) = Set.indicator (Y ⁻¹' Set.Ioi z) (fun _ ↦ (1 : ENNReal)) := by
      ext ω
      by_cases hlt : z < Y ω <;> simp [ind, Set.indicator, hlt]
    rw [heq, lintegral_indicator (hY_meas measurableSet_Ioi), setLIntegral_const, one_mul]
    rfl
  rw [h_enn]
  have h_en : (∫⁻ ω, ENNReal.ofReal (Y ω) ∂P) = ∫⁻ ω, ‖Y ω‖ₑ ∂P :=
    lintegral_congr fun ω ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hY_nn ω)]
  rw [h_en]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hY_int.2

end TailDominanceHelpers

section PointwiseTailDominance

/-- Pointwise tail dominance for sample-max thresholds (Appendix A, `eq:tail-dominance`):
when $X_1, \dots, X_n \ge 0$ are independent, $S_1, \dots, S_n \ge 0$ are independent with
$S_i \overset{d}{=} X_i$ and independent of $(X_1, \dots, X_n)$, and ties occur with probability
zero, then for every $z \ge 0$,
$$\mathbb{P}(\mathsf{ALG}(\max_k S_k) > z) \ge \frac{1}{2}\mathbb{P}(\mathsf{M} > z).$$ -/
theorem sampleMax_pointwise_tail_dominance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X S : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hS_meas : ∀ i, Measurable (S i)) (hS_indep : iIndepFun S P)
    (h_id : ∀ i, IdentDistrib (S i) (X i) P P)
    (hSX_indep : IndepFun (fun ω (i : Fin n) ↦ S i ω) (fun ω (i : Fin n) ↦ X i ω) P)
    (h_noties : P {ω | prophetMax X ω = sampleMaxThreshold S ω} = 0)
    {z : ℝ} (hz : 0 ≤ z) :
    (1 / 2 : ℝ) * (P {ω | z < prophetMax X ω}).toReal ≤
      (P {ω | z < thresholdAlg X (sampleMaxThreshold S) ω}).toReal := by
  let μi : Fin n → Measure ℝ := fun i ↦ P.map (X i)
  have h_prob_i : ∀ i, IsProbabilityMeasure (μi i) := fun i ↦
    ⟨by
      rw [Measure.map_apply (hX_meas i) MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ⟩
  let μBool : Bool × Fin n → Measure ℝ := fun p ↦ μi p.2
  let Ω₀ := Bool × Fin n → ℝ
  let P₀ : Measure Ω₀ := Measure.pi μBool
  let X₀ : Fin n → Ω₀ → ℝ := fun i w ↦ w (false, i)
  let S₀ : Fin n → Ω₀ → ℝ := fun i w ↦ w (true, i)
  let τ₀ : Ω₀ → ℝ := sampleMaxThreshold S₀
  let Φ : Ω → Ω₀ := fun ω p ↦ if p.1 then S p.2 ω else X p.2 ω
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun ⟨b, k⟩ ↦ by
      cases b
      · exact hX_meas k
      · exact hS_meas k
  have hX_pi : P.map (fun ω (i : Fin n) ↦ X i ω) = Measure.pi μi :=
    (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable).mp hX_indep
  have hS_pi : P.map (fun ω (i : Fin n) ↦ S i ω) = Measure.pi μi := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hS_meas i).aemeasurable).mp hS_indep]
    refine (Measure.pi_eq fun s _ ↦ ?_).symm
    rw [Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [(h_id i).map_eq]
  have h_map_Φ : P.map Φ = P₀ := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hΦ_meas (MeasurableSet.univ_pi hs)]
    let sX : Set (Fin n → ℝ) := Set.univ.pi fun k ↦ s (false, k)
    let sS : Set (Fin n → ℝ) := Set.univ.pi fun k ↦ s (true, k)
    have hpre_eq : Φ ⁻¹' (Set.univ.pi s) =
        ((fun ω (k : Fin n) ↦ S k ω) ⁻¹' sS) ∩ ((fun ω (k : Fin n) ↦ X k ω) ⁻¹' sX) := by
      ext ω
      rw [Set.mem_preimage, Set.mem_pi, Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage,
        Set.mem_pi, Set.mem_pi]
      simp only [Set.mem_univ, forall_true_left, Φ]
      constructor
      · intro h
        exact ⟨fun k ↦ h (true, k), fun k ↦ h (false, k)⟩
      · rintro ⟨hS_mem, hX_mem⟩ ⟨b, k⟩
        cases b
        · exact hX_mem k
        · exact hS_mem k
    have hsX_meas : MeasurableSet sX := MeasurableSet.univ_pi fun k ↦ hs (false, k)
    have hsS_meas : MeasurableSet sS := MeasurableSet.univ_pi fun k ↦ hs (true, k)
    rw [hpre_eq, hSX_indep.measure_inter_preimage_eq_mul sS sX hsS_meas hsX_meas,
      ← Measure.map_apply (measurable_pi_iff.mpr hS_meas) hsS_meas,
      ← Measure.map_apply (measurable_pi_iff.mpr hX_meas) hsX_meas,
      hS_pi, hX_pi, Measure.pi_pi, Measure.pi_pi, Fintype.prod_prod_type]
    simp [μBool, mul_comm]
  have hX₀_meas : ∀ i, Measurable (X₀ i) := fun i ↦ measurable_pi_apply (false, i)
  have hS₀_meas : ∀ i, Measurable (S₀ i) := fun i ↦ measurable_pi_apply (true, i)
  have hM₀_meas : Measurable (prophetMax X₀) := measurable_prophetMax hX₀_meas
  have hτ₀_meas : Measurable τ₀ := measurable_prophetMax hS₀_meas
  have hALG₀_meas : Measurable (thresholdAlg X₀ τ₀) :=
    measurable_thresholdAlg hX₀_meas hτ₀_meas
  have h_noties₀ : P₀ {w | prophetMax X₀ w = τ₀ w} = 0 := by
    rw [← h_map_Φ, Measure.map_apply hΦ_meas (measurableSet_eq_fun hM₀_meas hτ₀_meas)]
    have hpre : Φ ⁻¹' {w | prophetMax X₀ w = τ₀ w} =
        {ω | prophetMax X ω = sampleMaxThreshold S ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, sampleMaxThreshold_def, prophetMax_def,
        X₀, S₀, τ₀, Φ]
      rfl
    rw [hpre, h_noties]
  have h_lhs_eq : P {ω | z < prophetMax X ω} = P₀ {w | z < prophetMax X₀ w} := by
    rw [← h_map_Φ, Measure.map_apply hΦ_meas (measurableSet_lt measurable_const hM₀_meas)]
    congr 1
  have h_rhs_eq : P {ω | z < thresholdAlg X (sampleMaxThreshold S) ω} =
      P₀ {w | z < thresholdAlg X₀ τ₀ w} := by
    rw [← h_map_Φ, Measure.map_apply hΦ_meas (measurableSet_lt measurable_const hALG₀_meas)]
    congr 1
  rw [h_lhs_eq, h_rhs_eq]
  -- Case 1: {τ₀ > z}
  let E_gt : Set Ω₀ := {w | z < τ₀ w}
  let E_le : Set Ω₀ := {w | τ₀ w ≤ z}
  have hE_gt_meas : MeasurableSet E_gt := measurableSet_lt measurable_const hτ₀_meas
  have h_case1 : (1 / 2 : ℝ) * (P₀ ({w | z < prophetMax X₀ w} ∩ E_gt)).toReal ≤
      (P₀ ({w | z < thresholdAlg X₀ τ₀ w} ∩ E_gt)).toReal := by
    have hsub : {w | τ₀ w < prophetMax X₀ w} ∩ E_gt ⊆
        {w | z < thresholdAlg X₀ τ₀ w} ∩ E_gt := by
      rintro w ⟨hlt, hgt⟩
      exact ⟨lt_trans hgt (lt_thresholdAlg_of_lt_prophetMax X₀ τ₀ w (prophetMax_nonneg S₀ w) hlt),
        hgt⟩
    have hswap_eq : P₀ ({w | τ₀ w < prophetMax X₀ w} ∩ E_gt) =
        P₀ ({w | prophetMax X₀ w < τ₀ w} ∩ {w | z < prophetMax X₀ w}) := by
      have hmp := measurePreserving_swapAllCoords μi
      have hmeas_set : MeasurableSet ({w | prophetMax X₀ w < τ₀ w} ∩ {w | z < prophetMax X₀ w}) :=
        (measurableSet_lt hM₀_meas hτ₀_meas).inter (measurableSet_lt measurable_const hM₀_meas)
      have hpre : swapAllCoords (α := ℝ) (n := n) ⁻¹'
          ({w | prophetMax X₀ w < τ₀ w} ∩ {w | z < prophetMax X₀ w}) =
          {w | τ₀ w < prophetMax X₀ w} ∩ E_gt := by
        ext w
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, swapAllCoords,
          prophetMax_def, sampleMaxThreshold_def, X₀, S₀, τ₀, E_gt]
        rfl
      rw [← hpre, hmp.measure_preimage hmeas_set.nullMeasurableSet]
    have hunion : ({w | τ₀ w < prophetMax X₀ w} ∩ E_gt) ∪
        ({w | prophetMax X₀ w < τ₀ w} ∩ {w | z < prophetMax X₀ w}) =
        ({w | z < prophetMax X₀ w} ∩ E_gt) \ {w | prophetMax X₀ w = τ₀ w} := by
      ext w
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff, E_gt]
      constructor
      · rintro (⟨hlt, hτz⟩ | ⟨hlt, hMz⟩)
        · exact ⟨⟨lt_trans hτz hlt, hτz⟩, ne_of_gt hlt⟩
        · exact ⟨⟨hMz, lt_trans hMz hlt⟩, ne_of_lt hlt⟩
      · rintro ⟨⟨hMz, hτz⟩, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨hlt, hMz⟩
        · exact Or.inl ⟨hgt, hτz⟩
    have hdisj : Disjoint ({w | τ₀ w < prophetMax X₀ w} ∩ E_gt)
        ({w | prophetMax X₀ w < τ₀ w} ∩ {w | z < prophetMax X₀ w}) := by
      rw [Set.disjoint_left]
      rintro w ⟨h1, _⟩ ⟨h2, _⟩
      change τ₀ w < prophetMax X₀ w at h1
      change prophetMax X₀ w < τ₀ w at h2
      exact lt_asymm h1 h2
    have hmeas_2 : MeasurableSet ({w | prophetMax X₀ w < τ₀ w} ∩ {w | z < prophetMax X₀ w}) :=
      (measurableSet_lt hM₀_meas hτ₀_meas).inter (measurableSet_lt measurable_const hM₀_meas)
    have hsum_meas : P₀ ({w | z < prophetMax X₀ w} ∩ E_gt) =
        P₀ ({w | τ₀ w < prophetMax X₀ w} ∩ E_gt) +
          P₀ ({w | prophetMax X₀ w < τ₀ w} ∩ {w | z < prophetMax X₀ w}) := by
      rw [← measure_union hdisj hmeas_2, hunion, measure_sdiff_null h_noties₀]
    have h_two : (P₀ ({w | z < prophetMax X₀ w} ∩ E_gt)).toReal =
        2 * (P₀ ({w | τ₀ w < prophetMax X₀ w} ∩ E_gt)).toReal := by
      rw [hsum_meas, ← hswap_eq, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      ring
    have hmono : (P₀ ({w | τ₀ w < prophetMax X₀ w} ∩ E_gt)).toReal ≤
        (P₀ ({w | z < thresholdAlg X₀ τ₀ w} ∩ E_gt)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    linarith
  -- Case 2: {τ₀ ≤ z}
  let B : Fin n → Set Ω₀ := fun i ↦
    {w | (∀ j < i, X₀ j w ≤ z) ∧ (∀ j < i, S₀ j w ≤ z) ∧ z < X₀ i w ∧ (∀ k ≥ i, S₀ k w ≤ z)}
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦ by
    have h1 : MeasurableSet {w : Ω₀ | ∀ j < i, X₀ j w ≤ z} := by
      have heq : {w : Ω₀ | ∀ j < i, X₀ j w ≤ z} =
          ⋂ j ∈ Finset.Iio i, {w : Ω₀ | X₀ j w ≤ z} := by
        ext w
        simp
      rw [heq]
      exact Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_le (hX₀_meas j) measurable_const
    have h2 : MeasurableSet {w : Ω₀ | ∀ j < i, S₀ j w ≤ z} := by
      have heq : {w : Ω₀ | ∀ j < i, S₀ j w ≤ z} =
          ⋂ j ∈ Finset.Iio i, {w : Ω₀ | S₀ j w ≤ z} := by
        ext w
        simp
      rw [heq]
      exact Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_le (hS₀_meas j) measurable_const
    have h3 : MeasurableSet {w : Ω₀ | z < X₀ i w} := measurableSet_lt measurable_const (hX₀_meas i)
    have h4 : MeasurableSet {w : Ω₀ | ∀ k ≥ i, S₀ k w ≤ z} := by
      have heq : {w : Ω₀ | ∀ k ≥ i, S₀ k w ≤ z} =
          ⋂ k ∈ Finset.Ici i, {w : Ω₀ | S₀ k w ≤ z} := by
        ext w
        simp
      rw [heq]
      exact Finset.measurableSet_biInter _ fun k _ ↦ measurableSet_le (hS₀_meas k) measurable_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hB_disj : ∀ ⦃i₁ i₂ : Fin n⦄, i₁ ≠ i₂ → Disjoint (B i₁) (B i₂) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    rintro w ⟨hX₁, _, hXi₁, _⟩ ⟨hX₂, _, hXi₂, _⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_lt.mpr (hX₂ i₁ hlt) hXi₁
    · exact not_lt.mpr (hX₁ i₂ hgt) hXi₂
  have hB_union : (⋃ i : Fin n, B i) = {w | z < prophetMax X₀ w} ∩ E_le := by
    classical
    ext w
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, B, E_le, τ₀,
      sampleMaxThreshold_def]
    constructor
    · rintro ⟨i, hX_prev, hS_prev, hXi, hS_rest⟩
      refine ⟨lt_of_lt_of_le hXi (le_prophetMax X₀ i w), ?_⟩
      refine (prophetMax_le_iff S₀ hz w).mpr fun k ↦ ?_
      rcases lt_or_ge k i with hlt | hge
      · exact hS_prev k hlt
      · exact hS_rest k hge
    · rintro ⟨hM_gt, hτ_le⟩
      have hS_all : ∀ k, S₀ k w ≤ z := (prophetMax_le_iff S₀ hz w).mp hτ_le
      have hex : ∃ k : Fin n, z < X₀ k w := (lt_prophetMax_iff X₀ hz w).mp hM_gt
      let S_idx : Finset (Fin n) := Finset.univ.filter fun k ↦ z < X₀ k w
      have hSne : S_idx.Nonempty := by
        rcases hex with ⟨k, hk⟩
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      let i₀ := S_idx.min' hSne
      refine ⟨i₀, ?_, fun j _ ↦ hS_all j, (Finset.mem_filter.mp (Finset.min'_mem S_idx hSne)).2,
        fun k _ ↦ hS_all k⟩
      intro j hji
      by_contra hgt
      push Not at hgt
      exact not_lt.mpr
        (Finset.min'_le S_idx j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩)) hji
  have h_case2_i : ∀ i : Fin n,
      (1 / 2 : ℝ) * (P₀ (B i)).toReal ≤
        (P₀ (B i ∩ {w | prefixMax X₀ i w ≤ prefixMax S₀ i w})).toReal := by
    intro i
    let Y_le : Set Ω₀ := {w | prefixMax X₀ i w ≤ prefixMax S₀ i w}
    let Y_ge : Set Ω₀ := {w | prefixMax S₀ i w ≤ prefixMax X₀ i w}
    have hY_ge_meas : MeasurableSet Y_ge :=
      measurableSet_le (measurable_prefixMax hS₀_meas i) (measurable_prefixMax hX₀_meas i)
    have hswap_i : P₀ (B i ∩ Y_le) = P₀ (B i ∩ Y_ge) := by
      have hmp := measurePreserving_swapPrefixCoords μi i
      have hpre : swapPrefixCoords (α := ℝ) i ⁻¹' (B i ∩ Y_ge) = B i ∩ Y_le := by
        ext w
        simp only [Set.mem_preimage, Set.mem_inter_iff, B, Y_le, Y_ge]
        have hX_sw : ∀ j < i, X₀ j (swapPrefixCoords i w) = S₀ j w := fun j hj ↦ by
          simp [X₀, S₀, swapPrefixCoords, hj]
        have hS_sw : ∀ j < i, S₀ j (swapPrefixCoords i w) = X₀ j w := fun j hj ↦ by
          simp [X₀, S₀, swapPrefixCoords, hj]
        have hXi_sw : X₀ i (swapPrefixCoords i w) = X₀ i w := by
          simp [X₀, swapPrefixCoords]
        have hSk_sw : ∀ k ≥ i, S₀ k (swapPrefixCoords i w) = S₀ k w := fun k hk ↦ by
          simp [S₀, swapPrefixCoords, not_lt.mpr hk]
        have hprefX : prefixMax X₀ i (swapPrefixCoords i w) = prefixMax S₀ i w := by
          rw [prefixMax_def, prefixMax_def]
          refine Finset.fold_congr fun j hj ↦ ?_
          exact hX_sw j (Finset.mem_Iio.mp hj)
        have hprefS : prefixMax S₀ i (swapPrefixCoords i w) = prefixMax X₀ i w := by
          rw [prefixMax_def, prefixMax_def]
          refine Finset.fold_congr fun j hj ↦ ?_
          exact hS_sw j (Finset.mem_Iio.mp hj)
        constructor
        · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
          refine ⟨⟨fun j hj ↦ ?_, fun j hj ↦ ?_, ?_, fun k hk ↦ ?_⟩, ?_⟩
          · rw [← hS_sw j hj]; exact h2 j hj
          · rw [← hX_sw j hj]; exact h1 j hj
          · rw [← hXi_sw]; exact h3
          · rw [← hSk_sw k hk]; exact h4 k hk
          · change prefixMax S₀ i (swapPrefixCoords i w) ≤ prefixMax X₀ i (swapPrefixCoords i w)
              at h5
            change prefixMax X₀ i w ≤ prefixMax S₀ i w
            rw [← hprefS, ← hprefX]; exact h5
        · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
          refine ⟨⟨fun j hj ↦ ?_, fun j hj ↦ ?_, ?_, fun k hk ↦ ?_⟩, ?_⟩
          · rw [hX_sw j hj]; exact h2 j hj
          · rw [hS_sw j hj]; exact h1 j hj
          · rw [hXi_sw]; exact h3
          · rw [hSk_sw k hk]; exact h4 k hk
          · change prefixMax X₀ i w ≤ prefixMax S₀ i w at h5
            change prefixMax S₀ i (swapPrefixCoords i w) ≤ prefixMax X₀ i (swapPrefixCoords i w)
            rw [hprefS, hprefX]; exact h5
      rw [← hpre, hmp.measure_preimage ((hB_meas i).inter hY_ge_meas).nullMeasurableSet]
    have hcov : B i ⊆ (B i ∩ Y_le) ∪ (B i ∩ Y_ge) := by
      intro w hw
      rcases le_total (prefixMax X₀ i w) (prefixMax S₀ i w) with hle | hge
      · exact Or.inl ⟨hw, hle⟩
      · exact Or.inr ⟨hw, hge⟩
    have hle_sum : P₀ (B i) ≤ P₀ (B i ∩ Y_le) + P₀ (B i ∩ Y_ge) :=
      (measure_mono hcov).trans (measure_union_le _ _)
    rw [← hswap_i] at hle_sum
    have hreal : (P₀ (B i)).toReal ≤ 2 * (P₀ (B i ∩ Y_le)).toReal := by
      have h1 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hle_sum
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h1
      linarith
    linarith
  have h_case2 : (1 / 2 : ℝ) * (P₀ ({w | z < prophetMax X₀ w} ∩ E_le)).toReal ≤
      (P₀ ({w | z < thresholdAlg X₀ τ₀ w} ∩ E_le)).toReal := by
    have hsub_union : (⋃ i : Fin n, B i ∩ {w | prefixMax X₀ i w ≤ prefixMax S₀ i w}) ⊆
        {w | z < thresholdAlg X₀ τ₀ w} ∩ E_le := by
      rintro w ⟨_, ⟨i, rfl⟩, ⟨hX_prev, hS_prev, hXi, hS_rest⟩, hpref⟩
      have hτz : τ₀ w ≤ z := (prophetMax_le_iff S₀ hz w).mpr fun k ↦ by
        rcases lt_or_ge k i with hlt | hge
        · exact hS_prev k hlt
        · exact hS_rest k hge
      have hpref_τ : prefixMax X₀ i w ≤ τ₀ w :=
        le_trans hpref (prefixMax_le_prophetMax S₀ i w)
      have halg_eq : thresholdAlg X₀ τ₀ w = X₀ i w :=
        thresholdAlg_eq_of_first_exceed X₀ τ₀ i w hpref_τ hXi hτz
      exact ⟨by
        change z < thresholdAlg X₀ τ₀ w
        rw [halg_eq]
        exact hXi, hτz⟩
    have hdisj_sub : ∀ ⦃i₁ i₂ : Fin n⦄, i₁ ≠ i₂ →
        Disjoint (B i₁ ∩ {w | prefixMax X₀ i₁ w ≤ prefixMax S₀ i₁ w})
          (B i₂ ∩ {w | prefixMax X₀ i₂ w ≤ prefixMax S₀ i₂ w}) := fun i₁ i₂ hne ↦
      (hB_disj hne).mono Set.inter_subset_left Set.inter_subset_left
    have hmeas_sub : ∀ i : Fin n,
        MeasurableSet (B i ∩ {w | prefixMax X₀ i w ≤ prefixMax S₀ i w}) := fun i ↦
      (hB_meas i).inter
        (measurableSet_le (measurable_prefixMax hX₀_meas i) (measurable_prefixMax hS₀_meas i))
    have hP_union_B : (P₀ ({w | z < prophetMax X₀ w} ∩ E_le)).toReal =
        ∑ i : Fin n, (P₀ (B i)).toReal := by
      rw [← hB_union, measure_iUnion hB_disj hB_meas, tsum_fintype,
        ENNReal.toReal_sum fun i _ ↦ measure_ne_top P₀ _]
    have hP_union_sub : (P₀ (⋃ i : Fin n,
          B i ∩ {w | prefixMax X₀ i w ≤ prefixMax S₀ i w})).toReal =
        ∑ i : Fin n, (P₀ (B i ∩ {w | prefixMax X₀ i w ≤ prefixMax S₀ i w})).toReal := by
      rw [measure_iUnion hdisj_sub hmeas_sub, tsum_fintype,
        ENNReal.toReal_sum fun i _ ↦ measure_ne_top P₀ _]
    have hmono := ENNReal.toReal_mono (measure_ne_top P₀ _) (measure_mono hsub_union)
    rw [hP_union_sub] at hmono
    rw [hP_union_B, Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _ ↦ h_case2_i i).trans hmono
  -- Combine {τ₀ > z} and {τ₀ ≤ z}
  have h_split_M : (P₀ {w | z < prophetMax X₀ w}).toReal =
      (P₀ ({w | z < prophetMax X₀ w} ∩ E_gt)).toReal +
        (P₀ ({w | z < prophetMax X₀ w} ∩ E_le)).toReal := by
    have hcompl : E_le = E_gtᶜ := by
      ext w
      simp [E_gt, E_le]
    rw [hcompl, ← measure_inter_add_sdiff _ hE_gt_meas, Set.sdiff_eq,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have h_split_ALG : (P₀ {w | z < thresholdAlg X₀ τ₀ w}).toReal =
      (P₀ ({w | z < thresholdAlg X₀ τ₀ w} ∩ E_gt)).toReal +
        (P₀ ({w | z < thresholdAlg X₀ τ₀ w} ∩ E_le)).toReal := by
    have hcompl : E_le = E_gtᶜ := by
      ext w
      simp [E_gt, E_le]
    rw [hcompl, ← measure_inter_add_sdiff _ hE_gt_meas, Set.sdiff_eq,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  linarith

/-- Pointwise tail dominance for general randomized thresholds $\tau \overset{d}{=} \mathsf{M}$
(Appendix A, `eq:tail-dominance`): whenever $\tau \ge 0$ is independent of $(X_1, \dots, X_n)$,
satisfies $\tau \overset{d}{=} \mathsf{M}$, and $\mathbb{P}(\mathsf{M} = \tau) = 0$, then for every
$z \ge 0$,
$$\mathbb{P}(\mathsf{ALG}(\tau) > z) \ge \frac{1}{2}\mathbb{P}(\mathsf{M} > z).$$ -/
theorem pointwise_tail_dominance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    {τ : Ω → ℝ} (hτ_meas : Measurable τ)
    (hτ_id : IdentDistrib τ (prophetMax X) P P)
    (hτ_indep : IndepFun τ (fun ω (i : Fin n) ↦ X i ω) P)
    (h_noties : P {ω | prophetMax X ω = τ ω} = 0)
    {z : ℝ} (hz : 0 ≤ z) :
    (1 / 2 : ℝ) * (P {ω | z < prophetMax X ω}).toReal ≤
      (P {ω | z < thresholdAlg X τ ω}).toReal := by
  let P2 : Measure (Ω × Ω) := P.prod P
  let X' : Fin n → Ω × Ω → ℝ := fun i p ↦ X i p.1
  let S' : Fin n → Ω × Ω → ℝ := fun i p ↦ X i p.2
  have hX'_meas : ∀ i, Measurable (X' i) := fun i ↦ (hX_meas i).comp measurable_fst
  have hS'_meas : ∀ i, Measurable (S' i) := fun i ↦ (hX_meas i).comp measurable_snd
  have h_map_X' : P2.map (fun p (i : Fin n) ↦ X' i p) = P.map (fun ω (i : Fin n) ↦ X i ω) := by
    have heq : (fun p (i : Fin n) ↦ X' i p) = (fun ω (i : Fin n) ↦ X i ω) ∘ Prod.fst := rfl
    rw [heq, ← Measure.map_map (measurable_pi_iff.mpr hX_meas) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
  have h_map_S' : P2.map (fun p (i : Fin n) ↦ S' i p) = P.map (fun ω (i : Fin n) ↦ X i ω) := by
    have heq : (fun p (i : Fin n) ↦ S' i p) = (fun ω (i : Fin n) ↦ X i ω) ∘ Prod.snd := rfl
    rw [heq, ← Measure.map_map (measurable_pi_iff.mpr hX_meas) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hX'_indep : iIndepFun X' P2 := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hX'_meas i).aemeasurable, h_map_X',
      (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable).mp hX_indep]
    refine (Measure.pi_eq fun s _ ↦ ?_).symm
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have heq : X' i = X i ∘ Prod.fst := rfl
    rw [heq, ← Measure.map_map (hX_meas i) measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul]
  have hS'_indep : iIndepFun S' P2 := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hS'_meas i).aemeasurable, h_map_S',
      (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable).mp hX_indep]
    refine (Measure.pi_eq fun s _ ↦ ?_).symm
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have heq : S' i = X i ∘ Prod.snd := rfl
    rw [heq, ← Measure.map_map (hX_meas i) measurable_snd, Measure.map_snd_prod, measure_univ,
      one_smul]
  have h_id' : ∀ i, IdentDistrib (S' i) (X' i) P2 P2 := by
    intro i
    refine ⟨(hS'_meas i).aemeasurable, (hX'_meas i).aemeasurable, ?_⟩
    have heqS : S' i = X i ∘ Prod.snd := rfl
    have heqX : X' i = X i ∘ Prod.fst := rfl
    rw [heqS, heqX, ← Measure.map_map (hX_meas i) measurable_snd,
      ← Measure.map_map (hX_meas i) measurable_fst,
      Measure.map_snd_prod, Measure.map_fst_prod]
  have hS'X'_indep : IndepFun (fun p (i : Fin n) ↦ S' i p) (fun p (i : Fin n) ↦ X' i p) P2 := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_iff.mpr hS'_meas).aemeasurable
      (measurable_pi_iff.mpr hX'_meas).aemeasurable]
    have hcomp : (fun p : Ω × Ω ↦ (fun i ↦ S' i p, fun i ↦ X' i p)) =
        Prod.swap ∘ Prod.map (fun ω (i : Fin n) ↦ X i ω) (fun ω (i : Fin n) ↦ X i ω) := rfl
    rw [hcomp, ← Measure.map_map measurable_swap
          ((measurable_pi_iff.mpr hX_meas).prodMap (measurable_pi_iff.mpr hX_meas)),
      ← Measure.map_prod_map P P (measurable_pi_iff.mpr hX_meas) (measurable_pi_iff.mpr hX_meas),
      Measure.prod_swap, h_map_S', h_map_X']
  let f2 : Ω × Ω → (Fin n → ℝ) × ℝ := fun p ↦ (fun i : Fin n ↦ X' i p, sampleMaxThreshold S' p)
  let f1 : Ω → (Fin n → ℝ) × ℝ := fun ω ↦ (fun i : Fin n ↦ X i ω, τ ω)
  have hf2 : Measurable f2 :=
    (measurable_pi_iff.mpr hX'_meas).prodMk (measurable_prophetMax hS'_meas)
  have hf1 : Measurable f1 := (measurable_pi_iff.mpr hX_meas).prodMk hτ_meas
  have h_joint_eq : P2.map f2 = P.map f1 := by
    have h_ind1 : IndepFun (fun p (i : Fin n) ↦ X' i p) (sampleMaxThreshold S') P2 := by
      have hcomp : sampleMaxThreshold S' =
          (fun v : Fin n → ℝ ↦ Finset.fold max 0 (fun i ↦ v i) Finset.univ) ∘
            (fun p (i : Fin n) ↦ S' i p) := rfl
      rw [hcomp]
      refine hS'X'_indep.symm.comp measurable_id ?_
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.fold_insert ha]
        exact (measurable_pi_apply a).max ih
    have hm1 := (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_iff.mpr hX'_meas).aemeasurable
      (measurable_prophetMax hS'_meas).aemeasurable).mp h_ind1
    have hm2 := (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_iff.mpr hX_meas).aemeasurable hτ_meas.aemeasurable).mp hτ_indep.symm
    change P2.map f2 = (P2.map (fun p (i : Fin n) ↦ X' i p)).prod (P2.map (sampleMaxThreshold S'))
      at hm1
    change P.map f1 = (P.map (fun ω (i : Fin n) ↦ X i ω)).prod (P.map τ) at hm2
    rw [hm1, hm2, h_map_X', hτ_id.map_eq]
    congr 1
    change P2.map (prophetMax X ∘ Prod.snd) = P.map (prophetMax X)
    rw [← Measure.map_map (measurable_prophetMax hX_meas) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul]
  let Ψ : (Fin n → ℝ) × ℝ → ℝ := fun q ↦
    thresholdAlg (fun i (v : Fin n → ℝ) ↦ v i) (fun _ ↦ q.2) q.1
  let ΨM : (Fin n → ℝ) × ℝ → ℝ := fun q ↦ prophetMax (fun i (v : Fin n → ℝ) ↦ v i) q.1
  have hΨ_meas : Measurable Ψ :=
    measurable_thresholdAlg (fun i ↦ (measurable_pi_apply i).comp measurable_fst) measurable_snd
  have hΨM_meas : Measurable ΨM :=
    (measurable_prophetMax fun i ↦ measurable_pi_apply i).comp measurable_fst
  have h_noties' : P2 {p | prophetMax X' p = sampleMaxThreshold S' p} = 0 := by
    have hpre1 : {p : Ω × Ω | prophetMax X' p = sampleMaxThreshold S' p} =
        f2 ⁻¹' {q | ΨM q = q.2} := by
      ext p
      simp [ΨM, prophetMax_def, X', f2]
    have hpre2 : {ω : Ω | prophetMax X ω = τ ω} = f1 ⁻¹' {q | ΨM q = q.2} := by
      ext ω
      simp [ΨM, prophetMax_def, f1]
    have hP1 : P2 {p | prophetMax X' p = sampleMaxThreshold S' p} =
        P2 (f2 ⁻¹' {q | ΨM q = q.2}) := by
      rw [hpre1]
    have hP2 : P {ω | prophetMax X ω = τ ω} = P (f1 ⁻¹' {q | ΨM q = q.2}) := by
      rw [hpre2]
    rw [hP1, ← Measure.map_apply hf2 (measurableSet_eq_fun hΨM_meas measurable_snd),
      h_joint_eq, Measure.map_apply hf1 (measurableSet_eq_fun hΨM_meas measurable_snd),
      ← hP2, h_noties]
  have h_main := sampleMax_pointwise_tail_dominance hX'_meas hX'_indep hS'_meas
    hS'_indep h_id' hS'X'_indep h_noties' hz
  have hM_eq : P2 {p | z < prophetMax X' p} = P {ω | z < prophetMax X ω} := by
    have heq : prophetMax X' = prophetMax X ∘ Prod.fst := rfl
    rw [show {p | z < prophetMax X' p} = prophetMax X' ⁻¹' Set.Ioi z from rfl,
      heq, Set.preimage_comp, ← Measure.map_apply measurable_fst
        ((measurable_prophetMax hX_meas) measurableSet_Ioi),
      Measure.map_fst_prod, measure_univ, one_smul]
    rfl
  have hALG_eq : P2 {p | z < thresholdAlg X' (sampleMaxThreshold S') p} =
      P {ω | z < thresholdAlg X τ ω} := by
    have hpre1 : {p : Ω × Ω | z < thresholdAlg X' (sampleMaxThreshold S') p} =
        f2 ⁻¹' {q | z < Ψ q} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Ψ, thresholdAlg_def, stopIndicator_def,
        X', f2]
      suffices hsum : (∑ i, X i p.1 * {ω' | sampleMaxThreshold S' ω' < X i ω'.1 ∧
          ∀ j < i, X j ω'.1 ≤ sampleMaxThreshold S' ω'}.indicator (fun _ ↦ (1 : ℝ)) p) =
          (∑ x, X x p.1 * {ω' | sampleMaxThreshold S' p < ω' x ∧
          ∀ j < x, ω' j ≤ sampleMaxThreshold S' p}.indicator (fun _ ↦ (1 : ℝ)) fun i ↦ X i p.1) by
        rw [hsum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
    have hpre2 : {ω : Ω | z < thresholdAlg X τ ω} = f1 ⁻¹' {q | z < Ψ q} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Ψ, thresholdAlg_def, stopIndicator_def, f1]
      suffices hsum : (∑ i, X i ω * {ω' | τ ω' < X i ω' ∧
          ∀ j < i, X j ω' ≤ τ ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) =
          (∑ x, X x ω * {ω' | τ ω < ω' x ∧
          ∀ j < x, ω' j ≤ τ ω}.indicator (fun _ ↦ (1 : ℝ)) fun i ↦ X i ω) by
        rw [hsum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
    have hP1 : P2 {p | z < thresholdAlg X' (sampleMaxThreshold S') p} =
        P2 (f2 ⁻¹' {q | z < Ψ q}) := by
      rw [hpre1]
    have hP2 : P {ω | z < thresholdAlg X τ ω} = P (f1 ⁻¹' {q | z < Ψ q}) := by
      rw [hpre2]
    rw [hP1, ← Measure.map_apply hf2 (measurableSet_lt measurable_const hΨ_meas),
      h_joint_eq, Measure.map_apply hf1 (measurableSet_lt measurable_const hΨ_meas),
      ← hP2]
  rw [hM_eq, hALG_eq] at h_main
  exact h_main

/-- Expectation recovery from pointwise tail dominance (Appendix A, line 469): integrating
$\mathbb{P}(\mathsf{ALG}(\tau) > z) \ge \frac{1}{2}\mathbb{P}(\mathsf{M} > z)$ over
$z \in (0, \infty)$ recovers $\mathbb{E}[\mathsf{ALG}(\tau)] \ge \frac{1}{2}\mathbb{E}[\mathsf{M}]$.
-/
theorem integral_thresholdAlg_ge_half_of_tail_dominance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω) (hX_int : ∀ i, Integrable (X i) P)
    {τ : Ω → ℝ} (hτ_meas : Measurable τ) (hτ_nn : ∀ ω, 0 ≤ τ ω)
    (h_tail : ∀ {z : ℝ}, 0 ≤ z →
      (1 / 2 : ℝ) * (P {ω | z < prophetMax X ω}).toReal ≤
        (P {ω | z < thresholdAlg X τ ω}).toReal) :
    (1 / 2 : ℝ) * (∫ ω, prophetMax X ω ∂P) ≤ ∫ ω, thresholdAlg X τ ω ∂P := by
  let M := prophetMax X
  let A := thresholdAlg X τ
  have hM_meas : Measurable M := measurable_prophetMax hX_meas
  have hA_meas : Measurable A := measurable_thresholdAlg hX_meas hτ_meas
  have hM_nn : ∀ ω, 0 ≤ M ω := prophetMax_nonneg X
  have hA_nn : ∀ ω, 0 ≤ A ω := thresholdAlg_nonneg hX_nn τ
  have hM_int : Integrable M P := integrable_prophetMax hX_meas hX_nn hX_int
  have hA_int : Integrable A P := integrable_thresholdAlg hX_meas hX_nn hX_int hτ_meas hτ_nn
  rw [integral_eq_lintegral_tail_toReal hM_meas hM_nn hM_int,
    integral_eq_lintegral_tail_toReal hA_meas hA_nn hA_int, ← integral_const_mul]
  exact setIntegral_mono_on
    (integrableOn_Ioi_const_mul_tail hM_meas hM_nn hM_int (by norm_num))
    (by simpa using integrableOn_Ioi_const_mul_tail hA_meas hA_nn hA_int zero_le_one)
    measurableSet_Ioi
    (fun z hz ↦ h_tail (le_of_lt hz))

end PointwiseTailDominance

end Papers.arxiv_2605_19871
