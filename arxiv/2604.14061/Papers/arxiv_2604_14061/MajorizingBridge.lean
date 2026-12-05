module

public import PaperLib.Probability.GenericChaining.FerniqueTalagrand
public import Papers.arxiv_2604_14061.MajorizingDefs

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Majorizing Measure Bridge and Gaussian Process Lower Bound

This module completes Section II-B and the Gaussian width / $\delta_2$ lower bound of
Jingbo Liu, *Two-Sided Bounds for Entropic Optimal Transport via a Rate-Distortion Integral*
(`arXiv:2604.14061v1`, `CC0 1.0`):

* `exists_mem_ennrealMajorizingIntegral_le_ennrealCellCost`: bounds $\min_{t \in A} I_\mu(t)$
  above by $2 \sqrt{2 \ln 2}$ times the admissible partition cell cost.
* `ennrealMajorizingDelta2_le_const_mul_ennrealGamma2` and `majorizingDelta2_le_const_mul_gamma2`:
  universal-constant bridge $\delta_2(A) \le 2 \sqrt{2 \ln 2} \, \gamma_2(A, d)$.
* `delta2LowerConst` and `delta2LowerConst_mul_majorizingDelta2_le_gaussianWidthFinset`:
  Gaussian width lower bound in terms of $\delta_2(A)$ via
  `ProbabilityTheory.fernique_talagrand_two_sided`.
* `toReal_setLIntegral_inf'_sqrt_div_log_ball_le_div_majorizingDelta2`: normalized rescaled
  min-integral lower bound on $\delta_2(A) / N$.

## Main declarations

* `Papers.«arxiv-2604.14061».exists_mem_ennrealMajorizingIntegral_le_ennrealCellCost`
* `Papers.«arxiv-2604.14061».ennrealMajorizingDelta2_le_const_mul_ennrealGamma2`
* `Papers.«arxiv-2604.14061».majorizingDelta2_le_const_mul_gamma2`
* `Papers.«arxiv-2604.14061».delta2LowerConst`
* `Papers.«arxiv-2604.14061».delta2LowerConst_mul_majorizingDelta2_le_gaussianWidthFinset`
* `Papers.«arxiv-2604.14061».toReal_setLIntegral_inf'_sqrt_div_log_ball_le_div_majorizingDelta2`

## Source correspondence

* `ISIT2026.tex`:
  - Section II-B (lines 194–209), Section III (line 299): `majorizingDelta2_le_const_mul_gamma2`,
    `delta2LowerConst`, `delta2LowerConst_mul_majorizingDelta2_le_gaussianWidthFinset`.
  - Section IV-A (lines 560–576):
    `toReal_setLIntegral_inf'_sqrt_div_log_ball_le_div_majorizingDelta2`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_14061

section MajorizingBridge

variable {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T]

private lemma setLIntegral_biUnion_finset_le {α ι : Type*} [MeasurableSpace α] (ν : Measure α)
    (s : Finset ι) (t : ι → Set α) (f : α → ℝ≥0∞) :
    ∫⁻ x in ⋃ i ∈ s, t i, f x ∂ν ≤ ∑ i ∈ s, ∫⁻ x in t i, f x ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
      exact (lintegral_union_le f (t i) (⋃ j ∈ s, t j)).trans (add_le_add le_rfl ih)

private lemma Ioc_subset_biUnion_range_Ioc (D : ℕ → ℝ) :
    ∀ H : ℕ, Set.Ioc (D H) (D 0) ⊆ ⋃ h ∈ Finset.range H, Set.Ioc (D (h + 1)) (D h)
  | 0 => by simp
  | H + 1 => fun r hr ↦ by
      rw [Finset.range_add_one]
      rcases le_or_gt r (D H) with hle | hgt
      · exact Set.mem_biUnion (Finset.mem_insert_self H (Finset.range H)) ⟨hr.1, hle⟩
      · obtain ⟨h, hh, hmem⟩ := Set.mem_iUnion₂.mp
          (Ioc_subset_biUnion_range_Ioc D H ⟨hgt, hr.2⟩)
        exact Set.mem_biUnion (Finset.mem_insert_of_mem hh) hmem

omit [MeasurableSpace T] in
private lemma exists_zero_quasiDiam_of_ennrealCellCost_ne_top {A : Finset T}
    {P : ℕ → Finset (Set T)} (hP : ProbabilityTheory.IsAdmissiblePartitionSeq (A : Set T) P)
    {t₀ : T} (hfin : ProbabilityTheory.ennrealCellCost (dist : T → T → ℝ) P t₀ ≠ ⊤) :
    ∃ H : ℕ, (ProbabilityTheory.quasiEDiam (dist : T → T → ℝ)
      (ProbabilityTheory.cellOf P H t₀)).toReal = 0 := by
  classical
  by_contra hno; push Not at hno
  let PosPairs : Finset (T × T) := (A ×ˢ A).filter (fun p ↦ 0 < dist p.1 p.2)
  have hex_pair : ∀ h : ℕ, ∃ p ∈ PosPairs, ENNReal.ofReal (dist p.1 p.2) ≤
      ProbabilityTheory.quasiEDiam (dist : T → T → ℝ)
        (ProbabilityTheory.cellOf P h t₀) := fun h ↦ by
    have hne0 : ProbabilityTheory.quasiEDiam (dist : T → T → ℝ)
        (ProbabilityTheory.cellOf P h t₀) ≠ 0 := fun h0 ↦ hno h (by simp [h0])
    have hnot_le : ¬ ∀ x ∈ ProbabilityTheory.cellOf P h t₀,
        ∀ y ∈ ProbabilityTheory.cellOf P h t₀, dist x y ≤ 0 := fun hall ↦ hne0 <|
      le_antisymm (ProbabilityTheory.quasiEDiam_le_iff.mpr fun x hx y hy ↦
        by simp [hall x hx y hy]) bot_le
    push Not at hnot_le; obtain ⟨x, hx, y, hy, hxy⟩ := hnot_le
    have hxA : x ∈ A := Finset.mem_coe.mp (hP.cellOf_subset h t₀ hx)
    have hyA : y ∈ A := Finset.mem_coe.mp (hP.cellOf_subset h t₀ hy)
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxA, hyA⟩, hxy⟩,
      ProbabilityTheory.ofReal_le_quasiEDiam hx hy⟩
  obtain ⟨p₀, hp₀, _⟩ := hex_pair 0
  have hPos_ne : PosPairs.Nonempty := ⟨p₀, hp₀⟩
  let δ : ℝ := PosPairs.inf' hPos_ne (fun p ↦ dist p.1 p.2)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hPos_ne).mpr fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hterm_ge : ∀ h : ℕ, ENNReal.ofReal δ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) *
      ProbabilityTheory.quasiEDiam (dist : T → T → ℝ)
        (ProbabilityTheory.cellOf P h t₀) := fun h ↦ by
    obtain ⟨p, hp, hple⟩ := hex_pair h
    have hδp : ENNReal.ofReal δ ≤ ENNReal.ofReal (dist p.1 p.2) :=
      ENNReal.ofReal_le_ofReal (Finset.inf'_le _ hp)
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) :=
      ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (Real.one_le_rpow one_le_two (by positivity))
    simpa only [one_mul] using mul_le_mul h1 (hδp.trans hple) bot_le bot_le
  let M : ℝ := (ProbabilityTheory.ennrealCellCost (dist : T → T → ℝ) P t₀).toReal
  let N : ℕ := Nat.floor (M / δ) + 1
  have hN_gt : M < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp <| by
    simp only [N, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (M / δ)
  have hN_le : ENNReal.ofReal ((N : ℝ) * δ) ≤
      ProbabilityTheory.ennrealCellCost (dist : T → T → ℝ) P t₀ := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast,
      ProbabilityTheory.ennrealCellCost_def]
    calc (N : ℝ≥0∞) * ENNReal.ofReal δ
        = ∑ _h ∈ Finset.range N, ENNReal.ofReal δ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ h ∈ Finset.range N, ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) *
            ProbabilityTheory.quasiEDiam (dist : T → T → ℝ) (ProbabilityTheory.cellOf P h t₀) :=
          Finset.sum_le_sum fun h _ ↦ hterm_ge h
      _ ≤ ∑' h : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) *
            ProbabilityTheory.quasiEDiam (dist : T → T → ℝ) (ProbabilityTheory.cellOf P h t₀) :=
          CompleteLattice.summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ bot_le)
  linarith [(ENNReal.ofReal_le_iff_le_toReal hfin).mp hN_le]

/-- Given a probability measure `μ` supported on a finite subset `A` and an admissible
partition sequence `P` of `A`, there exists a point `t₀ ∈ A` avoiding all light cells at every
scale `h` whose majorizing integral is bounded by
`2 * √(2 * log 2) * ProbabilityTheory.ennrealCellCost dist P t₀`. -/
theorem exists_mem_ennrealMajorizingIntegral_le_ennrealCellCost {A : Finset T}
    {μ : Measure T} (hμ : IsProbMeasureOnFinset A μ)
    {P : ℕ → Finset (Set T)} (hP : ProbabilityTheory.IsAdmissiblePartitionSeq (A : Set T) P) :
    ∃ t₀ ∈ A, ennrealMajorizingIntegral μ t₀ ≤
      ENNReal.ofReal (2 * Real.sqrt (2 * Real.log 2)) *
        ProbabilityTheory.ennrealCellCost (dist : T → T → ℝ) P t₀ := by
  classical
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let θ : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ (2 ^ k))⁻¹
  have hθ_pos : ∀ k, 0 < θ k := fun k ↦ by positivity
  let L : ℕ → Set T := fun k ↦ ⋃ C ∈ (P k).filter (fun C ↦ μ C < ENNReal.ofReal (θ k)), C
  have hμL : ∀ k : ℕ, μ (L k) ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) := fun k ↦ by
    let Fk := (P k).filter (fun C ↦ μ C < ENNReal.ofReal (θ k))
    have hcard : (Fk.card : ℝ) ≤ (2 : ℝ) ^ (2 ^ k) := by
      exact_mod_cast ((Finset.card_filter_le _ _).trans (hP.card_le k)).trans
        (ProbabilityTheory.admissibleCard_le_two_pow_two_pow k)
    calc μ (L k)
        ≤ ∑ C ∈ Fk, μ C := by simpa only [L, Fk, id_eq] using measure_biUnion_finset_le Fk id
      _ ≤ ∑ _C ∈ Fk, ENNReal.ofReal (θ k) :=
          Finset.sum_le_sum fun C hC ↦ (Finset.mem_filter.mp hC).2.le
      _ = ENNReal.ofReal ((Fk.card : ℝ) * θ k) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) := ENNReal.ofReal_le_ofReal <| by
          calc (Fk.card : ℝ) * θ k
              ≤ (2 : ℝ) ^ (2 ^ k) * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ (2 ^ k))⁻¹) :=
                mul_le_mul_of_nonneg_right hcard (hθ_pos k).le
            _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
                have h2ne : ((2 : ℝ) ^ (2 ^ k)) ≠ 0 := by positivity
                field_simp [h2ne]
  have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k =
      (1 / 2 : ℝ) - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hμUnion : μ (⋃ k : ℕ, L k) ≤ ENNReal.ofReal (1 / 2) := by
    refine (measure_iUnion_le L).trans (ENNReal.tsum_le_of_sum_range_le fun n ↦ ?_)
    calc ∑ k ∈ Finset.range n, μ (L k)
        ≤ ∑ k ∈ Finset.range n, ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) :=
          Finset.sum_le_sum fun k _ ↦ hμL k
      _ = ENNReal.ofReal (∑ k ∈ Finset.range n, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal <| by
          rw [hgeom n]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n by positivity]
  have hex_t₀ : ∃ t₀ ∈ A, t₀ ∉ ⋃ k : ℕ, L k := by
    by_contra hall; push Not at hall
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2) :=
      (hμ.measure_eq_one.symm.trans_le
        (measure_mono fun t ht ↦ hall t (Finset.mem_coe.mp ht))).trans hμUnion
    have hlt : ENNReal.ofReal (1 / 2) < (1 : ℝ≥0∞) :=
      ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    exact not_lt_of_ge h1 hlt
  obtain ⟨t₀, ht₀, ht₀_notMem⟩ := hex_t₀
  refine ⟨t₀, ht₀, ?_⟩
  have hC_heavy : ∀ k : ℕ,
      ENNReal.ofReal (θ k) ≤ μ (ProbabilityTheory.cellOf P k t₀) := fun k ↦ by
    by_contra hlt; push Not at hlt
    exact ht₀_notMem (Set.mem_iUnion.mpr ⟨k, Set.mem_biUnion
      (Finset.mem_filter.mpr ⟨hP.cellOf_mem k ht₀, hlt⟩) (hP.mem_cellOf_self k ht₀)⟩)
  have hc_pos : 0 < 2 * Real.sqrt (2 * Real.log 2) := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  by_cases hcost_top : ProbabilityTheory.ennrealCellCost (dist : T → T → ℝ) P t₀ = ⊤
  · rw [hcost_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']; exact le_top
  obtain ⟨H, hDH⟩ := exists_zero_quasiDiam_of_ennrealCellCost_ne_top hP hcost_top
  let C : ℕ → Set T := fun h ↦ ProbabilityTheory.cellOf P h t₀
  let ED : ℕ → ℝ≥0∞ := fun h ↦ ProbabilityTheory.quasiEDiam (dist : T → T → ℝ) (C h)
  let D : ℕ → ℝ := fun h ↦ (ED h).toReal
  have hED_lt_top : ∀ h : ℕ, ED h < ⊤ := fun h ↦
    ProbabilityTheory.quasiEDiam_lt_top_of_finite (A.finite_toSet.subset (hP.cellOf_subset h t₀))
  have hD_nonneg : ∀ h : ℕ, 0 ≤ D h := fun _ ↦ ENNReal.toReal_nonneg
  let f : ℝ → ℝ≥0∞ := ennrealMajorizingIntegrand μ t₀
  have hf_zero_of_gt : ∀ r > D 0, f r = 0 := fun r hr ↦ by
    have hA_sub : (A : Set T) ⊆ Metric.ball t₀ r := fun x hx ↦ by
      have hC0 : C 0 = (A : Set T) := hP.cellOf_zero ht₀
      have hxC0 : x ∈ C 0 := hC0.symm ▸ hx
      have hdist_le : dist x t₀ ≤ D 0 :=
        (ENNReal.ofReal_le_iff_le_toReal (hED_lt_top 0).ne).mp
          (ProbabilityTheory.ofReal_le_quasiEDiam hxC0 (hP.mem_cellOf_self 0 ht₀))
      exact Metric.mem_ball.mpr (lt_of_le_of_lt hdist_le hr)
    have hμ_ball : μ (Metric.ball t₀ r) = 1 :=
      le_antisymm prob_le_one (hμ.measure_eq_one ▸ measure_mono hA_sub)
    simp [f, ennrealMajorizingIntegrand_def, hμ_ball]
  have hIoi_split : Set.Ioi (0 : ℝ) ⊆ Set.Ioc 0 (D 0) ∪ Set.Ioi (D 0) := fun r hr ↦
    (le_or_gt r (D 0)).imp (fun hle ↦ ⟨hr, hle⟩) id
  have htail_zero : ∫⁻ r in Set.Ioi (D 0), f r = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (fun r hr ↦ hf_zero_of_gt r hr), lintegral_zero]
  have hstep_bound : ∀ h : ℕ, ∀ r ∈ Set.Ioc (D (h + 1)) (D h),
      f r ≤ ENNReal.ofReal (2 * Real.sqrt (2 * Real.log 2) * (2 : ℝ) ^ ((h : ℝ) / 2)) := by
    intro h r hr
    have hsub_ball : C (h + 1) ⊆ Metric.ball t₀ r := fun x hx ↦ by
      have hdist_le : dist x t₀ ≤ D (h + 1) :=
        (ENNReal.ofReal_le_iff_le_toReal (hED_lt_top (h + 1)).ne).mp
          (ProbabilityTheory.ofReal_le_quasiEDiam hx (hP.mem_cellOf_self (h + 1) ht₀))
      exact Metric.mem_ball.mpr (lt_of_le_of_lt hdist_le hr.1)
    have hθ_ge : ((2 : ℝ) ^ (2 ^ (h + 3)))⁻¹ ≤ θ (h + 1) := by
      have hexp : (h + 1) + 2 + 2 ^ (h + 1) ≤ 2 ^ (h + 3) := by
        have h1 : h + 1 ≤ 2 ^ h := Nat.succ_le_of_lt Nat.lt_two_pow_self
        have h2 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
        have h3 : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
        have h4 : 2 ^ (h + 3) = 8 * 2 ^ h := by ring
        omega
      have hθ_eq : θ (h + 1) = ((2 : ℝ) ^ ((h + 1) + 2 + 2 ^ (h + 1)))⁻¹ := by
        have h4 : (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ := by norm_num
        have h2 : (1 / 2 : ℝ) ^ (h + 1) = ((2 : ℝ) ^ (h + 1))⁻¹ := by rw [one_div, inv_pow]
        dsimp only [θ]; rw [h4, h2, ← mul_inv, ← mul_inv, ← pow_add, ← pow_add]; congr 2; ring
      rw [hθ_eq]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two hexp)
    have hball_pos_enn : ENNReal.ofReal (((2 : ℝ) ^ (2 ^ (h + 3)))⁻¹) ≤ μ (Metric.ball t₀ r) :=
      (ENNReal.ofReal_le_ofReal hθ_ge).trans ((hC_heavy (h + 1)).trans (measure_mono hsub_ball))
    have hball_ne0 : μ (Metric.ball t₀ r) ≠ 0 :=
      ((ENNReal.ofReal_pos.mpr (by positivity)).trans_le hball_pos_enn).ne'
    have hball_ge : ((2 : ℝ) ^ (2 ^ (h + 3)))⁻¹ ≤ (μ (Metric.ball t₀ r)).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp hball_pos_enn
    have hdiv_le : 1 / (μ (Metric.ball t₀ r)).toReal ≤ (2 : ℝ) ^ (2 ^ (h + 3)) :=
      one_div (μ (Metric.ball t₀ r)).toReal ▸ inv_le_of_inv_le₀ (by positivity) hball_ge
    have hlog_le : Real.log (1 / (μ (Metric.ball t₀ r)).toReal) ≤
        (2 * Real.sqrt (2 * Real.log 2) * (2 : ℝ) ^ ((h : ℝ) / 2)) ^ 2 := by
      have hpos : 0 < 1 / (μ (Metric.ball t₀ r)).toReal :=
        div_pos zero_lt_one (lt_of_lt_of_le (by positivity) hball_ge)
      calc Real.log (1 / (μ (Metric.ball t₀ r)).toReal)
          ≤ Real.log ((2 : ℝ) ^ (2 ^ (h + 3))) := Real.log_le_log hpos hdiv_le
        _ = (2 ^ (h + 3) : ℕ) * Real.log 2 := Real.log_pow 2 (2 ^ (h + 3))
        _ = (2 * Real.sqrt (2 * Real.log 2) * (2 : ℝ) ^ ((h : ℝ) / 2)) ^ 2 := by
            have hp2 : ((2 : ℝ) ^ ((h : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ h := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ ((h : ℝ) / 2)) 2, ← Real.rpow_mul zero_le_two,
                show (h : ℝ) / 2 * ((2 : ℕ) : ℝ) = (h : ℝ) by push_cast; ring, Real.rpow_natCast]
            have hlog2 : 0 ≤ 2 * Real.log 2 := by
              have := Real.log_nonneg one_le_two; positivity
            calc ((2 ^ (h + 3) : ℕ) : ℝ) * Real.log 2
                = 4 * (2 * Real.log 2) * (2 : ℝ) ^ h := by push_cast; ring
              _ = 4 * (Real.sqrt (2 * Real.log 2)) ^ 2 * ((2 : ℝ) ^ ((h : ℝ) / 2)) ^ 2 := by
                  rw [Real.sq_sqrt hlog2, hp2]
              _ = (2 * Real.sqrt (2 * Real.log 2) * (2 : ℝ) ^ ((h : ℝ) / 2)) ^ 2 := by ring
    dsimp only [f]
    rw [ennrealMajorizingIntegrand_of_ne_zero hball_ne0]
    exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt hlog_le).trans_eq
      (Real.sqrt_sq (by positivity)))
  have hIoc_cov : Set.Ioc (0 : ℝ) (D 0) ⊆ ⋃ h ∈ Finset.range H, Set.Ioc (D (h + 1)) (D h) := by
    have hDH' : D H = 0 := hDH; rw [← hDH']; exact Ioc_subset_biUnion_range_Ioc D H
  rw [ennrealMajorizingIntegral_def]
  calc ∫⁻ r in Set.Ioi (0 : ℝ), f r
      ≤ (∫⁻ r in Set.Ioc 0 (D 0), f r) + ∫⁻ r in Set.Ioi (D 0), f r :=
        (lintegral_mono_set hIoi_split).trans (lintegral_union_le f _ _)
    _ = ∫⁻ r in Set.Ioc 0 (D 0), f r := by rw [htail_zero, add_zero]
    _ ≤ ∑ h ∈ Finset.range H, ∫⁻ r in Set.Ioc (D (h + 1)) (D h), f r :=
        (lintegral_mono_set hIoc_cov).trans (setLIntegral_biUnion_finset_le _ _ _ _)
    _ ≤ ∑ h ∈ Finset.range H, ENNReal.ofReal (2 * Real.sqrt (2 * Real.log 2)) *
          (ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) * ED h) :=
        Finset.sum_le_sum fun h _ ↦ by
          calc ∫⁻ r in Set.Ioc (D (h + 1)) (D h), f r
              ≤ ∫⁻ _r in Set.Ioc (D (h + 1)) (D h),
                  ENNReal.ofReal (2 * Real.sqrt (2 * Real.log 2) * (2 : ℝ) ^ ((h : ℝ) / 2)) :=
                setLIntegral_mono' measurableSet_Ioc (hstep_bound h)
            _ = ENNReal.ofReal (2 * Real.sqrt (2 * Real.log 2) * (2 : ℝ) ^ ((h : ℝ) / 2)) *
                  ENNReal.ofReal (D h - D (h + 1)) := by
                rw [setLIntegral_const, Real.volume_Ioc]
            _ ≤ ENNReal.ofReal (2 * Real.sqrt (2 * Real.log 2)) *
                  (ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) * ED h) := by
                rw [ENNReal.ofReal_mul hc_pos.le, mul_assoc]
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ bot_le) bot_le
                exact (ENNReal.ofReal_le_ofReal (sub_le_self _ (hD_nonneg (h + 1)))).trans_eq
                  (ENNReal.ofReal_toReal (hED_lt_top h).ne)
    _ ≤ ENNReal.ofReal (2 * Real.sqrt (2 * Real.log 2)) *
          ProbabilityTheory.ennrealCellCost (dist : T → T → ℝ) P t₀ := by
        rw [← Finset.mul_sum, ProbabilityTheory.ennrealCellCost_def]
        exact mul_le_mul_of_nonneg_left
          (CompleteLattice.summable.sum_le_tsum (Finset.range H) (fun _ _ ↦ bot_le)) bot_le

/-- **Extended-real bridge inequality from $\delta_2(A)$ to Talagrand's generic chaining functional
$\gamma_2(A, d)$**: `\delta_2(A) \le 2 \sqrt{2 \ln 2} \, \gamma_2(A, d)`. -/
theorem ennrealMajorizingDelta2_le_const_mul_ennrealGamma2 (A : Finset T) :
    ennrealMajorizingDelta2 A ≤
      ENNReal.ofReal (2 * Real.sqrt (2 * Real.log 2)) *
        ProbabilityTheory.ennrealGamma2 (A : Set T) (dist : T → T → ℝ) := by
  by_cases hA : A.Nonempty
  · rw [ennrealMajorizingDelta2_of_nonempty hA]
    have hc_pos : 0 < 2 * Real.sqrt (2 * Real.log 2) := by
      have : 0 < Real.log 2 := Real.log_pos one_lt_two
      positivity
    conv_rhs =>
      rw [ProbabilityTheory.ennrealGamma2_def,
        ENNReal.mul_iInf fun h ↦ (ENNReal.ofReal_ne_top h).elim]
    refine le_iInf fun P ↦ ?_
    by_cases hP : ProbabilityTheory.IsAdmissiblePartitionSeq (A : Set T) P
    · simp only [hP, iInf_pos]
      refine iSup₂_le fun μ hμ ↦ ?_
      obtain ⟨t₀, ht₀, ht₀_le⟩ :=
        exists_mem_ennrealMajorizingIntegral_le_ennrealCellCost hμ hP
      have hsup : ProbabilityTheory.ennrealCellCost (dist : T → T → ℝ) P t₀ ≤
          ⨆ x ∈ (A : Set T), ProbabilityTheory.ennrealCellCost (dist : T → T → ℝ) P x :=
        le_iSup₂_of_le t₀ (Finset.mem_coe.mpr ht₀) le_rfl
      exact (Finset.inf'_le _ ht₀).trans
        (ht₀_le.trans (mul_le_mul_of_nonneg_left hsup bot_le))
    · simp only [hP, iInf_false, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
      exact le_top
  · rw [ennrealMajorizingDelta2_def, dite_eq_right hA]; exact bot_le

/-- For every finite subset `A : Finset T`, `ennrealMajorizingDelta2 A < ⊤`. -/
theorem ennrealMajorizingDelta2_lt_top (A : Finset T) :
    ennrealMajorizingDelta2 A < ⊤ :=
  (ennrealMajorizingDelta2_le_const_mul_ennrealGamma2 A).trans_lt <|
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ProbabilityTheory.isPseudoQuasiMetric_dist.ennrealGamma2_lt_top_of_finite A.finite_toSet)

/-- For every finite subset `A : Finset T`, `ennrealMajorizingDelta2 A ≠ ⊤`. -/
theorem ennrealMajorizingDelta2_ne_top (A : Finset T) :
    ennrealMajorizingDelta2 A ≠ ⊤ :=
  (ennrealMajorizingDelta2_lt_top A).ne

/-- **Real-valued bridge inequality from `majorizingDelta2 A` to Talagrand's generic chaining
functional `ProbabilityTheory.gamma2 (A : Set T) dist`**:
`majorizingDelta2 A ≤ 2 * √(2 * log 2) * ProbabilityTheory.gamma2 (A : Set T) dist`. -/
theorem majorizingDelta2_le_const_mul_gamma2 (A : Finset T) :
    majorizingDelta2 A ≤
      2 * Real.sqrt (2 * Real.log 2) *
        ProbabilityTheory.gamma2 (A : Set T) (dist : T → T → ℝ) := by
  have hc : 0 ≤ 2 * Real.sqrt (2 * Real.log 2) := by positivity
  have hfin : ENNReal.ofReal (2 * Real.sqrt (2 * Real.log 2)) *
      ProbabilityTheory.ennrealGamma2 (A : Set T) (dist : T → T → ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ProbabilityTheory.isPseudoQuasiMetric_dist.ennrealGamma2_lt_top_of_finite A.finite_toSet).ne
  have h := ENNReal.toReal_mono hfin (ennrealMajorizingDelta2_le_const_mul_ennrealGamma2 A)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ← majorizingDelta2_def,
    ← ProbabilityTheory.gamma2_def] at h

/-- Real-valued lower bound on `majorizingDelta2 A` from any probability distribution `μ` on `A`. -/
theorem toReal_inf'_ennrealMajorizingIntegral_le_majorizingDelta2 {A : Finset T}
    (hA : A.Nonempty) {μ : Measure T} (hμ : IsProbMeasureOnFinset A μ) :
    (A.inf' hA (fun t ↦ ennrealMajorizingIntegral μ t)).toReal ≤ majorizingDelta2 A := by
  rw [majorizingDelta2_def]
  exact ENNReal.toReal_mono (ennrealMajorizingDelta2_ne_top A)
    (inf'_ennrealMajorizingIntegral_le_ennrealMajorizingDelta2 hA hμ)

/-- Real-valued min-integral lower bound on `majorizingDelta2 A` from any probability distribution
`μ` on `A`. -/
theorem toReal_lintegral_inf'_le_majorizingDelta2 {A : Finset T}
    (hA : A.Nonempty) {μ : Measure T} (hμ : IsProbMeasureOnFinset A μ) :
    (∫⁻ r in Set.Ioi (0 : ℝ),
      A.inf' hA (fun t ↦
        ENNReal.ofReal (Real.sqrt (Real.log (1 / (μ (Metric.ball t r)).toReal))))).toReal ≤
      majorizingDelta2 A := by
  rw [majorizingDelta2_def]
  exact ENNReal.toReal_mono (ennrealMajorizingDelta2_ne_top A)
    (lintegral_inf'_le_ennrealMajorizingDelta2 hA hμ)

/-- Normalized rescaled min-integral lower bound on `majorizingDelta2 A / N`. -/
theorem toReal_setLIntegral_inf'_sqrt_div_log_ball_le_div_majorizingDelta2 {A : Finset T}
    (hA : A.Nonempty) {μ : Measure T} (hμ : IsProbMeasureOnFinset A μ) {N : ℕ} (hN : 0 < N) :
    (∫⁻ σ in Set.Ioi (0 : ℝ),
      A.inf' hA (fun t ↦ ENNReal.ofReal
        (Real.sqrt ((1 / (N : ℝ)) *
          Real.log (1 / (μ (Metric.ball t (Real.sqrt N * σ))).toReal))))).toReal ≤
      majorizingDelta2 A / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrt_pos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hfactor : ∀ (t : T) (σ : ℝ),
      ENNReal.ofReal (Real.sqrt (Real.log (1 / (μ (Metric.ball t (Real.sqrt N * σ))).toReal))) =
        ENNReal.ofReal (Real.sqrt N) * ENNReal.ofReal (Real.sqrt ((1 / (N : ℝ)) *
          Real.log (1 / (μ (Metric.ball t (Real.sqrt N * σ))).toReal))) := fun t σ ↦ by
    rw [← ENNReal.ofReal_mul hsqrt_pos.le, ← Real.sqrt_mul hN_pos.le,
      mul_left_comm, ← Real.mul_self_sqrt hN_pos.le]
    congr 2; field_simp [hsqrt_pos.ne']
  have hle :
      ENNReal.ofReal (N : ℝ) *
        (∫⁻ σ in Set.Ioi (0 : ℝ),
          A.inf' hA (fun t ↦ ENNReal.ofReal (Real.sqrt ((1 / (N : ℝ)) *
            Real.log (1 / (μ (Metric.ball t (Real.sqrt N * σ))).toReal))))) ≤
        ennrealMajorizingDelta2 A := by
    refine le_trans ?_ (lintegral_inf'_le_ennrealMajorizingDelta2 hA hμ)
    rw [setLIntegral_inf'_sqrt_log_ball_rescale hA μ hN]
    have hN_split : ENNReal.ofReal (N : ℝ) =
        ENNReal.ofReal (Real.sqrt N) * ENNReal.ofReal (Real.sqrt N) := by
      rw [← ENNReal.ofReal_mul hsqrt_pos.le, Real.mul_self_sqrt hN_pos.le]
    rw [hN_split, mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_of_nonneg_left (lintegral_mono fun σ ↦ Finset.le_inf' hA _ fun t ht ↦ ?_)
      bot_le
    exact (mul_le_mul_of_nonneg_left (Finset.inf'_le _ ht) bot_le).trans_eq (hfactor t σ).symm
  have htoReal := ENNReal.toReal_mono (ennrealMajorizingDelta2_ne_top A) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hN_pos.le, ← majorizingDelta2_def] at htoReal
  exact (le_div_iff₀' hN_pos).mpr htoReal

/-- Explicit universal constant `c > 0` such that
`c * majorizingDelta2 A ≤ ProbabilityTheory.gaussianWidthFinset A` for every finite subset `A` of a
finite-dimensional real inner product space. -/
def delta2LowerConst : ℝ :=
  ProbabilityTheory.ferniqueTalagrandLowerConst / (2 * Real.sqrt (2 * Real.log 2))

/-- Definitional unfolding of `delta2LowerConst`. -/
theorem delta2LowerConst_def :
    delta2LowerConst =
      ProbabilityTheory.ferniqueTalagrandLowerConst / (2 * Real.sqrt (2 * Real.log 2)) := by
  rfl

/-- Strict positivity of `delta2LowerConst`. -/
theorem delta2LowerConst_pos : 0 < delta2LowerConst := by
  rw [delta2LowerConst_def]
  have h1 := ProbabilityTheory.ferniqueTalagrandLowerConst_pos
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  positivity

/-- **Majorizing measure lower bound for Gaussian processes in terms of $\delta_2(A)$**:
for any finite subset `A` of a finite-dimensional real inner product space `E`,
`delta2LowerConst * majorizingDelta2 A ≤ ProbabilityTheory.gaussianWidthFinset A`. -/
theorem delta2LowerConst_mul_majorizingDelta2_le_gaussianWidthFinset
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (A : Finset E) :
    delta2LowerConst * majorizingDelta2 A ≤ ProbabilityTheory.gaussianWidthFinset A := by
  have hc_pos : 0 < 2 * Real.sqrt (2 * Real.log 2) := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  calc delta2LowerConst * majorizingDelta2 A
      ≤ delta2LowerConst *
          (2 * Real.sqrt (2 * Real.log 2) *
            ProbabilityTheory.gamma2 (A : Set E) (dist : E → E → ℝ)) :=
        mul_le_mul_of_nonneg_left (majorizingDelta2_le_const_mul_gamma2 A) delta2LowerConst_pos.le
    _ = ProbabilityTheory.ferniqueTalagrandLowerConst *
          ProbabilityTheory.gamma2 (A : Set E) (dist : E → E → ℝ) := by
        rw [delta2LowerConst_def, ← mul_assoc, div_mul_cancel₀ _ hc_pos.ne']
    _ ≤ ProbabilityTheory.gaussianWidthFinset A :=
        (ProbabilityTheory.fernique_talagrand_two_sided A).1

end MajorizingBridge

end Papers.arxiv_2604_14061

end
