module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christina Giannitsi and José Madrid,
   "Exponential decay of threshold correlations for symmetric periodic functions",
   arXiv:2610.38135 (v1), https://arxiv.org/abs/2610.38135. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Subadditive
public import Papers.arxiv_2610_38135.Defs

import PaperLib.MeasureTheory.Integral.PeriodicAveraging

/-!
# Submultiplicativity and Existence of the Exponential Threshold Decay Rate

This module formalizes Section 5 (`\label{sec:rate}`) of Christina Giannitsi and José Madrid,
*"Exponential decay of threshold correlations for symmetric periodic functions"*
(`arXiv:2610.38135v1`):

1. **Asymptotic independence under integer torus dilations**: for any measurable sets
   `E, F ⊆ UnitAddCircle`, the normalized Haar measure of `E ∩ {t ∈ 𝕋 | K • t ∈ F}` converges to
   `m(E) * m(F)` as `K → ∞` (`Papers.arxiv_2610_38135.tendsto_measureReal_inter_preimage_nsmul`),
   proved via Fejér weak-$L^1_{\mathrm{loc}}(\mathbb{R})$ averaging on `[0, 1]`.
2. **Dilation decoupling of threshold sets and probabilities**: for any antipodal wave `f ∈ 𝒲`,
   threshold `0 ≤ α`, nonempty `A : Finset ℕ`, and `B : Finset ℕ`,
   `P_α(A ∪ K · B) → m(S_α^+(A)) m(S_α^+(B)) + m(S_α^-(A)) m(S_α^-(B)) ≤ P_α(A) P_α(B)` as
   `K → ∞` (`Papers.arxiv_2610_38135.tendsto_thresholdProb_union_image_mul`,
   `Papers.arxiv_2610_38135.measureReal_pos_mul_add_neg_mul_le_thresholdProb_mul`).
3. **Submultiplicativity and Fekete convergence**: for every `f ∈ 𝒲` and `0 ≤ α`, the extremal
   threshold correlation sequence `n ↦ F_α(n)` (`Papers.arxiv_2610_38135.minThresholdProb`)
   satisfies `F_α(n + m) ≤ F_α(n) * F_α(m)` (`Papers.arxiv_2610_38135.minThresholdProb_add_le`,
   `Papers.arxiv_2610_38135.submultiplicative_minThresholdProb`), and its `n`-th roots
   `F_α(n)^{1 / n}` converge as `n → ∞` to
   `Papers.arxiv_2610_38135.thresholdDecayRate f α = inf_{n ≥ 1} F_α(n)^{1 / n}`
   (`Papers.arxiv_2610_38135.tendsto_minThresholdProb_rpow`,
   `Papers.arxiv_2610_38135.exists_tendsto_minThresholdProb_rpow`).

## Main declarations

* `Papers.arxiv_2610_38135.thresholdSet_empty`, `Papers.arxiv_2610_38135.thresholdProb_empty`,
  `Papers.arxiv_2610_38135.freqSets_zero`, `Papers.arxiv_2610_38135.minThresholdProb_zero`
* `Papers.arxiv_2610_38135.tendsto_measureReal_inter_preimage_nsmul`
* `Papers.arxiv_2610_38135.posThresholdSet_union_image_mul`,
  `Papers.arxiv_2610_38135.negThresholdSet_union_image_mul`,
  `Papers.arxiv_2610_38135.tendsto_measureReal_posThresholdSet_union_image_mul`,
  `Papers.arxiv_2610_38135.tendsto_measureReal_negThresholdSet_union_image_mul`,
  `Papers.arxiv_2610_38135.tendsto_thresholdProb_union_image_mul`,
  `Papers.arxiv_2610_38135.measureReal_pos_mul_add_neg_mul_le_thresholdProb_mul`
* `Papers.arxiv_2610_38135.union_image_mul_mem_freqSets`,
  `Papers.arxiv_2610_38135.minThresholdProb_add_le`,
  `Papers.arxiv_2610_38135.submultiplicative_minThresholdProb`
* `Papers.arxiv_2610_38135.thresholdDecayRate`,
  `Papers.arxiv_2610_38135.thresholdDecayRate_le_rpow`,
  `Papers.arxiv_2610_38135.thresholdDecayRate_pow_le_minThresholdProb`,
  `Papers.arxiv_2610_38135.tendsto_minThresholdProb_inv_rpow`,
  `Papers.arxiv_2610_38135.tendsto_minThresholdProb_rpow`,
  `Papers.arxiv_2610_38135.exists_tendsto_minThresholdProb_rpow`

## Source correspondence

* Section 5 (`\label{sec:rate}`), torus dilation mixing identity:
  `Papers.arxiv_2610_38135.tendsto_measureReal_inter_preimage_nsmul`,
  `Papers.arxiv_2610_38135.posThresholdSet_union_image_mul`,
  `Papers.arxiv_2610_38135.negThresholdSet_union_image_mul`,
  `Papers.arxiv_2610_38135.tendsto_thresholdProb_union_image_mul`,
  `Papers.arxiv_2610_38135.measureReal_pos_mul_add_neg_mul_le_thresholdProb_mul`.
* Section 5, `\label{prop:submultiplicative}`:
  `Papers.arxiv_2610_38135.minThresholdProb_add_le`,
  `Papers.arxiv_2610_38135.submultiplicative_minThresholdProb`,
  `Papers.arxiv_2610_38135.thresholdDecayRate`,
  `Papers.arxiv_2610_38135.tendsto_minThresholdProb_rpow`,
  `Papers.arxiv_2610_38135.exists_tendsto_minThresholdProb_rpow`.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2610_38135

/-! ### Empty-set and zero-frequency values -/

@[simp, grind =]
theorem thresholdSet_empty (f : ℝ → ℝ) (α : ℝ) : thresholdSet f α ∅ = univ := by
  rw [thresholdSet_def, posThresholdSet_empty, negThresholdSet_empty, union_self]

@[simp, grind =]
theorem thresholdProb_empty (f : ℝ → ℝ) (α : ℝ) : thresholdProb f α ∅ = 1 := by
  rw [thresholdProb_def, thresholdSet_empty]
  simp [measureReal_def]

@[simp, grind =]
theorem freqSets_zero : freqSets 0 = {∅} := by
  ext A
  simp only [mem_freqSets_iff, mem_singleton_iff, Finset.card_eq_zero]
  exact ⟨fun h ↦ h.2, by rintro rfl; simp⟩

/-- At `n = 0` frequencies, the extremal threshold correlation evaluates to `1`. -/
@[simp, grind =]
theorem minThresholdProb_zero (f : ℝ → ℝ) (α : ℝ) : minThresholdProb f α 0 = 1 := by
  rw [minThresholdProb_eq_sInf_freqSets, freqSets_zero, image_singleton, csInf_singleton,
    thresholdProb_empty]

/-! ### Asymptotic independence under integer torus dilations -/

private lemma integral_Icc_indicator_coe {S : Set UnitAddCircle} (hS : MeasurableSet S) :
    ∫ s in Icc (0 : ℝ) 1, S.indicator (fun _ ↦ (1 : ℝ)) (s : UnitAddCircle) =
      volume.real S := by
  have hIoc : Ioc (0 : ℝ) 1 = Ioc 0 (0 + 1) := by rw [zero_add]
  rw [integral_Icc_eq_integral_Ioc, hIoc,
    UnitAddCircle.integral_preimage 0 (S.indicator (fun _ ↦ (1 : ℝ))),
    integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]

/-- Asymptotic independence under integer torus dilations: for any measurable sets
`E, F ⊆ UnitAddCircle`, `m(E ∩ {t ∈ 𝕋 | K • t ∈ F}) → m(E) * m(F)` as `K → ∞`. -/
theorem tendsto_measureReal_inter_preimage_nsmul {E F : Set UnitAddCircle}
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    Tendsto (fun K : ℕ ↦ volume.real (E ∩ {t : UnitAddCircle | K • t ∈ F}))
      atTop (𝓝 (volume.real E * volume.real F)) := by
  let g : ℝ → ℝ := fun s ↦ F.indicator (fun _ ↦ (1 : ℝ)) (s : UnitAddCircle)
  let φ : ℝ → ℝ := fun s ↦ E.indicator (fun _ ↦ (1 : ℝ)) (s : UnitAddCircle)
  have hg_per : Function.Periodic g 1 := fun s ↦ by simp only [g, AddCircle.coe_add_period]
  have hg_meas : Measurable g := (measurable_const.indicator hF).comp AddCircle.measurable_mk'
  have hφ_meas : Measurable φ := (measurable_const.indicator hE).comp AddCircle.measurable_mk'
  have hg_bdd : ∀ s, |g s| ≤ 1 := fun s ↦ by
    by_cases hs : (s : UnitAddCircle) ∈ F <;> simp [g, hs]
  have hφ_bdd : ∀ s, |φ s| ≤ 1 := fun s ↦ by
    by_cases hs : (s : UnitAddCircle) ∈ E <;> simp [φ, hs]
  have hint : IntervalIntegrable g volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact IntegrableOn.of_bound measure_Icc_lt_top hg_meas.aestronglyMeasurable 1
      (ae_of_all _ fun s ↦ by simpa [Real.norm_eq_abs] using hg_bdd s)
  let ε : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ)⁻¹
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hweak :=
    (tendstoWeaklyL1LocOn_iff.mp
      (hg_per.tendstoWeaklyL1LocOn_comp_div zero_lt_one hint hε_pos hε_lim))
      0 1 zero_le_one (subset_univ _)
  have hlim := hweak.tendsto_mul hφ_meas.aestronglyMeasurable ⟨1, ae_of_all _ hφ_bdd⟩
  have hlhs (k : ℕ) : ∫ s in Icc (0 : ℝ) 1, g (s / ε k) * φ s =
      volume.real (E ∩ {t : UnitAddCircle | (k + 1) • t ∈ F}) := by
    have hpt (s : ℝ) : g (s / ε k) * φ s =
        (E ∩ {t : UnitAddCircle | (k + 1) • t ∈ F}).indicator (fun _ ↦ (1 : ℝ))
          (s : UnitAddCircle) := by
      have hcoe : ((s / ε k : ℝ) : UnitAddCircle) = (k + 1) • (s : UnitAddCircle) := by
        rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
        congr 1
        simp [ε, div_inv_eq_mul, mul_comm]
      dsimp only [g, φ]
      rw [hcoe]
      by_cases hsE : (s : UnitAddCircle) ∈ E <;>
        by_cases hsF : (k + 1) • (s : UnitAddCircle) ∈ F <;>
        simp [hsE, hsF]
    have hmeas_inter : MeasurableSet (E ∩ {t : UnitAddCircle | (k + 1) • t ∈ F}) :=
      hE.inter (hF.preimage (continuous_const_smul (k + 1)).measurable)
    simp_rw [hpt]
    exact integral_Icc_indicator_coe hmeas_inter
  have hrhs : ∫ s in Icc (0 : ℝ) 1, ((1 : ℝ)⁻¹ * ∫ x in (0 : ℝ)..1, g x) * φ s =
      volume.real E * volume.real F := by
    have hint_g : ∫ x in (0 : ℝ)..1, g x = volume.real F := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      exact integral_Icc_indicator_coe hF
    rw [hint_g, inv_one, one_mul, integral_const_mul, integral_Icc_indicator_coe hE, mul_comm]
  simp_rw [hlhs, hrhs] at hlim
  exact (tendsto_add_atTop_iff_nat 1).mp hlim

/-! ### Dilation decoupling of threshold sets and probabilities -/

/-- Decomposition `S_α^+(A ∪ K · B) = S_α^+(A) ∩ {t ∈ 𝕋 | K • t ∈ S_α^+(B)}`. -/
theorem posThresholdSet_union_image_mul (f : ℝ → ℝ) (α : ℝ) (K : ℕ) (A B : Finset ℕ) :
    posThresholdSet f α (A ∪ B.image (K * ·)) =
      posThresholdSet f α A ∩ {t : UnitAddCircle | K • t ∈ posThresholdSet f α B} := by
  rw [posThresholdSet_union, posThresholdSet_image_mul]

/-- Decomposition `S_α^-(A ∪ K · B) = S_α^-(A) ∩ {t ∈ 𝕋 | K • t ∈ S_α^-(B)}`. -/
theorem negThresholdSet_union_image_mul (f : ℝ → ℝ) (α : ℝ) (K : ℕ) (A B : Finset ℕ) :
    negThresholdSet f α (A ∪ B.image (K * ·)) =
      negThresholdSet f α A ∩ {t : UnitAddCircle | K • t ∈ negThresholdSet f α B} := by
  rw [negThresholdSet_union, negThresholdSet_image_mul]

/-- Asymptotic independence of positive threshold sets under frequency dilation: for any
`f ∈ 𝒲`, `α : ℝ`, and `A, B : Finset ℕ`, `m(S_α^+(A ∪ K · B)) → m(S_α^+(A)) * m(S_α^+(B))` as
`K → ∞`. -/
theorem tendsto_measureReal_posThresholdSet_union_image_mul {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    (α : ℝ) (A B : Finset ℕ) :
    Tendsto (fun K : ℕ ↦ volume.real (posThresholdSet f α (A ∪ B.image (K * ·))))
      atTop (𝓝 (volume.real (posThresholdSet f α A) * volume.real (posThresholdSet f α B))) := by
  simp_rw [posThresholdSet_union_image_mul]
  exact tendsto_measureReal_inter_preimage_nsmul
    (measurableSet_posThresholdSet hf α A) (measurableSet_posThresholdSet hf α B)

/-- Asymptotic independence of negative threshold sets under frequency dilation: for any
`f ∈ 𝒲`, `α : ℝ`, and `A, B : Finset ℕ`, `m(S_α^-(A ∪ K · B)) → m(S_α^-(A)) * m(S_α^-(B))` as
`K → ∞`. -/
theorem tendsto_measureReal_negThresholdSet_union_image_mul {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    (α : ℝ) (A B : Finset ℕ) :
    Tendsto (fun K : ℕ ↦ volume.real (negThresholdSet f α (A ∪ B.image (K * ·))))
      atTop (𝓝 (volume.real (negThresholdSet f α A) * volume.real (negThresholdSet f α B))) := by
  simp_rw [negThresholdSet_union_image_mul]
  exact tendsto_measureReal_inter_preimage_nsmul
    (measurableSet_negThresholdSet hf α A) (measurableSet_negThresholdSet hf α B)

/-- Asymptotic limit of the combined threshold probability `P_α(A ∪ K · B)` as `K → ∞` for an
antipodal wave `f ∈ 𝒲`, threshold `0 ≤ α`, nonempty `A : Finset ℕ`, and `B : Finset ℕ`. -/
theorem tendsto_thresholdProb_union_image_mul {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) {A : Finset ℕ} (hA : A.Nonempty) (B : Finset ℕ) :
    Tendsto (fun K : ℕ ↦ thresholdProb f α (A ∪ B.image (K * ·))) atTop
      (𝓝 (volume.real (posThresholdSet f α A) * volume.real (posThresholdSet f α B) +
        volume.real (negThresholdSet f α A) * volume.real (negThresholdSet f α B))) := by
  have heq (K : ℕ) : thresholdProb f α (A ∪ B.image (K * ·)) =
      volume.real (posThresholdSet f α (A ∪ B.image (K * ·))) +
        volume.real (negThresholdSet f α (A ∪ B.image (K * ·))) :=
    thresholdProb_eq_add hf hα₀ (hA.mono Finset.subset_union_left)
  simp_rw [heq]
  exact (tendsto_measureReal_posThresholdSet_union_image_mul hf α A B).add
    (tendsto_measureReal_negThresholdSet_union_image_mul hf α A B)

/-- Upper bound `m(S_α^+(A)) m(S_α^+(B)) + m(S_α^-(A)) m(S_α^-(B)) ≤ P_α(A) P_α(B)` for `f ∈ 𝒲`,
`0 ≤ α`, and nonempty `A, B : Finset ℕ`. -/
theorem measureReal_pos_mul_add_neg_mul_le_thresholdProb_mul {f : ℝ → ℝ} (hf : IsAntipodalWave f)
    {α : ℝ} (hα₀ : 0 ≤ α) {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty) :
    volume.real (posThresholdSet f α A) * volume.real (posThresholdSet f α B) +
      volume.real (negThresholdSet f α A) * volume.real (negThresholdSet f α B) ≤
        thresholdProb f α A * thresholdProb f α B := by
  rw [thresholdProb_eq_add hf hα₀ hA, thresholdProb_eq_add hf hα₀ hB]
  have hpA : 0 ≤ volume.real (posThresholdSet f α A) := measureReal_nonneg
  have hnA : 0 ≤ volume.real (negThresholdSet f α A) := measureReal_nonneg
  have hpB : 0 ≤ volume.real (posThresholdSet f α B) := measureReal_nonneg
  have hnB : 0 ≤ volume.real (negThresholdSet f α B) := measureReal_nonneg
  nlinarith

/-! ### Disjoint dilated unions, submultiplicativity, and Fekete convergence -/

private lemma disjoint_image_mul_of_sup_lt {A B : Finset ℕ} (hB : ∀ b ∈ B, 1 ≤ b) {K : ℕ}
    (hK : A.sup id < K) : Disjoint A (B.image (K * ·)) := by
  rw [Finset.disjoint_right]
  intro x hx hxA
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
  have ha : K * b ≤ A.sup id := Finset.le_sup (f := id) hxA
  have hb1 : K ≤ K * b := Nat.le_mul_of_pos_right K (hB b hb)
  omega

/-- If `A ∈ freqSets n`, `B ∈ freqSets m`, and `A.sup id < K`, then `A ∪ K · B ∈ freqSets (n + m)`.
-/
theorem union_image_mul_mem_freqSets {A B : Finset ℕ} {n m K : ℕ} (hA : A ∈ freqSets n)
    (hB : B ∈ freqSets m) (hK : A.sup id < K) : A ∪ B.image (K * ·) ∈ freqSets (n + m) := by
  rw [mem_freqSets_iff] at hA hB ⊢
  have hKpos : 0 < K := Nat.zero_le (A.sup id) |>.trans_lt hK
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp hx with hxA | hxB
    · exact hA.1 x hxA
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hxB
      exact Nat.mul_pos hKpos (hB.1 b hb)
  · rw [Finset.card_union_of_disjoint (disjoint_image_mul_of_sup_lt hB.1 hK),
      Finset.card_image_of_injective B (fun _ _ hxy ↦ Nat.eq_of_mul_eq_mul_left hKpos hxy),
      hA.2, hB.2]

/-- Submultiplicativity `F_α(n + m) ≤ F_α(n) * F_α(m)` of the extremal threshold correlation for
every antipodal wave `f ∈ 𝒲`, threshold `0 ≤ α`, and `n, m : ℕ`. -/
theorem minThresholdProb_add_le {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ} (hα₀ : 0 ≤ α)
    (n m : ℕ) :
    minThresholdProb f α (n + m) ≤ minThresholdProb f α n * minThresholdProb f α m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  let ε : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ)⁻¹
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hbound (k : ℕ) : minThresholdProb f α (n + m) ≤
      (minThresholdProb f α n + ε k) * (minThresholdProb f α m + ε k) + ε k := by
    have hεk : 0 < ε k := by positivity
    obtain ⟨A, hA_pos, hA_card, hPA⟩ := exists_thresholdProb_lt_add (f := f) (α := α) hεk n
    obtain ⟨B, hB_pos, hB_card, hPB⟩ := exists_thresholdProb_lt_add (f := f) (α := α) hεk m
    have hA_ne : A.Nonempty := Finset.card_pos.mp (hA_card ▸ hn)
    have hB_ne : B.Nonempty := Finset.card_pos.mp (hB_card ▸ hm)
    set L : ℝ := volume.real (posThresholdSet f α A) * volume.real (posThresholdSet f α B) +
      volume.real (negThresholdSet f α A) * volume.real (negThresholdSet f α B)
    have hL_le : L ≤ thresholdProb f α A * thresholdProb f α B :=
      measureReal_pos_mul_add_neg_mul_le_thresholdProb_mul hf hα₀ hA_ne hB_ne
    have hev_lt : ∀ᶠ K : ℕ in atTop, thresholdProb f α (A ∪ B.image (K * ·)) < L + ε k :=
      (tendsto_thresholdProb_union_image_mul hf hα₀ hA_ne B).eventually
        (gt_mem_nhds (lt_add_of_pos_right L hεk))
    obtain ⟨K, hKA, hPK⟩ := ((eventually_gt_atTop (A.sup id)).and hev_lt).exists
    have hmem : A ∪ B.image (K * ·) ∈ freqSets (n + m) :=
      union_image_mul_mem_freqSets (mem_freqSets_iff.mpr ⟨hA_pos, hA_card⟩)
        (mem_freqSets_iff.mpr ⟨hB_pos, hB_card⟩) hKA
    rw [mem_freqSets_iff] at hmem
    have hmin_le : minThresholdProb f α (n + m) ≤ thresholdProb f α (A ∪ B.image (K * ·)) :=
      minThresholdProb_le_thresholdProb hmem.1 hmem.2
    have hmul_le : thresholdProb f α A * thresholdProb f α B ≤
        (minThresholdProb f α n + ε k) * (minThresholdProb f α m + ε k) :=
      mul_le_mul hPA.le hPB.le (thresholdProb_nonneg f α B)
        (add_nonneg (minThresholdProb_nonneg f α n) hεk.le)
    linarith
  have hrhs_lim : Tendsto
      (fun k : ℕ ↦ (minThresholdProb f α n + ε k) * (minThresholdProb f α m + ε k) + ε k)
      atTop (𝓝 (minThresholdProb f α n * minThresholdProb f α m)) := by
    simpa using (((tendsto_const_nhds.add hε_lim).mul (tendsto_const_nhds.add hε_lim)).add hε_lim)
  exact ge_of_tendsto' hrhs_lim hbound

/-- For every antipodal wave `f ∈ 𝒲` and threshold `0 ≤ α`, the extremal threshold correlation
sequence `n ↦ minThresholdProb f α n` is submultiplicative on `ℕ`. -/
theorem submultiplicative_minThresholdProb {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) : Submultiplicative (minThresholdProb f α) :=
  minThresholdProb_add_le hf hα₀

/-- Asymptotic exponential threshold correlation base
`thresholdDecayRate f α = inf_{n ≥ 1} F_α(n)^{1 / n}`. -/
def thresholdDecayRate (f : ℝ → ℝ) (α : ℝ) : ℝ :=
  sInf ((fun n : ℕ ↦ minThresholdProb f α n ^ (1 / (n : ℝ))) '' Ici 1)

/-- Definitional unfolding of `thresholdDecayRate`. -/
theorem thresholdDecayRate_def (f : ℝ → ℝ) (α : ℝ) :
    thresholdDecayRate f α =
      sInf ((fun n : ℕ ↦ minThresholdProb f α n ^ (1 / (n : ℝ))) '' Ici 1) := by rfl

/-- Identification of `thresholdDecayRate f α` with Mathlib's `Submultiplicative.lim` for
`f ∈ 𝒲` and `0 ≤ α`. -/
theorem thresholdDecayRate_eq_submultiplicative_lim {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) :
    thresholdDecayRate f α = (submultiplicative_minThresholdProb hf hα₀).lim := by
  simp only [thresholdDecayRate_def, Submultiplicative.lim, one_div]

/-- The set `{F_α(n)^{1 / n} | n ≥ 1}` is bounded below by `0`. -/
theorem bddBelow_image_minThresholdProb_rpow (f : ℝ → ℝ) (α : ℝ) :
    BddBelow ((fun n : ℕ ↦ minThresholdProb f α n ^ (1 / (n : ℝ))) '' Ici 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, -, rfl⟩
  exact Real.rpow_nonneg (minThresholdProb_nonneg f α n) _

/-- For every `n ≥ 1`, `thresholdDecayRate f α ≤ F_α(n)^{1 / n}`. -/
theorem thresholdDecayRate_le_rpow (f : ℝ → ℝ) (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    thresholdDecayRate f α ≤ minThresholdProb f α n ^ (1 / (n : ℝ)) := by
  rw [thresholdDecayRate_def]
  exact csInf_le (bddBelow_image_minThresholdProb_rpow f α) ⟨n, hn, rfl⟩

/-- Inverse-exponent variant `thresholdDecayRate f α ≤ F_α(n)^{n⁻¹}` for `n ≥ 1`. -/
theorem thresholdDecayRate_le_inv_rpow (f : ℝ → ℝ) (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    thresholdDecayRate f α ≤ minThresholdProb f α n ^ (n : ℝ)⁻¹ := by
  simpa only [one_div] using thresholdDecayRate_le_rpow f α hn

/-- Greatest-lower-bound characterization of `thresholdDecayRate f α`. -/
theorem le_thresholdDecayRate_iff {f : ℝ → ℝ} {α c : ℝ} :
    c ≤ thresholdDecayRate f α ↔
      ∀ n : ℕ, 1 ≤ n → c ≤ minThresholdProb f α n ^ (1 / (n : ℝ)) := by
  rw [thresholdDecayRate_def,
    le_csInf_iff (bddBelow_image_minThresholdProb_rpow f α) (nonempty_Ici.image _)]
  constructor
  · intro h n hn
    exact h _ ⟨n, hn, rfl⟩
  · rintro h _ ⟨n, hn, rfl⟩
    exact h n hn

/-- `thresholdDecayRate f α` is nonnegative. -/
theorem thresholdDecayRate_nonneg (f : ℝ → ℝ) (α : ℝ) : 0 ≤ thresholdDecayRate f α :=
  le_thresholdDecayRate_iff.mpr fun n _ ↦ Real.rpow_nonneg (minThresholdProb_nonneg f α n) _

/-- `thresholdDecayRate f α` is at most `1`. -/
theorem thresholdDecayRate_le_one (f : ℝ → ℝ) (α : ℝ) : thresholdDecayRate f α ≤ 1 := by
  have h1 := thresholdDecayRate_le_rpow f α (n := 1) le_rfl
  simp only [Nat.cast_one, div_one, Real.rpow_one] at h1
  exact h1.trans (minThresholdProb_le_one f α 1)

/-- For every `n : ℕ`, `(thresholdDecayRate f α)^n ≤ F_α(n)`. -/
theorem thresholdDecayRate_pow_le_minThresholdProb (f : ℝ → ℝ) (α : ℝ) (n : ℕ) :
    thresholdDecayRate f α ^ n ≤ minThresholdProb f α n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hle := Real.rpow_le_rpow (thresholdDecayRate_nonneg f α)
    (thresholdDecayRate_le_inv_rpow f α hn) hn_pos.le
  rwa [Real.rpow_natCast, Real.rpow_inv_rpow (minThresholdProb_nonneg f α n) hn_pos.ne'] at hle

/-- Fekete convergence `F_α(n)^{n⁻¹} → thresholdDecayRate f α` as `n → ∞` for every antipodal wave
`f ∈ 𝒲` and threshold `0 ≤ α`. -/
theorem tendsto_minThresholdProb_inv_rpow {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) :
    Tendsto (fun n : ℕ ↦ minThresholdProb f α n ^ (n : ℝ)⁻¹)
      atTop (𝓝 (thresholdDecayRate f α)) := by
  rw [thresholdDecayRate_eq_submultiplicative_lim hf hα₀]
  exact (submultiplicative_minThresholdProb hf hα₀).tendsto_lim (minThresholdProb_nonneg f α)

/-- For every antipodal wave `f ∈ 𝒲` and threshold `0 ≤ α`, `F_α(n)^{1 / n}` converges to
`thresholdDecayRate f α = inf_{n ≥ 1} F_α(n)^{1 / n}` as `n → ∞`. -/
theorem tendsto_minThresholdProb_rpow {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) :
    Tendsto (fun n : ℕ ↦ minThresholdProb f α n ^ (1 / (n : ℝ)))
      atTop (𝓝 (thresholdDecayRate f α)) := by
  simpa only [one_div] using tendsto_minThresholdProb_inv_rpow hf hα₀

/-- Existence of the exponential decay rate `lim_{n → ∞} F_α(n)^{1 / n}` for every antipodal wave
`f ∈ 𝒲` and threshold `0 ≤ α`. -/
theorem exists_tendsto_minThresholdProb_rpow {f : ℝ → ℝ} (hf : IsAntipodalWave f) {α : ℝ}
    (hα₀ : 0 ≤ α) :
    ∃ L : ℝ, Tendsto (fun n : ℕ ↦ minThresholdProb f α n ^ (1 / (n : ℝ))) atTop (𝓝 L) :=
  ⟨thresholdDecayRate f α, tendsto_minThresholdProb_rpow hf hα₀⟩

end Papers.arxiv_2610_38135
