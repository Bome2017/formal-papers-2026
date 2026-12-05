module

public import PaperLib.MeasureTheory.Geometric.CantorGap
public import Mathlib.MeasureTheory.Measure.Support

import PaperLib.MeasureTheory.Geometric.FrostmanLemma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Euclidean Shifted-Product Projections and Nonempty Interior

This module formalizes Section 5 (`\label{section:Euclidean product-type projections}`) and the
Euclidean shifted-product nonempty-interior theorem
(`\label{thm:continuous-shifted-product-interior}`) of Guo-Dong Hong, Chong-Wei Liang, and
Chun-Yen Shen, *Peres--Schlag's nonempty-interior problem and a shifted-product variant for product
sets* (`arXiv:2607.00372v1`), under standard Lean axioms.

For `n ≥ 3` and Borel `A ⊆ ℝ` with `dimH A > 2 / n`, Frostman's lemma yields a compact `K ⊆ A` and
an atomless Borel probability measure `μ` on `K` of finite Riesz `σ`-energy (`2 / n < σ < 1`).
Integration by parts and energy interpolation establish averaged `L²` Fourier decay for the shifted
logarithmic pushforwards `μ.map (fun x ↦ log (t + x))` over `t ∈ [R, 2R]`. Tonelli's theorem
selects shifts `t ∈ [R, 2R]ⁿ` whose additive convolution `ρ` has `L¹` Fourier transform, and
Gaussian Fourier inversion produces a nonempty open interval in `ρ.support ⊆ ∑ᵢ log (tᵢ + K)`,
whose exponential lies in `∏ᵢ (tᵢ + A)`.

## Main declarations

- `Papers.arxiv_2607_00372.exists_isCompact_probMeasure_rieszEnergy_lt_top`: Frostman finite-energy
  probability measure extraction on a compact subset `K ⊆ A` of a Borel set `A ⊆ ℝ`.
- `Papers.arxiv_2607_00372.norm_intervalIntegral_cexp_log_sub_le`: oscillatory integral bound on
  `[R, 2R]` for the logarithmic phase `log (t + x) - log (t + y)`.
- `Papers.arxiv_2607_00372.exists_intervalIntegral_norm_fourier_map_log_sq_le`: averaged `L²`
  Fourier decay of `μ.map (fun x ↦ Real.log (t + x))` over `t ∈ [R, 2R]`.
- `Papers.arxiv_2607_00372.exists_shifts_lintegral_rpow_prod_fourier_lt_top`: Tonelli selection of
  shifts in `[R, 2R]ⁿ` with finite Sobolev-weighted Fourier integral.
- `Papers.arxiv_2607_00372.exists_open_interval_subset_of_integrable_fourier`: Gaussian Fourier
  inversion criterion yielding a nonempty open interval inside `Measure.support ρ ⊆ L`.
- `Papers.arxiv_2607_00372.exists_open_interval_subset_shifted_product`,
  `Papers.arxiv_2607_00372.exists_nonempty_interior_shifted_product`: nonempty open interval and
  nonempty interior in `∏ i : Fin n, (t i +ᵥ A)` for `n ≥ 3` and Borel `A ⊆ ℝ` with
  `2 / n < dimH A`.
- `Papers.arxiv_2607_00372.exists_open_interval_subset_shifted_product_Icc`,
  `Papers.arxiv_2607_00372.exists_open_interval_subset_shifted_product_middleThirdCantor`,
  `Papers.arxiv_2607_00372.not_exists_open_interval_subset_shifted_product_intRange`: unit-interval
  (`n ≥ 3`) and middle-third Cantor (`n = 4`) witnesses, plus the countable sharpness counterexample
  `ℤ ⊆ ℝ`.

## Source correspondence

Coverage of `main-2.tex` (`arXiv:2607.00372v1`):
- `\label{thm:continuous-shifted-product-interior}` (`lines 310–325`):
  `Papers.arxiv_2607_00372.exists_open_interval_subset_shifted_product`,
  `Papers.arxiv_2607_00372.exists_nonempty_interior_shifted_product`.
- `\label{section:Euclidean product-type projections}` (`lines 1145–1318`):
  `Papers.arxiv_2607_00372.exists_isCompact_probMeasure_rieszEnergy_lt_top` (`lines 1158–1191`),
  `Papers.arxiv_2607_00372.norm_intervalIntegral_cexp_log_sub_le` (`\label{staionary}`,
  `lines 1223–1244`),
  `Papers.arxiv_2607_00372.exists_intervalIntegral_norm_fourier_map_log_sq_le`
  (`\label{eq:upper bound}`, `\label{eq:euclidean-product-avg-fourier-decay}`, `lines 1201–1256`),
  `Papers.arxiv_2607_00372.exists_shifts_lintegral_rpow_prod_fourier_lt_top`
  (`\label{eq:euclidean-product-sobolev-fourier-bound}`, `lines 1258–1284`),
  `Papers.arxiv_2607_00372.exists_open_interval_subset_of_integrable_fourier` (`lines 1285–1317`).
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Pointwise ENNReal NNReal Topology MeasureTheory

namespace Papers.arxiv_2607_00372

/-! ### Section 5.1: Frostman Finite-Energy Measure Extraction on `ℝ` -/

section FrostmanEnergy

private lemma exists_dyadic_shell {D u : ℝ} (hu_pos : 0 < u) (hu_le : u ≤ D) :
    ∃ m : ℕ, D * (2⁻¹ : ℝ) ^ (m + 1) < u ∧ u ≤ D * (2⁻¹ : ℝ) ^ m := by
  have htend : Tendsto (fun k : ℕ ↦ D * (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul D
  obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds hu_pos)).exists
  have hind : ∀ k : ℕ, D * (2⁻¹ : ℝ) ^ k < u →
      ∃ m : ℕ, D * (2⁻¹ : ℝ) ^ (m + 1) < u ∧ u ≤ D * (2⁻¹ : ℝ) ^ m := by
    intro k
    induction k with
    | zero => intro hk; simp only [pow_zero, mul_one] at hk; linarith
    | succ k ih =>
      intro hk
      rcases le_or_gt u (D * (2⁻¹ : ℝ) ^ k) with hle | hgt
      · exact ⟨k, hk, hle⟩
      · exact ih hgt
  exact hind M hM

private lemma lintegral_edist_rpow_le_of_ball_bound
    {K : Set ℝ} (hK : IsCompact K) {μ : Measure ℝ}
    (hμK : μ Kᶜ = 0) {s σ : ℝ} (hσ₀ : 0 < σ) (hσs : σ < s)
    {C : ℝ≥0∞} (hball : ∀ x : ℝ, ∀ r : ℝ, 0 ≤ r →
      μ (Metric.closedBall x r) ≤ C * ENNReal.ofReal r ^ s)
    (x : ℝ) (hxK : x ∈ K) :
    (∫⁻ y, edist x y ^ (-σ) ∂μ) ≤
      C * ENNReal.ofReal ((max 1 (Metric.diam K + 1)) ^ (s - σ) * (2 : ℝ) ^ σ) *
        (1 - ENNReal.ofReal ((2 : ℝ) ^ (-(s - σ))))⁻¹ := by
  have hs₀ : 0 < s := hσ₀.trans hσs
  have hμ_sing : μ {x} = 0 := by
    simpa [Metric.closedBall_zero, ENNReal.zero_rpow_of_pos hs₀] using hball x 0 le_rfl
  let D : ℝ := max 1 (Metric.diam K + 1)
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let shell : ℕ → Set ℝ := fun m ↦
    {y : ℝ | D * (2⁻¹ : ℝ) ^ (m + 1) < dist y x ∧ dist y x ≤ D * (2⁻¹ : ℝ) ^ m}
  have hshell_meas : ∀ m : ℕ, MeasurableSet (shell m) := fun m ↦ by
    have hcont : Continuous fun y : ℝ ↦ dist y x := continuous_id.dist continuous_const
    exact (isOpen_lt continuous_const hcont).measurableSet.inter
      (isClosed_le hcont continuous_const).measurableSet
  have hcompl_zero : μ (⋃ m : ℕ, shell m)ᶜ = 0 := by
    have hsub : (⋃ m : ℕ, shell m)ᶜ ⊆ Kᶜ ∪ {x} := fun y hy ↦ by
      by_cases hyK : y ∈ K
      · by_cases hyx : y = x
        · exact Or.inr (mem_singleton_iff.mpr hyx)
        · exfalso
          have hdist_le : dist y x ≤ D := by
            linarith [Metric.dist_le_diam_of_mem hK.isBounded hyK hxK,
              le_max_right 1 (Metric.diam K + 1)]
          obtain ⟨m, hm1, hm2⟩ := exists_dyadic_shell (dist_pos.mpr hyx) hdist_le
          exact hy (mem_iUnion.mpr ⟨m, hm1, hm2⟩)
      · exact Or.inl hyK
    exact measure_mono_null hsub (measure_union_null hμK hμ_sing)
  have hrestr : μ.restrict (⋃ m : ℕ, shell m) = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl_zero)
  let q : ℝ := (2 : ℝ) ^ (-(s - σ))
  let A₀ : ℝ := D ^ (s - σ) * (2 : ℝ) ^ σ
  have hshell_int : ∀ m : ℕ,
      (∫⁻ y in shell m, edist x y ^ (-σ) ∂μ) ≤
        (C * ENNReal.ofReal A₀) * ENNReal.ofReal q ^ m := by
    intro m
    let r_lo : ℝ := D * (2⁻¹ : ℝ) ^ (m + 1)
    let r_hi : ℝ := D * (2⁻¹ : ℝ) ^ m
    have hr_lo_pos : 0 < r_lo := by positivity
    have hr_hi_pos : 0 < r_hi := by positivity
    have hpoint : ∀ y ∈ shell m, edist x y ^ (-σ) ≤ ENNReal.ofReal (r_lo ^ (-σ)) := fun y hy ↦ by
      have hdy : r_lo ≤ dist x y := by rw [dist_comm]; exact hy.1.le
      rw [edist_dist, ← ENNReal.ofReal_rpow_of_pos hr_lo_pos, ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hdy) hσ₀.le)
    have hμ_shell : μ (shell m) ≤ C * ENNReal.ofReal (r_hi ^ s) := by
      rw [← ENNReal.ofReal_rpow_of_pos hr_hi_pos]
      exact (measure_mono fun y (hy : y ∈ shell m) ↦ hy.2).trans (hball x r_hi hr_hi_pos.le)
    have halg : r_lo ^ (-σ) * r_hi ^ s = A₀ * q ^ m := by
      have hlo_eq : r_lo ^ (-σ) = D ^ (-σ) * (2 : ℝ) ^ σ * ((2 : ℝ) ^ σ) ^ m := by
        dsimp only [r_lo]
        rw [Real.mul_rpow hD_pos.le (by positivity), inv_pow, Real.inv_rpow (by positivity),
          ← Real.rpow_neg (by positivity), neg_neg, ← Real.rpow_natCast 2 (m + 1),
          ← Real.rpow_mul zero_le_two]
        push_cast
        rw [add_mul, one_mul, Real.rpow_add two_pos, mul_comm (m : ℝ) σ,
          Real.rpow_mul zero_le_two, Real.rpow_natCast]
        ring
      have hhi_eq : r_hi ^ s = D ^ s * ((2 : ℝ) ^ (-s)) ^ m := by
        dsimp only [r_hi]
        rw [Real.mul_rpow hD_pos.le (by positivity), inv_pow, Real.inv_rpow (by positivity),
          ← Real.rpow_neg (by positivity), ← Real.rpow_natCast 2 m, ← Real.rpow_mul zero_le_two,
          mul_comm (m : ℝ) (-s), Real.rpow_mul zero_le_two, Real.rpow_natCast]
      have hD_comb : D ^ (-σ) * D ^ s = D ^ (s - σ) := by
        rw [← Real.rpow_add hD_pos, show -σ + s = s - σ by ring]
      have h2_comb : ((2 : ℝ) ^ σ) ^ m * ((2 : ℝ) ^ (-s)) ^ m = q ^ m := by
        rw [← mul_pow, ← Real.rpow_add two_pos, show σ + -s = -(s - σ) by ring]
      calc r_lo ^ (-σ) * r_hi ^ s
          = (D ^ (-σ) * D ^ s) * (2 : ℝ) ^ σ * (((2 : ℝ) ^ σ) ^ m * ((2 : ℝ) ^ (-s)) ^ m) := by
              rw [hlo_eq, hhi_eq]; ring
        _ = A₀ * q ^ m := by rw [hD_comb, h2_comb]
    calc ∫⁻ y in shell m, edist x y ^ (-σ) ∂μ
        ≤ ∫⁻ _ in shell m, ENNReal.ofReal (r_lo ^ (-σ)) ∂μ :=
          setLIntegral_mono' (hshell_meas m) hpoint
      _ = ENNReal.ofReal (r_lo ^ (-σ)) * μ (shell m) := setLIntegral_const (shell m) _
      _ ≤ ENNReal.ofReal (r_lo ^ (-σ)) * (C * ENNReal.ofReal (r_hi ^ s)) :=
          mul_le_mul_right hμ_shell _
      _ = C * (ENNReal.ofReal (r_lo ^ (-σ)) * ENNReal.ofReal (r_hi ^ s)) := by ring
      _ = C * ENNReal.ofReal (A₀ * q ^ m) := by rw [← ENNReal.ofReal_mul (by positivity), halg]
      _ = (C * ENNReal.ofReal A₀) * ENNReal.ofReal q ^ m := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), mul_assoc]
  calc ∫⁻ y, edist x y ^ (-σ) ∂μ
      = ∫⁻ y in ⋃ m : ℕ, shell m, edist x y ^ (-σ) ∂μ := by rw [hrestr]
    _ ≤ ∑' m : ℕ, ∫⁻ y in shell m, edist x y ^ (-σ) ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' m : ℕ, (C * ENNReal.ofReal A₀) * ENNReal.ofReal q ^ m := tsum_le_tsum hshell_int
    _ = (C * ENNReal.ofReal A₀) * (1 - ENNReal.ofReal q)⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- **Frostman finite-energy measure extraction on `ℝ`**: for any Borel measurable set `A ⊆ ℝ` and
`0 < σ` with `ENNReal.ofReal σ < dimH A`, there exist a compact subset `K ⊆ A` and an atomless
Borel probability measure `μ` supported on `K` (`μ Kᶜ = 0`) with finite Riesz `σ`-energy
`(∫⁻ x, ∫⁻ y, edist x y ^ (-σ) ∂μ ∂μ) < ⊤`. -/
theorem exists_isCompact_probMeasure_rieszEnergy_lt_top
    {A : Set ℝ} (hA : MeasurableSet A) {σ : ℝ} (hσ₀ : 0 < σ)
    (hσ : ENNReal.ofReal σ < dimH A) :
    ∃ (K : Set ℝ) (μ : Measure ℝ),
      IsCompact K ∧ K ⊆ A ∧ IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧
        (∀ x : ℝ, μ {x} = 0) ∧ (∫⁻ x, ∫⁻ y, edist x y ^ (-σ) ∂μ ∂μ) < ⊤ := by
  obtain ⟨s₀, hs₁, hs₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hσ
  let s : ℝ := s₀
  have hσs : σ < s :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hσ₀.le).mp (by simpa [s] using hs₁)
  have hs_pos : 0 < s := hσ₀.trans hσs
  have hHA_top : μH[s] A = ⊤ := hausdorffMeasure_of_lt_dimH hs₂
  let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 (fun _ ↦ x)
  let einv : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ y 0
  have he_iso : Isometry e := Isometry.of_dist_eq fun a b ↦ by
    rw [EuclideanSpace.dist_eq]; simp [e, Real.sqrt_sq_eq_abs, Real.dist_eq]
  have he_right : ∀ y : EuclideanSpace ℝ (Fin 1), e (einv y) = y := fun y ↦ by
    ext i; rw [Fin.eq_zero i]
  have heinv_iso : Isometry einv := Isometry.of_dist_eq fun y₁ y₂ ↦ by
    rw [← he_iso.dist_eq, he_right, he_right]
  have hE_an : AnalyticSet (e '' A) := hA.analyticSet.image_of_continuous he_iso.continuous
  have hE_pos : 0 < μH[s] (e '' A) := by
    rw [he_iso.hausdorffMeasure_image (Or.inl hs_pos.le), hHA_top]; exact ENNReal.zero_lt_top
  obtain ⟨K₁, hK₁_comp, hK₁_sub, hK₁_pos⟩ :=
    MeasureTheory.exists_isCompact_subset_hausdorffMeasure_pos_of_analyticSet
      hs_pos.le hE_an hE_pos
  obtain ⟨μ₁, C₁, _, hμ₁_compl, hμ₁_pos, hμ₁_frost⟩ :=
    MeasureTheory.exists_frostmanMeasure_of_isCompact hs_pos.le hK₁_comp hK₁_pos
  let K : Set ℝ := einv '' K₁
  have hK_comp : IsCompact K := hK₁_comp.image heinv_iso.continuous
  have hKA : K ⊆ A := by
    rintro _ ⟨y, hyK₁, rfl⟩; obtain ⟨x, hxA, rfl⟩ := hK₁_sub hyK₁; exact hxA
  have hpre_K : einv ⁻¹' K = K₁ := by
    ext y; simp only [mem_preimage, K, mem_image]
    exact ⟨fun ⟨z, hz, hEq⟩ ↦ by rw [← he_right y, ← hEq, he_right z]; exact hz,
      fun hy ↦ ⟨y, hy, rfl⟩⟩
  let μ₀ : Measure ℝ := μ₁.map einv
  have hμ₀_fin : IsFiniteMeasure μ₀ := Measure.isFiniteMeasure_map μ₁ einv
  have hμ₀_compl : μ₀ Kᶜ = 0 := by
    rw [Measure.map_apply heinv_iso.continuous.measurable hK_comp.isClosed.measurableSet.compl,
      preimage_compl, hpre_K]; exact hμ₁_compl
  have hμ₀_univ_pos : 0 < μ₀ univ :=
    hμ₁_pos.trans_le ((by
      rw [Measure.map_apply heinv_iso.continuous.measurable hK_comp.isClosed.measurableSet,
        hpre_K] : μ₁ K₁ = μ₀ K).le.trans (measure_mono (subset_univ _)))
  let μ : Measure ℝ := (μ₀ univ)⁻¹ • μ₀
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by simp only [μ, smul_apply, smul_eq_mul]
        exact ENNReal.inv_mul_cancel hμ₀_univ_pos.ne' (measure_ne_top μ₀ univ)⟩
  have hμ_compl : μ Kᶜ = 0 := by simp [μ, hμ₀_compl]
  let C : ℝ≥0∞ := (μ₀ univ)⁻¹ * C₁
  have hC_top : C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hμ₀_univ_pos.ne') hμ₁_frost.const_ne_top
  have hball : ∀ x r : ℝ, 0 ≤ r → μ (Metric.closedBall x r) ≤ C * ENNReal.ofReal r ^ s :=
    fun x r hr ↦ by
      have hpre_ball : einv ⁻¹' Metric.closedBall x r = Metric.closedBall (e x) r := by
        ext y; simp only [mem_preimage, Metric.mem_closedBall]; rw [← he_iso.dist_eq, he_right]
      simp only [μ, C, smul_apply, smul_eq_mul, mul_assoc]
      refine mul_le_mul_right ?_ _
      rw [Measure.map_apply heinv_iso.continuous.measurable
        Metric.isClosed_closedBall.measurableSet, hpre_ball]
      exact hμ₁_frost.measure_closedBall_le_of_top (e x) hr
  have hatom : ∀ x : ℝ, μ {x} = 0 := fun x ↦ by
    simpa [Metric.closedBall_zero, ENNReal.zero_rpow_of_pos hs_pos] using hball x 0 le_rfl
  refine ⟨K, μ, hK_comp, hKA, hμ_prob, hμ_compl, hatom, ?_⟩
  let q : ℝ := (2 : ℝ) ^ (-(s - σ))
  have hq_lt : ENNReal.ofReal q < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have h1q_pos : 0 < 1 - ENNReal.ofReal q := tsub_pos_iff_lt.mpr hq_lt
  let B : ℝ≥0∞ := C * ENNReal.ofReal ((max 1 (Metric.diam K + 1)) ^ (s - σ) * (2 : ℝ) ^ σ) *
    (1 - ENNReal.ofReal q)⁻¹
  have hB_top : B ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hC_top ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr h1q_pos.ne')
  calc ∫⁻ x, ∫⁻ y, edist x y ^ (-σ) ∂μ ∂μ
      = ∫⁻ x in K, ∫⁻ y, edist x y ^ (-σ) ∂μ ∂μ := by
          rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ_compl)]
    _ ≤ ∫⁻ _ in K, B ∂μ := setLIntegral_mono' hK_comp.isClosed.measurableSet fun x hxK ↦
          lintegral_edist_rpow_le_of_ball_bound hK_comp hμ_compl hσ₀ hσs hball x hxK
    _ ≤ B * μ univ :=
          (setLIntegral_const K B).le.trans (mul_le_mul_right (measure_mono (subset_univ _)) B)
    _ < ⊤ := by rw [measure_univ, mul_one]; exact hB_top.lt_top

end FrostmanEnergy

/-! ### Section 5.2: Oscillatory Phase Bound and Averaged Fourier Decay -/

section AveragedFourierDecay

private lemma norm_cexp_neg_two_pi_I_mul (ξ r : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (r : ℂ))‖ = 1 := by
  have heq : -2 * Real.pi * Complex.I * (ξ : ℂ) * (r : ℂ) =
      ((-2 * Real.pi * ξ * r : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_cexp_two_pi_I_mul (y ξ : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ))‖ = 1 := by
  have heq : 2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ) =
      -2 * Real.pi * Complex.I * ((-y : ℝ) : ℂ) * (ξ : ℂ) := by push_cast; ring
  rw [heq]
  exact norm_cexp_neg_two_pi_I_mul (-y) ξ

private lemma norm_fourier_prob_le_one {ν : Measure ℝ} [IsProbabilityMeasure ν] (ξ : ℝ) :
    ‖∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ξ * y) ∂ν‖ ≤ 1 := by
  calc ‖∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ξ * y) ∂ν‖
      ≤ ∫ y : ℝ, ‖Complex.exp (-2 * Real.pi * Complex.I * ξ * y)‖ ∂ν :=
        norm_integral_le_integral_norm _
    _ = ∫ _ : ℝ, (1 : ℝ) ∂ν := by congr 1; ext y; exact norm_cexp_neg_two_pi_I_mul ξ y
    _ = 1 := by simp

private lemma continuous_fourier_prob {ν : Measure ℝ} [IsProbabilityMeasure ν] :
    Continuous fun ξ : ℝ ↦ ∫ w : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ξ * w) ∂ν :=
  MeasureTheory.continuous_of_dominated
    (fun ξ ↦ (by fun_prop : Continuous fun w : ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))).aestronglyMeasurable)
    (fun ξ ↦ ae_of_all _ fun w ↦ (norm_cexp_neg_two_pi_I_mul ξ w).le)
    (integrable_const 1) (ae_of_all _ fun _ ↦ by fun_prop)

/-- **Oscillatory phase integration-by-parts bound**: for `R > 0`, distinct `x ≠ y`, nonzero
frequency `ξ ≠ 0`, and phase `log (t + x) - log (t + y)` with `0 < t + x ≤ 5 R / 2` and
`0 < t + y ≤ 5 R / 2` on `[R, 2R]`, the oscillatory integral over `[R, 2R]` has norm at most
`3 * R ^ 2 / (|ξ| * |x - y|)`. -/
theorem norm_intervalIntegral_cexp_log_sub_le
    {R x y ξ : ℝ} (hR : 0 < R) (hxy : x ≠ y) (hξ : ξ ≠ 0)
    (hx : ∀ t ∈ Icc R (2 * R), 0 < t + x ∧ t + x ≤ 5 * R / 2)
    (hy : ∀ t ∈ Icc R (2 * R), 0 < t + y ∧ t + y ≤ 5 * R / 2) :
    ‖∫ t in R..(2 * R),
        Complex.exp (-2 * Real.pi * Complex.I * ξ *
          (Real.log (t + x) - Real.log (t + y)))‖ ≤
      3 * R ^ 2 / (|ξ| * |x - y|) := by
  let α : ℂ := -2 * Real.pi * Complex.I * (ξ : ℂ) * ((y - x : ℝ) : ℂ)
  have hnorm_α : ‖α‖ = 2 * Real.pi * |ξ| * |x - y| := by
    simp only [α, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm, norm_neg, Complex.norm_ofNat, abs_of_pos Real.pi_pos]
  have hα_pos : 0 < ‖α‖ := by
    rw [hnorm_α]
    exact mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) (abs_pos.mpr hξ))
      (abs_pos.mpr (sub_ne_zero.mpr hxy))
  have hα_ne : α ≠ 0 := norm_ne_zero_iff.mp hα_pos.ne'
  let u : ℝ → ℂ := fun t ↦ (((t + x) * (t + y) : ℝ) : ℂ) / α
  let u' : ℝ → ℂ := fun t ↦ ((2 * t + x + y : ℝ) : ℂ) / α
  let v : ℝ → ℂ := fun t ↦
    Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) *
      ((Real.log (t + x) - Real.log (t + y) : ℝ) : ℂ))
  have huIcc : uIcc R (2 * R) = Icc R (2 * R) := uIcc_of_le (by linarith)
  have hderiv : ∀ t ∈ uIcc R (2 * R),
      HasDerivAt (fun s ↦ u s * v s) (u' t * v t + v t) t := by
    intro t ht
    rw [huIcc] at ht
    have htx_pos : 0 < t + x := (hx t ht).1
    have hty_pos : 0 < t + y := (hy t ht).1
    have hprod_ne : (((t + x) * (t + y) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos htx_pos hty_pos).ne'
    have hu_d : HasDerivAt u (u' t) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ (s + x) * (s + y)) (2 * t + x + y) t :=
        (((hasDerivAt_id t).add_const x).mul ((hasDerivAt_id t).add_const y)).congr_deriv
          (by simp; ring)
      exact hp.ofReal_comp.div_const α
    have hlog_d : HasDerivAt (fun s : ℝ ↦ Real.log (s + x) - Real.log (s + y))
        ((y - x) / ((t + x) * (t + y))) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (s + x)) (1 / (t + x)) t := by
        simpa [one_div] using ((hasDerivAt_id t).add_const x).log htx_pos.ne'
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (s + y)) (1 / (t + y)) t := by
        simpa [one_div] using ((hasDerivAt_id t).add_const y).log hty_pos.ne'
      convert h1.sub h2 using 1
      field_simp [htx_pos.ne', hty_pos.ne']; ring
    have hv_d : HasDerivAt v (v t * (α / (((t + x) * (t + y) : ℝ) : ℂ))) t := by
      have hinner : HasDerivAt
          (fun s : ℝ ↦ -2 * Real.pi * Complex.I * (ξ : ℂ) *
            ((Real.log (s + x) - Real.log (s + y) : ℝ) : ℂ))
          (-2 * Real.pi * Complex.I * (ξ : ℂ) *
            (((y - x) / ((t + x) * (t + y)) : ℝ) : ℂ)) t :=
        hlog_d.ofReal_comp.const_mul (-2 * Real.pi * Complex.I * (ξ : ℂ))
      refine hinner.cexp.congr_deriv ?_
      change v t * (-2 * Real.pi * Complex.I * (ξ : ℂ) *
        (((y - x) / ((t + x) * (t + y)) : ℝ) : ℂ)) = v t * (α / (((t + x) * (t + y) : ℝ) : ℂ))
      dsimp only [α]; push_cast; ring
    refine (hu_d.mul hv_d).congr_deriv ?_
    have hcancel : u t * (v t * (α / (((t + x) * (t + y) : ℝ) : ℂ))) = v t := by
      dsimp only [u]; field_simp [hα_ne, hprod_ne]
    rw [hcancel]
  have hv_cont : ContinuousOn v (uIcc R (2 * R)) := by
    rw [huIcc]
    exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn
        (((continuousOn_id.add continuousOn_const).log fun t ht ↦ (hx t ht).1.ne').sub
          ((continuousOn_id.add continuousOn_const).log fun t ht ↦ (hy t ht).1.ne'))))
  have hu'_cont : ContinuousOn u' (uIcc R (2 * R)) :=
    ((Complex.continuous_ofReal.comp
      (((continuous_const.mul continuous_id).add continuous_const).add continuous_const)).div_const
        α).continuousOn
  have hv_int : IntervalIntegrable v volume R (2 * R) := hv_cont.intervalIntegrable
  have hu'v_int : IntervalIntegrable (fun t ↦ u' t * v t) volume R (2 * R) :=
    (hu'_cont.mul hv_cont).intervalIntegrable
  have hv_eq : ∫ t in R..(2 * R), v t =
      u (2 * R) * v (2 * R) - u R * v R - ∫ t in R..(2 * R), u' t * v t :=
    eq_sub_of_add_eq' (by
      rw [← intervalIntegral.integral_add hu'v_int hv_int]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hu'v_int.add hv_int))
  have hv_norm : ∀ t : ℝ, ‖v t‖ = 1 := fun t ↦
    norm_cexp_neg_two_pi_I_mul ξ (Real.log (t + x) - Real.log (t + y))
  have hu_bound : ∀ t ∈ Icc R (2 * R), ‖u t * v t‖ ≤ (25 / 4) * R ^ 2 / ‖α‖ := fun t ht ↦ by
    rw [norm_mul, hv_norm t, mul_one]; dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (hx t ht).1 (hy t ht).1)]
    exact div_le_div_of_nonneg_right (by nlinarith [(hx t ht).1, (hx t ht).2, (hy t ht).2])
      hα_pos.le
  have hint_bound : ‖∫ t in R..(2 * R), u' t * v t‖ ≤ 5 * R ^ 2 / ‖α‖ := by
    calc ‖∫ t in R..(2 * R), u' t * v t‖
        ≤ (5 * R / ‖α‖) * |2 * R - R| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
            rw [uIoc_of_le (by linarith)] at ht; have htI := Ioc_subset_Icc_self ht
            rw [norm_mul, hv_norm t, mul_one]; dsimp only [u']
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (by linarith [(hx t htI).1, (hy t htI).1])]
            exact div_le_div_of_nonneg_right (by linarith [(hx t htI).2, (hy t htI).2]) hα_pos.le
      _ = 5 * R ^ 2 / ‖α‖ := by rw [show 2 * R - R = R by ring, abs_of_pos hR]; ring
  have htotal : ‖∫ t in R..(2 * R), v t‖ ≤ (35 / 2) * R ^ 2 / ‖α‖ := by
    rw [hv_eq]
    calc ‖u (2 * R) * v (2 * R) - u R * v R - ∫ t in R..(2 * R), u' t * v t‖
        ≤ ‖u (2 * R) * v (2 * R)‖ + ‖u R * v R‖ + ‖∫ t in R..(2 * R), u' t * v t‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ (25 / 4) * R ^ 2 / ‖α‖ + (25 / 4) * R ^ 2 / ‖α‖ + 5 * R ^ 2 / ‖α‖ :=
          add_le_add (add_le_add (hu_bound (2 * R) ⟨by linarith, le_rfl⟩)
            (hu_bound R ⟨le_rfl, by linarith⟩)) hint_bound
      _ = (35 / 2) * R ^ 2 / ‖α‖ := by ring
  have hpi_ge : (35 / 2 : ℝ) * R ^ 2 / ‖α‖ ≤ 3 * R ^ 2 / (|ξ| * |x - y|) := by
    have hxy_pos : 0 < |ξ| * |x - y| :=
      mul_pos (abs_pos.mpr hξ) (abs_pos.mpr (sub_ne_zero.mpr hxy))
    rw [hnorm_α, div_le_div_iff₀ (by positivity) hxy_pos]
    have hR2 : 0 ≤ R ^ 2 * (|ξ| * |x - y|) := by positivity
    nlinarith [Real.pi_gt_three]
  convert htotal.trans hpi_ge using 3; ext t; dsimp only [v]; push_cast; rfl

private lemma measure_singleton_eq_zero_of_rieszEnergy_lt_top
    {μ : Measure ℝ} {σ : ℝ} (hσ₀ : 0 < σ)
    (henergy : (∫⁻ x, ∫⁻ y, edist x y ^ (-σ) ∂μ ∂μ) < ⊤) (x : ℝ) :
    μ {x} = 0 := by
  by_contra hx0
  have hinner : ∀ u ∈ ({x} : Set ℝ), (∫⁻ y, edist u y ^ (-σ) ∂μ) = ⊤ := fun u hu ↦ by
    rw [mem_singleton_iff.mp hu]
    have hle : ⊤ * μ {x} ≤ ∫⁻ y, edist x y ^ (-σ) ∂μ := by
      calc ⊤ * μ {x}
          = ∫⁻ _ in ({x} : Set ℝ), (⊤ : ℝ≥0∞) ∂μ := (setLIntegral_const {x} ⊤).symm
        _ = ∫⁻ y in ({x} : Set ℝ), edist x y ^ (-σ) ∂μ :=
            setLIntegral_congr_fun (measurableSet_singleton x) fun y hy ↦ by
              rw [mem_singleton_iff.mp hy, edist_self,
                ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hσ₀)]
        _ ≤ ∫⁻ y, edist x y ^ (-σ) ∂μ := setLIntegral_le_lintegral _ _
    rwa [ENNReal.top_mul hx0, top_le_iff] at hle
  have houter : ⊤ ≤ ∫⁻ u, ∫⁻ y, edist u y ^ (-σ) ∂μ ∂μ := by
    calc ⊤ = ⊤ * μ {x} := (ENNReal.top_mul hx0).symm
      _ = ∫⁻ _ in ({x} : Set ℝ), (⊤ : ℝ≥0∞) ∂μ := (setLIntegral_const {x} ⊤).symm
      _ = ∫⁻ u in ({x} : Set ℝ), ∫⁻ y, edist u y ^ (-σ) ∂μ ∂μ :=
          setLIntegral_congr_fun (measurableSet_singleton x) fun u hu ↦ (hinner u hu).symm
      _ ≤ ∫⁻ u, ∫⁻ y, edist u y ^ (-σ) ∂μ ∂μ := setLIntegral_le_lintegral _ _
  exact not_lt_of_ge houter henergy

private lemma rpow_interpolate {I A B σ : ℝ} (hI : 0 ≤ I) (hA : 0 < A) (hB : 0 < B)
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hIA : I ≤ A) (hIB : I ≤ B) :
    I ≤ A ^ (1 - σ) * B ^ σ := by
  rcases eq_or_lt_of_le hI with rfl | hI_pos
  · positivity
  · calc I = I ^ ((1 - σ) + σ) := by rw [sub_add_cancel, Real.rpow_one]
      _ = I ^ (1 - σ) * I ^ σ := Real.rpow_add hI_pos _ _
      _ ≤ A ^ (1 - σ) * B ^ σ :=
          mul_le_mul (Real.rpow_le_rpow hI hIA (by linarith))
            (Real.rpow_le_rpow hI hIB hσ₀.le) (by positivity) (by positivity)

private lemma intervalIntegral_norm_fourier_map_log_sq_le_double_integral
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 < R) (ξ : ℝ) :
    (∫ t in R..(2 * R),
      ‖∫ y, Complex.exp (-2 * Real.pi * Complex.I * ξ * y)
        ∂(μ.map fun x ↦ Real.log (t + x))‖ ^ 2) ≤
      ∫ p : ℝ × ℝ,
        ‖∫ t in R..(2 * R),
          Complex.exp (-2 * Real.pi * Complex.I * ξ *
            (Real.log (t + p.1) - Real.log (t + p.2)))‖ ∂(μ.prod μ) := by
  let G : ℝ → ℝ → ℝ → ℂ := fun t x y ↦
    Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) *
      ((Real.log (t + x) - Real.log (t + y) : ℝ) : ℂ))
  let φ : ℝ → ℂ := fun t ↦
    ∫ y, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))
      ∂(μ.map fun x ↦ Real.log (t + x))
  have hφ_eq : ∀ t : ℝ, φ t =
      ∫ x, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((Real.log (t + x) : ℝ) : ℂ)) ∂μ := by
    intro t
    have hlog_m : Measurable fun x : ℝ ↦ Real.log (t + x) :=
      Real.measurable_log.comp (measurable_const.add measurable_id)
    exact integral_map hlog_m.aemeasurable
      (by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))).aestronglyMeasurable
  have hsq_eq : ∀ t : ℝ, ((‖φ t‖ ^ 2 : ℝ) : ℂ) = ∫ p : ℝ × ℝ, G t p.1 p.2 ∂(μ.prod μ) := by
    intro t
    let f : ℝ → ℂ := fun x ↦
      Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((Real.log (t + x) : ℝ) : ℂ))
    have hmul : ∀ x y : ℝ, f x * (starRingEnd ℂ) (f y) = G t x y := fun x y ↦ by
      dsimp only [f, G]
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.ofReal_sub]
      ring
    calc ((‖φ t‖ ^ 2 : ℝ) : ℂ)
        = φ t * (starRingEnd ℂ) (φ t) := by rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      _ = (∫ x, f x ∂μ) * (∫ y, (starRingEnd ℂ) (f y) ∂μ) := by rw [hφ_eq t, ← integral_conj]
      _ = ∫ p : ℝ × ℝ, f p.1 * (starRingEnd ℂ) (f p.2) ∂(μ.prod μ) :=
            (integral_prod_mul f (fun y ↦ (starRingEnd ℂ) (f y))).symm
      _ = ∫ p : ℝ × ℝ, G t p.1 p.2 ∂(μ.prod μ) := by simp_rw [hmul]
  let mR : Measure ℝ := volume.restrict (Ioc R (2 * R))
  have hmR_fin : IsFiniteMeasure mR :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hG_meas : Measurable fun q : ℝ × (ℝ × ℝ) ↦ G q.1 q.2.1 q.2.2 :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp
        ((Real.measurable_log.comp (measurable_fst.add (measurable_fst.comp measurable_snd))).sub
          (Real.measurable_log.comp (measurable_fst.add (measurable_snd.comp measurable_snd))))))
  have hG_int : Integrable (fun q : ℝ × (ℝ × ℝ) ↦ G q.1 q.2.1 q.2.2) (mR.prod (μ.prod μ)) :=
    Integrable.of_bound hG_meas.aestronglyMeasurable 1 (ae_of_all _ fun q ↦
      (norm_cexp_neg_two_pi_I_mul ξ (Real.log (q.1 + q.2.1) - Real.log (q.1 + q.2.2))).le)
  have hnonneg : 0 ≤ ∫ t in R..(2 * R), ‖φ t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
  have hlhs_cexp : (((∫ t in R..(2 * R), ‖φ t‖ ^ 2) : ℝ) : ℂ) =
      ∫ p : ℝ × ℝ, (∫ t in R..(2 * R), G t p.1 p.2) ∂(μ.prod μ) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    calc (((∫ t, ‖φ t‖ ^ 2 ∂mR) : ℝ) : ℂ)
        = ∫ t, ((‖φ t‖ ^ 2 : ℝ) : ℂ) ∂mR := integral_ofReal.symm
      _ = ∫ t, (∫ p : ℝ × ℝ, G t p.1 p.2 ∂(μ.prod μ)) ∂mR := by simp_rw [hsq_eq]
      _ = ∫ p : ℝ × ℝ, (∫ t, G t p.1 p.2 ∂mR) ∂(μ.prod μ) :=
            MeasureTheory.integral_integral_swap hG_int
      _ = ∫ p : ℝ × ℝ, (∫ t in R..(2 * R), G t p.1 p.2) ∂(μ.prod μ) := by
            simp_rw [intervalIntegral.integral_of_le (by linarith : R ≤ 2 * R)]; rfl
  calc ∫ t in R..(2 * R), ‖φ t‖ ^ 2
      = ‖∫ p : ℝ × ℝ, (∫ t in R..(2 * R), G t p.1 p.2) ∂(μ.prod μ)‖ := by
          rw [← hlhs_cexp, Complex.norm_real, Real.norm_of_nonneg hnonneg]
    _ ≤ ∫ p : ℝ × ℝ, ‖∫ t in R..(2 * R), G t p.1 p.2‖ ∂(μ.prod μ) :=
          norm_integral_le_integral_norm _
    _ = ∫ p : ℝ × ℝ,
          ‖∫ t in R..(2 * R),
            Complex.exp (-2 * Real.pi * Complex.I * ξ *
              (Real.log (t + p.1) - Real.log (t + p.2)))‖ ∂(μ.prod μ) := by
          congr 1; ext p; congr 2; ext t; dsimp only [G]; push_cast; rfl

private lemma measurable_fourier_map_log_sq {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    Measurable fun p : ℝ × ℝ ↦
      ‖∫ y, Complex.exp (-2 * Real.pi * Complex.I * p.2 * y)
        ∂(μ.map fun x ↦ Real.log (p.1 + x))‖ ^ 2 := by
  have hEq : (fun p : ℝ × ℝ ↦
      ‖∫ y, Complex.exp (-2 * Real.pi * Complex.I * p.2 * y)
        ∂(μ.map fun x ↦ Real.log (p.1 + x))‖ ^ 2) =
      fun p : ℝ × ℝ ↦
        ‖∫ x, Complex.exp (-2 * Real.pi * Complex.I * (p.2 : ℂ) *
          ((Real.log (p.1 + x) : ℝ) : ℂ)) ∂μ‖ ^ 2 := by
    ext ⟨s, ξ⟩; congr 2
    have hlog_m : Measurable fun x : ℝ ↦ Real.log (s + x) :=
      Real.measurable_log.comp (measurable_const.add measurable_id)
    exact integral_map hlog_m.aemeasurable
      (by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))).aestronglyMeasurable
  rw [hEq]
  have hjoint : Measurable fun q : (ℝ × ℝ) × ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (q.1.2 : ℂ) * ((Real.log (q.1.1 + q.2) : ℝ) : ℂ)) :=
    Complex.continuous_exp.measurable.comp
      ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (measurable_snd.comp measurable_fst))).mul
          (Complex.continuous_ofReal.measurable.comp
            (Real.measurable_log.comp ((measurable_fst.comp measurable_fst).add measurable_snd))))
  exact hjoint.stronglyMeasurable.integral_prod_right'.measurable.norm.pow_const 2

/-- **Averaged Fourier decay for logarithmic pushforwards**: if `K ⊆ ℝ` and `μ` is a Borel
probability measure supported on `K` (`μ Kᶜ = 0`) with finite Riesz `σ`-energy (`0 < σ < 1`), and
`R > 0` satisfies `0 < t + x ≤ 5 R / 2` for all `x ∈ K` and `t ∈ [R, 2R]`, then there exists
`C > 0` such that for all `ξ : ℝ`,
`∫ t in R..(2 * R), ‖∫ y, cexp (-2πi ξ y) ∂(μ.map fun x ↦ log (t + x))‖ ^ 2 ≤ C (1 + |ξ|) ^ (-σ)`.
-/
theorem exists_intervalIntegral_norm_fourier_map_log_sq_le
    {K : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμK : μ Kᶜ = 0) {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (henergy : (∫⁻ x, ∫⁻ y, edist x y ^ (-σ) ∂μ ∂μ) < ⊤) {R : ℝ} (hR : 0 < R)
    (hKR : ∀ x ∈ K, ∀ t ∈ Icc R (2 * R), 0 < t + x ∧ t + x ≤ 5 * R / 2) :
    ∃ C > 0, ∀ ξ : ℝ,
      (∫ t in R..(2 * R),
        ‖∫ y, Complex.exp (-2 * Real.pi * Complex.I * ξ * y)
          ∂(μ.map fun x ↦ Real.log (t + x))‖ ^ 2) ≤ C * (1 + |ξ|) ^ (-σ) := by
  have hatom := measure_singleton_eq_zero_of_rieszEnergy_lt_top hσ₀ henergy
  let Iσ : ℝ := (∫⁻ x, ∫⁻ y, edist x y ^ (-σ) ∂μ ∂μ).toReal
  let C₁ : ℝ := R * (2 : ℝ) ^ σ
  let C₂ : ℝ := (3 : ℝ) ^ σ * R ^ (1 + σ) * Iσ * (2 : ℝ) ^ σ
  let C : ℝ := max C₁ C₂ + 1
  refine ⟨C, lt_of_lt_of_le (by positivity : 0 < C₁) ((le_max_left _ _).trans (by linarith)),
    fun ξ ↦ ?_⟩
  let φ : ℝ → ℂ := fun t ↦
    ∫ y, Complex.exp (-2 * Real.pi * Complex.I * ξ * y) ∂(μ.map fun x ↦ Real.log (t + x))
  let H : ℝ × ℝ → ℝ := fun p ↦
    ‖∫ t in R..(2 * R),
      Complex.exp (-2 * Real.pi * Complex.I * ξ * (Real.log (t + p.1) - Real.log (t + p.2)))‖
  have hH_le_R : ∀ p, H p ≤ R := fun p ↦ by
    calc H p ≤ 1 * |2 * R - R| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
            rw [← Complex.ofReal_sub]
            exact (norm_cexp_neg_two_pi_I_mul ξ (Real.log (t + p.1) - Real.log (t + p.2))).le
      _ = R := by rw [one_mul, show 2 * R - R = R by ring, abs_of_pos hR]
  have hH_meas : Measurable H := by
    let mR : Measure ℝ := volume.restrict (Ioc R (2 * R))
    have hmR_fin : IsFiniteMeasure mR :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hEq : H = fun p : ℝ × ℝ ↦
        ‖∫ t, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) *
          ((Real.log (t + p.1) - Real.log (t + p.2) : ℝ) : ℂ)) ∂mR‖ := by
      ext p; dsimp only [H]; rw [intervalIntegral.integral_of_le (by linarith)]
      congr 2; ext t; push_cast; rfl
    rw [hEq]
    have hjoint : Measurable fun q : (ℝ × ℝ) × ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) *
          ((Real.log (q.2 + q.1.1) - Real.log (q.2 + q.1.2) : ℝ) : ℂ)) :=
      Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          ((Real.measurable_log.comp (measurable_snd.add (measurable_fst.comp measurable_fst))).sub
            (Real.measurable_log.comp (measurable_snd.add (measurable_snd.comp measurable_fst))))))
    exact hjoint.stronglyMeasurable.integral_prod_right'.measurable.norm
  by_cases hξ1 : |ξ| < 1
  · have hH_int : Integrable H (μ.prod μ) :=
      Integrable.of_bound hH_meas.aestronglyMeasurable R
        (ae_of_all _ fun p ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hH_le_R p)
    have hint_le_R : (∫ t in R..(2 * R), ‖φ t‖ ^ 2) ≤ R :=
      (intervalIntegral_norm_fourier_map_log_sq_le_double_integral hR ξ).trans
        ((integral_mono hH_int (integrable_const R) hH_le_R).trans_eq (by simp))
    have hpos1 : 0 < 1 + |ξ| := by positivity
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ σ * (1 + |ξ|) ^ (-σ) := by
      calc (1 : ℝ) = (1 + |ξ|) ^ σ * (1 + |ξ|) ^ (-σ) := by
              rw [← Real.rpow_add hpos1, add_neg_cancel, Real.rpow_zero]
        _ ≤ (2 : ℝ) ^ σ * (1 + |ξ|) ^ (-σ) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos1.le (by linarith) hσ₀.le)
                (by positivity)
    calc ∫ t in R..(2 * R), ‖φ t‖ ^ 2
        ≤ R * 1 := by linarith
      _ ≤ R * ((2 : ℝ) ^ σ * (1 + |ξ|) ^ (-σ)) := mul_le_mul_of_nonneg_left h1_le hR.le
      _ ≤ C * (1 + |ξ|) ^ (-σ) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (by linarith)) (by positivity)
  · push Not at hξ1
    have hξ_pos : 0 < |ξ| := lt_of_lt_of_le zero_lt_one hξ1
    have hξ_ne : ξ ≠ 0 := abs_pos.mp hξ_pos
    have hgood_ae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 := by
      rw [ae_iff]
      let bad : Set (ℝ × ℝ) := (Kᶜ ×ˢ univ) ∪ (univ ×ˢ Kᶜ) ∪ {p : ℝ × ℝ | p.1 = p.2}
      have hsub : {p : ℝ × ℝ | ¬(p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2)} ⊆ bad := fun p hp ↦ by
        by_cases hp1 : p.1 ∈ K
        · by_cases hp2 : p.2 ∈ K
          · refine Or.inr ?_
            simp only [mem_ofPred_eq] at hp ⊢; by_contra hne; exact hp ⟨hp1, hp2, hne⟩
          · exact Or.inl (Or.inr ⟨mem_univ _, hp2⟩)
        · exact Or.inl (Or.inl ⟨hp1, mem_univ _⟩)
      have hbad1 : (μ.prod μ) (Kᶜ ×ˢ univ) = 0 := by rw [Measure.prod_prod, hμK, zero_mul]
      have hbad2 : (μ.prod μ) (univ ×ˢ Kᶜ) = 0 := by rw [Measure.prod_prod, hμK, mul_zero]
      have hbad3 : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
        rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
        have hsing : ∀ x : ℝ, μ (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x ↦ by
          have heq : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
          rw [heq]; exact hatom x
        simp only [hsing, lintegral_const, zero_mul]
      exact measure_mono_null hsub (measure_union_null (measure_union_null hbad1 hbad2) hbad3)
    let M_const : ℝ := (3 : ℝ) ^ σ * R ^ (1 + σ) * |ξ| ^ (-σ)
    have hM_pos : 0 < M_const := by positivity
    have hae_bound : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ),
        ENNReal.ofReal (H p) ≤ ENNReal.ofReal M_const * edist p.1 p.2 ^ (-σ) := by
      filter_upwards [hgood_ae] with p ⟨hp1, hp2, hne⟩
      have hosc : H p ≤ 3 * R ^ 2 / (|ξ| * |p.1 - p.2|) :=
        norm_intervalIntegral_cexp_log_sub_le hR hne hξ_ne (hKR p.1 hp1) (hKR p.2 hp2)
      have hxy_pos : 0 < |p.1 - p.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hinterp := rpow_interpolate (norm_nonneg _) hR (by positivity) hσ₀ hσ₁ (hH_le_R p) hosc
      have halg : R ^ (1 - σ) * (3 * R ^ 2 / (|ξ| * |p.1 - p.2|)) ^ σ =
          M_const * |p.1 - p.2| ^ (-σ) := by
        rw [Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hξ_pos.le hxy_pos.le,
          ← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le, div_eq_mul_inv, mul_inv,
          ← Real.rpow_neg hξ_pos.le, ← Real.rpow_neg hxy_pos.le]
        have hR_comb : R ^ (1 - σ) * R ^ (((2 : ℕ) : ℝ) * σ) = R ^ (1 + σ) := by
          rw [← Real.rpow_add hR]; congr 1; push_cast; ring
        calc R ^ (1 - σ) * ((3 : ℝ) ^ σ * R ^ (((2 : ℕ) : ℝ) * σ) *
              (|ξ| ^ (-σ) * |p.1 - p.2| ^ (-σ)))
            = (3 : ℝ) ^ σ * (R ^ (1 - σ) * R ^ (((2 : ℕ) : ℝ) * σ)) *
                |ξ| ^ (-σ) * |p.1 - p.2| ^ (-σ) := by ring
          _ = M_const * |p.1 - p.2| ^ (-σ) := by rw [hR_comb]
      rw [halg] at hinterp
      calc ENNReal.ofReal (H p)
          ≤ ENNReal.ofReal (M_const * |p.1 - p.2| ^ (-σ)) := ENNReal.ofReal_le_ofReal hinterp
        _ = ENNReal.ofReal M_const * edist p.1 p.2 ^ (-σ) := by
            rw [ENNReal.ofReal_mul hM_pos.le, edist_dist, Real.dist_eq,
              ENNReal.ofReal_rpow_of_pos hxy_pos]
    have hlint_le : (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (H p) ∂(μ.prod μ)) ≤
        ENNReal.ofReal M_const * (∫⁻ x, ∫⁻ y, edist x y ^ (-σ) ∂μ ∂μ) := by
      calc ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (H p) ∂(μ.prod μ)
          ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal M_const * edist p.1 p.2 ^ (-σ) ∂(μ.prod μ) :=
            lintegral_mono_ae hae_bound
        _ = ENNReal.ofReal M_const * ∫⁻ p : ℝ × ℝ, edist p.1 p.2 ^ (-σ) ∂(μ.prod μ) :=
            lintegral_const_mul _ (ENNReal.continuous_rpow_const.measurable.comp measurable_edist)
        _ = ENNReal.ofReal M_const * (∫⁻ x, ∫⁻ y, edist x y ^ (-σ) ∂μ ∂μ) := by
            rw [lintegral_prod (fun p : ℝ × ℝ ↦ edist p.1 p.2 ^ (-σ))
              (ENNReal.continuous_rpow_const.measurable.comp measurable_edist).aemeasurable]
    have hH_int_le : (∫ p : ℝ × ℝ, H p ∂(μ.prod μ)) ≤ M_const * Iσ := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
        hH_meas.aestronglyMeasurable]
      have htoReal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top henergy.ne) hlint_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_pos.le] at htoReal
    have hξ_cmp : |ξ| ^ (-σ) ≤ (2 : ℝ) ^ σ * (1 + |ξ|) ^ (-σ) := by
      have hpos1 : 0 < 1 + |ξ| := by positivity
      have hrpow : (1 + |ξ|) ^ σ ≤ (2 : ℝ) ^ σ * |ξ| ^ σ := by
        rw [← Real.mul_rpow zero_le_two hξ_pos.le]
        exact Real.rpow_le_rpow hpos1.le (by linarith) hσ₀.le
      calc |ξ| ^ (-σ)
          = |ξ| ^ (-σ) * ((1 + |ξ|) ^ σ * (1 + |ξ|) ^ (-σ)) := by
              rw [← Real.rpow_add hpos1, add_neg_cancel, Real.rpow_zero, mul_one]
        _ ≤ |ξ| ^ (-σ) * (((2 : ℝ) ^ σ * |ξ| ^ σ) * (1 + |ξ|) ^ (-σ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hrpow (by positivity)) (by positivity)
        _ = ((|ξ| ^ (-σ) * |ξ| ^ σ) * (2 : ℝ) ^ σ) * (1 + |ξ|) ^ (-σ) := by ring
        _ = (2 : ℝ) ^ σ * (1 + |ξ|) ^ (-σ) := by
              rw [← Real.rpow_add hξ_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    have hC₂_le : C₂ ≤ C := (le_max_right _ _).trans (by linarith)
    calc ∫ t in R..(2 * R), ‖φ t‖ ^ 2
        ≤ M_const * Iσ :=
          (intervalIntegral_norm_fourier_map_log_sq_le_double_integral hR ξ).trans hH_int_le
      _ = ((3 : ℝ) ^ σ * R ^ (1 + σ) * Iσ) * |ξ| ^ (-σ) := by dsimp only [M_const]; ring
      _ ≤ ((3 : ℝ) ^ σ * R ^ (1 + σ) * Iσ) * ((2 : ℝ) ^ σ * (1 + |ξ|) ^ (-σ)) :=
          mul_le_mul_of_nonneg_left hξ_cmp (by positivity)
      _ = C₂ * (1 + |ξ|) ^ (-σ) := by dsimp only [C₂]; ring
      _ ≤ C * (1 + |ξ|) ^ (-σ) := mul_le_mul_of_nonneg_right hC₂_le (by positivity)

end AveragedFourierDecay

/-! ### Section 5.3: Tonelli Shift Selection and Gaussian Fourier Inversion -/

section TonelliAndFourierInversion

private lemma continuous_one_add_abs_rpow (q : ℝ) : Continuous fun ξ : ℝ ↦ (1 + |ξ|) ^ q :=
  Continuous.rpow (f := fun ξ : ℝ ↦ 1 + |ξ|) (by fun_prop) continuous_const fun ξ ↦
    Or.inl (by positivity)

private lemma integrable_one_add_abs_rpow {p : ℝ} (hp : p < -1) :
    Integrable fun ξ : ℝ ↦ (1 + |ξ|) ^ p := by
  have hcont := continuous_one_add_abs_rpow p
  have hIoi : IntegrableOn (fun ξ : ℝ ↦ (1 + |ξ|) ^ p) (Ioi 1) volume := by
    refine (integrableOn_Ioi_rpow_of_lt hp zero_lt_one).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    have hξ_pos : 0 < ξ := zero_lt_one.trans hξ
    rw [Real.norm_of_nonneg (by positivity), abs_of_pos hξ_pos]
    exact Real.rpow_le_rpow_of_nonpos hξ_pos (by linarith) (by linarith)
  have hIio : IntegrableOn (fun ξ : ℝ ↦ (1 + |ξ|) ^ p) (Iio (-1)) volume := by
    have hneg : IntegrableOn (fun ξ : ℝ ↦ (1 + |-ξ|) ^ p) (Neg.neg ⁻¹' Ioi 1) volume :=
      ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding).mpr hIoi
    have hpre : Neg.neg ⁻¹' Ioi (1 : ℝ) = Iio (-1) := by
      ext ξ; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
    simpa [hpre, abs_neg] using hneg
  have huniv : Iio (-1 : ℝ) ∪ Icc (-1) 1 ∪ Ioi 1 = univ := by
    ext ξ; simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    rcases lt_trichotomy ξ (-1) with h1 | rfl | h1
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr ⟨le_rfl, by norm_num⟩)
    · exact (le_or_gt ξ 1).elim (fun h2 ↦ Or.inl (Or.inr ⟨h1.le, h2⟩)) Or.inr
  rw [← integrableOn_univ, ← huniv]; exact (hIio.union hcont.integrableOn_Icc).union hIoi

private lemma lintegral_one_add_abs_rpow_lt_top {p : ℝ} (hp : p < -1) :
    (∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + |ξ|) ^ p)) < ⊤ := by
  have h := (integrable_one_add_abs_rpow hp).hasFiniteIntegral
  dsimp only [HasFiniteIntegral] at h
  rwa [lintegral_congr fun ξ ↦ (Real.eNorm_eq_ofReal (by positivity)).symm]

/-- **Tonelli selection of shift parameters**: if the logarithmic pushforward Fourier transforms
satisfy the averaged `L²` bound `≤ C * (1 + |ξ|) ^ (-σ)` over `[R, 2R]` (`R > 0`, `C > 0`) and
`2 * γ - n * σ < -1`, then there exists a shift tuple `t : Fin n → ℝ` in `[R, 2R]ⁿ` such that
`∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + |ξ|) ^ (2 * γ) * ∏ j, ‖φ̂(t j, ξ)‖ ^ 2) < ⊤`. -/
theorem exists_shifts_lintegral_rpow_prod_fourier_lt_top
    {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {σ γ R C : ℝ} (hR : 0 < R) (hC : 0 < C)
    (hγ : 2 * γ - (n : ℝ) * σ < -1)
    (hdecay : ∀ ξ : ℝ,
      (∫ t in R..(2 * R),
        ‖∫ y, Complex.exp (-2 * Real.pi * Complex.I * ξ * y)
          ∂(μ.map fun x ↦ Real.log (t + x))‖ ^ 2) ≤
        C * (1 + |ξ|) ^ (-σ)) :
    ∃ t : Fin n → ℝ, (∀ j : Fin n, t j ∈ Icc R (2 * R)) ∧
      (∫⁻ ξ : ℝ,
        ENNReal.ofReal ((1 + |ξ|) ^ (2 * γ) *
          ∏ j : Fin n,
            ‖∫ y, Complex.exp (-2 * Real.pi * Complex.I * ξ * y)
              ∂(μ.map fun x ↦ Real.log (t j + x))‖ ^ 2)) < ⊤ := by
  let f : ℝ → ℝ → ℝ := fun s ξ ↦
    ‖∫ y, Complex.exp (-2 * Real.pi * Complex.I * ξ * y)
      ∂(μ.map fun x ↦ Real.log (s + x))‖ ^ 2
  have hf_meas : Measurable (Function.uncurry f) := measurable_fourier_map_log_sq (μ := μ)
  have hf_le_one : ∀ s ξ : ℝ, f s ξ ≤ 1 := fun s ξ ↦ by
    have hn := norm_fourier_prob_le_one (ν := μ.map fun x ↦ Real.log (s + x)) ξ
    dsimp only [f]; nlinarith [norm_nonneg (∫ y, Complex.exp (-2 * Real.pi * Complex.I * ξ * y)
      ∂(μ.map fun x ↦ Real.log (s + x)))]
  let mR : Measure ℝ := volume.restrict (Ioc R (2 * R))
  have hmR_fin : IsFiniteMeasure mR :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let mQ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ mR
  let Q : Set (Fin n → ℝ) := pi univ fun _ : Fin n ↦ Ioc R (2 * R)
  have hmQ_pos : 0 < mQ Q := by
    rw [Measure.pi_pi]
    simp only [mR, Measure.restrict_apply measurableSet_Ioc, inter_self, Real.volume_Ioc,
      show 2 * R - R = R by ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pos_iff_ne_zero.mpr (pow_ne_zero n (ENNReal.ofReal_pos.mpr hR).ne')
  let Φ : (Fin n → ℝ) → ℝ → ℝ≥0∞ := fun t ξ ↦
    ENNReal.ofReal ((1 + |ξ|) ^ (2 * γ) * ∏ j : Fin n, f (t j) ξ)
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    refine ENNReal.measurable_ofReal.comp
      (((continuous_one_add_abs_rpow (2 * γ)).measurable.comp measurable_snd).mul ?_)
    refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
    change Measurable (Function.uncurry f ∘ fun p : (Fin n → ℝ) × ℝ ↦ (p.1 j, p.2))
    exact hf_meas.comp (((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd)
  have hslice_le : ∀ ξ : ℝ,
      (∫⁻ t : Fin n → ℝ, Φ t ξ ∂mQ) ≤
        ENNReal.ofReal (C ^ n) * ENNReal.ofReal ((1 + |ξ|) ^ (2 * γ - (n : ℝ) * σ)) := by
    intro ξ
    have hfξ_m : Measurable fun s : ℝ ↦ f s ξ := by
      change Measurable (Function.uncurry f ∘ fun s : ℝ ↦ (s, ξ))
      exact hf_meas.comp (measurable_id.prodMk measurable_const)
    have hfξ_int : Integrable (fun s ↦ f s ξ) mR :=
      Integrable.of_bound hfξ_m.aestronglyMeasurable 1
        (ae_of_all _ fun s ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hf_le_one s ξ)
    have hprod_int : Integrable (fun t : Fin n → ℝ ↦ ∏ j : Fin n, f (t j) ξ) mQ :=
      Integrable.fintype_prod fun _ ↦ hfξ_int
    have hlint_prod : (∫⁻ t : Fin n → ℝ, ENNReal.ofReal (∏ j : Fin n, f (t j) ξ) ∂mQ) =
        ENNReal.ofReal ((∫ s in R..(2 * R), f s ξ) ^ n) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hprod_int
          (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)]
      dsimp only [mQ]
      rw [integral_fintype_prod_eq_pow (ι := Fin n) (f := fun s : ℝ ↦ f s ξ) (μ := mR),
        Fintype.card_fin, intervalIntegral.integral_of_le (by linarith)]
    have hpow_le : (∫ s in R..(2 * R), f s ξ) ^ n ≤ C ^ n * (1 + |ξ|) ^ (-(n : ℝ) * σ) := by
      calc (∫ s in R..(2 * R), f s ξ) ^ n
          ≤ (C * (1 + |ξ|) ^ (-σ)) ^ n :=
            pow_le_pow_left₀ (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)
              (hdecay ξ) n
        _ = C ^ n * (1 + |ξ|) ^ (-(n : ℝ) * σ) := by
              rw [mul_pow, ← Real.rpow_natCast ((1 + |ξ|) ^ (-σ)) n,
                ← Real.rpow_mul (by positivity : 0 ≤ 1 + |ξ|)]
              ring_nf
    calc ∫⁻ t : Fin n → ℝ, Φ t ξ ∂mQ
        = ENNReal.ofReal ((1 + |ξ|) ^ (2 * γ)) *
            ∫⁻ t : Fin n → ℝ, ENNReal.ofReal (∏ j : Fin n, f (t j) ξ) ∂mQ := by
          simp_rw [Φ, ENNReal.ofReal_mul (by positivity : 0 ≤ (1 + |ξ|) ^ (2 * γ))]
          exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            (Finset.measurable_prod Finset.univ fun j _ ↦ hfξ_m.comp (measurable_pi_apply j)))
      _ ≤ ENNReal.ofReal ((1 + |ξ|) ^ (2 * γ)) *
            ENNReal.ofReal (C ^ n * (1 + |ξ|) ^ (-(n : ℝ) * σ)) := by
          rw [hlint_prod]; exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hpow_le) _
      _ = ENNReal.ofReal (C ^ n) * ENNReal.ofReal ((1 + |ξ|) ^ (2 * γ - (n : ℝ) * σ)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h1pos : 0 < 1 + |ξ| := by positivity
          calc (1 + |ξ|) ^ (2 * γ) * (C ^ n * (1 + |ξ|) ^ (-(n : ℝ) * σ))
              = C ^ n * ((1 + |ξ|) ^ (2 * γ) * (1 + |ξ|) ^ (-(n : ℝ) * σ)) := by ring
            _ = C ^ n * (1 + |ξ|) ^ (2 * γ - (n : ℝ) * σ) := by rw [← Real.rpow_add h1pos]; ring_nf
  have htonelli_lt : (∫⁻ t : Fin n → ℝ, (∫⁻ ξ : ℝ, Φ t ξ) ∂mQ) < ⊤ := by
    rw [lintegral_lintegral_swap hΦ_meas.aemeasurable]
    calc ∫⁻ ξ : ℝ, (∫⁻ t : Fin n → ℝ, Φ t ξ ∂mQ)
        ≤ ∫⁻ ξ : ℝ,
            ENNReal.ofReal (C ^ n) * ENNReal.ofReal ((1 + |ξ|) ^ (2 * γ - (n : ℝ) * σ)) :=
          lintegral_mono hslice_le
      _ = ENNReal.ofReal (C ^ n) *
            ∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + |ξ|) ^ (2 * γ - (n : ℝ) * σ)) :=
          lintegral_const_mul _
            (ENNReal.measurable_ofReal.comp (continuous_one_add_abs_rpow _).measurable)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_one_add_abs_rpow_lt_top hγ)
  have hex : ∃ t ∈ Q, (∫⁻ ξ : ℝ, Φ t ξ) < ⊤ := by
    by_contra! hall
    have htop : ⊤ ≤ ∫⁻ t : Fin n → ℝ, (∫⁻ ξ : ℝ, Φ t ξ) ∂mQ := by
      calc ⊤ = ⊤ * mQ Q := (ENNReal.top_mul hmQ_pos.ne').symm
        _ = ∫⁻ _ in Q, (⊤ : ℝ≥0∞) ∂mQ := (setLIntegral_const Q ⊤).symm
        _ ≤ ∫⁻ t in Q, (∫⁻ ξ : ℝ, Φ t ξ) ∂mQ :=
            setLIntegral_mono' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hall
        _ ≤ ∫⁻ t : Fin n → ℝ, (∫⁻ ξ : ℝ, Φ t ξ) ∂mQ := setLIntegral_le_lintegral _ _
    exact not_lt_of_ge htop htonelli_lt
  obtain ⟨t, htQ, ht_fin⟩ := hex
  exact ⟨t, fun j ↦ Ioc_subset_Icc_self (htQ j (mem_univ j)), ht_fin⟩

private lemma gaussian_fourier_kernel_identity {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    ∫ ξ : ℝ,
        ((Real.exp (-Real.pi * ε ^ 2 * ξ ^ 2) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) * (ξ : ℂ)) =
      ((ε⁻¹ * Real.exp (-Real.pi * z ^ 2 / ε ^ 2) : ℝ) : ℂ) := by
  let b : ℂ := ((Real.pi * ε ^ 2 : ℝ) : ℂ)
  have hb_re : 0 < b.re := by
    change 0 < (((Real.pi * ε ^ 2 : ℝ) : ℂ)).re; rw [Complex.ofReal_re]; positivity
  have hfg := fourierIntegral_gaussian hb_re ((2 * Real.pi * z : ℝ) : ℂ)
  have hlhs : (fun ξ : ℝ ↦
      Complex.exp (Complex.I * ((2 * Real.pi * z : ℝ) : ℂ) * (ξ : ℂ)) *
        Complex.exp (-b * (ξ : ℂ) ^ 2)) =
      fun ξ : ℝ ↦ ((Real.exp (-Real.pi * ε ^ 2 * ξ ^ 2) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) * (ξ : ℂ)) := by
    ext ξ; rw [mul_comm]; congr 1
    · rw [Complex.ofReal_exp]; congr 1; dsimp only [b]; push_cast; ring
    · congr 1; push_cast; ring
  rw [hlhs] at hfg; rw [hfg]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hdiv_b : (Real.pi : ℂ) / b = (((ε⁻¹) ^ 2 : ℝ) : ℂ) := by
    dsimp only [b]; push_cast; field_simp [hpi_ne, hε_ne]
  have hcpow : ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) = ((ε⁻¹ : ℝ) : ℂ) := by
    rw [hdiv_b, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (sq_nonneg ε⁻¹)]
    congr 1; rw [← Real.rpow_natCast ε⁻¹ 2, ← Real.rpow_mul (inv_nonneg.mpr hε.le)]; norm_num
  have hexp : Complex.exp (-(((2 * Real.pi * z : ℝ) : ℂ) ^ 2) / (4 * b)) =
      ((Real.exp (-Real.pi * z ^ 2 / ε ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; dsimp only [b]; push_cast; field_simp [hpi_ne, hε_ne]; ring
  rw [hcpow, hexp, Complex.ofReal_mul]

private lemma gaussian_mollifier_fubini {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    ((∫ w : ℝ, ε⁻¹ * Real.exp (-Real.pi * (y - w) ^ 2 / ε ^ 2) ∂ρ : ℝ) : ℂ) =
      ∫ ξ : ℝ,
        ((Real.exp (-Real.pi * ε ^ 2 * ξ ^ 2) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ)) *
          (∫ w : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ)) ∂ρ) := by
  let H : ℝ → ℝ → ℂ := fun w ξ ↦
    ((Real.exp (-Real.pi * ε ^ 2 * ξ ^ 2) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))
  have hdom : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * Real.exp (-(Real.pi * ε ^ 2) * p.2 ^ 2))
      (ρ.prod volume) :=
    (integrable_const (1 : ℝ)).mul_prod (integrable_exp_neg_mul_sq (by positivity))
  have hH_int : Integrable (Function.uncurry H) (ρ.prod volume) := by
    refine hdom.mono' (by dsimp only [Function.uncurry, H]; fun_prop) (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry, H]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      norm_cexp_two_pi_I_mul y p.2, norm_cexp_neg_two_pi_I_mul p.2 p.1, mul_one, mul_one, one_mul,
      show -Real.pi * ε ^ 2 * p.2 ^ 2 = -(Real.pi * ε ^ 2) * p.2 ^ 2 by ring]
  have hinner_w : ∀ w : ℝ, ∫ ξ : ℝ, H w ξ =
      ((ε⁻¹ * Real.exp (-Real.pi * (y - w) ^ 2 / ε ^ 2) : ℝ) : ℂ) := fun w ↦ by
    have hcomb : (fun ξ : ℝ ↦ H w ξ) = fun ξ : ℝ ↦
        ((Real.exp (-Real.pi * ε ^ 2 * ξ ^ 2) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((y - w : ℝ) : ℂ) * (ξ : ℂ)) := by
      ext ξ; dsimp only [H]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hcomb, gaussian_fourier_kernel_identity hε (y - w)]
  calc ((∫ w : ℝ, ε⁻¹ * Real.exp (-Real.pi * (y - w) ^ 2 / ε ^ 2) ∂ρ : ℝ) : ℂ)
      = ∫ w : ℝ, ((ε⁻¹ * Real.exp (-Real.pi * (y - w) ^ 2 / ε ^ 2) : ℝ) : ℂ) ∂ρ :=
          integral_ofReal.symm
    _ = ∫ w : ℝ, (∫ ξ : ℝ, H w ξ) ∂ρ := by simp_rw [hinner_w]
    _ = ∫ ξ : ℝ, (∫ w : ℝ, H w ξ ∂ρ) := MeasureTheory.integral_integral_swap hH_int
    _ = ∫ ξ : ℝ,
          ((Real.exp (-Real.pi * ε ^ 2 * ξ ^ 2) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ)) *
            (∫ w : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ)) ∂ρ) := by
          congr 1; ext ξ; exact integral_const_mul _ _

private lemma gaussian_weighted_density_pos
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {L : Set ℝ} (hL : IsCompact L) (hρL : ρ Lᶜ = 0)
    (hInt : Integrable fun ξ : ℝ ↦
      ∫ w : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ)) ∂ρ) :
    0 < ∫ y : ℝ, Real.exp (-Real.pi * y ^ 2) *
      (∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ)) *
        (∫ w : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ)) ∂ρ)).re := by
  let ρhat : ℝ → ℂ := fun ξ ↦
    ∫ w : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ)) ∂ρ
  have hρhat_cont : Continuous ρhat := continuous_fourier_prob
  let g : ℝ → ℂ := fun y ↦
    ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ)) * ρhat ξ
  let Φg : ℝ → ℝ → ℂ := fun y ξ ↦
    ((Real.exp (-Real.pi * y ^ 2) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ)) * ρhat ξ
  have hΦg_cont : Continuous (Function.uncurry Φg) := by
    have h1 : Continuous fun p : ℝ × ℝ ↦
        ((Real.exp (-Real.pi * p.1 ^ 2) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ) * (p.2 : ℂ)) := by fun_prop
    exact h1.mul (hρhat_cont.comp continuous_snd)
  have hΦg_int : Integrable (Function.uncurry Φg) (volume.prod volume) := by
    refine ((integrable_exp_neg_mul_sq Real.pi_pos).mul_prod hInt.norm).mono'
      hΦg_cont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry, Φg]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      norm_cexp_two_pi_I_mul p.1 p.2, mul_one]
  have hlhs : (fun y : ℝ ↦ ((Real.exp (-Real.pi * y ^ 2) : ℝ) : ℂ) * g y) =
      fun y : ℝ ↦ ∫ ξ : ℝ, Φg y ξ := by
    ext y; dsimp only [g, Φg]; rw [← integral_const_mul]; congr 1; ext ξ; ring
  have hswap : ∫ y : ℝ, ((Real.exp (-Real.pi * y ^ 2) : ℝ) : ℂ) * g y =
      ((∫ w : ℝ, Real.exp (-Real.pi * w ^ 2) ∂ρ : ℝ) : ℂ) := by
    rw [hlhs, MeasureTheory.integral_integral_swap hΦg_int]
    have hinner : ∀ ξ : ℝ, ∫ y : ℝ, Φg y ξ =
        ((Real.exp (-Real.pi * ξ ^ 2) : ℝ) : ℂ) * ρhat ξ := fun ξ ↦ by
      have hpull : (fun y : ℝ ↦ Φg y ξ) = fun y : ℝ ↦
          (((Real.exp (-Real.pi * y ^ 2) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))) * ρhat ξ := by
        ext y; dsimp only [Φg]; ring_nf
      rw [hpull, integral_mul_const]
      have hk := gaussian_fourier_kernel_identity zero_lt_one ξ
      simp only [one_pow, mul_one, inv_one, one_mul, div_one] at hk; rw [hk]
    simp_rw [hinner]
    simpa [ρhat] using (gaussian_mollifier_fubini (ρ := ρ) zero_lt_one 0).symm
  have hre_eq : ∫ y : ℝ, Real.exp (-Real.pi * y ^ 2) * (g y).re =
      ∫ w : ℝ, Real.exp (-Real.pi * w ^ 2) ∂ρ := by
    have hg_int : Integrable (fun y : ℝ ↦ ((Real.exp (-Real.pi * y ^ 2) : ℝ) : ℂ) * g y) := by
      rw [hlhs]; exact hΦg_int.integral_prod_left
    have hre := congrArg Complex.re hswap
    rw [Complex.ofReal_re, ← RCLike.re_eq_complex_re, ← integral_re hg_int] at hre
    have hpt : (fun x : ℝ ↦ RCLike.re (((Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ) * g x)) =
        fun y : ℝ ↦ Real.exp (-Real.pi * y ^ 2) * (g y).re := by
      ext y; rw [RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
    rwa [hpt] at hre
  rw [hre_eq]
  obtain ⟨B, hBL⟩ := hL.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max B 0
  have hρL_one : ρ L = 1 := by
    have h1 := measure_add_measure_compl (μ := ρ) hL.isClosed.measurableSet
    rwa [hρL, add_zero, measure_univ] at h1
  have hw_int : Integrable (fun w : ℝ ↦ Real.exp (-Real.pi * w ^ 2)) ρ :=
    Integrable.of_bound (by fun_prop : Continuous fun w : ℝ ↦
      Real.exp (-Real.pi * w ^ 2)).aestronglyMeasurable 1 (ae_of_all _ fun w ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have hsq0 : 0 ≤ Real.pi * w ^ 2 := by positivity
      linarith)
  have hlow : ∀ w ∈ L, Real.exp (-Real.pi * M ^ 2) ≤ Real.exp (-Real.pi * w ^ 2) := fun w hwL ↦ by
    have hw1 : |w| ≤ B := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hBL hwL)
    have hsq : w ^ 2 ≤ M ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (le_max_right B 0)]; exact hw1.trans (le_max_left B 0))
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  calc 0 < Real.exp (-Real.pi * M ^ 2) := Real.exp_pos _
    _ = ∫ _ in L, Real.exp (-Real.pi * M ^ 2) ∂ρ := by
          rw [setIntegral_const, Measure.real, hρL_one, ENNReal.toReal_one, one_smul]
    _ ≤ ∫ w in L, Real.exp (-Real.pi * w ^ 2) ∂ρ :=
          setIntegral_mono_on (integrableOn_const (hs := by simp [hρL_one]))
            hw_int.integrableOn hL.isClosed.measurableSet hlow
    _ ≤ ∫ w : ℝ, Real.exp (-Real.pi * w ^ 2) ∂ρ :=
          setIntegral_le_integral hw_int (ae_of_all _ fun w ↦ (Real.exp_pos _).le)

/-- **Gaussian Fourier inversion and open-interval support criterion**: if `ρ` is a Borel
probability measure on `ℝ` supported on a compact set `L` (`ρ Lᶜ = 0`) whose Fourier transform
`ξ ↦ ∫ y, cexp (-2πi ξ y) ∂ρ` is Lebesgue integrable on `ℝ`, then `Measure.support ρ ⊆ L` and
`Measure.support ρ` contains a nonempty open interval `Set.Ioo a b` (`a < b`). -/
theorem exists_open_interval_subset_of_integrable_fourier
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {L : Set ℝ} (hL : IsCompact L)
    (hρL : ρ Lᶜ = 0)
    (hInt : Integrable fun ξ : ℝ ↦
      ∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ξ * y) ∂ρ) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ Measure.support ρ ∧ Measure.support ρ ⊆ L := by
  have hsupp_sub : Measure.support ρ ⊆ L :=
    Measure.support_subset_of_isClosed hL.isClosed (ae_iff.mpr hρL)
  let ρhat : ℝ → ℂ := fun ξ ↦
    ∫ w : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ)) ∂ρ
  have hρhat_int : Integrable ρhat := hInt
  let g : ℝ → ℂ := fun y ↦
    ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ)) * ρhat ξ
  let f : ℝ → ℝ := fun y ↦ (g y).re
  have hg_cont : Continuous g := by
    refine MeasureTheory.continuous_of_dominated
      (fun y ↦ (by fun_prop : Continuous fun ξ : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ))).aestronglyMeasurable.mul
          hρhat_int.aestronglyMeasurable)
      (fun y ↦ ae_of_all _ fun ξ ↦ ?_) hρhat_int.norm (ae_of_all _ fun _ ↦ by fun_prop)
    rw [norm_mul, norm_cexp_two_pi_I_mul y ξ, one_mul]
  have hf_cont : Continuous f := Complex.continuous_re.comp hg_cont
  let ε : ℕ → ℝ := fun k ↦ ((k + 1 : ℝ))⁻¹
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun _ ↦ inv_pos.mpr (by positivity)
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
  have hmoll_lim : ∀ y : ℝ,
      Tendsto (fun k : ℕ ↦ ∫ w : ℝ, (ε k)⁻¹ * Real.exp (-Real.pi * (y - w) ^ 2 / (ε k) ^ 2) ∂ρ)
        atTop (𝓝 (f y)) := fun y ↦ by
    let F : ℕ → ℝ → ℂ := fun k ξ ↦
      ((Real.exp (-Real.pi * (ε k) ^ 2 * ξ ^ 2) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ)) * ρhat ξ
    have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) volume := fun k ↦
      ((by fun_prop : Continuous fun ξ : ℝ ↦
        ((Real.exp (-Real.pi * (ε k) ^ 2 * ξ ^ 2) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ))).aestronglyMeasurable).mul
        hρhat_int.aestronglyMeasurable
    have hF_bound : ∀ k : ℕ, ∀ᵐ ξ : ℝ, ‖F k ξ‖ ≤ ‖ρhat ξ‖ := fun k ↦ ae_of_all _ fun ξ ↦ by
      dsimp only [F]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        norm_cexp_two_pi_I_mul y ξ, mul_one]
      refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
      have hpos_prod : 0 ≤ Real.pi * (ε k) ^ 2 * ξ ^ 2 := by positivity
      linarith
    have hF_pt : ∀ᵐ ξ : ℝ, Tendsto (fun k : ℕ ↦ F k ξ) atTop
        (𝓝 (Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ)) * ρhat ξ)) :=
      ae_of_all _ fun ξ ↦ by
        have harg : Tendsto (fun k : ℕ ↦ -Real.pi * (ε k) ^ 2 * ξ ^ 2) atTop (𝓝 0) := by
          simpa using ((hε_tend.pow 2).const_mul (-Real.pi)).mul_const (ξ ^ 2)
        have hexp_r :
            Tendsto (fun k : ℕ ↦ Real.exp (-Real.pi * (ε k) ^ 2 * ξ ^ 2)) atTop (𝓝 1) := by
          have hc := (Real.continuous_exp.tendsto 0).comp harg; rwa [Real.exp_zero] at hc
        have hexp_t : Tendsto (fun k : ℕ ↦ ((Real.exp (-Real.pi * (ε k) ^ 2 * ξ ^ 2) : ℝ) : ℂ))
            atTop (𝓝 1) := by
          have hc := (Complex.continuous_ofReal.tendsto 1).comp hexp_r
          rwa [Complex.ofReal_one] at hc
        simpa only [F, one_mul] using (hexp_t.mul_const
          (Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ)))).mul_const (ρhat ξ)
    refine ((Complex.continuous_re.tendsto (g y)).comp
      (MeasureTheory.tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖ρhat ξ‖)
        hF_meas hρhat_int.norm hF_bound hF_pt)).congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_def]; rw [← gaussian_mollifier_fubini (hε_pos k) y, Complex.ofReal_re]
  have hf_nonneg : ∀ y : ℝ, 0 ≤ f y := fun y ↦
    ge_of_tendsto (hmoll_lim y) (Eventually.of_forall fun k ↦
      integral_nonneg fun _ ↦ mul_nonneg (inv_nonneg.mpr (hε_pos k).le) (Real.exp_pos _).le)
  have hgauss_pos : 0 < ∫ y : ℝ, Real.exp (-Real.pi * y ^ 2) * f y :=
    gaussian_weighted_density_pos hL hρL hInt
  have hex_pos : ∃ y₀ : ℝ, 0 < f y₀ := by
    by_contra! hall
    have hzero : ∀ y : ℝ, f y = 0 := fun y ↦ le_antisymm (hall y) (hf_nonneg y)
    simp [hzero] at hgauss_pos
  obtain ⟨y₀, hy₀_pos⟩ := hex_pos
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp (isOpen_Ioi.preimage hf_cont) y₀
    (show f y₀ / 2 < f y₀ by linarith)
  refine ⟨y₀ - δ, y₀ + δ, by linarith, fun y hy ↦ ?_, hsupp_sub⟩
  have hy_ball : y ∈ Metric.ball y₀ δ := by rwa [Real.ball_eq_Ioo]
  have hfy_pos : 0 < f y := lt_trans (half_pos hy₀_pos) (hball_sub hy_ball)
  by_contra hnot_supp
  obtain ⟨η, hη_pos, hball_zero⟩ :=
    (Metric.nhds_basis_ball.notMem_measureSupport (μ := ρ) (x := y)).mp hnot_supp
  have hmoll_le : ∀ k : ℕ,
      ∫ w : ℝ, (ε k)⁻¹ * Real.exp (-Real.pi * (y - w) ^ 2 / (ε k) ^ 2) ∂ρ ≤
        ε k / (Real.pi * η ^ 2) := fun k ↦ by
    have hεk := hε_pos k
    have hae_out : ∀ᵐ w : ℝ ∂ρ, w ∉ Metric.ball y η := by
      rw [ae_iff]; convert hball_zero using 2; ext w; simp
    have hae_le : ∀ᵐ w : ℝ ∂ρ,
        (ε k)⁻¹ * Real.exp (-Real.pi * (y - w) ^ 2 / (ε k) ^ 2) ≤ ε k / (Real.pi * η ^ 2) := by
      filter_upwards [hae_out] with w hw
      have hdist : η ≤ |y - w| := by
        rw [Metric.mem_ball, Real.dist_eq, not_lt, abs_sub_comm] at hw; exact hw
      have hsq : η ^ 2 ≤ (y - w) ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hη_pos])
      let u : ℝ := Real.pi * η ^ 2 / (ε k) ^ 2
      have hu_pos : 0 < u := by positivity
      have hexp_u : Real.exp (-u) ≤ u⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ hu_pos (by linarith [Real.add_one_le_exp u])
      have hexp_cmp : Real.exp (-Real.pi * (y - w) ^ 2 / (ε k) ^ 2) ≤ Real.exp (-u) := by
        refine Real.exp_le_exp.mpr ?_; dsimp only [u]; rw [neg_mul, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le) (sq_nonneg (ε k)))
      calc (ε k)⁻¹ * Real.exp (-Real.pi * (y - w) ^ 2 / (ε k) ^ 2)
          ≤ (ε k)⁻¹ * u⁻¹ :=
            mul_le_mul_of_nonneg_left (hexp_cmp.trans hexp_u) (inv_nonneg.mpr hεk.le)
        _ = ε k / (Real.pi * η ^ 2) := by
            dsimp only [u]; field_simp [hεk.ne', Real.pi_pos.ne', hη_pos.ne']
    have hint_k : Integrable (fun w : ℝ ↦
        (ε k)⁻¹ * Real.exp (-Real.pi * (y - w) ^ 2 / (ε k) ^ 2)) ρ := by
      refine Integrable.of_bound (by fun_prop : Continuous fun w : ℝ ↦
          (ε k)⁻¹ * Real.exp (-Real.pi * (y - w) ^ 2 / (ε k) ^ 2)).aestronglyMeasurable
          (ε k)⁻¹ (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hεk.le) (Real.exp_pos _).le)]
      refine mul_le_of_le_one_right (inv_nonneg.mpr hεk.le) (Real.exp_le_one_iff.mpr ?_)
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg (ε k))
      have hp : 0 ≤ Real.pi * (y - w) ^ 2 := by positivity
      linarith
    exact (integral_mono_ae hint_k (integrable_const _) hae_le).trans_eq (by simp)
  have hnonneg_k : ∀ k : ℕ,
      0 ≤ ∫ w : ℝ, (ε k)⁻¹ * Real.exp (-Real.pi * (y - w) ^ 2 / (ε k) ^ 2) ∂ρ :=
    fun k ↦ integral_nonneg fun _ ↦ mul_nonneg (inv_nonneg.mpr (hε_pos k).le) (Real.exp_pos _).le
  have hmoll_zero := squeeze_zero hnonneg_k hmoll_le
    (by simpa using hε_tend.div_const (Real.pi * η ^ 2))
  linarith [tendsto_nhds_unique (hmoll_lim y) hmoll_zero]

end TonelliAndFourierInversion

/-! ### Section 5.4: Main Euclidean Shifted-Product Theorem and Witnesses -/

section MainTheoremAndWitnesses

private lemma prod_mem_finset_prod {M ι : Type*} [CommMonoid M] (s : Finset ι)
    (S : ι → Set M) (f : ι → M) (hf : ∀ i ∈ s, f i ∈ S i) :
    (∏ i ∈ s, f i) ∈ ∏ i ∈ s, S i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Set.mul_mem_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_fourier_sum_log_pushforward
    {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {t : Fin n → ℝ} {γ : ℝ}
    (hγ : 1 / 2 < γ)
    (hsobolev : (∫⁻ ξ : ℝ,
      ENNReal.ofReal ((1 + |ξ|) ^ (2 * γ) *
        ∏ j : Fin n,
          ‖∫ y, Complex.exp (-2 * Real.pi * Complex.I * ξ * y)
            ∂(μ.map fun x ↦ Real.log (t j + x))‖ ^ 2)) < ⊤) :
    Integrable fun ξ : ℝ ↦
      ∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ξ * y)
        ∂((Measure.pi fun j : Fin n ↦ μ.map fun x ↦ Real.log (t j + x)).map
          fun y : Fin n → ℝ ↦ ∑ j : Fin n, y j) := by
  let ν : Fin n → Measure ℝ := fun j ↦ μ.map fun x ↦ Real.log (t j + x)
  let sumFn : (Fin n → ℝ) → ℝ := fun y ↦ ∑ j : Fin n, y j
  have hsum_cont : Continuous sumFn := by dsimp only [sumFn]; fun_prop
  let ρ : Measure ℝ := (Measure.pi ν).map sumFn
  let ρhat : ℝ → ℂ := fun ξ ↦ ∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ξ * y) ∂ρ
  have hρhat_eq : ∀ ξ : ℝ, ρhat ξ = ∏ j : Fin n,
      ∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ξ * y) ∂(ν j) := fun ξ ↦ by
    dsimp only [ρhat, ρ]
    rw [integral_map hsum_cont.measurable.aemeasurable (by fun_prop : Continuous fun y : ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))).aestronglyMeasurable]
    have hexp_sum : (fun y : Fin n → ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((sumFn y : ℝ) : ℂ))) =
        fun y : Fin n → ℝ ↦ ∏ j : Fin n,
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y j : ℂ)) := by
      ext y; dsimp only [sumFn]; rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    rw [hexp_sum]
    exact integral_fintype_prod_eq_prod (ι := Fin n) (E := fun _ ↦ ℝ) (𝕜 := ℂ) (μ := ν)
      (fun _ y ↦ Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)))
  refine ⟨continuous_fourier_prob.aestronglyMeasurable, ?_⟩
  have hpt : ∀ ξ : ℝ, ‖ρhat ξ‖ₑ ≤
      ENNReal.ofReal ((1 + |ξ|) ^ (-2 * γ)) +
        ENNReal.ofReal ((1 + |ξ|) ^ (2 * γ) *
          ∏ j : Fin n, ‖∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ξ * y) ∂(ν j)‖ ^ 2) := by
    intro ξ
    have h1pos : 0 < 1 + |ξ| := by positivity
    let a : ℝ := (1 + |ξ|) ^ (-γ)
    let b : ℝ := (1 + |ξ|) ^ γ * ‖ρhat ξ‖
    have hab : ‖ρhat ξ‖ = a * b := by
      dsimp only [a, b]
      rw [← mul_assoc, ← Real.rpow_add h1pos, neg_add_cancel, Real.rpow_zero, one_mul]
    have hamgm : ‖ρhat ξ‖ ≤ a ^ 2 + b ^ 2 := by
      have ha0 : 0 ≤ a := by positivity
      have hb0 : 0 ≤ b := mul_nonneg (by positivity) (norm_nonneg _)
      rw [hab]; nlinarith [sq_nonneg (a - b)]
    have ha2 : a ^ 2 = (1 + |ξ|) ^ (-2 * γ) := by
      dsimp only [a]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1pos.le]; ring_nf
    have hb2 : b ^ 2 = (1 + |ξ|) ^ (2 * γ) *
        ∏ j : Fin n, ‖∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ξ * y) ∂(ν j)‖ ^ 2 := by
      dsimp only [b]
      rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul h1pos.le,
        show γ * ((2 : ℕ) : ℝ) = 2 * γ by push_cast; ring,
        hρhat_eq ξ, norm_prod, ← Finset.prod_pow]
    rw [← ofReal_norm, ← ha2, ← hb2, ← ENNReal.ofReal_add (sq_nonneg a) (sq_nonneg b)]
    exact ENNReal.ofReal_le_ofReal hamgm
  calc ∫⁻ ξ : ℝ, ‖ρhat ξ‖ₑ
      ≤ ∫⁻ ξ : ℝ, (ENNReal.ofReal ((1 + |ξ|) ^ (-2 * γ)) +
          ENNReal.ofReal ((1 + |ξ|) ^ (2 * γ) *
            ∏ j : Fin n,
              ‖∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ξ * y) ∂(ν j)‖ ^ 2)) :=
        lintegral_mono hpt
    _ = (∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + |ξ|) ^ (-2 * γ))) +
          ∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + |ξ|) ^ (2 * γ) *
            ∏ j : Fin n,
              ‖∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ξ * y) ∂(ν j)‖ ^ 2) :=
        lintegral_add_left
          (ENNReal.measurable_ofReal.comp (continuous_one_add_abs_rpow (-2 * γ)).measurable) _
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨lintegral_one_add_abs_rpow_lt_top (by linarith), hsobolev⟩

/-- **Euclidean shifted-product nonempty-interior theorem**: for every integer `n ≥ 3` and every
Borel measurable set `A ⊆ ℝ` with Hausdorff dimension `ENNReal.ofReal (2 / (n : ℝ)) < dimH A`,
there exist shifts `t : Fin n → ℝ` and `a < b` such that the nonempty open interval `Set.Ioo a b`
is contained in the shifted product set `∏ i : Fin n, (t i +ᵥ A)`. -/
theorem exists_open_interval_subset_shifted_product
    {n : ℕ} (hn : 3 ≤ n) {A : Set ℝ} (hA : MeasurableSet A)
    (hdim : ENNReal.ofReal (2 / (n : ℝ)) < dimH A) :
    ∃ t : Fin n → ℝ, ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ ∏ i : Fin n, (t i +ᵥ A) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2n_pos : 0 < 2 / (n : ℝ) := div_pos two_pos hn_pos
  have hdim_le : dimH A ≤ 1 := Dynamics.dimH_le_one A
  have hdim_ne_top : dimH A ≠ ⊤ := (hdim_le.trans_lt ENNReal.one_lt_top).ne
  let d : ℝ := (dimH A).toReal
  have hd_le_one : d ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hdim_le
  have h2n_lt_d : 2 / (n : ℝ) < d :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h2n_pos.le).mp
      (by rwa [ENNReal.ofReal_toReal hdim_ne_top])
  let σ : ℝ := (2 / (n : ℝ) + d) / 2
  have h2n_lt_σ : 2 / (n : ℝ) < σ := by dsimp only [σ]; linarith
  have hσ_pos : 0 < σ := h2n_pos.trans h2n_lt_σ
  have hσ_lt_d : σ < d := by dsimp only [σ]; linarith
  have h2n_lt_one : 2 / (n : ℝ) < 1 :=
    (div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : 2 < n))
  have hσ_lt_one : σ < 1 := by dsimp only [σ]; linarith
  have hσ_dim : ENNReal.ofReal σ < dimH A := by
    rw [← ENNReal.ofReal_toReal hdim_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (hσ_pos.trans hσ_lt_d)).mpr hσ_lt_d
  obtain ⟨K, μ, hK_comp, hKA, hμ_prob, hμK, _, henergy⟩ :=
    exists_isCompact_probMeasure_rieszEnergy_lt_top hA hσ_pos hσ_dim
  obtain ⟨B₀, hKB₀⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max B₀ 1
  let R : ℝ := 2 * M + 1
  have hR_pos : 0 < R := by linarith [lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1)]
  have hKR : ∀ x ∈ K, ∀ s ∈ Icc R (2 * R), 0 < s + x ∧ s + x ≤ 5 * R / 2 := fun x hxK s hs ↦ by
    have hxM : |x| ≤ M := by
      have h1 : |x| ≤ B₀ := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hKB₀ hxK)
      exact h1.trans (le_max_left _ _)
    obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp hxM
    dsimp only [R] at hs ⊢; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨C, hC_pos, hdecay⟩ :=
    exists_intervalIntegral_norm_fourier_map_log_sq_le hμK hσ_pos hσ_lt_one henergy hR_pos hKR
  have hnσ_gt : 2 < (n : ℝ) * σ := (div_lt_iff₀' hn_pos).mp h2n_lt_σ
  let γ : ℝ := 1 / 2 + ((n : ℝ) * σ - 2) / 4
  have hγ_sob : 2 * γ - (n : ℝ) * σ < -1 := by dsimp only [γ]; linarith
  obtain ⟨t, ht_Icc, hsobolev⟩ :=
    exists_shifts_lintegral_rpow_prod_fourier_lt_top (n := n) hR_pos hC_pos hγ_sob hdecay
  let ν : Fin n → Measure ℝ := fun j ↦ μ.map fun x ↦ Real.log (t j + x)
  let mPi : Measure (Fin n → ℝ) := Measure.pi ν
  let sumFn : (Fin n → ℝ) → ℝ := fun y ↦ ∑ j : Fin n, y j
  have hsum_cont : Continuous sumFn := by dsimp only [sumFn]; fun_prop
  let ρ : Measure ℝ := mPi.map sumFn
  let Kpi : Set (Fin n → ℝ) := pi univ fun _ : Fin n ↦ K
  let logSum : (Fin n → ℝ) → ℝ := fun x ↦ ∑ j : Fin n, Real.log (t j + x j)
  let L : Set ℝ := logSum '' Kpi
  have hlogSum_cont : ContinuousOn logSum Kpi := by
    have hfin : ∀ s : Finset (Fin n),
        ContinuousOn (fun x : Fin n → ℝ ↦ ∑ j ∈ s, Real.log (t j + x j)) Kpi := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((continuousOn_const.add (continuous_apply a).continuousOn).log
          fun x (hx : x ∈ Kpi) ↦ (hKR (x a) (hx a (mem_univ a)) (t a) (ht_Icc a)).1.ne').add ih
    exact hfin Finset.univ
  have hL_comp : IsCompact L :=
    (isCompact_univ_pi fun _ ↦ hK_comp).image_of_continuousOn hlogSum_cont
  have hρL_compl : ρ Lᶜ = 0 := by
    let Kj : Fin n → Set ℝ := fun j ↦ (fun x ↦ Real.log (t j + x)) '' K
    have hKj_comp : ∀ j : Fin n, IsCompact (Kj j) := fun j ↦
      hK_comp.image_of_continuousOn ((continuousOn_const.add continuousOn_id).log
        fun x hx ↦ (hKR x hx (t j) (ht_Icc j)).1.ne')
    have hνKj : ∀ j : Fin n, ν j (Kj j) = 1 := fun j ↦ by
      have hlog_mj : Measurable fun x : ℝ ↦ Real.log (t j + x) :=
        Real.measurable_log.comp (measurable_const.add measurable_id)
      have hcompl0 : ν j (Kj j)ᶜ = 0 := by
        dsimp only [ν]
        rw [Measure.map_apply hlog_mj (hKj_comp j).isClosed.measurableSet.compl]
        have hsub_j : (fun x : ℝ ↦ Real.log (t j + x)) ⁻¹' (Kj j)ᶜ ⊆ Kᶜ :=
          fun x hx hxK ↦ hx ⟨x, hxK, rfl⟩
        exact measure_mono_null hsub_j hμK
      have h1 : ν j (Kj j) + ν j (Kj j)ᶜ = ν j univ :=
        measure_add_measure_compl (hKj_comp j).isClosed.measurableSet
      rwa [hcompl0, add_zero, measure_univ] at h1
    let PKj : Set (Fin n → ℝ) := pi univ Kj
    have hPKj_meas : MeasurableSet PKj :=
      MeasurableSet.univ_pi fun j ↦ (hKj_comp j).isClosed.measurableSet
    have hmPi_one : mPi PKj = 1 := by rw [Measure.pi_pi]; simp [hνKj]
    have hmPi_compl : mPi PKjᶜ = 0 := by
      have h1 : mPi PKj + mPi PKjᶜ = mPi univ := measure_add_measure_compl hPKj_meas
      rw [hmPi_one, measure_univ] at h1
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using h1)
    rw [Measure.map_apply hsum_cont.measurable hL_comp.isClosed.measurableSet.compl]
    have hsub_compl : sumFn ⁻¹' Lᶜ ⊆ PKjᶜ := fun y hy hyP ↦ by
      apply hy
      choose x hxK hx_eq using fun j : Fin n ↦ hyP j (mem_univ j)
      exact ⟨x, fun j _ ↦ hxK j, by simp [logSum, sumFn, hx_eq]⟩
    exact measure_mono_null hsub_compl hmPi_compl
  have hρhat_int :=
    integrable_fourier_sum_log_pushforward (by dsimp only [γ]; linarith) hsobolev
  obtain ⟨u, v, huv, hIoo_supp, hsupp_L⟩ :=
    exists_open_interval_subset_of_integrable_fourier hL_comp hρL_compl hρhat_int
  refine ⟨t, Real.exp u, Real.exp v, Real.exp_lt_exp.mpr huv, fun z hz ↦ ?_⟩
  have hz_pos : 0 < z := (Real.exp_pos u).trans hz.1
  have hlog_mem : Real.log z ∈ Ioo u v :=
    ⟨by simpa using Real.log_lt_log (Real.exp_pos u) hz.1,
      by simpa using Real.log_lt_log hz_pos hz.2⟩
  obtain ⟨x, hxKpi, hlog_eq⟩ := (hIoo_supp.trans hsupp_L) hlog_mem
  have hz_prod : z = ∏ j : Fin n, (t j + x j) := by
    calc z = Real.exp (Real.log z) := (Real.exp_log hz_pos).symm
      _ = Real.exp (∑ j : Fin n, Real.log (t j + x j)) := by rw [← hlog_eq]
      _ = ∏ j : Fin n, Real.exp (Real.log (t j + x j)) := Real.exp_sum _ _
      _ = ∏ j : Fin n, (t j + x j) := Finset.prod_congr rfl fun j _ ↦
          Real.exp_log (hKR (x j) (hxKpi j (mem_univ j)) (t j) (ht_Icc j)).1
  rw [hz_prod]
  exact prod_mem_finset_prod Finset.univ (fun i ↦ t i +ᵥ A) (fun i ↦ t i + x i)
    fun i _ ↦ Set.vadd_mem_vadd_set (hKA (hxKpi i (mem_univ i)))

/-- **Interior formulation of the Euclidean shifted-product theorem**: for `n ≥ 3` and Borel
measurable `A ⊆ ℝ` with `ENNReal.ofReal (2 / (n : ℝ)) < dimH A`, there exist shifts `t : Fin n → ℝ`
such that `∏ i : Fin n, (t i +ᵥ A)` has nonempty interior. -/
theorem exists_nonempty_interior_shifted_product
    {n : ℕ} (hn : 3 ≤ n) {A : Set ℝ} (hA : MeasurableSet A)
    (hdim : ENNReal.ofReal (2 / (n : ℝ)) < dimH A) :
    ∃ t : Fin n → ℝ, (interior (∏ i : Fin n, (t i +ᵥ A))).Nonempty := by
  obtain ⟨t, a, b, hab, hsub⟩ := exists_open_interval_subset_shifted_product hn hA hdim
  exact ⟨t, (a + b) / 2, interior_maximal hsub isOpen_Ioo ⟨by linarith, by linarith⟩⟩

/-- **Intended-domain witness (unit interval)**: for every `n ≥ 3`, the compact interval `[0, 1]`
satisfies all hypotheses of `Papers.arxiv_2607_00372.exists_open_interval_subset_shifted_product`,
and some `n`-fold shifted product of `[0, 1]` contains a nonempty open interval. -/
theorem exists_open_interval_subset_shifted_product_Icc {n : ℕ} (hn : 3 ≤ n) :
    ∃ t : Fin n → ℝ, ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ ∏ i : Fin n, (t i +ᵥ Icc (0 : ℝ) 1) := by
  have hdim_eq : dimH (Icc (0 : ℝ) 1) = 1 := by
    refine Dynamics.dimH_eq_one_of_volume_ne_zero ?_
    rw [Real.volume_Icc]; simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlt : ENNReal.ofReal (2 / (n : ℝ)) < dimH (Icc (0 : ℝ) 1) := by
    rw [hdim_eq, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      ((div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : 2 < n)))
  exact exists_open_interval_subset_shifted_product hn measurableSet_Icc hlt

/-- **Intended-domain fractal witness (middle-third Cantor set at `n = 4`)**: the classical
middle-third Cantor set `C` generated by `Dynamics.middleThirdIFS` is closed, Borel measurable, has
Lebesgue measure `0` and empty interior, satisfies `ENNReal.ofReal (2 / 4) < dimH C` since
`1 / 2 < log 2 / log 3`, and admits four shifts `t : Fin 4 → ℝ` whose shifted product
`∏ i : Fin 4, (t i +ᵥ C)` contains a nonempty open interval. -/
theorem exists_open_interval_subset_shifted_product_middleThirdCantor :
    let C : Set ℝ := ⋂ k : ℕ, ⋃ ω : ℕ → Fin 2,
      Icc (Dynamics.ifsEval Dynamics.middleThirdIFS k ω 0)
        (Dynamics.ifsEval Dynamics.middleThirdIFS k ω 1)
    IsClosed C ∧ MeasurableSet C ∧ volume C = 0 ∧ interior C = ∅ ∧
      ENNReal.ofReal (2 / (4 : ℝ)) < dimH C ∧
      ∃ t : Fin 4 → ℝ, ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ ∏ i : Fin 4, (t i +ᵥ C) := by
  intro C
  let T := Dynamics.middleThirdIFS
  have hslope : ∀ i u v, T i u - T i v = (1 / 3 : ℝ) * (u - v) := fun i u v ↦ by
    simp only [T, Dynamics.middleThirdIFS_apply]; split_ifs <;> ring
  let extWord : ∀ {k : ℕ}, (Fin k → Fin 2) → (ℕ → Fin 2) :=
    fun {k} w j ↦ if hj : j < k then w ⟨j, hj⟩ else 0
  have hlevel_eq : ∀ k : ℕ,
      (⋃ ω : ℕ → Fin 2, Icc (Dynamics.ifsEval T k ω 0) (Dynamics.ifsEval T k ω 1)) =
        ⋃ w : Fin k → Fin 2,
          Icc (Dynamics.ifsEval T k (extWord w) 0) (Dynamics.ifsEval T k (extWord w) 1) := by
    intro k; ext x; simp only [mem_iUnion]
    refine ⟨fun ⟨ω, hx⟩ ↦ ⟨fun i : Fin k ↦ ω i.1, ?_⟩, fun ⟨w, hx⟩ ↦ ⟨extWord w, hx⟩⟩
    have hcongr : ∀ j < k, ω j = extWord (fun i : Fin k ↦ ω i.1) j :=
      fun j hj ↦ by simp [extWord, hj]
    rwa [← Dynamics.ifsEval_congr T hcongr 0, ← Dynamics.ifsEval_congr T hcongr 1]
  have hC_closed : IsClosed C :=
    isClosed_iInter fun k ↦ by
      rw [hlevel_eq k]; exact isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc
  have hC_meas : MeasurableSet C := hC_closed.measurableSet
  have hC_vol : volume C = 0 := by
    have hle_k : ∀ k : ℕ, volume C ≤ (ENNReal.ofReal (2 / 3)) ^ k := fun k ↦ by
      calc volume C
          ≤ volume (⋃ w : Fin k → Fin 2,
              Icc (Dynamics.ifsEval T k (extWord w) 0) (Dynamics.ifsEval T k (extWord w) 1)) := by
            rw [← hlevel_eq k]; exact measure_mono (iInter_subset _ k)
        _ ≤ ∑ w : Fin k → Fin 2,
              volume (Icc (Dynamics.ifsEval T k (extWord w) 0)
                (Dynamics.ifsEval T k (extWord w) 1)) := measure_iUnion_fintype_le volume _
        _ = ∑ _w : Fin k → Fin 2, ENNReal.ofReal ((1 / 3 : ℝ) ^ k) :=
            Finset.sum_congr rfl fun w _ ↦ by
              rw [Real.volume_Icc, Dynamics.ifsEval_sub hslope k (extWord w) 1 0]; ring_nf
        _ = (2 : ℝ≥0∞) ^ k * ENNReal.ofReal ((1 / 3 : ℝ) ^ k) := by simp [Fintype.card_fin]
        _ = (ENNReal.ofReal (2 / 3)) ^ k := by
            rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat,
              ← ENNReal.ofReal_pow zero_le_two, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
              ENNReal.ofReal_pow (by positivity)]; norm_num
    have hlt1 : ENNReal.ofReal (2 / 3) < 1 := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1) (Eventually.of_forall hle_k))
  have hC_int : interior C = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro x hx
    obtain ⟨r, hr_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hpos : 0 < volume (Metric.ball x r) := by
      rw [Real.volume_ball]; exact ENNReal.ofReal_pos.mpr (by positivity)
    exact not_le_of_gt hpos (hC_vol ▸ measure_mono hball_sub)
  have hC_dim : ENNReal.ofReal (2 / (4 : ℝ)) < dimH C := by
    have hlog_lt : 2 / (4 : ℝ) < Real.log 2 / Real.log 3 := by
      rw [div_lt_div_iff₀ (by norm_num) (Real.log_pos (by norm_num))]
      have h2log2 : (4 : ℝ) * Real.log 2 = 2 * Real.log ((2 : ℝ) ^ 2) := by
        rw [Real.log_pow]; push_cast; ring
      have hlt34 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
      norm_num at h2log2; linarith
    exact ((ENNReal.ofReal_lt_ofReal_iff (div_pos (Real.log_pos one_lt_two)
      (Real.log_pos (by norm_num)))).mpr hlog_lt).trans_le
        MeasureTheory.le_dimH_middleThirdCantor_of_cantor_gap
  exact ⟨hC_closed, hC_meas, hC_vol, hC_int, hC_dim,
    exists_open_interval_subset_shifted_product (by norm_num : 3 ≤ 4) hC_meas hC_dim⟩

private lemma countable_finset_prod {M ι : Type*} [CommMonoid M] (s : Finset ι)
    (S : ι → Set M) (hS : ∀ i ∈ s, (S i).Countable) :
    (∏ i ∈ s, S i).Countable := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, ← Set.singleton_one]
    exact Set.countable_singleton (1 : M)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Set.Countable.image2 (hS a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)) (· * ·)

/-- **Dimension-threshold sharpness witness (`ℤ ⊆ ℝ`)**: the set `A = Set.range (Int.cast : ℤ → ℝ)`
is Borel measurable with `dimH A = 0` (violating `dimH A > 2 / n`), and for every `n : ℕ` and every
shift tuple `t : Fin n → ℝ`, the shifted product `∏ i : Fin n, (t i +ᵥ A)` is countable and
therefore contains no nonempty open interval `Set.Ioo a b` (`a < b`). -/
theorem not_exists_open_interval_subset_shifted_product_intRange :
    let A : Set ℝ := range (Int.cast : ℤ → ℝ)
    MeasurableSet A ∧ dimH A = 0 ∧
      ∀ (n : ℕ) (t : Fin n → ℝ),
        (∏ i : Fin n, (t i +ᵥ A)).Countable ∧
          ∀ a b : ℝ, a < b → ¬ Ioo a b ⊆ ∏ i : Fin n, (t i +ᵥ A) := by
  intro A
  have hA_cnt : A.Countable := countable_range _
  refine ⟨hA_cnt.measurableSet, hA_cnt.dimH_zero, fun n t ↦ ?_⟩
  have hprod_cnt : (∏ i : Fin n, (t i +ᵥ A)).Countable := by
    refine countable_finset_prod Finset.univ _ fun i _ ↦ ?_
    have heq : t i +ᵥ A = (fun x : ℝ ↦ t i + x) '' A := by
      ext y; simp only [mem_vadd_set, mem_image, vadd_eq_add]
    rw [heq]; exact hA_cnt.image _
  refine ⟨hprod_cnt, fun a b hab hsub ↦ ?_⟩
  have hvol_pos : 0 < volume (Ioo a b) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact not_le_of_gt hvol_pos ((hprod_cnt.measure_zero volume) ▸ measure_mono hsub)

end MainTheoremAndWitnesses

end Papers.arxiv_2607_00372
