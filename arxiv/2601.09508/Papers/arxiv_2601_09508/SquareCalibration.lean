module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Peyen, "Oracle-free Boltzmann Sampling
   for Powersets", arXiv:2601.09508 (v3), https://arxiv.org/abs/2601.09508. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09508.SquarePartitionLimit
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Strict Partitions into Squares: Discrete Expectation Calibration and Limit Linkage (Ex. 9)

This module completes Section 4, Example 9 (, `main.tex`, lines 345–374) of
Jean C. Peyen, *Oracle-free Boltzmann Sampling for Powersets* (`arXiv:2601.09508v3`), building
on `Papers/arxiv_2601_09508/SquarePartitions.lean` and
`Papers/arxiv_2601_09508/SquarePartitionLimit.lean`.

We prove that in the calibration regime `0 < eN`, `0 < eM`, `eM / (2 * eN) → 0`, and
`squareKappa eN eM = eM^3 / eN → 0` under `(z_1, z_2) = (squareCalibZ1 eN eM, squareCalibZ2 eN eM)`:
1. **Discrete Boltzmann expected length and expected size calibration**:
   `squareBoltzmannExpectedLength (squareCalibZ1 (eN i) (eM i)) (squareCalibZ2 (eN i) (eM i))`
   `~[l] eM` and
   `squareBoltzmannExpectedSize (squareCalibZ1 (eN i) (eM i)) (squareCalibZ2 (eN i) (eM i))`
   `~[l] eN` (together with fixed-`eM > 0`, `eN → ∞` specializations).
2. **Expected loop-iteration asymptotics in terms of discrete expectations**:
   `squareLambdaBar (z_1 i) (z_2 i) ~[l] √(2 * 𝔼_{z_1, z_2}(N) * 𝔼_{z_1, z_2}(M)) / Γ(3 / 2)`
   along `(squareCalibZ1, squareCalibZ2)`.
3. **Pointwise `Gamma(1 / 2, 1)` scaling limit for Young diagrams rescaled by discrete
   expectations**:
   `squareRescaledExpectedYoungDiagram (𝔼_{z_1, z_2}(N)) (𝔼_{z_1, z_2}(M)) (z_1 i) (z_2 i) x →`
   `gammaHalfSurvival x` for all `x ≥ 0` along `(squareCalibZ1, squareCalibZ2)`.

## Main declarations

* `Papers.arxiv_2601_09508.squareBoltzmannExpectedLength_isEquivalent_of_tendsto`,
  `Papers.arxiv_2601_09508.squareBoltzmannExpectedLength_isEquivalent`,
  `Papers.arxiv_2601_09508.squareBoltzmannExpectedSize_isEquivalent_of_tendsto`,
  `Papers.arxiv_2601_09508.squareBoltzmannExpectedSize_isEquivalent`.
* `Papers.arxiv_2601_09508.squareLambdaBar_isEquivalent_expected_of_tendsto`,
  `Papers.arxiv_2601_09508.squareLambdaBar_isEquivalent_expected`.
* `Papers.arxiv_2601_09508.tendsto_squareRescaledExpectedYoungDiagram_expected_of_tendsto`,
  `Papers.arxiv_2601_09508.tendsto_squareRescaledExpectedYoungDiagram_expected`.

## Source correspondence

* Section 4, Example 9 (, `main.tex`, lines 345–374) ↔
  `squareBoltzmannExpectedLength_isEquivalent_of_tendsto`,
  `squareBoltzmannExpectedLength_isEquivalent`,
  `squareBoltzmannExpectedSize_isEquivalent_of_tendsto`,
  `squareBoltzmannExpectedSize_isEquivalent`,
  `squareLambdaBar_isEquivalent_expected_of_tendsto`,
  `squareLambdaBar_isEquivalent_expected`,
  `tendsto_squareRescaledExpectedYoungDiagram_expected_of_tendsto`,
  `tendsto_squareRescaledExpectedYoungDiagram_expected`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_09508

/-! ### Discrete expected-length calibration asymptotic -/

/-- Along any filter where `0 < eN`, `0 < eM`, `eM / (2 * eN) → 0`, and `squareKappa eN eM → 0`,
the discrete Boltzmann expected length satisfies
`squareBoltzmannExpectedLength (squareCalibZ1 ..) (squareCalibZ2 ..) ~[l] eM`. -/
theorem squareBoltzmannExpectedLength_isEquivalent_of_tendsto {α : Type*} {l : Filter α}
    {eN eM : α → ℝ} (heN : ∀ᶠ i in l, 0 < eN i) (heM : ∀ᶠ i in l, 0 < eM i)
    (hratio : Tendsto (fun i ↦ eM i / (2 * eN i)) l (𝓝 0))
    (hkappa : Tendsto (fun i ↦ squareKappa (eN i) (eM i)) l (𝓝 0)) :
    (fun i ↦ squareBoltzmannExpectedLength
        (squareCalibZ1 (eN i) (eM i)) (squareCalibZ2 (eN i) (eM i))) ~[l] eM := by
  have hlim0 := tendsto_squareRescaledExpectedYoungDiagram_of_tendsto heN heM hratio hkappa
    (le_refl (0 : ℝ))
  rw [gammaHalfSurvival_zero] at hlim0
  rw [isEquivalent_iff_tendsto_one (heM.mono fun _ h ↦ h.ne')]
  refine hlim0.congr' ((heN.and heM).mono fun i ⟨hN, hM⟩ ↦ ?_)
  dsimp
  have hz1_0 := squareCalibZ1_pos (eN i) (eM i)
  have hz1_1 := squareCalibZ1_lt_one hN hM
  have hz2_pos := squareCalibZ2_pos hN hM
  rw [squareRescaledExpectedYoungDiagram_def, mul_zero, zero_div,
    ← squareBoltzmannExpectedLength_eq_squareExpectedYoungDiagram_zero hz1_0 hz1_1 hz2_pos]
  ring

private lemma ratio_and_kappa_tendsto_of_const_eM (eM : ℝ) :
    Tendsto (fun eN : ℝ ↦ eM / (2 * eN)) atTop (𝓝 0) ∧
      Tendsto (fun eN : ℝ ↦ squareKappa eN eM) atTop (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · have h2 : Tendsto (fun eN : ℝ ↦ (2 * eN)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop two_pos tendsto_id)
    simpa [Function.comp_def, div_eq_mul_inv] using (tendsto_const_nhds (x := eM)).mul h2
  · simpa [squareKappa_def, div_eq_mul_inv] using
      (tendsto_const_nhds (x := eM ^ 3)).mul tendsto_inv_atTop_zero

/-- For fixed `eM > 0`, as `eN → ∞`, the discrete Boltzmann expected length under
`(squareCalibZ1 eN eM, squareCalibZ2 eN eM)` is asymptotic to `eM`. -/
theorem squareBoltzmannExpectedLength_isEquivalent {eM : ℝ} (heM : 0 < eM) :
    (fun eN : ℝ ↦ squareBoltzmannExpectedLength
        (squareCalibZ1 eN eM) (squareCalibZ2 eN eM)) ~[atTop] fun _ ↦ eM :=
  squareBoltzmannExpectedLength_isEquivalent_of_tendsto (eventually_gt_atTop 0)
    (Eventually.of_forall fun _ ↦ heM) (ratio_and_kappa_tendsto_of_const_eM eM).1
    (ratio_and_kappa_tendsto_of_const_eM eM).2

/-! ### Unimodal Gaussian moment Riemann-sum bounds and discrete expected-size calibration -/

private def sqGaussian (t : ℝ) : ℝ := t ^ 2 * Real.exp (- (t ^ 2))

private lemma hasDerivAt_sqGaussian (t : ℝ) :
    HasDerivAt sqGaussian (2 * t * (1 - t ^ 2) * Real.exp (- (t ^ 2))) t := by
  have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hexp :
      HasDerivAt (fun u : ℝ ↦ Real.exp (- (u ^ 2))) (Real.exp (- (t ^ 2)) * (- (2 * t))) t :=
    hsq.neg.exp
  exact (hsq.mul hexp).congr_deriv (by ring)

private lemma continuous_sqGaussian : Continuous sqGaussian := by
  unfold sqGaussian
  fun_prop

private lemma sqGaussian_nonneg (t : ℝ) : 0 ≤ sqGaussian t := by
  dsimp [sqGaussian]; positivity

private lemma sqGaussian_le_one (t : ℝ) : sqGaussian t ≤ 1 := by
  dsimp [sqGaussian]
  have hexp_pos : 0 < Real.exp (t ^ 2) := Real.exp_pos _
  have hle : t ^ 2 ≤ Real.exp (t ^ 2) := by
    linarith [Real.add_one_le_exp (t ^ 2)]
  rw [Real.exp_neg]
  exact (mul_inv_le_iff₀ hexp_pos).mpr (by simpa using hle)

private lemma summable_sqGaussian_step {h : ℝ} (hh : 0 < h) :
    Summable (fun k : ℕ ↦ h * sqGaussian ((k : ℝ) * h)) := by
  have hnorm : ‖Real.exp (- (h ^ 2))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff, neg_lt_zero]
    exact sq_pos_of_pos hh
  have hlin := ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.comp_injective
    (fun (a b : ℕ) (hab : a ^ 2 = b ^ 2) ↦ Nat.pow_left_injective two_ne_zero hab)).mul_left
    (h ^ 3)
  refine hlin.of_nonneg_of_le (fun k ↦ mul_nonneg hh.le (sqGaussian_nonneg _)) fun k ↦ ?_
  dsimp [Function.comp_def, sqGaussian]
  rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_pow]
  exact le_of_eq (by ring)

private lemma integrable_sqGaussian_Ioi : IntegrableOn sqGaussian (Ioi 0) := by
  have h : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-1 * x ^ 2)) := by
    simpa [Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ)) (s := (2 : ℝ)) one_pos (by norm_num)
  exact (h.congr (Filter.Eventually.of_forall fun t ↦ by
    dsimp [sqGaussian]; ring_nf)).integrableOn

private lemma integral_Ioi_sqGaussian :
    ∫ t in Ioi (0 : ℝ), sqGaussian t = Real.sqrt Real.pi / 4 := by
  have hcongr : (∫ t in Ioi (0 : ℝ), sqGaussian t) =
      ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-1 * t ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [sqGaussian]; ring_nf
  rw [hcongr, integral_Ioi_sq_mul_exp_neg_mul_sq one_pos, gamma_three_halves_eq, Real.sqrt_one]
  ring

private lemma sqGaussian_riemann_bounds {h : ℝ} (hh : 0 < h) :
    (∫ t in Ioi (0 : ℝ), sqGaussian t) - 2 * h ≤ ∑' k : ℕ, h * sqGaussian ((k : ℝ) * h) ∧
      (∑' k : ℕ, h * sqGaussian ((k : ℝ) * h)) ≤ (∫ t in Ioi (0 : ℝ), sqGaussian t) + 2 * h := by
  let s : ℕ → Set ℝ := fun k ↦ Ioc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h)
  have hs_meas : ∀ k : ℕ, MeasurableSet (s k) := fun _ ↦ measurableSet_Ioc
  have hs_disj : Pairwise (Function.onFun Disjoint s) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine Set.disjoint_left.mpr fun t hti htj ↦ ?_
      have hle : ((i + 1 : ℕ) : ℝ) * h ≤ (j : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : i + 1 ≤ j)) hh.le
      linarith [hti.2, htj.1]
    · refine Set.disjoint_left.mpr fun t hti htj ↦ ?_
      have hle : ((j + 1 : ℕ) : ℝ) * h ≤ (i : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j + 1 ≤ i)) hh.le
      linarith [hti.1, htj.2]
  have hs_union : (⋃ k : ℕ, s k) = Ioi 0 := by
    ext t
    simp only [mem_iUnion, mem_Ioc, mem_Ioi, s]
    constructor
    · rintro ⟨k, hk1, _⟩
      exact lt_of_le_of_lt (by positivity) hk1
    · intro ht
      have hdiv_pos : 0 < t / h := div_pos ht hh
      let k : ℕ := Nat.ceil (t / h) - 1
      have hceil_pos : 1 ≤ Nat.ceil (t / h) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hdiv_pos).ne'
      refine ⟨k, ?_, ?_⟩
      · have hk_lt : (k : ℝ) < t / h := by
          by_cases h0 : Nat.ceil (t / h) = 1
          · simp [k, h0, hdiv_pos]
          · by_contra hge
            push Not at hge
            have hle_ceil : Nat.ceil (t / h) ≤ k := Nat.ceil_le.mpr hge
            omega
        exact (lt_div_iff₀ hh).mp hk_lt
      · have hk1_eq : k + 1 = Nat.ceil (t / h) := Nat.sub_add_cancel hceil_pos
        have hle : t / h ≤ ((k + 1 : ℕ) : ℝ) := by rw [hk1_eq]; exact Nat.le_ceil _
        exact (div_le_iff₀ hh).mp hle
  have hhasSum_int : HasSum (fun k : ℕ ↦ ∫ t in s k, sqGaussian t)
      (∫ t in Ioi (0 : ℝ), sqGaussian t) := by
    simpa only [hs_union] using hasSum_integral_iUnion hs_meas hs_disj
      (hs_union.symm ▸ integrable_sqGaussian_Ioi)
  have hstep := summable_sqGaussian_step hh
  have hmono_Icc : MonotoneOn sqGaussian (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) continuous_sqGaussian.continuousOn
      (fun t _ ↦ (hasDerivAt_sqGaussian t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_sqGaussian t).deriv]
    have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h2 : 0 ≤ 2 * t := by linarith [ht.1]
    exact mul_nonneg (mul_nonneg h2 h1) (Real.exp_pos _).le
  have hanti_Ici : AntitoneOn sqGaussian (Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) continuous_sqGaussian.continuousOn
      (fun t _ ↦ (hasDerivAt_sqGaussian t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hasDerivAt_sqGaussian t).deriv]
    have h1 : 1 - t ^ 2 ≤ 0 := by nlinarith [ht.out]
    have h2 : 0 ≤ 2 * t := by linarith [ht.out]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h2 h1) (Real.exp_pos _).le
  let m1 : ℕ := Nat.floor (1 / h)
  have hm1_le : ((m1 : ℕ) : ℝ) * h ≤ 1 := by
    have hfl : (m1 : ℝ) ≤ 1 / h := Nat.floor_le (by positivity)
    exact (le_div_iff₀ hh).mp hfl
  have hm1_gt : 1 < (((m1 + 1 : ℕ) : ℝ)) * h := by
    have hfl : 1 / h < (m1 : ℝ) + 1 := Nat.lt_floor_add_one (1 / h)
    have hfl' : 1 / h < ((m1 + 1 : ℕ) : ℝ) := by push_cast; exact hfl
    exact (div_lt_iff₀ hh).mp hfl'
  have hlen (k : ℕ) : volume.real (s k) = h := by
    dsimp [s]
    rw [Real.volume_real_Ioc_of_le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hh.le)]
    push_cast; ring
  have hbox_low (k : ℕ) :
      (∫ t in s k, sqGaussian t) ≤
        h * (if k < m1 then sqGaussian (((k + 1 : ℕ) : ℝ) * h)
             else if k = m1 then 1 else sqGaussian ((k : ℝ) * h)) := by
    let B : ℝ := if k < m1 then sqGaussian (((k + 1 : ℕ) : ℝ) * h)
                 else if k = m1 then 1 else sqGaussian ((k : ℝ) * h)
    have hle : (∫ t in s k, sqGaussian t) ≤ ∫ _t in s k, B := by
      refine setIntegral_mono_on
        (integrable_sqGaussian_Ioi.mono_set fun u hu ↦ lt_of_le_of_lt (by positivity) hu.1)
        (integrableOn_const (by dsimp [s]; exact measure_Ioc_lt_top.ne)) (hs_meas k) fun t ht ↦ ?_
      dsimp [B]
      split_ifs with hlt heq
      · have hk1_le : ((k + 1 : ℕ) : ℝ) * h ≤ 1 :=
          (mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by omega : k + 1 ≤ m1)) hh.le).trans hm1_le
        have ht0 : 0 ≤ t := le_trans (by positivity) ht.1.le
        exact hmono_Icc ⟨ht0, ht.2.trans hk1_le⟩ ⟨by positivity, hk1_le⟩ ht.2
      · exact sqGaussian_le_one t
      · have hk_ge : 1 ≤ (k : ℝ) * h :=
          hm1_gt.le.trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by omega : m1 + 1 ≤ k)) hh.le)
        exact hanti_Ici hk_ge (hk_ge.trans ht.1.le) ht.1.le
    rw [setIntegral_const, smul_eq_mul, hlen k] at hle
    exact hle
  have hbox_high (k : ℕ) :
      h * (if k < m1 then sqGaussian ((k : ℝ) * h)
           else if k = m1 then 0 else sqGaussian (((k + 1 : ℕ) : ℝ) * h)) ≤
        ∫ t in s k, sqGaussian t := by
    let B : ℝ := if k < m1 then sqGaussian ((k : ℝ) * h)
                 else if k = m1 then 0 else sqGaussian (((k + 1 : ℕ) : ℝ) * h)
    have hle : (∫ _t in s k, B) ≤ ∫ t in s k, sqGaussian t := by
      refine setIntegral_mono_on (integrableOn_const (by dsimp [s]; exact measure_Ioc_lt_top.ne))
        (integrable_sqGaussian_Ioi.mono_set fun u hu ↦ lt_of_le_of_lt (by positivity) hu.1)
        (hs_meas k) fun t ht ↦ ?_
      dsimp [B]
      split_ifs with hlt heq
      · have hk1_le : ((k + 1 : ℕ) : ℝ) * h ≤ 1 :=
          (mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by omega : k + 1 ≤ m1)) hh.le).trans hm1_le
        have hkh_le : (k : ℝ) * h ≤ 1 :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hh.le).trans hk1_le
        exact hmono_Icc ⟨by positivity, hkh_le⟩
          ⟨le_trans (by positivity) ht.1.le, ht.2.trans hk1_le⟩ ht.1.le
      · exact sqGaussian_nonneg t
      · have hk_ge : 1 ≤ (k : ℝ) * h :=
          hm1_gt.le.trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by omega : m1 + 1 ≤ k)) hh.le)
        exact hanti_Ici (hk_ge.trans ht.1.le)
          (hk_ge.trans (ht.1.le.trans ht.2)) ht.2
    rw [setIntegral_const, smul_eq_mul, hlen k] at hle
    exact hle
  rw [← hhasSum_int.tsum_eq,
    ← Summable.sum_add_tsum_nat_add (m1 + 1) hhasSum_int.summable,
    ← Summable.sum_add_tsum_nat_add (m1 + 1) hstep]
  constructor
  · have hsum_head : ∑ k ∈ Finset.range m1, ∫ t in s k, sqGaussian t ≤
        ∑ k ∈ Finset.range m1, h * sqGaussian (((k + 1 : ℕ) : ℝ) * h) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_lt : k < m1 := Finset.mem_range.mp hk
      simpa [hk_lt] using hbox_low k
    have hshift : ∑ k ∈ Finset.range m1, h * sqGaussian (((k + 1 : ℕ) : ℝ) * h) ≤
        ∑ k ∈ Finset.range (m1 + 1), h * sqGaussian ((k : ℝ) * h) := by
      rw [Finset.sum_range_succ' (fun k ↦ h * sqGaussian ((k : ℝ) * h)) m1]
      linarith [mul_nonneg hh.le (sqGaussian_nonneg (((0 : ℕ) : ℝ) * h))]
    have hm1_int : ∫ t in s m1, sqGaussian t ≤ h := by
      have h0 := hbox_low m1
      simpa using h0
    have hfin : (∑ k ∈ Finset.range (m1 + 1), ∫ t in s k, sqGaussian t) - 2 * h ≤
        ∑ k ∈ Finset.range (m1 + 1), h * sqGaussian ((k : ℝ) * h) := by
      rw [Finset.sum_range_succ]
      linarith [hm1_int, hsum_head, hshift]
    have htail : (∑' j : ℕ, ∫ t in s (j + (m1 + 1)), sqGaussian t) ≤
        ∑' j : ℕ, h * sqGaussian (((j + (m1 + 1) : ℕ) : ℝ) * h) := by
      refine (hhasSum_int.summable.comp_injective (add_left_injective (m1 + 1))).tsum_le_tsum
        (fun j ↦ ?_) (hstep.comp_injective (add_left_injective (m1 + 1)))
      have hlt : ¬ (j + (m1 + 1) < m1) := by omega
      have hne : j + (m1 + 1) ≠ m1 := by omega
      simpa [hlt, hne] using hbox_low (j + (m1 + 1))
    linarith
  · have hsum_head : ∑ k ∈ Finset.range m1, h * sqGaussian ((k : ℝ) * h) ≤
        ∑ k ∈ Finset.range m1, ∫ t in s k, sqGaussian t := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_lt : k < m1 := Finset.mem_range.mp hk
      simpa [hk_lt] using hbox_high k
    have hm1_int : 0 ≤ ∫ t in s m1, sqGaussian t := by
      have h0 := hbox_high m1
      simpa using h0
    have hm1_le_h : h * sqGaussian ((m1 : ℝ) * h) ≤ h :=
      mul_le_of_le_one_right hh.le (sqGaussian_le_one _)
    have hm1_succ_le_h : h * sqGaussian (((m1 + 1 : ℕ) : ℝ) * h) ≤ h :=
      mul_le_of_le_one_right hh.le (sqGaussian_le_one _)
    have htail_shift :
        (∑' j : ℕ, h * sqGaussian (((j + 1 + (m1 + 1) : ℕ) : ℝ) * h)) ≤
          ∑' j : ℕ, ∫ t in s (j + (m1 + 1)), sqGaussian t := by
      let f1 : ℕ → ℝ := fun j ↦ h * sqGaussian (((j + (m1 + 2) : ℕ) : ℝ) * h)
      let f2 : ℕ → ℝ := fun j ↦ ∫ t in s (j + (m1 + 1)), sqGaussian t
      have hf1 : Summable f1 := hstep.comp_injective (add_left_injective (m1 + 2))
      have hf2 : Summable f2 :=
        hhasSum_int.summable.comp_injective (add_left_injective (m1 + 1))
      have hle_j (j : ℕ) : f1 j ≤ f2 j := by
        have hlt : ¬ (j + (m1 + 1) < m1) := by omega
        have hne : j + (m1 + 1) ≠ m1 := by omega
        have h0 := hbox_high (j + (m1 + 1))
        simp only [hlt, ↓reduceIte, hne] at h0
        dsimp [f1, f2]
        rwa [show j + (m1 + 2) = j + (m1 + 1) + 1 by omega]
      change ∑' j : ℕ, h * sqGaussian (((j + 1 + (m1 + 1) : ℕ) : ℝ) * h) ≤ ∑' j : ℕ, f2 j
      calc
        ∑' j : ℕ, h * sqGaussian (((j + 1 + (m1 + 1) : ℕ) : ℝ) * h)
            = ∑' j : ℕ, f1 j := tsum_congr fun j ↦ by
              dsimp [f1]; rw [show j + 1 + (m1 + 1) = j + (m1 + 2) by omega]
        _ ≤ ∑' j : ℕ, f2 j := hf1.tsum_le_tsum hle_j hf2
    have htail_eq :
        (∑' j : ℕ, h * sqGaussian (((j + (m1 + 1) : ℕ) : ℝ) * h)) =
          h * sqGaussian (((m1 + 1 : ℕ) : ℝ) * h) +
            ∑' j : ℕ, h * sqGaussian (((j + 1 + (m1 + 1) : ℕ) : ℝ) * h) := by
      have hs : Summable (fun j : ℕ ↦ h * sqGaussian (((j + (m1 + 1) : ℕ) : ℝ) * h)) :=
        hstep.comp_injective (add_left_injective (m1 + 1))
      rw [← Summable.sum_add_tsum_nat_add 1 hs, Finset.sum_range_one]
      refine congr_arg₂ (· + ·) (by simp) ?_
      exact tsum_congr fun j ↦ by rw [show j + 1 + (m1 + 1) = (j + 1) + (m1 + 1) by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, htail_eq]
    have htail_sum_eq :
        (∑' i : ℕ, (fun k ↦ ∫ t in s k, sqGaussian t) (i + (m1 + 1))) =
          ∑' j : ℕ, ∫ t in s (j + (m1 + 1)), sqGaussian t := rfl
    linarith

private lemma squareCalib_size_scale_eq {eN eM : ℝ} (heN : 0 < eN) (heM : 0 < eM) :
    (1 / eN) * squareCalibZ2 eN eM =
      (4 / Real.sqrt Real.pi) * (Real.sqrt (eM / (2 * eN))) ^ 3 := by
  let h : ℝ := Real.sqrt (eM / (2 * eN))
  have hh_sq : h ^ 2 = eM / (2 * eN) := Real.sq_sqrt (by positivity)
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by positivity)
  rw [squareCalibZ2_def, squareKappa_def, gamma_three_halves_eq]
  have hkap : eM ^ 3 / eN / 2 = eM ^ 2 * h ^ 2 := by
    dsimp [h]; rw [hh_sq]; field_simp
  rw [hkap, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq heM.le]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have heN_ne : eN ≠ 0 := heN.ne'
  have hm_eq : eM = 2 * eN * h ^ 2 := by
    dsimp [h]; rw [hh_sq]; field_simp
  calc
    (1 / eN) * (eM * Real.sqrt (h ^ 2) / (Real.sqrt Real.pi / 2))
        = (1 / eN) * ((2 * eN * h ^ 2) * h / (Real.sqrt Real.pi / 2)) := by
      rw [Real.sqrt_sq hh_pos.le, ← hm_eq]
    _ = 4 / Real.sqrt Real.pi * h ^ 3 := by field_simp; ring

private lemma squareExpectedSize_div_eN_bounds {eN eM : ℝ} (heN : 0 < eN) (heM : 0 < eM) :
    (1 / (1 + squareCalibZ2 eN eM)) *
        ((4 / Real.sqrt Real.pi) * ((Real.sqrt Real.pi / 4) - 2 * Real.sqrt (eM / (2 * eN)))) ≤
      squareBoltzmannExpectedSize (squareCalibZ1 eN eM) (squareCalibZ2 eN eM) / eN ∧
      squareBoltzmannExpectedSize (squareCalibZ1 eN eM) (squareCalibZ2 eN eM) / eN ≤
        (4 / Real.sqrt Real.pi) * ((Real.sqrt Real.pi / 4) + 2 * Real.sqrt (eM / (2 * eN))) := by
  let h : ℝ := Real.sqrt (eM / (2 * eN))
  let z1 : ℝ := squareCalibZ1 eN eM
  let z2 : ℝ := squareCalibZ2 eN eM
  let cpi : ℝ := 4 / Real.sqrt Real.pi
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by positivity)
  have hcpi_pos : 0 < cpi := by dsimp [cpi]; positivity
  have hz1_0 : 0 < z1 := squareCalibZ1_pos eN eM
  have hz1_1 : z1 < 1 := squareCalibZ1_lt_one heN heM
  have hz2_pos : 0 < z2 := squareCalibZ2_pos heN heM
  have hscale : (1 / eN) * z2 = cpi * h ^ 3 := squareCalib_size_scale_eq heN heM
  have hpow_eq (k : ℕ) : z1 ^ (k ^ 2) = Real.exp (- (((k : ℝ) * h) ^ 2)) := by
    dsimp [z1, h]
    rw [squareCalibZ1_def, ← Real.exp_nat_mul]
    congr 1
    rw [Nat.cast_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hterm_eq (k : ℕ) :
      (1 / eN) * (((k ^ 2 : ℕ) : ℝ) * (z2 * z1 ^ (k ^ 2))) =
        cpi * (h * sqGaussian ((k : ℝ) * h)) := by
    calc
      (1 / eN) * (((k ^ 2 : ℕ) : ℝ) * (z2 * z1 ^ (k ^ 2)))
          = ((1 / eN) * z2) * (((k : ℝ) ^ 2) * Real.exp (- (((k : ℝ) * h) ^ 2))) := by
        rw [Nat.cast_pow, hpow_eq]; ring
      _ = (cpi * h ^ 3) * (((k : ℝ) ^ 2) * Real.exp (- (((k : ℝ) * h) ^ 2))) := by
        rw [hscale]
      _ = cpi * (h * sqGaussian ((k : ℝ) * h)) := by
        dsimp [sqGaussian]; ring
  have hsum_gauss : Summable (fun k : ℕ ↦ cpi * (h * sqGaussian ((k : ℝ) * h))) :=
    (summable_sqGaussian_step hh_pos).mul_left cpi
  have hsum_actual : Summable (fun k : ℕ ↦
      (1 / eN) * (((k ^ 2 : ℕ) : ℝ) * (z2 * z1 ^ (k ^ 2) / (1 + z2 * z1 ^ (k ^ 2))))) := by
    refine hsum_gauss.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
    rw [← hterm_eq k]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      (by positivity)
    exact div_le_self (by positivity) (by linarith [mul_pos hz2_pos (pow_pos hz1_0 (k ^ 2))])
  have hdiv_eq :
      squareBoltzmannExpectedSize z1 z2 / eN =
        ∑' k : ℕ, (1 / eN) *
          (((k ^ 2 : ℕ) : ℝ) * (z2 * z1 ^ (k ^ 2) / (1 + z2 * z1 ^ (k ^ 2)))) := by
    rw [squareBoltzmannExpectedSize_eq_tsum hz1_0 hz1_1 hz2_pos, div_eq_mul_inv, ← one_div,
      mul_comm, ← tsum_mul_left]
  rw [hdiv_eq]
  have hriem := sqGaussian_riemann_bounds hh_pos
  rw [integral_Ioi_sqGaussian] at hriem
  constructor
  · have hsum_low : Summable (fun k : ℕ ↦
        (1 / (1 + z2)) * (cpi * (h * sqGaussian ((k : ℝ) * h)))) :=
      hsum_gauss.mul_left (1 / (1 + z2))
    calc
      (1 / (1 + z2)) * (cpi * ((Real.sqrt Real.pi / 4) - 2 * h))
          ≤ (1 / (1 + z2)) * (cpi * ∑' k : ℕ, h * sqGaussian ((k : ℝ) * h)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hriem.1 hcpi_pos.le) (by positivity)
      _ = ∑' k : ℕ, (1 / (1 + z2)) * (cpi * (h * sqGaussian ((k : ℝ) * h))) := by
        rw [← tsum_mul_left, ← tsum_mul_left]
      _ ≤ ∑' k : ℕ, (1 / eN) *
            (((k ^ 2 : ℕ) : ℝ) * (z2 * z1 ^ (k ^ 2) / (1 + z2 * z1 ^ (k ^ 2)))) := by
        refine hsum_low.tsum_le_tsum (fun k ↦ ?_) hsum_actual
        rw [← hterm_eq k]
        have hden_le : 1 + z2 * z1 ^ (k ^ 2) ≤ 1 + z2 :=
          add_le_add_right (mul_le_of_le_one_right hz2_pos.le (pow_le_one₀ hz1_0.le hz1_1.le)) 1
        calc
          (1 / (1 + z2)) * ((1 / eN) * (((k ^ 2 : ℕ) : ℝ) * (z2 * z1 ^ (k ^ 2))))
              = (1 / eN) * (((k ^ 2 : ℕ) : ℝ) * (z2 * z1 ^ (k ^ 2) / (1 + z2))) := by ring
          _ ≤ (1 / eN) * (((k ^ 2 : ℕ) : ℝ) *
                (z2 * z1 ^ (k ^ 2) / (1 + z2 * z1 ^ (k ^ 2)))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
              (by positivity)
            exact div_le_div_of_nonneg_left (by positivity)
              (by linarith [mul_pos hz2_pos (pow_pos hz1_0 (k ^ 2))]) hden_le
  · calc
      ∑' k : ℕ, (1 / eN) * (((k ^ 2 : ℕ) : ℝ) * (z2 * z1 ^ (k ^ 2) / (1 + z2 * z1 ^ (k ^ 2))))
          ≤ ∑' k : ℕ, cpi * (h * sqGaussian ((k : ℝ) * h)) := by
        refine hsum_actual.tsum_le_tsum (fun k ↦ ?_) hsum_gauss
        rw [← hterm_eq k]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          (by positivity)
        exact div_le_self (by positivity) (by linarith [mul_pos hz2_pos (pow_pos hz1_0 (k ^ 2))])
      _ = cpi * ∑' k : ℕ, h * sqGaussian ((k : ℝ) * h) := tsum_mul_left
      _ ≤ cpi * ((Real.sqrt Real.pi / 4) + 2 * h) :=
        mul_le_mul_of_nonneg_left hriem.2 hcpi_pos.le

/-- Along any filter where `0 < eN`, `0 < eM`, `eM / (2 * eN) → 0`, and `squareKappa eN eM → 0`,
the discrete Boltzmann expected size satisfies
`squareBoltzmannExpectedSize (squareCalibZ1 ..) (squareCalibZ2 ..) ~[l] eN`. -/
theorem squareBoltzmannExpectedSize_isEquivalent_of_tendsto {α : Type*} {l : Filter α}
    {eN eM : α → ℝ} (heN : ∀ᶠ i in l, 0 < eN i) (heM : ∀ᶠ i in l, 0 < eM i)
    (hratio : Tendsto (fun i ↦ eM i / (2 * eN i)) l (𝓝 0))
    (hkappa : Tendsto (fun i ↦ squareKappa (eN i) (eM i)) l (𝓝 0)) :
    (fun i ↦ squareBoltzmannExpectedSize
        (squareCalibZ1 (eN i) (eM i)) (squareCalibZ2 (eN i) (eM i))) ~[l] eN := by
  let h : α → ℝ := fun i ↦ Real.sqrt (eM i / (2 * eN i))
  let z2 : α → ℝ := fun i ↦ squareCalibZ2 (eN i) (eM i)
  have hh0 : Tendsto h l (𝓝 0) := by
    simpa [h, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hratio
  have hz2_0 : Tendsto z2 l (𝓝 0) := by
    have hk2 : Tendsto (fun i ↦ squareKappa (eN i) (eM i) / 2) l (𝓝 0) := by
      simpa using hkappa.div_const (2 : ℝ)
    simpa [z2, squareCalibZ2_def, Function.comp_def] using
      ((Real.continuous_sqrt.tendsto 0).comp hk2).div_const (Real.Gamma (3 / 2))
  let cpi : ℝ := 4 / Real.sqrt Real.pi
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hcpi_prod : cpi * (Real.sqrt Real.pi / 4) = 1 := by
    dsimp [cpi]; field_simp
  have hlow_lim : Tendsto (fun i ↦
      (1 / (1 + z2 i)) * (cpi * ((Real.sqrt Real.pi / 4) - 2 * h i))) l (𝓝 1) := by
    have h1 : Tendsto (fun i ↦ 1 / (1 + z2 i)) l (𝓝 1) := by
      have had := (tendsto_const_nhds (x := (1 : ℝ))).add hz2_0
      rw [add_zero] at had
      simpa [one_div] using had.inv₀ one_ne_zero
    have hsub : Tendsto (fun i ↦ (Real.sqrt Real.pi / 4) - 2 * h i) l
        (𝓝 (Real.sqrt Real.pi / 4)) := by
      have h2 := (tendsto_const_nhds (x := Real.sqrt Real.pi / 4)).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hh0)
      simpa using h2
    have hmul := h1.mul ((tendsto_const_nhds (x := cpi)).mul hsub)
    rwa [hcpi_prod, one_mul] at hmul
  have hhigh_lim : Tendsto (fun i ↦ cpi * ((Real.sqrt Real.pi / 4) + 2 * h i)) l (𝓝 1) := by
    have hadd : Tendsto (fun i ↦ (Real.sqrt Real.pi / 4) + 2 * h i) l
        (𝓝 (Real.sqrt Real.pi / 4)) := by
      have h2 := (tendsto_const_nhds (x := Real.sqrt Real.pi / 4)).add
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hh0)
      simpa using h2
    have hmul := (tendsto_const_nhds (x := cpi)).mul hadd
    rwa [hcpi_prod] at hmul
  rw [isEquivalent_iff_tendsto_one (heN.mono fun _ h ↦ h.ne')]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · exact (heN.and heM).mono fun i ⟨hN, hM⟩ ↦ (squareExpectedSize_div_eN_bounds hN hM).1
  · exact (heN.and heM).mono fun i ⟨hN, hM⟩ ↦ (squareExpectedSize_div_eN_bounds hN hM).2

/-- For fixed `eM > 0`, as `eN → ∞`, the discrete Boltzmann expected size under
`(squareCalibZ1 eN eM, squareCalibZ2 eN eM)` is asymptotic to `eN`. -/
theorem squareBoltzmannExpectedSize_isEquivalent {eM : ℝ} (heM : 0 < eM) :
    (fun eN : ℝ ↦ squareBoltzmannExpectedSize
        (squareCalibZ1 eN eM) (squareCalibZ2 eN eM)) ~[atTop] fun eN ↦ eN :=
  squareBoltzmannExpectedSize_isEquivalent_of_tendsto (eventually_gt_atTop 0)
    (Eventually.of_forall fun _ ↦ heM) (ratio_and_kappa_tendsto_of_const_eM eM).1
    (ratio_and_kappa_tendsto_of_const_eM eM).2

/-! ### Loop-iteration asymptotic and scaling limit in terms of discrete expectations -/

/-- Along any filter where `0 < eN`, `0 < eM`, `eM / (2 * eN) → 0`, and `squareKappa eN eM → 0`,
the expected loop iteration count along `(z_1, z_2) = (squareCalibZ1 eN eM, squareCalibZ2 eN eM)`
satisfies `λ̄(z_1, z_2) ~ √(2 * 𝔼_{z_1, z_2}(N) * 𝔼_{z_1, z_2}(M)) / Γ(3 / 2)`. -/
theorem squareLambdaBar_isEquivalent_expected_of_tendsto {α : Type*} {l : Filter α}
    {eN eM : α → ℝ} (heN : ∀ᶠ i in l, 0 < eN i) (heM : ∀ᶠ i in l, 0 < eM i)
    (hratio : Tendsto (fun i ↦ eM i / (2 * eN i)) l (𝓝 0))
    (hkappa : Tendsto (fun i ↦ squareKappa (eN i) (eM i)) l (𝓝 0)) :
    (fun i ↦ squareLambdaBar (squareCalibZ1 (eN i) (eM i)) (squareCalibZ2 (eN i) (eM i))) ~[l]
      fun i ↦ Real.sqrt (2 *
        squareBoltzmannExpectedSize (squareCalibZ1 (eN i) (eM i)) (squareCalibZ2 (eN i) (eM i)) *
        squareBoltzmannExpectedLength (squareCalibZ1 (eN i) (eM i)) (squareCalibZ2 (eN i) (eM i))) /
        Real.Gamma (3 / 2) := by
  let expN : α → ℝ := fun i ↦
    squareBoltzmannExpectedSize (squareCalibZ1 (eN i) (eM i)) (squareCalibZ2 (eN i) (eM i))
  let expM : α → ℝ := fun i ↦
    squareBoltzmannExpectedLength (squareCalibZ1 (eN i) (eM i)) (squareCalibZ2 (eN i) (eM i))
  have hN_eq : expN ~[l] eN :=
    squareBoltzmannExpectedSize_isEquivalent_of_tendsto heN heM hratio hkappa
  have hM_eq : expM ~[l] eM :=
    squareBoltzmannExpectedLength_isEquivalent_of_tendsto heN heM hratio hkappa
  have hN_div : Tendsto (fun i ↦ expN i / eN i) l (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (heN.mono fun _ h ↦ h.ne')).mp hN_eq
  have hM_div : Tendsto (fun i ↦ expM i / eM i) l (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (heM.mono fun _ h ↦ h.ne')).mp hM_eq
  have hsqrt_div : Tendsto (fun i ↦
      (Real.sqrt (2 * expN i * expM i) / Real.Gamma (3 / 2)) /
        (Real.sqrt (2 * eN i * eM i) / Real.Gamma (3 / 2))) l (𝓝 1) := by
    have hprod : Tendsto (fun i ↦ (expN i / eN i) * (expM i / eM i)) l (𝓝 1) := by
      simpa using hN_div.mul hM_div
    have hsqrt : Tendsto (fun i ↦ Real.sqrt ((expN i / eN i) * (expM i / eM i))) l (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hprod
    refine hsqrt.congr' ((heN.and heM).mono fun i ⟨hN, hM⟩ ↦ ?_)
    have hexpN_nonneg : 0 ≤ expN i := by
      dsimp [expN]
      rw [squareBoltzmannExpectedSize_eq_tsum (squareCalibZ1_pos _ _)
        (squareCalibZ1_lt_one hN hM) (squareCalibZ2_pos hN hM)]
      exact tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (mul_nonneg (squareCalibZ2_pos hN hM).le
          (pow_nonneg (squareCalibZ1_pos _ _).le _))
          (add_nonneg zero_le_one (mul_nonneg (squareCalibZ2_pos hN hM).le
            (pow_nonneg (squareCalibZ1_pos _ _).le _))))
    have hexpM_nonneg : 0 ≤ expM i := by
      dsimp [expM]
      rw [squareBoltzmannExpectedLength_eq_tsum (squareCalibZ1_pos _ _)
        (squareCalibZ1_lt_one hN hM) (squareCalibZ2_pos hN hM)]
      exact tsum_nonneg fun _ ↦ div_nonneg
        (mul_nonneg (squareCalibZ2_pos hN hM).le (pow_nonneg (squareCalibZ1_pos _ _).le _))
        (add_nonneg zero_le_one (mul_nonneg (squareCalibZ2_pos hN hM).le
          (pow_nonneg (squareCalibZ1_pos _ _).le _)))
    have hgam : Real.Gamma (3 / 2) ≠ 0 := by rw [gamma_three_halves_eq]; positivity
    have hdiv_sq : Real.sqrt ((expN i / eN i) * (expM i / eM i)) =
        Real.sqrt (2 * expN i * expM i) / Real.sqrt (2 * eN i * eM i) := by
      rw [← Real.sqrt_div (by positivity)]
      congr 1
      field_simp
    dsimp
    rw [hdiv_sq, div_div_div_cancel_right₀ (a := Real.sqrt (2 * expN i * expM i))
      (b := Real.sqrt (2 * eN i * eM i)) hgam]
  have hparam : (fun i ↦ Real.sqrt (2 * eN i * eM i) / Real.Gamma (3 / 2)) ~[l]
      fun i ↦ Real.sqrt (2 * expN i * expM i) / Real.Gamma (3 / 2) := by
    refine IsEquivalent.symm ?_
    rw [isEquivalent_iff_tendsto_one]
    · exact hsqrt_div
    · refine (heN.and heM).mono fun i ⟨hN, hM⟩ ↦ ?_
      have hgam : Real.Gamma (3 / 2) ≠ 0 := by rw [gamma_three_halves_eq]; positivity
      exact div_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hgam
  exact (squareLambdaBar_isEquivalent_of_tendsto heN heM hratio).trans hparam

/-- For fixed `eM > 0`, as `eN → ∞`, the expected loop iteration count along
`(squareCalibZ1 eN eM, squareCalibZ2 eN eM)` satisfies
`λ̄(z_1, z_2) ~ √(2 * 𝔼_{z_1, z_2}(N) * 𝔼_{z_1, z_2}(M)) / Γ(3 / 2)`. -/
theorem squareLambdaBar_isEquivalent_expected {eM : ℝ} (heM : 0 < eM) :
    (fun eN : ℝ ↦ squareLambdaBar (squareCalibZ1 eN eM) (squareCalibZ2 eN eM)) ~[atTop]
      fun eN ↦ Real.sqrt (2 *
        squareBoltzmannExpectedSize (squareCalibZ1 eN eM) (squareCalibZ2 eN eM) *
        squareBoltzmannExpectedLength (squareCalibZ1 eN eM) (squareCalibZ2 eN eM)) /
        Real.Gamma (3 / 2) :=
  squareLambdaBar_isEquivalent_expected_of_tendsto (eventually_gt_atTop 0)
    (Eventually.of_forall fun _ ↦ heM) (ratio_and_kappa_tendsto_of_const_eM eM).1
    (ratio_and_kappa_tendsto_of_const_eM eM).2

/-- Along any filter where `0 < eN`, `0 < eM`, `eM / (2 * eN) → 0`, and `squareKappa eN eM → 0`,
the Young diagram rescaled directly by the true discrete expectations
`𝔼_{z_1, z_2}(N)` and `𝔼_{z_1, z_2}(M)` converges pointwise on `[0, ∞)` to `gammaHalfSurvival x`. -/
theorem tendsto_squareRescaledExpectedYoungDiagram_expected_of_tendsto {α : Type*} {l : Filter α}
    {eN eM : α → ℝ} (heN : ∀ᶠ i in l, 0 < eN i) (heM : ∀ᶠ i in l, 0 < eM i)
    (hratio : Tendsto (fun i ↦ eM i / (2 * eN i)) l (𝓝 0))
    (hkappa : Tendsto (fun i ↦ squareKappa (eN i) (eM i)) l (𝓝 0)) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun i ↦
      squareRescaledExpectedYoungDiagram
        (squareBoltzmannExpectedSize (squareCalibZ1 (eN i) (eM i)) (squareCalibZ2 (eN i) (eM i)))
        (squareBoltzmannExpectedLength (squareCalibZ1 (eN i) (eM i)) (squareCalibZ2 (eN i) (eM i)))
        (squareCalibZ1 (eN i) (eM i)) (squareCalibZ2 (eN i) (eM i)) x)
      l (𝓝 (gammaHalfSurvival x)) := by
  let expN : α → ℝ := fun i ↦
    squareBoltzmannExpectedSize (squareCalibZ1 (eN i) (eM i)) (squareCalibZ2 (eN i) (eM i))
  let expM : α → ℝ := fun i ↦
    squareBoltzmannExpectedLength (squareCalibZ1 (eN i) (eM i)) (squareCalibZ2 (eN i) (eM i))
  have hN_eq : expN ~[l] eN :=
    squareBoltzmannExpectedSize_isEquivalent_of_tendsto heN heM hratio hkappa
  have hM_eq : expM ~[l] eM :=
    squareBoltzmannExpectedLength_isEquivalent_of_tendsto heN heM hratio hkappa
  have hN_div : Tendsto (fun i ↦ expN i / eN i) l (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (heN.mono fun _ h ↦ h.ne')).mp hN_eq
  have hM_div : Tendsto (fun i ↦ expM i / eM i) l (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (heM.mono fun _ h ↦ h.ne')).mp hM_eq
  have heM_div : Tendsto (fun i ↦ eM i / expM i) l (𝓝 1) := by
    have hinv := hM_div.inv₀ one_ne_zero
    rw [inv_one] at hinv
    exact hinv.congr fun i ↦ by rw [inv_div]
  have hr_lim : Tendsto (fun i ↦ (expN i / eN i) * (eM i / expM i)) l (𝓝 1) := by
    simpa using hN_div.mul heM_div
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [gammaHalfSurvival_zero]
    have hexpM_pos : ∀ᶠ i in l, 0 < expM i := by
      have hhalf : ∀ᶠ i in l, (1 / 2 : ℝ) < expM i / eM i :=
        hM_div.eventually (Ioi_mem_nhds (by norm_num))
      exact (hhalf.and heM).mono fun i ⟨_, hM⟩ ↦ by
        have hmul := mul_pos (by linarith : (0 : ℝ) < expM i / eM i) hM
        rwa [div_mul_cancel₀ _ hM.ne'] at hmul
    refine tendsto_const_nhds.congr' ((hexpM_pos.and (heN.and heM)).mono fun i ⟨hEM, hN, hM⟩ ↦ ?_)
    dsimp
    rw [squareRescaledExpectedYoungDiagram_def, mul_zero, zero_div,
      ← squareBoltzmannExpectedLength_eq_squareExpectedYoungDiagram_zero
        (squareCalibZ1_pos _ _) (squareCalibZ1_lt_one hN hM) (squareCalibZ2_pos hN hM)]
    have hEM_ne : expM i ≠ 0 := hEM.ne'
    change 1 = (1 / expM i) * expM i
    field_simp [hEM_ne]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hcont : ContinuousWithinAt gammaHalfSurvival (Ici 0) x :=
      continuousOn_gammaHalfSurvival x hx
    rw [Metric.continuousWithinAt_iff] at hcont
    rcases hcont (ε / 2) (half_pos hε) with ⟨δ, hδ, hδ_map⟩
    let x1 : ℝ := max 0 (x - min (δ / 2) (x / 2))
    let x2 : ℝ := x + min (δ / 2) (x / 2)
    have hx1_nonneg : 0 ≤ x1 := le_max_left 0 _
    have hx1_lt : x1 < x := by
      dsimp [x1]
      exact max_lt hx_pos (by linarith [lt_min (half_pos hδ) (half_pos hx_pos)])
    have hx2_nonneg : 0 ≤ x2 := by linarith [le_min (half_pos hδ).le (half_pos hx_pos).le]
    have hx_lt_x2 : x < x2 := by
      dsimp [x2]; linarith [lt_min (half_pos hδ) (half_pos hx_pos)]
    have hx1_dist : dist x1 x < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx1_lt), neg_sub]
      have h1 : x - min (δ / 2) (x / 2) ≤ x1 := le_max_right _ _
      linarith [min_le_left (δ / 2) (x / 2)]
    have hx2_dist : dist x2 x < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx_lt_x2)]
      have h2 : x2 - x = min (δ / 2) (x / 2) := by dsimp [x2]; ring
      linarith [min_le_left (δ / 2) (x / 2)]
    have hg1 : |gammaHalfSurvival x1 - gammaHalfSurvival x| < ε / 2 := by
      simpa [Real.dist_eq] using hδ_map hx1_nonneg hx1_dist
    have hg2 : |gammaHalfSurvival x2 - gammaHalfSurvival x| < ε / 2 := by
      simpa [Real.dist_eq] using hδ_map hx2_nonneg hx2_dist
    have hlow_ev : ∀ᶠ i in l, x1 / x ≤ (expN i / eN i) * (eM i / expM i) :=
      hr_lim.eventually (Ici_mem_nhds ((div_lt_one hx_pos).mpr hx1_lt))
    have hhigh_ev : ∀ᶠ i in l, (expN i / eN i) * (eM i / expM i) ≤ x2 / x :=
      hr_lim.eventually (Iic_mem_nhds ((one_lt_div hx_pos).mpr hx_lt_x2))
    have hR1 : Tendsto (fun i ↦ (eM i / expM i) * squareRescaledExpectedYoungDiagram
        (eN i) (eM i) (squareCalibZ1 (eN i) (eM i)) (squareCalibZ2 (eN i) (eM i)) x1)
        l (𝓝 (gammaHalfSurvival x1)) := by
      simpa using heM_div.mul
        (tendsto_squareRescaledExpectedYoungDiagram_of_tendsto heN heM hratio hkappa hx1_nonneg)
    have hR2 : Tendsto (fun i ↦ (eM i / expM i) * squareRescaledExpectedYoungDiagram
        (eN i) (eM i) (squareCalibZ1 (eN i) (eM i)) (squareCalibZ2 (eN i) (eM i)) x2)
        l (𝓝 (gammaHalfSurvival x2)) := by
      simpa using heM_div.mul
        (tendsto_squareRescaledExpectedYoungDiagram_of_tendsto heN heM hratio hkappa hx2_nonneg)
    have hR1_ev := hR1.eventually (Metric.ball_mem_nhds _ (half_pos hε))
    have hR2_ev := hR2.eventually (Metric.ball_mem_nhds _ (half_pos hε))
    have hexpM_pos : ∀ᶠ i in l, 0 < expM i := by
      have hhalf : ∀ᶠ i in l, (1 / 2 : ℝ) < expM i / eM i :=
        hM_div.eventually (Ioi_mem_nhds (by norm_num))
      exact (hhalf.and heM).mono fun i ⟨_, hM⟩ ↦ by
        have hmul := mul_pos (by linarith : (0 : ℝ) < expM i / eM i) hM
        rwa [div_mul_cancel₀ _ hM.ne'] at hmul
    refine (heN.and (heM.and (hexpM_pos.and
      (hlow_ev.and (hhigh_ev.and (hR1_ev.and hR2_ev)))))).mono
      fun i ⟨hN, hM, hEM, hlow, hhigh, hr1, hr2⟩ ↦ ?_
    have harg1 : 2 * eN i * x1 / eM i ≤ 2 * expN i * x / expM i := by
      have h1 : x1 ≤ (expN i / eN i) * (eM i / expM i) * x := (div_le_iff₀ hx_pos).mp hlow
      have hmul : (2 * eN i / eM i) * x1 ≤
          (2 * eN i / eM i) * ((expN i / eN i) * (eM i / expM i) * x) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      calc
        2 * eN i * x1 / eM i = (2 * eN i / eM i) * x1 := by ring
        _ ≤ (2 * eN i / eM i) * ((expN i / eN i) * (eM i / expM i) * x) := hmul
        _ = 2 * expN i * x / expM i := by field_simp [hN.ne', hM.ne', hEM.ne']
    have harg2 : 2 * expN i * x / expM i ≤ 2 * eN i * x2 / eM i := by
      have h2 : (expN i / eN i) * (eM i / expM i) * x ≤ x2 := (le_div_iff₀ hx_pos).mp hhigh
      have hmul : (2 * eN i / eM i) * ((expN i / eN i) * (eM i / expM i) * x) ≤
          (2 * eN i / eM i) * x2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      calc
        2 * expN i * x / expM i = (2 * eN i / eM i) * ((expN i / eN i) * (eM i / expM i) * x) := by
          field_simp [hN.ne', hM.ne', hEM.ne']
        _ ≤ (2 * eN i / eM i) * x2 := hmul
        _ = 2 * eN i * x2 / eM i := by ring
    have hanti := squareExpectedYoungDiagram_antitone (squareCalibZ1_pos (eN i) (eM i)).le
      (squareCalibZ1_lt_one hN hM) (squareCalibZ2_pos hN hM).le
    have hsqueeze_low :
        (eM i / expM i) * squareRescaledExpectedYoungDiagram
            (eN i) (eM i) (squareCalibZ1 (eN i) (eM i)) (squareCalibZ2 (eN i) (eM i)) x2 ≤
          squareRescaledExpectedYoungDiagram
            (expN i) (expM i) (squareCalibZ1 (eN i) (eM i)) (squareCalibZ2 (eN i) (eM i)) x := by
      rw [squareRescaledExpectedYoungDiagram_def, squareRescaledExpectedYoungDiagram_def]
      calc
        (eM i / expM i) * ((1 / eM i) * squareExpectedYoungDiagram _ _ (2 * eN i * x2 / eM i))
            = (1 / expM i) * squareExpectedYoungDiagram _ _ (2 * eN i * x2 / eM i) := by
          field_simp [hM.ne', hEM.ne']
        _ ≤ (1 / expM i) * squareExpectedYoungDiagram _ _ (2 * expN i * x / expM i) :=
          mul_le_mul_of_nonneg_left (hanti harg2) (by positivity)
    have hsqueeze_high :
        squareRescaledExpectedYoungDiagram
            (expN i) (expM i) (squareCalibZ1 (eN i) (eM i)) (squareCalibZ2 (eN i) (eM i)) x ≤
          (eM i / expM i) * squareRescaledExpectedYoungDiagram
            (eN i) (eM i) (squareCalibZ1 (eN i) (eM i)) (squareCalibZ2 (eN i) (eM i)) x1 := by
      rw [squareRescaledExpectedYoungDiagram_def, squareRescaledExpectedYoungDiagram_def]
      calc
        (1 / expM i) * squareExpectedYoungDiagram _ _ (2 * expN i * x / expM i)
            ≤ (1 / expM i) * squareExpectedYoungDiagram _ _ (2 * eN i * x1 / eM i) :=
          mul_le_mul_of_nonneg_left (hanti harg1) (by positivity)
        _ = (eM i / expM i) *
              ((1 / eM i) * squareExpectedYoungDiagram _ _ (2 * eN i * x1 / eM i)) := by
          field_simp [hM.ne', hEM.ne']
    have hr1' : dist ((eM i / expM i) * squareRescaledExpectedYoungDiagram (eN i) (eM i)
        (squareCalibZ1 (eN i) (eM i)) (squareCalibZ2 (eN i) (eM i)) x1)
        (gammaHalfSurvival x1) < ε / 2 := by simpa using hr1
    have hr2' : dist ((eM i / expM i) * squareRescaledExpectedYoungDiagram (eN i) (eM i)
        (squareCalibZ1 (eN i) (eM i)) (squareCalibZ2 (eN i) (eM i)) x2)
        (gammaHalfSurvival x2) < ε / 2 := by simpa using hr2
    rw [Real.dist_eq] at hr1' hr2'
    have hd1 : |gammaHalfSurvival x1 - gammaHalfSurvival x| < ε / 2 := hg1
    have hd2 : |gammaHalfSurvival x2 - gammaHalfSurvival x| < ε / 2 := hg2
    rw [abs_lt] at hr1' hr2' hd1 hd2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- For fixed `eM > 0`, as `eN → ∞`, the Young diagram rescaled directly by the true discrete
expectations `𝔼_{z_1, z_2}(N)` and `𝔼_{z_1, z_2}(M)` along `(squareCalibZ1 .., squareCalibZ2 ..)`
converges pointwise on `[0, ∞)` to `gammaHalfSurvival x`. -/
theorem tendsto_squareRescaledExpectedYoungDiagram_expected {eM x : ℝ} (heM : 0 < eM)
    (hx : 0 ≤ x) :
    Tendsto (fun eN : ℝ ↦
      squareRescaledExpectedYoungDiagram
        (squareBoltzmannExpectedSize (squareCalibZ1 eN eM) (squareCalibZ2 eN eM))
        (squareBoltzmannExpectedLength (squareCalibZ1 eN eM) (squareCalibZ2 eN eM))
        (squareCalibZ1 eN eM) (squareCalibZ2 eN eM) x)
      atTop (𝓝 (gammaHalfSurvival x)) :=
  tendsto_squareRescaledExpectedYoungDiagram_expected_of_tendsto (eventually_gt_atTop 0)
    (Eventually.of_forall fun _ ↦ heM) (ratio_and_kappa_tendsto_of_const_eM eM).1
    (ratio_and_kappa_tendsto_of_const_eM eM).2 hx

end Papers.arxiv_2601_09508
