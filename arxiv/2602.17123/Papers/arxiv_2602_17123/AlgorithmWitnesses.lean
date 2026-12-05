module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Sun Mao, Lei Liu, Kun Yang, F. Richard Yu, Duist Niyato, and Chau Yuen,
   "Resource Allocation for STAR-RIS-enhanced Metaverse Systems with Augmented Reality",
   arXiv:2602.17123 (v1), https://arxiv.org/abs/2602.17123v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2602_17123.BenchmarksAndWitnesses
public import Papers.arxiv_2602_17123.ConvergenceComplexity
public import Papers.arxiv_2602_17123.Defs
public import Papers.arxiv_2602_17123.FdmaExtension
public import Papers.arxiv_2602_17123.PowerControl
public import Papers.arxiv_2602_17123.ResourceAllocation
public import Papers.arxiv_2602_17123.StarRisBeamforming

/-!
# Iterative Algorithm Trajectory Non-Vacuity Witnesses

Explicit non-vacuity witnesses on the non-degenerate STAR-RIS network `canonicalNetwork` for the
iterative optimization trajectories of Algorithms 1–3.

## Main declarations

- `exists_algorithm1Iterate_witness`: Joint non-vacuity witness for the Algorithm 1 trajectory.
- `exists_algorithm2Iterate_witness`: Joint non-vacuity witness for the Algorithm 2 trajectory.
- `exists_algorithm3Iterate_witness`: Joint non-vacuity witness for the Algorithm 3 trajectory.

## Source correspondence

Corresponds to Algorithms 1, 2, and 3 (Sections III-B, III-E, and IV) of Sun Mao et al.,
*Resource Allocation for STAR-RIS-enhanced Metaverse Systems with Augmented Reality*,
`arXiv:2602.17123v1`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder BigOperators Matrix

namespace Papers.arxiv_2602_17123

private lemma posSemidef_two_offDiag_norm_le {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.PosSemidef)
    {a : ℝ} (h00 : M 0 0 = (a : ℂ)) (h11 : M 1 1 = 1) :
    0 ≤ a ∧ ‖M 0 1‖ ≤ Real.sqrt a := by
  have ha_nn : 0 ≤ a := by
    have hquad := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg ![1, 0])).1
    have hdot : star ![1, 0] ⬝ᵥ M *ᵥ ![1, 0] = (a : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_one, star_zero, mul_one, mul_zero,
        add_zero, h00]
      norm_num
    rw [hdot, Complex.ofReal_re] at hquad
    exact hquad
  refine ⟨ha_nn, ?_⟩
  set z : ℂ := M 0 1
  have h10 : M 1 0 = star z := (hM.isHermitian.apply 1 0).symm
  have hpoly : ∀ t : ℝ, 0 ≤ (a * t ^ 2 - 2 * t) * Complex.normSq z + 1 := by
    intro t
    let x : Fin 2 → ℂ := ![(t : ℂ) * z, -1]
    have hquad := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg x)).1
    have hzz : (starRingEnd ℂ) z * z = (Complex.normSq z : ℂ) := by
      rw [mul_comm]
      exact Complex.mul_conj z
    have hdot : star x ⬝ᵥ M *ᵥ x =
        (((a * t ^ 2 - 2 * t) * Complex.normSq z + 1 : ℝ) : ℂ) := by
      have hz : M 0 1 = z := rfl
      simp only [x, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, h00, h11, h10, hz,
        Complex.star_def, map_mul, map_neg, map_one, Complex.conj_ofReal]
      have hrearr :
          ((t : ℂ) * (starRingEnd ℂ) z) * ((a : ℂ) * ((t : ℂ) * z) + z * (-1)) +
              (-1) * ((starRingEnd ℂ) z * ((t : ℂ) * z) + 1 * (-1)) =
            ((a : ℂ) * (t : ℂ) ^ 2 - 2 * (t : ℂ)) * ((starRingEnd ℂ) z * z) + 1 := by
        ring
      rw [hrearr, hzz]
      push_cast
      ring
    rw [hdot, Complex.ofReal_re] at hquad
    exact hquad
  have hnormSq_le : Complex.normSq z ≤ a := by
    by_cases ha0 : a = 0
    · subst ha0
      by_contra hlt
      push Not at hlt
      have hpos : 0 < Complex.normSq z := hlt
      have h1 := hpoly (Complex.normSq z)⁻¹
      have hmul : (Complex.normSq z)⁻¹ * Complex.normSq z = 1 := inv_mul_cancel₀ hpos.ne'
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
      have h1 := hpoly a⁻¹
      have ha_inv : a * (a⁻¹) ^ 2 = a⁻¹ := by field_simp
      rw [ha_inv] at h1
      have h2 : a⁻¹ * Complex.normSq z ≤ 1 := by linarith
      have h3 := (inv_mul_le_iff₀ ha_pos).mp h2
      rw [mul_one] at h3
      exact h3
  refine Real.le_sqrt_of_sq_le ?_
  simpa [Complex.normSq_eq_norm_sq] using hnormSq_le

private lemma psd_channel_trace_bounds {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.PosSemidef)
    {a : ℝ} (h00 : M 0 0 = (a : ℂ)) (h11 : M 1 1 = 1) (s : ℝ) (hs : s ^ 2 = 1) :
    let hVec : Fin 2 → ℂ := ![2, (s : ℂ)]
    0 ≤ ((M * Matrix.vecMulVec hVec (star hVec)).trace).re ∧
      (a ≤ 1 / 2 →
        ((M * Matrix.vecMulVec hVec (star hVec)).trace).re ≤ 3 + 2 * Real.sqrt 2) := by
  intro hVec
  have htr :
      (M * Matrix.vecMulVec hVec (star hVec)).trace = star hVec ⬝ᵥ M *ᵥ hVec := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hnn : 0 ≤ ((M * Matrix.vecMulVec hVec (star hVec)).trace).re := by
    rw [htr]
    exact (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg hVec)).1
  refine ⟨hnn, fun ha_le ↦ ?_⟩
  obtain ⟨ha_nn, hnorm_le⟩ := posSemidef_two_offDiag_norm_le hM h00 h11
  have h10 : M 1 0 = star (M 0 1) := (hM.isHermitian.apply 1 0).symm
  have hval :
      ((M * Matrix.vecMulVec hVec (star hVec)).trace).re =
        4 * a + 1 + 4 * s * (M 0 1).re := by
    rw [htr]
    have hdot :
        star hVec ⬝ᵥ M *ᵥ hVec =
          ((4 * a + s ^ 2 : ℝ) : ℂ) + ((2 * s : ℝ) : ℂ) * (M 0 1 + star (M 0 1)) := by
      simp only [hVec, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, map_ofNat,
        Complex.conj_ofReal, h00, h11, h10]
      push_cast
      ring
    rw [hdot, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.star_def,
      Complex.conj_re, hs]
    ring
  have habs_s : |s| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one, hs]
  have hprod_le : s * (M 0 1).re ≤ Real.sqrt a := by
    have h1 : s * (M 0 1).re ≤ |s * (M 0 1).re| := le_abs_self _
    have h2 : |s * (M 0 1).re| = |s| * |(M 0 1).re| := abs_mul _ _
    have h3 : |s| * |(M 0 1).re| ≤ 1 * ‖M 0 1‖ :=
      mul_le_mul habs_s (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one
    linarith [h1, h2, h3, hnorm_le]
  have hsqrt_a : Real.sqrt a ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt ha_le
  have hsqrt_two : 2 * Real.sqrt (1 / 2) = Real.sqrt 2 := by
    nth_rw 1 [← Real.sqrt_sq zero_le_two]
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  linarith [hval, hprod_le, hsqrt_a, hsqrt_two]

private lemma canonical_latency_ge_of_rate_le {rate : Fin 2 → ℝ} {r0 t' : ℝ} (hr0 : 0 < r0)
    (hdt : ∀ k : Fin 2, localLatency canonicalNetwork ![1, 1] k +
      edgeLatency canonicalNetwork ![1, 1] k < t')
    (hT : ∀ k : Fin 2, canonicalNetwork.pixelBits * canonicalNetwork.modelSize k ^ 2 /
      (t' - localLatency canonicalNetwork ![1, 1] k -
        edgeLatency canonicalNetwork ![1, 1] k) ≤ rate k)
    (hle : ∃ k : Fin 2, rate k ≤ r0) :
    2 + 1 / r0 ≤ t' := by
  rcases hle with ⟨k, hk_le⟩
  have hdtk : 0 < t' - 2 := by
    have h0 := hdt k
    rw [canonical_localLatency k, canonical_edgeLatency k] at h0
    linarith
  have hTk := hT k
  rw [canonical_localLatency k, canonical_edgeLatency k, canonical_pixelSq k] at hTk
  have hdiv_le : 1 / (t' - 1 - 1) ≤ r0 := hTk.trans hk_le
  have h1 : 1 ≤ r0 * (t' - 1 - 1) := (div_le_iff₀ (by linarith)).mp hdiv_le
  have hinv : 1 / r0 ≤ t' - 2 := by
    rw [div_le_iff₀' hr0]
    linarith
  linarith

private lemma canonical_isOptimalBsStep {rate : Fin 2 → ℝ} {r0 : ℝ}
    (hr : ∀ k : Fin 2, rate k = r0) :
    IsOptimalBsStep canonicalNetwork (localLatency canonicalNetwork ![1, 1])
      (fun k ↦ canonicalNetwork.pixelBits * canonicalNetwork.modelSize k ^ 2 / rate k)
      ![1, 1] (2 + 1 / r0) := by
  rw [isOptimalBsStep_def]
  refine ⟨⟨fun k ↦ by
      dsimp only
      rw [canonical_localLatency k, canonical_edgeLatency k, canonical_pixelSq k, hr k]
      linarith,
    by simp [Fin.sum_univ_two]; norm_num,
    fun k ↦ by fin_cases k <;> norm_num⟩,
    fun fS' t' hfS' ↦ ?_⟩
  rw [isBsSubproblemFeasible_def] at hfS'
  rcases hfS' with ⟨ht', hfS'_sum, hfS'_pos⟩
  have hsum2 : fS' 0 + fS' 1 ≤ 2 := by
    have hs : ∑ k : Fin 2, fS' k ≤ canonicalNetwork.bsMaxFreq := hfS'_sum
    rw [Fin.sum_univ_two, canonicalNetwork_bsMaxFreq] at hs
    exact hs
  have hbranch : ∀ k : Fin 2, fS' k ≤ 1 → 2 + 1 / r0 ≤ t' := by
    intro k hfk
    have hk := ht' k
    have hedge : 1 ≤ edgeLatency canonicalNetwork fS' k := by
      rw [edgeLatency_def]
      have hnumE :
          canonicalNetwork.pixelBits * canonicalNetwork.modelSize k ^ 2 *
            canonicalNetwork.cyclesPerBit k = 1 := by
        simp
      rw [hnumE]
      exact (one_le_div (hfS'_pos k)).mpr hfk
    rw [canonical_localLatency k, canonical_pixelSq k, hr k] at hk
    linarith
  rcases le_or_gt (fS' 0) 1 with hf0 | hf0
  · exact hbranch 0 hf0
  · exact hbranch 1 (by linarith)

private lemma norm_toLp_two (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) :
    ‖WithLp.toLp 2 ![a, b]‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : ‖(WithLp.toLp 2 ![a, b]) 0‖ ^ 2 = Complex.normSq a := by
    change ‖a‖ ^ 2 = Complex.normSq a
    exact (Complex.normSq_eq_norm_sq a).symm
  have h1 : ‖(WithLp.toLp 2 ![a, b]) 1‖ ^ 2 = Complex.normSq b := by
    change ‖b‖ ^ 2 = Complex.normSq b
    exact (Complex.normSq_eq_norm_sq b).symm
  rw [h0, h1, h, Real.sqrt_one]

private noncomputable def witnessCfgEq : StarRisConfig 1 where
  ampReflect := ![1 / 2]
  ampTransmit := ![1 / 2]
  phaseReflect := ![Real.pi]
  phaseTransmit := ![0]
  phaseReflect_nonneg := fun n ↦ by
    obtain rfl : n = 0 := Subsingleton.elim n 0
    exact Real.pi_nonneg
  phaseReflect_le_two_pi := fun n ↦ by
    obtain rfl : n = 0 := Subsingleton.elim n 0
    simp only [Matrix.cons_val_zero]
    linarith [Real.pi_nonneg]
  phaseTransmit_nonneg := fun n ↦ by obtain rfl : n = 0 := Subsingleton.elim n 0; exact le_rfl
  phaseTransmit_le_two_pi := fun n ↦ by
    obtain rfl : n = 0 := Subsingleton.elim n 0
    exact mul_nonneg zero_le_two Real.pi_nonneg
  amp_sum_eq_one := fun n ↦ by obtain rfl : n = 0 := Subsingleton.elim n 0; exact add_halves 1
  ampReflect_nonneg := fun n ↦ by obtain rfl : n = 0 := Subsingleton.elim n 0; norm_num
  ampTransmit_nonneg := fun n ↦ by obtain rfl : n = 0 := Subsingleton.elim n 0; norm_num

private noncomputable def witnessG0 : ℝ := 3 + 2 * Real.sqrt 2

private noncomputable def witnessYEq : Fin 2 → ℝ :=
  ![1 / (6 + 2 * Real.sqrt 2), 1 / (6 + 2 * Real.sqrt 2)]

private noncomputable def witnessREq : ℝ :=
  Real.logb 2 ((2 * witnessG0 + 3) / (witnessG0 + 3))

private noncomputable def witnessVt0 : Matrix (Fin 2) (Fin 2) ℂ :=
  liftedBeamMatrix witnessCfgEq .transmit

private noncomputable def witnessVr0 : Matrix (Fin 2) (Fin 2) ℂ :=
  liftedBeamMatrix witnessCfgEq .reflect

private noncomputable def witnessUT0 : Fin 2 → ℂ :=
  ![((Real.sqrt (1 / 3) : ℝ) : ℂ), ((Real.sqrt (2 / 3) : ℝ) : ℂ)]

private noncomputable def witnessUR0 : Fin 2 → ℂ :=
  ![-((Real.sqrt (1 / 3) : ℝ) : ℂ), ((Real.sqrt (2 / 3) : ℝ) : ℂ)]

private lemma witnessCfgEq_gain (k : Fin 2) :
    effectiveGain canonicalNetwork witnessCfgEq k = witnessG0 := by
  rw [effectiveGain_def, effectiveChannel_eq_sum, Fin.sum_univ_one]
  have hsqrt_two : 2 * Real.sqrt (1 / 2) = Real.sqrt 2 := by
    nth_rw 1 [← Real.sqrt_sq zero_le_two]
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have h2sq : (2 : ℂ) * (Real.sqrt (1 / 2) : ℂ) = (Real.sqrt 2 : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, hsqrt_two]
  rcases k with ⟨_ | n, hk⟩
  · have hk0 : (⟨0, hk⟩ : Fin 2) = 0 := rfl
    rw [hk0]
    have hsp : canonicalNetwork.space 0 = .reflect := rfl
    have ha : witnessCfgEq.ampReflect 0 = 1 / 2 := rfl
    have hp : witnessCfgEq.phaseReflect 0 = Real.pi := rfl
    have hd : canonicalNetwork.directChannel 0 = -1 := rfl
    have hr : canonicalNetwork.bsRisChannel 0 = 2 := rfl
    have hi : canonicalNetwork.risUserChannel 0 0 = 1 := rfl
    rw [hsp, StarRisConfig.coeffVec_apply, StarRisConfig.amp_reflect, StarRisConfig.phase_reflect,
      ha, hp, hd, hr, hi]
    have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm]
      exact Complex.exp_pi_mul_I
    rw [hexp]
    simp only [star_ofNat, mul_one]
    have hre :
        ((-1 : ℂ) + (2 : ℂ) * ((Real.sqrt (1 / 2) : ℂ) * (-1 : ℂ))) =
          ((-(1 + Real.sqrt 2) : ℝ) : ℂ) := by
      rw [← mul_assoc, h2sq]
      push_cast
      ring
    rw [hre, Complex.norm_real, Real.norm_of_nonpos (neg_nonpos.mpr (by positivity))]
    dsimp only [witnessG0]
    nlinarith [Real.sq_sqrt zero_le_two]
  · obtain rfl : n = 0 := by omega
    have hk1 : (⟨1, hk⟩ : Fin 2) = 1 := rfl
    rw [hk1]
    have hsp : canonicalNetwork.space 1 = .transmit := rfl
    have ha : witnessCfgEq.ampTransmit 0 = 1 / 2 := rfl
    have hp : witnessCfgEq.phaseTransmit 0 = 0 := rfl
    have hd : canonicalNetwork.directChannel 1 = 1 := rfl
    have hr : canonicalNetwork.bsRisChannel 0 = 2 := rfl
    have hi : canonicalNetwork.risUserChannel 1 0 = 1 := rfl
    rw [hsp, StarRisConfig.coeffVec_apply, StarRisConfig.amp_transmit,
      StarRisConfig.phase_transmit, ha, hp, hd, hr, hi]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, star_ofNat]
    have hre :
        ((1 : ℂ) + (2 : ℂ) * (Real.sqrt (1 / 2) : ℂ)) =
          ((1 + Real.sqrt 2 : ℝ) : ℂ) := by
      rw [h2sq]
      push_cast
      ring
    rw [hre, Complex.norm_of_nonneg (by positivity)]
    dsimp only [witnessG0]
    nlinarith [Real.sq_sqrt zero_le_two]

private lemma witnessREq_gt_half : (1 : ℝ) / 2 < witnessREq := by
  have hG0_pos : 0 < witnessG0 := by dsimp only [witnessG0]; positivity
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hG5 : 5 < witnessG0 := by dsimp only [witnessG0]; linarith
  have hratio : (3 : ℝ) / 2 < (2 * witnessG0 + 3) / (witnessG0 + 3) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have h2pow : ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have hlt : (2 : ℝ) ^ ((1 : ℝ) / 2) < (2 * witnessG0 + 3) / (witnessG0 + 3) := by
    have hbase : (2 : ℝ) ^ ((1 : ℝ) / 2) < 3 / 2 := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [h2pow]
      norm_num
    linarith
  have hlog := Real.logb_lt_logb one_lt_two (by positivity) hlt
  rwa [Real.logb_rpow zero_lt_two (by norm_num)] at hlog

private lemma witnessCfgEq_rateLifted (k : Fin 2) :
    sdmaRateLifted canonicalNetwork ![1, 1] witnessVt0 witnessVr0 witnessYEq k = witnessREq := by
  have hG0_pos : 0 < witnessG0 := by dsimp only [witnessG0]; positivity
  rw [show witnessVt0 = liftedBeamMatrix witnessCfgEq .transmit from rfl,
    show witnessVr0 = liftedBeamMatrix witnessCfgEq .reflect from rfl,
    sdmaRateLifted_eq_sdmaRateSurrogate, sdmaRateSurrogate_def,
    sdmaSignalPlusInterference_def, sdmaInterference_def]
  have hB : canonicalNetwork.bandwidth = 1 := rfl
  have hBN : canonicalNetwork.bandwidth * canonicalNetwork.noisePsd = 3 := by simp
  have hsum2 :
      (∑ j : Fin 2, (![1, 1] : Fin 2 → ℝ) j * effectiveGain canonicalNetwork witnessCfgEq j) =
        2 * witnessG0 := by
    rw [Fin.sum_univ_two, witnessCfgEq_gain 0, witnessCfgEq_gain 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hyk : witnessYEq k = 1 / (witnessG0 + 3) := by
    have h6 : 6 + 2 * Real.sqrt 2 = witnessG0 + 3 := by dsimp only [witnessG0]; ring
    fin_cases k
    · simp only [witnessYEq, h6]
      rfl
    · simp only [witnessYEq, h6]
      rfl
  have hint_k :
      (∑ j ∈ Finset.univ.erase k,
          (![1, 1] : Fin 2 → ℝ) j * effectiveGain canonicalNetwork witnessCfgEq j) +
        canonicalNetwork.bandwidth * canonicalNetwork.noisePsd = witnessG0 + 3 := by
    rcases k with ⟨_ | n, hk⟩
    · have hk0 : (⟨0, hk⟩ : Fin 2) = 0 := rfl
      have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [hk0, herase, Finset.sum_singleton, hBN, witnessCfgEq_gain 1]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    · obtain rfl : n = 0 := by omega
      have hk1 : (⟨1, hk⟩ : Fin 2) = 1 := rfl
      have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [hk1, herase, Finset.sum_singleton, hBN, witnessCfgEq_gain 0]
      simp only [Matrix.cons_val_zero]
      ring
  rw [hsum2, hint_k, hBN, hB, hyk]
  have hmul1 : (1 / (witnessG0 + 3)) * (witnessG0 + 3) = 1 := one_div_mul_cancel (by linarith)
  have hlog_eq :
      Real.log (2 * witnessG0 + 3) - (1 / (witnessG0 + 3)) * (witnessG0 + 3) +
          Real.log (1 / (witnessG0 + 3)) + 1 =
        Real.log ((2 * witnessG0 + 3) / (witnessG0 + 3)) := by
    rw [hmul1]
    have hsub :
        Real.log (2 * witnessG0 + 3) - 1 + Real.log (1 / (witnessG0 + 3)) + 1 =
          Real.log (2 * witnessG0 + 3) + Real.log (1 / (witnessG0 + 3)) := by
      ring
    rw [hsub, ← Real.log_mul (by positivity) (by positivity), ← div_eq_mul_one_div]
  rw [hlog_eq, one_div_mul_eq_div]
  rfl

private lemma witnessCfgEq_sdp_feasible :
    IsSdpRelaxationFeasible canonicalNetwork ![1, 1] ![1, 1] ![1, 1] witnessYEq
      witnessVt0 witnessVr0 ![1 / 2] ![1 / 2] (2 + 1 / witnessREq) := by
  have hrEq_gt : (1 : ℝ) / 2 < witnessREq := witnessREq_gt_half
  have hrEq_pos : 0 < witnessREq := by linarith
  have hVt0_00 : witnessVt0 0 0 = ((1 / 2 : ℝ) : ℂ) := by
    rw [show witnessVt0 = liftedBeamMatrix witnessCfgEq .transmit from rfl]
    have h0 : (0 : Fin 2) = Fin.castSucc 0 := rfl
    rw [h0, liftedBeamMatrix_diag_castSucc]
    rfl
  have hVr0_00 : witnessVr0 0 0 = ((1 / 2 : ℝ) : ℂ) := by
    rw [show witnessVr0 = liftedBeamMatrix witnessCfgEq .reflect from rfl]
    have h0 : (0 : Fin 2) = Fin.castSucc 0 := rfl
    rw [h0, liftedBeamMatrix_diag_castSucc]
    rfl
  rw [isSdpRelaxationFeasible_def]
  refine ⟨fun k ↦ by rw [witnessCfgEq_rateLifted k]; exact hrEq_pos,
    fun k ↦ by
      rw [canonical_localLatency k, canonical_edgeLatency k]
      have hinv : 0 < 1 / witnessREq := one_div_pos.mpr hrEq_pos
      linarith,
    fun k ↦ by
      rw [canonical_localLatency k, canonical_edgeLatency k, canonical_pixelSq k,
        witnessCfgEq_rateLifted k]
      have hsub : 2 + 1 / witnessREq - 1 - 1 = 1 / witnessREq := by ring
      rw [hsub, one_div_one_div],
    fun k ↦ by
      rw [canonical_localEnergy k, canonicalNetwork_userMaxEnergy k]
      norm_num,
    fun k ↦ by
      rw [canonical_localEnergy k, canonical_pixelPowerSq k, canonicalNetwork_userMaxEnergy k,
        witnessCfgEq_rateLifted k]
      have hinv : 1 / witnessREq ≤ 2 := (div_le_iff₀ hrEq_pos).mpr (by linarith)
      linarith,
    fun n ↦ by
      obtain rfl : n = 0 := Subsingleton.elim n 0
      exact ⟨hVt0_00, hVr0_00⟩,
    liftedBeamMatrix_diag_last witnessCfgEq .transmit,
    liftedBeamMatrix_diag_last witnessCfgEq .reflect,
    liftedBeamMatrix_posSemidef witnessCfgEq .transmit,
    liftedBeamMatrix_posSemidef witnessCfgEq .reflect,
    fun n ↦ by obtain rfl : n = 0 := Subsingleton.elim n 0; norm_num,
    fun n ↦ by obtain rfl : n = 0 := Subsingleton.elim n 0; exact ⟨by norm_num, by norm_num⟩⟩

private lemma witnessCfgEq_mulVec :
    witnessVt0 *ᵥ witnessUT0 = ((3 / 2 : ℝ) : ℂ) • witnessUT0 ∧
      witnessVr0 *ᵥ witnessUR0 = ((3 / 2 : ℝ) : ℂ) • witnessUR0 := by
  have hsqrt_prod : Real.sqrt (1 / 2) * Real.sqrt (2 / 3) = Real.sqrt (1 / 3) := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have hsqrt_prod1 : Real.sqrt (1 / 2) * Real.sqrt (1 / 3) = (1 / 2) * Real.sqrt (2 / 3) := by
    have h1 : Real.sqrt (1 / 2) * Real.sqrt (1 / 3) = Real.sqrt (1 / 6) := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    have h2 : (1 / 2 : ℝ) * Real.sqrt (2 / 3) = Real.sqrt (1 / 6) := by
      nth_rw 1 [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    exact h1.trans h2.symm
  have hhalf_sq :
      (Real.sqrt (1 / 2) : ℂ) * (Real.sqrt (1 / 2) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast
    rfl
  have hprod_c :
      (Real.sqrt (1 / 2) : ℂ) * (Real.sqrt (2 / 3) : ℂ) = (Real.sqrt (1 / 3) : ℂ) := by
    rw [← Complex.ofReal_mul, hsqrt_prod]
  have hprod1_c :
      (Real.sqrt (1 / 2) : ℂ) * (Real.sqrt (1 / 3) : ℂ) =
        (1 / 2 : ℂ) * (Real.sqrt (2 / 3) : ℂ) := by
    rw [← Complex.ofReal_mul, hsqrt_prod1]
    push_cast
    rfl
  refine ⟨?_, ?_⟩
  · have hvT : risSteeringVec 1 (witnessCfgEq.amp .transmit) (witnessCfgEq.phase .transmit) =
        ![((Real.sqrt (1 / 2) : ℝ) : ℂ), 1] := by
      ext i
      fin_cases i
      · change risSteeringVec 1 (witnessCfgEq.amp .transmit) (witnessCfgEq.phase .transmit)
          (Fin.castSucc 0) = _
        rw [risSteeringVec_castSucc, StarRisConfig.amp_transmit, StarRisConfig.phase_transmit]
        have ha : witnessCfgEq.ampTransmit 0 = 1 / 2 := rfl
        have hp : witnessCfgEq.phaseTransmit 0 = 0 := rfl
        rw [ha, hp]
        simp
      · change risSteeringVec 1 (witnessCfgEq.amp .transmit) (witnessCfgEq.phase .transmit)
          (Fin.last 1) = _
        rw [risSteeringVec_last]
        rfl
    rw [show witnessVt0 = liftedBeamMatrix witnessCfgEq .transmit from rfl,
      liftedBeamMatrix_def, hvT]
    ext i
    rcases i with ⟨_ | n, hi⟩
    · have hi0 : (⟨0, hi⟩ : Fin 2) = 0 := rfl
      rw [hi0]
      simp only [witnessUT0, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, map_one,
        Complex.conj_ofReal, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring_nf
      rw [sq, hhalf_sq, hprod_c]
      ring
    · obtain rfl : n = 0 := by omega
      have hi1 : (⟨1, hi⟩ : Fin 2) = 1 := rfl
      rw [hi1]
      simp only [witnessUT0, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, map_one,
        Complex.conj_ofReal, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring_nf
      rw [hprod1_c]
      ring
  · have hvR : risSteeringVec 1 (witnessCfgEq.amp .reflect) (witnessCfgEq.phase .reflect) =
        ![-((Real.sqrt (1 / 2) : ℝ) : ℂ), 1] := by
      ext i
      fin_cases i
      · change risSteeringVec 1 (witnessCfgEq.amp .reflect) (witnessCfgEq.phase .reflect)
          (Fin.castSucc 0) = _
        rw [risSteeringVec_castSucc, StarRisConfig.amp_reflect, StarRisConfig.phase_reflect]
        have ha : witnessCfgEq.ampReflect 0 = 1 / 2 := rfl
        have hp : witnessCfgEq.phaseReflect 0 = Real.pi := rfl
        rw [ha, hp]
        have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
          rw [mul_comm]
          exact Complex.exp_pi_mul_I
        rw [hexp]
        simp
      · change risSteeringVec 1 (witnessCfgEq.amp .reflect) (witnessCfgEq.phase .reflect)
          (Fin.last 1) = _
        rw [risSteeringVec_last]
        rfl
    rw [show witnessVr0 = liftedBeamMatrix witnessCfgEq .reflect from rfl,
      liftedBeamMatrix_def, hvR]
    ext i
    rcases i with ⟨_ | n, hi⟩
    · have hi0 : (⟨0, hi⟩ : Fin 2) = 0 := rfl
      rw [hi0]
      simp only [witnessUR0, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, map_neg,
        map_one, Complex.conj_ofReal, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring_nf
      rw [sq, hhalf_sq, hprod_c]
      ring
    · obtain rfl : n = 0 := by omega
      have hi1 : (⟨1, hi⟩ : Fin 2) = 1 := rfl
      rw [hi1]
      simp only [witnessUR0, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, map_neg,
        map_one, Complex.conj_ofReal, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring_nf
      rw [hprod1_c]
      ring

private lemma witnessCfgEq_eigen_data :
    ‖WithLp.toLp 2 witnessUT0‖ = 1 ∧ ‖WithLp.toLp 2 witnessUR0‖ = 1 ∧
      star witnessUT0 ⬝ᵥ witnessUT0 = 1 ∧ star witnessUR0 ⬝ᵥ witnessUR0 = 1 ∧
      (witnessVt0.trace).re = 3 / 2 ∧ (witnessVr0.trace).re = 3 / 2 ∧
      maxEigenvalue witnessVt0 (liftedBeamMatrix_posSemidef witnessCfgEq .transmit).isHermitian =
        3 / 2 ∧
      maxEigenvalue witnessVr0 (liftedBeamMatrix_posSemidef witnessCfgEq .reflect).isHermitian =
        3 / 2 := by
  have hu_normSq :
      Complex.normSq ((Real.sqrt (1 / 3) : ℝ) : ℂ) +
        Complex.normSq ((Real.sqrt (2 / 3) : ℝ) : ℂ) = 1 := by
    rw [Complex.normSq_ofReal, Complex.normSq_ofReal,
      Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt (by norm_num)]
    norm_num
  have huT0_norm : ‖WithLp.toLp 2 witnessUT0‖ = 1 := norm_toLp_two _ _ hu_normSq
  have huR0_norm : ‖WithLp.toLp 2 witnessUR0‖ = 1 := by
    refine norm_toLp_two _ _ ?_
    rw [Complex.normSq_neg]
    exact hu_normSq
  have huT0_dot : star witnessUT0 ⬝ᵥ witnessUT0 = 1 := by
    simp only [witnessUT0, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num),
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  have huR0_dot : star witnessUR0 ⬝ᵥ witnessUR0 = 1 := by
    simp only [witnessUR0, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.star_def, map_neg, Complex.conj_ofReal]
    rw [neg_mul_neg, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hVt0_00 : witnessVt0 0 0 = ((1 / 2 : ℝ) : ℂ) := by
    rw [show witnessVt0 = liftedBeamMatrix witnessCfgEq .transmit from rfl]
    have h0 : (0 : Fin 2) = Fin.castSucc 0 := rfl
    rw [h0, liftedBeamMatrix_diag_castSucc]
    rfl
  have hVr0_00 : witnessVr0 0 0 = ((1 / 2 : ℝ) : ℂ) := by
    rw [show witnessVr0 = liftedBeamMatrix witnessCfgEq .reflect from rfl]
    have h0 : (0 : Fin 2) = Fin.castSucc 0 := rfl
    rw [h0, liftedBeamMatrix_diag_castSucc]
    rfl
  have hVt0_tr : (witnessVt0.trace).re = 3 / 2 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have h1 : witnessVt0 1 1 = 1 := liftedBeamMatrix_diag_last witnessCfgEq .transmit
    rw [hVt0_00, h1, Complex.add_re, Complex.ofReal_re, Complex.one_re]
    norm_num
  have hVr0_tr : (witnessVr0.trace).re = 3 / 2 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have h1 : witnessVr0 1 1 = 1 := liftedBeamMatrix_diag_last witnessCfgEq .reflect
    rw [hVr0_00, h1, Complex.add_re, Complex.ofReal_re, Complex.one_re]
    norm_num
  have hVt0_eig :
      maxEigenvalue witnessVt0 (liftedBeamMatrix_posSemidef witnessCfgEq .transmit).isHermitian =
        3 / 2 := by
    have hH := (liftedBeamMatrix_posSemidef witnessCfgEq .transmit).isHermitian
    have hlb : 3 / 2 ≤ maxEigenvalue witnessVt0 hH := by
      have hray := rayleigh_le_maxEigenvalue witnessVt0 hH huT0_norm
      have hdot : (star witnessUT0 ⬝ᵥ witnessVt0 *ᵥ witnessUT0).re = 3 / 2 := by
        rw [witnessCfgEq_mulVec.1, dotProduct_smul, huT0_dot, smul_eq_mul, mul_one,
          Complex.ofReal_re]
      linarith
    have hub : maxEigenvalue witnessVt0 hH ≤ 3 / 2 := by
      rw [← hVt0_tr]
      exact maxEigenvalue_le_trace_re witnessVt0
        (liftedBeamMatrix_posSemidef witnessCfgEq .transmit)
    exact le_antisymm hub hlb
  have hVr0_eig :
      maxEigenvalue witnessVr0 (liftedBeamMatrix_posSemidef witnessCfgEq .reflect).isHermitian =
        3 / 2 := by
    have hH := (liftedBeamMatrix_posSemidef witnessCfgEq .reflect).isHermitian
    have hlb : 3 / 2 ≤ maxEigenvalue witnessVr0 hH := by
      have hray := rayleigh_le_maxEigenvalue witnessVr0 hH huR0_norm
      have hdot : (star witnessUR0 ⬝ᵥ witnessVr0 *ᵥ witnessUR0).re = 3 / 2 := by
        rw [witnessCfgEq_mulVec.2, dotProduct_smul, huR0_dot, smul_eq_mul, mul_one,
          Complex.ofReal_re]
      linarith
    have hub : maxEigenvalue witnessVr0 hH ≤ 3 / 2 := by
      rw [← hVr0_tr]
      exact maxEigenvalue_le_trace_re witnessVr0 (liftedBeamMatrix_posSemidef witnessCfgEq .reflect)
    exact le_antisymm hub hlb
  exact ⟨huT0_norm, huR0_norm, huT0_dot, huR0_dot, hVt0_tr, hVr0_tr, hVt0_eig, hVr0_eig⟩

private lemma witnessCfgEq_log_single_le {x y : ℝ}
    (hx_nn : 0 ≤ x) (hx_le : x ≤ witnessG0) (hy_ge : witnessG0 ≤ y) :
    Real.log (x + y + 3) - (1 / (witnessG0 + 3)) * (y + 3) ≤
      Real.log (2 * witnessG0 + 3) - (1 / (witnessG0 + 3)) * (witnessG0 + 3) := by
  have hG0_pos : 0 < witnessG0 := by dsimp only [witnessG0]; positivity
  have hlog1 : Real.log (x + y + 3) ≤ Real.log (witnessG0 + y + 3) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog2 :
      Real.log (witnessG0 + y + 3) - Real.log (2 * witnessG0 + 3) ≤
        (y - witnessG0) / (2 * witnessG0 + 3) := by
    have hpos : 0 < (witnessG0 + y + 3) / (2 * witnessG0 + 3) :=
      div_pos (by linarith) (by positivity)
    have h1 := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (by linarith) (by positivity)] at h1
    have hdiv :
        (witnessG0 + y + 3) / (2 * witnessG0 + 3) - 1 = (y - witnessG0) / (2 * witnessG0 + 3) := by
      field_simp
      ring
    linarith
  have hlin : (y - witnessG0) / (2 * witnessG0 + 3) ≤ (y - witnessG0) / (witnessG0 + 3) := by
    rw [div_le_div_iff₀ (show (0 : ℝ) < 2 * witnessG0 + 3 by positivity)
      (show (0 : ℝ) < witnessG0 + 3 by positivity)]
    have hdiff :
        (y - witnessG0) * (witnessG0 + 3) - (y - witnessG0) * (2 * witnessG0 + 3) =
          -((y - witnessG0) * witnessG0) := by
      ring
    have hprod : 0 ≤ (y - witnessG0) * witnessG0 := mul_nonneg (by linarith) hG0_pos.le
    linarith
  have hdiff :
      (1 / (witnessG0 + 3)) * (y + 3) - (1 / (witnessG0 + 3)) * (witnessG0 + 3) =
        (y - witnessG0) / (witnessG0 + 3) := by
    ring
  linarith

private lemma witnessCfgEq_log_sum_le {g0' g1' : ℝ}
    (hg0_nn : 0 ≤ g0') (hg1_nn : 0 ≤ g1')
    (hg0_le : g0' ≤ witnessG0) (hg1_le : g1' ≤ witnessG0) :
    (Real.log (g0' + g1' + 3) - (1 / (witnessG0 + 3)) * (g1' + 3) +
        Real.log (1 / (witnessG0 + 3)) + 1) +
      (Real.log (g0' + g1' + 3) - (1 / (witnessG0 + 3)) * (g0' + 3) +
        Real.log (1 / (witnessG0 + 3)) + 1) ≤
      2 * (Real.log (2 * witnessG0 + 3) - (1 / (witnessG0 + 3)) * (witnessG0 + 3) +
        Real.log (1 / (witnessG0 + 3)) + 1) := by
  have hG0_pos : 0 < witnessG0 := by dsimp only [witnessG0]; positivity
  set S : ℝ := g0' + g1'
  have hS_nn : 0 ≤ S := add_nonneg hg0_nn hg1_nn
  have hS_le : S ≤ 2 * witnessG0 := by linarith
  have hlog_sub :
      Real.log (S + 3) - Real.log (2 * witnessG0 + 3) ≤
        (S - 2 * witnessG0) / (2 * witnessG0 + 3) := by
    have hpos : 0 < (S + 3) / (2 * witnessG0 + 3) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (by positivity) (by positivity)] at h1
    have hdiv :
        (S + 3) / (2 * witnessG0 + 3) - 1 = (S - 2 * witnessG0) / (2 * witnessG0 + 3) := by
      field_simp
      ring
    linarith
  have hlin_le :
      2 * ((S - 2 * witnessG0) / (2 * witnessG0 + 3)) ≤
        (S - 2 * witnessG0) / (witnessG0 + 3) := by
    rw [mul_div_assoc', div_le_div_iff₀ (show (0 : ℝ) < 2 * witnessG0 + 3 by positivity)
      (show (0 : ℝ) < witnessG0 + 3 by positivity)]
    have hdiff :
        2 * (S - 2 * witnessG0) * (witnessG0 + 3) - (S - 2 * witnessG0) * (2 * witnessG0 + 3) =
          3 * (S - 2 * witnessG0) := by
      ring
    linarith
  have hdiff :
      (Real.log (S + 3) - 1 / (witnessG0 + 3) * (g1' + 3) +
          Real.log (1 / (witnessG0 + 3)) + 1 +
        (Real.log (S + 3) - 1 / (witnessG0 + 3) * (g0' + 3) +
          Real.log (1 / (witnessG0 + 3)) + 1)) -
      2 * (Real.log (2 * witnessG0 + 3) - 1 / (witnessG0 + 3) * (witnessG0 + 3) +
        Real.log (1 / (witnessG0 + 3)) + 1) =
      2 * (Real.log (S + 3) - Real.log (2 * witnessG0 + 3)) -
        (S - 2 * witnessG0) / (witnessG0 + 3) := by
    dsimp only [S]
    ring
  linarith

private lemma witnessCfgEq_rate_bound {Vt' Vr' : Matrix (Fin 2) (Fin 2) ℂ}
    {γt' γr' : Fin 1 → ℝ} (hVt1' : Vt' 1 1 = 1) (hVr1' : Vr' 1 1 = 1)
    (hVt'_psd : Vt'.PosSemidef) (hVr'_psd : Vr'.PosSemidef)
    (hdiag' : ∀ n : Fin 1, Vt' (Fin.castSucc n) (Fin.castSucc n) = (γt' n : ℂ) ∧
      Vr' (Fin.castSucc n) (Fin.castSucc n) = (γr' n : ℂ))
    (hsum' : ∀ n : Fin 1, γt' n + γr' n = 1) :
    sdmaRateLifted canonicalNetwork ![1, 1] Vt' Vr' witnessYEq 0 ≤ witnessREq ∨
      sdmaRateLifted canonicalNetwork ![1, 1] Vt' Vr' witnessYEq 1 ≤ witnessREq := by
  have hG0_pos : 0 < witnessG0 := by dsimp only [witnessG0]; positivity
  let g0' : ℝ :=
    ((selectModeMatrix (canonicalNetwork.space 0) Vr' Vt' *
      liftedChannelMatrix canonicalNetwork 0).trace).re
  let g1' : ℝ :=
    ((selectModeMatrix (canonicalNetwork.space 1) Vr' Vt' *
      liftedChannelMatrix canonicalNetwork 1).trace).re
  have hv0 : cascadedChannelVec canonicalNetwork 0 = ![2, ((-1 : ℝ) : ℂ)] := by
    ext i
    fin_cases i
    · change cascadedChannelVec canonicalNetwork 0 (Fin.castSucc 0) = _
      rw [cascadedChannelVec_castSucc]
      simp
    · change cascadedChannelVec canonicalNetwork 0 (Fin.last 1) = _
      rw [cascadedChannelVec_last]
      simp
  have hv1 : cascadedChannelVec canonicalNetwork 1 = ![2, ((1 : ℝ) : ℂ)] := by
    ext i
    fin_cases i
    · change cascadedChannelVec canonicalNetwork 1 (Fin.castSucc 0) = _
      rw [cascadedChannelVec_castSucc]
      simp
    · change cascadedChannelVec canonicalNetwork 1 (Fin.last 1) = _
      rw [cascadedChannelVec_last]
      simp
  have hg0_bnds := psd_channel_trace_bounds hVr'_psd (hdiag' 0).2 hVr1' (-1) (by norm_num)
  have hg1_bnds := psd_channel_trace_bounds hVt'_psd (hdiag' 0).1 hVt1' 1 (by norm_num)
  have hg0_eq : g0' =
      ((Vr' * Matrix.vecMulVec ![2, ((-1 : ℝ) : ℂ)] (star ![2, ((-1 : ℝ) : ℂ)])).trace).re := by
    dsimp only [g0']
    have hsp : canonicalNetwork.space 0 = .reflect := rfl
    rw [hsp, selectModeMatrix_reflect, liftedChannelMatrix_def, hv0]
  have hg1_eq : g1' =
      ((Vt' * Matrix.vecMulVec ![2, ((1 : ℝ) : ℂ)] (star ![2, ((1 : ℝ) : ℂ)])).trace).re := by
    dsimp only [g1']
    have hsp : canonicalNetwork.space 1 = .transmit := rfl
    rw [hsp, selectModeMatrix_transmit, liftedChannelMatrix_def, hv1]
  have hg0_nn : 0 ≤ g0' := hg0_eq ▸ hg0_bnds.1
  have hg1_nn : 0 ≤ g1' := hg1_eq ▸ hg1_bnds.1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hr0_form :
      sdmaRateLifted canonicalNetwork ![1, 1] Vt' Vr' witnessYEq 0 =
        (1 / Real.log 2) * (Real.log (g0' + g1' + 3) -
          (1 / (witnessG0 + 3)) * (g1' + 3) + Real.log (1 / (witnessG0 + 3)) + 1) := by
    rw [sdmaRateLifted_def]
    have hB : canonicalNetwork.bandwidth = 1 := rfl
    have hBN : canonicalNetwork.bandwidth * canonicalNetwork.noisePsd = 3 := by simp
    have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have hy0 : witnessYEq 0 = 1 / (witnessG0 + 3) := by
      have h6 : 6 + 2 * Real.sqrt 2 = witnessG0 + 3 := by dsimp only [witnessG0]; ring
      simp only [witnessYEq, Matrix.cons_val_zero, h6]
    rw [hBN, hB, Fin.sum_univ_two, herase, Finset.sum_singleton, hy0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rfl
  have hr1_form :
      sdmaRateLifted canonicalNetwork ![1, 1] Vt' Vr' witnessYEq 1 =
        (1 / Real.log 2) * (Real.log (g0' + g1' + 3) -
          (1 / (witnessG0 + 3)) * (g0' + 3) + Real.log (1 / (witnessG0 + 3)) + 1) := by
    rw [sdmaRateLifted_def]
    have hB : canonicalNetwork.bandwidth = 1 := rfl
    have hBN : canonicalNetwork.bandwidth * canonicalNetwork.noisePsd = 3 := by simp
    have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    have hy1 : witnessYEq 1 = 1 / (witnessG0 + 3) := by
      have h6 : 6 + 2 * Real.sqrt 2 = witnessG0 + 3 := by dsimp only [witnessG0]; ring
      simp only [witnessYEq, Matrix.cons_val_one, Matrix.cons_val_zero, h6]
    rw [hBN, hB, Fin.sum_univ_two, herase, Finset.sum_singleton, hy1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rfl
  have hrEq_form :
      witnessREq = (1 / Real.log 2) * (Real.log (2 * witnessG0 + 3) -
        (1 / (witnessG0 + 3)) * (witnessG0 + 3) + Real.log (1 / (witnessG0 + 3)) + 1) := by
    have hmul1 : (1 / (witnessG0 + 3)) * (witnessG0 + 3) = 1 := one_div_mul_cancel (by linarith)
    have hlog_eq :
        Real.log (2 * witnessG0 + 3) - (1 / (witnessG0 + 3)) * (witnessG0 + 3) +
            Real.log (1 / (witnessG0 + 3)) + 1 =
          Real.log ((2 * witnessG0 + 3) / (witnessG0 + 3)) := by
      rw [hmul1]
      have hsub :
          Real.log (2 * witnessG0 + 3) - 1 + Real.log (1 / (witnessG0 + 3)) + 1 =
            Real.log (2 * witnessG0 + 3) + Real.log (1 / (witnessG0 + 3)) := by
        ring
      rw [hsub, ← Real.log_mul (by positivity) (by positivity), ← div_eq_mul_one_div]
    rw [hlog_eq, one_div_mul_eq_div]
    rfl
  have hboth_le : g0' ≤ witnessG0 → g1' ≤ witnessG0 →
      sdmaRateLifted canonicalNetwork ![1, 1] Vt' Vr' witnessYEq 0 ≤ witnessREq ∨
        sdmaRateLifted canonicalNetwork ![1, 1] Vt' Vr' witnessYEq 1 ≤ witnessREq := by
    intro hg0_le hg1_le
    have hsum_le :
        sdmaRateLifted canonicalNetwork ![1, 1] Vt' Vr' witnessYEq 0 +
          sdmaRateLifted canonicalNetwork ![1, 1] Vt' Vr' witnessYEq 1 ≤ 2 * witnessREq := by
      have hrEq2 :
          2 * witnessREq = (1 / Real.log 2) * (2 * (Real.log (2 * witnessG0 + 3) -
            (1 / (witnessG0 + 3)) * (witnessG0 + 3) + Real.log (1 / (witnessG0 + 3)) + 1)) := by
        rw [hrEq_form]
        ring
      rw [hr0_form, hr1_form, hrEq2, ← mul_add]
      exact mul_le_mul_of_nonneg_left
        (witnessCfgEq_log_sum_le hg0_nn hg1_nn hg0_le hg1_le) (by positivity)
    by_contra hnot
    push Not at hnot
    linarith [hnot.1, hnot.2]
  have hhalf : γr' 0 ≤ 1 / 2 ∨ γt' 0 ≤ 1 / 2 := by
    have hs := hsum' 0
    rcases le_total (γr' 0) (1 / 2) with hr | hr
    · exact Or.inl hr
    · exact Or.inr (by linarith)
  rcases hhalf with hr_le | ht_le
  · have hg0_le : g0' ≤ witnessG0 := hg0_eq ▸ hg0_bnds.2 hr_le
    rcases le_total g1' witnessG0 with hg1_le | hg1_ge
    · exact hboth_le hg0_le hg1_le
    · left
      rw [hr0_form, hrEq_form]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [witnessCfgEq_log_single_le hg0_nn hg0_le hg1_ge]
  · have hg1_le : g1' ≤ witnessG0 := hg1_eq ▸ hg1_bnds.2 ht_le
    rcases le_total g0' witnessG0 with hg0_le | hg0_ge
    · exact hboth_le hg0_le hg1_le
    · right
      rw [hr1_form, hrEq_form]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hcomm : g0' + g1' + 3 = g1' + g0' + 3 := by ring
      rw [hcomm]
      linarith [witnessCfgEq_log_single_le hg1_nn hg1_le hg0_ge]

private lemma witnessCfgEq_optimal_step {Vt' Vr' : Matrix (Fin 2) (Fin 2) ℂ}
    {γt' γr' : Fin 1 → ℝ} {t' : ℝ}
    (hfeas' : IsSdpRelaxationFeasible canonicalNetwork ![1, 1] ![1, 1] ![1, 1] witnessYEq
      Vt' Vr' γt' γr' t') :
    algorithm1SurrogateObj 1 witnessVt0 witnessVr0 witnessVt0 witnessVr0
        witnessUR0 witnessUT0 (2 + 1 / witnessREq) ≤
      algorithm1SurrogateObj 1 witnessVt0 witnessVr0 Vt' Vr' witnessUR0 witnessUT0 t' := by
  have hrEq_pos : 0 < witnessREq := by linarith [witnessREq_gt_half]
  obtain ⟨huT0_norm, huR0_norm, huT0_dot, huR0_dot, hVt0_tr, hVr0_tr, _, _⟩ :=
    witnessCfgEq_eigen_data
  rw [isSdpRelaxationFeasible_def] at hfeas'
  rcases hfeas' with ⟨_, hdt', hT', _, _, hdiag', hVt1', hVr1', hVt'_psd, hVr'_psd, hsum', _⟩
  have hpenT :
      (witnessVt0.trace).re - (star witnessUT0 ⬝ᵥ (witnessVt0 - witnessVt0) *ᵥ witnessUT0).re ≤
        (Vt'.trace).re - (star witnessUT0 ⬝ᵥ (Vt' - witnessVt0) *ᵥ witnessUT0).re := by
    have h0 : (star witnessUT0 ⬝ᵥ (witnessVt0 - witnessVt0) *ᵥ witnessUT0).re = 0 := by simp
    have hsub :
        (star witnessUT0 ⬝ᵥ (Vt' - witnessVt0) *ᵥ witnessUT0).re =
          (star witnessUT0 ⬝ᵥ Vt' *ᵥ witnessUT0).re -
            (star witnessUT0 ⬝ᵥ witnessVt0 *ᵥ witnessUT0).re := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    have hray0 : (star witnessUT0 ⬝ᵥ witnessVt0 *ᵥ witnessUT0).re = (witnessVt0.trace).re := by
      rw [witnessCfgEq_mulVec.1, dotProduct_smul, huT0_dot, smul_eq_mul, mul_one,
        Complex.ofReal_re, hVt0_tr]
    have hray' : (star witnessUT0 ⬝ᵥ Vt' *ᵥ witnessUT0).re ≤ (Vt'.trace).re :=
      (rayleigh_le_maxEigenvalue Vt' hVt'_psd.isHermitian huT0_norm).trans
        (maxEigenvalue_le_trace_re Vt' hVt'_psd)
    linarith
  have hpenR :
      (witnessVr0.trace).re - (star witnessUR0 ⬝ᵥ (witnessVr0 - witnessVr0) *ᵥ witnessUR0).re ≤
        (Vr'.trace).re - (star witnessUR0 ⬝ᵥ (Vr' - witnessVr0) *ᵥ witnessUR0).re := by
    have h0 : (star witnessUR0 ⬝ᵥ (witnessVr0 - witnessVr0) *ᵥ witnessUR0).re = 0 := by simp
    have hsub :
        (star witnessUR0 ⬝ᵥ (Vr' - witnessVr0) *ᵥ witnessUR0).re =
          (star witnessUR0 ⬝ᵥ Vr' *ᵥ witnessUR0).re -
            (star witnessUR0 ⬝ᵥ witnessVr0 *ᵥ witnessUR0).re := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    have hray0 : (star witnessUR0 ⬝ᵥ witnessVr0 *ᵥ witnessUR0).re = (witnessVr0.trace).re := by
      rw [witnessCfgEq_mulVec.2, dotProduct_smul, huR0_dot, smul_eq_mul, mul_one,
        Complex.ofReal_re, hVr0_tr]
    have hray' : (star witnessUR0 ⬝ᵥ Vr' *ᵥ witnessUR0).re ≤ (Vr'.trace).re :=
      (rayleigh_le_maxEigenvalue Vr' hVr'_psd.isHermitian huR0_norm).trans
        (maxEigenvalue_le_trace_re Vr' hVr'_psd)
    linarith
  have hrate_le := witnessCfgEq_rate_bound hVt1' hVr1' hVt'_psd hVr'_psd hdiag' hsum'
  have ht0_le : 2 + 1 / witnessREq ≤ t' := by
    have hle : ∃ k : Fin 2,
        sdmaRateLifted canonicalNetwork ![1, 1] Vt' Vr' witnessYEq k ≤ witnessREq := by
      rcases hrate_le with hk0 | hk1
      · exact ⟨0, hk0⟩
      · exact ⟨1, hk1⟩
    exact canonical_latency_ge_of_rate_le hrEq_pos hdt' hT' hle
  rw [algorithm1SurrogateObj_def, algorithm1SurrogateObj_def]
  linarith

/-- Joint non-vacuity witness for `Algorithm1Iterate 2 1 canonicalNetwork`: a concrete stationary
rank-1 equal-splitting trajectory satisfying SDP feasibility, unit maximum-eigenvector equations,
and global surrogate minimization at every `j : ℕ`. -/
theorem exists_algorithm1Iterate_witness :
    Nonempty (Algorithm1Iterate 2 1 canonicalNetwork ![1, 1] ![1, 1] ![1, 1]
      ![1 / (6 + 2 * Real.sqrt 2), 1 / (6 + 2 * Real.sqrt 2)] 1) := by
  obtain ⟨huT0_norm, huR0_norm, _, _, _, _, hVt0_eig, hVr0_eig⟩ := witnessCfgEq_eigen_data
  exact ⟨{
    Vt := fun _ ↦ witnessVt0
    Vr := fun _ ↦ witnessVr0
    γt := fun _ ↦ ![1 / 2]
    γr := fun _ ↦ ![1 / 2]
    t := fun _ ↦ 2 + 1 / witnessREq
    uT := fun _ ↦ witnessUT0
    uR := fun _ ↦ witnessUR0
    ν_pos := zero_lt_one
    feasible := fun _ ↦ witnessCfgEq_sdp_feasible
    u_unit := fun _ ↦ ⟨huT0_norm, huR0_norm⟩
    u_eig := fun _ ↦ by
      rw [hVt0_eig, hVr0_eig, witnessCfgEq_mulVec.1, witnessCfgEq_mulVec.2]
      exact ⟨rfl, rfl⟩
    optimal_step := fun _ _ _ _ _ _ hfeas' ↦ witnessCfgEq_optimal_step hfeas'
  }⟩

private noncomputable def witnessSdma0 : SdmaSchedule 2 1 where
  fL := ![1, 1]
  p := ![1, 1]
  cfg := StarRisConfig.reflectingOnly 1
  fS := ![1, 1]

private lemma witnessSdma0_surr_eq (p' : Fin 2 → ℝ) (k : Fin 2) :
    sdmaRateSurrogate canonicalNetwork p' witnessSdma0.cfg ![1 / 4, 1 / 4] k =
      (Real.log (p' 0 + p' 1 + 3) - (1 / 4) *
        ((if k = 0 then p' 1 else p' 0) + 3) + Real.log (1 / 4) + 1) / Real.log 2 := by
  rw [sdmaRateSurrogate_def, sdmaSignalPlusInterference_def, sdmaInterference_def]
  have hB : canonicalNetwork.bandwidth = 1 := rfl
  have hBN : canonicalNetwork.bandwidth * canonicalNetwork.noisePsd = 3 := by simp
  have hcfg : witnessSdma0.cfg = StarRisConfig.reflectingOnly 1 := rfl
  have hsum2 :
      (∑ j : Fin 2, p' j * effectiveGain canonicalNetwork witnessSdma0.cfg j) = p' 0 + p' 1 := by
    rw [hcfg, Fin.sum_univ_two, canonicalNetwork_gain_reflectingOnly 0,
      canonicalNetwork_gain_reflectingOnly 1, mul_one, mul_one]
  rw [hBN, hB, hsum2, hcfg]
  rcases k with ⟨_ | n, hk⟩
  · have hk0 : (⟨0, hk⟩ : Fin 2) = 0 := rfl
    have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [hk0, herase, Finset.sum_singleton, canonicalNetwork_gain_reflectingOnly 1, mul_one]
    have hy0 : (![1 / 4, 1 / 4] : Fin 2 → ℝ) 0 = 1 / 4 := rfl
    rw [hy0]
    simp only [↓reduceIte]
    ring
  · obtain rfl : n = 0 := by omega
    have hk1 : (⟨1, hk⟩ : Fin 2) = 1 := rfl
    have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [hk1, herase, Finset.sum_singleton, canonicalNetwork_gain_reflectingOnly 0, mul_one]
    have hy1 : (![1 / 4, 1 / 4] : Fin 2 → ℝ) 1 = 1 / 4 := rfl
    rw [hy1]
    simp only [Fin.reduceEq, ↓reduceIte]
    ring

private lemma witnessSdma0_surr_at_one (k : Fin 2) :
    sdmaRateSurrogate canonicalNetwork ![1, 1] witnessSdma0.cfg ![1 / 4, 1 / 4] k =
      Real.logb 2 (5 / 4) := by
  rw [witnessSdma0_surr_eq ![1, 1] k]
  have h11 : (![1, 1] : Fin 2 → ℝ) 0 + (![1, 1] : Fin 2 → ℝ) 1 + 3 = 5 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hif : ((if k = 0 then (![1, 1] : Fin 2 → ℝ) 1 else (![1, 1] : Fin 2 → ℝ) 0) + 3) = 4 := by
    fin_cases k <;> norm_num
  rw [h11, hif]
  have hlog54 : Real.log 5 - (1 / 4) * 4 + Real.log (1 / 4) + 1 = Real.log (5 / 4) := by
    have hdiv : Real.log 5 + Real.log (1 / 4) = Real.log (5 / 4) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith
  rw [hlog54]
  rfl

private lemma witnessSdma0_log_gt_quarter : (1 : ℝ) / 4 < Real.logb 2 (5 / 4) := by
  have h4pow : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have hlt : (2 : ℝ) ^ ((1 : ℝ) / 4) < 5 / 4 := by
    refine lt_of_pow_lt_pow_left₀ 4 (by positivity) ?_
    rw [h4pow]
    norm_num
  have hlog := Real.logb_lt_logb one_lt_two (by positivity) hlt
  rwa [Real.logb_rpow zero_lt_two (by norm_num)] at hlog

private lemma witnessSdma0_beam_and_power_opt :
    IsBeamformingConfigFeasible canonicalNetwork witnessSdma0.fL witnessSdma0.p witnessSdma0.fS
        ![1 / 4, 1 / 4] witnessSdma0.cfg (2 + 1 / Real.logb 2 (5 / 4)) ∧
      IsOptimalPowerStep canonicalNetwork witnessSdma0.fL witnessSdma0.fS witnessSdma0.cfg
        ![1 / 4, 1 / 4] witnessSdma0.p (2 + 1 / Real.logb 2 (5 / 4)) ∧
      IsImprovingBeamformingStep canonicalNetwork witnessSdma0.fL witnessSdma0.p witnessSdma0.fS
        witnessSdma0.cfg witnessSdma0.cfg ![1 / 4, 1 / 4] (2 + 1 / Real.logb 2 (5 / 4)) := by
  set r : ℝ := Real.logb 2 (5 / 4)
  have hr_pos : 0 < r := Real.logb_pos one_lt_two (by norm_num)
  have hr_gt : (1 : ℝ) / 4 < r := witnessSdma0_log_gt_quarter
  have hbeam_feas :
      IsBeamformingConfigFeasible canonicalNetwork witnessSdma0.fL witnessSdma0.p witnessSdma0.fS
        ![1 / 4, 1 / 4] witnessSdma0.cfg (2 + 1 / r) := by
    rw [isBeamformingConfigFeasible_def]
    refine ⟨fun k ↦ by
        rw [show witnessSdma0.p = ![1, 1] from rfl, witnessSdma0_surr_at_one k]
        exact hr_pos,
      fun k ↦ by
        rw [show witnessSdma0.fL = ![1, 1] from rfl, show witnessSdma0.fS = ![1, 1] from rfl,
          canonical_localLatency k, canonical_edgeLatency k]
        have hinv : 0 < 1 / r := one_div_pos.mpr hr_pos
        linarith,
      fun k ↦ by
        rw [show witnessSdma0.fL = ![1, 1] from rfl, show witnessSdma0.fS = ![1, 1] from rfl,
          show witnessSdma0.p = ![1, 1] from rfl, canonical_localLatency k, canonical_edgeLatency k,
          canonical_pixelSq k, witnessSdma0_surr_at_one k]
        have hsub : 2 + 1 / r - 1 - 1 = 1 / r := by ring
        rw [hsub, one_div_one_div],
      fun k ↦ by
        rw [show witnessSdma0.fL = ![1, 1] from rfl, canonical_localEnergy k,
          canonicalNetwork_userMaxEnergy k]
        norm_num,
      fun k ↦ by
        rw [show witnessSdma0.fL = ![1, 1] from rfl, show witnessSdma0.p = ![1, 1] from rfl,
          canonical_localEnergy k, canonical_pixelPowerSq k, canonicalNetwork_userMaxEnergy k,
          witnessSdma0_surr_at_one k]
        have hinv : 1 / r ≤ 4 := (div_le_iff₀ hr_pos).mpr (by linarith)
        linarith⟩
  refine ⟨hbeam_feas, ?_, ?_⟩
  · rw [isOptimalPowerStep_def]
    refine ⟨by
        rw [isPowerSubproblemFeasible_def]
        exact ⟨fun k ↦ by fin_cases k <;> simp [witnessSdma0],
          hbeam_feas.1, hbeam_feas.2.1, hbeam_feas.2.2.1, hbeam_feas.2.2.2.1, hbeam_feas.2.2.2.2⟩,
      fun p' t' hp' ↦ ?_⟩
    rw [isPowerSubproblemFeasible_def] at hp'
    rcases hp' with ⟨hp'_bnd, _, hdt', hT', _, _⟩
    by_contra hlt
    push Not at hlt
    have hdt0 : 0 < t' - 2 := by
      have h0 := hdt' 0
      rw [show witnessSdma0.fL = ![1, 1] from rfl, show witnessSdma0.fS = ![1, 1] from rfl,
        canonical_localLatency 0, canonical_edgeLatency 0] at h0
      linarith
    have hr_lt : ∀ k : Fin 2,
        r < sdmaRateSurrogate canonicalNetwork p' witnessSdma0.cfg ![1 / 4, 1 / 4] k := by
      intro k
      have hk := hT' k
      rw [show witnessSdma0.fL = ![1, 1] from rfl, show witnessSdma0.fS = ![1, 1] from rfl,
        canonical_localLatency k, canonical_edgeLatency k, canonical_pixelSq k] at hk
      have h1_lt : r < 1 / (t' - 1 - 1) := by
        rw [lt_div_iff₀ (by linarith)]
        have ht'1 : t' - 2 < 1 / r := by linarith
        have hr_mul : r * (t' - 2) < 1 := (lt_div_iff₀' hr_pos).mp ht'1
        linarith
      exact h1_lt.trans_le hk
    have hsum_gt :
        2 * r < sdmaRateSurrogate canonicalNetwork p' witnessSdma0.cfg ![1 / 4, 1 / 4] 0 +
          sdmaRateSurrogate canonicalNetwork p' witnessSdma0.cfg ![1 / 4, 1 / 4] 1 := by
      linarith [hr_lt 0, hr_lt 1]
    set u : ℝ := p' 0 + p' 1
    have hu_nn : 0 ≤ u := add_nonneg (hp'_bnd 0).1 (hp'_bnd 1).1
    have hu_le : u ≤ 2 := by
      have hp0 : p' 0 ≤ 1 := by simpa using (hp'_bnd 0).2
      have hp1 : p' 1 ≤ 1 := by simpa using (hp'_bnd 1).2
      linarith
    have hlog_ineq : 2 * Real.log (u + 3) - u / 4 ≤ 2 * Real.log 5 - 2 / 4 := by
      have hpos : 0 < 5 / (u + 3) := by positivity
      have h1 := Real.one_sub_inv_le_log_of_pos hpos
      have hinv : (5 / (u + 3))⁻¹ = (u + 3) / 5 := by field_simp
      have hdiv : Real.log (5 / (u + 3)) = Real.log 5 - Real.log (u + 3) :=
        Real.log_div (by norm_num) (by linarith)
      rw [hinv, hdiv] at h1
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hsum_le :
        sdmaRateSurrogate canonicalNetwork p' witnessSdma0.cfg ![1 / 4, 1 / 4] 0 +
          sdmaRateSurrogate canonicalNetwork p' witnessSdma0.cfg ![1 / 4, 1 / 4] 1 ≤ 2 * r := by
      rw [witnessSdma0_surr_eq p' 0, witnessSdma0_surr_eq p' 1]
      have hif0 : (if (0 : Fin 2) = 0 then p' 1 else p' 0) = p' 1 := rfl
      have hne : (1 : Fin 2) ≠ 0 := by decide
      have hif1 : (if (1 : Fin 2) = 0 then p' 1 else p' 0) = p' 0 :=
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne)
      rw [hif0, hif1]
      have hr_eq : 2 * r = (2 * Real.log 5 + 2 * Real.log (1 / 4)) / Real.log 2 := by
        have h1 := witnessSdma0_surr_at_one 0
        rw [witnessSdma0_surr_eq ![1, 1] 0] at h1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte] at h1
        have h15 : (1 : ℝ) + 1 + 3 = 5 := by norm_num
        rw [h15] at h1
        change _ = r at h1
        rw [← h1]
        ring
      rw [hr_eq, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
      linarith
    linarith
  · rw [isImprovingBeamformingStep_def]
    refine ⟨hbeam_feas, fun tPrev htPrev ↦ ?_⟩
    rw [isBeamformingConfigFeasible_def] at htPrev
    rcases htPrev with ⟨_, hdt, hT, _, _⟩
    exact canonical_latency_ge_of_rate_le hr_pos hdt hT ⟨0, le_of_eq (witnessSdma0_surr_at_one 0)⟩

private lemma witnessSdma0_feasible :
    IsSdmaFeasible canonicalNetwork witnessSdma0 ∧
      ∀ k : Fin 2, sdmaInterference canonicalNetwork witnessSdma0.p witnessSdma0.cfg k = 4 := by
  set r : ℝ := Real.logb 2 (5 / 4)
  have hr_pos : 0 < r := Real.logb_pos one_lt_two (by norm_num)
  have hr_gt : (1 : ℝ) / 4 < r := witnessSdma0_log_gt_quarter
  have hint :
      ∀ k : Fin 2, sdmaInterference canonicalNetwork witnessSdma0.p witnessSdma0.cfg k = 4 := by
    intro k
    rw [sdmaInterference_def]
    rcases k with ⟨_ | n, hk⟩
    · have hk0 : (⟨0, hk⟩ : Fin 2) = 0 := rfl
      have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [hk0, herase, Finset.sum_singleton]
      simp only [witnessSdma0, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [canonicalNetwork_gain_reflectingOnly 1]
      simp
      norm_num
    · obtain rfl : n = 0 := by omega
      have hk1 : (⟨1, hk⟩ : Fin 2) = 1 := rfl
      have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [hk1, herase, Finset.sum_singleton]
      simp only [witnessSdma0, Matrix.cons_val_zero]
      rw [canonicalNetwork_gain_reflectingOnly 0]
      simp
      norm_num
  have hcfg : witnessSdma0.cfg = StarRisConfig.reflectingOnly 1 := rfl
  refine ⟨?_, hint⟩
  rw [isSdmaFeasible_def]
  refine ⟨fun k ↦ by fin_cases k <;> simp [witnessSdma0],
    fun k ↦ by fin_cases k <;> simp [witnessSdma0],
    fun k ↦ ?_, fun k ↦ ?_,
    by simp [witnessSdma0, Fin.sum_univ_two]; norm_num,
    fun k ↦ by fin_cases k <;> norm_num [witnessSdma0]⟩
  · rw [sdmaRate_def, hint k, hcfg, canonicalNetwork_gain_reflectingOnly k,
      canonicalNetwork_bandwidth]
    have hp : witnessSdma0.p k = 1 := by fin_cases k <;> rfl
    have hr_eq' : (1 : ℝ) * Real.logb 2 (1 + 1 * 1 / 4) = r := by dsimp only [r]; norm_num
    rw [hp, hr_eq']
    exact hr_pos
  · rw [totalEnergy_def, commEnergy_eq_div, sdmaRate_def, hint k, hcfg,
      canonicalNetwork_gain_reflectingOnly k]
    have hp : witnessSdma0.p k = 1 := by fin_cases k <;> rfl
    have hr_eq' : (1 : ℝ) * Real.logb 2 (1 + 1 * 1 / 4) = r := by dsimp only [r]; norm_num
    have hcomm :
        canonicalNetwork.pixelBits * witnessSdma0.p k * canonicalNetwork.modelSize k ^ 2 /
            (canonicalNetwork.bandwidth * Real.logb 2 (1 + witnessSdma0.p k * 1 / 4)) = 1 / r := by
      rw [canonicalNetwork_pixelBits, canonicalNetwork_modelSize k, canonicalNetwork_bandwidth,
        hp, hr_eq']
      norm_num
    rw [hcomm, show witnessSdma0.fL = ![1, 1] from rfl, canonical_localEnergy k,
      canonicalNetwork_userMaxEnergy k]
    have hinv : 1 / r ≤ 4 := (div_le_iff₀ hr_pos).mpr (by linarith)
    linarith

/-- Joint non-vacuity witness for `Algorithm2Iterate 2 1 canonicalNetwork`: a concrete stationary
trajectory satisfying all four block optimality updates and Fenchel updates at every `n : ℕ`. -/
theorem exists_algorithm2Iterate_witness :
    Nonempty (Algorithm2Iterate 2 1 canonicalNetwork) := by
  set r : ℝ := Real.logb 2 (5 / 4)
  have hr_pos : 0 < r := Real.logb_pos one_lt_two (by norm_num)
  have hr_gt : (1 : ℝ) / 4 < r := witnessSdma0_log_gt_quarter
  have hfreq_step :
      witnessSdma0.fL =
        optimalLocalFreq canonicalNetwork witnessSdma0.p witnessSdma0.cfg ![1 / 4, 1 / 4] := by
    ext k
    rw [optimalLocalFreq_def, show witnessSdma0.p = ![1, 1] from rfl, canonical_pixelPowerSq k,
      canonicalNetwork_userMaxEnergy k, canonical_switchedWorkload k,
      canonicalNetwork_userMaxFreq k, witnessSdma0_surr_at_one k, div_one]
    have hinv_le : 1 / r ≤ 4 := (div_le_iff₀ hr_pos).mpr (by linarith)
    have hsqrt_ge : 1 ≤ Real.sqrt (5 - 1 / r) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      linarith
    have hfL_eq : witnessSdma0.fL k = 1 := by fin_cases k <;> rfl
    rw [hfL_eq, min_eq_right hsqrt_ge]
  have hbs_opt :
      IsOptimalBsStep canonicalNetwork (localLatency canonicalNetwork witnessSdma0.fL)
        (fun k ↦ canonicalNetwork.pixelBits * canonicalNetwork.modelSize k ^ 2 /
          sdmaRateSurrogate canonicalNetwork witnessSdma0.p witnessSdma0.cfg ![1 / 4, 1 / 4] k)
        witnessSdma0.fS (2 + 1 / r) := by
    rw [show witnessSdma0.fL = ![1, 1] from rfl, show witnessSdma0.p = ![1, 1] from rfl,
      show witnessSdma0.fS = ![1, 1] from rfl]
    exact canonical_isOptimalBsStep witnessSdma0_surr_at_one
  exact ⟨{
    schedule := fun _ ↦ witnessSdma0
    y := fun _ ↦ ![1 / 4, 1 / 4]
    init_feasible := witnessSdma0_feasible.1
    y_eq := fun _ k ↦ by
      rw [auxUpdate_def, witnessSdma0_feasible.2 k]
      fin_cases k <;> norm_num
    power_step := fun _ ↦ ⟨2 + 1 / r, witnessSdma0_beam_and_power_opt.2.1⟩
    beam_step := fun _ ↦ ⟨2 + 1 / r, witnessSdma0_beam_and_power_opt.2.2⟩
    freq_step := fun _ ↦ hfreq_step
    bs_step := fun _ ↦ ⟨2 + 1 / r, hbs_opt⟩
  }⟩

private noncomputable def witnessFdma0 : FdmaSchedule 2 1 where
  b := ![1 / 2, 1 / 2]
  fL := ![1, 1]
  p := ![1, 1]
  cfg := StarRisConfig.reflectingOnly 1
  fS := ![1, 1]

private lemma witnessFdma0_rate_eq :
    (∀ k : Fin 2,
        fdmaRate canonicalNetwork (witnessFdma0.b k) (witnessFdma0.p k) witnessFdma0.cfg k =
          (1 / 2) * Real.logb 2 (5 / 3)) ∧
      (1 : ℝ) / 3 < (1 / 2) * Real.logb 2 (5 / 3) := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hbk : witnessFdma0.b k = 1 / 2 := by fin_cases k <;> rfl
    have hpk : witnessFdma0.p k = 1 := by fin_cases k <;> rfl
    have hcfg : witnessFdma0.cfg = StarRisConfig.reflectingOnly 1 := rfl
    rw [hbk, hpk, hcfg, fdmaRate_of_pos canonicalNetwork (by norm_num),
      canonicalNetwork_gain_reflectingOnly k]
    simp
    norm_num
  · have hpow : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      norm_num
    have hlt : (2 : ℝ) ^ ((2 : ℝ) / 3) < 5 / 3 := by
      refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
      rw [hpow]
      norm_num
    have hlog := Real.logb_lt_logb one_lt_two (by positivity) hlt
    rw [Real.logb_rpow zero_lt_two (by norm_num)] at hlog
    linarith

private lemma witnessFdma0_conc_b {bMid : ℝ} (hbMid_le : bMid ≤ 1 / 2) :
    fdmaRate canonicalNetwork bMid 1 witnessFdma0.cfg 0 ≤ (1 / 2) * Real.logb 2 (5 / 3) := by
  set rF : ℝ := (1 / 2) * Real.logb 2 (5 / 3)
  have hrF_gt : (1 : ℝ) / 3 < rF := witnessFdma0_rate_eq.2
  have hrF_pos : 0 < rF := by linarith
  have hcfg : witnessFdma0.cfg = StarRisConfig.reflectingOnly 1 := rfl
  by_cases hb0 : 0 < bMid
  · rw [hcfg, fdmaRate_of_pos canonicalNetwork hb0, canonicalNetwork_gain_reflectingOnly 0,
      canonicalNetwork_bandwidth, canonicalNetwork_noisePsd]
    have hrF0 : rF = (1 / 2) * (Real.log (5 / 3) / Real.log 2) := by
      dsimp only [rF, Real.logb]
    rw [hrF0, mul_one, mul_one, Real.logb]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hu1_pos : 0 < 1 + 1 / (3 * bMid) := by positivity
    have h1 :
        Real.log (1 + 1 / (3 * bMid)) - Real.log (5 / 3) ≤
          (1 + 1 / (3 * bMid)) / (5 / 3) - 1 := by
      rw [← Real.log_div hu1_pos.ne' (by norm_num)]
      exact Real.log_le_sub_one_of_pos (div_pos hu1_pos (by norm_num))
    have h2 : (0 : ℝ) - Real.log (5 / 3) ≤ (1 : ℝ) / (5 / 3) - 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (5 / 3) by norm_num)
      rw [Real.log_div one_ne_zero (by norm_num), Real.log_one] at h
      exact h
    have hc1 : 0 ≤ 2 * bMid := by linarith
    have hc2 : 0 ≤ 1 - 2 * bMid := by linarith
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 hc1) (mul_le_mul_of_nonneg_left h2 hc2)
    have hbne : bMid ≠ 0 := hb0.ne'
    have hrhs :
        (2 * bMid) * ((1 + 1 / (3 * bMid)) / (5 / 3) - 1) +
          (1 - 2 * bMid) * ((1 : ℝ) / (5 / 3) - 1) = 0 := by
      field_simp
      ring
    have hlhs :
        (2 * bMid) * (Real.log (1 + 1 / (3 * bMid)) - Real.log (5 / 3)) +
          (1 - 2 * bMid) * (0 - Real.log (5 / 3)) =
        (2 * bMid) * Real.log (1 + 1 / (3 * bMid)) - Real.log (5 / 3) := by
      ring
    have hlog_le : (2 * bMid) * Real.log (1 + 1 / (3 * bMid)) ≤ Real.log (5 / 3) := by linarith
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hlog2_pos, mul_comm bMid 3]
    linarith
  · rw [fdmaRate_of_nonpos canonicalNetwork (not_lt.mp hb0)]
    exact hrF_pos.le

private lemma witnessFdma0_beam_and_powerBw_opt :
    IsFdmaBeamformingConfigFeasible canonicalNetwork witnessFdma0.fL witnessFdma0.b
        witnessFdma0.p witnessFdma0.fS witnessFdma0.cfg (2 + 1 / ((1 / 2) * Real.logb 2 (5 / 3))) ∧
      IsOptimalFdmaPowerBwStep canonicalNetwork witnessFdma0.fL witnessFdma0.fS
        witnessFdma0.cfg witnessFdma0.b witnessFdma0.p
        (2 + 1 / ((1 / 2) * Real.logb 2 (5 / 3))) := by
  set rF : ℝ := (1 / 2) * Real.logb 2 (5 / 3)
  have hrF_eq := witnessFdma0_rate_eq.1
  have hrF_gt : (1 : ℝ) / 3 < rF := witnessFdma0_rate_eq.2
  have hrF_pos : 0 < rF := by linarith
  have hcfg : witnessFdma0.cfg = StarRisConfig.reflectingOnly 1 := rfl
  have hbeam_feas :
      IsFdmaBeamformingConfigFeasible canonicalNetwork witnessFdma0.fL witnessFdma0.b
        witnessFdma0.p witnessFdma0.fS witnessFdma0.cfg (2 + 1 / rF) := by
    rw [isFdmaBeamformingConfigFeasible_def]
    refine ⟨fun k ↦ by rw [hrF_eq k]; exact hrF_pos,
      fun k ↦ by
        rw [show witnessFdma0.fL = ![1, 1] from rfl, show witnessFdma0.fS = ![1, 1] from rfl,
          canonical_localLatency k, canonical_edgeLatency k]
        have hinv : 0 < 1 / rF := one_div_pos.mpr hrF_pos
        linarith,
      fun k ↦ by
        rw [show witnessFdma0.fL = ![1, 1] from rfl, show witnessFdma0.fS = ![1, 1] from rfl,
          canonical_localLatency k, canonical_edgeLatency k, canonical_pixelSq k, hrF_eq k]
        have hsub : 2 + 1 / rF - 1 - 1 = 1 / rF := by ring
        rw [hsub, one_div_one_div],
      fun k ↦ by
        rw [show witnessFdma0.fL = ![1, 1] from rfl, canonical_localEnergy k,
          canonicalNetwork_userMaxEnergy k]
        norm_num,
      fun k ↦ by
        have hrk :
            fdmaRate canonicalNetwork (witnessFdma0.b k) (![1, 1] k) witnessFdma0.cfg k = rF :=
          hrF_eq k
        rw [show witnessFdma0.fL = ![1, 1] from rfl, show witnessFdma0.p = ![1, 1] from rfl,
          canonical_localEnergy k, canonical_pixelPowerSq k, canonicalNetwork_userMaxEnergy k,
          hrk]
        have hinv : 1 / rF ≤ 3 := (div_le_iff₀ hrF_pos).mpr (by linarith)
        linarith⟩
  refine ⟨hbeam_feas, ?_⟩
  rw [isOptimalFdmaPowerBwStep_def]
  refine ⟨by
      rw [isFdmaPowerBwFeasible_def]
      exact ⟨fun k ↦ by fin_cases k <;> norm_num [witnessFdma0],
        by norm_num [witnessFdma0, Fin.sum_univ_two],
        fun k ↦ by fin_cases k <;> simp [witnessFdma0],
        hbeam_feas.1, hbeam_feas.2.1, hbeam_feas.2.2.1, hbeam_feas.2.2.2.1, hbeam_feas.2.2.2.2⟩,
    fun b' p' t' hbp' ↦ ?_⟩
  rw [isFdmaPowerBwFeasible_def] at hbp'
  rcases hbp' with ⟨hb'_nn, hb'_sum, hp'_bnd, _, hdt', hT', _, _⟩
  by_contra hlt
  push Not at hlt
  have hrF_lt : ∀ k : Fin 2, rF < fdmaRate canonicalNetwork (b' k) (p' k) witnessFdma0.cfg k := by
    intro k
    have hdtk : 0 < t' - 2 := by
      have hk0 := hdt' k
      rw [show witnessFdma0.fL = ![1, 1] from rfl, show witnessFdma0.fS = ![1, 1] from rfl,
        canonical_localLatency k, canonical_edgeLatency k] at hk0
      linarith
    have hk := hT' k
    rw [show witnessFdma0.fL = ![1, 1] from rfl, show witnessFdma0.fS = ![1, 1] from rfl,
      canonical_localLatency k, canonical_edgeLatency k, canonical_pixelSq k] at hk
    have hlt_inv : rF < 1 / (t' - 1 - 1) := by
      rw [lt_div_iff₀ (by linarith)]
      have ht'2 : t' - 2 < 1 / rF := by linarith
      have hmul := (lt_div_iff₀' hrF_pos).mp ht'2
      linarith
    exact hlt_inv.trans_le hk
  have hrate_symm : ∀ bk pk,
      fdmaRate canonicalNetwork bk pk witnessFdma0.cfg 1 =
        fdmaRate canonicalNetwork bk pk witnessFdma0.cfg 0 := by
    intro bk pk
    by_cases hbk : 0 < bk
    · rw [hcfg, fdmaRate_of_pos canonicalNetwork hbk, fdmaRate_of_pos canonicalNetwork hbk,
        canonicalNetwork_gain_reflectingOnly 1, canonicalNetwork_gain_reflectingOnly 0]
    · rw [fdmaRate_of_nonpos canonicalNetwork (not_lt.mp hbk),
        fdmaRate_of_nonpos canonicalNetwork (not_lt.mp hbk)]
  set bMid : ℝ := (b' 0 + b' 1) / 2
  set pMid : ℝ := (p' 0 + p' 1) / 2
  have hconc :=
    (@concaveOn_fdmaRate _ _ canonicalNetwork witnessFdma0.cfg 0).2
      (x := (b' 0, p' 0)) (y := (b' 1, p' 1))
      ⟨hb'_nn 0, (hp'_bnd 0).1⟩ ⟨hb'_nn 1, (hp'_bnd 1).1⟩
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconc
  have hmid_eq :
      fdmaRate canonicalNetwork ((1 / 2) * b' 0 + (1 / 2) * b' 1)
        ((1 / 2) * p' 0 + (1 / 2) * p' 1) witnessFdma0.cfg 0 =
      fdmaRate canonicalNetwork bMid pMid witnessFdma0.cfg 0 := by
    congr 1 <;> ring
  rw [hmid_eq, ← hrate_symm (b' 1) (p' 1)] at hconc
  have hbMid_le : bMid ≤ 1 / 2 := by
    have hs : ∑ k : Fin 2, b' k ≤ 1 := hb'_sum
    rw [Fin.sum_univ_two] at hs
    dsimp only [bMid]
    linarith
  have hpMid_nn : 0 ≤ pMid := by dsimp only [pMid]; linarith [(hp'_bnd 0).1, (hp'_bnd 1).1]
  have hpMid_le : pMid ≤ 1 := by
    have hp0 : p' 0 ≤ 1 := by simpa using (hp'_bnd 0).2
    have hp1 : p' 1 ≤ 1 := by simpa using (hp'_bnd 1).2
    dsimp only [pMid]
    linarith
  have hle_p1 :
      fdmaRate canonicalNetwork bMid pMid witnessFdma0.cfg 0 ≤
        fdmaRate canonicalNetwork bMid 1 witnessFdma0.cfg 0 := by
    by_cases hb0 : 0 < bMid
    · rw [hcfg, fdmaRate_of_pos canonicalNetwork hb0, fdmaRate_of_pos canonicalNetwork hb0,
        canonicalNetwork_gain_reflectingOnly 0, canonicalNetwork_bandwidth,
        canonicalNetwork_noisePsd]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Real.logb_le_logb_of_le one_lt_two
        (add_pos_of_pos_of_nonneg zero_lt_one (by positivity)) ?_
      have hden : 0 < bMid * 1 * 3 := by positivity
      exact add_le_add_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpMid_le (by norm_num)) hden.le) 1
    · rw [fdmaRate_of_nonpos canonicalNetwork (not_lt.mp hb0),
        fdmaRate_of_nonpos canonicalNetwork (not_lt.mp hb0)]
  have hconc_b : fdmaRate canonicalNetwork bMid 1 witnessFdma0.cfg 0 ≤ rF :=
    witnessFdma0_conc_b hbMid_le
  linarith [hrF_lt 0, hrF_lt 1]

/-- Joint non-vacuity witness for `Algorithm3Iterate 2 1 canonicalNetwork`: a concrete stationary
FDMA trajectory satisfying all four block optimality updates at every `n : ℕ`. -/
theorem exists_algorithm3Iterate_witness :
    Nonempty (Algorithm3Iterate 2 1 canonicalNetwork) := by
  set rF : ℝ := (1 / 2) * Real.logb 2 (5 / 3)
  have hrF_eq := witnessFdma0_rate_eq.1
  have hrF_gt : (1 : ℝ) / 3 < rF := witnessFdma0_rate_eq.2
  have hrF_pos : 0 < rF := by linarith
  have hbeam_opt :
      IsImprovingFdmaBeamformingStep canonicalNetwork witnessFdma0.fL witnessFdma0.b
        witnessFdma0.p witnessFdma0.fS witnessFdma0.cfg witnessFdma0.cfg (2 + 1 / rF) := by
    rw [isImprovingFdmaBeamformingStep_def]
    refine ⟨witnessFdma0_beam_and_powerBw_opt.1, fun tPrev htPrev ↦ ?_⟩
    rw [isFdmaBeamformingConfigFeasible_def] at htPrev
    rcases htPrev with ⟨_, hdt, hT, _, _⟩
    exact canonical_latency_ge_of_rate_le hrF_pos hdt hT ⟨0, le_of_eq (hrF_eq 0)⟩
  have hfreq_step :
      witnessFdma0.fL =
        fdmaOptimalLocalFreq canonicalNetwork witnessFdma0.b witnessFdma0.p witnessFdma0.cfg := by
    ext k
    rw [fdmaOptimalLocalFreq_def, hrF_eq k, show witnessFdma0.p = ![1, 1] from rfl,
      canonical_pixelPowerSq k, canonicalNetwork_userMaxEnergy k, canonical_switchedWorkload k,
      canonicalNetwork_userMaxFreq k, div_one]
    have hinv_le : 1 / rF ≤ 3 := (div_le_iff₀ hrF_pos).mpr (by linarith)
    have hsqrt_ge : 1 ≤ Real.sqrt (5 - 1 / rF) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      linarith
    have hfL_eq : witnessFdma0.fL k = 1 := by fin_cases k <;> rfl
    rw [hfL_eq, min_eq_right hsqrt_ge]
  have hbs_opt :
      IsOptimalBsStep canonicalNetwork (localLatency canonicalNetwork witnessFdma0.fL)
        (fun k ↦ canonicalNetwork.pixelBits * canonicalNetwork.modelSize k ^ 2 /
          fdmaRate canonicalNetwork (witnessFdma0.b k) (witnessFdma0.p k) witnessFdma0.cfg k)
        witnessFdma0.fS (2 + 1 / rF) := by
    rw [show witnessFdma0.fL = ![1, 1] from rfl, show witnessFdma0.fS = ![1, 1] from rfl]
    exact canonical_isOptimalBsStep hrF_eq
  exact ⟨{
    schedule := fun _ ↦ witnessFdma0
    init_feasible := by
      rw [isFdmaFeasible_def]
      refine ⟨fun k ↦ by fin_cases k <;> norm_num [witnessFdma0],
        by norm_num [witnessFdma0, Fin.sum_univ_two],
        fun k ↦ by fin_cases k <;> simp [witnessFdma0],
        fun k ↦ by fin_cases k <;> simp [witnessFdma0],
        fun k ↦ by rw [hrF_eq k]; exact hrF_pos,
        fun k ↦ ?_,
        by simp [witnessFdma0, Fin.sum_univ_two]; norm_num,
        fun k ↦ by fin_cases k <;> norm_num [witnessFdma0]⟩
      rw [hrF_eq k, show witnessFdma0.fL = ![1, 1] from rfl,
        show witnessFdma0.p = ![1, 1] from rfl,
        canonical_localEnergy k, canonical_pixelPowerSq k, canonicalNetwork_userMaxEnergy k]
      have hinv : 1 / rF ≤ 3 := (div_le_iff₀ hrF_pos).mpr (by linarith)
      linarith
    powerBw_step := fun _ ↦ ⟨2 + 1 / rF, witnessFdma0_beam_and_powerBw_opt.2⟩
    beam_step := fun _ ↦ ⟨2 + 1 / rF, hbeam_opt⟩
    freq_step := fun _ ↦ hfreq_step
    bs_step := fun _ ↦ ⟨2 + 1 / rF, hbs_opt⟩
  }⟩

end Papers.arxiv_2602_17123
