module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas van der Jagt, Geurt Jongbloed,
   Martina Vittorietti, "Inverting Poisson-Laguerre tessellations", arXiv:2606.02065 (v1),
   https://arxiv.org/abs/2606.02065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02065.TessellationMoments
public import PaperLib.Analysis.HarmonicAnalysis.DavidJourne.RadialWavelet

import Mathlib.MeasureTheory.Integral.Prod

/-! # Cell-Volume Moment Bounds and Radial Moments of `p_F`

Formalization of the upper bounds on `p`-th cell-volume moments (`1 ≤ p`, `h ≥ 0`) and radial
moments of `p_F` in `arXiv:2606.02065v1`:

- `ennreal_prop_second_moment_bound`, `prop_second_moment_bound`: Proposition 1
  (`prop_second_moment_bound`).
- `lemma_individual_second_moment_finite`: Lemma 8 (`lemma_individual_second_moment_finite`).
- `thm_integrated_second_moment`: Theorem 5 (`thm_integrated_second_moment`).
- `lintegral_norm_pow_mul_pFENN_lt_top`: finiteness of `(p - 1) * d`-th moments of `pFENN`.

## Source correspondence
`main.tex` (`arXiv:2606.02065v1`), Section 5 and Appendix A
(lines 697–714, 1011, 1128–1210). -/

public section
noncomputable section

open scoped Pointwise RealInnerProductSpace ENNReal NNReal Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2606_02065

section SecondMomentBounds

private def posPowWeight (d : ℕ) (r : ℝ) : ℝ≥0∞ :=
  (Set.Ioi (0 : ℝ)).indicator (fun t ↦ ENNReal.ofReal (t ^ (d - 1))) r

/-- Lower bound for `kernInt` in terms of `Fmeas (Set.Ioc 0 z)`. -/
lemma kernInt_ge_mul_of_le (d : ℕ) (Fmeas : Measure ℝ) {h r z : ℝ}
    (hz : 0 ≤ r ^ 2 + h - z) :
    Fmeas (Set.Ioc 0 z) * ENNReal.ofReal ((r ^ 2 + h - z) ^ ((d : ℝ) / 2)) ≤
      kernInt d Fmeas h r := by
  calc Fmeas (Set.Ioc 0 z) * ENNReal.ofReal ((r ^ 2 + h - z) ^ ((d : ℝ) / 2))
      = ∫⁻ _ in Set.Ioc 0 z, ENNReal.ofReal ((r ^ 2 + h - z) ^ ((d : ℝ) / 2)) ∂Fmeas := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ t in Set.Ioc 0 z, ENNReal.ofReal ((r ^ 2 + h - t) ^ ((d : ℝ) / 2)) ∂Fmeas :=
        setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow hz (by linarith [ht.2]) (by positivity))
    _ ≤ kernInt d Fmeas h r := by
        rw [kernInt_def]; exact lintegral_mono_set (Set.Ioc_subset_Ioc_right (by linarith))

/-- Exponential upper bound for `radialPhi d Fmeas h r` via `cdfOfMeasure Fmeas z`. -/
lemma radialPhi_le_exp_of_le {d : ℕ} (Fmeas : Measure ℝ)
    [IsFiniteMeasureOnCompacts Fmeas] {h r z : ℝ} (hz : 0 ≤ r ^ 2 + h - z) :
    radialPhi d Fmeas h r ≤
      ENNReal.ofReal (Real.exp (-unitBallVol d * cdfOfMeasure Fmeas z *
        (r ^ 2 + h - z) ^ ((d : ℝ) / 2))) := by
  have hle : ENNReal.ofReal (unitBallVol d * cdfOfMeasure Fmeas z *
      (r ^ 2 + h - z) ^ ((d : ℝ) / 2)) ≤
      ENNReal.ofReal (unitBallVol d) * kernInt d Fmeas h r := by
    rw [mul_assoc, ENNReal.ofReal_mul (unitBallVol_pos d).le,
      ENNReal.ofReal_mul (cdfOfMeasure_nonneg Fmeas z), ennreal_ofReal_cdfOfMeasure]
    exact mul_le_mul_of_nonneg_left (kernInt_ge_mul_of_le d Fmeas hz) zero_le
  have hnn : 0 ≤ unitBallVol d * cdfOfMeasure Fmeas z * (r ^ 2 + h - z) ^ ((d : ℝ) / 2) :=
    mul_nonneg (mul_nonneg (unitBallVol_pos d).le (cdfOfMeasure_nonneg Fmeas z))
      (Real.rpow_nonneg hz _)
  calc radialPhi d Fmeas h r
      ≤ (ENNReal.expNeg (ENNReal.ofReal (unitBallVol d * cdfOfMeasure Fmeas z *
          (r ^ 2 + h - z) ^ ((d : ℝ) / 2))) : ℝ≥0∞) := by
        rw [radialPhi_def]; exact ENNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg hle)
    _ = _ := by rw [ofReal_exp_neg hnn]; ring_nf

/-- Gamma substitution integral `∫_{r > 0} exp(-c r^α) r^{(k + 1) α - 1} dr`. -/
lemma lintegral_exp_neg_mul_rpow_mul_pow {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (k : ℕ) :
    ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-c * r ^ α) * r ^ (((k : ℝ) + 1) * α - 1)) =
      ENNReal.ofReal ((k.factorial : ℝ) / (α * c ^ (k + 1))) := by
  let f : ℝ → ℝ := fun r ↦ c * r ^ α
  let f' : ℝ → ℝ := fun r ↦ c * α * r ^ (α - 1)
  let g : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (Real.exp (-u) * u ^ (k : ℝ))
  have hf_img : f '' Set.Ioi 0 = Set.Ioi 0 := by
    ext u; simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨r, hr, hfr⟩ ↦ hfr ▸ mul_pos hc (Real.rpow_pos_of_pos hr α), fun hu ↦
      ⟨(u / c) ^ α⁻¹, Real.rpow_pos_of_pos (div_pos hu hc) α⁻¹, ?_⟩⟩
    dsimp only [f]
    rw [← Real.rpow_mul (div_pos hu hc).le, inv_mul_cancel₀ hα.ne', Real.rpow_one,
      mul_div_cancel₀ _ hc.ne']
  have hf_inj : Set.InjOn f (Set.Ioi 0) := StrictMonoOn.injOn fun x hx y _ hxy ↦
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (Set.mem_Ioi.mp hx).le hxy hα) hc
  have hf' : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (f' r) (Set.Ioi 0) r := fun r hr ↦ by
    simpa only [f, f', mul_assoc] using
      ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hr))).const_mul c).hasDerivWithinAt
  have hchg := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf' hf_inj g
  rw [hf_img] at hchg
  have hlhs : ∫⁻ u in Set.Ioi (0 : ℝ), g u = ENNReal.ofReal (k.factorial : ℝ) := by
    have hs : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hnn : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        0 ≤ Real.exp (-u) * u ^ (((k + 1 : ℕ) : ℝ) - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _)
    have heq : ∀ u : ℝ, g u = ENNReal.ofReal (Real.exp (-u) * u ^ (((k + 1 : ℕ) : ℝ) - 1)) :=
      fun u ↦ by dsimp only [g]; rw [show (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) by push_cast; ring]
    simp_rw [heq]
    rw [← ofReal_integral_eq_lintegral_ofReal (Real.GammaIntegral_convergent hs) hnn,
      ← Real.Gamma_eq_integral hs, Nat.cast_succ, Real.Gamma_nat_eq_factorial]
  have hrhs : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal |f' r| * g (f r) =
      ENNReal.ofReal (α * c ^ (k + 1)) * ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-c * r ^ α) * r ^ (((k : ℝ) + 1) * α - 1)) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    have hf'_pos : 0 < f' r := mul_pos (mul_pos hc hα) (Real.rpow_pos_of_pos hr0 _)
    rw [abs_of_pos hf'_pos]; dsimp only [f, f', g]
    rw [← ENNReal.ofReal_mul hf'_pos.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hr0.le _), ← Real.rpow_mul hr0.le,
      Real.rpow_natCast]
    have hpow : r ^ (α - 1) * r ^ (α * (k : ℝ)) = r ^ (((k : ℝ) + 1) * α - 1) := by
      rw [← Real.rpow_add hr0]; congr 1; ring
    calc c * α * r ^ (α - 1) * (Real.exp (-(c * r ^ α)) * (c ^ k * r ^ (α * ↑k)))
        = α * c ^ (k + 1) * (Real.exp (-c * r ^ α) * (r ^ (α - 1) * r ^ (α * ↑k))) := by ring_nf
      _ = _ := by rw [hpow]
  rw [hlhs, hrhs] at hchg
  have hpos_coef : (0 : ℝ) < α * c ^ (k + 1) := mul_pos hα (pow_pos hc _)
  rw [ENNReal.ofReal_div_of_pos hpos_coef,
    ENNReal.eq_div_iff (ENNReal.ofReal_ne_zero_iff.mpr hpos_coef) ENNReal.ofReal_ne_top]
  exact hchg.symm

private lemma lintegral_comp_norm_one {d : ℕ} [NeZero d] {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), h ‖x‖ =
      (d : ℝ≥0∞) * ENNReal.ofReal (unitBallVol d) * ∫⁻ r : ℝ, h r * posPowWeight d r := by
  have hvol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      ENNReal.ofReal (unitBallVol d) := by
    rw [volume_ball_eq_unitBallVol _ zero_le_one, one_pow, mul_one]
  rw [MeasureTheory.lintegral_comp_norm hh, finrank_euclideanSpace_fin, hvol,
    ENNReal.ofReal_natCast]
  congr 1; rw [← lintegral_indicator measurableSet_Ioi]
  congr 1; ext1 r; by_cases hr : r ∈ Set.Ioi (0 : ℝ) <;> simp [posPowWeight, hr]

private lemma ofReal_radCoef (p d : ℕ) :
    ENNReal.ofReal ((p : ℝ) * d * unitBallVol d ^ p) =
      (p : ℝ≥0∞) * d * (ENNReal.ofReal (unitBallVol d)) ^ p := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_pow (unitBallVol_pos d).le]

/-- Extended-nonnegative Proposition 1 (`main.tex:697–703`), valid for all locally finite
`Fmeas` on `(0, ∞)`. -/
theorem ennreal_prop_second_moment_bound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas] (hF0 : Fmeas (Set.Iic 0) = 0)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    (x : EuclideanSpace ℝ (Fin d)) (h : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    (p = 1 →
      ∫⁻ ω, volume (Metric.laguerreCell (N ω).support (x, h)) ∂P =
        (d : ℝ≥0∞) * ENNReal.ofReal (unitBallVol d) *
          ∫⁻ r in Set.Ioi (0 : ℝ),
            (ENNReal.expNeg (ENNReal.ofReal (unitBallVol d) *
              ∫⁻ t in Set.Ioc 0 (r ^ 2 + h),
                ENNReal.ofReal ((r ^ 2 + h - t) ^ ((d : ℝ) / 2)) ∂Fmeas) : ℝ≥0∞) *
              ENNReal.ofReal (r ^ (d - 1))) ∧
    ∫⁻ ω, volume (Metric.laguerreCell (N ω).support (x, h)) ^ p ∂P ≤
      (p : ℝ≥0∞) * d * (ENNReal.ofReal (unitBallVol d)) ^ p *
        ∫⁻ r in Set.Ioi (0 : ℝ),
          (ENNReal.expNeg (ENNReal.ofReal (unitBallVol d) *
            ∫⁻ t in Set.Ioc 0 (r ^ 2 + h),
              ENNReal.ofReal ((r ^ 2 + h - t) ^ ((d : ℝ) / 2)) ∂Fmeas) : ℝ≥0∞) *
            ENNReal.ofReal (r ^ (p * d - 1)) ∧
    (p : ℝ≥0∞) * d * (ENNReal.ofReal (unitBallVol d)) ^ p *
      ∫⁻ r in Set.Ioi (0 : ℝ),
        (ENNReal.expNeg (ENNReal.ofReal (unitBallVol d) *
          ∫⁻ t in Set.Ioc 0 (r ^ 2 + h),
            ENNReal.ofReal ((r ^ 2 + h - t) ^ ((d : ℝ) / 2)) ∂Fmeas) : ℝ≥0∞) *
          ENNReal.ofReal (r ^ (p * d - 1)) ≤
      ENNReal.ofReal (p.factorial : ℝ) / (Fmeas (Set.Ioc 0 h)) ^ p := by
  let E := EuclideanSpace ℝ (Fin d)
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hX : MeasurableSet {q : Ω × E | q.2 ∈ Metric.laguerreCell (N q.1).support (x, h)} :=
    (measurableSet_mem_laguerreCell_support_pair (x, h)).preimage
      ((hN.measurable.comp measurable_fst).prodMk measurable_snd)
  have hphi_m : Measurable (radialPhi d Fmeas h) :=
    measurable_radialPhi_of d Fmeas measurable_const measurable_id
  have hp1_eq : ∫⁻ ω, volume (Metric.laguerreCell (N ω).support (x, h)) ∂P =
      (d : ℝ≥0∞) * ENNReal.ofReal (unitBallVol d) *
        ∫⁻ r in Set.Ioi (0 : ℝ), radialPhi d Fmeas h r * ENNReal.ofReal (r ^ (d - 1)) := by
    rw [lintegral_laguerreCell_eq_lintegral_radialPhi hF0 hN x h,
      lintegral_comp_norm_one hphi_m, ← lintegral_indicator measurableSet_Ioi]
    congr 2; ext1 r; by_cases hr : r ∈ Set.Ioi (0 : ℝ) <;> simp [posPowWeight, hr]
  have hpart1 : ∫⁻ ω, volume (Metric.laguerreCell (N ω).support (x, h)) ^ p ∂P ≤
      (p : ℝ≥0∞) * d * (ENNReal.ofReal (unitBallVol d)) ^ p *
        ∫⁻ r in Set.Ioi (0 : ℝ), radialPhi d Fmeas h r * ENNReal.ofReal (r ^ (p * d - 1)) := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hp)
    rw [ennreal_robbins_moment (P := P) (fun ω ↦ Metric.laguerreCell (N ω).support (x, h)) hX
      (q + 1), ← (measurePreserving_add_left (volume : Measure (Fin (q + 1) → E))
        (fun _ : Fin (q + 1) ↦ x)).lintegral_comp_emb
        (MeasurableEquiv.addLeft (fun _ : Fin (q + 1) ↦ x)).measurableEmbedding]
    let term (k : Fin (q + 1)) (u : Fin (q + 1) → E) : ℝ≥0∞ :=
      {u : Fin (q + 1) → E | ∀ j, ‖u j‖ ≤ ‖u k‖}.indicator
        (fun u ↦ radialPhi d Fmeas h ‖u k‖) u
    have hm_term (k : Fin (q + 1)) : Measurable (term k) := by
      have hSk : MeasurableSet {u : Fin (q + 1) → E | ∀ j, ‖u j‖ ≤ ‖u k‖} := by
        rw [show {u : Fin (q + 1) → E | ∀ j, ‖u j‖ ≤ ‖u k‖} =
            ⋂ j : Fin (q + 1), {u | ‖u j‖ ≤ ‖u k‖} by ext; simp]
        exact MeasurableSet.iInter fun j ↦ measurableSet_le
          (measurable_norm.comp (measurable_pi_apply j))
          (measurable_norm.comp (measurable_pi_apply k))
      exact (hphi_m.comp (measurable_norm.comp (measurable_pi_apply k))).indicator hSk
    have hpt (u : Fin (q + 1) → E) :
        P {ω | ∀ i : Fin (q + 1), x + u i ∈ Metric.laguerreCell (N ω).support (x, h)} ≤
          ∑ k : Fin (q + 1), term k u := by
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ ‖u i‖)
      have hmax : ∀ j : Fin (q + 1), ‖u j‖ ≤ ‖u k₀‖ := fun j ↦
        hk₀.symm ▸ Finset.le_sup' (fun i ↦ ‖u i‖) (Finset.mem_univ j)
      refine (measure_mono (Set.ofPred_subset_ofPred.mpr fun ω hω ↦ hω k₀)).trans ?_
      rw [ennreal_point_inclusion_probability hF0 hN x (u k₀) h]
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ k₀))
      dsimp only [term]; rw [indicator_of_mem hmax, radialPhi_def, kernInt_def]
    have hterm_eq (k : Fin (q + 1)) :
        ∫⁻ u : Fin (q + 1) → E, term k u =
          (d : ℝ≥0∞) * (ENNReal.ofReal (unitBallVol d)) ^ (q + 1) *
            ∫⁻ r in Set.Ioi (0 : ℝ),
              radialPhi d Fmeas h r * ENNReal.ofReal (r ^ ((q + 1) * d - 1)) := by
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) ↦ E) k).symm
      have hmp : MeasurePreserving e
          ((volume : Measure E).prod (volume : Measure (Fin q → E))) volume := by
        simp_rw [volume_pi]
        exact (measurePreserving_piFinSuccAbove (fun _ : Fin (q + 1) ↦ (volume : Measure E)) k).symm
      rw [← hmp.lintegral_comp_emb e.measurableEmbedding,
        lintegral_prod (fun a ↦ term k (e a)) ((hm_term k).comp e.measurable).aemeasurable]
      have hinner (v : E) :
          ∫⁻ w : Fin q → E, term k (e (v, w)) =
            (ENNReal.ofReal (unitBallVol d)) ^ q * ENNReal.ofReal (‖v‖ ^ (q * d)) *
              radialPhi d Fmeas h ‖v‖ := by
        let B : Set (Fin q → E) := Set.univ.pi fun _ ↦ Metric.closedBall 0 ‖v‖
        have heq_w : (fun w : Fin q → E ↦ term k (e (v, w))) =
            B.indicator (fun _ ↦ radialPhi d Fmeas h ‖v‖) := by
          ext w; dsimp only [term]
          have hmem : (∀ i : Fin (q + 1), ‖e (v, w) i‖ ≤ ‖e (v, w) k‖) ↔ w ∈ B := by
            rw [Fin.forall_iff_succAbove k]
            simp [e, B, MeasurableEquiv.piFinSuccAbove_symm_apply, Metric.mem_closedBall]
          by_cases hw : w ∈ B
          · rw [indicator_of_mem (hmem.mpr hw), indicator_of_mem hw]
            simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          · rw [indicator_of_notMem (mt hmem.mp hw), indicator_of_notMem hw]
        rw [heq_w, lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall),
          setLIntegral_const, volume_pi, Measure.pi_pi]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          volume_closedBall_eq_unitBallVol _ (norm_nonneg v),
          ENNReal.ofReal_mul (unitBallVol_pos d).le, mul_pow,
          ← ENNReal.ofReal_pow (pow_nonneg (norm_nonneg v) d), ← pow_mul, mul_comm d q]
        ring
      simp_rw [hinner]
      let gR : ℝ → ℝ≥0∞ := fun r ↦
        (ENNReal.ofReal (unitBallVol d)) ^ q * ENNReal.ofReal (r ^ (q * d)) * radialPhi d Fmeas h r
      have hgRm : Measurable gR := (measurable_const.mul (by fun_prop)).mul hphi_m
      have hm_rhs : Measurable fun r : ℝ ↦
          radialPhi d Fmeas h r * ENNReal.ofReal (r ^ ((q + 1) * d - 1)) := hphi_m.mul (by fun_prop)
      change ∫⁻ v : E, gR ‖v‖ = _
      rw [lintegral_comp_norm_one hgRm]
      have hint_eq : ∫⁻ r : ℝ, gR r * posPowWeight d r =
          (ENNReal.ofReal (unitBallVol d)) ^ q *
            ∫⁻ r in Set.Ioi (0 : ℝ),
              radialPhi d Fmeas h r * ENNReal.ofReal (r ^ ((q + 1) * d - 1)) := by
        rw [← lintegral_indicator measurableSet_Ioi,
          ← lintegral_const_mul _ (hm_rhs.indicator measurableSet_Ioi)]
        refine lintegral_congr fun r ↦ ?_
        by_cases hr : r ∈ Set.Ioi (0 : ℝ)
        · have hr0 : 0 < r := hr; have hd1 : 1 ≤ d := NeZero.pos d
          have hpow : q * d + (d - 1) = (q + 1) * d - 1 := by rw [add_mul, one_mul]; omega
          simp only [gR, posPowWeight, indicator_of_mem hr]
          rw [mul_assoc (ENNReal.ofReal (unitBallVol d) ^ q),
            mul_assoc (ENNReal.ofReal (unitBallVol d) ^ q)]
          congr 1
          rw [mul_right_comm, ← ENNReal.ofReal_mul (pow_nonneg hr0.le _), ← pow_add, hpow,
            mul_comm]
        · simp [posPowWeight, hr]
      rw [hint_eq]; ring
    calc ∫⁻ u : Fin (q + 1) → E, P {ω | ∀ i : Fin (q + 1),
          (MeasurableEquiv.addLeft (fun _ : Fin (q + 1) ↦ x)) u i ∈
            Metric.laguerreCell (N ω).support (x, h)}
        ≤ ∫⁻ u : Fin (q + 1) → E, ∑ k : Fin (q + 1), term k u := lintegral_mono hpt
      _ = ∑ k : Fin (q + 1), ∫⁻ u : Fin (q + 1) → E, term k u :=
          lintegral_finsetSum _ fun k _ ↦ hm_term k
      _ = _ := by
          simp_rw [hterm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.succ_eq_add_one, ← mul_assoc]
  have hpart2 :
      (p : ℝ≥0∞) * d * (ENNReal.ofReal (unitBallVol d)) ^ p *
        ∫⁻ r in Set.Ioi (0 : ℝ), radialPhi d Fmeas h r * ENNReal.ofReal (r ^ (p * d - 1)) ≤
        ENNReal.ofReal (p.factorial : ℝ) / (Fmeas (Set.Ioc 0 h)) ^ p := by
    by_cases hF0_h : Fmeas (Set.Ioc 0 h) = 0
    · rw [hF0_h, zero_pow (Nat.one_le_iff_ne_zero.mp hp),
        ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))]
      exact le_top
    · have hF_pos : 0 < cdfOfMeasure Fmeas h := by
        rw [cdfOfMeasure_def, Measure.real]
        exact ENNReal.toReal_pos hF0_h
          ((Fmeas.mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
      let c : ℝ := unitBallVol d * cdfOfMeasure Fmeas h
      have hc : 0 < c := mul_pos (unitBallVol_pos d) hF_pos
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp)
      have hbd_r : ∀ r ∈ Set.Ioi (0 : ℝ),
          radialPhi d Fmeas h r * ENNReal.ofReal (r ^ (p * d - 1)) ≤
            ENNReal.ofReal (Real.exp (-c * r ^ (d : ℝ)) *
              r ^ (((((p - 1) : ℕ) : ℝ) + 1) * d - 1)) := fun r hr ↦ by
        have hr0 : (0 : ℝ) < r := hr
        have hphi := radialPhi_le_exp_of_le (d := d) Fmeas (h := h) (r := r) (z := h)
          (by have := sq_nonneg r; linarith)
        have hrpow : (r ^ 2 + h - h) ^ ((d : ℝ) / 2) = r ^ (d : ℝ) := by
          rw [add_sub_cancel_right, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le,
            show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by push_cast; ring]
        have hexp : ((((p - 1 : ℕ) : ℝ) + 1) * (d : ℝ) - 1) = ((p * d - 1 : ℕ) : ℝ) := by
          have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp
          have hpd : 1 ≤ p * d := Nat.mul_pos hp (NeZero.pos d)
          rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, hp1, ← Nat.cast_mul,
            Nat.cast_sub hpd, Nat.cast_one]
        rw [hrpow] at hphi
        refine (mul_le_mul_of_nonneg_right hphi zero_le).trans_eq ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hexp, Real.rpow_natCast r (p * d - 1)]
        congr 3; dsimp only [c]; ring
      calc (p : ℝ≥0∞) * d * (ENNReal.ofReal (unitBallVol d)) ^ p *
            ∫⁻ r in Set.Ioi (0 : ℝ), radialPhi d Fmeas h r * ENNReal.ofReal (r ^ (p * d - 1))
          ≤ (p : ℝ≥0∞) * d * (ENNReal.ofReal (unitBallVol d)) ^ p *
              ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-c * r ^ (d : ℝ)) *
                r ^ (((((p - 1) : ℕ) : ℝ) + 1) * d - 1)) :=
            mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioi hbd_r) zero_le
        _ = (p : ℝ≥0∞) * d * (ENNReal.ofReal (unitBallVol d)) ^ p *
              ENNReal.ofReal (((p - 1).factorial : ℝ) / ((d : ℝ) * c ^ ((p - 1) + 1))) := by
            rw [lintegral_exp_neg_mul_rpow_mul_pow hc hd_pos (p - 1)]
        _ = ENNReal.ofReal (p.factorial : ℝ) / (Fmeas (Set.Ioc 0 h)) ^ p := by
            have hcoef_nn : 0 ≤ (p : ℝ) * d * unitBallVol d ^ p :=
              mul_nonneg (mul_nonneg (Nat.cast_nonneg p) hd_pos.le)
                (pow_nonneg (unitBallVol_pos d).le p)
            rw [← ofReal_radCoef, ← ENNReal.ofReal_mul hcoef_nn,
              ← ennreal_ofReal_cdfOfMeasure Fmeas h,
              ← ENNReal.ofReal_pow (cdfOfMeasure_nonneg Fmeas h),
              ← ENNReal.ofReal_div_of_pos (pow_pos hF_pos p)]
            congr 1
            have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp
            have hfac : (p.factorial : ℝ) = (p : ℝ) * ((p - 1).factorial : ℝ) := by
              conv_lhs => rw [← hp1, Nat.factorial_succ]
              rw [Nat.cast_mul, hp1]
            rw [hp1, hfac]; dsimp only [c]; rw [mul_pow]
            field_simp [hd_pos.ne', (unitBallVol_pos d).ne', hF_pos.ne']
  simp only [radialPhi_def, kernInt_def] at hp1_eq hpart1 hpart2
  exact ⟨fun hp1 ↦ hp1 ▸ hp1_eq, hpart1, hpart2⟩

private lemma radialPhi_eq_ofReal {d : ℕ} [NeZero d] (Fmeas : Measure ℝ)
    [IsFiniteMeasureOnCompacts Fmeas] (h r : ℝ) :
    radialPhi d Fmeas h r = ENNReal.ofReal (Real.exp (-unitBallVol d *
      ∫ t in Set.Ioc 0 (r ^ 2 + h), (r ^ 2 + h - t) ^ ((d : ℝ) / 2) ∂Fmeas)) := by
  let y : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (⟨0, NeZero.pos d⟩ : Fin d) r
  have hint := integrableOn_setA_exponent Fmeas y h
  rw [show ‖y‖ ^ 2 = r ^ 2 by simp [y, PiLp.norm_single]] at hint
  have hkern : kernInt d Fmeas h r = ENNReal.ofReal (∫ t in Set.Ioc 0 (r ^ 2 + h),
      (r ^ 2 + h - t) ^ ((d : ℝ) / 2) ∂Fmeas) := by
    rw [kernInt_def, ← ofReal_integral_eq_lintegral_ofReal hint]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg (sub_nonneg.mpr ht.2) _
  have hnn : 0 ≤ unitBallVol d *
      ∫ t in Set.Ioc 0 (r ^ 2 + h), (r ^ 2 + h - t) ^ ((d : ℝ) / 2) ∂Fmeas :=
    mul_nonneg (unitBallVol_pos d).le
      (setIntegral_nonneg measurableSet_Ioc fun _ ht ↦ Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
  rw [radialPhi_def, hkern, ← ENNReal.ofReal_mul (unitBallVol_pos d).le,
    ofReal_exp_neg hnn, neg_mul]

private lemma I_rad_le_bound {d : ℕ} [NeZero d] {Fmeas : Measure ℝ}
    [IsFiniteMeasureOnCompacts Fmeas] (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 ≤ h →
      ∫⁻ r in Set.Ioi (0 : ℝ),
        radialPhi d Fmeas h r * ENNReal.ofReal (r ^ (p * d - 1)) ≤ ENNReal.ofReal C := by
  obtain ⟨z₀, _, hz₀⟩ := exists_cdfOfMeasure_pos hFpos
  let z : ℝ := max z₀ 2
  have hz2 : 2 ≤ z := le_max_right _ _
  have hz_pos : 0 < cdfOfMeasure Fmeas z :=
    hz₀.trans_le (cdfOfMeasure_mono (le_max_left _ _))
  let c : ℝ := unitBallVol d * cdfOfMeasure Fmeas z
  have hc : 0 < c := mul_pos (unitBallVol_pos d) hz_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let C1 : ℝ := z ^ (p * d)
  let C2 : ℝ := ((2 * p - 1).factorial : ℝ) / ((d / 2) * c ^ (2 * p))
  have hC1 : 0 < C1 := pow_pos (by linarith) _
  have hC2 : 0 < C2 := by positivity
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) z) (Set.Ioi z) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  refine ⟨C1 + C2, add_pos hC1 hC2, fun h hh ↦ ?_⟩
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by linarith : (0 : ℝ) ≤ z),
    Measure.restrict_union hdisj measurableSet_Ioi, lintegral_add_measure,
    ENNReal.ofReal_add hC1.le hC2.le]
  refine add_le_add ?_ ?_
  · calc ∫⁻ r in Set.Ioc (0 : ℝ) z, radialPhi d Fmeas h r * ENNReal.ofReal (r ^ (p * d - 1))
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) z, ENNReal.ofReal (z ^ (p * d - 1)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_
          rw [radialPhi_def]
          exact (mul_le_of_le_one_left zero_le
            (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))).trans
            (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.1.le hr.2 _))
      _ = ENNReal.ofReal C1 := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
            ← ENNReal.ofReal_mul (pow_nonneg (by linarith) _)]
          congr 1; dsimp only [C1]
          rw [← pow_succ, Nat.sub_add_cancel (Nat.mul_pos hp (NeZero.pos d))]
  · have h2 : ∫⁻ r in Set.Ioi z, radialPhi d Fmeas h r * ENNReal.ofReal (r ^ (p * d - 1)) ≤
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-c * r ^ ((d : ℝ) / 2)) *
          r ^ ((((2 * p - 1 : ℕ) : ℝ) + 1) * ((d : ℝ) / 2) - 1)) := by
      refine (setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_).trans
        (lintegral_mono_set (Set.Ioi_subset_Ioi (by linarith)))
      have hr0 : 0 < r := by linarith [show z < r from hr]
      have hr2 : r ≤ r ^ 2 + h - z := by nlinarith [show z < r from hr]
      have hpow_le : c * r ^ ((d : ℝ) / 2) ≤
          unitBallVol d * cdfOfMeasure Fmeas z * (r ^ 2 + h - z) ^ ((d : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr0.le hr2 (by positivity)) hc.le
      have hphi := (radialPhi_le_exp_of_le (d := d) Fmeas (by linarith : 0 ≤ r ^ 2 + h - z)).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (show -unitBallVol d * cdfOfMeasure Fmeas z * (r ^ 2 + h - z) ^ ((d : ℝ) / 2) ≤
            -c * r ^ ((d : ℝ) / 2) by dsimp only [c] at hpow_le; linarith)))
      refine (mul_le_mul_of_nonneg_right hphi zero_le).trans_eq ?_
      have hexp : (((2 * p - 1 : ℕ) : ℝ) + 1) * ((d : ℝ) / 2) - 1 = ((p * d - 1 : ℕ) : ℝ) := by
        have hp1 : 2 * p - 1 + 1 = 2 * p := Nat.sub_add_cancel (by omega)
        have hpd : 1 ≤ p * d := Nat.mul_pos hp (NeZero.pos d)
        rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, hp1, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_sub hpd, Nat.cast_mul, Nat.cast_one]; ring
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hexp, Real.rpow_natCast r (p * d - 1)]
    refine h2.trans_eq ?_
    rw [lintegral_exp_neg_mul_rpow_mul_pow hc (by positivity) (2 * p - 1)]
    congr 1; simp only [C2, show 2 * p - 1 + 1 = 2 * p by omega]

private lemma thm_integrated_second_moment_rad {d : ℕ} [NeZero d] {Fmeas : Measure ℝ}
    [IsFiniteMeasureOnCompacts Fmeas] (hF0 : Fmeas (Set.Iic 0) = 0)
    (hFpos : Fmeas (Set.Ioi 0) ≠ 0) {p : ℕ} (hp : 1 ≤ p) :
    ∃ β_rad : ℝ, 0 < β_rad ∧
      ∫⁻ h in Set.Ioi (0 : ℝ),
        (p : ℝ≥0∞) * d * (ENNReal.ofReal (unitBallVol d)) ^ p *
          (∫⁻ r in Set.Ioi (0 : ℝ),
            radialPhi d Fmeas h r * ENNReal.ofReal (r ^ (p * d - 1))) ∂Fmeas ≤
        ENNReal.ofReal β_rad := by
  have := isFiniteMeasureOnCompacts_volume_prod (d := d) Fmeas
  have hN₀ := isPoissonRandomMeasure_volume_prod_poissonLaw d Fmeas
  by_cases hp1 : p = 1
  · subst hp1; refine ⟨1, zero_lt_one, ?_⟩
    have hcongr : ∫⁻ h in Set.Ioi (0 : ℝ),
        ((1 : ℕ) : ℝ≥0∞) * d * (ENNReal.ofReal (unitBallVol d)) ^ 1 *
          (∫⁻ r in Set.Ioi (0 : ℝ),
            radialPhi d Fmeas h r * ENNReal.ofReal (r ^ (1 * d - 1))) ∂Fmeas =
        ∫⁻ h in Set.Ioi (0 : ℝ),
          ∫⁻ ω, volume (Metric.laguerreCell (id ω).support
            ((0 : EuclideanSpace ℝ (Fin d)), h))
            ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas).poissonLaw ∂Fmeas := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun (h : ℝ) _ ↦ ?_
      simp only [radialPhi_def, kernInt_def, Nat.cast_one, one_mul, pow_one]
      exact ((ennreal_prop_second_moment_bound hF0 hN₀ 0 h le_rfl).1 rfl).symm
    rw [hcongr, (mean_cell_volume1 hF0 hFpos hN₀ 0).1, ENNReal.ofReal_one]
  · have hp2 : 2 ≤ p := by omega
    obtain ⟨C, hC0, hC⟩ := I_rad_le_bound (d := d) hFpos hp
    obtain ⟨z, _, hz_pos⟩ := exists_cdfOfMeasure_pos hFpos
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    let Fz : ℝ := cdfOfMeasure Fmeas z
    have hFz_pos : 0 < Fz := hz_pos
    have hpre_pos : 0 < (p : ℝ) * d * unitBallVol d ^ p :=
      mul_pos (mul_pos hp_pos hd_pos) (pow_pos (unitBallVol_pos d) p)
    let A : ℝ := (p : ℝ) * d * unitBallVol d ^ p * C
    have hA0 : 0 < A := mul_pos hpre_pos hC0
    let Ih (h : ℝ) : ℝ≥0∞ := (p : ℝ≥0∞) * d * (ENNReal.ofReal (unitBallVol d)) ^ p *
      ∫⁻ r in Set.Ioi (0 : ℝ), radialPhi d Fmeas h r * ENNReal.ofReal (r ^ (p * d - 1))
    let S₀ : Set ℝ := {h ∈ Set.Ioi (0 : ℝ) | cdfOfMeasure Fmeas h < Fz}
    let S (k : ℕ) : Set ℝ := {h ∈ Set.Ioi (0 : ℝ) |
      2 ^ k * Fz ≤ cdfOfMeasure Fmeas h ∧ cdfOfMeasure Fmeas h < 2 ^ (k + 1) * Fz}
    have hS0m : MeasurableSet S₀ :=
      measurableSet_Ioi.inter (measurableSet_Iio.preimage (measurable_cdfOfMeasure Fmeas))
    have hSm (k : ℕ) : MeasurableSet (S k) := measurableSet_Ioi.inter
      ((measurableSet_Ici.preimage (measurable_cdfOfMeasure Fmeas)).inter
        (measurableSet_Iio.preimage (measurable_cdfOfMeasure Fmeas)))
    have hpt (h : ℝ) (hh : h ∈ Set.Ioi (0 : ℝ)) : Ih h ≤
        S₀.indicator (fun _ ↦ ENNReal.ofReal A) h + ∑' k : ℕ, (S k).indicator
          (fun _ ↦ ENNReal.ofReal ((p.factorial : ℝ) / (2 ^ k * Fz) ^ p)) h := by
      by_cases hlt : cdfOfMeasure Fmeas h < Fz
      · rw [indicator_of_mem (s := S₀) ⟨hh, hlt⟩]
        refine le_add_of_le_of_nonneg ?_ zero_le
        dsimp only [Ih, A]; rw [ENNReal.ofReal_mul hpre_pos.le, ofReal_radCoef]
        exact mul_le_mul_of_nonneg_left (hC h hh.le) zero_le
      · have hge : Fz ≤ cdfOfMeasure Fmeas h := not_lt.mp hlt
        obtain ⟨n0, hn0⟩ := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const
          hFz_pos |>.eventually_gt_atTop (cdfOfMeasure Fmeas h)).exists
        have hex : ∃ n : ℕ, cdfOfMeasure Fmeas h < 2 ^ n * Fz := ⟨n0, hn0⟩
        classical
        have hn_pos : 1 ≤ Nat.find hex := by
          by_contra! h0; have hs := Nat.find_spec hex
          rw [Nat.lt_one_iff.mp h0, pow_zero, one_mul] at hs; linarith
        let k := Nat.find hex - 1
        have hk_ge : 2 ^ k * Fz ≤ cdfOfMeasure Fmeas h :=
          not_lt.mp (Nat.find_min hex (by omega))
        have hk_mem : h ∈ S k := ⟨hh, hk_ge, (Nat.sub_add_cancel hn_pos) ▸ Nat.find_spec hex⟩
        refine le_trans ?_ (le_add_of_nonneg_of_le zero_le (le_tsum (fun m ↦ (S m).indicator
          (fun _ ↦ ENNReal.ofReal ((p.factorial : ℝ) / (2 ^ m * Fz) ^ p)) h) k))
        rw [indicator_of_mem hk_mem]
        have henn_bd := (ennreal_prop_second_moment_bound hF0 hN₀ 0 h hp).2.2
        simp only [← radialPhi_def, ← kernInt_def] at henn_bd
        refine henn_bd.trans ?_
        rw [← ennreal_ofReal_cdfOfMeasure Fmeas h,
          ← ENNReal.ofReal_pow (cdfOfMeasure_nonneg Fmeas h),
          ← ENNReal.ofReal_div_of_pos (pow_pos (lt_of_lt_of_le (by positivity) hk_ge) p)]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity)
          (pow_pos (by positivity) p) (pow_le_pow_left₀ (by positivity) hk_ge p))
    let B₀ : ℝ := A * Fz + 4 * (p.factorial : ℝ) / Fz ^ (p - 1)
    refine ⟨B₀, by positivity, ?_⟩
    change ∫⁻ h in Set.Ioi (0 : ℝ), Ih h ∂Fmeas ≤ ENNReal.ofReal B₀
    have hsum_bd : ∫⁻ h in Set.Ioi (0 : ℝ), Ih h ∂Fmeas ≤ ENNReal.ofReal (A * Fz) + ∑' k : ℕ,
        ENNReal.ofReal (2 * (p.factorial : ℝ) / Fz ^ (p - 1)) * (2⁻¹ : ℝ≥0∞) ^ k := by
      refine (setLIntegral_mono' measurableSet_Ioi hpt).trans ?_
      rw [lintegral_add_left (measurable_const.indicator hS0m),
        lintegral_tsum fun k ↦ (measurable_const.indicator (hSm k)).aemeasurable]
      refine add_le_add ?_ (tsum_le_tsum fun k ↦ ?_)
      · refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
        rw [lintegral_indicator hS0m, setLIntegral_const, ENNReal.ofReal_mul hA0.le]
        exact mul_le_mul_of_nonneg_left (measure_cdfOfMeasure_lt_le Fmeas Fz) zero_le
      · refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
        rw [lintegral_indicator (hSm k), setLIntegral_const]
        have hm_le := (measure_mono (s := S k)
          (t := {h ∈ Set.Ioi (0 : ℝ) | cdfOfMeasure Fmeas h < 2 ^ (k + 1) * Fz})
          fun _ hx ↦ ⟨hx.1, hx.2.2⟩).trans (measure_cdfOfMeasure_lt_le Fmeas _)
        refine (mul_le_mul_of_nonneg_left hm_le zero_le).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity),
          show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ by
            rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat],
          ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp
        have hhalf : (2⁻¹ : ℝ) ^ (k * (p - 1)) ≤ (2⁻¹ : ℝ) ^ k :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_right k (by omega))
        have h_eq : (p.factorial : ℝ) / (2 ^ k * Fz) ^ p * (2 ^ (k + 1) * Fz) =
            2 * (p.factorial : ℝ) / Fz ^ (p - 1) * (2⁻¹ : ℝ) ^ (k * (p - 1)) := by
          have hp_eq : Fz ^ p = Fz ^ (p - 1) * Fz := by rw [← pow_succ, hp1]
          have hk_eq : (2 ^ k : ℝ) ^ p = (2 ^ (k * (p - 1)) : ℝ) * 2 ^ k := by
            rw [← pow_mul, ← pow_add, ← Nat.mul_succ, Nat.succ_eq_add_one, hp1]
          rw [mul_pow, hp_eq, hk_eq, pow_succ (2 : ℝ) k, inv_pow]
          have hFz_ne : Fz ≠ 0 := hFz_pos.ne'
          field_simp [hFz_ne]
        rw [h_eq]; exact mul_le_mul_of_nonneg_left hhalf (by positivity)
    refine hsum_bd.trans_eq ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
      show (1 - (2⁻¹ : ℝ≥0∞))⁻¹ = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg hA0.le hFz_pos.le) (by positivity)]
    congr 1; dsimp only [B₀]; ring

/-- Proposition 1 (`main.tex:697–703`): real cell-volume `p`-th moment bounds (`1 ≤ p`, `0 ≤ h`).
-/
theorem prop_second_moment_bound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas] (hF0 : Fmeas (Set.Iic 0) = 0)
    (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    (x : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 ≤ h) {p : ℕ} (hp : 1 ≤ p) :
    Integrable (fun ω ↦ cellVol (N ω) (x, h) ^ p) P ∧
      IntegrableOn (fun r ↦ Real.exp (-unitBallVol d *
        ∫ t in Set.Ioc 0 (r ^ 2 + h), (r ^ 2 + h - t) ^ ((d : ℝ) / 2) ∂Fmeas) *
        r ^ (p * d - 1)) (Set.Ioi (0 : ℝ)) volume ∧
      (p = 1 → ∫ ω, cellVol (N ω) (x, h) ∂P = (d : ℝ) * unitBallVol d *
        ∫ r in Set.Ioi (0 : ℝ), Real.exp (-unitBallVol d *
          ∫ t in Set.Ioc 0 (r ^ 2 + h), (r ^ 2 + h - t) ^ ((d : ℝ) / 2) ∂Fmeas) *
          r ^ (d - 1)) ∧
      ∫ ω, cellVol (N ω) (x, h) ^ p ∂P ≤ (p : ℝ) * d * unitBallVol d ^ p *
        ∫ r in Set.Ioi (0 : ℝ), Real.exp (-unitBallVol d *
          ∫ t in Set.Ioc 0 (r ^ 2 + h), (r ^ 2 + h - t) ^ ((d : ℝ) / 2) ∂Fmeas) *
          r ^ (p * d - 1) ∧
      (0 < cdfOfMeasure Fmeas h →
        (p : ℝ) * d * unitBallVol d ^ p * ∫ r in Set.Ioi (0 : ℝ),
          Real.exp (-unitBallVol d *
            ∫ t in Set.Ioc 0 (r ^ 2 + h), (r ^ 2 + h - t) ^ ((d : ℝ) / 2) ∂Fmeas) *
            r ^ (p * d - 1) ≤ (p.factorial : ℝ) / cdfOfMeasure Fmeas h ^ p) := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp)
  let f : ℝ → ℝ≥0∞ := fun r ↦ radialPhi d Fmeas h r * ENNReal.ofReal (r ^ (p * d - 1))
  let fr : ℝ → ℝ := fun r ↦ Real.exp (-unitBallVol d *
    ∫ t in Set.Ioc 0 (r ^ 2 + h), (r ^ 2 + h - t) ^ ((d : ℝ) / 2) ∂Fmeas) * r ^ (p * d - 1)
  have hf_m : Measurable f :=
    (measurable_radialPhi_of d Fmeas measurable_const measurable_id).mul (by fun_prop)
  obtain ⟨C, _, hC⟩ := I_rad_le_bound (d := d) hFpos hp
  have hf_fin : ∫⁻ r in Set.Ioi (0 : ℝ), f r < ∞ := (hC h hh).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨_, hint_f, hid_f⟩ := ae_integrable_toReal_of_lintegral_lt_top hf_m hf_fin
  have hae_fr : (fun r ↦ (f r).toReal) =ᵐ[volume.restrict (Set.Ioi 0)] fr := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    dsimp only [f, fr]; rw [radialPhi_eq_ofReal, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  have hid_fr : ∫ r in Set.Ioi (0 : ℝ), fr r = (∫⁻ r in Set.Ioi (0 : ℝ), f r).toReal := by
    rw [← integral_congr_ae hae_fr, hid_f]
  let g : Ω → ℝ≥0∞ := fun ω ↦ volume (Metric.laguerreCell (N ω).support (x, h)) ^ p
  have hg_m : Measurable g := ((measurable_volume_laguerreCell_support d).comp
    (hN.measurable.prodMk measurable_const)).pow_const p
  have ⟨henn1, henn2, henn3⟩ := ennreal_prop_second_moment_bound hF0 hN x h hp
  simp only [← radialPhi_def, ← kernInt_def] at henn1 henn2 henn3
  have hcoef_ne : (p : ℝ≥0∞) * d * (ENNReal.ofReal (unitBallVol d)) ^ p ≠ ∞ := by
    rw [← ofReal_radCoef]; exact ENNReal.ofReal_ne_top
  have hg_fin : ∫⁻ ω, g ω ∂P < ∞ := by
    have henn2' : ∫⁻ ω, g ω ∂P ≤ (p : ℝ≥0∞) * d * (ENNReal.ofReal (unitBallVol d)) ^ p *
        ∫⁻ r in Set.Ioi (0 : ℝ), f r := henn2
    exact henn2'.trans_lt (ENNReal.mul_lt_top hcoef_ne.lt_top hf_fin)
  obtain ⟨_, hint_g, hid_g⟩ := ae_integrable_toReal_of_lintegral_lt_top hg_m hg_fin
  have hg_eq : (fun ω ↦ cellVol (N ω) (x, h) ^ p) = fun ω ↦ (g ω).toReal :=
    funext fun ω ↦ by simp only [g, cellVol_def, Measure.real, ENNReal.toReal_pow]
  rw [← hg_eq] at hint_g hid_g
  have hcoef : ((p : ℝ≥0∞) * d * (ENNReal.ofReal (unitBallVol d)) ^ p).toReal =
      (p : ℝ) * d * unitBallVol d ^ p := by
    rw [← ofReal_radCoef, ENNReal.toReal_ofReal
      (mul_nonneg (mul_nonneg hp_pos.le hd_pos.le) (pow_nonneg (unitBallVol_pos d).le p))]
  refine ⟨hint_g, hint_f.congr hae_fr, fun hp1 ↦ ?_, ?_, fun hF_pos ↦ ?_⟩
  · subst hp1
    simp only [Nat.cast_one, one_mul, pow_one, f, fr] at hid_g hid_fr hcoef hcoef_ne hf_fin henn1
    dsimp only [g] at hid_g
    simp only [pow_one] at hid_g
    have henn1' : ∫⁻ ω, volume (Metric.laguerreCell (N ω).support (x, h)) ∂P =
        (d : ℝ≥0∞) * ENNReal.ofReal (unitBallVol d) *
          ∫⁻ r in Set.Ioi (0 : ℝ), radialPhi d Fmeas h r * ENNReal.ofReal (r ^ (d - 1)) :=
      henn1 trivial
    rw [hid_g, hid_fr, ← hcoef, ← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal henn1'
  · have henn2' : ∫⁻ ω, g ω ∂P ≤ (p : ℝ≥0∞) * d * (ENNReal.ofReal (unitBallVol d)) ^ p *
        ∫⁻ r in Set.Ioi (0 : ℝ), f r := henn2
    rw [hid_g, hid_fr, ← hcoef, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hcoef_ne hf_fin.ne) henn2'
  · have hden_ne : (Fmeas (Set.Ioc 0 h)) ^ p ≠ 0 := by
      rw [← ennreal_ofReal_cdfOfMeasure Fmeas h, ← ENNReal.ofReal_pow hF_pos.le]
      exact ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hF_pos p)
    have henn3' : (p : ℝ≥0∞) * d * (ENNReal.ofReal (unitBallVol d)) ^ p *
        ∫⁻ r in Set.Ioi (0 : ℝ), f r ≤
        ENNReal.ofReal (p.factorial : ℝ) / (Fmeas (Set.Ioc 0 h)) ^ p := henn3
    have hto := ENNReal.toReal_mono (ENNReal.div_ne_top ENNReal.ofReal_ne_top hden_ne) henn3'
    rw [ENNReal.toReal_mul, hcoef, ← hid_fr, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (Nat.cast_nonneg _), ENNReal.toReal_pow, ← Measure.real,
      ← cdfOfMeasure_def] at hto
    exact hto

/-- Lemma 8 (`main.tex:707–709`): uniform upper bound on `p`-th cell volume moments for `h ≥ 0`. -/
theorem lemma_individual_second_moment_finite {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas] (hF0 : Fmeas (Set.Iic 0) = 0)
    (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    (p : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ (x : EuclideanSpace ℝ (Fin d)) (h : ℝ), 0 ≤ h →
      Integrable (fun ω ↦ cellVol (N ω) (x, h) ^ p) P ∧
        ∫⁻ ω, volume (Metric.laguerreCell (N ω).support (x, h)) ^ p ∂P < ENNReal.ofReal α ∧
        ∫ ω, cellVol (N ω) (x, h) ^ p ∂P < α := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · refine ⟨2, by norm_num, fun x h _ ↦ ?_⟩
    simp only [pow_zero, integrable_const, lintegral_const, measure_univ, integral_const,
      smul_eq_mul, mul_one, true_and]
    exact ⟨by norm_num, by norm_num⟩
  · obtain ⟨C, hC0, hC⟩ := I_rad_le_bound (d := d) hFpos hp
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hpre_nn : 0 ≤ (p : ℝ) * d * unitBallVol d ^ p * C :=
      mul_nonneg (mul_nonneg (mul_nonneg hp_pos.le hd_pos.le)
        (pow_nonneg (unitBallVol_pos d).le p)) hC0.le
    let α : ℝ := (p : ℝ) * d * unitBallVol d ^ p * C + 1
    have hα0 : 0 < α := add_pos_of_nonneg_of_pos hpre_nn zero_lt_one
    refine ⟨α, hα0, fun x h hh ↦ ?_⟩
    have hlt : ∫⁻ ω, volume (Metric.laguerreCell (N ω).support (x, h)) ^ p ∂P ≤
        ENNReal.ofReal ((p : ℝ) * d * unitBallVol d ^ p * C) := by
      have henn2 := (ennreal_prop_second_moment_bound hF0 hN x h hp).2.1
      simp only [← radialPhi_def, ← kernInt_def] at henn2
      refine henn2.trans ?_
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hp_pos.le hd_pos.le)
        (pow_nonneg (unitBallVol_pos d).le p)), ofReal_radCoef]
      exact mul_le_mul_of_nonneg_left (hC h hh) zero_le
    have hlt_strict := hlt.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hα0).mpr (lt_add_one _))
    have hm : Measurable fun ω ↦ volume (Metric.laguerreCell (N ω).support (x, h)) ^ p :=
      ((measurable_volume_laguerreCell_support d).comp
        (hN.measurable.prodMk measurable_const)).pow_const p
    obtain ⟨_, _, hid⟩ := ae_integrable_toReal_of_lintegral_lt_top hm
      (lt_trans hlt_strict ENNReal.ofReal_lt_top)
    have hreal : (fun ω ↦ cellVol (N ω) (x, h) ^ p) =
        fun ω ↦ (volume (Metric.laguerreCell (N ω).support (x, h)) ^ p).toReal :=
      funext fun ω ↦ by simp only [cellVol_def, Measure.real, ENNReal.toReal_pow]
    refine ⟨(prop_second_moment_bound hF0 hFpos hN x hh hp).1, hlt_strict, ?_⟩
    rw [hreal, hid, ← ENNReal.toReal_ofReal hα0.le]
    exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt_strict

/-- Theorem 5 (`main.tex:711–714`): uniform bound on the `Fmeas`-integrated `p`-th cell-volume
moment (`1 ≤ p`). -/
theorem thm_integrated_second_moment {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas] (hF0 : Fmeas (Set.Iic 0) = 0)
    (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ β : ℝ, 0 < β ∧ ∀ x : EuclideanSpace ℝ (Fin d),
      ∫⁻ h in Set.Ioi (0 : ℝ),
          ∫⁻ ω, volume (Metric.laguerreCell (N ω).support (x, h)) ^ p ∂P ∂Fmeas ≤
        ENNReal.ofReal β ∧
      IntegrableOn (fun h ↦ ∫ ω, cellVol (N ω) (x, h) ^ p ∂P) (Set.Ioi (0 : ℝ)) Fmeas ∧
      ∫ h in Set.Ioi (0 : ℝ), ∫ ω, cellVol (N ω) (x, h) ^ p ∂P ∂Fmeas ≤ β := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  obtain ⟨β, hβ0, hβ⟩ := thm_integrated_second_moment_rad (d := d) hF0 hFpos hp
  refine ⟨β, hβ0, fun x ↦ ?_⟩
  let G : ℝ → ℝ≥0∞ := fun h ↦ ∫⁻ ω, volume (Metric.laguerreCell (N ω).support (x, h)) ^ p ∂P
  have hG_m : Measurable G := (((measurable_volume_laguerreCell_support d).comp
    ((hN.measurable.comp measurable_snd).prodMk
      (measurable_const.prodMk measurable_fst))).pow_const p).lintegral_prod_right'
  have henn : ∫⁻ h in Set.Ioi (0 : ℝ), G h ∂Fmeas ≤ ENNReal.ofReal β := by
    have hpt : ∀ h ∈ Set.Ioi (0 : ℝ), G h ≤ (p : ℝ≥0∞) * d * (ENNReal.ofReal (unitBallVol d)) ^ p *
        ∫⁻ r in Set.Ioi (0 : ℝ), radialPhi d Fmeas h r * ENNReal.ofReal (r ^ (p * d - 1)) :=
      fun h _ ↦ by
        have hbd := (ennreal_prop_second_moment_bound hF0 hN x h hp).2.1
        simpa only [← radialPhi_def, ← kernInt_def] using hbd
    exact (setLIntegral_mono' measurableSet_Ioi hpt).trans hβ
  have hfin : ∫⁻ h in Set.Ioi (0 : ℝ), G h ∂Fmeas < ∞ := henn.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨_, hintG, hidG⟩ := ae_integrable_toReal_of_lintegral_lt_top hG_m hfin
  have hae : (fun h ↦ ∫ ω, cellVol (N ω) (x, h) ^ p ∂P) =ᵐ[Fmeas.restrict (Set.Ioi 0)]
      fun h ↦ (G h).toReal := by
    filter_upwards [ae_lt_top hG_m hfin.ne] with h hh
    have hm_ω : Measurable fun ω ↦ volume (Metric.laguerreCell (N ω).support (x, h)) ^ p :=
      ((measurable_volume_laguerreCell_support d).comp
        (hN.measurable.prodMk measurable_const)).pow_const p
    obtain ⟨_, _, hω_eq⟩ := ae_integrable_toReal_of_lintegral_lt_top hm_ω hh
    simpa only [cellVol_def, Measure.real, ENNReal.toReal_pow] using hω_eq
  refine ⟨henn, hintG.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, hidG, ← ENNReal.toReal_ofReal hβ0.le]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top henn

/-- Finiteness of `(p - 1) * d`-th moments of `pFENN` (`1 ≤ p`), used for Lemma 2 (`main.tex:1011`).
-/
theorem lintegral_norm_pow_mul_pFENN_lt_top {d : ℕ} [NeZero d] {Fmeas : Measure ℝ}
    [IsFiniteMeasureOnCompacts Fmeas] (hF0 : Fmeas (Set.Iic 0) = 0)
    (hFpos : Fmeas (Set.Ioi 0) ≠ 0) {p : ℕ} (hp : 1 ≤ p) :
    ∫⁻ y : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖y‖ ^ ((p - 1) * d)) * pFENN d Fmeas y < ∞ := by
  obtain ⟨β, _, hβ⟩ := thm_integrated_second_moment_rad (d := d) hF0 hFpos hp
  have hPhi_m : Measurable fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ENNReal.ofReal (‖q.1‖ ^ ((p - 1) * d)) * radialPhi d Fmeas q.2 ‖q.1‖ :=
    ((by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (‖y‖ ^ ((p - 1) * d))).comp measurable_fst).mul
      (measurable_radialPhi_of d Fmeas measurable_snd (measurable_norm.comp measurable_fst))
  have hrew : ∫⁻ y : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖y‖ ^ ((p - 1) * d)) * pFENN d Fmeas y =
      ∫⁻ h in Set.Ioi (0 : ℝ), (d : ℝ≥0∞) * ENNReal.ofReal (unitBallVol d) *
        (∫⁻ r in Set.Ioi (0 : ℝ), radialPhi d Fmeas h r * ENNReal.ofReal (r ^ (p * d - 1)))
        ∂Fmeas := by
    rw [lintegral_congr fun y ↦ by
        rw [pFENN_eq_lintegral_radialPhi,
          ← lintegral_const_mul (f := fun h ↦ radialPhi d Fmeas h ‖y‖)
            _ (measurable_radialPhi_of d Fmeas measurable_id measurable_const)],
      lintegral_lintegral_swap hPhi_m.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun h _ ↦ ?_
    have hg : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ ((p - 1) * d)) * radialPhi d Fmeas h r :=
      (by fun_prop : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ ((p - 1) * d))).mul
        (measurable_radialPhi_of d Fmeas measurable_const measurable_id)
    rw [show (∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (‖y‖ ^ ((p - 1) * d)) *
        radialPhi d Fmeas h ‖y‖) = ∫⁻ y : EuclideanSpace ℝ (Fin d),
        (fun r ↦ ENNReal.ofReal (r ^ ((p - 1) * d)) * radialPhi d Fmeas h r) ‖y‖ from rfl,
      lintegral_comp_norm_one hg, ← lintegral_indicator measurableSet_Ioi]
    congr 2; ext1 r; by_cases hr : r ∈ Set.Ioi (0 : ℝ)
    · simp only [posPowWeight, indicator_of_mem hr]
      have hpow : (p - 1) * d + (d - 1) = p * d - 1 := by
        have := Nat.le_mul_of_pos_left d hp; have := Nat.sub_mul p 1 d; have := NeZero.pos d; omega
      rw [mul_assoc, mul_comm (radialPhi d Fmeas h r), ← mul_assoc,
        ← ENNReal.ofReal_mul (pow_nonneg hr.le _), ← pow_add, hpow, mul_comm]
    · simp [posPowWeight, hr]
  let c : ℝ≥0∞ := (p : ℝ≥0∞) * (ENNReal.ofReal (unitBallVol d)) ^ (p - 1)
  have hmul_le : c * ∫⁻ y : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖y‖ ^ ((p - 1) * d)) * pFENN d Fmeas y ≤ ENNReal.ofReal β := by
    rw [hrew, ← lintegral_const_mul' c _ (ENNReal.mul_ne_top (ENNReal.natCast_ne_top p)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
    refine (setLIntegral_mono' measurableSet_Ioi fun h _ ↦ le_of_eq ?_).trans hβ
    have hp_pow : ENNReal.ofReal (unitBallVol d) ^ (p - 1) * ENNReal.ofReal (unitBallVol d) =
        ENNReal.ofReal (unitBallVol d) ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp]
    dsimp only [c]; rw [← mul_assoc, ← mul_assoc, ← hp_pow]; ring
  by_contra htop; rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr (unitBallVol_pos d))))] at hmul_le
  exact not_lt_of_ge hmul_le ENNReal.ofReal_lt_top

end SecondMomentBounds

end Papers.arxiv_2606_02065
end
