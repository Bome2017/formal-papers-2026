module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harris K. Armeniakos, Petros S. Bithas,
   Konstantinos Maliatsos, Christos Masouros, Athanasios G. Kanatas, "Communication and Sensing
   Coverage of UAV Corridor under Beam Misalignment Error", arXiv:2610.01368 (v1),
   https://arxiv.org/abs/2610.01368. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2610_01368.Defs
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Formal Counterexamples to Compiled Typographical Discrepancies

This module formalizes concrete, genuine-carrier counterexamples under the standing parameter
constraints of `JCASParams` (`defaultJCASParams` and `errataProp2WitnessParams`) for three
compiled discrepancies in Armeniakos et al. (`arXiv:2610.01368v1`):

1. **Missing `1 +` in LoS link probability (`paperRawLosProb`, Section II-C)**: omitting the
   leading `1 +` in the Al-Hourani modified sigmoid denominator yields `P_L(w_0) > 1` and
   `P_N(w_0) = 1 - P_L(w_0) < 0` inside the baseline corridor `defaultJCASParams`.
2. **Squared antenna gain and path loss in Lemma 3 (`paperLemma3Laplace`, Section III-B)**:
   squaring `g_{mis}^ε(w_i | w_0)` and `l(w_i)` as in radar sensing disagrees with the true
   conditional Laplace transform of uplink interference `I_c` from eq. (4) on `defaultJCASParams`.
3. **Squared antenna gain and path loss in Proposition 2 (`paperProp2CommCP`, Section III-B)**:
   using the squared-gain/squared-path-loss Laplace transform and `s_0` formula disagrees with the
   true conditional communication coverage probability `P(SIR_c > θ_c | w_0, ε, t)` on a genuine
   `JCASParams` witness (`errataProp2WitnessParams`).
-/

namespace Papers.arxiv_2610_01368

open MeasureTheory ProbabilityTheory

noncomputable section

@[expose] public section

/-- Literal line-of-sight link probability formula printed in Section II-C of `arXiv:2610.01368v1`,
omitting the leading `1 +` in the denominator. -/
def paperRawLosProb (α b : ℝ) (w : Vec3) : ℝ :=
  1 / (α * Real.exp (-b * (elevAngleDeg w - α)))

theorem paperRawLosProb_def (α b : ℝ) (w : Vec3) :
    paperRawLosProb α b w = 1 / (α * Real.exp (-b * (elevAngleDeg w - α))) := rfl

/-- Literal non-line-of-sight link probability `1 - P_L(w)` corresponding to
`paperRawLosProb`. -/
def paperRawNlosProb (α b : ℝ) (w : Vec3) : ℝ := 1 - paperRawLosProb α b w

theorem paperRawNlosProb_def (α b : ℝ) (w : Vec3) :
    paperRawNlosProb α b w = 1 - paperRawLosProb α b w := rfl

/-- Literal conditional Laplace transform formula stated in Lemma 3 of `arXiv:2610.01368v1`,
which squares `g_{mis}^ε(w_i | w_0)` and `l(w_i)`. -/
def paperLemma3Laplace (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (s : ℝ) : ℝ :=
  (∫ w, ∑ t : LinkState,
      (1 + s * misalignedGainAt p ε w w₀ ^ 2 /
        ((nakagamiShape p t : ℝ) * pathLoss p t w ^ (-2 : ℝ))) ^ (-(nakagamiShape p t : ℝ)) *
      linkProb p.α p.b t w ∂corridorMeasure p.L p.R p.h) ^ (p.N - 1)

theorem paperLemma3Laplace_def (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (s : ℝ) :
    paperLemma3Laplace p w₀ ε s =
      (∫ w, ∑ t : LinkState,
          (1 + s * misalignedGainAt p ε w w₀ ^ 2 /
            ((nakagamiShape p t : ℝ) * pathLoss p t w ^ (-2 : ℝ))) ^ (-(nakagamiShape p t : ℝ)) *
          linkProb p.α p.b t w ∂corridorMeasure p.L p.R p.h) ^ (p.N - 1) := rfl

/-- Literal conditional communication coverage probability formula stated in Proposition 2 of
`arXiv:2610.01368v1`, using `paperLemma3Laplace` and squared `g_{mis}^ε(θ_0, φ_0)^2 l^2(w_0)`
in `s_0`. -/
def paperProp2CommCP (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (t : LinkState) (θ_c : ℝ) : ℝ :=
  let s₀ := (nakagamiShape p t : ℝ) * θ_c /
    (misalignedGainAt p ε w₀ w₀ ^ 2 * pathLoss p t w₀ ^ 2)
  ∑ k ∈ Finset.range (nakagamiShape p t),
    (-s₀) ^ k / (k.factorial : ℝ) * iteratedDeriv k (paperLemma3Laplace p w₀ ε) s₀

theorem paperProp2CommCP_def (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) (t : LinkState) (θ_c : ℝ) :
    paperProp2CommCP p w₀ ε t θ_c =
      let s₀ := (nakagamiShape p t : ℝ) * θ_c /
        (misalignedGainAt p ε w₀ w₀ ^ 2 * pathLoss p t w₀ ^ 2)
      ∑ k ∈ Finset.range (nakagamiShape p t),
        (-s₀) ^ k / (k.factorial : ℝ) * iteratedDeriv k (paperLemma3Laplace p w₀ ε) s₀ := rfl

/-- Genuine `JCASParams` witness with two UAV-UEs (`N = 2`), Rayleigh fading (`m_L = m_N = 1`),
0 dBi boresight normalization (`G_max = 0`), and path-loss exponents `α_L = α_N = 2`. -/
def errataProp2WitnessParams : JCASParams :=
  { L := 100, hL := by norm_num, R := 5, hR := by norm_num, h := 100, hh := by norm_num
    N := 2, hN := by norm_num, θ_3dB := Real.pi / 4, hθ3 := by positivity
    φ_3dB := Real.pi / 4, hφ3 := by positivity, SLA := 30, hSLA := by norm_num
    G_max := 0, c := 1 / 10, hc := by norm_num, ρ := 0, hρ := by norm_num
    α := 67309 / 10000, hα := by norm_num, b := 4434 / 10000
    α_L := 2, hαL := by norm_num, α_N := 2, hαN := by norm_num
    m_L := 1, hmL := by norm_num, m_N := 1, hmN := by norm_num, σ_bar := 7 / 10, hσ := by norm_num }

end

/-! ### Counterexample 1: Missing `1 +` in `P_L(w)` (`paperRawLosProb`) -/

/-- Under the baseline suburban parameters `defaultJCASParams`, the literal formula
`paperRawLosProb` exceeds `1` and `paperRawNlosProb` is strictly negative at `w₀ = (1, 0, 100)`
inside the corridor. -/
public theorem paperRawLosProb_gt_one_default :
    ∃ w₀ ∈ corridorSet defaultJCASParams.L defaultJCASParams.R defaultJCASParams.h,
      1 < paperRawLosProb defaultJCASParams.α defaultJCASParams.b w₀ ∧
        paperRawNlosProb defaultJCASParams.α defaultJCASParams.b w₀ < 0 := by
  have hL : defaultJCASParams.L = 100 := rfl; have hR : defaultJCASParams.R = 5 := rfl
  have hh : defaultJCASParams.h = 100 := rfl; have hα : defaultJCASParams.α = 67309 / 10000 := rfl
  have hb : defaultJCASParams.b = 4434 / 10000 := rfl
  refine ⟨(1, 0, 100), by rw [mem_corridorSet_iff, hL, hR, hh]; norm_num, ?_⟩
  have hrad : radialDistXY (1, 0, 100) = 1 := by rw [radialDistXY_def]; norm_num
  have helev : (45 : ℝ) < elevAngleDeg (1, 0, 100) := by
    rw [elevAngleDeg_def, hrad, div_one]
    have harctan : Real.pi / 4 < Real.arctan 100 := by
      rw [← Real.arctan_one]; exact Real.arctan_lt_arctan_iff.mpr (by norm_num)
    have hpi : 0 < Real.pi := Real.pi_pos
    calc (45 : ℝ) = (Real.pi / 4) * (180 / Real.pi) := by field_simp; ring
      _ < Real.arctan 100 * (180 / Real.pi) := mul_lt_mul_of_pos_right harctan (by positivity)
  set x : ℝ := defaultJCASParams.b * (elevAngleDeg (1, 0, 100) - defaultJCASParams.α)
  have hx : (16 : ℝ) < x := by dsimp [x]; rw [hα, hb] at *; linarith
  have hexp_ge : (17 : ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hdp : 0 < defaultJCASParams.α * Real.exp (-x) :=
    mul_pos defaultJCASParams.hα (Real.exp_pos _)
  have hdl : defaultJCASParams.α * Real.exp (-x) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos x), hα]; linarith
  have hlos : 1 < paperRawLosProb defaultJCASParams.α defaultJCASParams.b (1, 0, 100) := by
    rw [paperRawLosProb_def, show -defaultJCASParams.b *
      (elevAngleDeg (1, 0, 100) - defaultJCASParams.α) = -x by dsimp [x]; ring, one_lt_div hdp]
    exact hdl
  exact ⟨hlos, by rw [paperRawNlosProb_def]; linarith⟩

/-! ### Shared Corridor Geometry, Probability Measures & Laplace Identity -/

private def diskSet (R h : ℝ) : Set (ℝ × ℝ) := {q | q.1 ^ 2 + (q.2 - h) ^ 2 ≤ R ^ 2}

private lemma corridorSet_eq_prod (L R h : ℝ) :
    corridorSet L R h = Set.Icc (-L / 2) (L / 2) ×ˢ diskSet R h := by
  ext w; simp [corridorSet_def, diskSet]

private lemma measurableSet_corridorSet (L R h : ℝ) : MeasurableSet (corridorSet L R h) := by
  rw [corridorSet_eq_prod]
  exact measurableSet_Icc.prod (isClosed_le (by fun_prop) continuous_const).measurableSet

private lemma volume_diskSet {R : ℝ} (hR : 0 ≤ R) (h : ℝ) :
    volume (diskSet R h) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  let s : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.planarPoint 0 h
  let sec := EuclideanGeometry.annularSector s 0 R 0 (2 * Real.pi)
  have hpre : EuclideanGeometry.planarMeasurableEquiv.symm ⁻¹' sec = diskSet R h := by
    ext q; simp only [Set.mem_preimage, sec, s, EuclideanGeometry.planarMeasurableEquiv_symm_apply,
      EuclideanGeometry.mem_annularSector_iff, diskSet, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, hdist, _⟩ ↦ ?_, fun hq ↦ ⟨dist_nonneg, ?_, ?_⟩⟩
    · have hsq : dist (EuclideanGeometry.planarPoint q.1 q.2)
          (EuclideanGeometry.planarPoint 0 h) ^ 2 ≤ R ^ 2 := by
        have hd0 := dist_nonneg (x := EuclideanGeometry.planarPoint q.1 q.2)
          (y := EuclideanGeometry.planarPoint 0 h)
        nlinarith
      simp only [EuclideanGeometry.dist_sq_eq, EuclideanGeometry.planarPoint_apply_zero,
        EuclideanGeometry.planarPoint_apply_one] at hsq; linarith
    · simp only [← sq_le_sq₀ dist_nonneg hR, EuclideanGeometry.dist_sq_eq,
        EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]; linarith
    · rw [show Real.cos (2 * Real.pi / 2) = -1 by ring_nf; exact Real.cos_pi, mul_neg_one]
      have habs := abs_real_inner_le_norm (EuclideanGeometry.unitDir 0)
        (EuclideanGeometry.planarPoint q.1 q.2 - EuclideanGeometry.planarPoint 0 h)
      rw [EuclideanGeometry.norm_unitDir, one_mul] at habs; exact neg_le_of_abs_le habs
  have hvol_eq : volume sec = (volume.prod volume) (diskSet R h) := by
    rw [← hpre, ← EuclideanGeometry.volume_preserving_planarMeasurableEquiv.symm.measure_preimage
      (EuclideanGeometry.measurableSet_annularSector _ _ _ _ _).nullMeasurableSet]
  rw [Measure.volume_eq_prod ℝ ℝ, ← hvol_eq,
    ← ENNReal.ofReal_toReal (EuclideanGeometry.isCompact_annularSector _ _ _ _ _).measure_ne_top]
  change ENNReal.ofReal (volume.real sec) = _
  rw [EuclideanGeometry.measureReal_annularSector_two_pi s (o := 0) (le_refl 0) hR]; ring_nf

private lemma isProbabilityMeasure_corridorMeasure {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (h : ℝ) :
    IsProbabilityMeasure (corridorMeasure L R h) where
  measure_univ := by
    have hvol : 0 < corridorVolume L R := by rw [corridorVolume_def]; positivity
    rw [corridorMeasure_def, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      corridorSet_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      volume_diskSet hR.le h, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by positivity)]
    rw [show (L / 2 - -L / 2) * (Real.pi * R ^ 2) = corridorVolume L R by
      rw [corridorVolume_def]; ring, inv_mul_cancel₀ hvol.ne', ENNReal.ofReal_one]

private lemma ae_mem_corridorSet (L R h : ℝ) :
    ∀ᵐ w ∂corridorMeasure L R h, w ∈ corridorSet L R h := by
  rw [ae_iff, corridorMeasure_def, smul_apply]
  change ENNReal.ofReal (corridorVolume L R)⁻¹ *
    (volume.restrict (corridorSet L R h)) (corridorSet L R h)ᶜ = 0
  rw [Measure.restrict_apply (measurableSet_corridorSet L R h).compl]; simp

private lemma nakagamiShape_pos (p : JCASParams) (t : LinkState) :
    (0 : ℝ) < (nakagamiShape p t : ℝ) := by
  cases t <;> simp only [nakagamiShape_LoS, nakagamiShape_NLoS, Nat.cast_pos] <;>
    linarith [p.hmL, p.hmN]

private lemma isProbabilityMeasure_unitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := by
    rw [unitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

private lemma isProbabilityMeasure_fadingMeasure (p : JCASParams) (t : LinkState) :
    IsProbabilityMeasure (fadingMeasure p t) := by
  rw [fadingMeasure_def]; exact isProbabilityMeasure_gammaMeasure
    (nakagamiShape_pos p t) (nakagamiShape_pos p t)

private lemma isProbabilityMeasure_fadingPairMeasure (p : JCASParams) :
    IsProbabilityMeasure (fadingPairMeasure p) := by
  rw [fadingPairMeasure_def]; have _ := isProbabilityMeasure_fadingMeasure p .LoS
  have _ := isProbabilityMeasure_fadingMeasure p .NLoS; infer_instance

private lemma isProbabilityMeasure_commInterfererMeasure (p : JCASParams) :
    IsProbabilityMeasure (commInterfererMeasure p) := by
  rw [commInterfererMeasure_def]; have _ := isProbabilityMeasure_corridorMeasure p.hL p.hR p.h
  have _ := isProbabilityMeasure_unitIntervalMeasure
  have _ := isProbabilityMeasure_fadingPairMeasure p; infer_instance

private lemma losProb_pos {α : ℝ} (hα : 0 < α) (b : ℝ) (w : Vec3) : 0 < losProb α b w := by
  rw [losProb_def]; have := mul_pos hα (Real.exp_pos (-b * (elevAngleDeg w - α))); positivity

private lemma losProb_lt_one {α : ℝ} (hα : 0 < α) (b : ℝ) (w : Vec3) : losProb α b w < 1 := by
  rw [losProb_def]; have hpos := mul_pos hα (Real.exp_pos (-b * (elevAngleDeg w - α)))
  rw [div_lt_one (by linarith)]; linarith

private lemma linkProb_pos {α : ℝ} (hα : 0 < α) (b : ℝ) (t : LinkState) (w : Vec3) :
    0 < linkProb α b t w := by
  cases t
  · exact losProb_pos hα b w
  · rw [linkProb_NLoS, nlosProb_def]; linarith [losProb_lt_one hα b w]

private lemma linkProb_le_one {α : ℝ} (hα : 0 < α) (b : ℝ) (t : LinkState) (w : Vec3) :
    linkProb α b t w ≤ 1 := by
  cases t
  · exact (losProb_lt_one hα b w).le
  · rw [linkProb_NLoS, nlosProb_def]; linarith [losProb_pos hα b w]

private lemma misalignedGainAt_pos (p : JCASParams) (ε : ℝ × ℝ) (w w₀ : Vec3) :
    0 < misalignedGainAt p ε w w₀ := by
  rw [misalignedGainAt_def, misalignedAntennaFactor_def, antennaFactor3D_def]
  exact Real.rpow_pos_of_pos (by norm_num) _

private lemma misalignedGainAt_le_rpow_Gmax (p : JCASParams) (ε : ℝ × ℝ) (w w₀ : Vec3) :
    misalignedGainAt p ε w w₀ ≤ (10 : ℝ) ^ (p.G_max / 10) := by
  rw [misalignedGainAt_def, misalignedAntennaFactor_def, antennaFactor3D_def, antennaGain3D_def]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hv : 0 ≤ -antennaGainV p.θ_3dB p.SLA (zenithAngle w) (zenithAngle w₀ + ε.1) := by
    rw [antennaGainV_def, neg_neg]; exact le_min (by positivity) p.hSLA
  have hh : 0 ≤ -antennaGainH p.φ_3dB p.SLA (azimuthAngle w) (azimuthAngle w₀ + ε.2) := by
    rw [antennaGainH_def, neg_neg]; exact le_min (by positivity) p.hSLA
  have hmin := le_min (a := -antennaGainV p.θ_3dB p.SLA (zenithAngle w) (zenithAngle w₀ + ε.1) -
    antennaGainH p.φ_3dB p.SLA (azimuthAngle w) (azimuthAngle w₀ + ε.2)) (b := p.SLA)
    (by linarith) p.hSLA
  linarith

private lemma euclidDist3D_ge_of_mem_corridor {L R h : ℝ} (hR : 0 < R) (hh : R < h) {w : Vec3}
    (hw : w ∈ corridorSet L R h) : h - R ≤ euclidDist3D w := by
  rw [mem_corridorSet_iff] at hw
  have hzy : (w.2.2 - h) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg w.2.1]
  have habs : |w.2.2 - h| ≤ R := by rw [← sq_le_sq₀ (abs_nonneg _) hR.le]; simpa [sq_abs] using hzy
  have hz : h - R ≤ w.2.2 := by linarith [(abs_le.mp habs).1]
  rw [euclidDist3D_def]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg w.1, sq_nonneg w.2.1])

private lemma pathLoss_pos (p : JCASParams) (t : LinkState) {w : Vec3}
    (hw : 0 < euclidDist3D w) : 0 < pathLoss p t w := by
  cases t <;> simp only [pathLoss_LoS, pathLoss_NLoS] <;> exact Real.rpow_pos_of_pos hw _

private lemma pathLoss_nonneg (p : JCASParams) (t : LinkState) (w : Vec3) :
    0 ≤ pathLoss p t w := by
  cases t <;> simp only [pathLoss_LoS, pathLoss_NLoS, euclidDist3D_def] <;>
    exact Real.rpow_nonneg (Real.sqrt_nonneg _) _

private lemma measurable_radialDistXY : Measurable radialDistXY := by
  rw [show radialDistXY = fun w : Vec3 ↦ Real.sqrt (w.1 ^ 2 + w.2.1 ^ 2) from
    funext radialDistXY_def]; fun_prop

private lemma measurable_losProb (α b : ℝ) : Measurable (losProb α b) := by
  have _ := measurable_radialDistXY
  have _ : Measurable Real.arctan := Real.continuous_arctan.measurable
  rw [show losProb α b = fun w : Vec3 ↦
      1 / (1 + α * Real.exp (-b * (Real.arctan (w.2.2 / radialDistXY w) * (180 / Real.pi) - α)))
    from funext fun w ↦ by simp only [losProb_def, elevAngleDeg_def]]; fun_prop

private lemma measurable_linkProb (α b : ℝ) (t : LinkState) : Measurable (linkProb α b t) := by
  cases t
  · exact measurable_losProb α b
  · exact measurable_const.sub (measurable_losProb α b)

private lemma measurable_misalignedGainAt (p : JCASParams) (ε : ℝ × ℝ) (w₀ : Vec3) :
    Measurable (fun w : Vec3 ↦ misalignedGainAt p ε w w₀) := by
  have h : (fun w : Vec3 ↦ misalignedGainAt p ε w w₀) = fun w : Vec3 ↦
      (10 : ℝ) ^ ((p.G_max - min (min (12 * ((Real.arctan (radialDistXY w / w.2.2) -
        (zenithAngle w₀ + ε.1)) / p.θ_3dB) ^ 2) p.SLA +
        min (12 * ((Complex.arg ((w.1 : ℂ) + (w.2.1 : ℂ) * Complex.I) -
          (azimuthAngle w₀ + ε.2)) / p.φ_3dB) ^ 2) p.SLA) p.SLA) / 10) := by
    ext w; simp [misalignedGainAt_def, misalignedAntennaFactor_def, antennaFactor3D_def,
      antennaGain3D_def, antennaGainV_def, antennaGainH_def, zenithAngle_def, azimuthAngle_def,
      Real.arctan2_def]
  rw [h]; have _ := measurable_radialDistXY
  have _ : Measurable Real.arctan := Real.continuous_arctan.measurable; fun_prop

private lemma measurable_pathLoss (p : JCASParams) (t : LinkState) : Measurable (pathLoss p t) := by
  cases t
  · rw [show pathLoss p .LoS = fun w : Vec3 ↦
        Real.sqrt (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2) ^ (-p.α_L)
      from funext fun w ↦ by simp [pathLoss_LoS, euclidDist3D_def]]; fun_prop
  · rw [show pathLoss p .NLoS = fun w : Vec3 ↦
        Real.sqrt (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2) ^ (-p.α_N)
      from funext fun w ↦ by simp [pathLoss_NLoS, euclidDist3D_def]]; fun_prop

private lemma measurable_commInterfTerm (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) :
    Measurable (commInterfTerm p w₀ ε) := by
  have h : commInterfTerm p w₀ ε = fun ξ : CommInterferer ↦
      if ξ.2.1 ≤ losProb p.α p.b ξ.1 then
        misalignedGainAt p ε ξ.1 w₀ * ξ.2.2.1 * pathLoss p .LoS ξ.1
      else misalignedGainAt p ε ξ.1 w₀ * ξ.2.2.2 * pathLoss p .NLoS ξ.1 := by
    ext ξ; simp only [commInterfTerm_def, stateOfMark_def]; split_ifs <;> rfl
  rw [h]; have _ := measurable_misalignedGainAt p ε w₀
  have _ := measurable_pathLoss p .LoS; have _ := measurable_pathLoss p .NLoS
  exact Measurable.ite
    (measurableSet_le measurable_snd.fst ((measurable_losProb p.α p.b).comp measurable_fst))
    (by fun_prop) (by fun_prop)

private lemma ae_commInterfTerm_pos (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ) :
    ∀ᵐ ξ ∂commInterfererMeasure p, 0 < commInterfTerm p w₀ ε ξ := by
  rw [commInterfererMeasure_def]
  have _ := isProbabilityMeasure_corridorMeasure p.hL p.hR p.h
  have _ := isProbabilityMeasure_unitIntervalMeasure
  have _ := isProbabilityMeasure_fadingPairMeasure p
  have hh0 : ∀ᵐ y ∂fadingPairMeasure p, y ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
    rw [fadingPairMeasure_def, fadingMeasure_def, fadingMeasure_def]
    exact TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure
      (a := (nakagamiShape p .LoS : ℝ)) (r := (nakagamiShape p .LoS : ℝ))
      (b := (nakagamiShape p .NLoS : ℝ)) (s := (nakagamiShape p .NLoS : ℝ))
  filter_upwards [TauCeti.ae_of_ae_fst (ν := unitIntervalMeasure.prod (fadingPairMeasure p))
      (ae_mem_corridorSet p.L p.R p.h),
    TauCeti.ae_of_ae_snd (μ := corridorMeasure p.L p.R p.h)
      (TauCeti.ae_of_ae_snd (μ := unitIntervalMeasure) hh0)] with ξ hξw hξh
  rcases Set.mem_prod.mp hξh with ⟨hL, hN⟩; rw [Set.mem_Ioi] at hL hN
  have hdist : 0 < euclidDist3D ξ.1 := by
    have := euclidDist3D_ge_of_mem_corridor p.hR p.hh hξw; linarith [p.hh]
  simp only [commInterfTerm_def, stateOfMark_def]; split_ifs
  · exact mul_pos (mul_pos (misalignedGainAt_pos p ε ξ.1 w₀) hL) (pathLoss_pos p .LoS hdist)
  · exact mul_pos (mul_pos (misalignedGainAt_pos p ε ξ.1 w₀) hN) (pathLoss_pos p .NLoS hdist)

private lemma pi_commInterferer_laplace (p : JCASParams) (w₀ : Vec3) (ε : ℝ × ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    (∫ ξ : Fin (p.N - 1) → CommInterferer,
        Real.exp (-s * ∑ i : Fin (p.N - 1), commInterfTerm p w₀ ε (ξ i))
        ∂Measure.pi fun _ : Fin (p.N - 1) ↦ commInterfererMeasure p) =
      (∫ w, ∑ t : LinkState,
        (1 + s * misalignedGainAt p ε w w₀ * pathLoss p t w / (nakagamiShape p t : ℝ)) ^
          (-(nakagamiShape p t : ℝ)) * linkProb p.α p.b t w ∂corridorMeasure p.L p.R p.h) ^
        (p.N - 1) := by
  have hmL := nakagamiShape_pos p .LoS; have hmN := nakagamiShape_pos p .NLoS
  have _ := isProbabilityMeasure_corridorMeasure p.hL p.hR p.h
  have _ := isProbabilityMeasure_unitIntervalMeasure
  have _ := isProbabilityMeasure_fadingMeasure p .LoS
  have _ := isProbabilityMeasure_fadingMeasure p .NLoS
  have _ := isProbabilityMeasure_fadingPairMeasure p
  have _ := isProbabilityMeasure_commInterfererMeasure p
  have hprod : (fun ξ : Fin (p.N - 1) → CommInterferer ↦
      Real.exp (-s * ∑ i : Fin (p.N - 1), commInterfTerm p w₀ ε (ξ i))) =
      fun ξ ↦ ∏ i : Fin (p.N - 1), Real.exp (-s * commInterfTerm p w₀ ε (ξ i)) := by
    ext ξ; rw [Finset.mul_sum, Real.exp_sum]
  rw [hprod, integral_fintype_prod_eq_pow
    (fun ξ : CommInterferer ↦ Real.exp (-s * commInterfTerm p w₀ ε ξ))
    (ι := Fin (p.N - 1)) (μ := commInterfererMeasure p), Fintype.card_fin]
  congr 1
  have hmeas : Measurable (fun ξ : CommInterferer ↦ Real.exp (-s * commInterfTerm p w₀ ε ξ)) :=
    Real.measurable_exp.comp (measurable_const.mul (measurable_commInterfTerm p w₀ ε))
  have hint : Integrable (fun ξ : CommInterferer ↦
      Real.exp (-s * commInterfTerm p w₀ ε ξ)) (commInterfererMeasure p) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_commInterfTerm_pos p w₀ ε] with ξ hξ
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]; nlinarith
  rw [commInterfererMeasure_def] at hint ⊢; rw [integral_prod _ hint]; congr 1 with w
  have hh0 : ∀ᵐ z ∂fadingPairMeasure p, z ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
    rw [fadingPairMeasure_def, fadingMeasure_def, fadingMeasure_def]
    exact TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure
      (a := (nakagamiShape p .LoS : ℝ)) (r := (nakagamiShape p .LoS : ℝ))
      (b := (nakagamiShape p .NLoS : ℝ)) (s := (nakagamiShape p .NLoS : ℝ))
  have hint_w : Integrable (fun y : ℝ × (ℝ × ℝ) ↦ Real.exp (-s * commInterfTerm p w₀ ε (w, y)))
      (unitIntervalMeasure.prod (fadingPairMeasure p)) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards [TauCeti.ae_of_ae_snd (μ := unitIntervalMeasure) hh0] with y hy
    rcases Set.mem_prod.mp hy with ⟨hL, hN⟩; rw [Set.mem_Ioi] at hL hN
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    have hnn : 0 ≤ commInterfTerm p w₀ ε (w, y) := by
      simp only [commInterfTerm_def, stateOfMark_def]; split_ifs
      · exact mul_nonneg (mul_nonneg (misalignedGainAt_pos p ε w w₀).le hL.le)
          (pathLoss_nonneg p .LoS w)
      · exact mul_nonneg (mul_nonneg (misalignedGainAt_pos p ε w w₀).le hN.le)
          (pathLoss_nonneg p .NLoS w)
    nlinarith
  rw [integral_prod_symm _ hint_w]
  have hinner : ∀ hPair : ℝ × ℝ,
      ∫ u, Real.exp (-s * commInterfTerm p w₀ ε (w, u, hPair)) ∂unitIntervalMeasure =
        losProb p.α p.b w *
            Real.exp ((-s * misalignedGainAt p ε w w₀ * pathLoss p .LoS w) * hPair.1) +
        nlosProb p.α p.b w *
          Real.exp ((-s * misalignedGainAt p ε w w₀ * pathLoss p .NLoS w) * hPair.2) := by
    intro hPair; let q := losProb p.α p.b w
    let cL := Real.exp ((-s * misalignedGainAt p ε w w₀ * pathLoss p .LoS w) * hPair.1)
    let cN := Real.exp ((-s * misalignedGainAt p ε w w₀ * pathLoss p .NLoS w) * hPair.2)
    have heq : (fun u : ℝ ↦ Real.exp (-s * commInterfTerm p w₀ ε (w, u, hPair))) =
        fun u ↦ (Set.Iic q).indicator (fun _ ↦ cL) u + (Set.Ioi q).indicator (fun _ ↦ cN) u := by
      ext u; simp only [commInterfTerm_def, stateOfMark_def, q, cL, cN]
      by_cases hu : u ≤ losProb p.α p.b w
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h), selectFading_LoS,
          Set.indicator_of_mem (Set.mem_Iic.mpr hu),
          Set.indicator_of_notMem (Set.notMem_Ioi.mpr hu), add_zero]; congr 1; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu), selectFading_NLoS,
          Set.indicator_of_notMem (Set.mem_Iic.not.mpr hu),
          Set.indicator_of_mem (lt_of_not_ge hu), zero_add]; congr 1; ring
    rw [heq, integral_add ((integrable_const cL).indicator measurableSet_Iic)
      ((integrable_const cN).indicator measurableSet_Ioi),
      integral_indicator_const cL measurableSet_Iic,
      integral_indicator_const cN measurableSet_Ioi, smul_eq_mul, smul_eq_mul]
    have hq0 := (losProb_pos p.hα p.b w).le; have hq1 := (losProb_lt_one p.hα p.b w).le
    have hcap1 : Set.Iic q ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 q := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0, h1.trans hq1⟩⟩
    have hcap2 : Set.Ioi q ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc q 1 := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hq0.trans h1.le, h2⟩⟩
    rw [Measure.real_def, Measure.real_def, unitIntervalMeasure_def,
      Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Ioi,
      hcap1, hcap2, Real.volume_Icc, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by linarith), nlosProb_def]; dsimp [q, cL, cN]; ring
  simp_rw [hinner]
  let tL := -s * misalignedGainAt p ε w w₀ * pathLoss p .LoS w
  let tN := -s * misalignedGainAt p ε w w₀ * pathLoss p .NLoS w
  have htL : tL ≤ 0 := by
    have := mul_nonneg (mul_nonneg hs (misalignedGainAt_pos p ε w w₀).le)
      (pathLoss_nonneg p .LoS w)
    have : tL = -(s * misalignedGainAt p ε w w₀ * pathLoss p .LoS w) := by dsimp [tL]; ring
    linarith
  have htN : tN ≤ 0 := by
    have := mul_nonneg (mul_nonneg hs (misalignedGainAt_pos p ε w w₀).le)
      (pathLoss_nonneg p .NLoS w)
    have : tN = -(s * misalignedGainAt p ε w w₀ * pathLoss p .NLoS w) := by dsimp [tN]; ring
    linarith
  have hintL : Integrable (fun x : ℝ ↦ Real.exp (tL * x)) (fadingMeasure p .LoS) := by
    rw [fadingMeasure_def]
    exact TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hmL hmL (by linarith)
  have hintN : Integrable (fun x : ℝ ↦ Real.exp (tN * x)) (fadingMeasure p .NLoS) := by
    rw [fadingMeasure_def]
    exact TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hmN hmN (by linarith)
  rw [fadingPairMeasure_def,
    integral_add ((hintL.comp_fst (ν := fadingMeasure p .NLoS)).const_mul _)
    ((hintN.comp_snd (μ := fadingMeasure p .LoS)).const_mul _), integral_const_mul,
    integral_const_mul, integral_prod _ (hintL.comp_fst (ν := fadingMeasure p .NLoS)),
    integral_prod _ (hintN.comp_snd (μ := fadingMeasure p .LoS))]
  simp only [integral_const, probReal_univ, one_smul]
  have hmgfL : ∫ x : ℝ, Real.exp (tL * x) ∂fadingMeasure p .LoS =
      (1 + s * misalignedGainAt p ε w w₀ * pathLoss p .LoS w / (nakagamiShape p .LoS : ℝ)) ^
        (-(nakagamiShape p .LoS : ℝ)) := by
    rw [fadingMeasure_def]
    have h1 := TauCeti.Probability.mgf_id_gammaMeasure hmL hmL (t := tL) (by linarith)
    simp only [mgf, id_eq] at h1; rw [h1]; congr 1; dsimp [tL]; ring
  have hmgfN : ∫ x : ℝ, Real.exp (tN * x) ∂fadingMeasure p .NLoS =
      (1 + s * misalignedGainAt p ε w w₀ * pathLoss p .NLoS w / (nakagamiShape p .NLoS : ℝ)) ^
        (-(nakagamiShape p .NLoS : ℝ)) := by
    rw [fadingMeasure_def]
    have h1 := TauCeti.Probability.mgf_id_gammaMeasure hmN hmN (t := tN) (by linarith)
    simp only [mgf, id_eq] at h1; rw [h1]; congr 1; dsimp [tN]; ring
  rw [hmgfL, hmgfN, Fintype.sum_eq_add .LoS .NLoS (by decide) (by intro t; cases t <;> simp)]
  simp only [linkProb_LoS, linkProb_NLoS]; ring

private lemma corridor_sum_lt (p : JCASParams) {a b : LinkState → Vec3 → ℝ} {e : LinkState → ℝ}
    (hma : ∀ t, Measurable (a t)) (hmb : ∀ t, Measurable (b t))
    (ha0 : ∀ t w, 0 ≤ a t w) (hb0 : ∀ t w, 0 ≤ b t w) (he : ∀ t, e t < 0)
    (hle : ∀ w ∈ corridorSet p.L p.R p.h, ∀ t, b t w ≤ a t w)
    {S : Set Vec3} (hS_cor : S ⊆ corridorSet p.L p.R p.h) (hS_vol : volume S ≠ 0)
    (hlt : ∀ w ∈ S, ∀ t, b t w < a t w) :
    ∫ w, ∑ t : LinkState, (1 + a t w) ^ e t * linkProb p.α p.b t w ∂corridorMeasure p.L p.R p.h <
      ∫ w, ∑ t : LinkState, (1 + b t w) ^ e t * linkProb p.α p.b t w
        ∂corridorMeasure p.L p.R p.h := by
  let μ := corridorMeasure p.L p.R p.h; have _ := isProbabilityMeasure_corridorMeasure p.hL p.hR p.h
  let fT : Vec3 → ℝ := fun w ↦ ∑ t : LinkState, (1 + a t w) ^ e t * linkProb p.α p.b t w
  let fP : Vec3 → ℝ := fun w ↦ ∑ t : LinkState, (1 + b t w) ^ e t * linkProb p.α p.b t w
  have h2 : (∑ _t : LinkState, (1 : ℝ)) = 2 := by
    rw [Fintype.sum_eq_add .LoS .NLoS (by decide) (by intro t; cases t <;> simp)]; norm_num
  have hbd : ∀ c : LinkState → Vec3 → ℝ, (∀ t, Measurable (c t)) → (∀ t w, 0 ≤ c t w) →
      Integrable (fun w ↦ ∑ t : LinkState, (1 + c t w) ^ e t * linkProb p.α p.b t w) μ := by
    intro c hmc hc0
    have hm : Measurable (fun w ↦ ∑ t : LinkState, (1 + c t w) ^ e t * linkProb p.α p.b t w) :=
      Finset.measurable_sum _ fun t _ ↦ by
        have _ := hmc t; have _ := measurable_linkProb p.α p.b t; fun_prop
    refine Integrable.mono' (integrable_const (2 : ℝ)) hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ ?_)
    have hnn : 0 ≤ ∑ t : LinkState, (1 + c t w) ^ e t * linkProb p.α p.b t w :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg
        (Real.rpow_pos_of_pos (by linarith [hc0 t w]) _).le (linkProb_pos p.hα p.b t w).le
    rw [Real.norm_of_nonneg hnn, ← h2]; refine Finset.sum_le_sum fun t _ ↦ ?_
    have hr1 : (1 + c t w) ^ e t ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hc0 t w]) (he t).le
    have hr0 : 0 ≤ (1 + c t w) ^ e t :=
      (Real.rpow_pos_of_pos (by linarith [hc0 t w]) (e t)).le
    nlinarith [linkProb_pos p.hα p.b t w, linkProb_le_one p.hα p.b t w]
  have intT := hbd a hma ha0; have intP := hbd b hmb hb0
  have hpt_lt : ∀ w ∈ S, fT w < fP w := fun w hw ↦ by
    have _ : Nonempty LinkState := ⟨.LoS⟩
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun t _ ↦
      mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_neg (by linarith [hb0 t w])
        (by linarith [hlt w hw t]) (he t)) (linkProb_pos p.hα p.b t w)
  have hdiff_pos : 0 < ∫ w, (fP w - fT w) ∂μ := by
    change 0 < ∫ w, (fP - fT) w ∂μ
    rw [integral_pos_iff_support_of_nonneg_ae _ (intP.sub intT)]
    · refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
      have hsub : S ⊆ Function.support (fun w ↦ (fP - fT) w) := fun w hw ↦ by
        rw [Function.mem_support]; change fP w - fT w ≠ 0; linarith [hpt_lt w hw]
      have hS_null : corridorMeasure p.L p.R p.h S = 0 := measure_mono_null hsub h0
      rw [corridorMeasure_def, smul_apply,
        Measure.restrict_apply' (measurableSet_corridorSet p.L p.R p.h),
        Set.inter_eq_left.mpr hS_cor, smul_eq_mul, mul_eq_zero] at hS_null
      rcases hS_null with hc | hv
      · have hvol : 0 < corridorVolume p.L p.R := by
          rw [corridorVolume_def]; exact mul_pos (mul_pos Real.pi_pos (sq_pos_of_pos p.hR)) p.hL
        exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr hvol)).ne' hc
      · exact hS_vol hv
    · filter_upwards [ae_mem_corridorSet p.L p.R p.h] with w hw
      change 0 ≤ fP w - fT w; have : fT w ≤ fP w := Finset.sum_le_sum fun t _ ↦
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by linarith [hb0 t w])
          (by linarith [hle w hw t]) (he t).le) (linkProb_pos p.hα p.b t w).le
      linarith
  rw [integral_sub intP intT] at hdiff_pos; exact sub_pos.mp hdiff_pos

/-! ### Counterexample 2: Squared Exponents in Lemma 3 (`paperLemma3Laplace`) -/

/-- Under the baseline parameters `defaultJCASParams`, the literal Laplace transform formula in
Lemma 3 (`paperLemma3Laplace`) differs strictly from the true conditional Laplace transform of
aggregate uplink interference `I_c` (eq. (4)) at `w₀ = (0, 0, 100)`, `ε = (0, 0)`, `s = 1`. -/
public theorem lemma3_literal_ne_comm_laplace_default :
    paperLemma3Laplace defaultJCASParams (0, 0, 100) (0, 0) 1 ≠
      ∫ ξ : Fin (defaultJCASParams.N - 1) → CommInterferer,
        Real.exp (-1 * ∑ i : Fin (defaultJCASParams.N - 1),
          commInterfTerm defaultJCASParams (0, 0, 100) (0, 0) (ξ i))
        ∂Measure.pi (fun _ : Fin (defaultJCASParams.N - 1) ↦
          commInterfererMeasure defaultJCASParams) := by
  let p := defaultJCASParams; let w₀ : Vec3 := (0, 0, 100); let ε : ℝ × ℝ := (0, 0)
  rw [paperLemma3Laplace_def, pi_commInterferer_laplace p w₀ ε zero_le_one]
  have hR : p.R = 5 := rfl; have hh : p.h = 100 := rfl; have hG : p.G_max = 8 := rfl
  have hN : p.N = 10 := rfl; have hαL : p.α_L = 21 / 10 := rfl; have hαN : p.α_N = 4 := rfl
  let a : LinkState → Vec3 → ℝ := fun t w ↦
    1 * misalignedGainAt p ε w w₀ * pathLoss p t w / (nakagamiShape p t : ℝ)
  let b : LinkState → Vec3 → ℝ := fun t w ↦
    1 * misalignedGainAt p ε w w₀ ^ 2 / ((nakagamiShape p t : ℝ) * pathLoss p t w ^ (-2 : ℝ))
  have ha0 : ∀ t w, 0 ≤ a t w := fun t w ↦ div_nonneg (mul_nonneg (mul_nonneg zero_le_one
    (misalignedGainAt_pos p ε w w₀).le) (pathLoss_nonneg p t w)) (nakagamiShape_pos p t).le
  have hpt : ∀ w ∈ corridorSet p.L p.R p.h, ∀ t, b t w < a t w := fun w hw t ↦ by
    have hdist : (95 : ℝ) ≤ euclidDist3D w := by
      have := euclidDist3D_ge_of_mem_corridor p.hR p.hh hw; rw [hR, hh] at this; linarith
    have hl_le : pathLoss p t w ≤ (1 / 100 : ℝ) := by
      cases t
      · rw [pathLoss_LoS, hαL]
        calc euclidDist3D w ^ (-(21 / 10 : ℝ)) ≤ (95 : ℝ) ^ (-(21 / 10 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hdist (by norm_num)
          _ ≤ (95 : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ ≤ 1 / 100 := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
              Real.rpow_natCast]; norm_num
      · rw [pathLoss_NLoS, hαN]
        calc euclidDist3D w ^ (-4 : ℝ) ≤ (95 : ℝ) ^ (-4 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hdist (by norm_num)
          _ ≤ 1 / 100 := by
            rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
              Real.rpow_natCast]; norm_num
    have hg_le : misalignedGainAt p ε w w₀ ≤ 10 := by
      calc misalignedGainAt p ε w w₀ ≤ (10 : ℝ) ^ (p.G_max / 10) :=
            misalignedGainAt_le_rpow_Gmax p ε w w₀
        _ ≤ (10 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hG]; norm_num)
        _ = 10 := Real.rpow_one 10
    have hgl_pos := mul_pos (misalignedGainAt_pos p ε w w₀) (pathLoss_pos p t (by linarith))
    have hgl_lt : misalignedGainAt p ε w w₀ * pathLoss p t w < 1 := by
      nlinarith [pathLoss_nonneg p t w]
    have hsq_lt : (misalignedGainAt p ε w w₀ * pathLoss p t w) ^ 2 <
        misalignedGainAt p ε w w₀ * pathLoss p t w := by nlinarith
    have hrew : b t w = (misalignedGainAt p ε w w₀ * pathLoss p t w) ^ 2 /
        (nakagamiShape p t : ℝ) := by
      dsimp [b]; rw [Real.rpow_neg (pathLoss_nonneg p t w), Real.rpow_two]; field_simp
    rw [hrew]; dsimp [a]; rw [one_mul]; exact div_lt_div_of_pos_right hsq_lt (nakagamiShape_pos p t)
  have hint_lt :
      ∫ w, ∑ t : LinkState, (1 + a t w) ^ (-(nakagamiShape p t : ℝ)) * linkProb p.α p.b t w
        ∂corridorMeasure p.L p.R p.h <
      ∫ w, ∑ t : LinkState, (1 + b t w) ^ (-(nakagamiShape p t : ℝ)) * linkProb p.α p.b t w
        ∂corridorMeasure p.L p.R p.h := by
    refine corridor_sum_lt p (fun t ↦ ?_) (fun t ↦ ?_) ha0 (fun t w ↦ ?_)
      (fun t ↦ neg_lt_zero.mpr (nakagamiShape_pos p t)) (fun w hw t ↦ (hpt w hw t).le)
      Set.Subset.rfl ?_ hpt
    · have _ := measurable_misalignedGainAt p ε w₀; have _ := measurable_pathLoss p t; fun_prop
    · have _ := measurable_misalignedGainAt p ε w₀; have _ := measurable_pathLoss p t; fun_prop
    · exact div_nonneg (mul_nonneg zero_le_one (sq_nonneg (misalignedGainAt p ε w w₀)))
        (mul_nonneg (nakagamiShape_pos p t).le (Real.rpow_nonneg (pathLoss_nonneg p t w) _))
    · rw [corridorSet_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        volume_diskSet p.hR.le p.h, ← ENNReal.ofReal_mul (by linarith [p.hL])]
      exact (ENNReal.ofReal_pos.mpr
        (mul_pos (by linarith [p.hL]) (mul_pos Real.pi_pos (sq_pos_of_pos p.hR)))).ne'
  have hint_nn : 0 ≤ ∫ w, ∑ t : LinkState, (1 + a t w) ^ (-(nakagamiShape p t : ℝ)) *
      linkProb p.α p.b t w ∂corridorMeasure p.L p.R p.h :=
    integral_nonneg fun w ↦ Finset.sum_nonneg fun t _ ↦ mul_nonneg
      (Real.rpow_pos_of_pos (by linarith [ha0 t w]) _).le (linkProb_pos p.hα p.b t w).le
  exact (pow_lt_pow_left₀ hint_lt hint_nn (by rw [hN]; decide)).ne'

/-! ### Counterexample 3: Squared Exponents in Proposition 2 (`paperProp2CommCP`) -/

/-- On the genuine parameter witness `errataProp2WitnessParams` (`N = 2`, `m_L = m_N = 1`,
`G_max = 0`, `α_L = α_N = 2`), the literal conditional communication coverage probability formula
in Proposition 2 (`paperProp2CommCP`) differs strictly from the true conditional probability
`P(SIR_c > θ_c | w₀, ε, t)` at `w₀ = (0, 0, 95)`, `ε = (0, 0)`, `t = .LoS`, `θ_c = 1`. -/
public theorem prop2_literal_ne_comm_cp :
    let p := errataProp2WitnessParams; let w₀ : Vec3 := (0, 0, 95); let ε : ℝ × ℝ := (0, 0)
    paperProp2CommCP p w₀ ε .LoS 1 ≠
      ((fadingMeasure p .LoS).prod
          (Measure.pi fun _ : Fin (p.N - 1) ↦ commInterfererMeasure p)).real
        {q : ℝ × (Fin (p.N - 1) → CommInterferer) |
          (1 : ℝ) < misalignedGainAt p ε w₀ w₀ * q.1 * pathLoss p .LoS w₀ /
            ∑ i : Fin (p.N - 1), commInterfTerm p w₀ ε (q.2 i)} := by
  dsimp only; let p := errataProp2WitnessParams; let w₀ : Vec3 := (0, 0, 95)
  let ε : ℝ × ℝ := (0, 0); let μ := corridorMeasure p.L p.R p.h
  have hL : p.L = 100 := rfl; have hR : p.R = 5 := rfl; have hh : p.h = 100 := rfl
  have hG : p.G_max = 0 := rfl; have hαL : p.α_L = 2 := rfl; have hαN : p.α_N = 2 := rfl
  have _ := isProbabilityMeasure_corridorMeasure p.hL p.hR p.h
  have _ := isProbabilityMeasure_fadingMeasure p .LoS
  have _ := isProbabilityMeasure_commInterfererMeasure p
  have hg₀ : misalignedGainAt p ε w₀ w₀ = 1 := by
    simp only [misalignedGainAt_def, misalignedAntennaFactor_def, antennaFactor3D_def,
      antennaGain3D_def, antennaGainV_def, antennaGainH_def, hG, ε, add_zero, sub_self, zero_div,
      sq, mul_zero, min_eq_left p.hSLA, neg_zero, Real.rpow_zero]
  have hl₀ : pathLoss p .LoS w₀ = (95 : ℝ) ^ (-2 : ℝ) := by
    rw [pathLoss_LoS, euclidDist3D_def, hαL]; dsimp [w₀]; norm_num
  let c₀ : ℝ := (95 : ℝ) ^ (2 : ℝ); have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_inv : ((95 : ℝ) ^ (-2 : ℝ))⁻¹ = c₀ := by
    dsimp [c₀]; rw [Real.rpow_neg (by norm_num), inv_inv]
  have hm_cast : ∀ t' : LinkState, (nakagamiShape p t' : ℝ) = 1 := fun t' ↦ by
    cases t' <;> simp [p, errataProp2WitnessParams]
  have hpaper_eq : paperProp2CommCP p w₀ ε .LoS 1 =
      ∫ w, ∑ t' : LinkState,
        (1 + (c₀ * misalignedGainAt p ε w w₀ * pathLoss p t' w) ^ 2) ^ (-1 : ℝ) *
        linkProb p.α p.b t' w ∂μ := by
    rw [paperProp2CommCP_def, show nakagamiShape p .LoS = 1 from rfl, Finset.range_one,
      Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      iteratedDeriv_zero, paperLemma3Laplace_def, show p.N - 1 = 1 from rfl, pow_one, hg₀, hl₀]
    congr 1 with w; congr 1 with t'; rw [hm_cast t', one_mul]; congr 2
    rw [Real.rpow_neg (pathLoss_nonneg p t' w), Real.rpow_two, Real.rpow_neg (by norm_num),
      Real.rpow_two, div_eq_mul_inv, mul_inv, inv_inv, div_eq_mul_inv]
    dsimp [c₀]; rw [Real.rpow_two]; ring
  let ν : Measure (Fin (p.N - 1) → CommInterferer) :=
    Measure.pi fun _ : Fin (p.N - 1) ↦ commInterfererMeasure p
  have _ : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let E : Set (ℝ × (Fin (p.N - 1) → CommInterferer)) :=
    {q | (1 : ℝ) < misalignedGainAt p ε w₀ w₀ * q.1 * pathLoss p .LoS w₀ /
      ∑ i : Fin (p.N - 1), commInterfTerm p w₀ ε (q.2 i)}
  have hE_meas : MeasurableSet E := by
    have _ := measurable_commInterfTerm p w₀ ε
    exact measurableSet_lt measurable_const (by fun_prop)
  have hae_pos : ∀ᵐ Φ ∂ν, ∀ i : Fin (p.N - 1), 0 < commInterfTerm p w₀ ε (Φ i) := by
    rw [ae_all_iff]; intro i
    exact (measurePreserving_eval (fun _ : Fin (p.N - 1) ↦ commInterfererMeasure p) i
      ).quasiMeasurePreserving.ae (ae_commInterfTerm_pos p w₀ ε)
  have htrue_eq : ((fadingMeasure p .LoS).prod ν).real E =
      ∫ w, ∑ t' : LinkState,
        (1 + c₀ * misalignedGainAt p ε w w₀ * pathLoss p t' w) ^ (-1 : ℝ) *
        linkProb p.α p.b t' w ∂μ := by
    rw [Measure.real_def, Measure.prod_apply_symm hE_meas]
    have hae_fiber : ∀ᵐ Φ ∂ν, (fadingMeasure p .LoS) ((fun h₀ : ℝ ↦ (h₀, Φ)) ⁻¹' E) =
        ENNReal.ofReal (Real.exp (-c₀ * ∑ i : Fin (p.N - 1), commInterfTerm p w₀ ε (Φ i))) := by
      filter_upwards [hae_pos] with Φ hΦ
      have hsum_pos := Finset.sum_pos (fun i _ ↦ hΦ i) ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
      have hpre : ((fun h₀ : ℝ ↦ (h₀, Φ)) ⁻¹' E) =
          Set.Ioi (c₀ * ∑ i : Fin (p.N - 1), commInterfTerm p w₀ ε (Φ i)) := by
        ext h₀; simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, Set.mem_Ioi, hg₀, one_mul, hl₀]
        rw [one_lt_div hsum_pos, ← inv_mul_lt_iff₀' (Real.rpow_pos_of_pos (by norm_num) _), hc₀_inv]
      rw [hpre]
      have hreal_Ioi : (fadingMeasure p .LoS).real
          (Set.Ioi (c₀ * ∑ i : Fin (p.N - 1), commInterfTerm p w₀ ε (Φ i))) =
          Real.exp (-c₀ * ∑ i : Fin (p.N - 1), commInterfTerm p w₀ ε (Φ i)) := by
        rw [fadingMeasure_def, hm_cast .LoS,
          TauCeti.Probability.measureReal_Ioi_gammaMeasure zero_lt_one zero_lt_one, one_mul,
          ← Nat.cast_one,
          TauCeti.regularizedGamma_natCast one_ne_zero (mul_nonneg hc₀_pos.le hsum_pos.le)]
        simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
          Nat.cast_one, div_one, mul_one, sub_sub_cancel]; congr 1; ring
      rw [← hreal_Ioi, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [lintegral_congr_ae hae_fiber]
    have hint_exp : Integrable (fun Φ : Fin (p.N - 1) → CommInterferer ↦
        Real.exp (-c₀ * ∑ i : Fin (p.N - 1), commInterfTerm p w₀ ε (Φ i))) ν := by
      have _ := measurable_commInterfTerm p w₀ ε
      have hmeas_exp : Measurable (fun Φ : Fin (p.N - 1) → CommInterferer ↦
          Real.exp (-c₀ * ∑ i : Fin (p.N - 1), commInterfTerm p w₀ ε (Φ i))) := by fun_prop
      refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas_exp.aestronglyMeasurable ?_
      filter_upwards [hae_pos] with Φ hΦ
      have hsum_nn : 0 ≤ ∑ i : Fin (p.N - 1), commInterfTerm p w₀ ε (Φ i) :=
        Finset.sum_nonneg fun i _ ↦ (hΦ i).le
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]; nlinarith
    rw [← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _) hint_exp.aestronglyMeasurable]
    change (∫ Φ, Real.exp (-c₀ * ∑ i, commInterfTerm p w₀ ε (Φ i)) ∂ν) = _
    rw [pi_commInterferer_laplace p w₀ ε hc₀_pos.le, show p.N - 1 = 1 from rfl, pow_one]
    congr 1 with w; congr 1 with t'; rw [hm_cast t', div_one]
  rw [hpaper_eq, htrue_eq]
  have hg1 : ∀ w, misalignedGainAt p ε w w₀ ≤ 1 := fun w ↦ by
    calc misalignedGainAt p ε w w₀ ≤ (10 : ℝ) ^ (p.G_max / 10) :=
          misalignedGainAt_le_rpow_Gmax p ε w w₀
      _ = 1 := by rw [hG]; norm_num
  have hr_bounds : ∀ w ∈ corridorSet p.L p.R p.h, ∀ t' : LinkState,
      0 < c₀ * misalignedGainAt p ε w w₀ * pathLoss p t' w ∧
      c₀ * misalignedGainAt p ε w w₀ * pathLoss p t' w ≤ 1 := fun w hw t' ↦ by
    have hdist : (95 : ℝ) ≤ euclidDist3D w := by
      have := euclidDist3D_ge_of_mem_corridor p.hR p.hh hw; rw [hR, hh] at this; linarith
    refine ⟨mul_pos (mul_pos hc₀_pos (misalignedGainAt_pos p ε w w₀))
      (pathLoss_pos p t' (by linarith)), ?_⟩
    have hl_le : pathLoss p t' w ≤ (95 : ℝ) ^ (-2 : ℝ) := by
      cases t'
      · rw [pathLoss_LoS, hαL]; exact Real.rpow_le_rpow_of_nonpos (by norm_num) hdist (by norm_num)
      · rw [pathLoss_NLoS, hαN]; exact Real.rpow_le_rpow_of_nonpos (by norm_num) hdist (by norm_num)
    calc c₀ * misalignedGainAt p ε w w₀ * pathLoss p t' w ≤ c₀ * 1 * (95 : ℝ) ^ (-2 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hg1 w) hc₀_pos.le) hl_le
            (pathLoss_nonneg p t' w) (by positivity)
      _ = 1 := by dsimp [c₀]; rw [mul_one, ← Real.rpow_add (by norm_num)]; norm_num
  let subBox : Set Vec3 := Set.Icc (1 : ℝ) 2 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (99 : ℝ) 101)
  have hbox_cor : subBox ⊆ corridorSet p.L p.R p.h := fun w hw ↦ by
    rcases Set.mem_prod.mp hw with ⟨hx, hyz⟩; rcases Set.mem_prod.mp hyz with ⟨hy, hz⟩
    rw [Set.mem_Icc] at hx hy hz; rw [mem_corridorSet_iff, hL, hR, hh]
    exact ⟨⟨by linarith, by linarith⟩, by nlinarith⟩
  refine (corridor_sum_lt p (a := fun t' w ↦ c₀ * misalignedGainAt p ε w w₀ * pathLoss p t' w)
    (b := fun t' w ↦ (c₀ * misalignedGainAt p ε w w₀ * pathLoss p t' w) ^ 2) (e := fun _ ↦ (-1 : ℝ))
    (fun t' ↦ ?_) (fun t' ↦ ?_) (fun t' w ↦ ?_) (fun _ _ ↦ sq_nonneg _) (fun _ ↦ by norm_num)
    (fun w hw t' ↦ by rcases hr_bounds w hw t' with ⟨_, _⟩; nlinarith) hbox_cor ?_
    fun w hw t' ↦ ?_).ne'
  · have _ := measurable_misalignedGainAt p ε w₀; have _ := measurable_pathLoss p t'; fun_prop
  · have _ := measurable_misalignedGainAt p ε w₀; have _ := measurable_pathLoss p t'; fun_prop
  · exact mul_nonneg (mul_nonneg hc₀_pos.le (misalignedGainAt_pos p ε w w₀).le)
      (pathLoss_nonneg p t' w)
  · dsimp [subBox]; rw [Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_prod,
      Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, Real.volume_Icc]; norm_num
  · rcases hr_bounds w (hbox_cor hw) t' with ⟨hr_pos, _⟩
    rcases Set.mem_prod.mp hw with ⟨hx, hyz⟩; rcases Set.mem_prod.mp hyz with ⟨hy, hz⟩
    rw [Set.mem_Icc] at hx hy hz
    have hdist_gt : (95 : ℝ) < euclidDist3D w := by
      rw [euclidDist3D_def]
      calc (95 : ℝ) = Real.sqrt ((95 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_nonneg w.2.1])
    have hl_lt : pathLoss p t' w < (95 : ℝ) ^ (-2 : ℝ) := by
      cases t'
      · rw [pathLoss_LoS, hαL]; exact Real.rpow_lt_rpow_of_neg (by norm_num) hdist_gt (by norm_num)
      · rw [pathLoss_NLoS, hαN]; exact Real.rpow_lt_rpow_of_neg (by norm_num) hdist_gt (by norm_num)
    have hr_lt : c₀ * misalignedGainAt p ε w w₀ * pathLoss p t' w < 1 := by
      calc c₀ * misalignedGainAt p ε w w₀ * pathLoss p t' w ≤ c₀ * pathLoss p t' w :=
            mul_le_mul_of_nonneg_right (by nlinarith [hg1 w]) (pathLoss_nonneg p t' w)
        _ < c₀ * (95 : ℝ) ^ (-2 : ℝ) := mul_lt_mul_of_pos_left hl_lt hc₀_pos
        _ = 1 := by dsimp [c₀]; rw [← Real.rpow_add (by norm_num)]; norm_num
    nlinarith

end

end Papers.arxiv_2610_01368
