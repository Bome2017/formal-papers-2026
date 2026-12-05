module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to the characteristic problem for the ultrahyperbolic equation",
   arXiv:2605.05839, https://arxiv.org/abs/2605.05839. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05839.AuxiliaryEstimates
public import PaperLib.Analysis.Microlocal.SphereStationaryPhase

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Stationary Phase Cone Cover Estimate for Localized Dyadic Integrals

This module proves Lemma 7 from
`arXiv:2605.05839`: around every point $(\xi^*, \eta^*) \in \mathcal{C}_{\mathrm{st}}$ along
either the positive or negative stationary ray $(\pm r\theta, \pm r\omega)$, there is an open
neighborhood $U \subseteq \mathbb{R}^{N+2}$ with compact closure and $\mathcal{C} \cap U \subseteq
\mathcal{C} \setminus (\mathcal{C}_0 \cup \mathcal{C}_1)$ on which every smooth compactly
supported cone cutoff $\varkappa \in C_0^\infty(\mathcal{C} \cap U)$ admits a quantitative
stationary-phase expansion for $I^\beta_{\varkappa, j}(\tau)$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_05839.lemma7_stationary_pos`: Lemma 7 on the positive stationary ray
  $(r^* \theta, r^* \omega)$ with $r^* > 0$.
- `Papers.arxiv_2605_05839.lemma7_stationary_neg`: Lemma 7 on the negative stationary ray
  $(-r^* \theta, -r^* \omega)$ with $r^* > 0$.
- `Papers.arxiv_2605_05839.lemma7_stationary_cover`: combined Lemma 7 for any
  $(\xi^*, \eta^*) \in \mathcal{C}_{\mathrm{st}}$.

## Source correspondence

- `char-asymp-engout.tex` (`arXiv:2605.05839`):
  - Section 6, Lemma 7 (`\label{lemma-stat}`, lines 974–1063):
    `lemma7_stationary_pos`, `lemma7_stationary_neg`, `lemma7_stationary_cover`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_05839

open Complex Filter Function InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform LineDeriv RealInnerProductSpace
  SchwartzMap Topology

/-! ### Stationary ray neighborhoods and geometric separation -/

private def signVal (isPos : Bool) : ℝ := if isPos then 1 else -1

private theorem abs_signVal (isPos : Bool) : |signVal isPos| = 1 := by
  cases isPos <;> norm_num [signVal]

private theorem norm_signed_smul_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Metric.sphere (0 : E) 1) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖(a * r) • u.1‖ = |a| * r := by
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hr, norm_eq_of_mem_sphere u, mul_one]

private def signedSphereX {d : ℕ} (θ : SphereX d) (isPos : Bool) : SphereX d :=
  if isPos then θ else -θ

private def signedSphereY {n : ℕ} (om : SphereY n) (isPos : Bool) : SphereY n :=
  if isPos then om else -om

private theorem coneParam_signedSphere {d n : ℕ} (θ : SphereX d) (om : SphereY n)
    (isPos : Bool) (r : ℝ) :
    coneParam (signedSphereX θ isPos) (signedSphereY om isPos) r =
      mkXY ((if isPos then r else -r) • θ.1) ((if isPos then r else -r) • om.1) := by
  cases isPos <;> simp [coneParam_def, signedSphereX, signedSphereY, coe_neg_sphere, smul_neg,
    neg_smul]

private def stationaryOpenNbhd {d n : ℕ} (θ : SphereX d) (om : SphereY n)
    (rStar : ℝ) (isPos : Bool) : Set (Spacetime d n) :=
  let s := signVal isPos
  let z₀ := mkXY ((s * rStar) • θ.1) ((s * rStar) • om.1)
  {z | rStar / 2 < ‖fstX z‖ ∧ ‖fstX z‖ < 2 * rStar ∧
    rStar / 2 < ‖sndY z‖ ∧ ‖sndY z‖ < 2 * rStar ∧
    ‖fstX z - ‖fstX z‖ • (s • θ.1)‖ < (1 / 3 : ℝ) * ‖fstX z‖ ∧
    ‖sndY z - ‖sndY z‖ • (s • om.1)‖ < (1 / 3 : ℝ) * ‖sndY z‖ ∧
    |upsilon0 z - upsilon0 z₀| < |upsilon0 z₀| / 2}

private theorem continuous_fstX {d n : ℕ} : Continuous (fstX (d := d) (n := n)) := by
  have h : (fstX (d := d) (n := n)) = fstXCLM d n := funext fun z ↦ (fstXCLM_apply z).symm
  rw [h]; exact (fstXCLM d n).continuous

private theorem continuous_sndY {d n : ℕ} : Continuous (sndY (d := d) (n := n)) := by
  have h : (sndY (d := d) (n := n)) = sndYCLM d n := funext fun z ↦ (sndYCLM_apply z).symm
  rw [h]; exact (sndYCLM d n).continuous

private theorem upsilon0_signedRay_ne_zero {d n : ℕ} {θ : SphereX d} {om : SphereY n}
    (hnt : headCoord θ.1 + headCoord om.1 ≠ 0) {rStar : ℝ} (hrStar : 0 < rStar)
    (isPos : Bool) :
    upsilon0 (mkXY ((signVal isPos * rStar) • θ.1) ((signVal isPos * rStar) • om.1)) ≠ 0 := by
  have hs : signVal isPos ≠ 0 := by cases isPos <;> norm_num [signVal]
  rw [upsilon0_mkXY, headCoord_smul, headCoord_smul, ← mul_add]
  exact mul_ne_zero (mul_ne_zero hs hrStar.ne') hnt

private theorem isOpen_stationaryOpenNbhd {d n : ℕ} (θ : SphereX d) (om : SphereY n)
    (rStar : ℝ) (isPos : Bool) :
    IsOpen (stationaryOpenNbhd θ om rStar isPos) := by
  let s := signVal isPos
  let z₀ := mkXY ((s * rStar) • θ.1) ((s * rStar) • om.1)
  have heq : stationaryOpenNbhd θ om rStar isPos =
      {z : Spacetime d n | rStar / 2 < ‖fstX z‖} ∩
      ({z : Spacetime d n | ‖fstX z‖ < 2 * rStar} ∩
      ({z : Spacetime d n | rStar / 2 < ‖sndY z‖} ∩
      ({z : Spacetime d n | ‖sndY z‖ < 2 * rStar} ∩
      ({z : Spacetime d n | ‖fstX z - ‖fstX z‖ • (s • θ.1)‖ < (1 / 3 : ℝ) * ‖fstX z‖} ∩
      ({z : Spacetime d n | ‖sndY z - ‖sndY z‖ • (s • om.1)‖ < (1 / 3 : ℝ) * ‖sndY z‖} ∩
       {z : Spacetime d n | |upsilon0 z - upsilon0 z₀| < |upsilon0 z₀| / 2}))))) := by
    ext z; simp only [stationaryOpenNbhd, mem_inter_iff, mem_ofPred_eq, s, z₀]
  rw [heq]
  exact (isOpen_lt continuous_const continuous_fstX.norm).inter <|
    (isOpen_lt continuous_fstX.norm continuous_const).inter <|
    (isOpen_lt continuous_const continuous_sndY.norm).inter <|
    (isOpen_lt continuous_sndY.norm continuous_const).inter <|
    (isOpen_lt (continuous_fstX.sub (continuous_fstX.norm.smul continuous_const)).norm
      (continuous_const.mul continuous_fstX.norm)).inter <|
    (isOpen_lt (continuous_sndY.sub (continuous_sndY.norm.smul continuous_const)).norm
      (continuous_const.mul continuous_sndY.norm)).inter <|
    isOpen_lt (contDiff_upsilon0.continuous.sub continuous_const).abs continuous_const

private theorem mem_stationaryOpenNbhd_self {d n : ℕ} {θ : SphereX d} {om : SphereY n}
    (hnt : headCoord θ.1 + headCoord om.1 ≠ 0) {rStar : ℝ} (hrStar : 0 < rStar)
    (isPos : Bool) :
    mkXY ((signVal isPos * rStar) • θ.1) ((signVal isPos * rStar) • om.1) ∈
      stationaryOpenNbhd θ om rStar isPos := by
  let s := signVal isPos
  let z₀ := mkXY ((s * rStar) • θ.1) ((s * rStar) • om.1)
  have hfst : ‖fstX z₀‖ = rStar := by
    rw [fstX_mkXY, norm_signed_smul_sphere θ s hrStar, abs_signVal, one_mul]
  have hsnd : ‖sndY z₀‖ = rStar := by
    rw [sndY_mkXY, norm_signed_smul_sphere om s hrStar, abs_signVal, one_mul]
  have hsubX : fstX z₀ - ‖fstX z₀‖ • (s • θ.1) = 0 := by
    rw [hfst, fstX_mkXY, smul_smul, mul_comm rStar s, sub_self]
  have hsubY : sndY z₀ - ‖sndY z₀‖ • (s • om.1) = 0 := by
    rw [hsnd, sndY_mkXY, smul_smul, mul_comm rStar s, sub_self]
  have hups_ne := upsilon0_signedRay_ne_zero hnt hrStar isPos
  refine ⟨by rw [hfst]; linarith, by rw [hfst]; linarith, by rw [hsnd]; linarith,
    by rw [hsnd]; linarith, ?_, ?_, ?_⟩
  · rw [hsubX, norm_zero, hfst]; positivity
  · rw [hsubY, norm_zero, hsnd]; positivity
  · change |upsilon0 z₀ - upsilon0 z₀| < |upsilon0 z₀| / 2
    rw [sub_self, abs_zero]; exact half_pos (abs_pos.mpr hups_ne)

private theorem isCompact_closure_stationaryOpenNbhd {d n : ℕ} (θ : SphereX d)
    (om : SphereY n) {rStar : ℝ} (hrStar : 0 < rStar) (isPos : Bool) :
    IsCompact (closure (stationaryOpenNbhd θ om rStar isPos)) := by
  have hsub : stationaryOpenNbhd θ om rStar isPos ⊆
      closedBall (0 : Spacetime d n) (3 * rStar) := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 ≤ (3 * rStar) ^ 2 := by
      rw [norm_sq_spacetime_eq z]
      nlinarith [norm_nonneg (fstX z), norm_nonneg (sndY z), hz.2.1, hz.2.2.2.1]
    nlinarith [norm_nonneg z]
  exact (isCompact_closedBall (0 : Spacetime d n) (3 * rStar)).of_isClosed_subset
    isClosed_closure (closure_minimal hsub isClosed_closedBall)

private theorem upsilon0_ne_zero_of_mem_closure_stationaryOpenNbhd {d n : ℕ}
    {θ : SphereX d} {om : SphereY n} (hnt : headCoord θ.1 + headCoord om.1 ≠ 0)
    {rStar : ℝ} (hrStar : 0 < rStar) (isPos : Bool)
    {z : Spacetime d n} (hz : z ∈ closure (stationaryOpenNbhd θ om rStar isPos)) :
    upsilon0 z ≠ 0 := by
  let z₀ := mkXY ((signVal isPos * rStar) • θ.1) ((signVal isPos * rStar) • om.1)
  have hups_ne := upsilon0_signedRay_ne_zero hnt hrStar isPos
  have hmem := closure_minimal
    (fun (w : Spacetime d n) (hw : w ∈ stationaryOpenNbhd θ om rStar isPos) ↦ hw.2.2.2.2.2.2.le)
    (isClosed_le (contDiff_upsilon0.continuous.sub continuous_const).abs continuous_const) hz
  dsimp at hmem
  intro h0
  rw [h0, zero_sub, abs_neg] at hmem
  linarith [abs_pos.mpr hups_ne]

private theorem stationaryOpenNbhd_subset_coneC_diff {d n : ℕ} {θ : SphereX d}
    {om : SphereY n} (hnt : headCoord θ.1 + headCoord om.1 ≠ 0) {rStar : ℝ}
    (hrStar : 0 < rStar) (isPos : Bool) :
    coneC d n ∩ stationaryOpenNbhd θ om rStar isPos ⊆
      coneC d n \ (coneC0 d n ∪ coneC1 d n) := by
  intro z ⟨hzC, hzU⟩
  have hups := upsilon0_ne_zero_of_mem_closure_stationaryOpenNbhd hnt hrStar isPos
    (subset_closure hzU)
  refine ⟨hzC, ?_⟩
  rintro (h0 | h1)
  · exact hups (mem_coneC0_iff.mp h0).2.2.1
  · exact hups (mem_coneC1_iff.mp h1).2.2.1

private theorem stationaryOpenNbhd_disjoint_opposite_ray {d n : ℕ} (θ : SphereX d)
    (om : SphereY n) (rStar : ℝ) (isPos : Bool) :
    ∀ r : ℝ, 0 < r →
      mkXY ((-signVal isPos * r) • θ.1) ((-signVal isPos * r) • om.1) ∉
        coneC d n ∩ stationaryOpenNbhd θ om rStar isPos := by
  intro r hr ⟨_, hzU⟩
  have hnorm :
      ‖fstX (mkXY ((-signVal isPos * r) • θ.1) ((-signVal isPos * r) • om.1))‖ = r := by
    rw [fstX_mkXY, norm_signed_smul_sphere θ (-signVal isPos) hr, abs_neg, abs_signVal, one_mul]
  have hlt := hzU.2.2.2.2.1
  rw [hnorm, fstX_mkXY, smul_smul, ← sub_smul,
    show -signVal isPos * r - r * signVal isPos = (-2 * signVal isPos) * r by ring] at hlt
  rw [norm_signed_smul_sphere θ (-2 * signVal isPos) hr, abs_mul, abs_neg, abs_two,
    abs_signVal, mul_one] at hlt
  linarith

private theorem norm_sub_le_of_smul_mkXY_mem_stationaryOpenNbhd {d n : ℕ} {θ : SphereX d}
    {om : SphereY n} {rStar : ℝ} {isPos : Bool} {r : ℝ} (hr : 0 < r)
    {ζ : SphereX d} {σ : SphereY n}
    (hz : r • mkXY ζ.1 σ.1 ∈ stationaryOpenNbhd θ om rStar isPos) :
    ‖ζ.1 - signVal isPos • θ.1‖ ≤ 1 / 2 ∧ ‖σ.1 - signVal isPos • om.1‖ ≤ 1 / 2 := by
  have hnX : ‖fstX (r • mkXY ζ.1 σ.1)‖ = r := by
    rw [fstX_smul, fstX_mkXY, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      norm_eq_of_mem_sphere ζ, mul_one]
  have hnY : ‖sndY (r • mkXY ζ.1 σ.1)‖ = r := by
    rw [sndY_smul, sndY_mkXY, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      norm_eq_of_mem_sphere σ, mul_one]
  have hX := hz.2.2.2.2.1
  have hY := hz.2.2.2.2.2.1
  rw [hnX, fstX_smul, fstX_mkXY, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hX
  rw [hnY, sndY_smul, sndY_mkXY, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hY
  exact ⟨by nlinarith, by nlinarith⟩

/-! ### Ambient pullback smoothness and uniform jet bounds -/

private def mkXYCLM (d n : ℕ) : WithLp 2 (SpaceX d × SpaceY n) →L[ℝ] Spacetime d n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ mkXY p.ofLp.1 p.ofLp.2
      map_add' := fun p q ↦ mkXY_add p.ofLp.1 q.ofLp.1 p.ofLp.2 q.ofLp.2
      map_smul' := fun r p ↦ mkXY_smul r p.ofLp.1 p.ofLp.2 }

@[simp]
private theorem mkXYCLM_apply {d n : ℕ} (p : WithLp 2 (SpaceX d × SpaceY n)) :
    mkXYCLM d n p = mkXY p.ofLp.1 p.ofLp.2 := rfl

private theorem opNorm_mkXYCLM_le_one (d n : ℕ) : ‖mkXYCLM d n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
  rw [one_mul, mkXYCLM_apply]
  have hsq : ‖mkXY p.ofLp.1 p.ofLp.2‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [norm_sq_mkXY, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  nlinarith [norm_nonneg (mkXY p.ofLp.1 p.ofLp.2), norm_nonneg p]

private theorem exists_jetMaxNorm_bound_of_contDiff_hasCompactSupport {m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → ℂ} (hF : ContDiff ℝ ∞ F) (hcpt : HasCompactSupport F)
    (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : EuclideanSpace ℝ (Fin m), jetMaxNorm F z k ≤ B := by
  obtain ⟨C_jet, hC_jet_nn, hC_jet⟩ := jetMaxNorm_le_const_mul_iteratedFDeriv m k
  have hex : ∀ i : ℕ, ∃ B_i : ℝ, 0 ≤ B_i ∧ ∀ z, ‖iteratedFDeriv ℝ i F z‖ ≤ B_i := by
    intro i
    obtain ⟨B_i, hB_i⟩ := (hF.continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hcpt.iteratedFDeriv (𝕜 := ℝ) i)
    exact ⟨max B_i 0, le_max_right _ _, fun z ↦ (hB_i z).trans (le_max_left _ _)⟩
  choose B_fn hB_nn hB_le using hex
  let B₀ : ℝ := (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one B_fn
  have hB₀_nn : 0 ≤ B₀ :=
    (hB_nn 0).trans (Finset.le_sup' B_fn (Finset.mem_range.mpr (Nat.zero_lt_succ k)))
  refine ⟨C_jet * B₀, mul_nonneg hC_jet_nn hB₀_nn, fun z ↦ ?_⟩
  exact hC_jet F z (hF.of_le (by simp)).contDiffAt B₀ hB₀_nn fun i hi ↦
    (hB_le i z).trans (Finset.le_sup' B_fn (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

private theorem exists_uniform_pullback_jet_bound {d n : ℕ}
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) {R : ℝ} (hR : 0 ≤ R)
    {U : Set (Spacetime d n)} (hK_cpt : IsCompact (closure U))
    (hK_ups : ∀ z ∈ closure U, upsilon0 z ≠ 0)
    {F : Spacetime d n → ℂ} (hF_smooth : ContDiff ℝ ∞ F) (hF_cpt : HasCompactSupport F)
    (hF_tsupp : tsupport F ⊆ U \ {0}) (rMax : ℝ) (M : ℕ) :
    ∃ C_A ≥ 0, ∀ (X : SpaceX d) (Y : SpaceY n), ‖X‖ + ‖Y‖ ≤ R → ∀ (j : ℤ) {r : ℝ},
      0 ≤ r → r ≤ rMax →
      let G : WithLp 2 (SpaceX d × SpaceY n) → ℂ := fun p ↦
        F (r • mkXY p.ofLp.1 p.ofLp.2) *
          shiftedDyadicAmp v₀ χTil β X Y j (r • mkXY p.ofLp.1 p.ofLp.2)
      ContDiff ℝ ∞ G ∧
        ∀ k ≤ d + n + 2, ∀ p : WithLp 2 (SpaceX d × SpaceY n),
          ‖iteratedFDeriv ℝ k G p‖ ≤
            C_A * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) / (1 + (2 : ℝ) ^ j) ^ M := by
  let mDim : ℕ := (d + 1) + (n + 1)
  let kMax : ℕ := d + n + 2
  obtain ⟨C_norm, hC_norm_nn, hC_norm⟩ := norm_iteratedFDeriv_le_const_mul_jetMaxNorm mDim kMax
  obtain ⟨C_mul, hC_mul_nn, hC_mul⟩ := jetMaxNorm_mul_le mDim kMax
  obtain ⟨B_F, hB_F_nn, hB_F⟩ :=
    exists_jetMaxNorm_bound_of_contDiff_hasCompactSupport hF_smooth hF_cpt kMax
  have hK_sep : ∀ z ∈ closure U,
      |upsilon0 z| + ‖tailCoords (fstX z)‖ + ‖tailCoords (sndY z)‖ ≠ 0 :=
    fun z hz h0 ↦ hK_ups z hz (abs_eq_zero.mp (by
      linarith [abs_nonneg (upsilon0 z), norm_nonneg (tailCoords (fstX z)),
        norm_nonneg (tailCoords (sndY z))]))
  obtain ⟨C_b, hC_b_nn, hC_b⟩ :=
    jetMaxNorm_shiftedDyadicAmp_le_of_compact v₀ hχ β hK_cpt hK_sep hR kMax M
  let R1 : ℝ := max 1 rMax
  let C_A : ℝ := C_norm * C_mul * B_F * C_b * R1 ^ kMax
  refine ⟨C_A, by positivity, fun X Y hXY j {r} hr_nn hr_le ↦ ?_⟩
  let H : Spacetime d n → ℂ := fun z ↦ F z * shiftedDyadicAmp v₀ χTil β X Y j z
  have hH_smooth : ContDiff ℝ ∞ H := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : upsilon0 z ≠ 0
    · exact hF_smooth.contDiffAt.mul ((contDiffOn_shiftedDyadicAmp v₀ hχ β X Y j).contDiffAt
        ((isOpen_ne.preimage contDiff_upsilon0.continuous).mem_nhds hz))
    · have hz_not : z ∉ tsupport F := fun hmem ↦
        hz (hK_ups z (subset_closure (hF_tsupp hmem).1))
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds hz_not] with w hw
      dsimp [H]; rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
  let T : WithLp 2 (SpaceX d × SpaceY n) →L[ℝ] Spacetime d n := r • mkXYCLM d n
  have hT_norm : ‖T‖ ≤ R1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr_nn]
    exact ((mul_le_mul_of_nonneg_left (opNorm_mkXYCLM_le_one d n) hr_nn).trans_eq
      (mul_one r)).trans (hr_le.trans (le_max_right 1 rMax))
  have hG_eq : (fun p : WithLp 2 (SpaceX d × SpaceY n) ↦
      F (r • mkXY p.ofLp.1 p.ofLp.2) *
        shiftedDyadicAmp v₀ χTil β X Y j (r • mkXY p.ofLp.1 p.ofLp.2)) = H ∘ T := by
    ext p; simp [H, T]
  dsimp only
  rw [hG_eq]
  refine ⟨hH_smooth.comp T.contDiff, fun k hk p ↦ ?_⟩
  have hcomp :=
    T.norm_iteratedFDeriv_comp_right_le hH_smooth p (i := k) (by exact_mod_cast le_top)
  have hT_pow : ‖T‖ ^ k ≤ R1 ^ kMax :=
    (pow_le_pow_left₀ (norm_nonneg T) hT_norm k).trans (pow_le_pow_right₀ (le_max_left 1 rMax) hk)
  have hH_bound : ‖iteratedFDeriv ℝ k H (T p)‖ ≤
      C_norm * C_mul * B_F * C_b * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) /
        (1 + (2 : ℝ) ^ j) ^ M := by
    by_cases hmem : T p ∈ tsupport F
    · have hzU : T p ∈ closure U := subset_closure (hF_tsupp hmem).1
      have hz0 : upsilon0 (T p) ≠ 0 := hK_ups (T p) hzU
      have hF_at : ContDiffAt ℝ kMax F (T p) := (hF_smooth.of_le (by simp)).contDiffAt
      have hb_at : ContDiffAt ℝ kMax (shiftedDyadicAmp v₀ χTil β X Y j) (T p) :=
        ((contDiffOn_shiftedDyadicAmp v₀ hχ β X Y j).contDiffAt
          ((isOpen_ne.preimage contDiff_upsilon0.continuous).mem_nhds hz0)).of_le (by simp)
      have hH_at : ContDiffAt ℝ kMax H (T p) := (hH_smooth.of_le (by simp)).contDiffAt
      have h1 := hC_norm H (T p) hH_at k hk
      have h2 := hC_mul F _ (T p) hF_at hb_at
      have h3 := mul_le_mul (mul_le_mul_of_nonneg_left (hB_F (T p)) hC_mul_nn)
        (hC_b X Y hXY (T p) hzU hz0 j) (jetMaxNorm_nonneg _ _) (mul_nonneg hC_mul_nn hB_F_nn)
      exact (h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hC_norm_nn)).trans_eq (by ring)
    · have hev : H =ᶠ[𝓝 (T p)] 0 := by
        filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds hmem] with w hw
        dsimp [H]; rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
      rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
      change ‖iteratedFDeriv ℝ k (0 : Spacetime d n → ℂ) (T p)‖ ≤ _
      rw [iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      positivity
  exact (hcomp.trans (mul_le_mul hH_bound hT_pow (by positivity) (by positivity))).trans_eq
    (by dsimp [C_A]; ring)

/-! ### Stationary phase reduction and Lemma 7 -/

private theorem continuous_mkXY_prod {d n : ℕ} :
    Continuous (fun q : SpaceX d × SpaceY n ↦ mkXY q.1 q.2) :=
  (mkXYCLM d n).continuous.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceX d) (SpaceY n)).symm.continuous

private theorem indicator_Ioi_eq_Icc {E : Type*} [Zero E] {f : ℝ → E} {rMin rMax : ℝ}
    (hrMin : 0 < rMin) (hvan : ∀ r ∈ Ioi (0 : ℝ), r ∉ Icc rMin rMax → f r = 0) :
    (Ioi (0 : ℝ)).indicator f = (Icc rMin rMax).indicator f := by
  ext r
  by_cases h1 : r ∈ Icc rMin rMax
  · simp [h1, lt_of_lt_of_le hrMin h1.1]
  · by_cases h2 : r ∈ Ioi (0 : ℝ)
    · simp [h1, h2, hvan r h2 h1]
    · simp [h1, h2]

private theorem r_prefactor_eq {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {τ r : ℝ}
    (hτ : 0 < τ) (hr : 0 < r) (j : ℤ) :
    (1 / 2 : ℝ) * r ^ (d + n - 1) *
        (2 * Real.pi / (τ * (2 : ℝ) ^ j * r)) ^ (((d + n : ℝ) / 2)) =
      (2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2)) /
          (2 * ((2 : ℝ) ^ j * τ) ^ (((d + n : ℝ) / 2))) *
        r ^ (((d + n : ℝ) / 2) - 1) := by
  have hdn : 1 ≤ d + n := by have := add_le_add hd hn; omega
  have hb : 0 < (2 : ℝ) ^ j * τ := mul_pos (by positivity) hτ
  have hdiv : (2 * Real.pi / (τ * (2 : ℝ) ^ j * r)) ^ (((d + n : ℝ) / 2)) =
      (2 * Real.pi) ^ (((d + n : ℝ) / 2)) /
        (((2 : ℝ) ^ j * τ) ^ (((d + n : ℝ) / 2)) * r ^ (((d + n : ℝ) / 2))) := by
    rw [show τ * (2 : ℝ) ^ j * r = ((2 : ℝ) ^ j * τ) * r by ring,
      Real.div_rpow (by positivity) (mul_pos hb hr).le, Real.mul_rpow hb.le hr.le]
  have hnat : r ^ (d + n - 1) = r ^ ((d + n : ℝ) - 1) := by
    rw [← Real.rpow_natCast r (d + n - 1), Nat.cast_sub hdn, Nat.cast_add, Nat.cast_one]
  have hrpow : r ^ ((d + n : ℝ) - 1) / r ^ (((d + n : ℝ) / 2)) =
      r ^ (((d + n : ℝ) / 2) - 1) := by
    rw [← Real.rpow_sub hr]; congr 1; ring
  rw [hdiv, hnat, ← hrpow]; ring

private theorem remainder_rpow_bound {d n : ℕ} (rMin rMax C_sp C_A : ℝ)
    (hrMin : 0 < rMin) (hC_sp : 0 ≤ C_sp) (hC_A : 0 ≤ C_A)
    {τ r : ℝ} (hτ : 0 < τ) (hr_ge : rMin ≤ r) (hr_le : r ≤ rMax) (j : ℤ)
    (deg M : ℕ) :
    (1 / 2 : ℝ) * r ^ (d + n - 1) *
        (C_sp * (C_A * (2 : ℝ) ^ (((1 + deg : ℕ) : ℤ) * j) / (1 + (2 : ℝ) ^ j) ^ M) *
          (τ * (2 : ℝ) ^ j * r) ^ (-(((d + n + 1 : ℝ) / 2)))) ≤
      (1 / 2 * rMax ^ (d + n - 1) * C_sp * C_A * rMin ^ (-(((d + n + 1 : ℝ) / 2)))) *
        (2 : ℝ) ^ ((1 + (deg : ℝ) - ((d + n + 1 : ℝ) / 2)) * (j : ℝ)) /
        (τ ^ (((d + n + 1 : ℝ) / 2)) * (1 + (2 : ℝ) ^ j) ^ M) := by
  have hr_pos : 0 < r := lt_of_lt_of_le hrMin hr_ge
  have hpow_r : r ^ (d + n - 1) ≤ rMax ^ (d + n - 1) := pow_le_pow_left₀ hr_pos.le hr_le _
  have hr_neg : r ^ (-(((d + n + 1 : ℝ) / 2))) ≤ rMin ^ (-(((d + n + 1 : ℝ) / 2))) := by
    rw [Real.rpow_neg hr_pos.le, Real.rpow_neg hrMin.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hrMin _)
      (Real.rpow_le_rpow hrMin.le hr_ge (by positivity))
  have h_lam : (τ * (2 : ℝ) ^ j * r) ^ (-(((d + n + 1 : ℝ) / 2))) =
      (τ ^ (((d + n + 1 : ℝ) / 2)))⁻¹ * ((2 : ℝ) ^ j) ^ (-(((d + n + 1 : ℝ) / 2))) *
        r ^ (-(((d + n + 1 : ℝ) / 2))) := by
    rw [Real.mul_rpow (mul_pos hτ (by positivity)).le hr_pos.le,
      Real.mul_rpow hτ.le (by positivity), Real.rpow_neg hτ.le]
  have h_two : (2 : ℝ) ^ (((1 + deg : ℕ) : ℤ) * j) *
        ((2 : ℝ) ^ j) ^ (-(((d + n + 1 : ℝ) / 2))) =
      (2 : ℝ) ^ ((1 + (deg : ℝ) - ((d + n + 1 : ℝ) / 2)) * (j : ℝ)) := by
    rw [← Real.rpow_intCast 2 (((1 + deg : ℕ) : ℤ) * j), ← Real.rpow_intCast 2 j,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  have h_prod : (1 / 2 : ℝ) * r ^ (d + n - 1) * r ^ (-(((d + n + 1 : ℝ) / 2))) ≤
      (1 / 2 : ℝ) * rMax ^ (d + n - 1) * rMin ^ (-(((d + n + 1 : ℝ) / 2))) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hpow_r (by norm_num)) hr_neg (by positivity)
      (mul_nonneg (by norm_num) (pow_nonneg (lt_of_lt_of_le hrMin (hr_ge.trans hr_le)).le _))
  rw [h_lam]
  have h_eq : (1 / 2 : ℝ) * r ^ (d + n - 1) *
        (C_sp * (C_A * (2 : ℝ) ^ (((1 + deg : ℕ) : ℤ) * j) / (1 + (2 : ℝ) ^ j) ^ M) *
          ((τ ^ (((d + n + 1 : ℝ) / 2)))⁻¹ * ((2 : ℝ) ^ j) ^ (-(((d + n + 1 : ℝ) / 2))) *
            r ^ (-(((d + n + 1 : ℝ) / 2))))) =
      ((1 / 2 : ℝ) * r ^ (d + n - 1) * r ^ (-(((d + n + 1 : ℝ) / 2)))) *
        (C_sp * C_A * (2 : ℝ) ^ ((1 + (deg : ℝ) - ((d + n + 1 : ℝ) / 2)) * (j : ℝ)) /
          (τ ^ (((d + n + 1 : ℝ) / 2)) * (1 + (2 : ℝ) ^ j) ^ M)) := by
    rw [← h_two]; ring
  rw [h_eq]
  exact (mul_le_mul_of_nonneg_right h_prod (by positivity)).trans_eq (by ring)

private theorem lemma7_stationary_aux {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) {θ : SphereX d} {om : SphereY n}
    (hnt : headCoord θ.1 + headCoord om.1 ≠ 0) {R : ℝ} (hR : 0 ≤ R)
    {rStar : ℝ} (hrStar : 0 < rStar) (isPos : Bool) :
    ∃ U : Set (Spacetime d n),
      IsOpen U ∧
        mkXY ((signVal isPos * rStar) • θ.1) ((signVal isPos * rStar) • om.1) ∈ U ∧
        IsCompact (closure U) ∧
        coneC d n ∩ U ⊆ coneC d n \ (coneC0 d n ∪ coneC1 d n) ∧
        (∀ r : ℝ, 0 < r →
          mkXY ((-signVal isPos * r) • θ.1) ((-signVal isPos * r) • om.1) ∉
            coneC d n ∩ U) ∧
        ∀ ⦃κ : Spacetime d n → ℂ⦄, IsSmoothConeCutoff (coneC d n ∩ U) κ → ∀ M : ℕ,
          ∃ C ≥ 0, ∀ (X : SpaceX d) (Y : SpaceY n), ‖X‖ + ‖Y‖ ≤ R →
            ∀ {τ : ℝ}, 0 < τ → ∀ j : ℤ,
              let lead :=
                (((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) *
                  Complex.exp ((if isPos then (1 : ℂ) else -1) *
                    Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) /
                  ((2 * ((2 : ℝ) ^ j * τ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) *
                ∫ r in Ioi (0 : ℝ),
                  ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
                    (κ (mkXY ((if isPos then r else -r) • θ.1)
                        ((if isPos then r else -r) • om.1)) *
                      shiftedDyadicAmp v₀ χTil β X Y j
                        (mkXY ((if isPos then r else -r) • θ.1)
                          ((if isPos then r else -r) • om.1)))
              ‖cutoffRayIntegral v₀ χTil β X Y θ om κ j τ - lead‖ ≤
                C * (2 : ℝ) ^ ((1 + (β.degree : ℝ) - ((d + n + 1 : ℝ) / 2)) * (j : ℝ)) /
                  (τ ^ (((d + n + 1 : ℝ) / 2)) * (1 + (2 : ℝ) ^ j) ^ M) := by
  let U : Set (Spacetime d n) := stationaryOpenNbhd θ om rStar isPos
  have hU_open : IsOpen U := isOpen_stationaryOpenNbhd θ om rStar isPos
  have hK_cpt : IsCompact (closure U) := isCompact_closure_stationaryOpenNbhd θ om hrStar isPos
  have hK_ups : ∀ z ∈ closure U, upsilon0 z ≠ 0 :=
    fun z hz ↦ upsilon0_ne_zero_of_mem_closure_stationaryOpenNbhd hnt hrStar isPos hz
  refine ⟨U, hU_open, mem_stationaryOpenNbhd_self hnt hrStar isPos, hK_cpt,
    stationaryOpenNbhd_subset_coneC_diff hnt hrStar isPos,
    stationaryOpenNbhd_disjoint_opposite_ray θ om rStar isPos,
    fun {κ} hκ M ↦ ?_⟩
  obtain ⟨F, hF_smooth, hF_cpt, hF_tsupp, hF_eq⟩ :=
    exists_ambient_extension_of_isSmoothConeCutoff hU_open rfl hκ
  obtain ⟨rMin, hrMin_pos, hrMin⟩ := exists_pos_forall_lt_of_isDyadicCutoff hχ
  obtain ⟨Rχ, hRχ⟩ := hχ.hasCompactSupport.isBounded.subset_closedBall 0
  let rMax : ℝ := max rMin Rχ
  have hχ_supp : ∀ {r : ℝ}, r ∉ Icc rMin rMax → χTil r = 0 := by
    intro r hr_not
    refine image_eq_zero_of_notMem_tsupport fun hr_tsupp ↦ hr_not ⟨(hrMin r hr_tsupp).le, ?_⟩
    have hle : |r| ≤ Rχ := by
      simpa [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp (hRχ hr_tsupp)
    exact (le_abs_self r).trans (hle.trans (le_max_right rMin Rχ))
  obtain ⟨C_A, hC_A_nn, hC_A⟩ :=
    exists_uniform_pullback_jet_bound v₀ hχ β hR hK_cpt hK_ups hF_smooth hF_cpt hF_tsupp rMax M
  have hFm : 1 ≤ Module.finrank ℝ (SpaceX d) := by rw [finrank_euclideanSpace_fin]; omega
  have hFp : 1 ≤ Module.finrank ℝ (SpaceY n) := by rw [finrank_euclideanSpace_fin]; omega
  have hd_dim : Module.finrank ℝ (SpaceX d) - 1 = d := by rw [finrank_euclideanSpace_fin]; simp
  have hn_dim : Module.finrank ℝ (SpaceY n) - 1 = n := by rw [finrank_euclideanSpace_fin]; simp
  obtain ⟨C_pos, hC_pos_gt, hC_pos⟩ :=
    Microlocal.exists_sphereProd_heightDiff_stationaryPhase hFm hFp θ om
  obtain ⟨C_neg, hC_neg_gt, hC_neg⟩ :=
    Microlocal.exists_sphereProd_heightDiff_stationaryPhase_neg hFm hFp θ om
  let C_sp : ℝ := if isPos then C_pos else C_neg
  have hC_sp_nn : 0 ≤ C_sp := by
    dsimp [C_sp]; cases isPos <;> [exact hC_neg_gt.le; exact hC_pos_gt.le]
  let C : ℝ :=
    (1 / 2 * rMax ^ (d + n - 1) * C_sp * C_A * rMin ^ (-(((d + n + 1 : ℝ) / 2)))) *
      (volume.real (Icc rMin rMax))
  refine ⟨C, by positivity, fun X Y hXY {τ} hτ j ↦ ?_⟩
  dsimp only
  let μSig :=
    ((volume : Measure (SpaceX d)).toSphere).prod ((volume : Measure (SpaceY n)).toSphere)
  let Φ_int : Spacetime d n → ℂ := fun z ↦
    F z * shiftedDyadicAmp v₀ χTil β X Y j z *
      Complex.exp (Complex.I * ((τ * (2 : ℝ) ^ j * phasePhi θ om z : ℝ) : ℂ))
  have hΦ_cont : Continuous Φ_int :=
    (hF_smooth.continuous.mul (continuous_shiftedDyadicAmp v₀ hχ β X Y j)).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp
          (continuous_const.mul (contDiff_phasePhi θ om).continuous))))
  have hΦ_int : Integrable Φ_int (coneMeasure d n) := by
    obtain ⟨B_F0, hB_F0⟩ := hF_smooth.continuous.bounded_above_of_compact_support hF_cpt
    obtain ⟨B_b0, hB_b0⟩ :=
      (continuous_shiftedDyadicAmp v₀ hχ β X Y j).bounded_above_of_compact_support
        (hasCompactSupport_shiftedDyadicAmp v₀ hχ β X Y j)
    obtain ⟨R_F0, hR_F0⟩ := hF_cpt.isBounded.subset_closedBall 0
    refine integrable_coneMeasure_of_continuousOn_bounded_support hΦ_cont.continuousOn
      (B := max B_F0 0 * max B_b0 0) (R := max R_F0 0) (by positivity) (le_max_right _ _)
      (fun z _ ↦ ?_) (fun z _ hnorm ↦ ?_)
    · dsimp [Φ_int]
      rw [norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
      exact mul_le_mul ((hB_F0 z).trans (le_max_left _ _)) ((hB_b0 z).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _)
    · dsimp [Φ_int]
      have hF0 : F z = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
        hnorm.not_ge ((mem_closedBall_zero_iff.mp (hR_F0 hmem)).trans (le_max_left _ _))
      simp [hF0]
  have hRay_eq : cutoffRayIntegral v₀ χTil β X Y θ om κ j τ =
      ∫ z, Φ_int z ∂(coneMeasure d n) := by
    rw [cutoffRayIntegral_eq_shifted]
    refine integral_congr_ae ?_
    have hae : ∀ᵐ z ∂(coneMeasure d n), z ∈ coneC d n := by
      rw [ae_iff]; exact coneMeasure_compl_coneC_eq_zero d n
    filter_upwards [hae] with z hz
    dsimp [Φ_int]; rw [hF_eq hz]
  rw [hRay_eq, integral_coneMeasure_eq hΦ_int]
  let w_nn : ℝ → NNReal := fun r ↦ Real.toNNReal ((1 / 2 : ℝ) * r ^ (d + n - 1))
  let w : ℝ → ℝ≥0∞ := fun r ↦ (w_nn r : ℝ≥0∞)
  let μR := (volume.restrict (Ioi (0 : ℝ))).withDensity w
  let gSig : ℝ → ℂ := fun r ↦ ∫ p : SigmaManifold d n, Φ_int (coneParam p.1 p.2 r) ∂μSig
  have hgSig_int : Integrable gSig μR := by
    let Φ_pol : SigmaManifold d n × ℝ → Spacetime d n := fun q ↦ coneParam q.1.1 q.1.2 q.2
    have hΦ_pol_meas : Measurable Φ_pol := by
      have hx : Continuous (fun p : SigmaManifold d n × ℝ ↦ p.2 • (p.1.1 : SpaceX d)) :=
        continuous_snd.smul (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
      have hy : Continuous (fun p : SigmaManifold d n × ℝ ↦ p.2 • (p.1.2 : SpaceY n)) :=
        continuous_snd.smul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
      have heq : Φ_pol = (fun q : SpaceX d × SpaceY n ↦ mkXY q.1 q.2) ∘
          (fun p : SigmaManifold d n × ℝ ↦
            (p.2 • (p.1.1 : SpaceX d), p.2 • (p.1.2 : SpaceY n))) := by
        ext q; simp [Φ_pol, coneParam_def]
      rw [heq]
      exact (continuous_mkXY_prod.comp (hx.prodMk hy)).measurable
    have hcm : coneMeasure d n = Measure.map Φ_pol (μSig.prod μR) := coneMeasure_def d n
    have hΦ_int' : Integrable Φ_int (Measure.map Φ_pol (μSig.prod μR)) := by
      rw [← hcm]; exact hΦ_int
    exact ((integrable_map_measure hΦ_int'.aestronglyMeasurable
      hΦ_pol_meas.aemeasurable).mp hΦ_int').integral_prod_right
  have hw_meas : Measurable w_nn := continuous_real_toNNReal.measurable.comp (by fun_prop)
  have hI1_int_pos : IntegrableOn (fun r ↦ (w_nn r) • gSig r) (Ioi (0 : ℝ)) :=
    (integrable_withDensity_iff_integrable_smul hw_meas).mp hgSig_int
  let I₁ : ℝ → ℂ := fun r ↦ (((1 / 2 : ℝ) * r ^ (d + n - 1) : ℝ) : ℂ) * gSig r
  have hI1_int : IntegrableOn I₁ (Ioi (0 : ℝ)) := by
    refine hI1_int_pos.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    dsimp [I₁, w_nn]
    rw [NNReal.smul_def, Complex.real_smul, Real.coe_toNNReal _
      (mul_nonneg (by positivity) (pow_nonneg hr.out.le _))]
  let phExp : ℂ :=
    Complex.exp ((if isPos then (1 : ℂ) else -1) *
      Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ))
  let cLead : ℂ :=
    (((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) * phExp /
      ((2 * ((2 : ℝ) ^ j * τ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ)
  let I₀ : ℝ → ℂ := fun r ↦
    cLead * (((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
      (κ (mkXY ((if isPos then r else -r) • θ.1) ((if isPos then r else -r) • om.1)) *
        shiftedDyadicAmp v₀ χTil β X Y j
          (mkXY ((if isPos then r else -r) • θ.1) ((if isPos then r else -r) • om.1))))
  let I₀' : ℝ → ℂ := fun r ↦
    cLead * (((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
      (F (mkXY ((if isPos then r else -r) • θ.1) ((if isPos then r else -r) • om.1)) *
        shiftedDyadicAmp v₀ χTil β X Y j
          (mkXY ((if isPos then r else -r) • θ.1) ((if isPos then r else -r) • om.1))))
  have hI0_eq_on : EqOn I₀ I₀' (Ioi (0 : ℝ)) := by
    intro r hr
    dsimp [I₀, I₀']
    rw [← coneParam_signedSphere θ om isPos r,
      hF_eq (coneParam_mem_coneC (signedSphereX θ isPos) (signedSphereY om isPos) hr)]
  have hI0'_cont : ContinuousOn I₀' (Icc rMin rMax) := by
    have hpow : ContinuousOn (fun r : ℝ ↦ ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ))
        (Icc rMin rMax) :=
      Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.rpow_const fun r hr ↦
        Or.inl (lt_of_lt_of_le hrMin_pos hr.1).ne')
    have hray : Continuous fun r : ℝ ↦
        mkXY ((if isPos then r else -r) • θ.1) ((if isPos then r else -r) • om.1) := by
      have hsc : Continuous fun r : ℝ ↦ if isPos then r else -r := by
        cases isPos <;> [exact continuous_neg; exact continuous_id]
      exact continuous_mkXY_prod.comp
        ((hsc.smul continuous_const).prodMk (hsc.smul continuous_const))
    exact continuousOn_const.mul (hpow.mul
      ((hF_smooth.continuous.comp hray).continuousOn.mul
        ((continuous_shiftedDyadicAmp v₀ hχ β X Y j).comp hray).continuousOn))
  have hI0'_vanish : ∀ r ∈ Ioi (0 : ℝ), r ∉ Icc rMin rMax → I₀' r = 0 := by
    intro r hr hr_not
    have hamp0 : shiftedDyadicAmp v₀ χTil β X Y j
        (mkXY ((if isPos then r else -r) • θ.1) ((if isPos then r else -r) • om.1)) = 0 := by
      rw [← coneParam_signedSphere θ om isPos r, shiftedDyadicAmp_def, dyadicAmp_def,
        coneCutoff_coneParam χTil _ _ hr.out.le, hχ_supp hr_not]
      simp
    dsimp [I₀']; rw [hamp0]; simp
  have hI1_vanish : ∀ r ∈ Ioi (0 : ℝ), r ∉ Icc rMin rMax → I₁ r = 0 := by
    intro r hr hr_not
    have hg0 : gSig r = 0 := by
      refine integral_eq_zero_of_ae (ae_of_all _ fun p ↦ ?_)
      have hamp0 : shiftedDyadicAmp v₀ χTil β X Y j (coneParam p.1 p.2 r) = 0 := by
        rw [shiftedDyadicAmp_def, dyadicAmp_def, coneCutoff_coneParam χTil p.1 p.2 hr.out.le,
          hχ_supp hr_not]
        simp
      simp [Φ_int, hamp0]
    simp [I₁, hg0]
  have hI0'_int_ioi : IntegrableOn I₀' (Ioi (0 : ℝ)) := by
    rw [← integrable_indicator_iff measurableSet_Ioi,
      indicator_Ioi_eq_Icc hrMin_pos hI0'_vanish]
    exact hI0'_cont.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hI0_int_ioi : IntegrableOn I₀ (Ioi (0 : ℝ)) :=
    hI0'_int_ioi.congr_fun hI0_eq_on.symm measurableSet_Ioi
  change ‖(∫ r in Ioi (0 : ℝ), I₁ r) - cLead * _‖ ≤ _
  rw [← integral_const_mul]
  change ‖(∫ r in Ioi (0 : ℝ), I₁ r) - ∫ r in Ioi (0 : ℝ), I₀ r‖ ≤ _
  rw [← integral_sub hI1_int hI0_int_ioi]
  have h_sub_supp : ∫ r in Ioi (0 : ℝ), (I₁ r - I₀ r) =
      ∫ r in Icc rMin rMax, (I₁ r - I₀ r) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc,
      indicator_Ioi_eq_Icc hrMin_pos fun r hr hrn ↦ by
        simp [hI1_vanish r hr hrn, (hI0_eq_on hr).trans (hI0'_vanish r hr hrn)]]
  rw [h_sub_supp]
  have hpt : ∀ r ∈ Icc rMin rMax, ‖I₁ r - I₀ r‖ ≤
      (1 / 2 * rMax ^ (d + n - 1) * C_sp * C_A * rMin ^ (-(((d + n + 1 : ℝ) / 2)))) *
        (2 : ℝ) ^ ((1 + (β.degree : ℝ) - ((d + n + 1 : ℝ) / 2)) * (j : ℝ)) /
        (τ ^ (((d + n + 1 : ℝ) / 2)) * (1 + (2 : ℝ) ^ j) ^ M) := by
    intro r ⟨hr_ge, hr_le⟩
    have hr_pos : 0 < r := lt_of_lt_of_le hrMin_pos hr_ge
    let G : WithLp 2 (SpaceX d × SpaceY n) → ℂ := fun p ↦
      F (r • mkXY p.ofLp.1 p.ofLp.2) *
        shiftedDyadicAmp v₀ χTil β X Y j (r • mkXY p.ofLp.1 p.ofLp.2)
    obtain ⟨hG_smooth, hG_jet⟩ := hC_A X Y hXY j hr_pos.le hr_le
    let A : ℝ := C_A * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) / (1 + (2 : ℝ) ^ j) ^ M
    have hA_nn : 0 ≤ A := by positivity
    have h_lam_pos : 0 < τ * (2 : ℝ) ^ j * r := mul_pos (mul_pos hτ (by positivity)) hr_pos
    have h_inner_eq : gSig r =
        ∫ p : SphereX d × SphereY n,
          Complex.exp (Complex.I *
            ((τ * (2 : ℝ) ^ j * r * (⟪θ.1, p.1.1⟫_ℝ - ⟪om.1, p.2.1⟫_ℝ) : ℝ) : ℂ)) *
            G (WithLp.toLp 2 (p.1.1, p.2.1)) ∂μSig := by
      refine integral_congr_ae (ae_of_all _ fun ⟨ζ, σ⟩ ↦ ?_)
      have hcp : coneParam ζ σ r = r • mkXY ζ.1 σ.1 := by rw [coneParam_def, mkXY_smul]
      have hphi : phasePhi θ om (coneParam ζ σ r) = r * (⟪θ.1, ζ.1⟫_ℝ - ⟪om.1, σ.1⟫_ℝ) := by
        rw [coneParam_def, phasePhi_mkXY, inner_smul_right, inner_smul_right]; ring
      dsimp [Φ_int, G]
      rw [hphi, hcp, show τ * (2 : ℝ) ^ j * (r * (⟪θ.1, ζ.1⟫_ℝ - ⟪om.1, σ.1⟫_ℝ)) =
        τ * (2 : ℝ) ^ j * r * (⟪θ.1, ζ.1⟫_ℝ - ⟪om.1, σ.1⟫_ℝ) by ring]
      ring
    have h_sp : ‖gSig r -
        (((2 * Real.pi / (τ * (2 : ℝ) ^ j * r)) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) * phExp *
          G (WithLp.toLp 2 (signVal isPos • θ.1, signVal isPos • om.1))‖ ≤
        C_sp * A * (τ * (2 : ℝ) ^ j * r) ^ (-(((d + n + 1 : ℝ) / 2))) := by
      rw [h_inner_eq]
      have hG_supp : ∀ (ζ : SphereX d) (σ : SphereY n),
          G (WithLp.toLp 2 (ζ.1, σ.1)) ≠ 0 →
            ‖ζ.1 - signVal isPos • θ.1‖ ≤ 1 / 2 ∧ ‖σ.1 - signVal isPos • om.1‖ ≤ 1 / 2 := by
        intro ζ σ hne
        exact norm_sub_le_of_smul_mkXY_mem_stationaryOpenNbhd hr_pos
          (hF_tsupp (subset_tsupport F (left_ne_zero_of_mul hne))).1
      cases isPos
      · have h_est := hC_neg hA_nn (hG_smooth.of_le (by simp)).contDiffOn
          (fun ζ σ hne ↦ by simpa [signVal, sub_neg_eq_add] using hG_supp ζ σ hne)
          (fun k hk z _ ↦ hG_jet k (by simpa [hd_dim, hn_dim] using hk) z) h_lam_pos
        rw [hd_dim, hn_dim] at h_est
        simpa [C_sp, phExp, signVal, neg_one_smul, neg_mul] using h_est
      · have h_est := hC_pos hA_nn (hG_smooth.of_le (by simp)).contDiffOn
          (fun ζ σ hne ↦ by simpa [signVal] using hG_supp ζ σ hne)
          (fun k hk z _ ↦ hG_jet k (by simpa [hd_dim, hn_dim] using hk) z) h_lam_pos
        rw [hd_dim, hn_dim] at h_est
        simpa [C_sp, phExp, signVal, one_smul, one_mul] using h_est
    have hI0_eq_inner : I₀ r = (((1 / 2 : ℝ) * r ^ (d + n - 1) : ℝ) : ℂ) *
        ((((2 * Real.pi / (τ * (2 : ℝ) ^ j * r)) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) * phExp *
          G (WithLp.toLp 2 (signVal isPos • θ.1, signVal isPos • om.1))) := by
      have hG_pt : G (WithLp.toLp 2 (signVal isPos • θ.1, signVal isPos • om.1)) =
          κ (mkXY ((if isPos then r else -r) • θ.1) ((if isPos then r else -r) • om.1)) *
            shiftedDyadicAmp v₀ χTil β X Y j
              (mkXY ((if isPos then r else -r) • θ.1) ((if isPos then r else -r) • om.1)) := by
        have hpt_eq : r • mkXY (signVal isPos • θ.1) (signVal isPos • om.1) =
            mkXY ((if isPos then r else -r) • θ.1) ((if isPos then r else -r) • om.1) := by
          cases isPos <;> simp [signVal, ← mkXY_smul]
        dsimp [G]
        rw [hpt_eq, ← coneParam_signedSphere θ om isPos r,
          hF_eq (coneParam_mem_coneC (signedSphereX θ isPos) (signedSphereY om isPos) hr_pos)]
      have h_pref_c : (((1 / 2 : ℝ) * r ^ (d + n - 1) : ℝ) : ℂ) *
          (((2 * Real.pi / (τ * (2 : ℝ) ^ j * r)) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) =
          ((((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) /
            ((2 * ((2 : ℝ) ^ j * τ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ)) *
            ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) := by
        exact_mod_cast r_prefactor_eq hd hn hτ hr_pos j
      dsimp [I₀, cLead]
      rw [← hG_pt]
      calc (((((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) * phExp /
            ((2 * ((2 : ℝ) ^ j * τ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ)) *
          (((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
            G (WithLp.toLp 2 (signVal isPos • θ.1, signVal isPos • om.1))))
          = (((((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) /
                ((2 * ((2 : ℝ) ^ j * τ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ)) *
              ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ)) *
              (phExp * G (WithLp.toLp 2 (signVal isPos • θ.1, signVal isPos • om.1))) := by ring
        _ = _ := by rw [← h_pref_c]; ring
    rw [hI0_eq_inner]
    dsimp [I₁]
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hr_pos.le _))]
    exact (mul_le_mul_of_nonneg_left h_sp
      (mul_nonneg (by positivity) (pow_nonneg hr_pos.le _))).trans
      (remainder_rpow_bound rMin rMax C_sp C_A hrMin_pos hC_sp_nn hC_A_nn hτ hr_ge hr_le
        j β.degree M)
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint_norm : IntegrableOn (fun r ↦ ‖I₁ r - I₀ r‖) (Icc rMin rMax) :=
    ((hI1_int.sub hI0_int_ioi).mono_set (s := Icc rMin rMax)
      fun r hr ↦ lt_of_lt_of_le hrMin_pos hr.1).norm
  refine (setIntegral_mono_on hint_norm
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpt).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul]
  dsimp [C]; ring

/-- **Lemma 7, positive stationary ray**: around $(r^* \theta, r^* \omega)$ with $r^* > 0$,
there is an open
neighborhood $U \subseteq \mathbb{R}^{N+2}$ with compact closure, disjoint from the singular sets
$\mathcal{C}_0 \cup \mathcal{C}_1$ and from the opposite ray $\{-r\theta, -r\omega : r > 0\}$
on $\mathcal{C}$, on which every $\varkappa \in C_0^\infty(\mathcal{C} \cap U)$ admits the
stationary-phase asymptotic expansion for $I^\beta_{\varkappa, j}(\tau)$. -/
theorem lemma7_stationary_pos {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) {θ : SphereX d} {om : SphereY n}
    (hnt : headCoord θ.1 + headCoord om.1 ≠ 0) {R : ℝ} (hR : 0 ≤ R)
    {rStar : ℝ} (hrStar : 0 < rStar) :
    ∃ U : Set (Spacetime d n),
      IsOpen U ∧ mkXY (rStar • θ.1) (rStar • om.1) ∈ U ∧ IsCompact (closure U) ∧
        coneC d n ∩ U ⊆ coneC d n \ (coneC0 d n ∪ coneC1 d n) ∧
        (∀ r : ℝ, 0 < r → mkXY ((-r) • θ.1) ((-r) • om.1) ∉ coneC d n ∩ U) ∧
        ∀ ⦃κ : Spacetime d n → ℂ⦄, IsSmoothConeCutoff (coneC d n ∩ U) κ → ∀ M : ℕ,
          ∃ C ≥ 0, ∀ (X : SpaceX d) (Y : SpaceY n), ‖X‖ + ‖Y‖ ≤ R →
            ∀ {τ : ℝ}, 0 < τ → ∀ j : ℤ,
              let lead :=
                (((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) /
                  ((2 * ((2 : ℝ) ^ j * τ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) *
                ∫ r in Ioi (0 : ℝ),
                  ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
                    (κ (mkXY (r • θ.1) (r • om.1)) *
                      shiftedDyadicAmp v₀ χTil β X Y j (mkXY (r • θ.1) (r • om.1)))
              ‖cutoffRayIntegral v₀ χTil β X Y θ om κ j τ - lead‖ ≤
                C * (2 : ℝ) ^ ((1 + (β.degree : ℝ) - ((d + n + 1 : ℝ) / 2)) * (j : ℝ)) /
                  (τ ^ (((d + n + 1 : ℝ) / 2)) * (1 + (2 : ℝ) ^ j) ^ M) := by
  obtain ⟨U, hU_open, hz, hK, hsub, hopp, hest⟩ :=
    lemma7_stationary_aux hd hn v₀ hχ β hnt hR hrStar true
  refine ⟨U, hU_open, by simpa [signVal] using hz, hK, hsub,
    fun r hr ↦ by simpa [signVal] using hopp r hr, fun {κ} hκ M ↦ ?_⟩
  obtain ⟨C, hC_nn, hC⟩ := hest hκ M
  exact ⟨C, hC_nn, fun X Y hXY {τ} hτ j ↦ by simpa using hC X Y hXY hτ j⟩

/-- **Lemma 7, negative stationary ray**: around $(-r^* \theta, -r^* \omega)$ with $r^* > 0$,
there is an open
neighborhood $U \subseteq \mathbb{R}^{N+2}$ with compact closure, disjoint from
$\mathcal{C}_0 \cup \mathcal{C}_1$ and from the positive ray $\{(r\theta, r\omega) : r > 0\}$ on
$\mathcal{C}$, on which every $\varkappa \in C_0^\infty(\mathcal{C} \cap U)$ admits the
stationary-phase asymptotic expansion for $I^\beta_{\varkappa, j}(\tau)$. -/
theorem lemma7_stationary_neg {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) {θ : SphereX d} {om : SphereY n}
    (hnt : headCoord θ.1 + headCoord om.1 ≠ 0) {R : ℝ} (hR : 0 ≤ R)
    {rStar : ℝ} (hrStar : 0 < rStar) :
    ∃ U : Set (Spacetime d n),
      IsOpen U ∧ mkXY ((-rStar) • θ.1) ((-rStar) • om.1) ∈ U ∧ IsCompact (closure U) ∧
        coneC d n ∩ U ⊆ coneC d n \ (coneC0 d n ∪ coneC1 d n) ∧
        (∀ r : ℝ, 0 < r → mkXY (r • θ.1) (r • om.1) ∉ coneC d n ∩ U) ∧
        ∀ ⦃κ : Spacetime d n → ℂ⦄, IsSmoothConeCutoff (coneC d n ∩ U) κ → ∀ M : ℕ,
          ∃ C ≥ 0, ∀ (X : SpaceX d) (Y : SpaceY n), ‖X‖ + ‖Y‖ ≤ R →
            ∀ {τ : ℝ}, 0 < τ → ∀ j : ℤ,
              let lead :=
                (((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) *
                  Complex.exp (-Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) /
                  ((2 * ((2 : ℝ) ^ j * τ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) *
                ∫ r in Ioi (0 : ℝ),
                  ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
                    (κ (mkXY ((-r) • θ.1) ((-r) • om.1)) *
                      shiftedDyadicAmp v₀ χTil β X Y j (mkXY ((-r) • θ.1) ((-r) • om.1)))
              ‖cutoffRayIntegral v₀ χTil β X Y θ om κ j τ - lead‖ ≤
                C * (2 : ℝ) ^ ((1 + (β.degree : ℝ) - ((d + n + 1 : ℝ) / 2)) * (j : ℝ)) /
                  (τ ^ (((d + n + 1 : ℝ) / 2)) * (1 + (2 : ℝ) ^ j) ^ M) := by
  obtain ⟨U, hU_open, hz, hK, hsub, hopp, hest⟩ :=
    lemma7_stationary_aux hd hn v₀ hχ β hnt hR hrStar false
  refine ⟨U, hU_open, by simpa [signVal] using hz, hK, hsub,
    fun r hr ↦ by simpa [signVal] using hopp r hr, fun {κ} hκ M ↦ ?_⟩
  obtain ⟨C, hC_nn, hC⟩ := hest hκ M
  exact ⟨C, hC_nn, fun X Y hXY {τ} hτ j ↦ by simpa using hC X Y hXY hτ j⟩

private theorem rayIntegral_eq_zero_of_disjoint {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ))
    (χTil : ℝ → ℝ) (β : MultiIndex ((d + 1) + (n + 1))) (X : SpaceX d) (Y : SpaceY n)
    (θ : SphereX d) (om : SphereY n) {U : Set (Spacetime d n)} {κ : Spacetime d n → ℂ}
    (hκ : IsSmoothConeCutoff (coneC d n ∩ U) κ) (j : ℤ) (isPos : Bool)
    (hdisj : ∀ r : ℝ, 0 < r →
      mkXY ((if isPos then r else -r) • θ.1) ((if isPos then r else -r) • om.1) ∉
        coneC d n ∩ U) :
    ∫ r in Ioi (0 : ℝ),
      ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
        (κ (mkXY ((if isPos then r else -r) • θ.1) ((if isPos then r else -r) • om.1)) *
          shiftedDyadicAmp v₀ χTil β X Y j
            (mkXY ((if isPos then r else -r) • θ.1) ((if isPos then r else -r) • om.1))) = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
  have hmemC :
      mkXY ((if isPos then r else -r) • θ.1) ((if isPos then r else -r) • om.1) ∈ coneC d n := by
    rw [← coneParam_signedSphere θ om isPos r]
    exact coneParam_mem_coneC (signedSphereX θ isPos) (signedSphereY om isPos) hr
  have hκ0 :
      κ (mkXY ((if isPos then r else -r) • θ.1) ((if isPos then r else -r) • om.1)) = 0 := by
    by_contra hne
    exact hdisj r hr (hκ.tsupport_subset ⟨⟨_, hmemC⟩, subset_tsupport _ hne, rfl⟩)
  rw [hκ0, zero_mul, mul_zero]

/-- **Lemma 7, combined stationary cover**: around every point $(\xi^*, \eta^*) \in
\mathcal{C}_{\mathrm{st}}$, there
exists an open neighborhood $U \subseteq \mathbb{R}^{N+2}$ with compact closure and
$\mathcal{C} \cap U \subseteq \mathcal{C} \setminus (\mathcal{C}_0 \cup \mathcal{C}_1)$ on
which every $\varkappa \in C_0^\infty(\mathcal{C} \cap U)$ satisfies the two-branch
stationary-phase asymptotic estimate (with the opposite-branch integral vanishing identically). -/
theorem lemma7_stationary_cover {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) {θ : SphereX d} {om : SphereY n}
    (hnt : headCoord θ.1 + headCoord om.1 ≠ 0) {R : ℝ} (hR : 0 ≤ R)
    {zStar : Spacetime d n} (hzStar : zStar ∈ stationaryRays θ om) :
    ∃ U : Set (Spacetime d n),
      IsOpen U ∧ zStar ∈ U ∧ IsCompact (closure U) ∧
        coneC d n ∩ U ⊆ coneC d n \ (coneC0 d n ∪ coneC1 d n) ∧
        ∀ ⦃κ : Spacetime d n → ℂ⦄, IsSmoothConeCutoff (coneC d n ∩ U) κ → ∀ M : ℕ,
          ∃ C ≥ 0, ∀ (X : SpaceX d) (Y : SpaceY n), ‖X‖ + ‖Y‖ ≤ R →
            ∀ {τ : ℝ}, 0 < τ → ∀ j : ℤ,
              let leadPos :=
                (((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) /
                  ((2 * ((2 : ℝ) ^ j * τ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) *
                ∫ r in Ioi (0 : ℝ),
                  ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
                    (κ (mkXY (r • θ.1) (r • om.1)) *
                      shiftedDyadicAmp v₀ χTil β X Y j (mkXY (r • θ.1) (r • om.1)))
              let leadNeg :=
                (((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) *
                  Complex.exp (-Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) /
                  ((2 * ((2 : ℝ) ^ j * τ) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) *
                ∫ r in Ioi (0 : ℝ),
                  ((r ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
                    (κ (mkXY ((-r) • θ.1) ((-r) • om.1)) *
                      shiftedDyadicAmp v₀ χTil β X Y j (mkXY ((-r) • θ.1) ((-r) • om.1)))
              ‖cutoffRayIntegral v₀ χTil β X Y θ om κ j τ - (leadPos + leadNeg)‖ ≤
                C * (2 : ℝ) ^ ((1 + (β.degree : ℝ) - ((d + n + 1 : ℝ) / 2)) * (j : ℝ)) /
                  (τ ^ (((d + n + 1 : ℝ) / 2)) * (1 + (2 : ℝ) ^ j) ^ M) := by
  rcases mem_stationaryRays_iff.mp hzStar with ⟨rStar, hrStar, rfl | rfl⟩
  · obtain ⟨U, hU_open, hz, hK, hsub, hopp, hest⟩ :=
      lemma7_stationary_pos hd hn v₀ hχ β hnt hR hrStar
    refine ⟨U, hU_open, hz, hK, hsub, fun {κ} hκ M ↦ ?_⟩
    obtain ⟨C, hC_nn, hC⟩ := hest hκ M
    refine ⟨C, hC_nn, fun X Y hXY {τ} hτ j ↦ ?_⟩
    have hneg0 := rayIntegral_eq_zero_of_disjoint v₀ χTil β X Y θ om hκ j false hopp
    dsimp at hneg0
    dsimp only
    rw [hneg0, mul_zero, add_zero]
    exact hC X Y hXY hτ j
  · obtain ⟨U, hU_open, hz, hK, hsub, hopp, hest⟩ :=
      lemma7_stationary_neg hd hn v₀ hχ β hnt hR hrStar
    refine ⟨U, hU_open, hz, hK, hsub, fun {κ} hκ M ↦ ?_⟩
    obtain ⟨C, hC_nn, hC⟩ := hest hκ M
    refine ⟨C, hC_nn, fun X Y hXY {τ} hτ j ↦ ?_⟩
    have hpos0 := rayIntegral_eq_zero_of_disjoint v₀ χTil β X Y θ om hκ j true hopp
    dsimp at hpos0
    dsimp only
    rw [hpos0, mul_zero, zero_add]
    exact hC X Y hXY hτ j

end Papers.arxiv_2605_05839

end
