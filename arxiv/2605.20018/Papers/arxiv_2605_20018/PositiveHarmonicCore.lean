module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José G. Llorente, Artur Nicolau, "The Law
   of the iterated logaritm for smooth functions", arXiv:2605.20018,
   https://arxiv.org/abs/2605.20018. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2605_20018.Defs

import PaperLib.Analysis.PDE.HarmonicGradientBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic

/-!
# Positive Harmonic Functions in the Upper Half-Space (Corollary 1.3 and Section 5)

This module develops the harmonic-analysis prerequisites for Corollary 1.3
(`\label{positiveharmonic}`) and the Section 5 sharpness analysis of $A^2(v)$ in Llorente and
Nicolau (*The Law of the Iterated Logarithm for smooth functions*, `arXiv:2605.20018`, lines
306–326 and 804–849):

* `squareFuncPosHarmonic`: the radial-vertical square function
  $A^2(v)(x, y) = \int_y^1 \frac{t |\nabla v(x, t)|^2}{v(x, t)^2} \, dt$.
* `IsPosHarmonicHalfSpace`: predicate for positive harmonic functions on $\mathbb{R}^{d+1}_+$.
* `harnack_log_oscillation_le`: logarithmic oscillation bound
  $|\log v(x, y) - \log v(x, 1)| \leq C \log(1 / y)$ for $0 < y \leq 1/2$.
* `log_posHarmonic_inBEClass`: membership of $\log v$ in $\mathcal{B}_{B, C}$ for uniform constants
  $B, C > 0$ depending only on $d$.
* `integral_laplacian_log_posHarmonic_eq`: the identity
  $\int_y^1 t \Delta(\log v)(x, t) \, dt = -A^2(v)(x, y)$.
* `squareFuncPosHarmonic_le_const_mul_log` and `exists_posHarmonic_squareFunc_ge_const_mul_log`:
  the sharp logarithmic bound $A^2(v)(x, y) \leq B \log(1 / y)$ and a positive harmonic function
  achieving the converse lower bound $C \log(1 / y) \leq A^2(v)(x, y)$.
* `bddAbove_of_sup_mul_le`: elementary bound showing why a multiplicative growth condition across
  scales $(y, C_1 y)$ for all $0 < y \leq 1/2$ forces a continuous positive function to remain
  bounded above on $(0, 1/2]$.
-/

public section

namespace Papers.arxiv_2605_20018

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped InnerProductSpace Laplacian

/-! ### Core Definitions -/

/-- The square function $A^2(v)(x, y) = \int_y^1 \frac{t |\nabla v(x, t)|^2}{v(x, t)^2} \, dt$
for a positive harmonic function $v$ in the upper half-space $\mathbb{R}^{d+1}_+$. -/
noncomputable def squareFuncPosHarmonic {d : ℕ} (v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : ℝ :=
  ∫ t in y..1, t * gradNormHalfSpace v x t ^ 2 / v (x, t) ^ 2

@[simp]
theorem squareFuncPosHarmonic_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    squareFuncPosHarmonic v x y =
      ∫ t in y..1, t * gradNormHalfSpace v x t ^ 2 / v (x, t) ^ 2 := by
  rfl

/-- Predicate stating that `v` is positive and harmonic on the upper half-space
$\mathbb{R}^{d+1}_+$. -/
def IsPosHarmonicHalfSpace {d : ℕ} (v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) : Prop :=
  InnerProductSpace.HarmonicOnNhd (liftHalfSpace v)
      {z : EuclideanSpace ℝ (Fin (d + 1)) | 0 < z (Fin.last d)} ∧
    ∀ p ∈ UpperHalfSpaceRd d, 0 < v p

@[simp]
theorem isPosHarmonicHalfSpace_iff {d : ℕ} (v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    IsPosHarmonicHalfSpace v ↔
      InnerProductSpace.HarmonicOnNhd (liftHalfSpace v)
          {z : EuclideanSpace ℝ (Fin (d + 1)) | 0 < z (Fin.last d)} ∧
        ∀ p ∈ UpperHalfSpaceRd d, 0 < v p := by
  exact Iff.rfl

/-! ### Private Half-Space Transfer Helpers -/

private lemma halfSpaceEquiv_symm_snd {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    ((halfSpaceEquiv d).symm z).2 = z (Fin.last d) := by
  have h := halfSpaceEquiv_apply_last d ((halfSpaceEquiv d).symm z).1 ((halfSpaceEquiv d).symm z).2
  simpa using h.symm

private lemma halfSpaceEquiv_symm_mem_upperHalfSpaceRd {d : ℕ}
    {z : EuclideanSpace ℝ (Fin (d + 1))} (hz : 0 < z (Fin.last d)) :
    (halfSpaceEquiv d).symm z ∈ UpperHalfSpaceRd d := by
  rw [mem_upperHalfSpaceRd, halfSpaceEquiv_symm_snd]
  exact hz

private lemma halfSpaceEquiv_mem_upperHalfSpace_iff {d : ℕ} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    0 < (halfSpaceEquiv d p) (Fin.last d) ↔ p ∈ UpperHalfSpaceRd d := by
  rw [mem_upperHalfSpaceRd]
  have hp : (halfSpaceEquiv d p) (Fin.last d) = p.2 := by
    change (halfSpaceEquiv d (p.1, p.2)) (Fin.last d) = p.2
    exact halfSpaceEquiv_apply_last d p.1 p.2
  rw [hp]

private lemma liftHalfSpace_log_eq {d : ℕ} (v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    liftHalfSpace (fun p ↦ Real.log (v p)) = fun w ↦ Real.log (liftHalfSpace v w) := by
  funext w
  rw [liftHalfSpace_apply, liftHalfSpace_apply]

private lemma closedBall_halfSpace_subset {d : ℕ} {z : EuclideanSpace ℝ (Fin (d + 1))}
    (hz : 0 < z (Fin.last d)) :
    Metric.closedBall z (z (Fin.last d) / 2) ⊆
      {w : EuclideanSpace ℝ (Fin (d + 1)) | 0 < w (Fin.last d)} := by
  intro w hw
  have hdist : dist w z ≤ z (Fin.last d) / 2 := mem_closedBall.mp hw
  have hcoord : |w (Fin.last d) - z (Fin.last d)| ≤ dist w z := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using
      PiLp.norm_apply_le (p := 2) (w - z) (Fin.last d)
  have h1 := (abs_le.mp (hcoord.trans hdist)).1
  change 0 < w (Fin.last d)
  linarith

private lemma liftHalfSpace_pos_of_isPosHarmonic {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hv : IsPosHarmonicHalfSpace v)
    {z : EuclideanSpace ℝ (Fin (d + 1))} (hz : 0 < z (Fin.last d)) :
    0 < liftHalfSpace v z := by
  rw [liftHalfSpace_apply]
  exact ((isPosHarmonicHalfSpace_iff v).mp hv).2 _
    (halfSpaceEquiv_symm_mem_upperHalfSpaceRd hz)

private lemma y_mul_gradNormHalfSpace_log_le {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hv : IsPosHarmonicHalfSpace v)
    (x : EuclideanSpace ℝ (Fin d)) {y : ℝ} (hy : 0 < y) :
    y * gradNormHalfSpace (fun p ↦ Real.log (v p)) x y ≤
      16 * ((finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) : ℝ) + 1) *
        2 ^ finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
  rcases (isPosHarmonicHalfSpace_iff v).mp hv with ⟨hv_harm, _⟩
  set n : ℕ := finrank ℝ (EuclideanSpace ℝ (Fin (d + 1)))
  set V := liftHalfSpace v
  set z := halfSpaceEquiv d (x, y)
  have hz : 0 < z (Fin.last d) := by
    simpa [z, halfSpaceEquiv_apply_last] using hy
  have hz_eq : z (Fin.last d) = y := halfSpaceEquiv_apply_last d x y
  have hsub : closedBall z (y / 2) ⊆ {w : EuclideanSpace ℝ (Fin (d + 1)) | 0 < w (Fin.last d)} := by
    simpa [hz_eq] using closedBall_halfSpace_subset hz
  have hv_ball : HarmonicOnNhd V (closedBall z (y / 2)) := hv_harm.mono hsub
  have hv_nonneg : ∀ w ∈ ball z (y / 2), 0 ≤ V w := fun w hw ↦
    (liftHalfSpace_pos_of_isPosHarmonic hv (hsub (ball_subset_closedBall hw))).le
  have hbound := hv_ball.norm_fderiv_le_div_mul (by positivity : 0 < y / 2) hv_nonneg
  have hVz_pos : 0 < V z := liftHalfSpace_pos_of_isPosHarmonic hv hz
  have hV_diff : DifferentiableAt ℝ V z :=
    ((hv_harm z hz).1).differentiableAt (by decide)
  have hlog_deriv :
      HasFDerivAt (fun w ↦ Real.log (V w)) ((V z)⁻¹ • fderiv ℝ V z) z :=
    (Real.hasDerivAt_log hVz_pos.ne').comp_hasFDerivAt z hV_diff.hasFDerivAt
  have hgrad_eq : gradNormHalfSpace (fun p ↦ Real.log (v p)) x y =
      (V z)⁻¹ * ‖fderiv ℝ V z‖ := by
    rw [gradNormHalfSpace_def, liftHalfSpace_log_eq, hlog_deriv.fderiv, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hVz_pos)]
  rw [hgrad_eq]
  have h_inv_mul : y * ((V z)⁻¹ * ‖fderiv ℝ V z‖) ≤
      y * ((V z)⁻¹ * (8 * ((n : ℝ) + 1) * 2 ^ n * V z / (y / 2))) := by
    gcongr
  refine h_inv_mul.trans_eq ?_
  field_simp [hy.ne', hVz_pos.ne']
  ring

private lemma contDiffOn_three_log_posHarmonic {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hv : IsPosHarmonicHalfSpace v) :
    ContDiffOn ℝ 3 (fun p ↦ Real.log (v p)) (UpperHalfSpaceRd d) := by
  rcases (isPosHarmonicHalfSpace_iff v).mp hv with ⟨hv_harm, hv_pos⟩
  intro p hp
  set z := halfSpaceEquiv d p
  have hz : 0 < z (Fin.last d) := halfSpaceEquiv_mem_upperHalfSpace_iff.mpr hp
  have hV_ana : AnalyticAt ℝ (liftHalfSpace v) z := (hv_harm z hz).analyticAt
  have hV_c3 : ContDiffAt ℝ 3 (liftHalfSpace v) z := hV_ana.contDiffAt
  have hv_comp : ContDiffAt ℝ 3 (fun q ↦ liftHalfSpace v (halfSpaceEquiv d q)) p :=
    hV_c3.comp p (halfSpaceEquiv d).contDiff.contDiffAt
  have hv_eq : (fun q ↦ liftHalfSpace v (halfSpaceEquiv d q)) = v := by
    funext q
    rw [liftHalfSpace_apply, (halfSpaceEquiv d).symm_apply_apply]
  rw [hv_eq] at hv_comp
  have hlog : ContDiffAt ℝ 3 Real.log (v p) :=
    (Real.contDiffAt_log (n := 3)).mpr (hv_pos p hp).ne'
  exact (hlog.comp p hv_comp).contDiffWithinAt

private lemma abs_partialY_le_gradNormHalfSpace {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (UpperHalfSpaceRd d))
    (x : EuclideanSpace ℝ (Fin d)) {y : ℝ} (hy : 0 < y) :
    |partialY u x y| ≤ gradNormHalfSpace u x y := by
  have hopen : IsOpen (UpperHalfSpaceRd d) := isOpen_upperHalfSpaceRd d
  have hmem : (x, y) ∈ UpperHalfSpaceRd d := mem_upperHalfSpaceRd.mpr hy
  have hdiff_u : DifferentiableAt ℝ u (x, y) :=
    (hu.contDiffAt (hopen.mem_nhds hmem)).differentiableAt one_ne_zero
  have hhas_symm :
      HasFDerivAt (⇑(halfSpaceEquiv d).symm)
        ((halfSpaceEquiv d).symm :
          EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ)
        (halfSpaceEquiv d (x, y)) :=
    (halfSpaceEquiv d).symm.hasFDerivAt
  have hcomp :
      HasFDerivAt (liftHalfSpace u)
        ((fderiv ℝ u (x, y)).comp
          ((halfSpaceEquiv d).symm :
            EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ))
        (halfSpaceEquiv d (x, y)) := by
    have hdiff_u' : DifferentiableAt ℝ u ((halfSpaceEquiv d).symm (halfSpaceEquiv d (x, y))) := by
      simpa using hdiff_u
    simpa [liftHalfSpace_def, Function.comp_def] using
      hdiff_u'.hasFDerivAt.comp (halfSpaceEquiv d (x, y)) hhas_symm
  let e : EuclideanSpace ℝ (Fin (d + 1)) := halfSpaceEquiv d (0, 1)
  have he_norm : ‖e‖ = 1 := by
    have he_eq : e = EuclideanSpace.single (Fin.last d) (1 : ℝ) := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [e, halfSpaceEquiv_apply_last]
      · intro j
        simp [e, halfSpaceEquiv_apply_castSucc]
    rw [he_eq]
    simp [PiLp.norm_single]
  have hval : fderiv ℝ (liftHalfSpace u) (halfSpaceEquiv d (x, y)) e = partialY u x y := by
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, partialY_def]
    simp [e]
  rw [← hval, ← Real.norm_eq_abs, gradNormHalfSpace_def]
  simpa [he_norm] using (fderiv ℝ (liftHalfSpace u) (halfSpaceEquiv d (x, y))).le_opNorm e

/-! ### Main Estimates for Positive Harmonic Functions -/

/-- Logarithmic Harnack oscillation estimate (`main.tex`, lines 307–309): there exists a
dimension-dependent constant $C = C(d) > 0$ such that every positive harmonic function $v$ on
$\mathbb{R}^{d+1}_+$ satisfies $|\log v(x, y) - \log v(x, 1)| \leq C \log(1 / y)$ for all
$x \in \mathbb{R}^d$ and $0 < y \leq 1/2$. -/
theorem harnack_log_oscillation_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ v, IsPosHarmonicHalfSpace v →
        ∀ x : EuclideanSpace ℝ (Fin d), ∀ y ∈ Set.Ioc (0 : ℝ) (1 / 2),
          |Real.log (v (x, y)) - Real.log (v (x, 1))| ≤ C * Real.log (1 / y) := by
  set n : ℕ := finrank ℝ (EuclideanSpace ℝ (Fin (d + 1)))
  set C : ℝ := 16 * ((n : ℝ) + 1) * 2 ^ n
  refine ⟨C, by positivity, fun v hv x y hy ↦ ?_⟩
  have hy_pos : 0 < y := hy.1
  have hy_le : y ≤ 1 := le_trans hy.2 (by norm_num)
  let u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ Real.log (v p)
  have hu3 : ContDiffOn ℝ 3 u (UpperHalfSpaceRd d) := contDiffOn_three_log_posHarmonic hv
  have hu1 : ContDiffOn ℝ 1 u (UpperHalfSpaceRd d) := hu3.of_le (by norm_num)
  have hopen : IsOpen (UpperHalfSpaceRd d) := isOpen_upperHalfSpaceRd d
  have hcont_fderiv : ContinuousOn (fderiv ℝ u) (UpperHalfSpaceRd d) :=
    hu1.continuousOn_fderiv_of_isOpen hopen le_rfl
  let g : ℝ → ℝ := fun t ↦ u (x, t)
  have hderiv : ∀ t ∈ uIcc y 1, HasDerivAt g (partialY u x t) t := by
    intro t ht
    rw [uIcc_of_le hy_le] at ht
    have ht_pos : 0 < t := hy_pos.trans_le ht.1
    have hmem : (x, t) ∈ UpperHalfSpaceRd d := mem_upperHalfSpaceRd.mpr ht_pos
    have hdiff_u : DifferentiableAt ℝ u (x, t) :=
      (hu1.contDiffAt (hopen.mem_nhds hmem)).differentiableAt one_ne_zero
    have hline : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    change HasDerivAt (fun s ↦ u (x, s)) (partialY u x t) t
    rw [partialY_def]
    exact hdiff_u.hasFDerivAt.comp_hasDerivAt t hline
  have hcont_deriv : ContinuousOn (partialY u x) (uIcc y 1) := by
    rw [uIcc_of_le hy_le]
    have hmap : MapsTo (fun t : ℝ ↦ (x, t)) (Icc y 1) (UpperHalfSpaceRd d) := fun t ht ↦
      mem_upperHalfSpaceRd.mpr (hy_pos.trans_le ht.1)
    have hfd_t : ContinuousOn (fun t : ℝ ↦ fderiv ℝ u (x, t)) (Icc y 1) :=
      hcont_fderiv.comp (continuousOn_const.prodMk continuousOn_id) hmap
    have h_eq : partialY u x = fun t ↦ fderiv ℝ u (x, t) (0, 1) :=
      funext fun t ↦ partialY_def u x t
    rw [h_eq]
    exact hfd_t.clm_apply continuousOn_const
  have hint_deriv : IntervalIntegrable (partialY u x) volume y 1 :=
    hcont_deriv.intervalIntegrable
  have hftc : ∫ t in y..1, partialY u x t = g 1 - g y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_deriv
  have hint_abs : IntervalIntegrable (fun t ↦ |partialY u x t|) volume y 1 :=
    (continuous_abs.comp_continuousOn hcont_deriv).intervalIntegrable
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ C * t⁻¹) volume y 1 := by
    have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (uIcc y 1) := by
      rw [uIcc_of_le hy_le]
      exact continuousOn_inv₀.mono fun t ht ↦ ne_of_gt (hy_pos.trans_le ht.1)
    exact (hinv.const_mul C).intervalIntegrable
  have hmono : ∫ t in y..1, |partialY u x t| ≤ ∫ t in y..1, C * t⁻¹ := by
    refine intervalIntegral.integral_mono_on hy_le hint_abs hint_rhs fun t ht ↦ ?_
    have ht_pos : 0 < t := hy_pos.trans_le ht.1
    have h1 := abs_partialY_le_gradNormHalfSpace hu1 x ht_pos
    have h2 := y_mul_gradNormHalfSpace_log_le hv x ht_pos
    have h3 : gradNormHalfSpace u x t ≤ C * t⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ ht_pos, mul_comm]
      exact h2
    exact h1.trans h3
  have heval : ∫ t in y..1, C * t⁻¹ = C * Real.log (1 / y) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hy_pos zero_lt_one]
  calc
    |Real.log (v (x, y)) - Real.log (v (x, 1))| = |g 1 - g y| := by
      simp [g, u, abs_sub_comm]
    _ = ‖∫ t in y..1, partialY u x t‖ := by
      rw [hftc, Real.norm_eq_abs]
    _ ≤ ∫ t in y..1, ‖partialY u x t‖ := intervalIntegral.norm_integral_le_integral_norm hy_le
    _ = ∫ t in y..1, |partialY u x t| := by
      simp [Real.norm_eq_abs]
    _ ≤ ∫ t in y..1, C * t⁻¹ := hmono
    _ = C * Real.log (1 / y) := heval

/-- Core Section 5 reduction (`main.tex`, lines 805–816): there exist constants $B, C > 0$
depending only on $d$ with $C \leq B$ such that $\log v \in \mathcal{B}_{B, C}$ for every
positive harmonic function $v$ in $\mathbb{R}^{d+1}_+$. -/
theorem log_posHarmonic_inBEClass (d : ℕ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ C ≤ B ∧
      ∀ v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ, IsPosHarmonicHalfSpace v →
        InBEClass (fun _ ↦ B) (fun _ ↦ C) (fun p ↦ Real.log (v p)) := by
  obtain ⟨C, hC_pos, hC_bound⟩ := HarmonicOnNhd.norm_fderiv_laplacian_log_le d
  set n : ℕ := finrank ℝ (EuclideanSpace ℝ (Fin (d + 1)))
  set B₀ : ℝ := 16 * ((n : ℝ) + 1) * 2 ^ n
  set B : ℝ := max B₀ C
  refine ⟨B, C, lt_of_lt_of_le hC_pos (le_max_right B₀ C), hC_pos, le_max_right B₀ C, fun v hv ↦ ?_⟩
  have hu3 : ContDiffOn ℝ 3 (fun p ↦ Real.log (v p)) (UpperHalfSpaceRd d) :=
    contDiffOn_three_log_posHarmonic hv
  have hu1 : ContDiffOn ℝ 1 (fun p ↦ Real.log (v p)) (UpperHalfSpaceRd d) :=
    hu3.of_le (by norm_num)
  rw [inBEClass_iff]
  refine ⟨hu3, ?_, fun x y hy ↦ ?_⟩
  · rw [inBClass_iff]
    refine ⟨hu1, fun x y hy ↦ ?_⟩
    exact (y_mul_gradNormHalfSpace_log_le hv x hy.1).trans (le_max_left B₀ C)
  · rcases (isPosHarmonicHalfSpace_iff v).mp hv with ⟨hv_harm, _⟩
    set z := halfSpaceEquiv d (x, y)
    have hz : 0 < z (Fin.last d) := by
      simpa [z, halfSpaceEquiv_apply_last] using hy.1
    have hz_eq : z (Fin.last d) = y := halfSpaceEquiv_apply_last d x y
    have hV_pos : ∀ w : EuclideanSpace ℝ (Fin (d + 1)), 0 < w (Fin.last d) →
        0 < liftHalfSpace v w := fun w hw ↦ liftHalfSpace_pos_of_isPosHarmonic hv hw
    have hlap := hC_bound (liftHalfSpace v) hv_harm hV_pos z hz
    rw [gradLaplacianNormHalfSpace_def, liftHalfSpace_log_eq]
    simpa [z, hz_eq] using hlap

/-- Identity relating the weighted Laplacian integral of $\log v$ to the square function $A^2(v)$
(`main.tex`, line 815):
$\int_y^1 t \Delta(\log v)(x, t) \, dt = -A^2(v)(x, y)$ for all $0 < y \leq 1$. -/
theorem integral_laplacian_log_posHarmonic_eq {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hv : IsPosHarmonicHalfSpace v)
    (x : EuclideanSpace ℝ (Fin d)) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    ∫ t in y..1, t * laplacianHalfSpace (fun p ↦ Real.log (v p)) x t =
      -squareFuncPosHarmonic v x y := by
  rw [squareFuncPosHarmonic_def, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hy.2] at ht
  have ht_pos : 0 < t := hy.1.trans_le ht.1
  rcases (isPosHarmonicHalfSpace_iff v).mp hv with ⟨hv_harm, _⟩
  set z := halfSpaceEquiv d (x, t)
  have hz : 0 < z (Fin.last d) := by
    simpa [z, halfSpaceEquiv_apply_last] using ht_pos
  have hVz_pos : 0 < liftHalfSpace v z := liftHalfSpace_pos_of_isPosHarmonic hv hz
  have hlap := HarmonicOnNhd.laplacian_log_eq (hv_harm z hz) hVz_pos
  have hVz_eq : liftHalfSpace v z = v (x, t) := by
    rw [liftHalfSpace_apply, (halfSpaceEquiv d).symm_apply_apply]
  rw [laplacianHalfSpace_def, liftHalfSpace_log_eq, hlap, hVz_eq, gradNormHalfSpace_def]
  ring

/-- Upper bound for the square function of a positive harmonic function (`main.tex`, line 820):
there exists $B = B(d) > 0$ such that $A^2(v)(x, y) \leq B \log(1 / y)$ for all positive
harmonic functions $v$ on $\mathbb{R}^{d+1}_+$, $x \in \mathbb{R}^d$, and $0 < y \leq 1/2$. -/
theorem squareFuncPosHarmonic_le_const_mul_log (d : ℕ) :
    ∃ B : ℝ, 0 < B ∧
      ∀ v, IsPosHarmonicHalfSpace v →
        ∀ x : EuclideanSpace ℝ (Fin d), ∀ y ∈ Set.Ioc (0 : ℝ) (1 / 2),
          squareFuncPosHarmonic v x y ≤ B * Real.log (1 / y) := by
  set n : ℕ := finrank ℝ (EuclideanSpace ℝ (Fin (d + 1)))
  set B₀ : ℝ := 16 * ((n : ℝ) + 1) * 2 ^ n
  refine ⟨B₀ ^ 2, by positivity, fun v hv x y hy ↦ ?_⟩
  rw [squareFuncPosHarmonic_def]
  have hy_pos : 0 < y := hy.1
  have hy_le : y ≤ 1 := le_trans hy.2 (by norm_num)
  rcases (isPosHarmonicHalfSpace_iff v).mp hv with ⟨hv_harm, _⟩
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin (d + 1)) | 0 < z (Fin.last d)} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (Fin.last d))
  have hV_c2 : ContDiffOn ℝ 2 (liftHalfSpace v)
      {z : EuclideanSpace ℝ (Fin (d + 1)) | 0 < z (Fin.last d)} :=
    hv_harm.contDiffOn
  have hcont_fd : ContinuousOn (fderiv ℝ (liftHalfSpace v))
      {z : EuclideanSpace ℝ (Fin (d + 1)) | 0 < z (Fin.last d)} :=
    hV_c2.continuousOn_fderiv_of_isOpen hopen (by norm_num)
  have hmap : MapsTo (fun t : ℝ ↦ halfSpaceEquiv d (x, t)) (uIcc y 1)
      {z : EuclideanSpace ℝ (Fin (d + 1)) | 0 < z (Fin.last d)} := by
    intro t ht
    rw [uIcc_of_le hy_le] at ht
    exact halfSpaceEquiv_mem_upperHalfSpace_iff.mpr
      (mem_upperHalfSpaceRd.mpr (hy_pos.trans_le ht.1))
  have hline_cont : Continuous (fun t : ℝ ↦ halfSpaceEquiv d (x, t)) :=
    (halfSpaceEquiv d).continuous.comp (continuous_const.prodMk continuous_id)
  have hcont_grad : ContinuousOn (gradNormHalfSpace v x) (uIcc y 1) := by
    have h_eq : gradNormHalfSpace v x =
        fun t ↦ ‖fderiv ℝ (liftHalfSpace v) (halfSpaceEquiv d (x, t))‖ :=
      funext fun t ↦ gradNormHalfSpace_def v x t
    rw [h_eq]
    exact (hcont_fd.comp hline_cont.continuousOn hmap).norm
  have hcont_v : ContinuousOn (fun t : ℝ ↦ v (x, t)) (uIcc y 1) := by
    have hv_eq : (fun t : ℝ ↦ v (x, t)) = fun t ↦ liftHalfSpace v (halfSpaceEquiv d (x, t)) := by
      funext t
      rw [liftHalfSpace_apply, (halfSpaceEquiv d).symm_apply_apply]
    rw [hv_eq]
    exact hv_harm.continuousOn.comp hline_cont.continuousOn hmap
  have hne_v : ∀ t ∈ uIcc y 1, v (x, t) ^ 2 ≠ 0 := by
    intro t ht
    rw [uIcc_of_le hy_le] at ht
    have hvt : 0 < v (x, t) :=
      ((isPosHarmonicHalfSpace_iff v).mp hv).2 (x,
        t) (mem_upperHalfSpaceRd.mpr (hy_pos.trans_le ht.1))
    exact pow_ne_zero 2 hvt.ne'
  have hint_lhs : IntervalIntegrable
      (fun t ↦ t * gradNormHalfSpace v x t ^ 2 / v (x, t) ^ 2) volume y 1 :=
    ((continuousOn_id.mul (hcont_grad.pow 2)).div (hcont_v.pow 2) hne_v).intervalIntegrable
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ B₀ ^ 2 * t⁻¹) volume y 1 := by
    have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (uIcc y 1) := by
      rw [uIcc_of_le hy_le]
      exact continuousOn_inv₀.mono fun t ht ↦ ne_of_gt (hy_pos.trans_le ht.1)
    exact (hinv.const_mul (B₀ ^ 2)).intervalIntegrable
  have hmono :
      ∫ t in y..1, t * gradNormHalfSpace v x t ^ 2 / v (x, t) ^ 2 ≤
        ∫ t in y..1, B₀ ^ 2 * t⁻¹ := by
    refine intervalIntegral.integral_mono_on hy_le hint_lhs hint_rhs fun t ht ↦ ?_
    have ht_pos : 0 < t := hy_pos.trans_le ht.1
    have hvt_pos : 0 < v (x, t) :=
      ((isPosHarmonicHalfSpace_iff v).mp hv).2 (x, t) (mem_upperHalfSpaceRd.mpr ht_pos)
    have h_ratio_le : t * gradNormHalfSpace v x t / v (x, t) ≤ B₀ := by
      have h_log := y_mul_gradNormHalfSpace_log_le hv x ht_pos
      have hV_pos : 0 < liftHalfSpace v (halfSpaceEquiv d (x, t)) := by
        simpa [liftHalfSpace_apply] using hvt_pos
      have hV_diff : DifferentiableAt ℝ (liftHalfSpace v) (halfSpaceEquiv d (x, t)) :=
        ((hv_harm _ (halfSpaceEquiv_mem_upperHalfSpace_iff.mpr
          (mem_upperHalfSpaceRd.mpr ht_pos))).1).differentiableAt (by decide)
      have hlog_deriv :
          HasFDerivAt (fun w ↦ Real.log (liftHalfSpace v w))
            ((liftHalfSpace v (halfSpaceEquiv d (x, t)))⁻¹ •
              fderiv ℝ (liftHalfSpace v) (halfSpaceEquiv d (x, t)))
            (halfSpaceEquiv d (x, t)) :=
        (Real.hasDerivAt_log hV_pos.ne').comp_hasFDerivAt _ hV_diff.hasFDerivAt
      have hgrad_log_eq : gradNormHalfSpace (fun p ↦ Real.log (v p)) x t =
          gradNormHalfSpace v x t / v (x, t) := by
        rw [gradNormHalfSpace_def, liftHalfSpace_log_eq, hlog_deriv.fderiv, norm_smul,
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hV_pos), liftHalfSpace_apply,
          (halfSpaceEquiv d).symm_apply_apply, gradNormHalfSpace_def, inv_mul_eq_div]
      rw [hgrad_log_eq, mul_div_assoc'] at h_log
      exact h_log
    have h_ratio_nonneg : 0 ≤ t * gradNormHalfSpace v x t / v (x, t) := by
      have hg : 0 ≤ gradNormHalfSpace v x t := by
        rw [gradNormHalfSpace_def]
        exact norm_nonneg _
      positivity
    have h_sq : (t * gradNormHalfSpace v x t / v (x, t)) ^ 2 ≤ B₀ ^ 2 :=
      pow_le_pow_left₀ h_ratio_nonneg h_ratio_le 2
    have h_div : (t * gradNormHalfSpace v x t / v (x, t)) ^ 2 / t ≤ B₀ ^ 2 / t :=
      div_le_div_of_nonneg_right h_sq ht_pos.le
    have h_eq : (t * gradNormHalfSpace v x t / v (x, t)) ^ 2 / t =
        t * gradNormHalfSpace v x t ^ 2 / v (x, t) ^ 2 := by
      field_simp [ht_pos.ne', hvt_pos.ne']
    rw [h_eq, div_eq_mul_inv] at h_div
    exact h_div
  have heval : ∫ t in y..1, B₀ ^ 2 * t⁻¹ = B₀ ^ 2 * Real.log (1 / y) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hy_pos zero_lt_one]
  exact hmono.trans_eq heval

/-- Sharpness of the logarithmic upper bound (`main.tex`, lines 325, 820, 849): there exists a
positive harmonic function $v$ in $\mathbb{R}^{d+1}_+$ and $C > 0$ such that
$C \log(1 / y) \leq A^2(v)(x, y)$ for all $x \in \mathbb{R}^d$ and $0 < y \leq 1/2$.
Explicitly, $v(x, y) = y$ satisfies $A^2(v)(x, y) = \log(1 / y)$. -/
theorem exists_posHarmonic_squareFunc_ge_const_mul_log (d : ℕ) :
    ∃ v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ,
      IsPosHarmonicHalfSpace v ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ x : EuclideanSpace ℝ (Fin d), ∀ y ∈ Set.Ioc (0 : ℝ) (1 / 2),
            C * Real.log (1 / y) ≤ squareFuncPosHarmonic v x y := by
  let v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ p.2
  let L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
      ((halfSpaceEquiv d).symm :
        EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ)
  have hL_eq : liftHalfSpace v = L := by
    funext z
    rw [liftHalfSpace_apply]
    rfl
  have hL_apply : ∀ z : EuclideanSpace ℝ (Fin (d + 1)), L z = z (Fin.last d) := by
    intro z
    exact halfSpaceEquiv_symm_snd z
  have hL_norm : ‖L‖ = 1 := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
      rw [hL_apply, Real.norm_eq_abs, one_mul]
      exact PiLp.norm_apply_le (p := 2) z (Fin.last d)
    · let e : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single (Fin.last d) (1 : ℝ)
      have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
      have he_val : L e = 1 := by
        rw [hL_apply]
        simp [e]
      have h_le := L.le_opNorm e
      rw [he_norm, mul_one, he_val, norm_one] at h_le
      exact h_le
  have hv_harm : IsPosHarmonicHalfSpace v := by
    rw [isPosHarmonicHalfSpace_iff]
    refine ⟨?_, fun p hp ↦ mem_upperHalfSpaceRd.mp hp⟩
    rw [hL_eq]
    intro z _
    refine ⟨L.contDiff.contDiffAt, Eventually.of_forall fun w ↦ ?_⟩
    have hfd : fderiv ℝ L = fun _ ↦ L := by
      funext y
      exact L.hasFDerivAt.fderiv
    simp only [TauCeti.laplacian_eq_traceL, hfd, fderiv_const_apply, map_zero, Pi.zero_apply]
  refine ⟨v, hv_harm, 1, zero_lt_one, fun x y hy ↦ ?_⟩
  rw [one_mul, squareFuncPosHarmonic_def]
  have hcongr :
      ∫ t in y..1, t * gradNormHalfSpace v x t ^ 2 / v (x, t) ^ 2 = ∫ t in y..1, t⁻¹ := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hy_le : y ≤ 1 := le_trans hy.2 (by norm_num)
    rw [uIcc_of_le hy_le] at ht
    have ht_pos : 0 < t := hy.1.trans_le ht.1
    have hgrad : gradNormHalfSpace v x t = 1 := by
      rw [gradNormHalfSpace_def, hL_eq, L.hasFDerivAt.fderiv, hL_norm]
    have hv_val : v (x, t) = t := rfl
    rw [hgrad, hv_val]
    field_simp [ht_pos.ne']
  rw [hcongr, integral_inv_of_pos hy.1 zero_lt_one]

/-- Elementary boundedness consequence of a uniform multiplicative oscillation lower bound across
dyadic-type windows $(y, C_1 y)$: if $f$ is continuous and positive on $(0, \infty)$, $C_1 > 1$,
$C_2 > 1$, and for every $y \in (0, 1/2]$ there exists $t \in (y, C_1 y)$ with
$C_2 f(y) \leq f(t)$, then $f$ is bounded above on $(0, 1/2]$ by its supremum on
$[1/2, C_1 / 2]$. -/
theorem bddAbove_of_sup_mul_le {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_pos : ∀ y ∈ Set.Ioi (0 : ℝ), 0 < f y) {C₁ C₂ : ℝ} (hC₁ : 1 < C₁) (hC₂ : 1 < C₂)
    (hsup : ∀ y ∈ Set.Ioc (0 : ℝ) (1 / 2), ∃ t ∈ Set.Ioo y (C₁ * y), C₂ * f y ≤ f t) :
    ∀ y ∈ Set.Ioc (0 : ℝ) (1 / 2), f y ≤ sSup (f '' Set.Icc (1 / 2) (C₁ / 2)) := by
  have hhalf_le : (1 / 2 : ℝ) ≤ C₁ / 2 := by linarith
  have hsub_top : Set.Icc (1 / 2 : ℝ) (C₁ / 2) ⊆ Set.Ioi 0 := fun z hz ↦
    lt_of_lt_of_le (by norm_num) hz.1
  have hbdd : BddAbove (f '' Set.Icc (1 / 2 : ℝ) (C₁ / 2)) :=
    (isCompact_Icc.image_of_continuousOn (hf_cont.mono hsub_top)).bddAbove
  intro y hy
  have hy_pos : 0 < y := hy.1
  have hy_le : y ≤ C₁ / 2 := le_trans hy.2 hhalf_le
  have hK_ne : (Set.Icc y (C₁ / 2)).Nonempty := ⟨y, le_rfl, hy_le⟩
  have hsub_K : Set.Icc y (C₁ / 2) ⊆ Set.Ioi 0 := fun z hz ↦ lt_of_lt_of_le hy_pos hz.1
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn hK_ne (hf_cont.mono hsub_K)
  have hx₀_gt_half : (1 / 2 : ℝ) < x₀ := by
    by_contra hle
    push Not at hle
    have hx₀_pos : 0 < x₀ := lt_of_lt_of_le hy_pos hx₀_mem.1
    obtain ⟨t, ht_mem, ht_mul⟩ := hsup x₀ ⟨hx₀_pos, hle⟩
    have ht_in_K : t ∈ Set.Icc y (C₁ / 2) := by
      refine ⟨le_trans hx₀_mem.1 ht_mem.1.le, ?_⟩
      have hC₁_pos : 0 < C₁ := zero_lt_one.trans hC₁
      have h_mul : C₁ * x₀ ≤ C₁ * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hle hC₁_pos.le
      linarith [ht_mem.2]
    have ht_le : f t ≤ f x₀ := hx₀_max ht_in_K
    have hfx₀_pos : 0 < f x₀ := hf_pos x₀ hx₀_pos
    nlinarith
  have hx₀_top : x₀ ∈ Set.Icc (1 / 2 : ℝ) (C₁ / 2) := ⟨hx₀_gt_half.le, hx₀_mem.2⟩
  have hfy_le : f y ≤ f x₀ := hx₀_max ⟨le_rfl, hy_le⟩
  exact hfy_le.trans (le_csSup hbdd (Set.mem_image_of_mem f hx₀_top))

end Papers.arxiv_2605_20018
