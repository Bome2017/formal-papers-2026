module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratiksha, "On normality and
   $\varphi$-normality of holomorphic functions in several complex variables",
   arXiv:2606.24209v1, https://arxiv.org/abs/2606.24209. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import PaperLib.Analysis.SeveralComplexVariables.Zalcman

import PaperLib.Analysis.SeveralComplexVariables.Marty
import PaperLib.Analysis.SeveralComplexVariables.SphericalDerivative
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2606_24209.PartialAndTotalDeriv
import Papers.arxiv_2606_24209.RescalingLemmas
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Cao--Liu Exponential Zalcman Rescaling Lemma on the Unit Ball and Star-Shaped Domains

This module formalizes Lemma 2.4 (`\label{L1}`, the Cao--Liu exponential rescaling lemma on the
unit ball of $\mathbb{C}^n$) of Pratiksha, *"On normality and $\varphi$-normality of holomorphic
functions in several complex variables"*, `arXiv:2606.24209v1`, together with its extension to
open star-shaped domains containing a ball around the origin, under standard Lean axioms.

## Main declarations

* `liu_cao_zalcman_ball`: exponential Zalcman rescaling lemma on `Metric.ball 0 1 ⊆ ℂⁿ` for
  `-1 < k < 1` when every function in the family is nonvanishing on `Metric.ball 0 δ`.
* `liu_cao_zalcman_ball_zeroFree`: extension to every real exponent `k > -1` when every function
  in the family is nonvanishing on the entire unit ball `Metric.ball 0 1`.
* `liu_cao_zalcman_starConvex`: extension of the `-1 < k < 1` exponential Zalcman rescaling lemma
  to any open star-shaped domain `U ⊆ ℂⁿ` containing `Metric.ball 0 δ`.

## Source correspondence

In `Pratiksha_paper_1.tex` (`arXiv:2606.24209v1`):
* Lemma 2.4, first part (`-1 < k < 1`): `liu_cao_zalcman_ball` (and its
  star-shaped domain generalization `liu_cao_zalcman_starConvex`).
* Lemma 2.4, second part (`-1 < k` for zero-free families):
  `liu_cao_zalcman_ball_zeroFree`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_24209

open Filter Metric Set
open scoped Topology

/-! ### 1. Radial Annulus Geometry and Radial-Total-Derivative Marty Criterion -/

section RadialMarty

private def openAnnulus (a b : ℝ) : Set ℂ :=
  {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b}

private lemma isOpen_openAnnulus (a b : ℝ) : IsOpen (openAnnulus a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private lemma isPreconnected_openAnnulus {a b : ℝ} (ha : 0 < a) :
    IsPreconnected (openAnnulus a b) := by
  let f : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hf : Continuous f :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have himg : f '' (Set.Ioo a b ×ˢ (Set.univ : Set ℝ)) = openAnnulus a b := by
    ext w
    constructor
    · rintro ⟨⟨ρ, θ⟩, ⟨⟨hρa, hρb⟩, _⟩, rfl⟩
      have hρ0 : 0 < ρ := ha.trans hρa
      have hn : ‖f (ρ, θ)‖ = ρ := by
        simp [f, Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ0]
      exact ⟨hn.symm ▸ hρa, hn.symm ▸ hρb⟩
    · rintro ⟨hwa, hwb⟩
      refine ⟨(‖w‖, Complex.arg w), ⟨⟨hwa, hwb⟩, trivial⟩, ?_⟩
      exact Complex.norm_mul_exp_arg_mul_I w
  rw [← himg]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image f hf.continuousOn

private lemma sphericalDeriv_ray {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    {z : EuclideanSpace ℂ (Fin n)} {w : ℂ} (hw : w ≠ 0)
    (hf : DifferentiableAt ℂ f (w • z)) :
    Complex.sphericalDeriv (fun μ : ℂ ↦ f (μ • z)) w =
      ‖w‖⁻¹ * (‖totalDeriv f (w • z)‖ / (1 + ‖f (w • z)‖ ^ 2)) := by
  have hcomp : HasDerivAt (fun μ : ℂ ↦ f (μ • z)) (fderiv ℂ f (w • z) z) w :=
    hf.hasFDerivAt.comp_hasDerivAt w (by simpa using (hasDerivAt_id w).smul_const z)
  have hmul : w * deriv (fun μ : ℂ ↦ f (μ • z)) w = totalDeriv f (w • z) := by
    rw [hcomp.deriv, totalDeriv_def]; dsimp only
    rw [ContinuousLinearMap.map_smul, smul_eq_mul]
  have hderiv : deriv (fun μ : ℂ ↦ f (μ • z)) w = w⁻¹ * totalDeriv f (w • z) := by
    rw [← hmul, inv_mul_cancel_left₀ hw]
  rw [Complex.sphericalDeriv_complex_eq, hderiv, norm_mul, norm_inv, mul_div_assoc]

private lemma norm_le_of_sphere_le {g : ℂ → ℂ} {R R' C : ℝ} (hRR' : R < R')
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R'))
    (hsph : ∀ μ ∈ Metric.sphere (0 : ℂ) R, ‖g μ‖ ≤ C)
    {μ : ℂ} (hμ : μ ∈ Metric.closedBall (0 : ℂ) R) : ‖g μ‖ ≤ C := by
  have hdiff : DifferentiableOn ℂ g (Metric.closedBall 0 R) :=
    hg.mono (closedBall_subset_ball hRR')
  have hdcl : DiffContOnCl ℂ g (Metric.closedBall 0 R) :=
    ⟨hdiff, by simpa [isClosed_closedBall.closure_eq] using hdiff.continuousOn⟩
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall hdcl
    (fun w hw ↦ hsph w (Metric.frontier_closedBall_subset_sphere hw))
    (by simpa [isClosed_closedBall.closure_eq] using hμ)

/-- Radial-annulus Marty dichotomy: along rays through `w j` (`0 < ‖w j‖ ≤ r < r'`), a
subsequence is either simultaneously bounded or diverges to `∞` at both `0` and `w j`. -/
private lemma radial_dichotomy_of_totalDeriv_bounded {n : ℕ} {δ r r' : ℝ}
    (hδ₀ : 0 < δ) (hr_lo : δ / 2 < r) (hrr' : r < r') (hr'1 : r' < 1)
    {H : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hH : ∀ j, DifferentiableOn ℂ (H j) (Metric.ball 0 1))
    (hHnz : ∀ j, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ, H j z ≠ 0)
    {B : ℝ} (hHbd : ∀ j, ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) r',
      ‖totalDeriv (H j) z‖ / (1 + ‖H j z‖ ^ 2) ≤ B)
    {w : ℕ → EuclideanSpace ℂ (Fin n)} (hw : ∀ j, 0 < ‖w j‖ ∧ ‖w j‖ ≤ r) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∃ C : ℝ, ∀ᶠ k in atTop, ‖H (σ k) 0‖ ≤ C ∧ ‖H (σ k) (w (σ k))‖ ≤ C) ∨
       (∀ M : ℝ, ∀ᶠ k in atTop, M ≤ ‖H (σ k) 0‖ ∧ M ≤ ‖H (σ k) (w (σ k))‖)) := by
  have hr_pos : 0 < r := by linarith
  let z : ℕ → EuclideanSpace ℂ (Fin n) := fun j ↦ ((r / ‖w j‖ : ℝ) : ℂ) • w j
  let lam : ℕ → ℂ := fun j ↦ ((‖w j‖ / r : ℝ) : ℂ)
  have hz_norm : ∀ j, ‖z j‖ = r := fun j ↦ by
    have hwn : 0 < ‖w j‖ := (hw j).1
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hr_pos hwn),
      div_mul_cancel₀ r hwn.ne']
  have hlam_smul : ∀ j, lam j • z j = w j := fun j ↦ by
    have hwn : 0 < ‖w j‖ := (hw j).1
    dsimp [lam, z]
    rw [smul_smul, div_mul_div_cancel₀ hr_pos.ne', div_self hwn.ne', one_smul]
  have hlam_cb : ∀ j, lam j ∈ Metric.closedBall (0 : ℂ) 1 := fun j ↦ by
    rw [mem_closedBall_zero_iff]
    dsimp [lam]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (hw j).1 hr_pos)]
    exact (div_le_one hr_pos).mpr (hw j).2
  let a : ℝ := δ / (4 * r)
  let s : ℝ := δ / (2 * r)
  let b : ℝ := r' / r
  have ha_pos : 0 < a := by positivity
  have has : a < s := by
    dsimp [a, s]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hs1 : s < 1 := by dsimp [s]; rw [div_lt_one (by positivity)]; linarith
  have h1b : 1 < b := (one_lt_div hr_pos).mpr hrr'
  let A : Set ℂ := openAnnulus a b
  let g : ℕ → ℂ → ℂ := fun j μ ↦ H j (μ • z j)
  have hg_ball : ∀ j, DifferentiableOn ℂ (g j) (Metric.ball 0 b) := fun j μ hμ ↦ by
    have hμr : ‖μ • z j‖ < r' := by
      rw [norm_smul, hz_norm j]; exact (lt_div_iff₀ hr_pos).mp (mem_ball_zero_iff.mp hμ)
    have hmem : μ • z j ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
      mem_ball_zero_iff.mpr (hμr.trans hr'1)
    have hfat := (hH j _ hmem).differentiableAt (isOpen_ball.mem_nhds hmem)
    exact (hfat.comp μ (differentiableAt_id.smul_const (z j))).differentiableWithinAt
  have hg_A : ∀ j, DifferentiableOn ℂ (g j) A :=
    fun j ↦ (hg_ball j).mono fun _ hμ ↦ mem_ball_zero_iff.mpr hμ.2
  have hg_sph_bd : ∀ K ⊆ A, IsCompact K →
      ∃ M : ℝ, ∀ j, ∀ μ ∈ K, Complex.sphericalDeriv (g j) μ ≤ M := fun K hKA _ ↦ by
    refine ⟨a⁻¹ * max B 0, fun j μ hμK ↦ ?_⟩
    have hμA := hKA hμK
    have hμr : ‖μ • z j‖ < r' := by
      rw [norm_smul, hz_norm j]; exact (lt_div_iff₀ hr_pos).mp hμA.2
    have hmem : μ • z j ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
      mem_ball_zero_iff.mpr (hμr.trans hr'1)
    have hfat := (hH j _ hmem).differentiableAt (isOpen_ball.mem_nhds hmem)
    rw [sphericalDeriv_ray (norm_pos_iff.mp (ha_pos.trans hμA.1)) hfat]
    exact mul_le_mul (inv_anti₀ ha_pos hμA.1.le)
      ((hHbd j _ (mem_closedBall_zero_iff.mpr hμr.le)).trans (le_max_left B 0))
      (by positivity) (inv_nonneg.mpr ha_pos.le)
  obtain ⟨σ, hσ, hmarty⟩ := Complex.exists_subseq_marty_of_bounded_sphericalDeriv
    (isOpen_openAnnulus a b) (isPreconnected_openAnnulus ha_pos) hg_A hg_sph_bd
  refine ⟨σ, hσ, ?_⟩
  rcases hmarty with ⟨u, hu_diff, hconv⟩ | hdiv
  · left
    have hsph1_sub : Metric.sphere (0 : ℂ) 1 ⊆ A := fun μ hμ ↦ by
      rw [mem_sphere_zero_iff_norm] at hμ; exact ⟨by linarith, by linarith⟩
    have hK1 : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere 0 1
    obtain ⟨U, hU⟩ := hK1.exists_bound_of_continuousOn (hu_diff.continuousOn.mono hsph1_sub)
    have hunif := Metric.tendstoUniformlyOn_iff.mp
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_openAnnulus a b)).mp hconv
        (Metric.sphere 0 1) hsph1_sub hK1) 1 one_pos
    refine ⟨max U 0 + 1, ?_⟩
    filter_upwards [hunif] with k hk
    have hsph_bd : ∀ μ ∈ Metric.sphere (0 : ℂ) 1, ‖g (σ k) μ‖ ≤ max U 0 + 1 := fun μ hμ ↦ by
      have hd : ‖g (σ k) μ - u μ‖ < 1 := by
        simpa [dist_eq_norm, norm_sub_rev] using hk μ hμ
      calc ‖g (σ k) μ‖ = ‖(g (σ k) μ - u μ) + u μ‖ := by congr 1; abel
        _ ≤ ‖g (σ k) μ - u μ‖ + ‖u μ‖ := norm_add_le _ _
        _ ≤ max U 0 + 1 := by linarith [(hU μ hμ).trans (le_max_left U 0)]
    have h0 := norm_le_of_sphere_le h1b (hg_ball (σ k)) hsph_bd (mem_closedBall_self zero_le_one)
    have hlam := norm_le_of_sphere_le h1b (hg_ball (σ k)) hsph_bd (hlam_cb (σ k))
    simpa [g, hlam_smul] using And.intro h0 hlam
  · right
    intro M
    let M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right M 1)
    let K_ann : Set ℂ := Metric.closedBall 0 1 ∩ {μ : ℂ | s ≤ ‖μ‖}
    have hK_ann_sub : K_ann ⊆ A := fun μ ⟨h1, h2⟩ ↦
      ⟨has.trans_le h2, (mem_closedBall_zero_iff.mp h1).trans_lt h1b⟩
    have hK_ann_cpt : IsCompact K_ann :=
      (isCompact_closedBall (0 : ℂ) 1).inter_right (isClosed_le continuous_const continuous_norm)
    have hRinv_gt : s < min (δ / r) b := lt_min
      (by dsimp [s]; rw [div_lt_div_iff₀ (by positivity) hr_pos]; nlinarith) (hs1.trans h1b)
    filter_upwards [hdiv M' K_ann hK_ann_sub hK_ann_cpt] with k hk
    have hinv_diff : DifferentiableOn ℂ (fun μ ↦ (g (σ k) μ)⁻¹)
        (Metric.ball 0 (min (δ / r) b)) := fun μ hμ ↦ by
      have hμ_min : ‖μ‖ < min (δ / r) b := mem_ball_zero_iff.mp hμ
      have hμδ : μ • z (σ k) ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ := by
        rw [mem_ball_zero_iff, norm_smul, hz_norm]
        exact (lt_div_iff₀ hr_pos).mp (hμ_min.trans_le (min_le_left _ _))
      exact ((hg_ball (σ k)).mono (ball_subset_ball (min_le_right _ _)) μ hμ).inv
        (hHnz (σ k) _ hμδ)
    have hsph_s : ∀ μ ∈ Metric.sphere (0 : ℂ) s, ‖(g (σ k) μ)⁻¹‖ ≤ M'⁻¹ := fun μ hμ ↦ by
      have hμn : ‖μ‖ = s := mem_sphere_zero_iff_norm.mp hμ
      rw [norm_inv]
      exact inv_anti₀ hM'_pos (hk μ ⟨mem_closedBall_zero_iff.mpr (hμn.le.trans hs1.le), hμn.ge⟩)
    have hcb_ge : ∀ μ ∈ Metric.closedBall (0 : ℂ) 1, M' ≤ ‖g (σ k) μ‖ := fun μ hμ ↦ by
      by_cases hsμ : s ≤ ‖μ‖
      · exact hk μ ⟨hμ, hsμ⟩
      · push Not at hsμ
        have hinv_le :=
          norm_le_of_sphere_le hRinv_gt hinv_diff hsph_s (mem_closedBall_zero_iff.mpr hsμ.le)
        have hμδ : μ • z (σ k) ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ := by
          rw [mem_ball_zero_iff, norm_smul, hz_norm]
          have : s * r = δ / 2 := by dsimp [s]; field_simp [hr_pos.ne']
          linarith [mul_le_mul_of_nonneg_right hsμ.le hr_pos.le]
        rw [norm_inv] at hinv_le
        exact (inv_le_inv₀ (norm_pos_iff.mpr (hHnz (σ k) _ hμδ)) hM'_pos).mp hinv_le
    have h0 : M ≤ ‖g (σ k) 0‖ :=
      (le_max_left M 1).trans (hcb_ge 0 (mem_closedBall_self zero_le_one))
    have hlam : M ≤ ‖g (σ k) (lam (σ k))‖ :=
      (le_max_left M 1).trans (hcb_ge (lam (σ k)) (hlam_cb (σ k)))
    simpa [g, hlam_smul] using And.intro h0 hlam

/-- Radial-total-derivative Marty criterion for families that are nonvanishing on `ball 0 δ`:
uniform boundedness of `‖totalDeriv (F t) z‖ / (1 + ‖F t z‖^2)` on every `closedBall 0 r`
(`0 < r < 1`) forces normality on `ball 0 1`. -/
private lemma isNormalFamilyOn_of_totalDeriv_bounded {n : ℕ} {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : ∀ t, DifferentiableOn ℂ (F t) (Metric.ball 0 1))
    (hnz : ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ, F t z ≠ 0)
    (hbd : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ B : ℝ, ∀ t,
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) r,
        ‖totalDeriv (F t) z‖ / (1 + ‖F t z‖ ^ 2) ≤ B) :
    Complex.IsNormalFamilyOn F (Metric.ball 0 1) := by
  rw [Complex.isNormalFamilyOn_iff]
  intro ψ _
  let G : ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun m ↦ F (ψ m)
  have hK_rad : ∀ K ⊆ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, IsCompact K →
      K.Nonempty → ∃ r : ℝ, δ / 2 < r ∧ r < 1 ∧ K ⊆ Metric.ball 0 r := by
    intro K hKU hK hKne
    obtain ⟨z₀, hz₀K, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
    have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hKU hz₀K)
    refine ⟨(max ‖z₀‖ (δ / 2) + 1) / 2, by linarith [le_max_right ‖z₀‖ (δ / 2)],
      by linarith [max_lt hz₀_lt (by linarith : δ / 2 < 1)], fun z hz ↦ mem_ball_zero_iff.mpr ?_⟩
    have : ‖z‖ ≤ ‖z₀‖ := hmax hz
    linarith [le_max_left ‖z₀‖ (δ / 2), max_lt hz₀_lt (by linarith : δ / 2 < 1)]
  by_cases h0_bd : ∃ M₀ : ℝ, ∀ m, ‖G m 0‖ ≤ M₀
  · obtain ⟨M₀, hM₀⟩ := h0_bd
    have hcb_bd : ∀ r : ℝ, δ / 2 < r → r < 1 →
        ∃ C : ℝ, ∀ m, ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) r,
          ‖G m w‖ ≤ C := fun r hr_lo hr_hi ↦ by
      by_contra hunb; push Not at hunb
      let r' : ℝ := (r + 1) / 2
      obtain ⟨B, hB⟩ := hbd r' ⟨by dsimp [r']; linarith, by dsimp [r']; linarith⟩
      choose m_seq w hw_cb hgt using fun j : ℕ ↦ hunb ((j : ℝ) + max M₀ 0 + 1)
      have hw_pos : ∀ j, 0 < ‖w j‖ ∧ ‖w j‖ ≤ r := fun j ↦ by
        refine ⟨norm_pos_iff.mpr fun hw0 ↦ ?_, mem_closedBall_zero_iff.mp (hw_cb j)⟩
        have h1 := hgt j; rw [hw0] at h1
        linarith [hM₀ (m_seq j), le_max_left M₀ 0, Nat.cast_nonneg (α := ℝ) j]
      obtain ⟨σ, hσ, hcase⟩ := radial_dichotomy_of_totalDeriv_bounded hδ₀ hr_lo
        (by dsimp [r']; linarith) (by dsimp [r']; linarith)
        (fun j ↦ hF (ψ (m_seq j))) (fun j ↦ hnz (ψ (m_seq j)))
        (fun j ↦ hB (ψ (m_seq j))) hw_pos
      rcases hcase with ⟨C, hC⟩ | hdiv
      · obtain ⟨k, hkC, hk_gt⟩ := (hC.and (eventually_ge_atTop (⌈max C 0⌉₊ + 1))).exists
        have hle1 : (k : ℝ) ≤ (σ k : ℝ) := by exact_mod_cast hσ.id_le k
        have hle2 : max C 0 ≤ (⌈max C 0⌉₊ : ℝ) := Nat.le_ceil _
        have hk_cast : (⌈max C 0⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_gt
        linarith [hgt (σ k), hkC.2, le_max_left C 0, le_max_right M₀ 0]
      · obtain ⟨k, hk⟩ := (hdiv (M₀ + 1)).exists
        linarith [hk.1, hM₀ (m_seq (σ k))]
    have hsph_bd : ∀ K ⊆ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, IsCompact K →
        ∃ B : ℝ, ∀ m, ∀ z ∈ K, Complex.sphericalDeriv (G m) z ≤ B := fun K hKU hK ↦ by
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · exact ⟨0, fun _ _ hx ↦ hx.elim⟩
      obtain ⟨r, hr_lo, hr_hi, hKr⟩ := hK_rad K hKU hK hKne
      obtain ⟨C, hC⟩ := hcb_bd r hr_lo hr_hi
      exact sphericalDeriv_bounded_of_norm_bounded
        (fun m ↦ (hF (ψ m)).mono (ball_subset_ball hr_hi.le))
        (fun m z hz ↦ hC m z (ball_subset_closedBall hz)) K hKr hK
    exact Complex.exists_subseq_marty_of_bounded_sphericalDeriv isOpen_ball
      (convex_ball 0 1).isPreconnected (fun m ↦ hF (ψ m)) hsph_bd
  · obtain ⟨φ, hφ, hφ_ge⟩ := exists_strictMono_of_unbounded h0_bd
    refine ⟨φ, hφ, Or.inr fun M K hKU hK ↦ ?_⟩
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact Eventually.of_forall fun _ _ hx ↦ hx.elim
    obtain ⟨r, hr_lo, hr_hi, hKr⟩ := hK_rad K hKU hK hKne
    suffices hcb : ∀ᶠ j in atTop,
        ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) r, M ≤ ‖G (φ j) w‖ by
      filter_upwards [hcb] with j hj w hw using hj w (ball_subset_closedBall (hKr hw))
    by_contra hnot_ev
    have hfreq : ∃ᶠ j in atTop,
        ∃ w ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) r, ‖G (φ j) w‖ < M := by
      rw [Filter.not_eventually] at hnot_ev
      exact hnot_ev.mono fun j hj ↦ by push Not at hj; exact hj
    obtain ⟨τ, hτ, hτ_ex⟩ := Filter.extraction_of_frequently_atTop hfreq
    choose w hw_cb hw_lt using hτ_ex
    let J₀ : ℕ := ⌈max M 0⌉₊ + 1
    let τ' : ℕ → ℕ := fun j ↦ τ (j + J₀)
    let w' : ℕ → EuclideanSpace ℂ (Fin n) := fun j ↦ w (j + J₀)
    have h0_ge : ∀ j : ℕ, (j : ℝ) + (J₀ : ℝ) + 1 ≤ ‖G (φ (τ' j)) 0‖ := fun j ↦ by
      have hle : (j : ℝ) + (J₀ : ℝ) ≤ (τ' j : ℝ) := by exact_mod_cast hτ.id_le (j + J₀)
      linarith [hφ_ge (τ' j)]
    have hw'_pos : ∀ j, 0 < ‖w' j‖ ∧ ‖w' j‖ ≤ r := fun j ↦ by
      refine ⟨norm_pos_iff.mpr fun hw0 ↦ ?_, mem_closedBall_zero_iff.mp (hw_cb (j + J₀))⟩
      have hlt := hw_lt (j + J₀); change ‖G (φ (τ' j)) (w' j)‖ < M at hlt
      rw [hw0] at hlt
      have hceil : max M 0 ≤ (⌈max M 0⌉₊ : ℝ) := Nat.le_ceil _
      have hJ0 : (⌈max M 0⌉₊ : ℝ) + 1 = (J₀ : ℝ) := by dsimp [J₀]; push_cast; rfl
      linarith [h0_ge j, le_max_left M 0, Nat.cast_nonneg (α := ℝ) j]
    let r' : ℝ := (r + 1) / 2
    obtain ⟨B, hB⟩ := hbd r' ⟨by dsimp [r']; linarith, by dsimp [r']; linarith⟩
    obtain ⟨σ, hσ, hcase⟩ := radial_dichotomy_of_totalDeriv_bounded hδ₀ hr_lo
      (by dsimp [r']; linarith) (by dsimp [r']; linarith)
      (fun j ↦ hF (ψ (φ (τ' j)))) (fun j ↦ hnz (ψ (φ (τ' j))))
      (fun j ↦ hB (ψ (φ (τ' j)))) hw'_pos
    rcases hcase with ⟨C, hC⟩ | hdiv
    · obtain ⟨k, hkC, hk_gt⟩ := (hC.and (eventually_ge_atTop (⌈max C 0⌉₊ + 1))).exists
      have hle1 : (k : ℝ) ≤ (σ k : ℝ) := by exact_mod_cast hσ.id_le k
      have hle2 : max C 0 ≤ (⌈max C 0⌉₊ : ℝ) := Nat.le_ceil _
      have hk_cast : (⌈max C 0⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_gt
      linarith [hkC.1, h0_ge (σ k), le_max_left C 0, Nat.cast_nonneg (α := ℝ) J₀]
    · obtain ⟨k, hk⟩ := (hdiv M).exists
      have hlt := hw_lt (σ k + J₀)
      change ‖G (φ (τ' (σ k))) (w' (σ k))‖ < M at hlt
      linarith [hk.2]

end RadialMarty

/-! ### 2. Cao--Liu Exponential Zalcman Lemma for `-1 < k < 1` (Lemma 2.4, Part 1) -/

section Part1

/-- Cao--Liu exponential Zalcman rescaling lemma on the unit ball `ball 0 1 ⊆ ℂⁿ` for
`-1 < k < 1`. If `F` is a non-normal family of holomorphic functions on `ball 0 1` whose members
are nonvanishing on `ball 0 δ` (`0 < δ < 1`), then there exist `0 < r < 1`, a subsequence `ψ`,
centers `z m` with `0 < ‖z m‖ < r`, scales `ρ m > 0` with `ρ m → 0`, and a non-constant entire
function `G : ℂ → ℂ` such that `F (ψ m) (exp (ρ m * ζ) • z m) / ρ m ^ k → G ζ` locally uniformly
on `ℂ`. -/
theorem liu_cao_zalcman_ball {n : ℕ} {δ k : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hk₁ : -1 < k) (hk₂ : k < 1) {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : ∀ t, DifferentiableOn ℂ (F t) (Metric.ball 0 1))
    (hnz : ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ, F t z ≠ 0)
    (hnot : ¬ Complex.IsNormalFamilyOn F (Metric.ball 0 1)) :
    ∃ (r : ℝ) (ψ : ℕ → ℕ) (z : ℕ → EuclideanSpace ℂ (Fin n)) (ρ : ℕ → ℝ) (G : ℂ → ℂ),
      (0 < r ∧ r < 1) ∧ StrictMono ψ ∧ (∀ m, 0 < ‖z m‖ ∧ ‖z m‖ < r) ∧
        (∀ m, 0 < ρ m) ∧ Tendsto ρ atTop (𝓝 0) ∧ Differentiable ℂ G ∧
        ¬ (∃ c : ℂ, ∀ ζ : ℂ, G ζ = c) ∧
        TendstoLocallyUniformlyOn
          (fun m (ζ : ℂ) ↦
            F (ψ m) (Complex.exp ((ρ m : ℂ) * ζ) • z m) / ((ρ m : ℂ) ^ (k : ℂ)))
          G atTop Set.univ := by
  have hunb_tot : ¬ ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ B : ℝ, ∀ t,
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) r,
        ‖totalDeriv (F t) z‖ / (1 + ‖F t z‖ ^ 2) ≤ B := fun hbd ↦
    hnot (isNormalFamilyOn_of_totalDeriv_bounded hδ₀ hδ₁ hF hnz hbd)
  push Not at hunb_tot
  obtain ⟨r₀, ⟨hr₀_pos, hr₀_lt⟩, hunb_r₀⟩ := hunb_tot
  let R : ℝ := (r₀ + 1) / 2
  have hR_gt : r₀ < R := by dsimp [R]; linarith
  have hR_lt : R < 1 := by dsimp [R]; linarith
  have hR_pos : 0 < R := hr₀_pos.trans hR_gt
  have hR_cb : Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R ⊆ Metric.ball 0 1 :=
    closedBall_subset_ball hR_lt
  let Φ : ℕ → EuclideanSpace ℂ (Fin n) → ℝ :=
    fun t z ↦ (R - ‖z‖) * pangScale hk₁ hk₂ ‖totalDeriv (F t) z‖ ‖F t z‖
  have hΦ_cont : ∀ t, ContinuousOn (Φ t) (Metric.closedBall 0 R) := fun t ↦
    (continuousOn_const.sub continuous_norm.continuousOn).mul
      ((continuous_pangScale hk₁ hk₂).comp_continuousOn
        (((differentiableOn_totalDeriv isOpen_ball (hF t)).continuousOn.mono hR_cb).norm.prodMk
          ((hF t).continuousOn.mono hR_cb).norm))
  choose z_max hz_max_cb hz_max using fun t ↦
    (isCompact_closedBall 0 R).exists_isMaxOn ⟨0, mem_closedBall_self hR_pos.le⟩ (hΦ_cont t)
  have hunb_M : ¬ ∃ C : ℝ, ∀ t, Φ t (z_max t) ≤ C := by
    rintro ⟨C, hC⟩
    let C₁ : ℝ := max (C / (R - r₀)) 1
    obtain ⟨t, w, hw, hgt⟩ := hunb_r₀ (C₁ ^ 2)
    have hw_r₀ : ‖w‖ ≤ r₀ := mem_closedBall_zero_iff.mp hw
    have hΦ_le :=
      (hz_max t (mem_closedBall_zero_iff.mpr (hw_r₀.trans hR_gt.le))).trans (hC t)
    have hsc_le : pangScale hk₁ hk₂ ‖totalDeriv (F t) w‖ ‖F t w‖ ≤ C₁ := by
      have h1 : (R - r₀) * pangScale hk₁ hk₂ ‖totalDeriv (F t) w‖ ‖F t w‖ ≤ C :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith) (pangScale_nonneg _ _ _ _)) hΦ_le
      exact ((le_div_iff₀' (sub_pos.mpr hR_gt)).mpr h1).trans (le_max_left _ _)
    have hC1 : 1 ≤ C₁ := le_max_right _ _
    have hge := pangScale_ge_sqrt_div hk₁ hk₂ (A := ‖totalDeriv (F t) w‖) (B := ‖F t w‖)
      (norm_nonneg _) (by nlinarith)
    have hsq : ((‖totalDeriv (F t) w‖ / (1 + ‖F t w‖ ^ 2)) ^ (1 / 2 : ℝ)) ^ 2 ≤ C₁ ^ 2 := by
      have hnn : 0 ≤ (‖totalDeriv (F t) w‖ / (1 + ‖F t w‖ ^ 2)) ^ (1 / 2 : ℝ) := by positivity
      nlinarith [hge.trans hsc_le]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hsq
    linarith
  obtain ⟨ψ₀, hψ₀, hM_ge⟩ := exists_strictMono_of_unbounded hunb_M
  let z_star : ℕ → EuclideanSpace ℂ (Fin n) := fun m ↦ z_max (ψ₀ m)
  let G_star : ℕ → ℝ :=
    fun m ↦ pangScale hk₁ hk₂ ‖totalDeriv (F (ψ₀ m)) (z_star m)‖ ‖F (ψ₀ m) (z_star m)‖
  let R_s : ℕ → ℝ := fun m ↦ Φ (ψ₀ m) (z_star m)
  have hR_s_pos : ∀ m, 0 < R_s m := fun m ↦ by linarith [hM_ge m]
  have hz_star_lt : ∀ m, ‖z_star m‖ < R := fun m ↦
    lt_of_le_of_ne (mem_closedBall_zero_iff.mp (hz_max_cb (ψ₀ m))) fun heq ↦ by
      have h0 : R_s m = 0 := by simp [R_s, Φ, heq]
      linarith [hR_s_pos m]
  have hG_star_pos : ∀ m, 0 < G_star m := fun m ↦ by
    by_contra hle; push Not at hle
    linarith [hR_s_pos m, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hz_star_lt m).le) hle]
  have hz_star_pos : ∀ m, 0 < ‖z_star m‖ := fun m ↦ norm_pos_iff.mpr fun hz0 ↦ by
    have hpos := (pangScale_pos_iff hk₁ hk₂ (norm_nonneg _) _).mp (hG_star_pos m)
    rw [hz0, totalDeriv_zero_point, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  let ρ₀ : ℕ → ℝ := fun m ↦ (G_star m)⁻¹
  have hρ₀_pos : ∀ m, 0 < ρ₀ m := fun m ↦ inv_pos.mpr (hG_star_pos m)
  have hR_s_eq : ∀ m, R - ‖z_star m‖ = ρ₀ m * R_s m := fun m ↦ by
    have hRs : R_s m = (R - ‖z_star m‖) * G_star m := rfl
    rw [hRs]; dsimp [ρ₀]; field_simp [(hG_star_pos m).ne']
  have hR_s_atTop : Tendsto R_s atTop atTop :=
    tendsto_atTop_mono hM_ge (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hρ₀_lim : Tendsto ρ₀ atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun m ↦ ?_)
      (hR_s_atTop.atTop_div_const hR_pos))
    have hle_R : R_s m ≤ R * G_star m :=
      mul_le_mul_of_nonneg_right (sub_le_self R (norm_nonneg _)) (hG_star_pos m).le
    exact (div_le_iff₀ hR_pos).mpr (by linarith)
  let h_raw : ℕ → ℂ → ℂ := fun m ζ ↦
    F (ψ₀ m) (Complex.exp ((ρ₀ m : ℂ) * ζ) • z_star m) / ((ρ₀ m : ℂ) ^ (k : ℂ))
  have h_raw_maps : ∀ M > 0, ∀ᶠ m in atTop, ∀ ζ ∈ Metric.ball (0 : ℂ) M,
      Complex.exp ((ρ₀ m : ℂ) * ζ) • z_star m ∈ Metric.ball 0 R ∧
        R - ‖z_star m‖ ≤ 2 * (R - ‖Complex.exp ((ρ₀ m : ℂ) * ζ) • z_star m‖) := by
    intro M hM
    have hρM : ∀ᶠ m in atTop, ρ₀ m * M ≤ 1 / 2 := by
      have hlim : Tendsto (fun m ↦ ρ₀ m * M) atTop (𝓝 0) := by simpa using hρ₀_lim.mul_const M
      exact (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
    filter_upwards [hρM, hR_s_atTop.eventually (eventually_ge_atTop (4 * M * R))] with
      m hρm hRm ζ hζ
    have hζM : ‖ζ‖ < M := mem_ball_zero_iff.mp hζ
    have hre : ρ₀ m * ζ.re ≤ ρ₀ m * ‖ζ‖ :=
      mul_le_mul_of_nonneg_left (Complex.re_le_norm ζ) (hρ₀_pos m).le
    have hx_le : ρ₀ m * ‖ζ‖ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hζM.le (hρ₀_pos m).le).trans hρm
    have hexp : Real.exp (ρ₀ m * ζ.re) ≤ 1 + 2 * (ρ₀ m * ‖ζ‖) :=
      (Real.exp_le_exp.mpr hre).trans
        (exp_le_one_add_two_mul (mul_nonneg (hρ₀_pos m).le (norm_nonneg ζ)) hx_le)
    have hyn : ‖Complex.exp ((ρ₀ m : ℂ) * ζ) • z_star m‖ ≤ ‖z_star m‖ + 2 * ρ₀ m * M * R := by
      rw [norm_smul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have h1 := mul_le_mul_of_nonneg_right hexp (norm_nonneg (z_star m))
      have h2 : 2 * (ρ₀ m * ‖ζ‖) * ‖z_star m‖ ≤ 2 * ρ₀ m * M * R := by
        have hmul : ‖ζ‖ * ‖z_star m‖ ≤ M * R :=
          mul_le_mul hζM.le (hz_star_lt m).le (norm_nonneg _) hM.le
        have hscaled := mul_le_mul_of_nonneg_left hmul (by linarith [hρ₀_pos m] : 0 ≤ 2 * ρ₀ m)
        linarith
      linarith
    have hhalf : 2 * ρ₀ m * M * R ≤ (R - ‖z_star m‖) / 2 := by
      rw [hR_s_eq m]; nlinarith [hρ₀_pos m]
    have hpos_diff : 0 < R - ‖z_star m‖ := sub_pos.mpr (hz_star_lt m)
    exact ⟨mem_ball_zero_iff.mpr (by linarith), by linarith⟩
  have h_raw_diff : ∀ M > 0, ∀ᶠ m in atTop, DifferentiableOn ℂ (h_raw m) (Metric.ball 0 M) := by
    intro M hM
    filter_upwards [h_raw_maps M hM] with m hm ζ hζ
    have hyR := ball_subset_closedBall (hm ζ hζ).1
    have hfat := (hF (ψ₀ m) _ (hR_cb hyR)).differentiableAt (isOpen_ball.mem_nhds (hR_cb hyR))
    have hexp : DifferentiableAt ℂ (fun η : ℂ ↦ Complex.exp ((ρ₀ m : ℂ) * η) • z_star m) ζ :=
      (Complex.differentiableAt_exp.comp ζ (differentiableAt_id.const_mul (ρ₀ m : ℂ))).smul_const
        (z_star m)
    exact ((hfat.comp ζ hexp).div_const ((ρ₀ m : ℂ) ^ (k : ℂ))).differentiableWithinAt
  have h_raw_sph : ∀ {m : ℕ} {ζ : ℂ},
      Complex.exp ((ρ₀ m : ℂ) * ζ) • z_star m ∈ Metric.ball 0 R →
        Complex.sphericalDeriv (h_raw m) ζ =
          ‖totalDeriv (F (ψ₀ m)) (Complex.exp ((ρ₀ m : ℂ) * ζ) • z_star m)‖ /
            pangFun k ‖F (ψ₀ m) (Complex.exp ((ρ₀ m : ℂ) * ζ) • z_star m)‖ (G_star m) := by
    intro m ζ hζ
    let y := Complex.exp ((ρ₀ m : ℂ) * ζ) • z_star m
    have hfat := (hF (ψ₀ m) y (hR_cb (ball_subset_closedBall hζ))).differentiableAt
      (isOpen_ball.mem_nhds (hR_cb (ball_subset_closedBall hζ)))
    have hderiv_raw : deriv (h_raw m) ζ =
        ((ρ₀ m : ℂ) ^ (k : ℂ))⁻¹ * (ρ₀ m : ℂ) * totalDeriv (F (ψ₀ m)) y := by
      have hfn : h_raw m = fun η : ℂ ↦
          ((ρ₀ m : ℂ) ^ (k : ℂ))⁻¹ * F (ψ₀ m) (Complex.exp ((ρ₀ m : ℂ) * η) • z_star m) := by
        funext η; simp [h_raw, div_eq_inv_mul]
      rw [hfn, deriv_const_mul_field, deriv_comp_exp_smul hfat, mul_assoc]
    have hfac : ‖((ρ₀ m : ℂ) ^ (k : ℂ))⁻¹ * (ρ₀ m : ℂ)‖ = ρ₀ m ^ (1 - k) := by
      rw [norm_mul, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos (hρ₀_pos m), Complex.ofReal_re,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ₀_pos m),
        Real.rpow_sub (hρ₀_pos m) 1 k, Real.rpow_one, inv_mul_eq_div]
    have hval : ‖h_raw m ζ‖ = ρ₀ m ^ (-k) * ‖F (ψ₀ m) y‖ := by
      change ‖F (ψ₀ m) y / ((ρ₀ m : ℂ) ^ (k : ℂ))‖ = _
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (hρ₀_pos m), Complex.ofReal_re,
        div_eq_mul_inv, ← Real.rpow_neg (hρ₀_pos m).le k, mul_comm]
    rw [Complex.sphericalDeriv_complex_eq, hderiv_raw, norm_mul, hfac, hval]
    have heq := pangScale_sphericalDeriv_eq (p := k) (A := ‖totalDeriv (F (ψ₀ m)) y‖)
      (B := ‖F (ψ₀ m) y‖) (hρ₀_pos m)
    rwa [show (ρ₀ m)⁻¹ = G_star m from inv_inv (G_star m)] at heq
  have h_raw_sph0 : ∀ m, Complex.sphericalDeriv (h_raw m) 0 = 1 := fun m ↦ by
    rw [h_raw_sph (by simpa [mem_ball_zero_iff] using hz_star_lt m)]
    simp only [mul_zero, Complex.exp_zero, one_smul]
    rw [pangScale_eq hk₁ hk₂ (norm_nonneg _) _]
    exact div_self ((pangScale_pos_iff hk₁ hk₂ (norm_nonneg _) _).mp (hG_star_pos m)).ne'
  have h_raw_ball : ∀ M > 0, ∃ B : ℝ, ∀ᶠ m in atTop,
      DifferentiableOn ℂ (h_raw m) (Metric.ball 0 M) ∧
        ∀ ζ ∈ Metric.ball 0 M, Complex.sphericalDeriv (h_raw m) ζ ≤ B := fun M hM ↦ by
    refine ⟨max ((2 : ℝ) ^ (1 - k)) ((2 : ℝ) ^ (1 + k)), ?_⟩
    filter_upwards [h_raw_diff M hM, h_raw_maps M hM] with m hm_diff hm_map
    refine ⟨hm_diff, fun ζ hζ ↦ ?_⟩
    obtain ⟨hyR, hdist⟩ := hm_map ζ hζ
    rw [h_raw_sph hyR]
    let y := Complex.exp ((ρ₀ m : ℂ) * ζ) • z_star m
    have hy_pos : 0 < R - ‖y‖ := sub_pos.mpr (mem_ball_zero_iff.mp hyR)
    have hmax_le : (R - ‖y‖) * pangScale hk₁ hk₂ ‖totalDeriv (F (ψ₀ m)) y‖ ‖F (ψ₀ m) y‖ ≤
        (R - ‖z_star m‖) * G_star m := hz_max (ψ₀ m) (ball_subset_closedBall hyR)
    have hsc_le : pangScale hk₁ hk₂ ‖totalDeriv (F (ψ₀ m)) y‖ ‖F (ψ₀ m) y‖ ≤ 2 * G_star m := by
      nlinarith [mul_le_mul_of_nonneg_right hdist (hG_star_pos m).le]
    exact pangScale_sphericalDeriv_le hk₁ hk₂ ‖totalDeriv (F (ψ₀ m)) y‖ ‖F (ψ₀ m) y‖ 2 (G_star m)
      (norm_nonneg _) (by norm_num) (hG_star_pos m) hsc_le
  obtain ⟨τ, hτ, hmarty⟩ := Complex.exists_subseq_marty_entire_of_eventually h_raw_ball
  rcases hmarty with ⟨G, hG_diff, hconv⟩ | hdiv
  · have hG_sph0 : Complex.sphericalDeriv G 0 = 1 := tendsto_nhds_unique
      (Complex.tendsto_sphericalDeriv_of_tendstoLocallyUniformlyOn isOpen_ball
        (hτ.tendsto_atTop.eventually (h_raw_diff 1 one_pos)) (hconv.mono (subset_univ _))
        (mem_ball_self one_pos)) (tendsto_const_nhds.congr fun m ↦ (h_raw_sph0 (τ m)).symm)
    have hG_nc : ¬ (∃ c : ℂ, ∀ ζ : ℂ, G ζ = c) := by
      rintro ⟨c, hc⟩
      have h0 : Complex.sphericalDeriv G 0 = 0 :=
        (Complex.sphericalDeriv_eq_zero_iff G 0).mpr (by rw [funext hc]; simp)
      linarith
    exact ⟨R, fun m ↦ ψ₀ (τ m), fun m ↦ z_star (τ m), fun m ↦ ρ₀ (τ m), G,
      ⟨hR_pos, hR_lt⟩, hψ₀.comp hτ, fun m ↦ ⟨hz_star_pos (τ m), hz_star_lt (τ m)⟩,
      fun m ↦ hρ₀_pos (τ m), hρ₀_lim.comp hτ.tendsto_atTop, hG_diff, hG_nc, hconv⟩
  · exact (not_diverge_univ_of_sphericalDeriv_origin_one
      (hτ.tendsto_atTop.eventually (h_raw_diff 1 one_pos)) (fun m ↦ h_raw_sph0 (τ m)) hdiv).elim

end Part1

/-! ### 3. Extension to `k > -1` for Zero-Free Families (Lemma 2.4, Part 2) -/

section Part2

private lemma tendstoLocallyUniformlyOn_pow {E : Type*} [NormedAddCommGroup E]
    [LocallyCompactSpace E] {U : Set E} (hU : IsOpen U) {G : ℕ → E → ℂ} {u : E → ℂ}
    (hu : ContinuousOn u U) (hconv : TendstoLocallyUniformlyOn G u atTop U) (m : ℕ) :
    TendstoLocallyUniformlyOn (fun j z ↦ G j z ^ m) (fun z ↦ u z ^ m) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at hconv ⊢
  intro K hKU hK
  rcases K.eq_empty_or_nonempty with rfl | _
  · simp [TendstoUniformlyOn]
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (hu.mono hKU)
  let B : Set ℂ := Metric.closedBall 0 (max R 0 + 1)
  have huc : UniformContinuousOn (fun w : ℂ ↦ w ^ m) B :=
    (isCompact_closedBall (0 : ℂ) (max R 0 + 1)).uniformContinuousOn_of_continuous
      (continuous_pow m).continuousOn
  have hunif := Metric.tendstoUniformlyOn_iff.mp (hconv K hKU hK)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [hunif (min δ 1) (lt_min hδ one_pos)] with j hj z hz
  have huz : u z ∈ B := mem_closedBall_zero_iff.mpr <|
    ((hR z hz).trans (le_max_left R 0)).trans (by linarith)
  have hGz : G j z ∈ B := mem_closedBall_zero_iff.mpr <| by
    have h1 : ‖G j z - u z‖ < 1 := by
      simpa [dist_eq_norm, norm_sub_rev] using (hj z hz).trans_le (min_le_right δ 1)
    calc ‖G j z‖ = ‖(G j z - u z) + u z‖ := by congr 1; abel
      _ ≤ ‖G j z - u z‖ + ‖u z‖ := norm_add_le _ _
      _ ≤ max R 0 + 1 := by linarith [(hR z hz).trans (le_max_left R 0)]
  exact hδ_uc (u z) huz (G j z) hGz ((hj z hz).trans_le (min_le_left δ 1))

private lemma cpow_div_pow_eq {ρ k : ℝ} {m : ℕ} (hρ : 0 < ρ) (hm : m ≠ 0) :
    ((ρ : ℂ) ^ ((k / (m : ℝ) : ℝ) : ℂ)) ^ m = (ρ : ℂ) ^ (k : ℂ) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [← Complex.ofReal_cpow hρ.le, ← Complex.ofReal_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul hρ.le, div_mul_cancel₀ k hmR, Complex.ofReal_cpow hρ.le]

/-- Cao--Liu exponential Zalcman rescaling lemma on the unit ball `ball 0 1 ⊆ ℂⁿ` for arbitrary
real `k > -1` when every function in `F` is nonvanishing on the entire unit ball `ball 0 1`. -/
theorem liu_cao_zalcman_ball_zeroFree {n : ℕ} {k : ℝ} (hk₁ : -1 < k)
    {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : ∀ t, DifferentiableOn ℂ (F t) (Metric.ball 0 1))
    (hnz : ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, F t z ≠ 0)
    (hnot : ¬ Complex.IsNormalFamilyOn F (Metric.ball 0 1)) :
    ∃ (r : ℝ) (ψ : ℕ → ℕ) (z : ℕ → EuclideanSpace ℂ (Fin n)) (ρ : ℕ → ℝ) (G : ℂ → ℂ),
      (0 < r ∧ r < 1) ∧ StrictMono ψ ∧ (∀ m, 0 < ‖z m‖ ∧ ‖z m‖ < r) ∧
        (∀ m, 0 < ρ m) ∧ Tendsto ρ atTop (𝓝 0) ∧ Differentiable ℂ G ∧
        ¬ (∃ c : ℂ, ∀ ζ : ℂ, G ζ = c) ∧
        TendstoLocallyUniformlyOn
          (fun m (ζ : ℂ) ↦
            F (ψ m) (Complex.exp ((ρ m : ℂ) * ζ) • z m) / ((ρ m : ℂ) ^ (k : ℂ)))
          G atTop Set.univ := by
  by_cases hk₂ : k < 1
  · exact liu_cao_zalcman_ball (δ := 1 / 2) (by norm_num) (by norm_num) hk₁ hk₂ hF
      (fun t z hz ↦ hnz t z (ball_subset_ball (by norm_num) hz)) hnot
  · push Not at hk₂
    let m : ℕ := ⌈k⌉₊ + 1
    have hm_ne : m ≠ 0 := Nat.succ_ne_zero _
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.succ_pos ⌈k⌉₊
    have hkm : k < (m : ℝ) := by
      have : (m : ℝ) = (⌈k⌉₊ : ℝ) + 1 := by dsimp [m]; push_cast; rfl
      linarith [Nat.le_ceil k]
    let p : ℝ := k / (m : ℝ)
    have hp₁ : -1 < p := by linarith [div_pos (by linarith : (0 : ℝ) < k) hm_pos]
    have hp₂ : p < 1 := (div_lt_one hm_pos).mpr hkm
    have hsc : IsSimplyConnected (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :=
      (convex_ball 0 1).isSimplyConnected ⟨0, mem_ball_self zero_lt_one⟩
    choose g hg hg_pow using fun t ↦
      exists_differentiableOn_pow_eq_of_isSimplyConnected hsc isOpen_ball (hF t) (hnz t) hm_ne
    have hgnz : ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) (1 / 2), g t z ≠ 0 :=
      fun t z hz hgz ↦ by
        have hz1 := ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hz
        exact hnz t z hz1 (by rw [← hg_pow t z hz1, hgz, zero_pow hm_ne])
    have hg_not : ¬ Complex.IsNormalFamilyOn g (Metric.ball 0 1) := fun hgnorm ↦ by
      apply hnot; rw [Complex.isNormalFamilyOn_iff] at hgnorm ⊢
      intro ψ hψ
      obtain ⟨φ, hφ, hcase⟩ := hgnorm ψ hψ
      refine ⟨φ, hφ, ?_⟩
      rcases hcase with ⟨u, hu_diff, hconv⟩ | hdiv
      · refine Or.inl ⟨fun z ↦ u z ^ m, hu_diff.pow m, ?_⟩
        rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
        intro K hKU hK
        exact ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
          (tendstoLocallyUniformlyOn_pow isOpen_ball hu_diff.continuousOn hconv m) K hKU hK).congr
          (Eventually.of_forall fun j z hz ↦ hg_pow (ψ (φ j)) z (hKU hz))
      · refine Or.inr fun M K hKU hK ↦ ?_
        filter_upwards [hdiv (max M 1) K hKU hK] with j hj z hz
        calc M ≤ max M 1 := le_max_left M 1
          _ ≤ ‖g (ψ (φ j)) z‖ := hj z hz
          _ ≤ ‖g (ψ (φ j)) z‖ ^ m := le_self_pow₀ ((le_max_right M 1).trans (hj z hz)) hm_ne
          _ = ‖g (ψ (φ j)) z ^ m‖ := (norm_pow _ m).symm
          _ = ‖F (ψ (φ j)) z‖ := by rw [hg_pow (ψ (φ j)) z (hKU hz)]
    obtain ⟨r, ψ, z, ρ, H, ⟨hr0, hr1⟩, hψ, hz, hρ, hρ_lim, hH_diff, hH_nc, hconvH⟩ :=
      liu_cao_zalcman_ball (δ := 1 / 2) (by norm_num) (by norm_num) hp₁ hp₂ hg hgnz hg_not
    have hG_nc : ¬ (∃ c : ℂ, ∀ ζ : ℂ, H ζ ^ m = c) := by
      rintro ⟨c, hc⟩
      by_cases hc0 : c = 0
      · exact hH_nc ⟨0, fun ζ ↦ eq_zero_of_pow_eq_zero ((hc ζ).trans hc0)⟩
      · have hHnz : ∀ ζ : ℂ, H ζ ≠ 0 := fun ζ h0 ↦ hc0 <| by rw [← hc ζ, h0, zero_pow hm_ne]
        have hderiv0 : ∀ ζ : ℂ, deriv H ζ = 0 := fun ζ ↦ by
          have hpow_d := ((hH_diff ζ).hasDerivAt.pow m).deriv
          have hc_d : deriv (H ^ m) ζ = 0 := by
            rw [show H ^ m = fun _ ↦ c from funext hc, deriv_const]
          rw [hpow_d] at hc_d
          exact (mul_eq_zero.mp hc_d).resolve_left
            (mul_ne_zero (Nat.cast_ne_zero.mpr hm_ne) (pow_ne_zero _ (hHnz ζ)))
        exact hH_nc ⟨H 0, fun ζ ↦ is_const_of_deriv_eq_zero hH_diff hderiv0 ζ 0⟩
    refine ⟨r, ψ, z, ρ, fun ζ ↦ H ζ ^ m, ⟨hr0, hr1⟩, hψ, hz, hρ, hρ_lim, hH_diff.pow m, hG_nc, ?_⟩
    have hpow_conv := tendstoLocallyUniformlyOn_pow isOpen_univ hH_diff.continuous.continuousOn
      hconvH m
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ] at hpow_conv ⊢
    intro K _ hK
    refine (hpow_conv K (subset_univ _) hK).congr ?_
    obtain ⟨M_K, hMK⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    let M₀ : ℝ := max M_K 0
    have hlim : Tendsto (fun j ↦ Real.exp (ρ j * M₀) * r) atTop (𝓝 r) := by
      have h0 : Tendsto (fun j ↦ ρ j * M₀) atTop (𝓝 0) := by
        simpa using hρ_lim.mul_const M₀
      have h1 : Tendsto (fun j ↦ Real.exp (ρ j * M₀)) atTop (𝓝 1) := by
        simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
      simpa using h1.mul_const r
    filter_upwards [hlim.eventually (gt_mem_nhds hr1)] with j hj ζ hζ
    have hζM : ‖ζ‖ ≤ M₀ := (mem_closedBall_zero_iff.mp (hMK hζ)).trans (le_max_left M_K 0)
    have hmem1 : Complex.exp ((ρ j : ℂ) * ζ) • z j ∈ Metric.ball 0 1 := by
      rw [mem_ball_zero_iff, norm_smul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hre : ρ j * ζ.re ≤ ρ j * M₀ :=
        mul_le_mul_of_nonneg_left ((Complex.re_le_norm ζ).trans hζM) (hρ j).le
      exact (mul_le_mul (Real.exp_le_exp.mpr hre) (hz j).2.le (norm_nonneg _)
        (Real.exp_pos _).le).trans_lt hj
    dsimp only
    rw [div_pow, hg_pow (ψ j) _ hmem1, cpow_div_pow_eq (hρ j) hm_ne]

end Part2

/-! ### 4. Extension to Open Star-Shaped Domains -/

section StarConvexExtension

private lemma isConnected_of_starConvex_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hstar : StarConvex ℝ (0 : E) U) (h0 : (0 : E) ∈ U) :
    IsConnected U := by
  refine ⟨⟨0, h0⟩, ?_⟩
  let S : Set (Set E) := {s | ∃ x ∈ U, s = (fun t : ℝ ↦ t • x) '' Set.Icc (0 : ℝ) 1}
  have hU_eq : U = ⋃₀ S := by
    ext y
    constructor
    · intro hy
      exact ⟨_, ⟨y, hy, rfl⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, one_smul ℝ y⟩⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, ⟨t, ⟨ht0, ht1⟩, rfl⟩⟩
      simpa using hstar hx (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  rw [hU_eq]
  refine isPreconnected_sUnion (0 : E) S ?_ ?_
  · rintro _ ⟨x, _, rfl⟩
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, zero_smul ℝ x⟩
  · rintro _ ⟨x, _, rfl⟩
    exact isPreconnected_Icc.image (fun t : ℝ ↦ t • x)
      (continuous_id.smul continuous_const).continuousOn

private lemma exists_compact_thickening {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {U K : Set E} (hU : IsOpen U) (hKU : K ⊆ U) (hK : IsCompact K) :
    ∃ (ε : ℝ) (K' : Set E), 0 < ε ∧ K' ⊆ U ∧ IsCompact K' ∧
      ∀ x ∈ K, Metric.closedBall x ε ⊆ K' := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, ∅, one_pos, empty_subset U, isCompact_empty, fun _ hx ↦ hx.elim⟩
  choose r hr_pos hr_sub using fun x : K ↦ Metric.isOpen_iff.mp hU x.1 (hKU x.2)
  have hcov : K ⊆ ⋃ x : K, Metric.ball x.1 (r x / 2) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hr_pos ⟨x, hx⟩))⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 (r x / 2))
    (fun _ ↦ isOpen_ball) hcov
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hKne
    obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.mp (hs hx₀)
    exact ⟨y, hy⟩
  let ε : ℝ := s.inf' hs_ne (fun x ↦ r x / 4)
  have hε_pos : 0 < ε :=
    (Finset.lt_inf'_iff hs_ne).mpr fun x _ ↦ div_pos (hr_pos x) (by norm_num)
  let K' : Set E := (fun p : E × E ↦ p.1 + p.2) '' (K ×ˢ Metric.closedBall (0 : E) ε)
  refine ⟨ε, K', hε_pos, ?_, (hK.prod (isCompact_closedBall 0 ε)).image continuous_add, ?_⟩
  · rintro y ⟨⟨z, v⟩, ⟨hzK, hv⟩, rfl⟩
    obtain ⟨x, hxs, hzx⟩ := Set.mem_iUnion₂.mp (hs hzK)
    have hεx : ε ≤ r x / 4 := Finset.inf'_le (fun x ↦ r x / 4) hxs
    have hdist : dist (z + v) x.1 < r x := by
      calc dist (z + v) x.1 ≤ dist (z + v) z + dist z x.1 := dist_triangle _ _ _
        _ = ‖v‖ + dist z x.1 := by simp [dist_eq_norm]
        _ < r x / 4 + r x / 2 := add_lt_add_of_le_of_lt
              ((mem_closedBall_zero_iff.mp hv).trans hεx) (mem_ball.mp hzx)
        _ < r x := by linarith [hr_pos x]
    exact hr_sub x (mem_ball.mpr hdist)
  · intro x hxK y hy
    refine ⟨(x, y - x), ⟨hxK, mem_closedBall_zero_iff.mpr ?_⟩, add_sub_cancel x y⟩
    simpa [dist_eq_norm] using mem_closedBall.mp hy

private def openRect (x₁ x₂ y₁ y₂ : ℝ) : Set ℂ :=
  {μ : ℂ | x₁ < μ.re ∧ μ.re < x₂ ∧ y₁ < μ.im ∧ μ.im < y₂}

private lemma isOpen_openRect (x₁ x₂ y₁ y₂ : ℝ) : IsOpen (openRect x₁ x₂ y₁ y₂) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)))

private lemma convex_openRect (x₁ x₂ y₁ y₂ : ℝ) : Convex ℝ (openRect x₁ x₂ y₁ y₂) := by
  have hcomb : ∀ {u v c a b : ℝ}, c < u → c < v → 0 ≤ a → 0 ≤ b → a + b = 1 →
      c < a * u + b * v := fun {u v c a b} hu hv ha hb hab ↦ by
    have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; subst hab; linarith
    · have h1 : a * c < a * u := mul_lt_mul_of_pos_left hu ha'
      have h2 : b * c ≤ b * v := mul_le_mul_of_nonneg_left hv.le hb
      linarith
  rintro z ⟨hz1, hz2, hz3, hz4⟩ w ⟨hw1, hw2, hw3, hw4⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  · exact hcomb hz1 hw1 ha hb hab
  · linarith [hcomb (neg_lt_neg hz2) (neg_lt_neg hw2) ha hb hab]
  · exact hcomb hz3 hw3 ha hb hab
  · linarith [hcomb (neg_lt_neg hz4) (neg_lt_neg hw4) ha hb hab]

/-- Radial dichotomy on a compact subset `K` of an open star-shaped domain `U`: along complex
rays `μ ↦ H j (μ • w j)` through points `w j ∈ K`, a subsequence is either simultaneously
bounded or diverges to `∞` at both `0` and `w j`. -/
private lemma radial_dichotomy_starConvex {n : ℕ} {U K : Set (EuclideanSpace ℂ (Fin n))}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hKU : K ⊆ U) (hK : IsCompact K)
    {δ : ℝ} (hδ₀ : 0 < δ)
    {H : ℕ → EuclideanSpace ℂ (Fin n) → ℂ} (hH : ∀ j, DifferentiableOn ℂ (H j) U)
    (hHnz : ∀ j, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ, H j z ≠ 0)
    (hHbd : ∀ L ⊆ U, IsCompact L →
      ∃ B : ℝ, ∀ j, ∀ z ∈ L, ‖totalDeriv (H j) z‖ / (1 + ‖H j z‖ ^ 2) ≤ B)
    {w : ℕ → EuclideanSpace ℂ (Fin n)} (hw : ∀ j, w j ∈ K) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∃ C : ℝ, ∀ᶠ k in atTop, ‖H (σ k) 0‖ ≤ C ∧ ‖H (σ k) (w (σ k))‖ ≤ C) ∨
       (∀ M : ℝ, ∀ᶠ k in atTop, M ≤ ‖H (σ k) 0‖ ∧ M ≤ ‖H (σ k) (w (σ k))‖)) := by
  let S : Set (EuclideanSpace ℂ (Fin n)) :=
    (fun p : ℝ × EuclideanSpace ℂ (Fin n) ↦ (p.1 : ℂ) • p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ K)
  have hSU : S ⊆ U := by
    rintro _ ⟨⟨t, z⟩, ⟨⟨ht0, ht1⟩, hzK⟩, rfl⟩
    have hmem := hstar (hKU hzK) (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    simpa [Complex.coe_smul] using hmem
  have hS_cpt : IsCompact S :=
    (isCompact_Icc.prod hK).image
      ((Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd)
  obtain ⟨ε, S', hε_pos, hS'U, hS'_cpt, hS'_thick⟩ :=
    exists_compact_thickening hU hSU hS_cpt
  obtain ⟨B, hB⟩ := hHbd S' hS'U hS'_cpt
  obtain ⟨R_K, hRK⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℂ (Fin n))
  let M_K : ℝ := max R_K 1
  have hMK_pos : 0 < M_K := lt_of_lt_of_le one_pos (le_max_right R_K 1)
  have hw_norm : ∀ z ∈ K, ‖z‖ ≤ M_K := fun z hz ↦
    (mem_closedBall_zero_iff.mp (hRK hz)).trans (le_max_left R_K 1)
  let η₀ : ℝ := min (ε / (4 * M_K)) (min (δ / (4 * M_K)) (1 / 4))
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hη₀_ε : 4 * η₀ * M_K ≤ ε := by
    have h1 : η₀ ≤ ε / (4 * M_K) := min_le_left _ _
    have h2 : η₀ * (4 * M_K) ≤ ε := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hη₀_δ : 4 * η₀ * M_K ≤ δ := by
    have h1 : η₀ ≤ δ / (4 * M_K) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : η₀ * (4 * M_K) ≤ δ := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hη₀_q : η₀ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let Ω : Set ℂ := openRect (-2 * η₀) (1 + 2 * η₀) (-2 * η₀) (2 * η₀)
  let R₁ : Set ℂ := openRect (-2 * η₀) (1 + 2 * η₀) (η₀ / 2) (2 * η₀)
  let R₂ : Set ℂ := openRect (-2 * η₀) (1 + 2 * η₀) (-2 * η₀) (-η₀ / 2)
  let R₃ : Set ℂ := openRect (η₀ / 2) (1 + 2 * η₀) (-2 * η₀) (2 * η₀)
  let R₄ : Set ℂ := openRect (-2 * η₀) (-η₀ / 2) (-2 * η₀) (2 * η₀)
  let A : Set ℂ := ((R₁ ∪ R₃) ∪ R₂) ∪ R₄
  have hA_open : IsOpen A :=
    (((isOpen_openRect _ _ _ _).union (isOpen_openRect _ _ _ _)).union
      (isOpen_openRect _ _ _ _)).union (isOpen_openRect _ _ _ _)
  have hA_conn : IsPreconnected A := by
    have h13 : IsPreconnected (R₁ ∪ R₃) :=
      IsPreconnected.union ((1 : ℂ) + (η₀ : ℂ) * Complex.I)
        ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩
        ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩
        (convex_openRect _ _ _ _).isPreconnected (convex_openRect _ _ _ _).isPreconnected
    have h132 : IsPreconnected ((R₁ ∪ R₃) ∪ R₂) :=
      IsPreconnected.union ((1 : ℂ) - (η₀ : ℂ) * Complex.I)
        (Or.inr ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩)
        ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩
        h13 (convex_openRect _ _ _ _).isPreconnected
    exact IsPreconnected.union (-(η₀ : ℂ) + (η₀ : ℂ) * Complex.I)
      (Or.inl (Or.inl ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩))
      ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩
      h132 (convex_openRect _ _ _ _).isPreconnected
  have hA_sub_Ω : A ⊆ Ω := by
    rintro μ (((h | h) | h) | h) <;>
      exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
  have hA_norm : ∀ μ ∈ A, η₀ / 2 < ‖μ‖ := by
    rintro μ (((h | h) | h) | h)
    · exact h.2.2.1.trans_le (Complex.im_le_norm μ)
    · exact h.1.trans_le (Complex.re_le_norm μ)
    · have : -μ.im ≤ ‖μ‖ := (neg_le_abs μ.im).trans (Complex.abs_im_le_norm μ)
      linarith [h.2.2.2]
    · have : -μ.re ≤ ‖μ‖ := (neg_le_abs μ.re).trans (Complex.abs_re_le_norm μ)
      linarith [h.2.1]
  have h1_mem_A : (1 : ℂ) ∈ A :=
    Or.inl (Or.inl (Or.inr ⟨by simp; linarith, by simp; linarith, by simp; linarith,
      by simp; linarith⟩))
  have hsph_sub_A : Metric.sphere (0 : ℂ) η₀ ⊆ A := fun μ hμ ↦ by
    have hn : ‖μ‖ = η₀ := mem_sphere_zero_iff_norm.mp hμ
    have hre : |μ.re| ≤ η₀ := hn ▸ Complex.abs_re_le_norm μ
    have him : |μ.im| ≤ η₀ := hn ▸ Complex.abs_im_le_norm μ
    rw [abs_le] at hre him
    have hsq : μ.re ^ 2 + μ.im ^ 2 = η₀ ^ 2 := by
      have h1 := Complex.sq_norm μ
      rw [Complex.normSq_apply, hn] at h1
      nlinarith
    by_cases h1 : η₀ / 2 < μ.im
    · exact Or.inl (Or.inl (Or.inl ⟨by linarith, by linarith, h1, by linarith⟩))
    · by_cases h2 : μ.im < -η₀ / 2
      · exact Or.inl (Or.inr ⟨by linarith, by linarith, by linarith, h2⟩)
      · by_cases h3 : η₀ / 2 < μ.re
        · exact Or.inl (Or.inl (Or.inr ⟨h3, by linarith, by linarith, by linarith⟩))
        · by_cases h4 : μ.re < -η₀ / 2
          · exact Or.inr ⟨by linarith, h4, by linarith, by linarith⟩
          · push Not at h1 h2 h3 h4
            nlinarith [sq_nonneg μ.re, sq_nonneg μ.im]
  have hball_sub_Ω : Metric.ball (0 : ℂ) (3 * η₀ / 2) ⊆ Ω := fun μ hμ ↦ by
    have hn : ‖μ‖ < 3 * η₀ / 2 := mem_ball_zero_iff.mp hμ
    have hre := (Complex.abs_re_le_norm μ).trans_lt hn
    have him := (Complex.abs_im_le_norm μ).trans_lt hn
    rw [abs_lt] at hre him
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hΩ_mem_S' : ∀ j, ∀ μ ∈ Ω, μ • w j ∈ S' := fun j μ hμ ↦ by
    let t : ℝ := max 0 (min 1 μ.re)
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have htw_S : (t : ℂ) • w j ∈ S := ⟨(t, w j), ⟨ht_mem, hw j⟩, rfl⟩
    have hre_diff : |μ.re - t| ≤ 2 * η₀ := by
      rw [abs_le]
      by_cases h0 : μ.re < 0
      · have : t = 0 := max_eq_left ((min_le_right 1 μ.re).trans h0.le)
        rw [this]; exact ⟨by linarith [hμ.1], by linarith⟩
      · by_cases h1 : 1 < μ.re
        · have : t = 1 := by
            dsimp [t]; rw [min_eq_left h1.le, max_eq_right zero_le_one]
          rw [this]; exact ⟨by linarith, by linarith [hμ.2.1]⟩
        · push Not at h0 h1
          have : t = μ.re := by dsimp [t]; rw [min_eq_right h1, max_eq_right h0]
          rw [this]; exact ⟨by linarith, by linarith⟩
    have hdiff_le : ‖μ - (t : ℂ)‖ ≤ 4 * η₀ := by
      have hsq : ‖μ - (t : ℂ)‖ ^ 2 ≤ (4 * η₀) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
        have hre_sq : (μ.re - t) ^ 2 ≤ (2 * η₀) ^ 2 := by
          rw [← sq_abs (μ.re - t)]; nlinarith [abs_nonneg (μ.re - t)]
        have him_sq : μ.im ^ 2 ≤ (2 * η₀) ^ 2 := by nlinarith [hμ.2.2.1, hμ.2.2.2]
        nlinarith
      nlinarith [norm_nonneg (μ - (t : ℂ))]
    refine hS'_thick _ htw_S (mem_closedBall.mpr ?_)
    rw [dist_eq_norm, ← sub_smul, norm_smul]
    exact (mul_le_mul hdiff_le (hw_norm (w j) (hw j)) (norm_nonneg _) (by positivity)).trans hη₀_ε
  let g : ℕ → ℂ → ℂ := fun j μ ↦ H j (μ • w j)
  have hg_Ω : ∀ j, DifferentiableOn ℂ (g j) Ω := fun j μ hμ ↦ by
    have hmem : μ • w j ∈ U := hS'U (hΩ_mem_S' j μ hμ)
    have hfat := (hH j _ hmem).differentiableAt (hU.mem_nhds hmem)
    exact (hfat.comp μ (differentiableAt_id.smul_const (w j))).differentiableWithinAt
  have hg_A : ∀ j, DifferentiableOn ℂ (g j) A := fun j ↦ (hg_Ω j).mono hA_sub_Ω
  have hg_ball : ∀ j, DifferentiableOn ℂ (g j) (Metric.ball 0 (3 * η₀ / 2)) :=
    fun j ↦ (hg_Ω j).mono hball_sub_Ω
  have hg_sph_bd : ∀ L ⊆ A, IsCompact L →
      ∃ M : ℝ, ∀ j, ∀ μ ∈ L, Complex.sphericalDeriv (g j) μ ≤ M := fun L hLA _ ↦ by
    refine ⟨(η₀ / 2)⁻¹ * max B 0, fun j μ hμL ↦ ?_⟩
    have hμA := hLA hμL
    have hμS' := hΩ_mem_S' j μ (hA_sub_Ω hμA)
    have hfat := (hH j _ (hS'U hμS')).differentiableAt (hU.mem_nhds (hS'U hμS'))
    rw [sphericalDeriv_ray (norm_pos_iff.mp ((half_pos hη₀_pos).trans (hA_norm μ hμA))) hfat]
    exact mul_le_mul (inv_anti₀ (half_pos hη₀_pos) (hA_norm μ hμA).le)
      ((hB j _ hμS').trans (le_max_left B 0)) (by positivity)
      (inv_nonneg.mpr (half_pos hη₀_pos).le)
  obtain ⟨σ, hσ, hmarty⟩ := Complex.exists_subseq_marty_of_bounded_sphericalDeriv
    hA_open hA_conn hg_A hg_sph_bd
  refine ⟨σ, hσ, ?_⟩
  let K_cpt : Set ℂ := Metric.sphere (0 : ℂ) η₀ ∪ {1}
  have hKcpt_sub : K_cpt ⊆ A := union_subset hsph_sub_A (singleton_subset_iff.mpr h1_mem_A)
  have hKcpt : IsCompact K_cpt := (isCompact_sphere 0 η₀).union isCompact_singleton
  have hη_lt : η₀ < 3 * η₀ / 2 := by linarith
  rcases hmarty with ⟨u, hu_diff, hconv⟩ | hdiv
  · left
    obtain ⟨U_bd, hU_bd⟩ := hKcpt.exists_bound_of_continuousOn (hu_diff.continuousOn.mono hKcpt_sub)
    have hunif := Metric.tendstoUniformlyOn_iff.mp
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hA_open).mp hconv
        K_cpt hKcpt_sub hKcpt) 1 one_pos
    refine ⟨max U_bd 0 + 1, ?_⟩
    filter_upwards [hunif] with k hk
    have hK_bd : ∀ μ ∈ K_cpt, ‖g (σ k) μ‖ ≤ max U_bd 0 + 1 := fun μ hμ ↦ by
      have hd : ‖g (σ k) μ - u μ‖ < 1 := by
        simpa [dist_eq_norm, norm_sub_rev] using hk μ hμ
      calc ‖g (σ k) μ‖ = ‖(g (σ k) μ - u μ) + u μ‖ := by congr 1; abel
        _ ≤ ‖g (σ k) μ - u μ‖ + ‖u μ‖ := norm_add_le _ _
        _ ≤ max U_bd 0 + 1 := by linarith [(hU_bd μ hμ).trans (le_max_left U_bd 0)]
    have h0 := norm_le_of_sphere_le hη_lt (hg_ball (σ k))
      (fun μ hμ ↦ hK_bd μ (Or.inl hμ)) (mem_closedBall_self hη₀_pos.le)
    have h1 := hK_bd 1 (Or.inr rfl)
    simpa [g] using And.intro h0 h1
  · right
    intro M
    let M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right M 1)
    filter_upwards [hdiv M' K_cpt hKcpt_sub hKcpt] with k hk
    have hball_δ : ∀ μ ∈ Metric.ball (0 : ℂ) (3 * η₀ / 2),
        μ • w (σ k) ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ := fun μ hμ ↦ by
      rw [mem_ball_zero_iff, norm_smul]
      have h1 : ‖μ‖ * ‖w (σ k)‖ ≤ (3 * η₀ / 2) * M_K :=
        mul_le_mul (mem_ball_zero_iff.mp hμ).le (hw_norm (w (σ k)) (hw (σ k)))
          (norm_nonneg _) (by positivity)
      linarith [mul_pos hη₀_pos hMK_pos]
    have hinv_diff : DifferentiableOn ℂ (fun μ ↦ (g (σ k) μ)⁻¹)
        (Metric.ball 0 (3 * η₀ / 2)) := fun μ hμ ↦
      (hg_ball (σ k) μ hμ).inv (hHnz (σ k) _ (hball_δ μ hμ))
    have hsph_inv : ∀ μ ∈ Metric.sphere (0 : ℂ) η₀, ‖(g (σ k) μ)⁻¹‖ ≤ M'⁻¹ := fun μ hμ ↦ by
      rw [norm_inv]
      exact inv_anti₀ hM'_pos (hk μ (Or.inl hμ))
    have h0_inv := norm_le_of_sphere_le hη_lt hinv_diff hsph_inv (mem_closedBall_self hη₀_pos.le)
    rw [norm_inv] at h0_inv
    have h0_ge : M ≤ ‖g (σ k) 0‖ :=
      (le_max_left M 1).trans
        ((inv_le_inv₀ (norm_pos_iff.mpr (hHnz (σ k) _ (hball_δ 0 (mem_ball_self (by positivity)))))
          hM'_pos).mp h0_inv)
    have h1_ge : M ≤ ‖g (σ k) 1‖ := (le_max_left M 1).trans (hk 1 (Or.inr rfl))
    simpa [g] using And.intro h0_ge h1_ge

/-- Radial-total-derivative Marty criterion on an open star-shaped domain `U ⊆ ℂⁿ` containing
`ball 0 δ`: uniform boundedness of `‖totalDeriv (F t) z‖ / (1 + ‖F t z‖^2)` on compact subsets
of `U` forces normality of `F` on `U`. -/
private lemma isNormalFamilyOn_of_totalDeriv_bounded_starConvex {n : ℕ}
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    {δ : ℝ} (hδ₀ : 0 < δ) (hball : Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ ⊆ U)
    {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ} (hF : ∀ t, DifferentiableOn ℂ (F t) U)
    (hnz : ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ, F t z ≠ 0)
    (hbd : ∀ K ⊆ U, IsCompact K →
      ∃ B : ℝ, ∀ t, ∀ z ∈ K, ‖totalDeriv (F t) z‖ / (1 + ‖F t z‖ ^ 2) ≤ B) :
    Complex.IsNormalFamilyOn F U := by
  rw [Complex.isNormalFamilyOn_iff]
  intro ψ _
  let G : ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun m ↦ F (ψ m)
  by_cases h0_bd : ∃ M₀ : ℝ, ∀ m, ‖G m 0‖ ≤ M₀
  · obtain ⟨M₀, hM₀⟩ := h0_bd
    have hK_norm_bd : ∀ K ⊆ U, IsCompact K →
        ∃ C : ℝ, ∀ m, ∀ w ∈ K, ‖G m w‖ ≤ C := fun K hKU hK ↦ by
      by_contra hunb; push Not at hunb
      choose m_seq w hw_K hgt using fun j : ℕ ↦ hunb ((j : ℝ) + max M₀ 0 + 1)
      obtain ⟨σ, hσ, hcase⟩ := radial_dichotomy_starConvex hU hstar hKU hK hδ₀
        (fun j ↦ hF (ψ (m_seq j))) (fun j ↦ hnz (ψ (m_seq j)))
        (fun L hLU hL ↦ let ⟨B, hB⟩ := hbd L hLU hL; ⟨B, fun j ↦ hB (ψ (m_seq j))⟩) hw_K
      rcases hcase with ⟨C, hC⟩ | hdiv
      · obtain ⟨k, hkC, hk_gt⟩ := (hC.and (eventually_ge_atTop (⌈max C 0⌉₊ + 1))).exists
        have hle1 : (k : ℝ) ≤ (σ k : ℝ) := by exact_mod_cast hσ.id_le k
        have hle2 : max C 0 ≤ (⌈max C 0⌉₊ : ℝ) := Nat.le_ceil _
        have hk_cast : (⌈max C 0⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_gt
        linarith [hgt (σ k), hkC.2, le_max_left C 0, le_max_right M₀ 0]
      · obtain ⟨k, hk⟩ := (hdiv (M₀ + 1)).exists
        linarith [hk.1, hM₀ (m_seq (σ k))]
    have hsph_bd : ∀ K ⊆ U, IsCompact K →
        ∃ B : ℝ, ∀ m, ∀ z ∈ K, Complex.sphericalDeriv (G m) z ≤ B := fun K hKU hK ↦ by
      obtain ⟨ε, K', hε_pos, hK'U, hK'_cpt, hK'_thick⟩ :=
        exists_compact_thickening hU hKU hK
      obtain ⟨C, hC⟩ := hK_norm_bd K' hK'U hK'_cpt
      have hcov : K ⊆ ⋃ x : K, Metric.ball x.1 (ε / 2) := fun x hx ↦
        Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos hε_pos)⟩
      obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 (ε / 2))
        (fun _ ↦ isOpen_ball) hcov
      have hB_loc : ∀ x : K, ∃ Bx : ℝ, ∀ m,
          ∀ z ∈ Metric.ball x.1 (ε / 2), Complex.sphericalDeriv (G m) z ≤ Bx := fun x ↦ by
        have hGshift_diff : ∀ m, DifferentiableOn ℂ
            (fun w : EuclideanSpace ℂ (Fin n) ↦ G m (x.1 + (1 : ℂ) • w)) (Metric.ball 0 ε) := by
          intro m w hw
          have hmem : x.1 + (1 : ℂ) • w ∈ U := by
            refine hK'U (hK'_thick x.1 x.2 (mem_closedBall.mpr ?_))
            simpa [dist_eq_norm] using (mem_ball_zero_iff.mp hw).le
          have hfat := (hF (ψ m) _ hmem).differentiableAt (hU.mem_nhds hmem)
          have haff : DifferentiableAt ℂ (fun u : EuclideanSpace ℂ (Fin n) ↦ x.1 + (1 : ℂ) • u) w :=
            (differentiableAt_id.const_smul (1 : ℂ)).const_add x.1
          exact (hfat.comp w haff).differentiableWithinAt
        have hGshift_bd : ∀ m, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) ε,
            ‖G m (x.1 + (1 : ℂ) • w)‖ ≤ C := fun m w hw ↦
          hC m _ (hK'_thick x.1 x.2 (mem_closedBall.mpr (by
            simpa [dist_eq_norm] using (mem_ball_zero_iff.mp hw).le)))
        obtain ⟨Bx, hBx⟩ := sphericalDeriv_bounded_of_norm_bounded hGshift_diff hGshift_bd
          (Metric.closedBall 0 (ε / 2)) (closedBall_subset_ball (half_lt_self hε_pos))
          (isCompact_closedBall 0 (ε / 2))
        refine ⟨Bx, fun m z hz ↦ ?_⟩
        have hzU : z ∈ U := hK'U (hK'_thick x.1 x.2 (mem_closedBall.mpr
          ((mem_ball.mp hz).le.trans (half_le_self hε_pos.le))))
        have hfat := (hF (ψ m) z hzU).differentiableAt (hU.mem_nhds hzU)
        have haff_eq : x.1 + (1 : ℂ) • (z - x.1) = z := by simp
        have hcomp := Complex.sphericalDeriv_comp_affine (f := G m) (z := x.1) (ρ := 1)
          (ζ := z - x.1) (by rwa [haff_eq])
        rw [haff_eq, norm_one, one_mul] at hcomp
        rw [← hcomp]
        exact hBx m (z - x.1) (mem_closedBall_zero_iff.mpr (by
          simpa [dist_eq_norm] using (mem_ball.mp hz).le))
      choose Bx hBx using hB_loc
      refine ⟨∑ x ∈ s, max (Bx x) 0, fun m z hz ↦ ?_⟩
      obtain ⟨x, hxs, hzx⟩ := Set.mem_iUnion₂.mp (hs hz)
      exact ((hBx x m z hzx).trans (le_max_left (Bx x) 0)).trans
        (Finset.single_le_sum (fun y _ ↦ le_max_right (Bx y) 0) hxs)
    exact Complex.exists_subseq_marty_of_bounded_sphericalDeriv hU
      (isConnected_of_starConvex_zero hstar (hball (mem_ball_self hδ₀))).isPreconnected
      (fun m ↦ hF (ψ m)) hsph_bd
  · obtain ⟨φ, hφ, hφ_ge⟩ := exists_strictMono_of_unbounded h0_bd
    refine ⟨φ, hφ, Or.inr fun M K hKU hK ↦ ?_⟩
    by_contra hnot_ev
    have hfreq : ∃ᶠ j in atTop, ∃ w ∈ K, ‖G (φ j) w‖ < M := by
      rw [Filter.not_eventually] at hnot_ev
      exact hnot_ev.mono fun j hj ↦ by push Not at hj; exact hj
    obtain ⟨τ, hτ, hτ_ex⟩ := Filter.extraction_of_frequently_atTop hfreq
    choose w hw_K hw_lt using hτ_ex
    obtain ⟨σ, hσ, hcase⟩ := radial_dichotomy_starConvex hU hstar hKU hK hδ₀
      (fun j ↦ hF (ψ (φ (τ j)))) (fun j ↦ hnz (ψ (φ (τ j))))
      (fun L hLU hL ↦ let ⟨B, hB⟩ := hbd L hLU hL; ⟨B, fun j ↦ hB (ψ (φ (τ j)))⟩) hw_K
    rcases hcase with ⟨C, hC⟩ | hdiv
    · obtain ⟨k, hkC, hk_gt⟩ := (hC.and (eventually_ge_atTop (⌈max C 0⌉₊ + 1))).exists
      have hle1 : (k : ℝ) ≤ (τ (σ k) : ℝ) := by
        exact_mod_cast (hσ.id_le k).trans (hτ.id_le (σ k))
      have hle2 : max C 0 ≤ (⌈max C 0⌉₊ : ℝ) := Nat.le_ceil _
      have hk_cast : (⌈max C 0⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_gt
      linarith [hkC.1, hφ_ge (τ (σ k)), le_max_left C 0]
    · obtain ⟨k, hk⟩ := (hdiv M).exists
      linarith [hk.2, hw_lt (σ k)]

private lemma norm_exp_sub_one_le_two_mul {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - 1‖ ≤ 2 * ‖w‖ := by
  have h1 := Complex.norm_exp_sub_one_sub_id_le hw
  calc ‖Complex.exp w - 1‖ = ‖(Complex.exp w - 1 - w) + w‖ := by congr 1; ring
    _ ≤ ‖Complex.exp w - 1 - w‖ + ‖w‖ := norm_add_le _ _
    _ ≤ ‖w‖ ^ 2 + ‖w‖ := add_le_add h1 le_rfl
    _ ≤ 2 * ‖w‖ := by nlinarith [norm_nonneg w]

/-- Cao--Liu exponential Zalcman rescaling lemma on an open star-shaped domain `U ⊆ ℂⁿ`
containing `ball 0 δ` for `-1 < k < 1`. If `F` is a non-normal family of holomorphic functions
on `U` whose members are nonvanishing on `ball 0 δ`, then there exist a closed ball
`closedBall c R ⊆ U` (`R > 0`), a subsequence `ψ`, centers `z m ∈ ball c R \ {0}`, scales
`ρ m > 0` with `ρ m → 0`, and a non-constant entire function `G : ℂ → ℂ` such that
`exp (ρ m * ζ) • z m ∈ ball c R` eventually on every disc `ball 0 M` and
`F (ψ m) (exp (ρ m * ζ) • z m) / ρ m ^ k → G ζ` locally uniformly on `ℂ`. -/
theorem liu_cao_zalcman_starConvex {n : ℕ} {U : Set (EuclideanSpace ℂ (Fin n))}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    {δ k : ℝ} (hδ₀ : 0 < δ) (hball : Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ ⊆ U)
    (hk₁ : -1 < k) (hk₂ : k < 1) {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : ∀ t, DifferentiableOn ℂ (F t) U)
    (hnz : ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ, F t z ≠ 0)
    (hnot : ¬ Complex.IsNormalFamilyOn F U) :
    ∃ (c : EuclideanSpace ℂ (Fin n)) (R : ℝ) (ψ : ℕ → ℕ)
        (z : ℕ → EuclideanSpace ℂ (Fin n)) (ρ : ℕ → ℝ) (G : ℂ → ℂ),
      0 < R ∧ Metric.closedBall c R ⊆ U ∧ StrictMono ψ ∧
      (∀ m, 0 < ‖z m‖ ∧ z m ∈ Metric.ball c R) ∧
      (∀ m, 0 < ρ m) ∧ Tendsto ρ atTop (𝓝 0) ∧ Differentiable ℂ G ∧
      ¬ (∃ a : ℂ, ∀ ζ : ℂ, G ζ = a) ∧
      (∀ M : ℝ, ∀ᶠ m in atTop, ∀ ζ ∈ Metric.ball (0 : ℂ) M,
        Complex.exp ((ρ m : ℂ) * ζ) • z m ∈ Metric.ball c R) ∧
      TendstoLocallyUniformlyOn
        (fun m (ζ : ℂ) ↦
          F (ψ m) (Complex.exp ((ρ m : ℂ) * ζ) • z m) / ((ρ m : ℂ) ^ (k : ℂ)))
        G atTop Set.univ := by
  have hunb_tot : ¬ ∀ K ⊆ U, IsCompact K → ∃ B : ℝ, ∀ t,
      ∀ z ∈ K, ‖totalDeriv (F t) z‖ / (1 + ‖F t z‖ ^ 2) ≤ B := fun hbd ↦
    hnot (isNormalFamilyOn_of_totalDeriv_bounded_starConvex hU hstar hδ₀ hball hF hnz hbd)
  push Not at hunb_tot
  obtain ⟨K, hKU, hK, hunb_K⟩ := hunb_tot
  obtain ⟨R, K', hR_pos, hK'U, _, hK'_thick⟩ := exists_compact_thickening hU hKU hK
  let r₀ : ℝ := R / 2
  have hr₀_pos : 0 < r₀ := half_pos hR_pos
  have hr₀_lt : r₀ < R := half_lt_self hR_pos
  have hcov : K ⊆ ⋃ x : K, Metric.ball x.1 r₀ := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self hr₀_pos⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 r₀)
    (fun _ ↦ isOpen_ball) hcov
  have hex_c : ∃ x ∈ s, ∀ B : ℝ, ∃ t, ∃ z ∈ Metric.closedBall x.1 r₀,
      B < ‖totalDeriv (F t) z‖ / (1 + ‖F t z‖ ^ 2) := by
    by_contra hall; push Not at hall
    choose Bx hBx using fun x : s ↦ hall x.1 x.2
    obtain ⟨t, z, hzK, hgt⟩ := hunb_K (∑ x ∈ s.attach, max (Bx x) 0)
    obtain ⟨x, hxs, hzx⟩ := Set.mem_iUnion₂.mp (hs hzK)
    have hle := ((hBx ⟨x, hxs⟩ t z (ball_subset_closedBall hzx)).trans
      (le_max_left (Bx ⟨x, hxs⟩) 0)).trans
      (Finset.single_le_sum (fun y _ ↦ le_max_right (Bx y) 0) (Finset.mem_attach s ⟨x, hxs⟩))
    linarith
  obtain ⟨⟨c, hcK⟩, _, hunb_r₀⟩ := hex_c
  have hR_cb : Metric.closedBall c R ⊆ U := (hK'_thick c hcK).trans hK'U
  let Φ : ℕ → EuclideanSpace ℂ (Fin n) → ℝ :=
    fun t z ↦ (R - ‖z - c‖) * pangScale hk₁ hk₂ ‖totalDeriv (F t) z‖ ‖F t z‖
  have hΦ_cont : ∀ t, ContinuousOn (Φ t) (Metric.closedBall c R) := fun t ↦
    (continuousOn_const.sub (continuous_id.sub continuous_const).norm.continuousOn).mul
      ((continuous_pangScale hk₁ hk₂).comp_continuousOn
        (((differentiableOn_totalDeriv hU (hF t)).continuousOn.mono hR_cb).norm.prodMk
          ((hF t).continuousOn.mono hR_cb).norm))
  choose z_max hz_max_cb hz_max using fun t ↦
    (isCompact_closedBall c R).exists_isMaxOn ⟨c, mem_closedBall_self hR_pos.le⟩ (hΦ_cont t)
  have hunb_M : ¬ ∃ C : ℝ, ∀ t, Φ t (z_max t) ≤ C := by
    rintro ⟨C, hC⟩
    let C₁ : ℝ := max (C / (R - r₀)) 1
    obtain ⟨t, w, hw, hgt⟩ := hunb_r₀ (C₁ ^ 2)
    have hw_r₀ : ‖w - c‖ ≤ r₀ := by simpa [dist_eq_norm] using mem_closedBall.mp hw
    have hΦ_le :=
      (hz_max t (mem_closedBall.mpr (by simpa [dist_eq_norm] using hw_r₀.trans hr₀_lt.le))).trans
        (hC t)
    have hsc_le : pangScale hk₁ hk₂ ‖totalDeriv (F t) w‖ ‖F t w‖ ≤ C₁ := by
      have h1 : (R - r₀) * pangScale hk₁ hk₂ ‖totalDeriv (F t) w‖ ‖F t w‖ ≤ C :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith) (pangScale_nonneg _ _ _ _)) hΦ_le
      exact ((le_div_iff₀' (sub_pos.mpr hr₀_lt)).mpr h1).trans (le_max_left _ _)
    have hC1 : 1 ≤ C₁ := le_max_right _ _
    have hge := pangScale_ge_sqrt_div hk₁ hk₂ (A := ‖totalDeriv (F t) w‖) (B := ‖F t w‖)
      (norm_nonneg _) (by nlinarith)
    have hsq : ((‖totalDeriv (F t) w‖ / (1 + ‖F t w‖ ^ 2)) ^ (1 / 2 : ℝ)) ^ 2 ≤ C₁ ^ 2 := by
      have hnn : 0 ≤ (‖totalDeriv (F t) w‖ / (1 + ‖F t w‖ ^ 2)) ^ (1 / 2 : ℝ) := by positivity
      nlinarith [hge.trans hsc_le]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hsq
    linarith
  obtain ⟨ψ₀, hψ₀, hM_ge⟩ := exists_strictMono_of_unbounded hunb_M
  let z_star : ℕ → EuclideanSpace ℂ (Fin n) := fun m ↦ z_max (ψ₀ m)
  let G_star : ℕ → ℝ :=
    fun m ↦ pangScale hk₁ hk₂ ‖totalDeriv (F (ψ₀ m)) (z_star m)‖ ‖F (ψ₀ m) (z_star m)‖
  let R_s : ℕ → ℝ := fun m ↦ Φ (ψ₀ m) (z_star m)
  have hR_s_pos : ∀ m, 0 < R_s m := fun m ↦ by linarith [hM_ge m]
  have hz_star_lt : ∀ m, ‖z_star m - c‖ < R := fun m ↦
    lt_of_le_of_ne (by simpa [dist_eq_norm] using mem_closedBall.mp (hz_max_cb (ψ₀ m))) fun heq ↦ by
      have h0 : R_s m = 0 := by simp [R_s, Φ, heq]
      linarith [hR_s_pos m]
  have hG_star_pos : ∀ m, 0 < G_star m := fun m ↦ by
    by_contra hle; push Not at hle
    linarith [hR_s_pos m, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hz_star_lt m).le) hle]
  have hz_star_pos : ∀ m, 0 < ‖z_star m‖ := fun m ↦ norm_pos_iff.mpr fun hz0 ↦ by
    have hpos := (pangScale_pos_iff hk₁ hk₂ (norm_nonneg _) _).mp (hG_star_pos m)
    rw [hz0, totalDeriv_zero_point, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  let ρ₀ : ℕ → ℝ := fun m ↦ (G_star m)⁻¹
  have hρ₀_pos : ∀ m, 0 < ρ₀ m := fun m ↦ inv_pos.mpr (hG_star_pos m)
  have hR_s_eq : ∀ m, R - ‖z_star m - c‖ = ρ₀ m * R_s m := fun m ↦ by
    have hRs : R_s m = (R - ‖z_star m - c‖) * G_star m := rfl
    rw [hRs]; dsimp [ρ₀]; field_simp [(hG_star_pos m).ne']
  have hR_s_atTop : Tendsto R_s atTop atTop :=
    tendsto_atTop_mono hM_ge (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hρ₀_lim : Tendsto ρ₀ atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun m ↦ ?_)
      (hR_s_atTop.atTop_div_const hR_pos))
    have hle_R : R_s m ≤ R * G_star m :=
      mul_le_mul_of_nonneg_right (sub_le_self R (norm_nonneg _)) (hG_star_pos m).le
    exact (div_le_iff₀ hR_pos).mpr (by linarith)
  let L : ℝ := ‖c‖ + R
  have hL_pos : 0 < L := by linarith [norm_nonneg c]
  have hz_star_le_L : ∀ m, ‖z_star m‖ ≤ L := fun m ↦ by
    calc ‖z_star m‖ = ‖(z_star m - c) + c‖ := by congr 1; abel
      _ ≤ ‖z_star m - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ L := by linarith [(hz_star_lt m).le]
  let h_raw : ℕ → ℂ → ℂ := fun m ζ ↦
    F (ψ₀ m) (Complex.exp ((ρ₀ m : ℂ) * ζ) • z_star m) / ((ρ₀ m : ℂ) ^ (k : ℂ))
  have h_raw_maps : ∀ M > 0, ∀ᶠ m in atTop, ∀ ζ ∈ Metric.ball (0 : ℂ) M,
      Complex.exp ((ρ₀ m : ℂ) * ζ) • z_star m ∈ Metric.ball c R ∧
        R - ‖z_star m - c‖ ≤ 2 * (R - ‖Complex.exp ((ρ₀ m : ℂ) * ζ) • z_star m - c‖) := by
    intro M hM
    have hρM : ∀ᶠ m in atTop, ρ₀ m * M ≤ 1 := by
      have hlim : Tendsto (fun m ↦ ρ₀ m * M) atTop (𝓝 0) := by simpa using hρ₀_lim.mul_const M
      exact (hlim.eventually (gt_mem_nhds one_pos)).mono fun _ h ↦ h.le
    filter_upwards [hρM, hR_s_atTop.eventually (eventually_ge_atTop (4 * M * L))] with
      m hρm hRm ζ hζ
    have hζM : ‖ζ‖ < M := mem_ball_zero_iff.mp hζ
    have hw_norm : ‖(ρ₀ m : ℂ) * ζ‖ = ρ₀ m * ‖ζ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ₀_pos m)]
    have hw_le1 : ‖(ρ₀ m : ℂ) * ζ‖ ≤ 1 := by
      rw [hw_norm]
      exact (mul_le_mul_of_nonneg_left hζM.le (hρ₀_pos m).le).trans hρm
    have hstep : ‖Complex.exp ((ρ₀ m : ℂ) * ζ) • z_star m - z_star m‖ ≤ 2 * ρ₀ m * M * L := by
      rw [show Complex.exp ((ρ₀ m : ℂ) * ζ) • z_star m - z_star m =
          (Complex.exp ((ρ₀ m : ℂ) * ζ) - 1) • z_star m by rw [sub_smul, one_smul], norm_smul]
      have h1 : ‖Complex.exp ((ρ₀ m : ℂ) * ζ) - 1‖ ≤ 2 * (ρ₀ m * M) :=
        (norm_exp_sub_one_le_two_mul hw_le1).trans <| by
          rw [hw_norm]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hζM.le (hρ₀_pos m).le) zero_le_two
      have h2 := mul_le_mul h1 (hz_star_le_L m) (norm_nonneg _)
        (mul_nonneg zero_le_two (mul_nonneg (hρ₀_pos m).le hM.le))
      linarith
    have hhalf : 2 * ρ₀ m * M * L ≤ (R - ‖z_star m - c‖) / 2 := by
      rw [hR_s_eq m]; nlinarith [hρ₀_pos m]
    have htri : ‖Complex.exp ((ρ₀ m : ℂ) * ζ) • z_star m - c‖ ≤
        ‖z_star m - c‖ + (R - ‖z_star m - c‖) / 2 := by
      calc ‖Complex.exp ((ρ₀ m : ℂ) * ζ) • z_star m - c‖
          = ‖(Complex.exp ((ρ₀ m : ℂ) * ζ) • z_star m - z_star m) + (z_star m - c)‖ := by
              congr 1; abel
        _ ≤ ‖Complex.exp ((ρ₀ m : ℂ) * ζ) • z_star m - z_star m‖ + ‖z_star m - c‖ :=
              norm_add_le _ _
        _ ≤ ‖z_star m - c‖ + (R - ‖z_star m - c‖) / 2 := by linarith
    have hpos_diff : 0 < R - ‖z_star m - c‖ := sub_pos.mpr (hz_star_lt m)
    exact ⟨mem_ball.mpr (by rw [dist_eq_norm]; linarith), by linarith⟩
  have h_raw_diff : ∀ M > 0, ∀ᶠ m in atTop, DifferentiableOn ℂ (h_raw m) (Metric.ball 0 M) := by
    intro M hM
    filter_upwards [h_raw_maps M hM] with m hm ζ hζ
    have hyR := ball_subset_closedBall (hm ζ hζ).1
    have hfat := (hF (ψ₀ m) _ (hR_cb hyR)).differentiableAt (hU.mem_nhds (hR_cb hyR))
    have hexp : DifferentiableAt ℂ (fun η : ℂ ↦ Complex.exp ((ρ₀ m : ℂ) * η) • z_star m) ζ :=
      (Complex.differentiableAt_exp.comp ζ (differentiableAt_id.const_mul (ρ₀ m : ℂ))).smul_const
        (z_star m)
    exact ((hfat.comp ζ hexp).div_const ((ρ₀ m : ℂ) ^ (k : ℂ))).differentiableWithinAt
  have h_raw_sph : ∀ {m : ℕ} {ζ : ℂ},
      Complex.exp ((ρ₀ m : ℂ) * ζ) • z_star m ∈ Metric.ball c R →
        Complex.sphericalDeriv (h_raw m) ζ =
          ‖totalDeriv (F (ψ₀ m)) (Complex.exp ((ρ₀ m : ℂ) * ζ) • z_star m)‖ /
            pangFun k ‖F (ψ₀ m) (Complex.exp ((ρ₀ m : ℂ) * ζ) • z_star m)‖ (G_star m) := by
    intro m ζ hζ
    let y := Complex.exp ((ρ₀ m : ℂ) * ζ) • z_star m
    have hfat := (hF (ψ₀ m) y (hR_cb (ball_subset_closedBall hζ))).differentiableAt
      (hU.mem_nhds (hR_cb (ball_subset_closedBall hζ)))
    have hderiv_raw : deriv (h_raw m) ζ =
        ((ρ₀ m : ℂ) ^ (k : ℂ))⁻¹ * (ρ₀ m : ℂ) * totalDeriv (F (ψ₀ m)) y := by
      have hfn : h_raw m = fun η : ℂ ↦
          ((ρ₀ m : ℂ) ^ (k : ℂ))⁻¹ * F (ψ₀ m) (Complex.exp ((ρ₀ m : ℂ) * η) • z_star m) := by
        funext η; simp [h_raw, div_eq_inv_mul]
      rw [hfn, deriv_const_mul_field, deriv_comp_exp_smul hfat, mul_assoc]
    have hfac : ‖((ρ₀ m : ℂ) ^ (k : ℂ))⁻¹ * (ρ₀ m : ℂ)‖ = ρ₀ m ^ (1 - k) := by
      rw [norm_mul, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos (hρ₀_pos m), Complex.ofReal_re,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ₀_pos m),
        Real.rpow_sub (hρ₀_pos m) 1 k, Real.rpow_one, inv_mul_eq_div]
    have hval : ‖h_raw m ζ‖ = ρ₀ m ^ (-k) * ‖F (ψ₀ m) y‖ := by
      change ‖F (ψ₀ m) y / ((ρ₀ m : ℂ) ^ (k : ℂ))‖ = _
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (hρ₀_pos m), Complex.ofReal_re,
        div_eq_mul_inv, ← Real.rpow_neg (hρ₀_pos m).le k, mul_comm]
    rw [Complex.sphericalDeriv_complex_eq, hderiv_raw, norm_mul, hfac, hval]
    have heq := pangScale_sphericalDeriv_eq (p := k) (A := ‖totalDeriv (F (ψ₀ m)) y‖)
      (B := ‖F (ψ₀ m) y‖) (hρ₀_pos m)
    rwa [show (ρ₀ m)⁻¹ = G_star m from inv_inv (G_star m)] at heq
  have h_raw_sph0 : ∀ m, Complex.sphericalDeriv (h_raw m) 0 = 1 := fun m ↦ by
    rw [h_raw_sph (by simpa [mem_ball, dist_eq_norm] using hz_star_lt m)]
    simp only [mul_zero, Complex.exp_zero, one_smul]
    rw [pangScale_eq hk₁ hk₂ (norm_nonneg _) _]
    exact div_self ((pangScale_pos_iff hk₁ hk₂ (norm_nonneg _) _).mp (hG_star_pos m)).ne'
  have h_raw_ball : ∀ M > 0, ∃ B : ℝ, ∀ᶠ m in atTop,
      DifferentiableOn ℂ (h_raw m) (Metric.ball 0 M) ∧
        ∀ ζ ∈ Metric.ball 0 M, Complex.sphericalDeriv (h_raw m) ζ ≤ B := fun M hM ↦ by
    refine ⟨max ((2 : ℝ) ^ (1 - k)) ((2 : ℝ) ^ (1 + k)), ?_⟩
    filter_upwards [h_raw_diff M hM, h_raw_maps M hM] with m hm_diff hm_map
    refine ⟨hm_diff, fun ζ hζ ↦ ?_⟩
    obtain ⟨hyR, hdist⟩ := hm_map ζ hζ
    rw [h_raw_sph hyR]
    let y := Complex.exp ((ρ₀ m : ℂ) * ζ) • z_star m
    have hy_pos : 0 < R - ‖y - c‖ := sub_pos.mpr (by simpa [dist_eq_norm] using mem_ball.mp hyR)
    have hmax_le : (R - ‖y - c‖) * pangScale hk₁ hk₂ ‖totalDeriv (F (ψ₀ m)) y‖ ‖F (ψ₀ m) y‖ ≤
        (R - ‖z_star m - c‖) * G_star m := hz_max (ψ₀ m) (ball_subset_closedBall hyR)
    have hsc_le : pangScale hk₁ hk₂ ‖totalDeriv (F (ψ₀ m)) y‖ ‖F (ψ₀ m) y‖ ≤ 2 * G_star m := by
      nlinarith [mul_le_mul_of_nonneg_right hdist (hG_star_pos m).le]
    exact pangScale_sphericalDeriv_le hk₁ hk₂ ‖totalDeriv (F (ψ₀ m)) y‖ ‖F (ψ₀ m) y‖ 2 (G_star m)
      (norm_nonneg _) (by norm_num) (hG_star_pos m) hsc_le
  obtain ⟨τ, hτ, hmarty⟩ := Complex.exists_subseq_marty_entire_of_eventually h_raw_ball
  rcases hmarty with ⟨G, hG_diff, hconv⟩ | hdiv
  · have hG_sph0 : Complex.sphericalDeriv G 0 = 1 := tendsto_nhds_unique
      (Complex.tendsto_sphericalDeriv_of_tendstoLocallyUniformlyOn isOpen_ball
        (hτ.tendsto_atTop.eventually (h_raw_diff 1 one_pos)) (hconv.mono (subset_univ _))
        (mem_ball_self one_pos)) (tendsto_const_nhds.congr fun m ↦ (h_raw_sph0 (τ m)).symm)
    have hG_nc : ¬ (∃ a : ℂ, ∀ ζ : ℂ, G ζ = a) := by
      rintro ⟨a, ha⟩
      have h0 : Complex.sphericalDeriv G 0 = 0 :=
        (Complex.sphericalDeriv_eq_zero_iff G 0).mpr (by rw [funext ha]; simp)
      linarith
    have hmaps_all : ∀ M : ℝ, ∀ᶠ m in atTop, ∀ ζ ∈ Metric.ball (0 : ℂ) M,
        Complex.exp ((ρ₀ (τ m) : ℂ) * ζ) • z_star (τ m) ∈ Metric.ball c R := fun M ↦ by
      filter_upwards [hτ.tendsto_atTop.eventually
        (h_raw_maps (max M 1) (lt_of_lt_of_le one_pos (le_max_right M 1)))] with m hm ζ hζ
      exact (hm ζ (ball_subset_ball (le_max_left M 1) hζ)).1
    exact ⟨c, R, fun m ↦ ψ₀ (τ m), fun m ↦ z_star (τ m), fun m ↦ ρ₀ (τ m), G,
      hR_pos, hR_cb, hψ₀.comp hτ,
      fun m ↦ ⟨hz_star_pos (τ m), mem_ball.mpr (by simpa [dist_eq_norm] using hz_star_lt (τ m))⟩,
      fun m ↦ hρ₀_pos (τ m), hρ₀_lim.comp hτ.tendsto_atTop, hG_diff, hG_nc, hmaps_all, hconv⟩
  · exact (not_diverge_univ_of_sphericalDeriv_origin_one
      (hτ.tendsto_atTop.eventually (h_raw_diff 1 one_pos)) (fun m ↦ h_raw_sph0 (τ m)) hdiv).elim

end StarConvexExtension

end Papers.arxiv_2606_24209
