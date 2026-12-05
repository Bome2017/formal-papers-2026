module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hennessy, Nikola Popović, Zak
   Sattar, "A minimal model for rate-induced tipping to extinction", arXiv:2610.12319 (v1),
   https://arxiv.org/abs/2610.12319. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarSaddleManifold
public import Mathlib.Analysis.ODE.Basic
public import Papers.arxiv_2610_12319.FoldedSaddleSpectral

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Tactic

/-!
# Singular Canard / Folded-Saddle Separatrix `W^s(FS_{\phi,r})`

Constructs the stable manifold `W^s(FS_{\phi,r}) = \Gamma_0` of the folded saddle `FS_{\phi,r}`
for the desingularized vector field `\eqref{eq-10}` via
`ODE.exists_planarC1Field_separatrix_isIntegralCurve`, proves germ uniqueness via
`ODE.exists_unique_isPlanarC1SingularSol_of_planarSaddle`, continues the separatrix graph
`\phi = \mathrm{sepPhi}(a, r, u)` across `S_{0,\phi}^{1,a}` past `u = 1` via
`ODE.exists_maximalSolutionOn_open` and barrier comparison, and defines its crossing value
`\phi_{\mathrm{cross}}(a, r)` at `u = 1`.

Finite-time crossing along `\Gamma_0` onto `S_{0,\phi}^{1,r}` is formalized in
`CanardCrossing.lean`, and monotonicity, continuity, and quadratic asymptotics of
`\phi_{\mathrm{cross}}` in `SeparatrixAsymptotics.lean`.

## Main declarations

- `Papers.arxiv_2610_12319.sepRateBound`: explicit rate bound `(1 - a)^2 / 32`.
- `Papers.arxiv_2610_12319.sepDen`, `sepRHS`, `sepDomain`: scalar separatrix ODE right-hand
  side `d\phi/du` and its open invariant-strip domain in `(u, \phi)` space.
- `Papers.arxiv_2610_12319.IsSeparatrixGraph`, `sepPhi`, `phiCross`: global `C^1` stable
  manifold graph `\phi = \mathrm{sepPhi}(a, r, u)` and its `u = 1` crossing height
  `\phi_{\mathrm{cross}}(a, r)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.12319v1`), Sections 4–5
and Appendix A.6 (`\Gamma_0 = W^{\rm s}(FS_{\phi,r})`).

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2610_12319

/-! ### 1. Separatrix ODE Domain, Sign Bounds, and Eigenvector Slope -/

section DomainAndSlope

/-- Small-rate bound `(1 - a)^2 / 32` ensuring both folded-saddle admissibility and that the
stable eigenvector slope `-1/2 < v_{-,2}(a, r) < 0` exceeds the fold-curve slope at
`FS_{\phi,r}`. -/
noncomputable def sepRateBound (a : ℝ) : ℝ := (1 - a) ^ 2 / 32

theorem sepRateBound_def (a : ℝ) : sepRateBound a = (1 - a) ^ 2 / 32 := (rfl)

theorem sepRateBound_pos {a : ℝ} (ha1 : a < 1) : 0 < sepRateBound a := by
  rw [sepRateBound_def]
  positivity

theorem sepRateBound_le_fsRateBound {a : ℝ} : sepRateBound a ≤ fsRateBound a := by
  rw [sepRateBound_def, fsRateBound_def]
  have h0 : 0 ≤ (1 - a) ^ 2 := sq_nonneg _
  linarith

/-- Denominator `(u - a)((1 - \phi u)(u - 1) + r u)` of the separatrix slope `d\phi/du`. -/
def sepDen (a r u φ : ℝ) : ℝ := (u - a) * ((1 - φ * u) * (u - 1) + r * u)

theorem sepDen_def (a r u φ : ℝ) :
    sepDen a r u φ = (u - a) * ((1 - φ * u) * (u - 1) + r * u) := (rfl)

/-- Separatrix slope ODE right-hand side
`d\phi/du = r (1 + a \phi - 2 \phi u) / ((u - a)((1 - \phi u)(u - 1) + r u))`. -/
noncomputable def sepRHS (a r u φ : ℝ) : ℝ :=
  r * (1 + a * φ - 2 * φ * u) / sepDen a r u φ

theorem sepRHS_def (a r u φ : ℝ) :
    sepRHS a r u φ = r * (1 + a * φ - 2 * φ * u) / sepDen a r u φ := (rfl)

/-- Open trapping strip in the `(u, \phi)` plane strictly between the fold curve
`\phi = (2 u - a)^{-1}` and `\phi = 1`, for `u \in (u^*(a, r), 1 + r / 2)`. -/
def sepDomain (a r : ℝ) : Set (ℝ × ℝ) :=
  {z | fsUPlus a r < z.1 ∧ z.1 < 1 + r / 2 ∧ 1 < z.2 * (2 * z.1 - a) ∧ z.2 < 1}

theorem sepDomain_def (a r : ℝ) :
    sepDomain a r =
      {z | fsUPlus a r < z.1 ∧ z.1 < 1 + r / 2 ∧ 1 < z.2 * (2 * z.1 - a) ∧ z.2 < 1} := (rfl)

@[simp, grind =]
theorem mem_sepDomain_iff {a r : ℝ} {z : ℝ × ℝ} :
    z ∈ sepDomain a r ↔
      fsUPlus a r < z.1 ∧ z.1 < 1 + r / 2 ∧ 1 < z.2 * (2 * z.1 - a) ∧ z.2 < 1 :=
  Iff.rfl

theorem isOpen_sepDomain (a r : ℝ) : IsOpen (sepDomain a r) := by
  rw [sepDomain_def]
  have h1 : IsOpen {z : ℝ × ℝ | fsUPlus a r < z.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {z : ℝ × ℝ | z.1 < 1 + r / 2} := isOpen_lt continuous_fst continuous_const
  have h3 : IsOpen {z : ℝ × ℝ | 1 < z.2 * (2 * z.1 - a)} :=
    isOpen_lt continuous_const
      (continuous_snd.mul ((continuous_const.mul continuous_fst).sub continuous_const))
  have h4 : IsOpen {z : ℝ × ℝ | z.2 < 1} := isOpen_lt continuous_snd continuous_const
  simpa only [Set.ofPred_and] using h1.inter (h2.inter (h3.inter h4))

private lemma fsQuad_poly_pos_of_gt {a r u : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ fsRateBound a) (hu : fsUPlus a r < u) :
    0 < (1 + 2 * r) * u ^ 2 - (1 + a * (1 + r)) * u + a := by
  have hdisc := fsDisc_lower_bound ha0 ha1 hr0.le hr
  have hdisc_nonneg : 0 ≤ fsDisc a r := (lt_trans (by positivity) hdisc).le
  have hsum : fsUMinus a r + fsUPlus a r = (1 + a * (1 + r)) / (1 + 2 * r) := by
    rw [fsUMinus_def, fsUPlus_def]
    field_simp [show (1 + 2 * r) ≠ 0 by positivity]
    ring
  have hprod : fsUMinus a r * fsUPlus a r = a / (1 + 2 * r) := by
    rw [fsUMinus_def, fsUPlus_def]
    have hsq : √(fsDisc a r) ^ 2 = fsDisc a r := Real.sq_sqrt hdisc_nonneg
    have hexp : (1 + a * (1 + r) - √(fsDisc a r)) * (1 + a * (1 + r) + √(fsDisc a r)) =
        (1 + a * (1 + r)) ^ 2 - √(fsDisc a r) ^ 2 := by ring
    rw [div_mul_div_comm, hexp, hsq, fsDisc_def]
    field_simp [show (1 + 2 * r) ≠ 0 by positivity]
    ring
  have hfac : (1 + 2 * r) * u ^ 2 - (1 + a * (1 + r)) * u + a =
      (1 + 2 * r) * (u - fsUMinus a r) * (u - fsUPlus a r) := by
    calc (1 + 2 * r) * u ^ 2 - (1 + a * (1 + r)) * u + a
        = (1 + 2 * r) * (u ^ 2 - ((1 + a * (1 + r)) / (1 + 2 * r)) * u + a / (1 + 2 * r)) := by
          field_simp [show (1 + 2 * r) ≠ 0 by positivity]
      _ = (1 + 2 * r) * (u ^ 2 - (fsUMinus a r + fsUPlus a r) * u +
            fsUMinus a r * fsUPlus a r) := by rw [hsum, hprod]
      _ = (1 + 2 * r) * (u - fsUMinus a r) * (u - fsUPlus a r) := by ring
  rw [hfac]
  have humin := (fsUMinus_inadmissible ha0 ha1 hr0 hr).2.1
  have huplus := (fsUPlus_bounds ha0 ha1 hr0 hr).1
  exact mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)

theorem sepDomain_mem_properties {a r u φ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ sepRateBound a) (hz : (u, φ) ∈ sepDomain a r) :
    0 < 2 * u - a ∧
    (2 * u - a)⁻¹ < φ ∧
    0 < φ ∧
    0 < u - a ∧
    foldU a φ < u ∧
    0 < sepDen a r u φ ∧
    sepRHS a r u φ < 0 := by
  rw [mem_sepDomain_iff] at hz
  obtain ⟨hu_gt, hu_lt, hfold_gt, hφ_lt⟩ := hz
  have hr_fs : r ≤ fsRateBound a := hr.trans sepRateBound_le_fsRateBound
  have hbd := fsUPlus_bounds ha0 ha1 hr0 hr_fs
  have h2u_pos : 0 < 2 * u - a := by linarith [hbd.1]
  have hinv_lt : (2 * u - a)⁻¹ < φ := by
    rw [inv_lt_iff_one_lt_mul₀ h2u_pos]
    simpa [mul_comm] using hfold_gt
  have hφ_pos : 0 < φ := lt_trans (inv_pos.mpr h2u_pos) hinv_lt
  have hua : 0 < u - a := by linarith [hbd.2.2.1]
  have hfold_lt : foldU a φ < u := by
    rw [foldU_def, div_lt_iff₀ (by positivity)]
    linarith
  have hfold_gap : 1 + a * φ - 2 * φ * u < 0 := by linarith
  have hG1 : 0 < (1 - φ * u) * (u - 1) + r * u := by
    rcases le_or_gt u 1 with hu1 | hu1
    · have hmono : (1 - (2 * u - a)⁻¹ * u) * (u - 1) + r * u ≤
          (1 - φ * u) * (u - 1) + r * u := by
        have h1 : (2 * u - a)⁻¹ * u ≤ φ * u := by
          gcongr; linarith [hbd.2.2.1]
        nlinarith [hu1]
      have hfold_eq : (2 * u - a) * ((1 - (2 * u - a)⁻¹ * u) * (u - 1) + r * u) =
          (1 + 2 * r) * u ^ 2 - (1 + a * (1 + r)) * u + a := by
        have hmul : (2 * u - a) * (2 * u - a)⁻¹ = 1 := mul_inv_cancel₀ h2u_pos.ne'
        calc (2 * u - a) * ((1 - (2 * u - a)⁻¹ * u) * (u - 1) + r * u)
            = (2 * u - a) * (u - 1 + r * u) -
                ((2 * u - a) * (2 * u - a)⁻¹) * u * (u - 1) := by ring
          _ = (2 * u - a) * (u - 1 + r * u) - 1 * u * (u - 1) := by rw [hmul]
          _ = (1 + 2 * r) * u ^ 2 - (1 + a * (1 + r)) * u + a := by ring
      have hpoly := fsQuad_poly_pos_of_gt ha0 ha1 hr0 hr_fs hu_gt
      have hval : 0 < (1 - (2 * u - a)⁻¹ * u) * (u - 1) + r * u := by
        nlinarith [hfold_eq, h2u_pos, hpoly]
      exact hval.trans_le hmono
    · have hr_small : r < 1 := by
        rw [sepRateBound_def] at hr
        nlinarith [sq_nonneg (1 - a)]
      have h1 : 1 - u < 1 - φ * u := by nlinarith
      have h2 : -(u - 1) ^ 2 < (1 - φ * u) * (u - 1) := by nlinarith
      have h3 : (u - 1) ^ 2 < (r / 2) ^ 2 := by
        have : 0 < u - 1 := by linarith
        have : u - 1 < r / 2 := by linarith
        nlinarith
      have h4 : (r / 2) ^ 2 < r * u := by nlinarith
      linarith
  have hden_pos : 0 < sepDen a r u φ := by rw [sepDen_def]; exact mul_pos hua hG1
  have hrhs_neg : sepRHS a r u φ < 0 := by
    rw [sepRHS_def]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr0 hfold_gap) hden_pos
  exact ⟨h2u_pos, hinv_lt, hφ_pos, hua, hfold_lt, hden_pos, hrhs_neg⟩

theorem sepRHS_contDiffOn {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ sepRateBound a) :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ ((1 : ℝ), sepRHS a r z.1 z.2)) (sepDomain a r) := by
  have hnum : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ r * (1 + a * z.2 - 2 * z.2 * z.1)) :=
    contDiff_const.mul
      ((contDiff_const.add (contDiff_const.mul contDiff_snd)).sub
        ((contDiff_const.mul contDiff_snd).mul contDiff_fst))
  have hden : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ sepDen a r z.1 z.2) := by
    have hfun : (fun z : ℝ × ℝ ↦ sepDen a r z.1 z.2) =
        fun z ↦ (z.1 - a) * ((1 - z.2 * z.1) * (z.1 - 1) + r * z.1) := by
      ext z; exact sepDen_def a r z.1 z.2
    rw [hfun]
    exact (contDiff_fst.sub contDiff_const).mul
      (((contDiff_const.sub (contDiff_snd.mul contDiff_fst)).mul
        (contDiff_fst.sub contDiff_const)).add (contDiff_const.mul contDiff_fst))
  have hrhs : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ sepRHS a r z.1 z.2) (sepDomain a r) := by
    have hfun : (fun z : ℝ × ℝ ↦ sepRHS a r z.1 z.2) =
        fun z ↦ r * (1 + a * z.2 - 2 * z.2 * z.1) / sepDen a r z.1 z.2 := by
      ext z; exact sepRHS_def a r z.1 z.2
    rw [hfun]
    exact hnum.contDiffOn.div hden.contDiffOn fun z hz ↦
      (sepDomain_mem_properties ha0 ha1 hr0 hr hz).2.2.2.2.2.1.ne'
  exact (contDiffOn_const (c := (1 : ℝ))).prodMk hrhs

theorem fsVecMinusSnd_gt_neg_half {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ sepRateBound a) :
    -2 * fsPhiPlus a r ^ 2 < -(1 / 2 : ℝ) ∧
    -(1 / 2 : ℝ) < fsVecMinusSnd a r ∧
    fsVecMinusSnd a r < 0 := by
  have hr_fs : r ≤ fsRateBound a := hr.trans sepRateBound_le_fsRateBound
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hbd := fsUPlus_bounds ha0 ha1 hr0 hr_fs
  have hphi_half : 1 / 2 < fsPhiPlus a r := (phiMin_mem_Ioo ha0 ha1).1.trans hbd.2.2.2.1
  have hfold_slope : -2 * fsPhiPlus a r ^ 2 < -(1 / 2 : ℝ) := by nlinarith
  have hs := fsJacobian_entry_signs ha0 ha1 hr0 hr_fs
  have hl := fsLambda_properties ha0 ha1 hr0 hr_fs
  have hden_gt : (1 - a) ^ 2 / 8 < fsJacobian a r 1 1 - fsLambdaMinus a r := by
    linarith [hl.2.1, hs.2.2.2.1, (fsJacobian_trace_neg ha0 ha1 hr0 hr_fs).1]
  have h10_lt : fsJacobian a r 1 0 < 2 * r := by
    rw [fsJacobian_def, desingJacobian_def]
    simp only [Matrix.of_apply, one_ne_zero, ↓reduceIte]
    nlinarith [hbd.2.2.2.2]
  have hden_pos : (0 : ℝ) < (1 - a) ^ 2 / 8 := by positivity
  have hquot : fsJacobian a r 1 0 / (fsJacobian a r 1 1 - fsLambdaMinus a r) <
      (2 * r) / ((1 - a) ^ 2 / 8) := by
    calc fsJacobian a r 1 0 / (fsJacobian a r 1 1 - fsLambdaMinus a r)
        < (2 * r) / (fsJacobian a r 1 1 - fsLambdaMinus a r) :=
          div_lt_div_of_pos_right h10_lt (hden_pos.trans hden_gt)
      _ ≤ (2 * r) / ((1 - a) ^ 2 / 8) :=
          div_le_div_of_nonneg_left (mul_nonneg zero_le_two hr0.le) hden_pos hden_gt.le
  have hr_bd : r ≤ (1 - a) ^ 2 / 32 := by rwa [sepRateBound_def] at hr
  have hhalf_bd : (2 * r) / ((1 - a) ^ 2 / 8) ≤ 1 / 2 := by
    rw [div_le_iff₀ hden_pos]
    linarith
  have hvec_eq : fsVecMinusSnd a r =
      -(fsJacobian a r 1 0 / (fsJacobian a r 1 1 - fsLambdaMinus a r)) := by
    rw [fsVecMinusSnd_def, ← div_neg, neg_sub]
  have hm_neg := (fsVecMinus_eigenvector ha0 ha1 hr0 hr_fs).1
  refine ⟨hfold_slope, ?_, hm_neg⟩
  rw [hvec_eq]
  linarith

end DomainAndSlope

/-! ### 2. Existence, Global Continuation, Uniqueness, and `phiCross` -/

section SeparatrixExistenceAndUniqueness

/-- `IsSeparatrixGraph a r φ` asserts that `φ` is a global `C^1` graph representation of the
folded-saddle stable manifold `W^s(FS_{\phi,r})` extending from `u = u^*(a, r)` across
`S_{0,\phi}^{1,a}` to `u = 1 + r / 4` inside `sepDomain a r`. -/
def IsSeparatrixGraph (a r : ℝ) (φ : ℝ → ℝ) : Prop :=
  ODE.IsPlanarC1SingularSol (fun z ↦ (desingVecField a r z).2)
      (fun z ↦ (desingVecField a r z).1) (fsUPlus a r) (fsPhiPlus a r) (fsVecMinusSnd a r) φ ∧
    ContinuousOn φ (Icc (fsUPlus a r) (1 + r / 4)) ∧
    ∀ u ∈ Ioc (fsUPlus a r) (1 + r / 4),
      (u, φ u) ∈ sepDomain a r ∧ HasDerivAt φ (sepRHS a r u (φ u)) u

theorem IsSeparatrixGraph_def (a r : ℝ) (φ : ℝ → ℝ) :
    IsSeparatrixGraph a r φ =
      (ODE.IsPlanarC1SingularSol (fun z ↦ (desingVecField a r z).2)
          (fun z ↦ (desingVecField a r z).1) (fsUPlus a r) (fsPhiPlus a r) (fsVecMinusSnd a r) φ ∧
        ContinuousOn φ (Icc (fsUPlus a r) (1 + r / 4)) ∧
        ∀ u ∈ Ioc (fsUPlus a r) (1 + r / 4),
          (u, φ u) ∈ sepDomain a r ∧ HasDerivAt φ (sepRHS a r u (φ u)) u) :=
  (rfl)

@[simp, grind =]
theorem isSeparatrixGraph_iff {a r : ℝ} {φ : ℝ → ℝ} :
    IsSeparatrixGraph a r φ ↔
      ODE.IsPlanarC1SingularSol (fun z ↦ (desingVecField a r z).2)
          (fun z ↦ (desingVecField a r z).1) (fsUPlus a r) (fsPhiPlus a r) (fsVecMinusSnd a r) φ ∧
        ContinuousOn φ (Icc (fsUPlus a r) (1 + r / 4)) ∧
        ∀ u ∈ Ioc (fsUPlus a r) (1 + r / 4),
          (u, φ u) ∈ sepDomain a r ∧ HasDerivAt φ (sepRHS a r u (φ u)) u :=
  Iff.rfl

private lemma desing_saddle_data {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ sepRateBound a) :
    let J := fsJacobian a r
    let m := fsVecMinusSnd a r
    ContDiffAt ℝ 2 (fun z ↦ (desingVecField a r z).2) (fsPoint a r) ∧
    ContDiffAt ℝ 2 (fun z ↦ (desingVecField a r z).1) (fsPoint a r) ∧
    (desingVecField a r (fsPoint a r)).2 = 0 ∧
    (desingVecField a r (fsPoint a r)).1 = 0 ∧
    HasFDerivAt (fun z ↦ (desingVecField a r z).1)
      (J 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + J 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (fsPoint a r) ∧
    HasFDerivAt (fun z ↦ (desingVecField a r z).2)
      (J 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + J 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (fsPoint a r) ∧
    J 0 1 * m ^ 2 + (J 0 0 - J 1 1) * m - J 1 0 = 0 ∧
    J 0 0 + J 0 1 * m ≠ 0 ∧
    (J 1 1 - J 0 1 * m) / (J 0 0 + J 0 1 * m) < 0 := by
  have hr_fs : r ≤ fsRateBound a := hr.trans sepRateBound_le_fsRateBound
  have hdisc : 0 ≤ fsDisc a r :=
    (lt_trans (by positivity) (fsDisc_lower_bound ha0 ha1 hr0.le hr_fs)).le
  have hbd := fsUPlus_bounds ha0 ha1 hr0 hr_fs
  have h0 : desingVecField a r (fsPoint a r) = 0 := fsPoint_zero hr0.le hdisc (by linarith [hbd.1])
  have hcd := desingVecField_contDiff a r
  have hcd2 : ContDiffAt ℝ 2 (fun z ↦ (desingVecField a r z).2) (fsPoint a r) :=
    (contDiff_snd.comp hcd).contDiffAt
  have hcd1 : ContDiffAt ℝ 2 (fun z ↦ (desingVecField a r z).1) (fsPoint a r) :=
    (contDiff_fst.comp hcd).contDiffAt
  have hf := desingVecField_hasFDerivAt a r (fsUPlus a r) (fsPhiPlus a r)
  have hf1 : HasFDerivAt (fun z ↦ (desingVecField a r z).1)
      (fsJacobian a r 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        fsJacobian a r 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) (fsPoint a r) := by
    have hcomp := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)
      (p := desingVecField a r (fsPoint a r))).comp (fsPoint a r) hf
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp [ODE.prodMatrixCLM_apply, fsJacobian_def]
  have hf2 : HasFDerivAt (fun z ↦ (desingVecField a r z).2)
      (fsJacobian a r 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        fsJacobian a r 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) (fsPoint a r) := by
    have hcomp := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
      (p := desingVecField a r (fsPoint a r))).comp (fsPoint a r) hf
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp [ODE.prodMatrixCLM_apply, fsJacobian_def]
  have heig := fsVecMinus_eigenvector ha0 ha1 hr0 hr_fs
  have hl := fsLambda_properties ha0 ha1 hr0 hr_fs
  have h0_2 : (desingVecField a r (fsPoint a r)).2 = 0 := congrArg Prod.snd h0
  have h0_1 : (desingVecField a r (fsPoint a r)).1 = 0 := congrArg Prod.fst h0
  have hlam_ne : fsJacobian a r 0 0 + fsJacobian a r 0 1 * fsVecMinusSnd a r ≠ 0 := by
    rw [heig.2.2.1]; exact hl.2.2.1.ne
  exact ⟨hcd2, hcd1, h0_2, h0_1, hf1, hf2, heig.2.1, hlam_ne,
    by rw [heig.2.2.2.1]; exact heig.2.2.2.2.1⟩

private lemma sepDen_uniform_lower_bound {a r u₁ u φ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr0 : 0 < r) (hr : r ≤ sepRateBound a) (hu1 : fsUPlus a r < u₁) (hu_lo : u₁ ≤ u)
    (hu_hi : u < 1 + r / 2) (hinv : (2 * u - a)⁻¹ < φ) (hφ1 : φ < 1) :
    (u₁ - a) * min ((1 + 2 * r) * (u₁ - fsUMinus a r) * (u₁ - fsUPlus a r) / 2) (r / 2) ≤
      sepDen a r u φ := by
  have hr_fs : r ≤ fsRateBound a := hr.trans sepRateBound_le_fsRateBound
  have hbd := fsUPlus_bounds ha0 ha1 hr0 hr_fs
  have humin := fsUMinus_inadmissible ha0 ha1 hr0 hr_fs
  have hua : 0 < u₁ - a := by linarith [hbd.2.2.1]
  have hua_le : u₁ - a ≤ u - a := by linarith
  have h2u_pos : 0 < 2 * u - a := by linarith [hbd.1]
  have hG1 : min ((1 + 2 * r) * (u₁ - fsUMinus a r) * (u₁ - fsUPlus a r) / 2) (r / 2) ≤
      (1 - φ * u) * (u - 1) + r * u := by
    rcases le_or_gt u 1 with hu1_le | hu1_gt
    · refine (min_le_left _ _).trans ?_
      have hmono : (1 - (2 * u - a)⁻¹ * u) * (u - 1) + r * u ≤
          (1 - φ * u) * (u - 1) + r * u := by
        have hpu : (2 * u - a)⁻¹ * u ≤ φ * u := by gcongr; linarith [hbd.2.2.1]
        nlinarith [hu1_le]
      have hfold_eq : (2 * u - a) * ((1 - (2 * u - a)⁻¹ * u) * (u - 1) + r * u) =
          (1 + 2 * r) * u ^ 2 - (1 + a * (1 + r)) * u + a := by
        have hmul : (2 * u - a) * (2 * u - a)⁻¹ = 1 := mul_inv_cancel₀ h2u_pos.ne'
        calc (2 * u - a) * ((1 - (2 * u - a)⁻¹ * u) * (u - 1) + r * u)
            = (2 * u - a) * (u - 1 + r * u) -
                ((2 * u - a) * (2 * u - a)⁻¹) * u * (u - 1) := by ring
          _ = (2 * u - a) * (u - 1 + r * u) - 1 * u * (u - 1) := by rw [hmul]
          _ = (1 + 2 * r) * u ^ 2 - (1 + a * (1 + r)) * u + a := by ring
      have hdisc : 0 ≤ fsDisc a r :=
        (lt_trans (by positivity) (fsDisc_lower_bound ha0 ha1 hr0.le hr_fs)).le
      have hsum : fsUMinus a r + fsUPlus a r = (1 + a * (1 + r)) / (1 + 2 * r) := by
        rw [fsUMinus_def, fsUPlus_def]
        field_simp [show (1 + 2 * r) ≠ 0 by positivity]
        ring
      have hprod : fsUMinus a r * fsUPlus a r = a / (1 + 2 * r) := by
        rw [fsUMinus_def, fsUPlus_def]
        have hsq : √(fsDisc a r) ^ 2 = fsDisc a r := Real.sq_sqrt hdisc
        have hexp : (1 + a * (1 + r) - √(fsDisc a r)) * (1 + a * (1 + r) + √(fsDisc a r)) =
            (1 + a * (1 + r)) ^ 2 - √(fsDisc a r) ^ 2 := by ring
        rw [div_mul_div_comm, hexp, hsq, fsDisc_def]
        field_simp [show (1 + 2 * r) ≠ 0 by positivity]
        ring
      have hfac : (1 + 2 * r) * u ^ 2 - (1 + a * (1 + r)) * u + a =
          (1 + 2 * r) * (u - fsUMinus a r) * (u - fsUPlus a r) := by
        calc (1 + 2 * r) * u ^ 2 - (1 + a * (1 + r)) * u + a
            = (1 + 2 * r) * (u ^ 2 - ((1 + a * (1 + r)) / (1 + 2 * r)) * u +
                a / (1 + 2 * r)) := by
              field_simp [show (1 + 2 * r) ≠ 0 by positivity]
          _ = (1 + 2 * r) * (u ^ 2 - (fsUMinus a r + fsUPlus a r) * u +
                fsUMinus a r * fsUPlus a r) := by rw [hsum, hprod]
          _ = (1 + 2 * r) * (u - fsUMinus a r) * (u - fsUPlus a r) := by ring
      have humin_lt : fsUMinus a r < u₁ := humin.2.1.trans (hbd.1.trans hu1)
      have hfac_ge : (1 + 2 * r) * (u₁ - fsUMinus a r) * (u₁ - fsUPlus a r) ≤
          (1 + 2 * r) * (u - fsUMinus a r) * (u - fsUPlus a r) := by
        have h1 : 0 < u₁ - fsUMinus a r := by linarith
        have h2 : 0 < u₁ - fsUPlus a r := by linarith
        have h1' : u₁ - fsUMinus a r ≤ u - fsUMinus a r := by linarith
        have h2' : u₁ - fsUPlus a r ≤ u - fsUPlus a r := by linarith
        have h12 : (1 + 2 * r) * (u₁ - fsUMinus a r) ≤ (1 + 2 * r) * (u - fsUMinus a r) :=
          mul_le_mul_of_nonneg_left h1' (by positivity)
        exact mul_le_mul h12 h2' h2.le (mul_nonneg (by positivity) (by linarith))
      have h2u_lt2 : 2 * u - a < 2 := by linarith
      have hdiv : (1 + 2 * r) * (u₁ - fsUMinus a r) * (u₁ - fsUPlus a r) / 2 ≤
          ((1 + 2 * r) * u ^ 2 - (1 + a * (1 + r)) * u + a) / (2 * u - a) := by
        rw [hfac]
        have hnum_nn : 0 ≤ (1 + 2 * r) * (u₁ - fsUMinus a r) * (u₁ - fsUPlus a r) := by
          have h1 : 0 ≤ u₁ - fsUMinus a r := by linarith
          have h2 : 0 ≤ u₁ - fsUPlus a r := by linarith
          exact mul_nonneg (mul_nonneg (by positivity) h1) h2
        exact div_le_div₀ (hnum_nn.trans hfac_ge) hfac_ge h2u_pos h2u_lt2.le
      have hrew : (1 - (2 * u - a)⁻¹ * u) * (u - 1) + r * u =
          ((1 + 2 * r) * u ^ 2 - (1 + a * (1 + r)) * u + a) / (2 * u - a) := by
        rw [← hfold_eq, mul_div_cancel_left₀ _ h2u_pos.ne']
      linarith
    · refine (min_le_right _ _).trans ?_
      have hr_lt : r < 1 := by
        rw [sepRateBound_def] at hr
        nlinarith [sq_nonneg (1 - a)]
      have h1 : 1 - u < 1 - φ * u := by nlinarith
      have h2 : -(u - 1) ^ 2 < (1 - φ * u) * (u - 1) := by nlinarith
      have h3 : (u - 1) ^ 2 < (r / 2) ^ 2 := by
        have : 0 < u - 1 := by linarith
        have : u - 1 < r / 2 := by linarith
        nlinarith
      have h4 : r / 2 + (r / 2) ^ 2 ≤ r * u := by nlinarith
      linarith
  have hmin_nn :
      0 ≤ min ((1 + 2 * r) * (u₁ - fsUMinus a r) * (u₁ - fsUPlus a r) / 2) (r / 2) := by
    have humin_lt : fsUMinus a r < u₁ := humin.2.1.trans (hbd.1.trans hu1)
    exact le_min (div_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith))
      (by linarith)) zero_le_two) (half_pos hr0).le
  rw [sepDen_def]
  exact mul_le_mul hua_le hG1 hmin_nn (by linarith)

private lemma sepDen_uniform_lower_bound_pos {a r u₁ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr0 : 0 < r) (hr : r ≤ sepRateBound a) (hu1 : fsUPlus a r < u₁) :
    0 < (u₁ - a) * min ((1 + 2 * r) * (u₁ - fsUMinus a r) * (u₁ - fsUPlus a r) / 2) (r / 2) := by
  have hr_fs : r ≤ fsRateBound a := hr.trans sepRateBound_le_fsRateBound
  have hbd := fsUPlus_bounds ha0 ha1 hr0 hr_fs
  have humin := fsUMinus_inadmissible ha0 ha1 hr0 hr_fs
  have humin_lt : fsUMinus a r < u₁ := humin.2.1.trans (hbd.1.trans hu1)
  exact mul_pos (by linarith [hbd.2.2.1])
    (lt_min (div_pos (mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)) zero_lt_two)
      (half_pos hr0))

theorem exists_separatrixGraph {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ sepRateBound a) :
    ∃ φ : ℝ → ℝ, IsSeparatrixGraph a r φ := by
  obtain ⟨hF_cd, hG_cd, hF0, hG0, hdG, hdF, hm, hlam, hsaddle⟩ :=
    desing_saddle_data ha0 ha1 hr0 hr
  have hdV : HasFDerivAt (desingVecField a r)
      (((fsJacobian a r 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          fsJacobian a r 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
        (fsJacobian a r 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          fsJacobian a r 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)) (fsPoint a r) := by
    convert hdG.prodMk hdF
  have hV_cd : ContDiffAt ℝ 1 (desingVecField a r) (fsPoint a r) :=
    ((desingVecField_contDiff a r).of_le (by norm_num)).contDiffAt
  obtain ⟨y, hy_cd, hy0, hy_deriv, hy_sol, -⟩ :=
    ODE.exists_planarC1Field_separatrix_isIntegralCurve hV_cd (Prod.ext hG0 hF0) hdV hm hlam hsaddle
  have hy_cd_fst : ContDiffAt ℝ 1 y (fsUPlus a r) := hy_cd
  have hy0' : y (fsUPlus a r) = fsPhiPlus a r := hy0
  have hy_deriv' : deriv y (fsUPlus a r) = fsVecMinusSnd a r := hy_deriv
  have hr_fs : r ≤ fsRateBound a := hr.trans sepRateBound_le_fsRateBound
  have hbd := fsUPlus_bounds ha0 ha1 hr0 hr_fs
  have h2u_pos : 0 < 2 * fsUPlus a r - a := by linarith [hbd.1]
  have hg_pos : ∀ᶠ u in 𝓝[>] (fsUPlus a r), 1 < y u * (2 * u - a) := by
    let g : ℝ → ℝ := fun u ↦ y u * (2 * u - a) - 1
    have hg0 : g (fsUPlus a r) = 0 := by
      dsimp [g]
      rw [hy0', fsPhiPlus_def, inv_mul_cancel₀ h2u_pos.ne', sub_self]
    have hy_hd : HasDerivAt y (fsVecMinusSnd a r) (fsUPlus a r) :=
      (hy_cd_fst.differentiableAt one_ne_zero).hasDerivAt.congr_deriv hy_deriv'
    have hlin_hd : HasDerivAt (fun u : ℝ ↦ 2 * u - a) 2 (fsUPlus a r) := by
      simpa using ((hasDerivAt_id' (fsUPlus a r)).const_mul 2).sub_const a
    have hg_hd : HasDerivAt g (fsVecMinusSnd a r * (2 * fsUPlus a r - a) + fsPhiPlus a r * 2)
        (fsUPlus a r) := by
      simpa [g, hy0'] using (hy_hd.mul hlin_hd).sub_const 1
    have hmul_inv : fsPhiPlus a r * (2 * fsUPlus a r - a) = 1 := by
      rw [fsPhiPlus_def]; exact inv_mul_cancel₀ h2u_pos.ne'
    have hslope_id : fsVecMinusSnd a r * (2 * fsUPlus a r - a) + fsPhiPlus a r * 2 =
        (2 * fsUPlus a r - a) * (fsVecMinusSnd a r + 2 * fsPhiPlus a r ^ 2) := by
      calc fsVecMinusSnd a r * (2 * fsUPlus a r - a) + fsPhiPlus a r * 2
          = fsVecMinusSnd a r * (2 * fsUPlus a r - a) +
              2 * fsPhiPlus a r ^ 2 * (2 * fsUPlus a r - a) := by
            have : fsPhiPlus a r * (2 * fsUPlus a r - a) = 1 := hmul_inv
            linear_combination -2 * fsPhiPlus a r * this
        _ = (2 * fsUPlus a r - a) * (fsVecMinusSnd a r + 2 * fsPhiPlus a r ^ 2) := by ring
    have hg'_pos : 0 < fsVecMinusSnd a r * (2 * fsUPlus a r - a) + fsPhiPlus a r * 2 := by
      rw [hslope_id]
      have hgt := (fsVecMinusSnd_gt_neg_half ha0 ha1 hr0 hr).2.1
      have hfold := (fsVecMinusSnd_gt_neg_half ha0 ha1 hr0 hr).1
      exact mul_pos h2u_pos (by linarith)
    have htend : Tendsto (slope g (fsUPlus a r)) (𝓝[>] (fsUPlus a r))
        (𝓝 (fsVecMinusSnd a r * (2 * fsUPlus a r - a) + fsPhiPlus a r * 2)) :=
      (hasDerivAt_iff_tendsto_slope.mp hg_hd).mono_left
        (nhdsWithin_mono _ fun _ (h : _ < _) ↦ ne_of_gt h)
    filter_upwards [htend.eventually (Ioi_mem_nhds hg'_pos), self_mem_nhdsWithin] with u hslope hu
    have hu_pos : 0 < u - fsUPlus a r := sub_pos.mpr hu
    rw [slope_def_field, hg0, sub_zero, lt_div_iff₀ hu_pos, zero_mul] at hslope
    linarith [show g u = y u * (2 * u - a) - 1 from rfl]
  have hy_diff_ev : ∀ᶠ u in 𝓝 (fsUPlus a r), DifferentiableAt ℝ y u :=
    (hy_cd_fst.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt one_ne_zero
  have hy_lt1_ev : ∀ᶠ u in 𝓝 (fsUPlus a r), y u < 1 :=
    hy_cd_fst.continuousAt.tendsto.eventually
      (Iio_mem_nhds (by rw [hy0']; exact hbd.2.2.2.2))
  have hu_lt1_ev : ∀ᶠ u in 𝓝 (fsUPlus a r), u < 1 := Iio_mem_nhds hbd.2.1
  have hev_all : ∀ᶠ u in 𝓝[>] (fsUPlus a r),
      u < 1 ∧ DifferentiableAt ℝ y u ∧ y u < 1 ∧ 1 < y u * (2 * u - a) ∧
        (desingVecField a r (u, y u)).1 * deriv y u = (desingVecField a r (u, y u)).2 := by
    refine (hu_lt1_ev.filter_mono nhdsWithin_le_nhds).and ?_
    refine (hy_diff_ev.filter_mono nhdsWithin_le_nhds).and ?_
    refine (hy_lt1_ev.filter_mono nhdsWithin_le_nhds).and ?_
    exact hg_pos.and (hy_sol.filter_mono nhdsWithin_le_nhds)
  obtain ⟨u₂_raw, hu₂_raw, hIoo_raw⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev_all
  let u₂ : ℝ := (fsUPlus a r + u₂_raw) / 2
  have hu₂_gt : fsUPlus a r < u₂ := by dsimp [u₂]; linarith [mem_Ioi.mp hu₂_raw]
  let u₁ : ℝ := (fsUPlus a r + u₂) / 2
  have hu₁_gt : fsUPlus a r < u₁ := by dsimp [u₁]; linarith
  have hu₁_lt : u₁ < u₂ := by dsimp [u₁]; linarith
  have hy_good : ∀ u ∈ Ioc (fsUPlus a r) u₂,
      (u, y u) ∈ sepDomain a r ∧ HasDerivAt y (sepRHS a r u (y u)) u := by
    intro u hu
    have hu_in : u ∈ Ioo (fsUPlus a r) u₂_raw :=
      ⟨hu.1, hu.2.trans_lt (by dsimp [u₂]; linarith [mem_Ioi.mp hu₂_raw])⟩
    obtain ⟨hu1, hdiff, hy1, hfold, hsol_u⟩ := hIoo_raw hu_in
    have hmem : (u, y u) ∈ sepDomain a r := by
      rw [mem_sepDomain_iff]
      exact ⟨hu.1, hu1.trans (by linarith), hfold, hy1⟩
    have hden_pos : 0 < sepDen a r u (y u) :=
      (sepDomain_mem_properties ha0 ha1 hr0 hr hmem).2.2.2.2.2.1
    have hfst : (desingVecField a r (u, y u)).1 = -sepDen a r u (y u) := by
      simp [desingVecField_apply, sepDen_def]; ring
    have hsnd : (desingVecField a r (u, y u)).2 = -r * (1 + a * y u - 2 * y u * u) := by
      simp [desingVecField_apply]
    have hderiv_eq : deriv y u = sepRHS a r u (y u) := by
      rw [hfst, hsnd] at hsol_u
      rw [sepRHS_def, eq_div_iff hden_pos.ne']
      linarith
    exact ⟨hmem, hderiv_eq ▸ hdiff.hasDerivAt⟩
  have hu₁_mem : (u₁, y u₁) ∈ sepDomain a r := (hy_good u₁ ⟨hu₁_gt, hu₁_lt.le⟩).1
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, huniq_open, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open (isOpen_sepDomain a r)
      (sepRHS_contDiffOn ha0 ha1 hr0 hr) hu₁_mem
  have hγ_fst : ∀ t ∈ J, (γ t).1 = u₁ + t := by
    have hdiff0 : ∀ t ∈ J, HasDerivWithinAt (fun s ↦ (γ s).1 - (u₁ + s)) 0 J t := by
      intro t ht
      have hd1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t
        (hγ_sol t ht).2
      have hd2 : HasDerivAt (fun s : ℝ ↦ u₁ + s) 1 t := by
        simpa using (hasDerivAt_const t u₁).fun_add (hasDerivAt_id t)
      have hd_sub := hd1.fun_sub hd2
      simpa using hd_sub.hasDerivWithinAt
    intro t ht
    have h0eq : (γ t).1 - (u₁ + t) = (γ 0).1 - (u₁ + 0) :=
      hJ_ord.convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (fun s hs ↦ (hdiff0 s hs).differentiableWithinAt)
        (fun s hs ↦ by
          have hf' := (hdiff0 s hs).hasFDerivWithinAt.fderivWithin
            (hJ_open.uniqueDiffWithinAt hs)
          simpa [ContinuousLinearMap.toSpanSingleton_zero] using hf')
        ht h0J
    rw [hγ0] at h0eq
    linarith
  have hJ_bdd : BddAbove J := by
    refine ⟨1 + r / 2 - u₁, fun t ht ↦ ?_⟩
    have hmem := (hγ_sol t ht).1
    rw [mem_sepDomain_iff, hγ_fst t ht] at hmem
    linarith [hmem.2.1]
  have hagree_loc : Ioo (fsUPlus a r - u₁) (u₂ - u₁) ⊆ J ∧
      EqOn (fun t ↦ (u₁ + t, y (u₁ + t))) γ (Ioo (fsUPlus a r - u₁) (u₂ - u₁)) := by
    refine huniq_open (Ioo (fsUPlus a r - u₁) (u₂ - u₁)) (fun t ↦ (u₁ + t, y (u₁ + t)))
      isOpen_Ioo ordConnected_Ioo ⟨by linarith, by linarith⟩ (by simp) fun t ht ↦ ?_
    have hmem_Ioc : u₁ + t ∈ Ioc (fsUPlus a r) u₂ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hdom, hdy⟩ := hy_good (u₁ + t) hmem_Ioc
    have ht1 : HasDerivAt (fun s : ℝ ↦ u₁ + s) 1 t := by
      simpa using (hasDerivAt_const t u₁).fun_add (hasDerivAt_id t)
    have ht2 : HasDerivAt (fun s ↦ y (u₁ + s)) (sepRHS a r (u₁ + t) (y (u₁ + t))) t := by
      simpa [Function.comp_def] using hdy.comp t ht1
    exact ⟨hdom, ht1.prodMk ht2⟩
  have hsup_eq : sSup J = 1 + r / 2 - u₁ := by
    apply le_antisymm (csSup_le ⟨0, h0J⟩ fun t ht ↦ by
      have hmem := (hγ_sol t ht).1
      rw [mem_sepDomain_iff, hγ_fst t ht] at hmem
      linarith [hmem.2.1])
    by_contra hlt
    push Not at hlt
    set T : ℝ := sSup J
    have hlub : IsLUB J T := isLUB_csSup ⟨0, h0J⟩ hJ_bdd
    have hT_pos : 0 < T := lt_of_lt_of_le (by linarith : 0 < (u₂ - u₁) / 2)
      (hlub.1 (hagree_loc.1 ⟨by linarith, by linarith⟩))
    have hIco_sub : Ico 0 T ⊆ J := fun t ht ↦ by
      obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
      exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
    have hanti : AntitoneOn (fun t ↦ (γ t).2) (Ico 0 T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun t ↦ sepRHS a r (γ t).1 (γ t).2) (convex_Ico 0 T) ?_ ?_ ?_
      · exact fun t ht ↦ ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
          (p := γ t)).comp_hasDerivAt t (hγ_sol t (hIco_sub ht)).2).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ico] at ht
        have htJ := hIco_sub (Ioo_subset_Ico_self ht)
        exact ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t
          (hγ_sol t htJ).2).hasDerivWithinAt
      · intro t ht
        rw [interior_Ico] at ht
        have htJ := hIco_sub (Ioo_subset_Ico_self ht)
        exact (sepDomain_mem_properties ha0 ha1 hr0 hr (hγ_sol t htJ).1).2.2.2.2.2.2.le
    let D₀ : ℝ :=
      (u₁ - a) * min ((1 + 2 * r) * (u₁ - fsUMinus a r) * (u₁ - fsUPlus a r) / 2) (r / 2)
    have hD₀_pos : 0 < D₀ := sepDen_uniform_lower_bound_pos ha0 ha1 hr0 hr hu₁_gt
    let hfun : ℝ → ℝ := fun t ↦ (γ t).2 * (2 * (u₁ + t) - a) - 1
    have hh0_pos : 0 < hfun 0 := by
      dsimp [hfun]
      rw [add_zero, hγ0]
      exact (mem_sepDomain_iff.mp hu₁_mem).2.2.1 |> fun h ↦ by linarith
    let ε : ℝ := min (hfun 0) (D₀ / (16 * r))
    have hε_pos : 0 < ε := lt_min hh0_pos (div_pos hD₀_pos (by positivity))
    let w : ℝ → ℝ := fun t ↦ -hfun t
    let w' : ℝ → ℝ := fun t ↦ -(sepRHS a r (u₁ + t) (γ t).2 * (2 * (u₁ + t) - a) + 2 * (γ t).2)
    have hw_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt w (w' t) (Ici t) t := by
      intro t ht
      have htJ := hIco_sub ht
      have hφt : HasDerivAt (fun s ↦ (γ s).2) (sepRHS a r (γ t).1 (γ t).2) t :=
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t
          (hγ_sol t htJ).2
      have hlt : HasDerivAt (fun s : ℝ ↦ 2 * (u₁ + s) - a) 2 t := by
        simpa using
          (((hasDerivAt_const t u₁).fun_add (hasDerivAt_id t)).const_mul 2).sub_const a
      have hprod := (hasDerivAt_const t (1 : ℝ)).fun_sub (hφt.fun_mul hlt)
      rw [hγ_fst t htJ] at hprod
      have hw_hd : HasDerivAt w (w' t) t :=
        (hprod.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
          dsimp [w, hfun]; ring)).congr_deriv (by dsimp [w']; ring)
      exact hw_hd.hasDerivWithinAt
    have hw_cont' : ContinuousOn w (Ico 0 T) := by
      have hγ_c : ContinuousOn γ (Ico 0 T) := fun t ht ↦
        (hγ_sol t (hIco_sub ht)).2.continuousAt.continuousWithinAt
      have h2 : ContinuousOn (fun t ↦ (γ t).2) (Ico 0 T) := continuous_snd.comp_continuousOn hγ_c
      have h3 : ContinuousOn (fun t : ℝ ↦ 2 * (u₁ + t) - a) (Ico 0 T) := by fun_prop
      exact ((h2.mul h3).sub continuousOn_const).neg
    have htrap_w : ∀ t ∈ Ico 0 T, w t ≤ -ε := by
      refine ODE.le_of_hasDerivWithinAt_nonpos_of_gt hw_cont' hw_deriv
        (by dsimp [w]; linarith [min_le_left (hfun 0) (D₀ / (16 * r))]) fun s hs hgt ↦ ?_
      have hsJ := hIco_sub hs
      have hmem := (hγ_sol s hsJ).1
      have hmem' := hmem
      rw [mem_sepDomain_iff, hγ_fst s hsJ] at hmem'
      have hprop := sepDomain_mem_properties ha0 ha1 hr0 hr hmem
      rw [hγ_fst s hsJ] at hprop
      have hden_ge : D₀ ≤ sepDen a r (u₁ + s) (γ s).2 :=
        sepDen_uniform_lower_bound ha0 ha1 hr0 hr hu₁_gt (by linarith [hs.1]) hmem'.2.1
          hprop.2.1 hmem'.2.2.2
      have hs_pos : 0 < hfun s := by dsimp [hfun]; linarith [hmem'.2.2.1]
      have hs_lt : hfun s < D₀ / (16 * r) := by
        have : ε ≤ D₀ / (16 * r) := min_le_right _ _
        dsimp [w] at hgt; linarith
      have hr_small : r < 1 := by rw [sepRateBound_def] at hr; nlinarith [sq_nonneg (1 - a)]
      have h2ua_lt : 2 * (u₁ + s) - a < 4 := by linarith [hmem'.2.1]
      have h2φ_gt : 1 / 2 < 2 * (γ s).2 := by
        have h1 : 1 / 4 < (2 * (u₁ + s) - a)⁻¹ := by
          rw [lt_inv_comm₀ (by norm_num) hprop.1]; norm_num; exact h2ua_lt
        linarith [hprop.2.1]
      have hid_rhs : -sepRHS a r (u₁ + s) (γ s).2 * (2 * (u₁ + s) - a) =
          r * (2 * (u₁ + s) - a) * hfun s / sepDen a r (u₁ + s) (γ s).2 := by
        rw [sepRHS_def]
        dsimp [hfun]
        ring
      have hbound_rhs : r * (2 * (u₁ + s) - a) * hfun s / sepDen a r (u₁ + s) (γ s).2 ≤ 1 / 4 := by
        have hnum : r * (2 * (u₁ + s) - a) * hfun s ≤ r * 4 * (D₀ / (16 * r)) := by
          gcongr
        have hdiv : r * 4 * (D₀ / (16 * r)) / sepDen a r (u₁ + s) (γ s).2 ≤
            r * 4 * (D₀ / (16 * r)) / D₀ := by
          exact div_le_div_of_nonneg_left (by positivity) hD₀_pos hden_ge
        calc r * (2 * (u₁ + s) - a) * hfun s / sepDen a r (u₁ + s) (γ s).2
            ≤ r * 4 * (D₀ / (16 * r)) / sepDen a r (u₁ + s) (γ s).2 :=
              div_le_div_of_nonneg_right hnum hprop.2.2.2.2.2.1.le
          _ ≤ r * 4 * (D₀ / (16 * r)) / D₀ := hdiv
          _ = 1 / 4 := by field_simp [hr0.ne', hD₀_pos.ne']; norm_num
      dsimp [w']
      linarith
    let K : Set (ℝ × ℝ) :=
      (Icc u₁ (u₁ + T) ×ˢ Icc (0 : ℝ) (y u₁)) ∩ {z : ℝ × ℝ | 1 + ε ≤ z.2 * (2 * z.1 - a)}
    have hK_compact : IsCompact K := by
      refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
      exact isClosed_le continuous_const
        (continuous_snd.mul ((continuous_const.mul continuous_fst).sub continuous_const))
    have hK_sub : K ⊆ sepDomain a r := by
      rintro ⟨u, φ⟩ ⟨⟨⟨hu_lo, hu_hi⟩, ⟨_, hφ_hi⟩⟩, hfold⟩
      rw [mem_sepDomain_iff]
      change 1 + ε ≤ φ * (2 * u - a) at hfold
      have hyu1_lt1 : y u₁ < 1 := (mem_sepDomain_iff.mp hu₁_mem).2.2.2
      exact ⟨hu₁_gt.trans_le hu_lo, by linarith, by linarith, hφ_hi.trans_lt hyu1_lt1⟩
    have hγ_trap : ∀ t ∈ Ico 0 T, γ t ∈ K := fun t ht ↦ by
      have htJ := hIco_sub ht
      have hmem := (hγ_sol t htJ).1
      have hprop := sepDomain_mem_properties ha0 ha1 hr0 hr hmem
      refine ⟨⟨⟨by rw [hγ_fst t htJ]; linarith [ht.1], by rw [hγ_fst t htJ]; linarith [ht.2]⟩,
        ⟨hprop.2.2.1.le, by simpa [hγ0] using hanti ⟨le_rfl, hT_pos⟩ ht ht.1⟩⟩, ?_⟩
      have hwt := htrap_w t ht
      dsimp [w, hfun] at hwt
      change 1 + ε ≤ (γ t).2 * (2 * (γ t).1 - a)
      rw [hγ_fst t htJ]
      linarith
    obtain ⟨t, ht_Ioo, ht_notK⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsLT hT_pos) (hescape hJ_bdd K hK_compact hK_sub)).exists
    exact ht_notK (hγ_trap t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
  have hIoo_sub_J : Ioo (fsUPlus a r - u₁) (1 + r / 2 - u₁) ⊆ J := by
    intro t ht
    obtain ⟨s, hs, hts, -⟩ := (isLUB_csSup ⟨0, h0J⟩ hJ_bdd).exists_between (hsup_eq ▸ ht.2)
    rcases le_or_gt 0 t with h0t | _
    · exact hJ_ord.out h0J hs ⟨h0t, hts.le⟩
    · have hmid : (fsUPlus a r - u₁ + t) / 2 ∈ Ioo (fsUPlus a r - u₁) (u₂ - u₁) :=
        ⟨by linarith [ht.1], by linarith⟩
      exact hJ_ord.out (hagree_loc.1 hmid) hs ⟨by linarith [ht.1], hts.le⟩
  let φ : ℝ → ℝ := fun u ↦ if u ≤ u₁ then y u else (γ (u - u₁)).2
  have hφ_agree : ∀ u ∈ Ioo (fsUPlus a r) (1 + r / 2), φ u = (γ (u - u₁)).2 := by
    intro u hu
    dsimp [φ]
    split_ifs with hle
    · rcases lt_or_ge u u₂ with hu2 | hu2
      · have ht : u - u₁ ∈ Ioo (fsUPlus a r - u₁) (u₂ - u₁) := ⟨by linarith [hu.1], by linarith⟩
        have heq := hagree_loc.2 ht
        simpa [add_sub_cancel] using congrArg Prod.snd heq
      · linarith
    · rfl
  have hφ_nhds_ustar : φ =ᶠ[𝓝 (fsUPlus a r)] y := by
    filter_upwards [Iio_mem_nhds hu₁_gt] with u hu
    dsimp [φ]
    split_ifs with hle
    · rfl
    · exact absurd hu.le hle
  have hsing : ODE.IsPlanarC1SingularSol (fun z ↦ (desingVecField a r z).2)
      (fun z ↦ (desingVecField a r z).1) (fsUPlus a r) (fsPhiPlus a r) (fsVecMinusSnd a r) φ :=
    ODE.IsPlanarC1SingularSol.congr_of_eventuallyEq ⟨hy_cd_fst, hy0', hy_deriv', hy_sol⟩
      hφ_nhds_ustar
  have hφ_Ioc : ∀ u ∈ Ioc (fsUPlus a r) (1 + r / 4),
      (u, φ u) ∈ sepDomain a r ∧ HasDerivAt φ (sepRHS a r u (φ u)) u := by
    intro u hu
    have hu_Ioo : u ∈ Ioo (fsUPlus a r) (1 + r / 2) := ⟨hu.1, hu.2.trans_lt (by linarith)⟩
    have hut_J : u - u₁ ∈ J := hIoo_sub_J ⟨by linarith [hu_Ioo.1], by linarith [hu_Ioo.2]⟩
    have hγ_u : (γ (u - u₁)).1 = u := by rw [hγ_fst _ hut_J]; ring
    have hφ_eq : φ u = (γ (u - u₁)).2 := hφ_agree u hu_Ioo
    have hmem : (u, φ u) ∈ sepDomain a r := by
      have heq_pair : (u, φ u) = γ (u - u₁) := Prod.ext hγ_u.symm hφ_eq
      rw [heq_pair]
      exact (hγ_sol _ hut_J).1
    have hev : φ =ᶠ[𝓝 u] fun x ↦ (γ (x - u₁)).2 := by
      filter_upwards [Ioo_mem_nhds hu_Ioo.1 hu_Ioo.2] with x hx
      exact hφ_agree x hx
    have hsub : HasDerivAt (fun x : ℝ ↦ x - u₁) 1 u := by
      simpa using (hasDerivAt_id u).sub_const u₁
    have hd_γ : HasDerivAt (fun x ↦ (γ (x - u₁)).2)
        (sepRHS a r (γ (u - u₁)).1 (γ (u - u₁)).2) u := by
      have hd0 := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
        (p := γ (u - u₁))).comp_hasDerivAt (u - u₁) (hγ_sol _ hut_J).2)
      simpa [Function.comp_def] using hd0.comp u hsub
    rw [hγ_u, ← hφ_eq] at hd_γ
    exact ⟨hmem, hd_γ.congr_of_eventuallyEq hev⟩
  have hφ_cont : ContinuousOn φ (Icc (fsUPlus a r) (1 + r / 4)) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hgt
    · exact (hsing.contDiffAt.continuousAt).continuousWithinAt
    · exact (hφ_Ioc u ⟨hgt, hu.2⟩).2.continuousAt.continuousWithinAt
  exact ⟨φ, hsing, hφ_cont, hφ_Ioc⟩

theorem eqOn_of_isSeparatrixGraph {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ sepRateBound a) {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsSeparatrixGraph a r φ₁)
    (h₂ : IsSeparatrixGraph a r φ₂) :
    EqOn φ₁ φ₂ (Icc (fsUPlus a r) (1 + r / 4)) := by
  obtain ⟨hF_cd, hG_cd, hF0, hG0, hdG, hdF, hm, hlam, hsaddle⟩ :=
    desing_saddle_data ha0 ha1 hr0 hr
  obtain ⟨y, hy, hy_uniq⟩ := ODE.exists_unique_isPlanarC1SingularSol_of_planarSaddle
    hF_cd hG_cd hF0 hG0 hdG hdF hm hlam hsaddle
  have heq_nhds : φ₁ =ᶠ[𝓝 (fsUPlus a r)] φ₂ :=
    (hy_uniq φ₁ h₁.1).trans (hy_uniq φ₂ h₂.1).symm
  have hlt_top : fsUPlus a r < 1 + r / 4 := by
    have hbd := fsUPlus_bounds ha0 ha1 hr0 (hr.trans sepRateBound_le_fsRateBound)
    linarith [hbd.2.1]
  obtain ⟨u₀, hu₀_eq, hu₀_mem⟩ :=
    ((heq_nhds.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hlt_top)).exists
  have hdom0 : (u₀, φ₁ u₀) ∈ sepDomain a r := (h₁.2.2 u₀ ⟨hu₀_mem.1, hu₀_mem.2.le⟩).1
  obtain ⟨J, γ, _, _, _, _, _, huniq_open, -⟩ :=
    ODE.exists_maximalSolutionOn_open (isOpen_sepDomain a r)
      (sepRHS_contDiffOn ha0 ha1 hr0 hr) hdom0
  have hsol_I : ∀ {φ : ℝ → ℝ}, IsSeparatrixGraph a r φ → φ u₀ = φ₁ u₀ →
      EqOn (fun t ↦ (u₀ + t, φ (u₀ + t))) γ (Ioo (fsUPlus a r - u₀) (1 + r / 4 - u₀)) := by
    intro φ hφ hφ0
    refine (huniq_open (Ioo (fsUPlus a r - u₀) (1 + r / 4 - u₀))
      (fun t ↦ (u₀ + t, φ (u₀ + t))) isOpen_Ioo ordConnected_Ioo
      ⟨by linarith [hu₀_mem.1], by linarith [hu₀_mem.2]⟩
      (by simp [hφ0]) fun t ht ↦ ?_).2
    have hut : u₀ + t ∈ Ioc (fsUPlus a r) (1 + r / 4) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hmem, hderiv⟩ := hφ.2.2 (u₀ + t) hut
    have ht1 : HasDerivAt (fun s : ℝ ↦ u₀ + s) 1 t := by
      simpa using (hasDerivAt_const t u₀).fun_add (hasDerivAt_id t)
    have ht2 : HasDerivAt (fun s ↦ φ (u₀ + s)) (sepRHS a r (u₀ + t) (φ (u₀ + t))) t := by
      have hc := hderiv.comp t ht1
      simpa [Function.comp_def] using hc
    exact ⟨hmem, ht1.prodMk ht2⟩
  have hγ₁ := hsol_I h₁ rfl
  have hγ₂ := hsol_I h₂ hu₀_eq.symm
  have hIoo_eq : EqOn φ₁ φ₂ (Ioo (fsUPlus a r) (1 + r / 4)) := by
    intro u hu
    have ht : u - u₀ ∈ Ioo (fsUPlus a r - u₀) (1 + r / 4 - u₀) :=
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h1 := congrArg Prod.snd (hγ₁ ht)
    have h2 := congrArg Prod.snd (hγ₂ ht)
    simpa [add_sub_cancel] using h1.trans h2.symm
  intro u hu
  rcases eq_or_lt_of_le hu.1 with rfl | hgt
  · exact h₁.1.eval.trans h₂.1.eval.symm
  · rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · have htend1 : Tendsto φ₁ (𝓝[<] (1 + r / 4)) (𝓝 (φ₁ (1 + r / 4))) :=
        (h₁.2.1 (1 + r / 4) ⟨hlt_top.le, le_rfl⟩).mono_left
          (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hlt_top)
            fun x hx ↦ ⟨hx.1.le, hx.2.le⟩))
      have htend2 : Tendsto φ₂ (𝓝[<] (1 + r / 4)) (𝓝 (φ₂ (1 + r / 4))) :=
        (h₂.2.1 (1 + r / 4) ⟨hlt_top.le, le_rfl⟩).mono_left
          (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hlt_top)
            fun x hx ↦ ⟨hx.1.le, hx.2.le⟩))
      have hev : φ₁ =ᶠ[𝓝[<] (1 + r / 4)] φ₂ := by
        filter_upwards [Ioo_mem_nhdsLT hlt_top] with x hx
        exact hIoo_eq hx
      exact tendsto_nhds_unique htend1 (htend2.congr' hev.symm)
    · exact hIoo_eq ⟨hgt, hlt⟩

/-- Canonical `C^1` graph function `\phi = \mathrm{sepPhi}(a, r, u)` of the folded-saddle stable
manifold `W^s(FS_{\phi,r})` across `S_{0,\phi}^{1,a}`. -/
noncomputable def sepPhi (a r : ℝ) : ℝ → ℝ :=
  if h : 0 < a ∧ a < 1 ∧ 0 < r ∧ r ≤ sepRateBound a then
    Classical.choose (exists_separatrixGraph h.1 h.2.1 h.2.2.1 h.2.2.2)
  else fun _ ↦ (2 - a)⁻¹

theorem sepPhi_spec {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ sepRateBound a) : IsSeparatrixGraph a r (sepPhi a r) := by
  have hcond : 0 < a ∧ a < 1 ∧ 0 < r ∧ r ≤ sepRateBound a := ⟨ha0, ha1, hr0, hr⟩
  rw [sepPhi, dite_eq_left hcond]
  exact Classical.choose_spec (exists_separatrixGraph ha0 ha1 hr0 hr)

theorem sepPhi_eq_of_isSeparatrixGraph {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ sepRateBound a) {φ : ℝ → ℝ} (hφ : IsSeparatrixGraph a r φ) :
    EqOn φ (sepPhi a r) (Icc (fsUPlus a r) (1 + r / 4)) :=
  eqOn_of_isSeparatrixGraph ha0 ha1 hr0 hr hφ (sepPhi_spec ha0 ha1 hr0 hr)

theorem sepPhi_at_fsUPlus {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ sepRateBound a) : sepPhi a r (fsUPlus a r) = fsPhiPlus a r :=
  (sepPhi_spec ha0 ha1 hr0 hr).1.eval

theorem sepPhi_strictAntiOn {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ sepRateBound a) :
    StrictAntiOn (sepPhi a r) (Icc (fsUPlus a r) (1 + r / 4)) := by
  have hs := sepPhi_spec ha0 ha1 hr0 hr
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hs.2.1 fun u hu ↦ ?_
  rw [interior_Icc] at hu
  obtain ⟨hmem, hderiv⟩ := hs.2.2 u ⟨hu.1, hu.2.le⟩
  rw [hderiv.deriv]
  exact (sepDomain_mem_properties ha0 ha1 hr0 hr hmem).2.2.2.2.2.2

/-- Exact crossing value `\phi_{\mathrm{cross}}(a, r)` of the singular canard `W^s(FS_{\phi,r})`
with the coexistence line `u = 1`, extended continuously to `r = 0` by `\phi_{\min}(a)`. -/
noncomputable def phiCross (a r : ℝ) : ℝ :=
  if r = 0 then phiMin a else sepPhi a r 1

theorem phiCross_def (a r : ℝ) :
    phiCross a r = if r = 0 then phiMin a else sepPhi a r 1 := (rfl)

@[simp, grind =]
theorem phiCross_zero (a : ℝ) : phiCross a 0 = phiMin a := by
  simp [phiCross_def]

theorem phiCross_eq_sepPhi {a r : ℝ} (hr0 : r ≠ 0) : phiCross a r = sepPhi a r 1 := by
  rw [phiCross_def, ite_eq_right_iff.mpr fun h ↦ absurd h hr0]

theorem phiCross_eq_of_isSeparatrixGraph {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ sepRateBound a) {φ : ℝ → ℝ} (hφ : IsSeparatrixGraph a r φ) :
    phiCross a r = φ 1 := by
  have hbd := fsUPlus_bounds ha0 ha1 hr0 (hr.trans sepRateBound_le_fsRateBound)
  rw [phiCross_eq_sepPhi hr0.ne']
  exact (sepPhi_eq_of_isSeparatrixGraph ha0 ha1 hr0 hr hφ ⟨hbd.2.1.le, by linarith⟩).symm

theorem phiCross_bounds {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ sepRateBound a) :
    phiMin a < phiCross a r ∧ phiCross a r < fsPhiPlus a r ∧ fsPhiPlus a r < 1 := by
  have hr_fs : r ≤ fsRateBound a := hr.trans sepRateBound_le_fsRateBound
  have hbd := fsUPlus_bounds ha0 ha1 hr0 hr_fs
  have hs := sepPhi_spec ha0 ha1 hr0 hr
  have hmem : (1, sepPhi a r 1) ∈ sepDomain a r := (hs.2.2 1 ⟨hbd.2.1, by linarith⟩).1
  have hprop := sepDomain_mem_properties ha0 ha1 hr0 hr hmem
  have hmin : phiMin a < phiCross a r := by
    rw [phiCross_eq_sepPhi hr0.ne', phiMin_def]
    simpa using hprop.2.1
  have hanti := sepPhi_strictAntiOn ha0 ha1 hr0 hr
    ⟨le_rfl, by linarith [hbd.2.1]⟩ ⟨hbd.2.1.le, by linarith⟩ hbd.2.1
  rw [sepPhi_at_fsUPlus ha0 ha1 hr0 hr, ← phiCross_eq_sepPhi hr0.ne'] at hanti
  exact ⟨hmin, hanti, hbd.2.2.2.2⟩

end SeparatrixExistenceAndUniqueness

end Papers.arxiv_2610_12319
