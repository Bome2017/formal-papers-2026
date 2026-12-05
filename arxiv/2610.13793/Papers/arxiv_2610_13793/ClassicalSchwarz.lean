module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nibedita Ghosh, "Analysis of an inexact
   Schwarz domain decomposition method in 3D", arXiv:2610.13793, https://arxiv.org/abs/2610.13793.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13793.OverlapGeometry
public import Papers.arxiv_2610_13793.PoissonSphere

import TauCeti.Analysis.InnerProductSpace.Harmonic.Ball

/-!
# Classical Schwarz Method for Two Overlapping Balls in 3D (`arXiv:2610.13793`)

Formalizes the exact local Dirichlet solvers $\Delta_1^{-1}$ and $\Delta_2^{-1}$, the exact
Dirichlet-to-Dirichlet maps $\Lambda_1, \Lambda_2$, and the classical additive Schwarz iteration
from Section 4 of Nibedita Ghosh, *Analysis of an inexact Schwarz domain decomposition method in
3D* (`arXiv:2610.13793`, `main.tex`, lines 272–316), building on
the overlapping-balls geometry in `Papers.arxiv_2610_13793.OverlapGeometry`.

## Main declarations

* Exact local Dirichlet solvers: `Papers.arxiv_2610_13793.zeroExtendClosed1`,
  `Papers.arxiv_2610_13793.zeroExtendClosed1Cont`, `Papers.arxiv_2610_13793.spliceBoundary1`,
  `Papers.arxiv_2610_13793.spliceBoundary2`,
  `Papers.arxiv_2610_13793.integrable_zeroExtendClosed1`,
  `Papers.arxiv_2610_13793.integrable_zeroExtendClosed1Cont`,
  `Papers.arxiv_2610_13793.integrable_spliceBoundary1`,
  `Papers.arxiv_2610_13793.integrable_spliceBoundary2_comp`,
  `Papers.arxiv_2610_13793.exactUnitBallSol`,
  `Papers.arxiv_2610_13793.tendsto_ballPoissonIntegral_of_continuousAt`,
  `Papers.arxiv_2610_13793.ball2PoissonIntegral`,
  `Papers.arxiv_2610_13793.harmonicOnNhd_ball2PoissonIntegral`,
  `Papers.arxiv_2610_13793.tendsto_ball2PoissonIntegral`,
  `Papers.arxiv_2610_13793.ball2PoissonIntegral_mem_Icc_of_continuous`,
  `Papers.arxiv_2610_13793.exactBall2Sol`.
* Exact Dirichlet-to-Dirichlet maps: `Papers.arxiv_2610_13793.exactD2D1`,
  `Papers.arxiv_2610_13793.exactD2D2`,
  `Papers.arxiv_2610_13793.exactD2D1Cont`,
  `Papers.arxiv_2610_13793.exactUnitBallSol_eq_exactD2D1_add_homogeneous`,
  `Papers.arxiv_2610_13793.exactBall2Sol_eq_exactD2D2_add_homogeneous`,
  `Papers.arxiv_2610_13793.exactD2D1_one_mem_Ioo_of_mem_unitBall3`,
  `Papers.arxiv_2610_13793.abs_exactD2D1_le_mul_one_of_mem_unitBall3`,
  `Papers.arxiv_2610_13793.abs_exactD2D1_le_of_mem_unitBall3`,
  `Papers.arxiv_2610_13793.abs_exactD2D1Cont_le_norm_of_mem_unitBall3`,
  `Papers.arxiv_2610_13793.abs_exactD2D2_le_of_mem_ball2`.
* Classical Schwarz iteration (`\eqref{eqn:exsch}`–`\eqref{eqn:ime}`):
  `Papers.arxiv_2610_13793.exactSchwarzIterPair`, `Papers.arxiv_2610_13793.exactSchwarzIter1`,
  `Papers.arxiv_2610_13793.exactSchwarzIter2`,
  `Papers.arxiv_2610_13793.harmonicOnNhd_exactSchwarzIter1`,
  `Papers.arxiv_2610_13793.harmonicOnNhd_exactSchwarzIter2`,
  `Papers.arxiv_2610_13793.tendsto_exactSchwarzIter1_bdry`,
  `Papers.arxiv_2610_13793.tendsto_exactSchwarzIter2_bdry`,
  `Papers.arxiv_2610_13793.exactSchwarzIter1_trace_eq`,
  `Papers.arxiv_2610_13793.exactSchwarzIter2_trace_eq`,
  `Papers.arxiv_2610_13793.exactSchwarzIter1_eq_exactD2D1_add`,
  `Papers.arxiv_2610_13793.exactSchwarzIter2_eq_exactD2D2_add`,
  `Papers.arxiv_2610_13793.exactSchwarzBlockOp`,
  `Papers.arxiv_2610_13793.exactSchwarzIter_matrix_eq`.
* Witness: `Papers.arxiv_2610_13793.exactSchwarzIter_coord_two_witness`.

## Source correspondence

* `main.tex`, Section 4 (`\label{sec:4}`, lines 272–316):
  - Exact subdomain solvers: `exactUnitBallSol`, `ball2PoissonIntegral`, `exactBall2Sol`.
  - Classical Schwarz iteration `\eqref{eqn:exsch}`: `exactSchwarzIter1`, `exactSchwarzIter2`,
    `harmonicOnNhd_exactSchwarzIter1`, `harmonicOnNhd_exactSchwarzIter2`,
    `tendsto_exactSchwarzIter1_bdry`, `tendsto_exactSchwarzIter2_bdry`.
  - Trace formulation `\eqref{eqn:ive}`: `exactSchwarzIter1_trace_eq`,
    `exactSchwarzIter2_trace_eq`.
  - Dirichlet-to-Dirichlet maps $\Lambda_1, \Lambda_2$ and operator-matrix equation
    `\eqref{eqn:ime}`: `exactD2D1`, `exactD2D2`,
    `exactUnitBallSol_eq_exactD2D1_add_homogeneous`, `abs_exactD2D1_le_of_mem_unitBall3`,
    `exactSchwarzIter1_eq_exactD2D1_add`, `exactSchwarzIter2_eq_exactD2D2_add`,
    `exactSchwarzBlockOp`, `exactSchwarzIter_matrix_eq`.

## Formalization Notes

None (in `main.tex` line 299 `\eqref{eqn:ive}`, $w_2^{(k-1)}|_{\Gamma_2}$ stands for
$w_2^{(k-1)}|_{\Gamma_1}$, matching `\eqref{eqn:exsch}` and `\eqref{eqn:ime}`; this
typographical subscript is normalized directly to `interiorBdry1`).
-/

@[expose] public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set Filter
open scoped Topology

namespace Papers.arxiv_2610_13793

/-! ### Section 1: Boundary Splicing, Zero Extensions, and Integrability -/

/-- Zero-extension of boundary data from $\overline{\Gamma}_1$ to $\mathbb{S}^2$. -/
def zeroExtendClosed1 (m R : ℝ) (w : UnitSphere3 → ℝ) (ξ : UnitSphere3) : ℝ := by
  classical exact if ξ ∈ closedInteriorBdry1 m R then w ξ else 0

lemma zeroExtendClosed1_def (m R : ℝ) (w : UnitSphere3 → ℝ) (ξ : UnitSphere3) :
    zeroExtendClosed1 m R w ξ = by
      classical exact if ξ ∈ closedInteriorBdry1 m R then w ξ else 0 := rfl

@[simp, grind =]
lemma zeroExtendClosed1_apply (m R : ℝ) (w : UnitSphere3 → ℝ) (ξ : UnitSphere3) :
    zeroExtendClosed1 m R w ξ =
      @ite _ (ξ ∈ closedInteriorBdry1 m R) (Classical.propDecidable _) (w ξ) 0 := rfl

/-- Zero-extension of continuous data $w \in C(\overline{\Gamma}_1)$ to $\mathbb{S}^2$. -/
def zeroExtendClosed1Cont {m R : ℝ} (w : C(closedInteriorBdry1 m R, ℝ)) (ξ : UnitSphere3) : ℝ := by
  classical exact if h : ξ ∈ closedInteriorBdry1 m R then w ⟨ξ, h⟩ else 0

lemma zeroExtendClosed1Cont_def {m R : ℝ} (w : C(closedInteriorBdry1 m R, ℝ))
    (ξ : UnitSphere3) :
    zeroExtendClosed1Cont w ξ = by
      classical exact if h : ξ ∈ closedInteriorBdry1 m R then w ⟨ξ, h⟩ else 0 := rfl

@[simp, grind =]
lemma zeroExtendClosed1Cont_apply {m R : ℝ} (w : C(closedInteriorBdry1 m R, ℝ))
    (ξ : UnitSphere3) :
    zeroExtendClosed1Cont w ξ =
      @dite _ (ξ ∈ closedInteriorBdry1 m R) (Classical.propDecidable _)
        (fun h ↦ w ⟨ξ, h⟩) (fun _ ↦ 0) := rfl

/-- Piecewise boundary data `(f₁, w)` on $\mathbb{S}^2$ taking `w` on $\Gamma_1$ and `f₁` on
$\partial B_1 \setminus \Gamma_1$. -/
def spliceBoundary1 (m R : ℝ) (f₁ w : UnitSphere3 → ℝ) (ξ : UnitSphere3) : ℝ := by
  classical exact if ξ ∈ interiorBdry1 m R then w ξ else f₁ ξ

lemma spliceBoundary1_def (m R : ℝ) (f₁ w : UnitSphere3 → ℝ) (ξ : UnitSphere3) :
    spliceBoundary1 m R f₁ w ξ = by
      classical exact if ξ ∈ interiorBdry1 m R then w ξ else f₁ ξ := rfl

@[simp, grind =]
lemma spliceBoundary1_apply (m R : ℝ) (f₁ w : UnitSphere3 → ℝ) (ξ : UnitSphere3) :
    spliceBoundary1 m R f₁ w ξ =
      @ite _ (ξ ∈ interiorBdry1 m R) (Classical.propDecidable _) (w ξ) (f₁ ξ) := rfl

/-- Piecewise boundary data `(f₂, w)` on `sphere2 m R` taking `w` on $\Gamma_2$ and `f₂` on
$\partial B_2 \setminus \Gamma_2$. -/
def spliceBoundary2 (m R : ℝ) (f₂ w : sphere2 m R → ℝ) (η : sphere2 m R) : ℝ := by
  classical exact if η ∈ interiorBdry2Sphere m R then w η else f₂ η

lemma spliceBoundary2_def (m R : ℝ) (f₂ w : sphere2 m R → ℝ) (η : sphere2 m R) :
    spliceBoundary2 m R f₂ w η = by
      classical exact if η ∈ interiorBdry2Sphere m R then w η else f₂ η := rfl

@[simp, grind =]
lemma spliceBoundary2_apply (m R : ℝ) (f₂ w : sphere2 m R → ℝ) (η : sphere2 m R) :
    spliceBoundary2 m R f₂ w η =
      @ite _ (η ∈ interiorBdry2Sphere m R) (Classical.propDecidable _) (w η) (f₂ η) := rfl

private lemma integrable_piecewise_open_compl {U : Set UnitSphere3} (hU : IsOpen U)
    {g : UnitSphere3 → ℝ} (hgU : ContinuousOn g U) (hgU_bdd : ∃ M : ℝ, ∀ ξ ∈ U, |g ξ| ≤ M)
    (hgUc : ContinuousOn g Uᶜ) :
    Integrable g sphereMeasure3 ∧ ∃ M : ℝ, ∀ ξ : UnitSphere3, |g ξ| ≤ M := by
  obtain ⟨M₁, hM₁⟩ := hgU_bdd
  obtain ⟨M₂, hM₂⟩ := hU.isClosed_compl.isCompact.exists_bound_of_continuousOn hgUc
  have hM : ∀ ξ : UnitSphere3, |g ξ| ≤ max M₁ M₂ := fun ξ ↦ by
    by_cases hξ : ξ ∈ U
    · exact (hM₁ ξ hξ).trans (le_max_left _ _)
    · exact ((Real.norm_eq_abs _).symm.trans_le (hM₂ ξ hξ)).trans (le_max_right _ _)
  have h1_on : IntegrableOn g U sphereMeasure3 :=
    memLp_one_iff_integrable.mp ((memLp_top_of_bound (hgU.aestronglyMeasurable hU.measurableSet) M₁
      (ae_restrict_of_forall_mem hU.measurableSet fun ξ hξ ↦
        (Real.norm_eq_abs _).trans_le (hM₁ ξ hξ))).mono_exponent le_top)
  have hsum : g = U.indicator g + Uᶜ.indicator g := by
    ext ξ; by_cases hξ : ξ ∈ U <;> simp [Set.indicator, hξ]
  refine ⟨?_, max M₁ M₂, hM⟩
  rw [hsum]
  exact (h1_on.integrable_indicator hU.measurableSet).add
    ((hgUc.integrableOn_compact hU.isClosed_compl.isCompact).integrable_indicator
      hU.isClosed_compl.measurableSet)

/-- `zeroExtendClosed1 m R w` is integrable on $\mathbb{S}^2$ whenever `w` is continuous on
`closedInteriorBdry1 m R`. -/
theorem integrable_zeroExtendClosed1 {m R : ℝ} {w : UnitSphere3 → ℝ}
    (hw : ContinuousOn w (closedInteriorBdry1 m R)) :
    Integrable (zeroExtendClosed1 m R w) sphereMeasure3 := by
  have hind : zeroExtendClosed1 m R w = (closedInteriorBdry1 m R).indicator w := by
    ext ξ; by_cases hξ : ξ ∈ closedInteriorBdry1 m R <;>
      simp [zeroExtendClosed1_apply, Set.indicator, hξ]
  rw [hind]
  exact (hw.integrableOn_compact (isCompact_closedInteriorBdry1 m R)).integrable_indicator
    (isClosed_closedInteriorBdry1 m R).measurableSet

/-- `zeroExtendClosed1Cont w` is integrable on $\mathbb{S}^2$ for any
$w \in C(\overline{\Gamma}_1)$. -/
theorem integrable_zeroExtendClosed1Cont {m R : ℝ} (w : C(closedInteriorBdry1 m R, ℝ)) :
    Integrable (zeroExtendClosed1Cont w) sphereMeasure3 := by
  classical
  have hcont : ContinuousOn (zeroExtendClosed1Cont w) (closedInteriorBdry1 m R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : (closedInteriorBdry1 m R).domRestrict (zeroExtendClosed1Cont w) = w := by
      ext ⟨ζ, hζ⟩; simp [zeroExtendClosed1Cont_apply, hζ]
    rw [hres]; exact w.continuous
  have hind : zeroExtendClosed1Cont w =
      (closedInteriorBdry1 m R).indicator (zeroExtendClosed1Cont w) := by
    ext ξ; by_cases hξ : ξ ∈ closedInteriorBdry1 m R <;>
      simp [zeroExtendClosed1Cont_apply, Set.indicator, hξ]
  rw [hind]
  exact (hcont.integrableOn_compact (isCompact_closedInteriorBdry1 m R)).integrable_indicator
    (isClosed_closedInteriorBdry1 m R).measurableSet

/-- `spliceBoundary1 m R f₁ w` is integrable on $\mathbb{S}^2$ and bounded when `f₁` is continuous
on `extBdry1 m R` and `w` is continuous and bounded on `interiorBdry1 m R`. -/
theorem integrable_spliceBoundary1_of_bounded {m R : ℝ} {f₁ w : UnitSphere3 → ℝ}
    (hf₁ : ContinuousOn f₁ (extBdry1 m R)) (hw : ContinuousOn w (interiorBdry1 m R))
    (hw_bdd : ∃ M : ℝ, ∀ ξ ∈ interiorBdry1 m R, |w ξ| ≤ M) :
    Integrable (spliceBoundary1 m R f₁ w) sphereMeasure3 ∧
      ∃ M : ℝ, ∀ ξ : UnitSphere3, |spliceBoundary1 m R f₁ w ξ| ≤ M := by
  have hgU : ContinuousOn (spliceBoundary1 m R f₁ w) (interiorBdry1 m R) :=
    hw.congr fun ξ hξ ↦ by simp [spliceBoundary1_apply, hξ]
  have hgUc : ContinuousOn (spliceBoundary1 m R f₁ w) (interiorBdry1 m R)ᶜ :=
    hf₁.congr fun ξ hξ ↦ by
      have hne : ξ ∉ interiorBdry1 m R := by simpa using hξ
      simp [spliceBoundary1_apply, hne]
  obtain ⟨M, hM⟩ := hw_bdd
  exact integrable_piecewise_open_compl (isOpen_interiorBdry1 m R) hgU
    ⟨M, fun ξ hξ ↦ by simpa [spliceBoundary1_apply, hξ] using hM ξ hξ⟩ hgUc

/-- `spliceBoundary1 m R f₁ w` is integrable on $\mathbb{S}^2$ when `f₁` is continuous on
`extBdry1 m R` and `w` is continuous on `closedInteriorBdry1 m R`. -/
theorem integrable_spliceBoundary1 {m R : ℝ} {f₁ w : UnitSphere3 → ℝ}
    (hf₁ : ContinuousOn f₁ (extBdry1 m R)) (hw : ContinuousOn w (closedInteriorBdry1 m R)) :
    Integrable (spliceBoundary1 m R f₁ w) sphereMeasure3 := by
  obtain ⟨M, hM⟩ := (isCompact_closedInteriorBdry1 m R).exists_bound_of_continuousOn hw
  exact (integrable_spliceBoundary1_of_bounded hf₁
    (hw.mono (interiorBdry1_subset_closedInteriorBdry1 m R))
    ⟨M, fun ξ hξ ↦ (Real.norm_eq_abs _).symm.trans_le
      (hM ξ (interiorBdry1_subset_closedInteriorBdry1 m R hξ))⟩).1

/-- Integrability and global bound for `spliceBoundary2` pulled back to $\mathbb{S}^2$ via
`sphere2Equiv`, when `f₂` is continuous on `extBdry2Sphere m R` and `w` is continuous and bounded on
`interiorBdry2Sphere m R`. -/
theorem integrable_spliceBoundary2_comp_of_bounded {m R : ℝ} (hR : 0 < R)
    {f₂ w : sphere2 m R → ℝ} (hf₂ : ContinuousOn f₂ (extBdry2Sphere m R))
    (hw : ContinuousOn w (interiorBdry2Sphere m R))
    (hw_bdd : ∃ M : ℝ, ∀ η ∈ interiorBdry2Sphere m R, |w η| ≤ M) :
    Integrable (fun ξ : UnitSphere3 ↦ spliceBoundary2 m R f₂ w (sphere2Equiv m R hR ξ))
        sphereMeasure3 ∧
      ∃ M : ℝ, ∀ η : sphere2 m R, |spliceBoundary2 m R f₂ w η| ≤ M := by
  let e := sphere2Equiv m R hR
  let U : Set UnitSphere3 := e ⁻¹' interiorBdry2Sphere m R
  have hgU : ContinuousOn (fun ξ ↦ spliceBoundary2 m R f₂ w (e ξ)) U :=
    (hw.comp e.continuous.continuousOn (Set.mapsTo_preimage _ _)).congr fun ξ hξ ↦ by
      have hmem : e ξ ∈ interiorBdry2Sphere m R := hξ
      simp [spliceBoundary2_apply, hmem]
  have hgUc : ContinuousOn (fun ξ ↦ spliceBoundary2 m R f₂ w (e ξ)) Uᶜ :=
    (hf₂.comp e.continuous.continuousOn (fun _ hξ ↦ hξ)).congr fun ξ hξ ↦ by
      have hnot : e ξ ∉ interiorBdry2Sphere m R := hξ
      simp [spliceBoundary2_apply, hnot]
  obtain ⟨M₀, hM₀⟩ := hw_bdd
  obtain ⟨hint, M, hM⟩ := integrable_piecewise_open_compl
    ((isOpen_interiorBdry2Sphere m R).preimage e.continuous) hgU
    ⟨M₀, fun ξ hξ ↦ by
      have hmem : e ξ ∈ interiorBdry2Sphere m R := hξ
      simpa [spliceBoundary2_apply, hmem] using hM₀ (e ξ) hmem⟩ hgUc
  exact ⟨hint, M, fun η ↦ by simpa [e] using hM (e.symm η)⟩

/-- Integrability of `spliceBoundary2` pulled back to $\mathbb{S}^2$ when `f₂` is continuous on
`extBdry2Sphere m R` and `w` is continuous on `closedInteriorBdry2Sphere m R`. -/
theorem integrable_spliceBoundary2_comp {m R : ℝ} (hR : 0 < R) {f₂ w : sphere2 m R → ℝ}
    (hf₂ : ContinuousOn f₂ (extBdry2Sphere m R))
    (hw : ContinuousOn w (closedInteriorBdry2Sphere m R)) :
    Integrable (fun ξ : UnitSphere3 ↦ spliceBoundary2 m R f₂ w (sphere2Equiv m R hR ξ))
      sphereMeasure3 := by
  obtain ⟨M, hM⟩ := (isCompact_closedInteriorBdry2Sphere m R).exists_bound_of_continuousOn hw
  exact (integrable_spliceBoundary2_comp_of_bounded hR hf₂
    (hw.mono (interiorBdry2Sphere_subset_closedInteriorBdry2Sphere m R))
    ⟨M, fun η hη ↦ (Real.norm_eq_abs _).symm.trans_le
      (hM η (interiorBdry2Sphere_subset_closedInteriorBdry2Sphere m R hη))⟩).1

/-! ### Section 2: Exact Local Dirichlet Solvers $\Delta_1^{-1}$ and $\Delta_2^{-1}$ -/

/-- The exact local Dirichlet solver $\Delta_1^{-1}(f_1, w)$ on the unit ball $B_1$, given by the
3D Poisson integral of `spliceBoundary1 m R f₁ w`. -/
def exactUnitBallSol (m R : ℝ) (f₁ w : UnitSphere3 → ℝ) (x : E3) : ℝ :=
  TauCeti.ballPoissonIntegral (spliceBoundary1 m R f₁ w) x

lemma exactUnitBallSol_def (m R : ℝ) (f₁ w : UnitSphere3 → ℝ) (x : E3) :
    exactUnitBallSol m R f₁ w x = TauCeti.ballPoissonIntegral (spliceBoundary1 m R f₁ w) x := rfl

@[simp, grind =]
lemma exactUnitBallSol_apply (m R : ℝ) (f₁ w : UnitSphere3 → ℝ) (x : E3) :
    exactUnitBallSol m R f₁ w x = TauCeti.ballPoissonIntegral (spliceBoundary1 m R f₁ w) x := rfl

/-- `exactUnitBallSol m R f₁ w` is harmonic throughout the open unit ball `unitBall3`. -/
theorem harmonicOnNhd_exactUnitBallSol (m R : ℝ) (f₁ w : UnitSphere3 → ℝ) :
    InnerProductSpace.HarmonicOnNhd (exactUnitBallSol m R f₁ w) unitBall3 := by
  have hfun : exactUnitBallSol m R f₁ w = TauCeti.ballPoissonIntegral (spliceBoundary1 m R f₁ w) :=
    funext (exactUnitBallSol_apply m R f₁ w)
  rw [hfun]; exact harmonicOnNhd_ballPoissonIntegral_unitBall3 _

/-- Local boundary attainment of the unit-ball Poisson integral at any point of continuity of an
integrable boundary datum. -/
theorem tendsto_ballPoissonIntegral_of_continuousAt {g : UnitSphere3 → ℝ}
    (hg_int : Integrable g sphereMeasure3) {z : UnitSphere3} (hz : ContinuousAt g z) :
    Tendsto (TauCeti.ballPoissonIntegral g) (𝓝[unitBall3] (z : E3)) (𝓝 (g z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.mp hz (ε / 2) (half_pos hε)
  let s : Set UnitSphere3 := {y : UnitSphere3 | δ ≤ dist (y : E3) (z : E3)}
  have hs : MeasurableSet s :=
    (isClosed_le continuous_const (continuous_subtype_val.dist continuous_const)).measurableSet
  have hg_vol : Integrable g volume.toSphere := by rwa [← sphereMeasure3_def]
  have hg_sub : Integrable (fun y : UnitSphere3 ↦ g y - g z) volume.toSphere :=
    hg_vol.sub (integrable_const (g z))
  have haway := TauCeti.tendsto_setIntegral_ballPoissonKernel_mul_away
    (fun y : UnitSphere3 ↦ g y - g z) (norm_eq_of_mem_sphere z) hδ hg_sub.integrableOn
  rw [unitBall3_def]
  have hsmall : ∀ᶠ x in 𝓝[Metric.ball (0 : E3) 1] (z : E3),
      |∫ y in s, TauCeti.ballPoissonKernel 3 x y * (g y - g z) ∂volume.toSphere| < ε / 2 := by
    simpa [Real.dist_eq] using haway.eventually (Metric.ball_mem_nhds 0 (half_pos hε))
  filter_upwards [self_mem_nhdsWithin, hsmall] with x hx hxs
  rw [mem_ball_zero_iff] at hx
  rw [Real.dist_eq, TauCeti.ballPoissonIntegral_sub_const (n := 3) (by decide) hg_vol hx (g z)]
  have h_int : Integrable (fun y : UnitSphere3 ↦ TauCeti.ballPoissonKernel 3 x y * (g y - g z))
      volume.toSphere := TauCeti.integrable_ballPoissonKernel_mul hg_sub
  rw [← integral_add_compl hs h_int]
  have hcompl :
      |∫ y in sᶜ, TauCeti.ballPoissonKernel 3 x y * (g y - g z) ∂volume.toSphere| ≤ ε / 2 := by
    have hK_int : Integrable (fun y : UnitSphere3 ↦ (ε / 2) * TauCeti.ballPoissonKernel 3 x y)
        volume.toSphere :=
      (integrableOn_univ.mp
        (TauCeti.integrableOn_ballPoissonKernel (n := 3) x Set.univ)).const_mul (ε / 2)
    calc |∫ y in sᶜ, TauCeti.ballPoissonKernel 3 x y * (g y - g z) ∂volume.toSphere|
        ≤ ∫ y in sᶜ, |TauCeti.ballPoissonKernel 3 x y * (g y - g z)| ∂volume.toSphere :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y in sᶜ, (ε / 2) * TauCeti.ballPoissonKernel 3 x y ∂volume.toSphere := by
          refine setIntegral_mono_on h_int.abs.integrableOn hK_int.integrableOn hs.compl
            fun y hy ↦ ?_
          have hK0 : 0 ≤ TauCeti.ballPoissonKernel 3 x y :=
            (TauCeti.ballPoissonKernel_pos_on_sphere x hx y).le
          rw [abs_mul, abs_of_nonneg hK0, mul_comm (ε / 2)]
          exact mul_le_mul_of_nonneg_left (hδg (not_le.mp hy)).le hK0
      _ ≤ ∫ y : UnitSphere3, (ε / 2) * TauCeti.ballPoissonKernel 3 x (y : E3) ∂volume.toSphere :=
          setIntegral_le_integral hK_int (ae_of_all _ fun y ↦
            mul_nonneg (half_pos hε).le (TauCeti.ballPoissonKernel_pos_on_sphere x hx y).le)
      _ = ε / 2 := by
          rw [integral_const_mul (ε / 2) (fun y : UnitSphere3 ↦ TauCeti.ballPoissonKernel 3 x y),
            TauCeti.integral_ballPoissonKernel (n := 3) (by decide) hx, mul_one]
  exact (abs_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le hxs hcompl).trans_eq (add_halves ε))

/-- Boundary attainment of `exactUnitBallSol m R f₁ w` on $\Gamma_1$. -/
theorem tendsto_exactUnitBallSol_of_mem_interiorBdry1 {m R : ℝ} {f₁ w : UnitSphere3 → ℝ}
    (hf₁ : ContinuousOn f₁ (extBdry1 m R)) (hw : ContinuousOn w (interiorBdry1 m R))
    (hw_bdd : ∃ M : ℝ, ∀ ξ ∈ interiorBdry1 m R, |w ξ| ≤ M)
    {ξ : UnitSphere3} (hξ : ξ ∈ interiorBdry1 m R) :
    Tendsto (exactUnitBallSol m R f₁ w) (𝓝[unitBall3] (ξ : E3)) (𝓝 (w ξ)) := by
  have hint := (integrable_spliceBoundary1_of_bounded hf₁ hw hw_bdd).1
  have hc : ContinuousAt (spliceBoundary1 m R f₁ w) ξ :=
    (hw.continuousAt ((isOpen_interiorBdry1 m R).mem_nhds hξ)).congr
      (Filter.eventually_of_mem ((isOpen_interiorBdry1 m R).mem_nhds hξ) fun ζ hζ ↦ by
        simp [spliceBoundary1_apply, hζ])
  have hres := tendsto_ballPoissonIntegral_of_continuousAt hint hc
  have hval : spliceBoundary1 m R f₁ w ξ = w ξ := by simp [spliceBoundary1_apply, hξ]
  rwa [hval] at hres

/-- Boundary attainment of `exactUnitBallSol m R f₁ w` on
$\partial B_1 \setminus \overline{\Gamma}_1$. -/
theorem tendsto_exactUnitBallSol_of_mem_compl_closedInteriorBdry1 {m R : ℝ}
    {f₁ w : UnitSphere3 → ℝ} (hf₁ : ContinuousOn f₁ (extBdry1 m R))
    (hw : ContinuousOn w (interiorBdry1 m R))
    (hw_bdd : ∃ M : ℝ, ∀ ξ ∈ interiorBdry1 m R, |w ξ| ≤ M)
    {ξ : UnitSphere3} (hξ : ξ ∈ (closedInteriorBdry1 m R)ᶜ) :
    Tendsto (exactUnitBallSol m R f₁ w) (𝓝[unitBall3] (ξ : E3)) (𝓝 (f₁ ξ)) := by
  have hint := (integrable_spliceBoundary1_of_bounded hf₁ hw hw_bdd).1
  have hopen : IsOpen (closedInteriorBdry1 m R)ᶜ := (isClosed_closedInteriorBdry1 m R).isOpen_compl
  have hsub : (closedInteriorBdry1 m R)ᶜ ⊆ extBdry1 m R := fun ζ hζ hm ↦
    hζ (interiorBdry1_subset_closedInteriorBdry1 m R hm)
  have hc : ContinuousAt (spliceBoundary1 m R f₁ w) ξ :=
    ((hf₁.mono hsub).continuousAt (hopen.mem_nhds hξ)).congr
      (Filter.eventually_of_mem (hopen.mem_nhds hξ) fun ζ hζ ↦ by
        have hnot : ζ ∉ interiorBdry1 m R := fun hm ↦
          hζ (interiorBdry1_subset_closedInteriorBdry1 m R hm)
        simp [spliceBoundary1_apply, hnot])
  have hres := tendsto_ballPoissonIntegral_of_continuousAt hint hc
  have hnot : ξ ∉ interiorBdry1 m R := fun hm ↦
    hξ (interiorBdry1_subset_closedInteriorBdry1 m R hm)
  have hval : spliceBoundary1 m R f₁ w ξ = f₁ ξ := by simp [spliceBoundary1_apply, hnot]
  rwa [hval] at hres

/-- The 3D Poisson integral on the second ball $B_2 = B_R(m, 0, 0)$, defined for `0 < R` by
rescaling boundary data `g : sphere2 m R → ℝ` to the unit sphere via `sphere2Equiv`. -/
def ball2PoissonIntegral (m R : ℝ) (hR : 0 < R) (g : sphere2 m R → ℝ) (y : E3) : ℝ :=
  TauCeti.ballPoissonIntegral (fun ξ : UnitSphere3 ↦ g (sphere2Equiv m R hR ξ)) (ball2Inv m R y)

lemma ball2PoissonIntegral_def (m R : ℝ) (hR : 0 < R) (g : sphere2 m R → ℝ) (y : E3) :
    ball2PoissonIntegral m R hR g y =
      TauCeti.ballPoissonIntegral (fun ξ : UnitSphere3 ↦ g (sphere2Equiv m R hR ξ))
        (ball2Inv m R y) := rfl

@[simp, grind =]
lemma ball2PoissonIntegral_apply (m R : ℝ) (hR : 0 < R) (g : sphere2 m R → ℝ) (y : E3) :
    ball2PoissonIntegral m R hR g y =
      TauCeti.ballPoissonIntegral (fun ξ : UnitSphere3 ↦ g (sphere2Equiv m R hR ξ))
        (ball2Inv m R y) := rfl

/-- `ball2PoissonIntegral m R hR g` is harmonic throughout the second ball `ball2 m R`. -/
theorem harmonicOnNhd_ball2PoissonIntegral (m R : ℝ) (hR : 0 < R) (g : sphere2 m R → ℝ) :
    InnerProductSpace.HarmonicOnNhd (ball2PoissonIntegral m R hR g) (ball2 m R) := by
  rw [ball2_def, ← TauCeti.harmonicOnNhd_comp_const_add_smul_ball_iff (ball2Center m) hR]
  have hcomp : (fun y : E3 ↦ ball2PoissonIntegral m R hR g (ball2Center m + R • y)) =
      TauCeti.ballPoissonIntegral (fun ξ : UnitSphere3 ↦ g (sphere2Equiv m R hR ξ)) := by
    ext y; rw [ball2PoissonIntegral_apply, ← ball2Map_apply, ball2Inv_ball2Map hR.ne']
  rw [hcomp, ← unitBall3_def]
  exact harmonicOnNhd_ballPoissonIntegral_unitBall3 _

/-- Local boundary attainment of `ball2PoissonIntegral` at any point of continuity of an
integrable boundary datum on `sphere2 m R`. -/
theorem tendsto_ball2PoissonIntegral_of_continuousAt {m R : ℝ} (hR : 0 < R)
    {g : sphere2 m R → ℝ}
    (hg_int : Integrable (fun ξ : UnitSphere3 ↦ g (sphere2Equiv m R hR ξ)) sphereMeasure3)
    {η : sphere2 m R} (hη : ContinuousAt g η) :
    Tendsto (ball2PoissonIntegral m R hR g) (𝓝[ball2 m R] (η : E3)) (𝓝 (g η)) := by
  let g₀ : UnitSphere3 → ℝ := fun ξ ↦ g (sphere2Equiv m R hR ξ)
  let z₀ : UnitSphere3 := (sphere2Equiv m R hR).symm η
  have heq : sphere2Equiv m R hR z₀ = η := (sphere2Equiv m R hR).apply_symm_apply η
  have hz₀ : ContinuousAt g₀ z₀ :=
    (heq ▸ hη).comp (sphere2Equiv m R hR).continuous.continuousAt
  have ht1 : Tendsto (TauCeti.ballPoissonIntegral g₀) (𝓝[unitBall3] (z₀ : E3)) (𝓝 (g η)) := by
    have hg₀z : g₀ z₀ = g η := congrArg g heq
    rw [← hg₀z]
    exact tendsto_ballPoissonIntegral_of_continuousAt hg_int hz₀
  have ht_inv : Tendsto (ball2Inv m R) (𝓝[ball2 m R] (η : E3)) (𝓝[unitBall3] (z₀ : E3)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (ball2Inv m R) (η : E3) := by
        have hfun : ball2Inv m R = fun y : E3 ↦ R⁻¹ • (y - ball2Center m) :=
          funext (ball2Inv_apply m R)
        rw [hfun]; fun_prop
      exact (hc.tendsto.mono_left nhdsWithin_le_nhds).mono_right
        (by rw [coe_sphere2Equiv_symm_apply])
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (ball2Inv_mem_unitBall3_iff hR y).mpr hy
  exact ht1.comp ht_inv

/-- Boundary attainment of `ball2PoissonIntegral` for continuous boundary data on `sphere2 m R`. -/
theorem tendsto_ball2PoissonIntegral {m R : ℝ} (hR : 0 < R) {g : sphere2 m R → ℝ}
    (hg : Continuous g) (η : sphere2 m R) :
    Tendsto (ball2PoissonIntegral m R hR g) (𝓝[ball2 m R] (η : E3)) (𝓝 (g η)) := by
  have hg₀ : Continuous (fun ξ : UnitSphere3 ↦ g (sphere2Equiv m R hR ξ)) :=
    hg.comp (sphere2Equiv m R hR).continuous
  exact tendsto_ball2PoissonIntegral_of_continuousAt hR
    (isPiecewiseContOnSphere_of_continuous hg₀ ∅).integrable hg.continuousAt

/-- Maximum principle on `ball2 m R` for `ball2PoissonIntegral` of continuous boundary data. -/
theorem ball2PoissonIntegral_mem_Icc_of_continuous {m R : ℝ} (hR : 0 < R) {g : sphere2 m R → ℝ}
    (hg : Continuous g) {y : E3} (hy : y ∈ ball2 m R) :
    ball2PoissonIntegral m R hR g y ∈ Set.Icc (sInf (Set.range g)) (sSup (Set.range g)) := by
  have hg₀ : Continuous (fun ξ : UnitSphere3 ↦ g (sphere2Equiv m R hR ξ)) :=
    hg.comp (sphere2Equiv m R hR).continuous
  have hrange : Set.range (fun ξ : UnitSphere3 ↦ g (sphere2Equiv m R hR ξ)) = Set.range g := by
    ext r; simp only [Set.mem_range]
    exact ⟨fun ⟨ξ, hξ⟩ ↦ ⟨sphere2Equiv m R hR ξ, hξ⟩,
      fun ⟨η, hη⟩ ↦ ⟨(sphere2Equiv m R hR).symm η, by simpa using hη⟩⟩
  rw [ball2PoissonIntegral_apply, ← hrange]
  exact ballPoissonIntegral_mem_Icc_of_continuous hg₀
    ((mem_unitBall3_iff _).mp ((ball2Inv_mem_unitBall3_iff hR y).mpr hy))

/-- The exact local Dirichlet solver $\Delta_2^{-1}(f_2, w)$ on the second ball $B_2$. -/
def exactBall2Sol (m R : ℝ) (hR : 0 < R) (f₂ w : sphere2 m R → ℝ) (y : E3) : ℝ :=
  ball2PoissonIntegral m R hR (spliceBoundary2 m R f₂ w) y

lemma exactBall2Sol_def (m R : ℝ) (hR : 0 < R) (f₂ w : sphere2 m R → ℝ) (y : E3) :
    exactBall2Sol m R hR f₂ w y = ball2PoissonIntegral m R hR (spliceBoundary2 m R f₂ w) y := rfl

@[simp, grind =]
lemma exactBall2Sol_apply (m R : ℝ) (hR : 0 < R) (f₂ w : sphere2 m R → ℝ) (y : E3) :
    exactBall2Sol m R hR f₂ w y = ball2PoissonIntegral m R hR (spliceBoundary2 m R f₂ w) y := rfl

/-- `exactBall2Sol m R hR f₂ w` is harmonic throughout the second ball `ball2 m R`. -/
theorem harmonicOnNhd_exactBall2Sol (m R : ℝ) (hR : 0 < R) (f₂ w : sphere2 m R → ℝ) :
    InnerProductSpace.HarmonicOnNhd (exactBall2Sol m R hR f₂ w) (ball2 m R) := by
  have hfun : exactBall2Sol m R hR f₂ w =
      ball2PoissonIntegral m R hR (spliceBoundary2 m R f₂ w) :=
    funext (exactBall2Sol_apply m R hR f₂ w)
  rw [hfun]; exact harmonicOnNhd_ball2PoissonIntegral m R hR _

/-- Boundary attainment of `exactBall2Sol` on $\Gamma_2$. -/
theorem tendsto_exactBall2Sol_of_mem_interiorBdry2Sphere {m R : ℝ} (hR : 0 < R)
    {f₂ w : sphere2 m R → ℝ} (hf₂ : ContinuousOn f₂ (extBdry2Sphere m R))
    (hw : ContinuousOn w (interiorBdry2Sphere m R))
    (hw_bdd : ∃ M : ℝ, ∀ η ∈ interiorBdry2Sphere m R, |w η| ≤ M)
    {η : sphere2 m R} (hη : η ∈ interiorBdry2Sphere m R) :
    Tendsto (exactBall2Sol m R hR f₂ w) (𝓝[ball2 m R] (η : E3)) (𝓝 (w η)) := by
  have hint := (integrable_spliceBoundary2_comp_of_bounded hR hf₂ hw hw_bdd).1
  have hc : ContinuousAt (spliceBoundary2 m R f₂ w) η :=
    (hw.continuousAt ((isOpen_interiorBdry2Sphere m R).mem_nhds hη)).congr
      (Filter.eventually_of_mem ((isOpen_interiorBdry2Sphere m R).mem_nhds hη) fun ζ hζ ↦ by
        simp [spliceBoundary2_apply, hζ])
  have hres := tendsto_ball2PoissonIntegral_of_continuousAt hR hint hc
  have hval : spliceBoundary2 m R f₂ w η = w η := by simp [spliceBoundary2_apply, hη]
  rwa [hval] at hres

/-- Boundary attainment of `exactBall2Sol` on
$\partial B_2 \setminus \overline{\Gamma}_2$. -/
theorem tendsto_exactBall2Sol_of_mem_compl_closedInteriorBdry2Sphere {m R : ℝ} (hR : 0 < R)
    {f₂ w : sphere2 m R → ℝ} (hf₂ : ContinuousOn f₂ (extBdry2Sphere m R))
    (hw : ContinuousOn w (interiorBdry2Sphere m R))
    (hw_bdd : ∃ M : ℝ, ∀ η ∈ interiorBdry2Sphere m R, |w η| ≤ M)
    {η : sphere2 m R} (hη : η ∈ (closedInteriorBdry2Sphere m R)ᶜ) :
    Tendsto (exactBall2Sol m R hR f₂ w) (𝓝[ball2 m R] (η : E3)) (𝓝 (f₂ η)) := by
  have hint := (integrable_spliceBoundary2_comp_of_bounded hR hf₂ hw hw_bdd).1
  have hopen : IsOpen (closedInteriorBdry2Sphere m R)ᶜ :=
    (isClosed_closedInteriorBdry2Sphere m R).isOpen_compl
  have hsub : (closedInteriorBdry2Sphere m R)ᶜ ⊆ extBdry2Sphere m R := fun ζ hζ hm ↦
    hζ (interiorBdry2Sphere_subset_closedInteriorBdry2Sphere m R hm)
  have hc : ContinuousAt (spliceBoundary2 m R f₂ w) η :=
    ((hf₂.mono hsub).continuousAt (hopen.mem_nhds hη)).congr
      (Filter.eventually_of_mem (hopen.mem_nhds hη) fun ζ hζ ↦ by
        have hnot : ζ ∉ interiorBdry2Sphere m R := fun hm ↦
          hζ (interiorBdry2Sphere_subset_closedInteriorBdry2Sphere m R hm)
        simp [spliceBoundary2_apply, hnot])
  have hres := tendsto_ball2PoissonIntegral_of_continuousAt hR hint hc
  have hnot : η ∉ interiorBdry2Sphere m R := fun hm ↦
    hη (interiorBdry2Sphere_subset_closedInteriorBdry2Sphere m R hm)
  have hval : spliceBoundary2 m R f₂ w η = f₂ η := by simp [spliceBoundary2_apply, hnot]
  rwa [hval] at hres

/-! ### Section 3: Exact Dirichlet-to-Dirichlet Maps and Classical Schwarz Iteration -/

/-- Exact Dirichlet-to-Dirichlet operator $\Lambda_1 w = \Delta_1^{-1}(0, w)$ evaluated at points
of $\mathbb{R}^3$. -/
def exactD2D1 (m R : ℝ) (w : UnitSphere3 → ℝ) (y : E3) : ℝ := exactUnitBallSol m R 0 w y

lemma exactD2D1_def (m R : ℝ) (w : UnitSphere3 → ℝ) (y : E3) :
    exactD2D1 m R w y = exactUnitBallSol m R 0 w y := rfl

@[simp, grind =]
lemma exactD2D1_apply (m R : ℝ) (w : UnitSphere3 → ℝ) (y : E3) :
    exactD2D1 m R w y = exactUnitBallSol m R 0 w y := rfl

/-- Exact Dirichlet-to-Dirichlet operator $\Lambda_2 w = \Delta_2^{-1}(0, w)$ evaluated at points
of $\mathbb{R}^3$. -/
def exactD2D2 (m R : ℝ) (hR : 0 < R) (w : sphere2 m R → ℝ) (x : E3) : ℝ :=
  exactBall2Sol m R hR 0 w x

lemma exactD2D2_def (m R : ℝ) (hR : 0 < R) (w : sphere2 m R → ℝ) (x : E3) :
    exactD2D2 m R hR w x = exactBall2Sol m R hR 0 w x := rfl

@[simp, grind =]
lemma exactD2D2_apply (m R : ℝ) (hR : 0 < R) (w : sphere2 m R → ℝ) (x : E3) :
    exactD2D2 m R hR w x = exactBall2Sol m R hR 0 w x := rfl

/-- Exact Dirichlet-to-Dirichlet operator $\Lambda_1$ on $C(\overline{\Gamma}_1, \mathbb{R})$. -/
def exactD2D1Cont {m R : ℝ} (w : C(closedInteriorBdry1 m R, ℝ)) (y : E3) : ℝ :=
  TauCeti.ballPoissonIntegral (zeroExtendClosed1Cont w) y

lemma exactD2D1Cont_def {m R : ℝ} (w : C(closedInteriorBdry1 m R, ℝ)) (y : E3) :
    exactD2D1Cont w y = TauCeti.ballPoissonIntegral (zeroExtendClosed1Cont w) y := rfl

@[simp, grind =]
lemma exactD2D1Cont_apply {m R : ℝ} (w : C(closedInteriorBdry1 m R, ℝ)) (y : E3) :
    exactD2D1Cont w y = TauCeti.ballPoissonIntegral (zeroExtendClosed1Cont w) y := rfl

/-- Under `IsOverlappingBalls m R`, `exactD2D1` agrees with the Poisson integral of
`zeroExtendClosed1 m R w` because $\partial\Gamma_1$ has surface measure zero. -/
theorem exactD2D1_eq_ballPoissonIntegral_zeroExtendClosed1 {m R : ℝ}
    (h : IsOverlappingBalls m R) (w : UnitSphere3 → ℝ) (y : E3) :
    exactD2D1 m R w y = TauCeti.ballPoissonIntegral (zeroExtendClosed1 m R w) y := by
  rw [exactD2D1_apply, exactUnitBallSol_apply, TauCeti.ballPoissonIntegral_def,
    TauCeti.ballPoissonIntegral_def]
  refine integral_congr_ae ?_
  have hnull : sphereMeasure3 (frontier (interiorBdry1 m R)) = 0 :=
    sphereMeasure3_frontier_interiorBdry1 h
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (by rwa [← sphereMeasure3_def])] with ξ hξ
  rw [frontier_interiorBdry1 h] at hξ
  by_cases hmem : ξ ∈ interiorBdry1 m R
  · have hcl : ξ ∈ closedInteriorBdry1 m R := interiorBdry1_subset_closedInteriorBdry1 m R hmem
    simp [spliceBoundary1_apply, zeroExtendClosed1_apply, hmem, hcl]
  · have hnot_cl : ξ ∉ closedInteriorBdry1 m R := fun hcl ↦ hξ ⟨hcl, hmem⟩
    simp [spliceBoundary1_apply, zeroExtendClosed1_apply, hmem, hnot_cl]

/-- Under `IsOverlappingBalls m R`, `exactD2D1Cont w y` agrees with `exactD2D1 m R` applied to
`zeroExtendClosed1Cont w`. -/
theorem exactD2D1Cont_eq_exactD2D1 {m R : ℝ} (h : IsOverlappingBalls m R)
    (w : C(closedInteriorBdry1 m R, ℝ)) (y : E3) :
    exactD2D1Cont w y = exactD2D1 m R (zeroExtendClosed1Cont w) y := by
  rw [exactD2D1_eq_ballPoissonIntegral_zeroExtendClosed1 h, exactD2D1Cont_apply]
  congr 1; ext ξ
  by_cases hξ : ξ ∈ closedInteriorBdry1 m R <;> simp [zeroExtendClosed1_apply, hξ]

/-- Linearity decomposition $\Delta_1^{-1}(f_1, w) = \Lambda_1 w + \Delta_1^{-1}(f_1, 0)$. -/
theorem exactUnitBallSol_eq_exactD2D1_add_homogeneous (m R : ℝ) {f₁ w : UnitSphere3 → ℝ}
    (hf₁ : Integrable (spliceBoundary1 m R f₁ 0) sphereMeasure3)
    (hw : Integrable (spliceBoundary1 m R 0 w) sphereMeasure3) (y : E3) :
    exactUnitBallSol m R f₁ w y = exactD2D1 m R w y + exactUnitBallSol m R f₁ 0 y := by
  have hsplit : spliceBoundary1 m R f₁ w = spliceBoundary1 m R 0 w + spliceBoundary1 m R f₁ 0 := by
    ext ξ; by_cases hξ : ξ ∈ interiorBdry1 m R <;>
      simp only [Pi.add_apply, spliceBoundary1_apply, hξ, ↓reduceIte, Pi.zero_apply,
        add_zero, zero_add]
  rw [exactUnitBallSol_apply, exactD2D1_apply, exactUnitBallSol_apply, hsplit]
  rw [sphereMeasure3_def] at hf₁ hw
  exact TauCeti.ballPoissonIntegral_add hw hf₁

/-- Linearity decomposition $\Delta_2^{-1}(f_2, w) = \Lambda_2 w + \Delta_2^{-1}(f_2, 0)$. -/
theorem exactBall2Sol_eq_exactD2D2_add_homogeneous (m R : ℝ) (hR : 0 < R)
    {f₂ w : sphere2 m R → ℝ}
    (hf₂ : Integrable (fun ξ : UnitSphere3 ↦
      spliceBoundary2 m R f₂ 0 (sphere2Equiv m R hR ξ)) sphereMeasure3)
    (hw : Integrable (fun ξ : UnitSphere3 ↦
      spliceBoundary2 m R 0 w (sphere2Equiv m R hR ξ)) sphereMeasure3)
    (x : E3) :
    exactBall2Sol m R hR f₂ w x = exactD2D2 m R hR w x + exactBall2Sol m R hR f₂ 0 x := by
  have hsplit : (fun ξ : UnitSphere3 ↦ spliceBoundary2 m R f₂ w (sphere2Equiv m R hR ξ)) =
      (fun ξ : UnitSphere3 ↦ spliceBoundary2 m R 0 w (sphere2Equiv m R hR ξ)) +
      (fun ξ : UnitSphere3 ↦ spliceBoundary2 m R f₂ 0 (sphere2Equiv m R hR ξ)) := by
    ext ξ; by_cases hξ : sphere2Equiv m R hR ξ ∈ interiorBdry2Sphere m R <;>
      simp only [Pi.add_apply, spliceBoundary2_apply, hξ, ↓reduceIte, Pi.zero_apply,
        add_zero, zero_add]
  simp only [exactBall2Sol_apply, exactD2D2_apply, ball2PoissonIntegral_apply, hsplit]
  rw [sphereMeasure3_def] at hf₂ hw
  exact TauCeti.ballPoissonIntegral_add hw hf₂

private lemma abs_ballPoissonIntegral_le_of_bound {g : UnitSphere3 → ℝ}
    (hg_int : Integrable g sphereMeasure3) {M : ℝ}
    (hM : ∀ ξ : UnitSphere3, |g ξ| ≤ M) {x : E3} (hx : ‖x‖ < 1) :
    |TauCeti.ballPoissonIntegral g x| ≤ M := by
  rw [sphereMeasure3_def] at hg_int
  rw [abs_le]
  exact ⟨(TauCeti.ballPoissonIntegral_const (n := 3) (by decide) hx (-M)).symm.trans_le
      (TauCeti.ballPoissonIntegral_mono (integrable_const _) hg_int
        (fun ξ ↦ neg_le_of_abs_le (hM ξ)) hx),
    (TauCeti.ballPoissonIntegral_mono hg_int (integrable_const _)
        (fun ξ ↦ le_of_abs_le (hM ξ)) hx).trans_eq
      (TauCeti.ballPoissonIntegral_const (n := 3) (by decide) hx M)⟩

/-- Positivity of `exactD2D1` on `unitBall3` for data nonnegative on `interiorBdry1 m R`. -/
theorem exactD2D1_nonneg_of_nonneg (m R : ℝ) {w : UnitSphere3 → ℝ}
    (hw : ∀ ξ ∈ interiorBdry1 m R, 0 ≤ w ξ) {y : E3} (hy : y ∈ unitBall3) :
    0 ≤ exactD2D1 m R w y := by
  rw [exactD2D1_apply, exactUnitBallSol_apply]
  refine TauCeti.ballPoissonIntegral_nonneg (fun ξ ↦ ?_) ((mem_unitBall3_iff y).mp hy)
  by_cases hξ : ξ ∈ interiorBdry1 m R <;> simp [spliceBoundary1_apply, hξ, hw]

/-- Under `IsOverlappingBalls m R`, `exactD2D1 m R (fun _ ↦ 1) y` lies strictly in $(0, 1)$ for
every $y \in B_1$. -/
theorem exactD2D1_one_mem_Ioo_of_mem_unitBall3 {m R : ℝ} (h : IsOverlappingBalls m R)
    {y : E3} (hy : y ∈ unitBall3) :
    exactD2D1 m R (fun _ ↦ 1) y ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨hm, hR, _, _⟩ := (isOverlappingBalls_iff m R).mp h
  have hy' : ‖y‖ < 1 := (mem_unitBall3_iff y).mp hy
  let ind₁ : UnitSphere3 → ℝ := (interiorBdry1 m R).indicator (fun _ ↦ 1)
  let ind₂ : UnitSphere3 → ℝ := (interiorBdry1 m R)ᶜ.indicator (fun _ ↦ 1)
  have h1 : spliceBoundary1 m R 0 (fun _ ↦ 1) = ind₁ := by
    ext ξ; by_cases hξ : ξ ∈ interiorBdry1 m R <;> simp [ind₁, spliceBoundary1_apply, hξ]
  have h2 : spliceBoundary1 m R (fun _ ↦ 1) 0 = ind₂ := by
    ext ξ; by_cases hξ : ξ ∈ interiorBdry1 m R <;> simp [ind₂, spliceBoundary1_apply, hξ]
  have hint1 : Integrable ind₁ sphereMeasure3 :=
    (integrable_const (1 : ℝ)).indicator (isOpen_interiorBdry1 m R).measurableSet
  have hint2 : Integrable ind₂ sphereMeasure3 :=
    (integrable_const (1 : ℝ)).indicator (isOpen_interiorBdry1 m R).isClosed_compl.measurableSet
  have hpos1 : 0 < exactD2D1 m R (fun _ ↦ 1) y := by
    rw [exactD2D1_apply, exactUnitBallSol_apply, h1, TauCeti.ballPoissonIntegral_def,
      ← sphereMeasure3_def]
    refine (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun ξ ↦ mul_nonneg
      (ballPoissonKernel_nonneg_of_norm_lt_one hy' ξ)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ξ)) ?_).mpr ?_
    · rw [sphereMeasure3_def]
      exact TauCeti.integrable_ballPoissonKernel_mul (by rwa [← sphereMeasure3_def])
    · have hsupp : Function.support (fun ξ : UnitSphere3 ↦
          TauCeti.ballPoissonKernel 3 y ξ * ind₁ ξ) = interiorBdry1 m R := by
        ext ξ; rw [Function.mem_support, mul_ne_zero_iff]
        have hK := (TauCeti.ballPoissonKernel_pos_on_sphere y hy' ξ).ne'
        by_cases hξ : ξ ∈ interiorBdry1 m R <;> simp [ind₁, hK, hξ]
      rw [hsupp, interiorBdry1_eq_openSphericalCap hm hR]
      exact sphereMeasure3_openSphericalCap_pos eastUnit3 (overlapThreshold1_mem_Ioo h).2
  have hpos2 : 0 < exactUnitBallSol m R (fun _ ↦ 1) 0 y := by
    rw [exactUnitBallSol_apply, h2, TauCeti.ballPoissonIntegral_def, ← sphereMeasure3_def]
    refine (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun ξ ↦ mul_nonneg
      (ballPoissonKernel_nonneg_of_norm_lt_one hy' ξ)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ξ)) ?_).mpr ?_
    · rw [sphereMeasure3_def]
      exact TauCeti.integrable_ballPoissonKernel_mul (by rwa [← sphereMeasure3_def])
    · have hsupp : Function.support (fun ξ : UnitSphere3 ↦
          TauCeti.ballPoissonKernel 3 y ξ * ind₂ ξ) = (interiorBdry1 m R)ᶜ := by
        ext ξ; rw [Function.mem_support, mul_ne_zero_iff]
        have hK := (TauCeti.ballPoissonKernel_pos_on_sphere y hy' ξ).ne'
        by_cases hξ : ξ ∈ interiorBdry1 m R <;> simp [ind₂, hK, hξ]
      have hsub : (closedInteriorBdry1 m R)ᶜ ⊆ (interiorBdry1 m R)ᶜ := fun ξ hξ hm ↦
        hξ (interiorBdry1_subset_closedInteriorBdry1 m R hm)
      have hcap : (closedInteriorBdry1 m R)ᶜ =
          Metric.openSphericalCap (-(eastUnit3 : E3)) (-overlapThreshold1 m R) := by
        rw [closedInteriorBdry1_eq_closedSphericalCap hm hR, Metric.compl_closedSphericalCap]
      rw [hsupp]
      refine (lt_of_lt_of_le ?_ (measure_mono hsub))
      rw [hcap, ← coe_neg_sphere eastUnit3]
      exact sphereMeasure3_openSphericalCap_pos (-eastUnit3)
        (neg_lt_iff_pos_add.mpr (by linarith [(overlapThreshold1_mem_Ioo h).1]))
  have hsum : exactD2D1 m R (fun _ ↦ 1) y + exactUnitBallSol m R (fun _ ↦ 1) 0 y = 1 := by
    rw [← exactUnitBallSol_eq_exactD2D1_add_homogeneous m R (by rwa [h2]) (by rwa [h1]) y,
      exactUnitBallSol_apply]
    have hconst : spliceBoundary1 m R (fun _ ↦ 1) (fun _ ↦ 1) = fun _ ↦ 1 := by
      ext ξ; by_cases hξ : ξ ∈ interiorBdry1 m R <;> simp [spliceBoundary1_apply, hξ]
    rw [hconst, TauCeti.ballPoissonIntegral_const (n := 3) (by decide) hy' 1]
  exact ⟨hpos1, by linarith⟩

/-- Contraction-weight maximum bound for `exactD2D1` on `unitBall3`:
$|\Lambda_1 w(y)| \le M \cdot (\Lambda_1 1)(y)$ for all $y \in B_1$. -/
theorem abs_exactD2D1_le_mul_one_of_mem_unitBall3 (m R : ℝ) {w : UnitSphere3 → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ ξ ∈ interiorBdry1 m R, |w ξ| ≤ M) {y : E3} (hy : y ∈ unitBall3) :
    |exactD2D1 m R w y| ≤ M * exactD2D1 m R (fun _ ↦ 1) y := by
  have hy' : ‖y‖ < 1 := (mem_unitBall3_iff y).mp hy
  by_cases hw_int : Integrable (spliceBoundary1 m R 0 w) sphereMeasure3
  · have h1_int : Integrable (spliceBoundary1 m R 0 (fun _ ↦ 1)) sphereMeasure3 := by
      have h1 : spliceBoundary1 m R 0 (fun _ ↦ 1) = (interiorBdry1 m R).indicator (fun _ ↦ 1) := by
        ext ξ; by_cases hξ : ξ ∈ interiorBdry1 m R <;> simp [spliceBoundary1_apply, hξ]
      rw [h1]; exact (integrable_const (1 : ℝ)).indicator (isOpen_interiorBdry1 m R).measurableSet
    rw [sphereMeasure3_def] at hw_int h1_int
    rw [exactD2D1_apply, exactUnitBallSol_apply, exactD2D1_apply, exactUnitBallSol_apply,
      abs_le]
    refine ⟨?_, ?_⟩
    · have hlo : (-M) • spliceBoundary1 m R 0 (fun _ ↦ 1) ≤ spliceBoundary1 m R 0 w := fun ξ ↦ by
        by_cases hξ : ξ ∈ interiorBdry1 m R
        · simp only [Pi.smul_apply, spliceBoundary1_apply, hξ, ↓reduceIte, smul_eq_mul, mul_one]
          exact neg_le_of_abs_le (hM ξ hξ)
        · simp [spliceBoundary1_apply, hξ]
      have hmono := TauCeti.ballPoissonIntegral_mono (h1_int.smul (-M)) hw_int hlo hy'
      rwa [TauCeti.ballPoissonIntegral_smul (-M) _ y, smul_eq_mul, neg_mul] at hmono
    · have hhi : spliceBoundary1 m R 0 w ≤ M • spliceBoundary1 m R 0 (fun _ ↦ 1) := fun ξ ↦ by
        by_cases hξ : ξ ∈ interiorBdry1 m R
        · simp only [spliceBoundary1_apply, hξ, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_one]
          exact le_of_abs_le (hM ξ hξ)
        · simp [spliceBoundary1_apply, hξ]
      exact (TauCeti.ballPoissonIntegral_mono hw_int (h1_int.smul M) hhi hy').trans_eq
        ((TauCeti.ballPoissonIntegral_smul M _ y).trans (smul_eq_mul M _))
  · rw [sphereMeasure3_def] at hw_int
    rw [exactD2D1_apply, exactUnitBallSol_apply,
      TauCeti.ballPoissonIntegral_eq_zero_of_not_integrable hw_int, abs_zero]
    exact mul_nonneg hM0 (exactD2D1_nonneg_of_nonneg m R (fun _ _ ↦ zero_le_one) hy)

/-- Maximum bound for `exactD2D1` on `unitBall3`: if `|w| ≤ M` on $\Gamma_1$, then
$|\Lambda_1 w(y)| \le M$ for all $y \in B_1$. -/
theorem abs_exactD2D1_le_of_mem_unitBall3 (m R : ℝ) {w : UnitSphere3 → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ ξ ∈ interiorBdry1 m R, |w ξ| ≤ M) {y : E3} (hy : y ∈ unitBall3) :
    |exactD2D1 m R w y| ≤ M := by
  have h1_int : Integrable (spliceBoundary1 m R 0 (fun _ ↦ 1)) sphereMeasure3 := by
    have h1 : spliceBoundary1 m R 0 (fun _ ↦ 1) = (interiorBdry1 m R).indicator (fun _ ↦ 1) := by
      ext ξ; by_cases hξ : ξ ∈ interiorBdry1 m R <;> simp [spliceBoundary1_apply, hξ]
    rw [h1]; exact (integrable_const (1 : ℝ)).indicator (isOpen_interiorBdry1 m R).measurableSet
  have h1le : exactD2D1 m R (fun _ ↦ 1) y ≤ 1 := by
    rw [exactD2D1_apply, exactUnitBallSol_apply]
    exact (abs_le.mp (abs_ballPoissonIntegral_le_of_bound h1_int (fun ξ ↦ by
      by_cases hξ : ξ ∈ interiorBdry1 m R <;> simp [spliceBoundary1_apply, hξ])
      ((mem_unitBall3_iff y).mp hy))).2
  exact (abs_exactD2D1_le_mul_one_of_mem_unitBall3 m R hM0 hM hy).trans
    (mul_le_of_le_one_right hM0 h1le)

/-- Uniform norm bound for `exactD2D1Cont`: $|\Lambda_1 w(y)| \le \|w\|$ for all
$w \in C(\overline{\Gamma}_1, \mathbb{R})$ and $y \in B_1$. -/
theorem abs_exactD2D1Cont_le_norm_of_mem_unitBall3 {m R : ℝ}
    (w : C(closedInteriorBdry1 m R, ℝ)) {y : E3} (hy : y ∈ unitBall3) :
    |exactD2D1Cont w y| ≤ ‖w‖ := by
  rw [exactD2D1Cont_apply]
  refine abs_ballPoissonIntegral_le_of_bound (integrable_zeroExtendClosed1Cont w) (fun ξ ↦ ?_)
    ((mem_unitBall3_iff y).mp hy)
  by_cases hξ : ξ ∈ closedInteriorBdry1 m R
  · simp only [zeroExtendClosed1Cont_apply, hξ, ↓reduceDIte]
    exact (Real.norm_eq_abs _).symm.trans_le (ContinuousMap.norm_coe_le_norm w ⟨ξ, hξ⟩)
  · simp [zeroExtendClosed1Cont_apply, hξ, norm_nonneg]

/-- Strict pointwise contraction bound for `exactD2D1` on `unitBall3` when $M > 0$ and
`IsOverlappingBalls m R`: $|\Lambda_1 w(y)| < M$ for every $y \in B_1$. -/
theorem abs_exactD2D1_lt_of_mem_unitBall3 {m R : ℝ} (h : IsOverlappingBalls m R)
    {w : UnitSphere3 → ℝ} {M : ℝ} (hM0 : 0 < M)
    (hM : ∀ ξ ∈ interiorBdry1 m R, |w ξ| ≤ M) {y : E3} (hy : y ∈ unitBall3) :
    |exactD2D1 m R w y| < M :=
  (abs_exactD2D1_le_mul_one_of_mem_unitBall3 m R hM0.le hM hy).trans_lt
    ((mul_lt_iff_lt_one_right hM0).mpr (exactD2D1_one_mem_Ioo_of_mem_unitBall3 h hy).2)

/-- Maximum bound for `exactD2D2` on `ball2 m R`: if `|w| ≤ M` on `interiorBdry2Sphere m R`, then
$|\Lambda_2 w(x)| \le M$ for all $x \in B_2$. -/
theorem abs_exactD2D2_le_of_mem_ball2 (m R : ℝ) (hR : 0 < R) {w : sphere2 m R → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ η ∈ interiorBdry2Sphere m R, |w η| ≤ M) {x : E3}
    (hx : x ∈ ball2 m R) :
    |exactD2D2 m R hR w x| ≤ M := by
  let g : UnitSphere3 → ℝ := fun ξ ↦ spliceBoundary2 m R 0 w (sphere2Equiv m R hR ξ)
  have hx' : ‖ball2Inv m R x‖ < 1 :=
    (mem_unitBall3_iff _).mp ((ball2Inv_mem_unitBall3_iff hR x).mpr hx)
  rw [exactD2D2_apply, exactBall2Sol_apply, ball2PoissonIntegral_apply]
  change |TauCeti.ballPoissonIntegral g (ball2Inv m R x)| ≤ M
  by_cases hg_int : Integrable g sphereMeasure3
  · exact abs_ballPoissonIntegral_le_of_bound hg_int (fun ξ ↦ by
      dsimp only [g]
      by_cases hξ : sphere2Equiv m R hR ξ ∈ interiorBdry2Sphere m R
      · simp only [spliceBoundary2_apply, hξ, ↓reduceIte]; exact hM _ hξ
      · simp only [spliceBoundary2_apply, hξ, ↓reduceIte, Pi.zero_apply, abs_zero, hM0]) hx'
  · rw [sphereMeasure3_def] at hg_int
    rw [TauCeti.ballPoissonIntegral_eq_zero_of_not_integrable hg_int, abs_zero]
    exact hM0

/-- Coupled classical additive Schwarz iteration pair $(w_1^{(k)}, w_2^{(k)})$ on $(B_1, B_2)$. -/
def exactSchwarzIterPair (m R : ℝ) (hR : 0 < R)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) :
    ℕ → (E3 → ℝ) × (E3 → ℝ)
  | 0 => (w₁₀, w₂₀)
  | k + 1 =>
    let prev := exactSchwarzIterPair m R hR f₁ f₂ w₁₀ w₂₀ k
    (exactUnitBallSol m R f₁ (fun ξ : UnitSphere3 ↦ prev.2 (ξ : E3)),
     exactBall2Sol m R hR f₂ (fun η : sphere2 m R ↦ prev.1 (η : E3)))

@[simp, grind =]
lemma exactSchwarzIterPair_zero (m R : ℝ) (hR : 0 < R)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) :
    exactSchwarzIterPair m R hR f₁ f₂ w₁₀ w₂₀ 0 = (w₁₀, w₂₀) := rfl

@[simp, grind =]
lemma exactSchwarzIterPair_succ (m R : ℝ) (hR : 0 < R)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) (k : ℕ) :
    exactSchwarzIterPair m R hR f₁ f₂ w₁₀ w₂₀ (k + 1) =
      (exactUnitBallSol m R f₁
          (fun ξ : UnitSphere3 ↦ (exactSchwarzIterPair m R hR f₁ f₂ w₁₀ w₂₀ k).2 (ξ : E3)),
       exactBall2Sol m R hR f₂
          (fun η : sphere2 m R ↦ (exactSchwarzIterPair m R hR f₁ f₂ w₁₀ w₂₀ k).1 (η : E3))) := rfl

/-- First-subdomain classical Schwarz iterate $w_1^{(k)}$ on $B_1$. -/
def exactSchwarzIter1 (m R : ℝ) (hR : 0 < R)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) (k : ℕ) : E3 → ℝ :=
  (exactSchwarzIterPair m R hR f₁ f₂ w₁₀ w₂₀ k).1

lemma exactSchwarzIter1_def (m R : ℝ) (hR : 0 < R)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) (k : ℕ) :
    exactSchwarzIter1 m R hR f₁ f₂ w₁₀ w₂₀ k =
      (exactSchwarzIterPair m R hR f₁ f₂ w₁₀ w₂₀ k).1 := rfl

@[simp, grind =]
lemma exactSchwarzIter1_zero (m R : ℝ) (hR : 0 < R)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) :
    exactSchwarzIter1 m R hR f₁ f₂ w₁₀ w₂₀ 0 = w₁₀ := rfl

/-- Second-subdomain classical Schwarz iterate $w_2^{(k)}$ on $B_2$. -/
def exactSchwarzIter2 (m R : ℝ) (hR : 0 < R)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) (k : ℕ) : E3 → ℝ :=
  (exactSchwarzIterPair m R hR f₁ f₂ w₁₀ w₂₀ k).2

lemma exactSchwarzIter2_def (m R : ℝ) (hR : 0 < R)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) (k : ℕ) :
    exactSchwarzIter2 m R hR f₁ f₂ w₁₀ w₂₀ k =
      (exactSchwarzIterPair m R hR f₁ f₂ w₁₀ w₂₀ k).2 := rfl

@[simp, grind =]
lemma exactSchwarzIter2_zero (m R : ℝ) (hR : 0 < R)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) :
    exactSchwarzIter2 m R hR f₁ f₂ w₁₀ w₂₀ 0 = w₂₀ := rfl

@[simp, grind =]
lemma exactSchwarzIter1_succ (m R : ℝ) (hR : 0 < R)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) (k : ℕ) :
    exactSchwarzIter1 m R hR f₁ f₂ w₁₀ w₂₀ (k + 1) =
      exactUnitBallSol m R f₁
        (fun ξ : UnitSphere3 ↦ exactSchwarzIter2 m R hR f₁ f₂ w₁₀ w₂₀ k (ξ : E3)) := rfl

@[simp, grind =]
lemma exactSchwarzIter2_succ (m R : ℝ) (hR : 0 < R)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) (k : ℕ) :
    exactSchwarzIter2 m R hR f₁ f₂ w₁₀ w₂₀ (k + 1) =
      exactBall2Sol m R hR f₂
        (fun η : sphere2 m R ↦ exactSchwarzIter1 m R hR f₁ f₂ w₁₀ w₂₀ k (η : E3)) := rfl

/-- PDE condition in `\eqref{eqn:exsch}`: for every $k \ge 1$, $w_1^{(k)}$ is harmonic on $B_1$. -/
theorem harmonicOnNhd_exactSchwarzIter1 (m R : ℝ) (hR : 0 < R)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) (k : ℕ) :
    InnerProductSpace.HarmonicOnNhd
      (exactSchwarzIter1 m R hR f₁ f₂ w₁₀ w₂₀ (k + 1)) unitBall3 := by
  rw [exactSchwarzIter1_succ]; exact harmonicOnNhd_exactUnitBallSol m R f₁ _

/-- PDE condition in `\eqref{eqn:exsch}`: for every $k \ge 1$, $w_2^{(k)}$ is harmonic on $B_2$. -/
theorem harmonicOnNhd_exactSchwarzIter2 (m R : ℝ) (hR : 0 < R)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) (k : ℕ) :
    InnerProductSpace.HarmonicOnNhd
      (exactSchwarzIter2 m R hR f₁ f₂ w₁₀ w₂₀ (k + 1)) (ball2 m R) := by
  rw [exactSchwarzIter2_succ]; exact harmonicOnNhd_exactBall2Sol m R hR f₂ _

private lemma exactSchwarzIter_regularity {m R : ℝ} (hR : 0 < R)
    {f₁ : UnitSphere3 → ℝ} {f₂ : sphere2 m R → ℝ} {w₁₀ w₂₀ : E3 → ℝ}
    (hf₁ : ContinuousOn f₁ (extBdry1 m R)) (hf₂ : ContinuousOn f₂ (extBdry2Sphere m R))
    (hw₁₀_cont : ContinuousOn (fun η : sphere2 m R ↦ w₁₀ (η : E3)) (interiorBdry2Sphere m R))
    (hw₁₀_bdd : ∃ M : ℝ, ∀ η ∈ interiorBdry2Sphere m R, |w₁₀ (η : E3)| ≤ M)
    (hw₂₀_cont : ContinuousOn (fun ξ : UnitSphere3 ↦ w₂₀ (ξ : E3)) (interiorBdry1 m R))
    (hw₂₀_bdd : ∃ M : ℝ, ∀ ξ ∈ interiorBdry1 m R, |w₂₀ (ξ : E3)| ≤ M) (k : ℕ) :
    (ContinuousOn (fun η : sphere2 m R ↦ exactSchwarzIter1 m R hR f₁ f₂ w₁₀ w₂₀ k (η : E3))
        (interiorBdry2Sphere m R) ∧
      ∃ M₁ : ℝ, ∀ η ∈ interiorBdry2Sphere m R,
        |exactSchwarzIter1 m R hR f₁ f₂ w₁₀ w₂₀ k (η : E3)| ≤ M₁) ∧
    (ContinuousOn (fun ξ : UnitSphere3 ↦ exactSchwarzIter2 m R hR f₁ f₂ w₁₀ w₂₀ k (ξ : E3))
        (interiorBdry1 m R) ∧
      ∃ M₂ : ℝ, ∀ ξ ∈ interiorBdry1 m R,
        |exactSchwarzIter2 m R hR f₁ f₂ w₁₀ w₂₀ k (ξ : E3)| ≤ M₂) := by
  induction k with
  | zero => exact ⟨⟨hw₁₀_cont, hw₁₀_bdd⟩, ⟨hw₂₀_cont, hw₂₀_bdd⟩⟩
  | succ k ih =>
    obtain ⟨⟨ih1_cont, ih1_bdd⟩, ⟨ih2_cont, ih2_bdd⟩⟩ := ih
    obtain ⟨hg1_int, M1, hM1⟩ := integrable_spliceBoundary1_of_bounded hf₁ ih2_cont ih2_bdd
    obtain ⟨hg2_int, M2, hM2⟩ := integrable_spliceBoundary2_comp_of_bounded hR hf₂ ih1_cont ih1_bdd
    refine ⟨⟨?_, ⟨max M1 0, fun η hη ↦ ?_⟩⟩, ⟨?_, ⟨max M2 0, fun ξ hξ ↦ ?_⟩⟩⟩
    · have hh := harmonicOnNhd_exactSchwarzIter1 m R hR f₁ f₂ w₁₀ w₂₀ k
      have hc : ContinuousOn (exactSchwarzIter1 m R hR f₁ f₂ w₁₀ w₂₀ (k + 1)) unitBall3 :=
        fun x hx ↦ (hh x hx).1.continuousAt.continuousWithinAt
      exact hc.comp continuous_subtype_val.continuousOn fun _ hη ↦ hη
    · rw [exactSchwarzIter1_succ, exactUnitBallSol_apply]
      exact abs_ballPoissonIntegral_le_of_bound hg1_int
        (fun ξ ↦ (hM1 ξ).trans (le_max_left _ _)) ((mem_unitBall3_iff _).mp hη)
    · have hh := harmonicOnNhd_exactSchwarzIter2 m R hR f₁ f₂ w₁₀ w₂₀ k
      have hc : ContinuousOn (exactSchwarzIter2 m R hR f₁ f₂ w₁₀ w₂₀ (k + 1)) (ball2 m R) :=
        fun x hx ↦ (hh x hx).1.continuousAt.continuousWithinAt
      exact hc.comp continuous_subtype_val.continuousOn fun _ hξ ↦ hξ
    · rw [exactSchwarzIter2_succ, exactBall2Sol_apply, ball2PoissonIntegral_apply]
      exact abs_ballPoissonIntegral_le_of_bound hg2_int
        (fun ζ ↦ (hM2 _).trans (le_max_left _ _))
        ((mem_unitBall3_iff _).mp ((ball2Inv_mem_unitBall3_iff hR (ξ : E3)).mpr hξ))

/-- Boundary conditions in `\eqref{eqn:exsch}` for `exactSchwarzIter1`: for every $k \ge 0$,
$w_1^{(k+1)}$ attains $w_2^{(k)}$ on $\Gamma_1$ and $f_1$ on
$\partial B_1 \setminus \overline{\Gamma}_1$. -/
theorem tendsto_exactSchwarzIter1_bdry {m R : ℝ} (hR : 0 < R)
    {f₁ : UnitSphere3 → ℝ} {f₂ : sphere2 m R → ℝ} {w₁₀ w₂₀ : E3 → ℝ}
    (hf₁ : ContinuousOn f₁ (extBdry1 m R)) (hf₂ : ContinuousOn f₂ (extBdry2Sphere m R))
    (hw₁₀_cont : ContinuousOn (fun η : sphere2 m R ↦ w₁₀ (η : E3)) (interiorBdry2Sphere m R))
    (hw₁₀_bdd : ∃ M : ℝ, ∀ η ∈ interiorBdry2Sphere m R, |w₁₀ (η : E3)| ≤ M)
    (hw₂₀_cont : ContinuousOn (fun ξ : UnitSphere3 ↦ w₂₀ (ξ : E3)) (interiorBdry1 m R))
    (hw₂₀_bdd : ∃ M : ℝ, ∀ ξ ∈ interiorBdry1 m R, |w₂₀ (ξ : E3)| ≤ M) (k : ℕ) :
    (∀ ξ ∈ interiorBdry1 m R,
      Tendsto (exactSchwarzIter1 m R hR f₁ f₂ w₁₀ w₂₀ (k + 1)) (𝓝[unitBall3] (ξ : E3))
        (𝓝 (exactSchwarzIter2 m R hR f₁ f₂ w₁₀ w₂₀ k (ξ : E3)))) ∧
    (∀ ξ ∈ (closedInteriorBdry1 m R)ᶜ,
      Tendsto (exactSchwarzIter1 m R hR f₁ f₂ w₁₀ w₂₀ (k + 1)) (𝓝[unitBall3] (ξ : E3))
        (𝓝 (f₁ ξ))) := by
  obtain ⟨_, h2_cont, h2_bdd⟩ :=
    exactSchwarzIter_regularity hR hf₁ hf₂ hw₁₀_cont hw₁₀_bdd hw₂₀_cont hw₂₀_bdd k
  rw [exactSchwarzIter1_succ]
  exact ⟨fun ξ hξ ↦ tendsto_exactUnitBallSol_of_mem_interiorBdry1 hf₁ h2_cont h2_bdd hξ,
    fun ξ hξ ↦ tendsto_exactUnitBallSol_of_mem_compl_closedInteriorBdry1 hf₁ h2_cont h2_bdd hξ⟩

/-- Boundary conditions in `\eqref{eqn:exsch}` for `exactSchwarzIter2`: for every $k \ge 0$,
$w_2^{(k+1)}$ attains $w_1^{(k)}$ on $\Gamma_2$ and $f_2$ on
$\partial B_2 \setminus \overline{\Gamma}_2$. -/
theorem tendsto_exactSchwarzIter2_bdry {m R : ℝ} (hR : 0 < R)
    {f₁ : UnitSphere3 → ℝ} {f₂ : sphere2 m R → ℝ} {w₁₀ w₂₀ : E3 → ℝ}
    (hf₁ : ContinuousOn f₁ (extBdry1 m R)) (hf₂ : ContinuousOn f₂ (extBdry2Sphere m R))
    (hw₁₀_cont : ContinuousOn (fun η : sphere2 m R ↦ w₁₀ (η : E3)) (interiorBdry2Sphere m R))
    (hw₁₀_bdd : ∃ M : ℝ, ∀ η ∈ interiorBdry2Sphere m R, |w₁₀ (η : E3)| ≤ M)
    (hw₂₀_cont : ContinuousOn (fun ξ : UnitSphere3 ↦ w₂₀ (ξ : E3)) (interiorBdry1 m R))
    (hw₂₀_bdd : ∃ M : ℝ, ∀ ξ ∈ interiorBdry1 m R, |w₂₀ (ξ : E3)| ≤ M) (k : ℕ) :
    (∀ η ∈ interiorBdry2Sphere m R,
      Tendsto (exactSchwarzIter2 m R hR f₁ f₂ w₁₀ w₂₀ (k + 1)) (𝓝[ball2 m R] (η : E3))
        (𝓝 (exactSchwarzIter1 m R hR f₁ f₂ w₁₀ w₂₀ k (η : E3)))) ∧
    (∀ η ∈ (closedInteriorBdry2Sphere m R)ᶜ,
      Tendsto (exactSchwarzIter2 m R hR f₁ f₂ w₁₀ w₂₀ (k + 1)) (𝓝[ball2 m R] (η : E3))
        (𝓝 (f₂ η))) := by
  obtain ⟨⟨h1_cont, h1_bdd⟩, _⟩ :=
    exactSchwarzIter_regularity hR hf₁ hf₂ hw₁₀_cont hw₁₀_bdd hw₂₀_cont hw₂₀_bdd k
  rw [exactSchwarzIter2_succ]
  exact ⟨fun η hη ↦ tendsto_exactBall2Sol_of_mem_interiorBdry2Sphere hR hf₂ h1_cont h1_bdd hη,
    fun η hη ↦
      tendsto_exactBall2Sol_of_mem_compl_closedInteriorBdry2Sphere hR hf₂ h1_cont h1_bdd hη⟩

/-- Trace identity `\eqref{eqn:ive}` for $w_1^{(k+1)}$:
$w_1^{(k+1)}(y) = \Delta_1^{-1}(f_1, w_2^{(k)}|_{\Gamma_1})(y)$ for all $y \in \mathbb{R}^3$
(in particular on $\Gamma_2$). -/
theorem exactSchwarzIter1_trace_eq (m R : ℝ) (hR : 0 < R)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) (k : ℕ) (y : E3) :
    exactSchwarzIter1 m R hR f₁ f₂ w₁₀ w₂₀ (k + 1) y =
      exactUnitBallSol m R f₁ (fun ξ : UnitSphere3 ↦ by
        classical exact if ξ ∈ interiorBdry1 m R then
          exactSchwarzIter2 m R hR f₁ f₂ w₁₀ w₂₀ k (ξ : E3) else 0) y := by
  classical
  have hsp : spliceBoundary1 m R f₁
        (fun ξ : UnitSphere3 ↦ exactSchwarzIter2 m R hR f₁ f₂ w₁₀ w₂₀ k (ξ : E3)) =
      spliceBoundary1 m R f₁ (fun ξ : UnitSphere3 ↦
        if ξ ∈ interiorBdry1 m R then
          exactSchwarzIter2 m R hR f₁ f₂ w₁₀ w₂₀ k (ξ : E3) else 0) := by
    ext ξ; by_cases hξ : ξ ∈ interiorBdry1 m R <;>
      simp only [spliceBoundary1_apply, hξ, ↓reduceIte]
  rw [exactSchwarzIter1_succ, exactUnitBallSol_apply, exactUnitBallSol_apply, hsp]

/-- Trace identity `\eqref{eqn:ive}` for $w_2^{(k+1)}$:
$w_2^{(k+1)}(\xi) = \Delta_2^{-1}(f_2, w_1^{(k)}|_{\Gamma_2})(\xi)$ for all $\xi \in \mathbb{S}^2$
(in particular on $\Gamma_1$). -/
theorem exactSchwarzIter2_trace_eq (m R : ℝ) (hR : 0 < R)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) (k : ℕ)
    (ξ : UnitSphere3) :
    exactSchwarzIter2 m R hR f₁ f₂ w₁₀ w₂₀ (k + 1) (ξ : E3) =
      exactBall2Sol m R hR f₂ (fun η : sphere2 m R ↦ by
        classical exact if η ∈ interiorBdry2Sphere m R then
          exactSchwarzIter1 m R hR f₁ f₂ w₁₀ w₂₀ k (η : E3) else 0) (ξ : E3) := by
  classical
  have hsp : spliceBoundary2 m R f₂
        (fun η : sphere2 m R ↦ exactSchwarzIter1 m R hR f₁ f₂ w₁₀ w₂₀ k (η : E3)) =
      spliceBoundary2 m R f₂ (fun η : sphere2 m R ↦
        if η ∈ interiorBdry2Sphere m R then
          exactSchwarzIter1 m R hR f₁ f₂ w₁₀ w₂₀ k (η : E3) else 0) := by
    ext η; by_cases hη : η ∈ interiorBdry2Sphere m R <;>
      simp only [spliceBoundary2_apply, hη, ↓reduceIte]
  rw [exactSchwarzIter2_succ, exactBall2Sol_apply, exactBall2Sol_apply, hsp]

/-- Operator-matrix first row `\eqref{eqn:ime}`:
$w_1^{(k+1)}(y) = (\Lambda_1 w_2^{(k)}|_{\Gamma_1})(y) + \Delta_1^{-1}(f_1, 0)(y)$. -/
theorem exactSchwarzIter1_eq_exactD2D1_add {m R : ℝ} (hR : 0 < R)
    {f₁ : UnitSphere3 → ℝ} {f₂ : sphere2 m R → ℝ} {w₁₀ w₂₀ : E3 → ℝ}
    (hf₁ : ContinuousOn f₁ (extBdry1 m R)) (hf₂ : ContinuousOn f₂ (extBdry2Sphere m R))
    (hw₁₀_cont : ContinuousOn (fun η : sphere2 m R ↦ w₁₀ (η : E3)) (interiorBdry2Sphere m R))
    (hw₁₀_bdd : ∃ M : ℝ, ∀ η ∈ interiorBdry2Sphere m R, |w₁₀ (η : E3)| ≤ M)
    (hw₂₀_cont : ContinuousOn (fun ξ : UnitSphere3 ↦ w₂₀ (ξ : E3)) (interiorBdry1 m R))
    (hw₂₀_bdd : ∃ M : ℝ, ∀ ξ ∈ interiorBdry1 m R, |w₂₀ (ξ : E3)| ≤ M)
    (k : ℕ) (y : E3) :
    exactSchwarzIter1 m R hR f₁ f₂ w₁₀ w₂₀ (k + 1) y =
      exactD2D1 m R
          (fun ξ : UnitSphere3 ↦ exactSchwarzIter2 m R hR f₁ f₂ w₁₀ w₂₀ k (ξ : E3)) y +
        exactUnitBallSol m R f₁ 0 y := by
  obtain ⟨_, h2_cont, h2_bdd⟩ :=
    exactSchwarzIter_regularity hR hf₁ hf₂ hw₁₀_cont hw₁₀_bdd hw₂₀_cont hw₂₀_bdd k
  have h1_int := (integrable_spliceBoundary1_of_bounded hf₁
    (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) _) ⟨0, fun _ _ ↦ by simp⟩).1
  have h2_int := (integrable_spliceBoundary1_of_bounded
    (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) _) h2_cont h2_bdd).1
  rw [exactSchwarzIter1_succ]
  exact exactUnitBallSol_eq_exactD2D1_add_homogeneous m R h1_int h2_int y

/-- Operator-matrix second row `\eqref{eqn:ime}`:
$w_2^{(k+1)}(x) = (\Lambda_2 w_1^{(k)}|_{\Gamma_2})(x) + \Delta_2^{-1}(f_2, 0)(x)$. -/
theorem exactSchwarzIter2_eq_exactD2D2_add {m R : ℝ} (hR : 0 < R)
    {f₁ : UnitSphere3 → ℝ} {f₂ : sphere2 m R → ℝ} {w₁₀ w₂₀ : E3 → ℝ}
    (hf₁ : ContinuousOn f₁ (extBdry1 m R)) (hf₂ : ContinuousOn f₂ (extBdry2Sphere m R))
    (hw₁₀_cont : ContinuousOn (fun η : sphere2 m R ↦ w₁₀ (η : E3)) (interiorBdry2Sphere m R))
    (hw₁₀_bdd : ∃ M : ℝ, ∀ η ∈ interiorBdry2Sphere m R, |w₁₀ (η : E3)| ≤ M)
    (hw₂₀_cont : ContinuousOn (fun ξ : UnitSphere3 ↦ w₂₀ (ξ : E3)) (interiorBdry1 m R))
    (hw₂₀_bdd : ∃ M : ℝ, ∀ ξ ∈ interiorBdry1 m R, |w₂₀ (ξ : E3)| ≤ M)
    (k : ℕ) (x : E3) :
    exactSchwarzIter2 m R hR f₁ f₂ w₁₀ w₂₀ (k + 1) x =
      exactD2D2 m R hR
          (fun η : sphere2 m R ↦ exactSchwarzIter1 m R hR f₁ f₂ w₁₀ w₂₀ k (η : E3)) x +
        exactBall2Sol m R hR f₂ 0 x := by
  obtain ⟨⟨h1_cont, h1_bdd⟩, _⟩ :=
    exactSchwarzIter_regularity hR hf₁ hf₂ hw₁₀_cont hw₁₀_bdd hw₂₀_cont hw₂₀_bdd k
  have h2_int := (integrable_spliceBoundary2_comp_of_bounded hR hf₂
    (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) _) ⟨0, fun _ _ ↦ by simp⟩).1
  have h1_int := (integrable_spliceBoundary2_comp_of_bounded hR
    (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) _) h1_cont h1_bdd).1
  rw [exactSchwarzIter2_succ]
  exact exactBall2Sol_eq_exactD2D2_add_homogeneous m R hR h2_int h1_int x

/-- The $2 \times 2$ off-diagonal block Dirichlet-to-Dirichlet operator
$\begin{pmatrix} 0 & \Lambda_1 \\ \Lambda_2 & 0 \end{pmatrix}$ acting on trace pairs over
$\Gamma_2 \times \Gamma_1$. -/
def exactSchwarzBlockOp (m R : ℝ) (hR : 0 < R) :
    ((interiorBdry2 m R → ℝ) × (interiorBdry1 m R → ℝ)) →
      ((interiorBdry2 m R → ℝ) × (interiorBdry1 m R → ℝ)) := by
  classical exact fun v ↦
    (fun y : interiorBdry2 m R ↦
      exactD2D1 m R (fun ξ : UnitSphere3 ↦
        if hξ : ξ ∈ interiorBdry1 m R then v.2 ⟨ξ, hξ⟩ else 0) (y : E3),
     fun ξ : interiorBdry1 m R ↦
      exactD2D2 m R hR (fun η : sphere2 m R ↦
        if hη : (η : E3) ∈ interiorBdry2 m R then v.1 ⟨(η : E3), hη⟩ else 0) (ξ : E3))

lemma exactSchwarzBlockOp_def (m R : ℝ) (hR : 0 < R)
    (v : (interiorBdry2 m R → ℝ) × (interiorBdry1 m R → ℝ)) :
    exactSchwarzBlockOp m R hR v = by
      classical exact
        (fun y : interiorBdry2 m R ↦
          exactD2D1 m R (fun ξ : UnitSphere3 ↦
            if hξ : ξ ∈ interiorBdry1 m R then v.2 ⟨ξ, hξ⟩ else 0) (y : E3),
         fun ξ : interiorBdry1 m R ↦
          exactD2D2 m R hR (fun η : sphere2 m R ↦
            if hη : (η : E3) ∈ interiorBdry2 m R then v.1 ⟨(η : E3), hη⟩ else 0) (ξ : E3)) := rfl

@[simp, grind =]
lemma exactSchwarzBlockOp_apply (m R : ℝ) (hR : 0 < R)
    (v : (interiorBdry2 m R → ℝ) × (interiorBdry1 m R → ℝ)) :
    exactSchwarzBlockOp m R hR v =
      (fun y : interiorBdry2 m R ↦
        exactD2D1 m R (fun ξ : UnitSphere3 ↦
          @dite _ (ξ ∈ interiorBdry1 m R) (Classical.propDecidable _)
            (fun hξ ↦ v.2 ⟨ξ, hξ⟩) (fun _ ↦ 0)) (y : E3),
       fun ξ : interiorBdry1 m R ↦
        exactD2D2 m R hR (fun η : sphere2 m R ↦
          @dite _ ((η : E3) ∈ interiorBdry2 m R) (Classical.propDecidable _)
            (fun hη ↦ v.1 ⟨(η : E3), hη⟩) (fun _ ↦ 0)) (ξ : E3)) := rfl

/-- Full $2 \times 2$ operator-matrix equation `\eqref{eqn:ime}` on `interiorBdry2 m R` and
`interiorBdry1 m R`. -/
theorem exactSchwarzIter_matrix_eq {m R : ℝ} (hR : 0 < R)
    {f₁ : UnitSphere3 → ℝ} {f₂ : sphere2 m R → ℝ} {w₁₀ w₂₀ : E3 → ℝ}
    (hf₁ : ContinuousOn f₁ (extBdry1 m R)) (hf₂ : ContinuousOn f₂ (extBdry2Sphere m R))
    (hw₁₀_cont : ContinuousOn (fun η : sphere2 m R ↦ w₁₀ (η : E3)) (interiorBdry2Sphere m R))
    (hw₁₀_bdd : ∃ M : ℝ, ∀ η ∈ interiorBdry2Sphere m R, |w₁₀ (η : E3)| ≤ M)
    (hw₂₀_cont : ContinuousOn (fun ξ : UnitSphere3 ↦ w₂₀ (ξ : E3)) (interiorBdry1 m R))
    (hw₂₀_bdd : ∃ M : ℝ, ∀ ξ ∈ interiorBdry1 m R, |w₂₀ (ξ : E3)| ≤ M) (k : ℕ) :
    ((fun y : interiorBdry2 m R ↦ exactSchwarzIter1 m R hR f₁ f₂ w₁₀ w₂₀ (k + 1) y),
     (fun ξ : interiorBdry1 m R ↦ exactSchwarzIter2 m R hR f₁ f₂ w₁₀ w₂₀ (k + 1) (ξ : E3))) =
      exactSchwarzBlockOp m R hR
        ((fun y : interiorBdry2 m R ↦ exactSchwarzIter1 m R hR f₁ f₂ w₁₀ w₂₀ k y),
         (fun ξ : interiorBdry1 m R ↦ exactSchwarzIter2 m R hR f₁ f₂ w₁₀ w₂₀ k (ξ : E3))) +
        ((fun y : interiorBdry2 m R ↦ exactUnitBallSol m R f₁ 0 y),
         (fun ξ : interiorBdry1 m R ↦ exactBall2Sol m R hR f₂ 0 (ξ : E3))) := by
  classical
  ext y
  · have h1 := exactSchwarzIter1_eq_exactD2D1_add hR hf₁ hf₂ hw₁₀_cont hw₁₀_bdd
      hw₂₀_cont hw₂₀_bdd k (y : E3)
    have hsp : spliceBoundary1 m R 0
          (fun ξ : UnitSphere3 ↦ exactSchwarzIter2 m R hR f₁ f₂ w₁₀ w₂₀ k (ξ : E3)) =
        spliceBoundary1 m R 0 (fun ξ : UnitSphere3 ↦
          if hξ : ξ ∈ interiorBdry1 m R then
            exactSchwarzIter2 m R hR f₁ f₂ w₁₀ w₂₀ k (ξ : E3) else 0) := by
      ext ξ; by_cases hξ : ξ ∈ interiorBdry1 m R <;>
        simp only [spliceBoundary1_apply, hξ, ↓reduceIte, ↓reduceDIte]
    simp only [Prod.fst_add, Pi.add_apply, exactSchwarzBlockOp_apply, exactD2D1_apply,
      exactUnitBallSol_apply] at h1 ⊢
    rw [h1, hsp]
  · have h2 := exactSchwarzIter2_eq_exactD2D2_add hR hf₁ hf₂ hw₁₀_cont hw₁₀_bdd
      hw₂₀_cont hw₂₀_bdd k (y : E3)
    have hsp : spliceBoundary2 m R 0
          (fun η : sphere2 m R ↦ exactSchwarzIter1 m R hR f₁ f₂ w₁₀ w₂₀ k (η : E3)) =
        spliceBoundary2 m R 0 (fun η : sphere2 m R ↦
          if hη : (η : E3) ∈ interiorBdry2 m R then
            exactSchwarzIter1 m R hR f₁ f₂ w₁₀ w₂₀ k (η : E3) else 0) := by
      ext η
      by_cases hη : (η : E3) ∈ interiorBdry2 m R
      · have hη' : η ∈ interiorBdry2Sphere m R := hη.2
        simp only [spliceBoundary2_apply, hη', ↓reduceIte, hη, ↓reduceDIte]
      · have hη' : η ∉ interiorBdry2Sphere m R := fun hm ↦ hη ⟨η.2, hm⟩
        simp only [spliceBoundary2_apply, hη', ↓reduceIte]
    simp only [Prod.snd_add, Pi.add_apply, exactSchwarzBlockOp_apply, exactD2D2_apply,
      exactBall2Sol_apply] at h2 ⊢
    rw [h2, hsp]

/-! ### Concrete Non-Vacuity Witness -/

/-- Joint non-vacuity and non-constancy witness for the classical Schwarz hypotheses and
`\eqref{eqn:ime}` on $(m, R) = (1, 19 / 20)$ with coordinate data $f(x) = x_2$. -/
theorem exactSchwarzIter_coord_two_witness :
    let f₁ : UnitSphere3 → ℝ := fun ξ ↦ (ξ : E3) 2
    let f₂ : sphere2 1 (19 / 20) → ℝ := fun η ↦ (η : E3) 2
    let w₀ : E3 → ℝ := fun x ↦ x 2
    IsOverlappingBalls 1 (19 / 20) ∧
      ContinuousOn f₁ (extBdry1 1 (19 / 20)) ∧
      ContinuousOn f₂ (extBdry2Sphere 1 (19 / 20)) ∧
      ContinuousOn (fun η : sphere2 1 (19 / 20) ↦ w₀ (η : E3))
        (interiorBdry2Sphere 1 (19 / 20)) ∧
      (∃ M : ℝ, ∀ η ∈ interiorBdry2Sphere 1 (19 / 20), |w₀ (η : E3)| ≤ M) ∧
      ContinuousOn (fun ξ : UnitSphere3 ↦ w₀ (ξ : E3)) (interiorBdry1 1 (19 / 20)) ∧
      (∃ M : ℝ, ∀ ξ ∈ interiorBdry1 1 (19 / 20), |w₀ (ξ : E3)| ≤ M) ∧
      ∀ x ∈ unitBall3,
        exactSchwarzIter1 1 (19 / 20) (by norm_num) f₁ f₂ w₀ w₀ 1 x = x 2 := by
  dsimp only
  have hc : Continuous (fun x : E3 ↦ x 2) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2
  refine ⟨isOverlappingBalls_witness,
    (hc.comp continuous_subtype_val).continuousOn,
    (hc.comp continuous_subtype_val).continuousOn,
    (hc.comp continuous_subtype_val).continuousOn,
    ⟨1 + 19 / 20, fun η hη ↦ ?_⟩,
    (hc.comp continuous_subtype_val).continuousOn,
    ⟨1, fun ξ _ ↦ (PiLp.norm_apply_le (ξ : E3) 2).trans_eq (norm_eq_of_mem_sphere ξ)⟩,
    fun x hx ↦ ?_⟩
  · have hlt : ‖(η : E3)‖ < 1 := (mem_unitBall3_iff _).mp hη
    exact ((PiLp.norm_apply_le (η : E3) 2).trans hlt.le).trans (by norm_num)
  · rw [exactSchwarzIter1_succ, exactSchwarzIter2_zero, exactUnitBallSol_apply]
    have hsp : spliceBoundary1 1 (19 / 20) (fun ξ : UnitSphere3 ↦ (ξ : E3) 2)
        (fun ξ : UnitSphere3 ↦ (ξ : E3) 2) = fun ξ : UnitSphere3 ↦ (ξ : E3) 2 := by
      ext ξ; by_cases hξ : ξ ∈ interiorBdry1 1 (19 / 20) <;> simp [spliceBoundary1_apply, hξ]
    rw [hsp]
    exact ballPoissonIntegral_coord_two ((mem_unitBall3_iff x).mp hx)

end Papers.arxiv_2610_13793

end
