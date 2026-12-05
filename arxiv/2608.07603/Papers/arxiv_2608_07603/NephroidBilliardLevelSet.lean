module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Yakovlev, "Mathematical
   Billiards", arXiv:2608.07603, https://arxiv.org/abs/2608.07603. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_07603/README.md.
-/

public import Papers.arxiv_2608_07603.AlgebraicSurface
public import Papers.arxiv_2608_07603.PiecewiseAlgebraic
public import Papers.arxiv_2608_07603.NephroidCaustic
public import TauCeti.Analysis.Analytic.Inverse

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Constant String Length, Analytic Level Curves, and Local Uniqueness for Nephroid Billiards

Formalizes the local analytic level-curve theory of billiard tables having the convexified upper
half of a nephroid as an enclosing caustic in Grigoriy Yakovlev, *"Mathematical Billiards"*
(`arXiv:2608.07603`, lines 126, 155, 161–205, 300–304):

1. **Constant string length and orthogonality**: proves that along any differentiable regular
   curve `Γ` in `y > 0` having `nephroidHalfClosedCurve` as an enclosing caustic,
   `Γ s ∈ nephroidExteriorUpper`, `nephroidStringLengthAt (Γ s)` is a constant `L₀ > 16 / 3`, and
   `deriv Γ s` is orthogonal to `u_N(t₁) - u_N(t₂)`.
2. **Local real-analytic level curves, graph coincidence, and local uniqueness**: uses the analytic
   implicit root theorem to represent level sets of `nephroidStringLengthAt` locally as
   real-analytic graphs `y = g x` or `x = g y`, proves that every enclosing billiard arc locally
   coincides with that graph, and deduces local uniqueness (both for general arcs and `C^∞`
   smoothness of graph arcs).

## Main declarations

- `Papers.arxiv_2608_07603.mem_nephroidExteriorUpper_of_planarDet_ne_zero`,
  `Papers.arxiv_2608_07603.isCausticForCurve_nephroidParam_iff`,
  `Papers.arxiv_2608_07603.nephroidStringLengthAt_const_of_isCausticForCurve`,
  `Papers.arxiv_2608_07603.nephroidStringLengthAt_const_of_isCausticForCurve_nephroidParam`,
  `Papers.arxiv_2608_07603.nephroidStringLengthAt_const_of_contDiffOn`.
- `Papers.arxiv_2608_07603.nephroidUnitTangent_sub_ne_zero`,
  `Papers.arxiv_2608_07603.exists_analytic_levelCurve_nephroidStringLengthAt_snd`,
  `Papers.arxiv_2608_07603.exists_analytic_levelCurve_nephroidStringLengthAt_fst`,
  `Papers.arxiv_2608_07603.exists_analytic_levelCurve_nephroidStringLengthAt`,
  `Papers.arxiv_2608_07603.local_analytic_graph_of_isCausticForCurve`,
  `Papers.arxiv_2608_07603.local_uniqueness_nephroid_billiard`,
  `Papers.arxiv_2608_07603.local_uniqueness_nephroid_billiard_graph`.

## Source correspondence

Formalizes `main.tex`, lines 126, 155, 161–205, and 300–304.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_07603

open Filter Set Topology
open scoped ContDiff

/-! ### 1. Constant string length and orthogonality along nephroid billiard arcs -/

section ConstantStringLength

/-- A point in `y > 0` admitting a direction `v` whose determinant with `q - P` never vanishes on
`nephroidHalfRegion` necessarily lies in `nephroidExteriorUpper`. -/
lemma mem_nephroidExteriorUpper_of_planarDet_ne_zero {P v : ℝ × ℝ} (hPy : 0 < P.2)
    (henc : ∀ q ∈ nephroidHalfRegion, Dynamics.planarDet v (q - P) ≠ 0) :
    P ∈ nephroidExteriorUpper :=
  ⟨fun hmem ↦ henc P hmem (by simp), hPy⟩

/-- On a curve `Γ` mapping `sΓ` into `nephroidExteriorUpper`, acting as a caustic for
`nephroidParam` on `(-π / 2, π / 2)` is equivalent to acting as a caustic for
`nephroidHalfClosedCurve` on `ℝ`. -/
theorem isCausticForCurve_nephroidParam_iff {Γ : ℝ → ℝ × ℝ} {sΓ : Set ℝ}
    (hΓ_ext : ∀ s ∈ sΓ, Γ s ∈ nephroidExteriorUpper) :
    IsCausticForCurve Γ nephroidParam sΓ (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) ↔
      IsCausticForCurve Γ nephroidHalfClosedCurve sΓ Set.univ := by
  simp only [isCausticForCurve_iff, isBilliardCausticAt_iff]
  refine forall₂_congr fun s hs ↦ ?_
  have htan := isTangentToCurve_nephroid_halfClosed_iff_param (hΓ_ext s hs)
  simp only [htan]

/-- **Constant string length and orthogonality along any enclosing nephroid billiard arc**:
for any differentiable regular curve `Γ : ℝ → ℝ × ℝ` on `Set.Ioo a b` (`a < b`) in `y > 0`
having `nephroidHalfClosedCurve` as an enclosing caustic, `Γ` maps into `nephroidExteriorUpper`,
`nephroidStringLengthAt (Γ s)` equals a constant `L₀ > 16 / 3`, and `deriv Γ s` is orthogonal
to `nephroidUnitTangent (nephroidUpperInv (Γ s)).1 - nephroidUnitTangent (nephroidUpperInv (Γ s)).2`
at every `s ∈ Set.Ioo a b`. -/
theorem nephroidStringLengthAt_const_of_isCausticForCurve
    {Γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (hΓ_diff : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ Γ s)
    (hΓ_reg : ∀ s ∈ Set.Ioo a b, deriv Γ s ≠ 0)
    (hΓ_pos : ∀ s ∈ Set.Ioo a b, 0 < (Γ s).2)
    (hΓ_caus : IsCausticForCurve Γ nephroidHalfClosedCurve (Set.Ioo a b) Set.univ)
    (hΓ_enc : ∀ s ∈ Set.Ioo a b, ∀ q ∈ nephroidHalfRegion,
      Dynamics.planarDet (deriv Γ s) (q - Γ s) ≠ 0) :
    (∀ s ∈ Set.Ioo a b, Γ s ∈ nephroidExteriorUpper) ∧
      ∃ L₀ : ℝ, 16 / 3 < L₀ ∧
        (∀ s ∈ Set.Ioo a b, nephroidStringLengthAt (Γ s) = L₀) ∧
        (∀ s ∈ Set.Ioo a b, Dynamics.planarDot (deriv Γ s)
          (nephroidUnitTangent (nephroidUpperInv (Γ s)).1 -
            nephroidUnitTangent (nephroidUpperInv (Γ s)).2) = 0) := by
  have hΓ_ext : ∀ s ∈ Set.Ioo a b, Γ s ∈ nephroidExteriorUpper := fun s hs ↦
    mem_nephroidExteriorUpper_of_planarDet_ne_zero (hΓ_pos s hs) (hΓ_enc s hs)
  have hdot : ∀ s ∈ Set.Ioo a b, Dynamics.planarDot (deriv Γ s)
      (nephroidUnitTangent (nephroidUpperInv (Γ s)).1 -
        nephroidUnitTangent (nephroidUpperInv (Γ s)).2) = 0 := fun s hs ↦
    ((isBilliardCausticAt_nephroid_enclosing_iff (hΓ_ext s hs) (deriv Γ s)).mp
      ⟨hΓ_caus s hs (hΓ_diff s hs) (hΓ_reg s hs), hΓ_enc s hs⟩).2
  have hder : ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun t ↦ nephroidStringLengthAt (Γ t)) 0 s := fun s hs ↦ by
    have hc := (hasFDerivAt_nephroidStringLengthAt (hΓ_ext s hs)).comp_hasDerivAt s
      (hΓ_diff s hs).hasDerivAt
    refine hc.congr_deriv ?_
    have hd := hdot s hs
    simp only [Dynamics.planarDot_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul] at hd ⊢
    linarith
  set s₀ : ℝ := (a + b) / 2
  have hs₀ : s₀ ∈ Set.Ioo a b := ⟨by dsimp only [s₀]; linarith, by dsimp only [s₀]; linarith⟩
  refine ⟨hΓ_ext, nephroidStringLengthAt (Γ s₀),
    nephroidStringLengthAt_gt (hΓ_ext s₀ hs₀), fun s hs ↦ ?_, hdot⟩
  rcases lt_trichotomy s s₀ with hlt | rfl | hgt
  · have hsub : Set.Icc s s₀ ⊆ Set.Ioo a b := fun t ht ↦
      ⟨lt_of_lt_of_le hs.1 ht.1, lt_of_le_of_lt ht.2 hs₀.2⟩
    have hcont : ContinuousOn (fun t ↦ nephroidStringLengthAt (Γ t)) (Set.Icc s s₀) :=
      fun t ht ↦ (hder t (hsub ht)).continuousAt.continuousWithinAt
    obtain ⟨_, _, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ nephroidStringLengthAt (Γ t))
      (fun _ ↦ 0) hlt hcont fun t ht ↦ hder t (hsub (Ioo_subset_Icc_self ht))
    have hne : s₀ - s ≠ 0 := sub_ne_zero.mpr hlt.ne'
    exact (eq_of_sub_eq_zero ((div_eq_zero_iff.mp hc_eq.symm).resolve_right hne)).symm
  · rfl
  · have hsub : Set.Icc s₀ s ⊆ Set.Ioo a b := fun t ht ↦
      ⟨lt_of_lt_of_le hs₀.1 ht.1, lt_of_le_of_lt ht.2 hs.2⟩
    have hcont : ContinuousOn (fun t ↦ nephroidStringLengthAt (Γ t)) (Set.Icc s₀ s) :=
      fun t ht ↦ (hder t (hsub ht)).continuousAt.continuousWithinAt
    obtain ⟨_, _, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ nephroidStringLengthAt (Γ t))
      (fun _ ↦ 0) hgt hcont fun t ht ↦ hder t (hsub (Ioo_subset_Icc_self ht))
    have hne : s - s₀ ≠ 0 := sub_ne_zero.mpr hgt.ne'
    exact eq_of_sub_eq_zero ((div_eq_zero_iff.mp hc_eq.symm).resolve_right hne)

/-- Variant of `nephroidStringLengthAt_const_of_isCausticForCurve` for `nephroidParam` on
`(-π / 2, π / 2)`. -/
theorem nephroidStringLengthAt_const_of_isCausticForCurve_nephroidParam
    {Γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (hΓ_diff : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ Γ s)
    (hΓ_reg : ∀ s ∈ Set.Ioo a b, deriv Γ s ≠ 0)
    (hΓ_pos : ∀ s ∈ Set.Ioo a b, 0 < (Γ s).2)
    (hΓ_caus : IsCausticForCurve Γ nephroidParam (Set.Ioo a b)
      (Set.Ioo (-Real.pi / 2) (Real.pi / 2)))
    (hΓ_enc : ∀ s ∈ Set.Ioo a b, ∀ q ∈ nephroidHalfRegion,
      Dynamics.planarDet (deriv Γ s) (q - Γ s) ≠ 0) :
    (∀ s ∈ Set.Ioo a b, Γ s ∈ nephroidExteriorUpper) ∧
      ∃ L₀ : ℝ, 16 / 3 < L₀ ∧
        (∀ s ∈ Set.Ioo a b, nephroidStringLengthAt (Γ s) = L₀) ∧
        (∀ s ∈ Set.Ioo a b, Dynamics.planarDot (deriv Γ s)
          (nephroidUnitTangent (nephroidUpperInv (Γ s)).1 -
            nephroidUnitTangent (nephroidUpperInv (Γ s)).2) = 0) := by
  have hΓ_ext : ∀ s ∈ Set.Ioo a b, Γ s ∈ nephroidExteriorUpper := fun s hs ↦
    mem_nephroidExteriorUpper_of_planarDet_ne_zero (hΓ_pos s hs) (hΓ_enc s hs)
  exact nephroidStringLengthAt_const_of_isCausticForCurve hab hΓ_diff hΓ_reg hΓ_pos
    ((isCausticForCurve_nephroidParam_iff hΓ_ext).mp hΓ_caus) hΓ_enc

/-- Convenience `ContDiffOn ℝ 1` variant of
`nephroidStringLengthAt_const_of_isCausticForCurve`. -/
theorem nephroidStringLengthAt_const_of_contDiffOn
    {Γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (hΓ_cd : ContDiffOn ℝ 1 Γ (Set.Ioo a b))
    (hΓ_reg : ∀ s ∈ Set.Ioo a b, deriv Γ s ≠ 0)
    (hΓ_pos : ∀ s ∈ Set.Ioo a b, 0 < (Γ s).2)
    (hΓ_caus : IsCausticForCurve Γ nephroidHalfClosedCurve (Set.Ioo a b) Set.univ)
    (hΓ_enc : ∀ s ∈ Set.Ioo a b, ∀ q ∈ nephroidHalfRegion,
      Dynamics.planarDet (deriv Γ s) (q - Γ s) ≠ 0) :
    (∀ s ∈ Set.Ioo a b, Γ s ∈ nephroidExteriorUpper) ∧
      ∃ L₀ : ℝ, 16 / 3 < L₀ ∧
        (∀ s ∈ Set.Ioo a b, nephroidStringLengthAt (Γ s) = L₀) ∧
        (∀ s ∈ Set.Ioo a b, Dynamics.planarDot (deriv Γ s)
          (nephroidUnitTangent (nephroidUpperInv (Γ s)).1 -
            nephroidUnitTangent (nephroidUpperInv (Γ s)).2) = 0) :=
  nephroidStringLengthAt_const_of_isCausticForCurve hab
    (fun _ hs ↦ (hΓ_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt one_ne_zero)
    hΓ_reg hΓ_pos hΓ_caus hΓ_enc

end ConstantStringLength

/-! ### 2. Local analytic level curves, graph coincidence, and local uniqueness -/

section LocalLevelCurves

/-- On `nephroidUpperDomain`, `nephroidUnitTangent t₁ - nephroidUnitTangent t₂` is nonzero. -/
lemma nephroidUnitTangent_sub_ne_zero {t₁ t₂ : ℝ} (hq : (t₁, t₂) ∈ nephroidUpperDomain) :
    nephroidUnitTangent t₁ - nephroidUnitTangent t₂ ≠ 0 := by
  intro h0
  have hdet := congrArg (Dynamics.planarDet (nephroidUnitTangent t₁)) (sub_eq_zero.mp h0)
  rw [Dynamics.planarDet_self, planarDet_nephroidUnitTangent] at hdet
  exact sin_two_sub_ne_zero_of_mem_nephroidUpperDomain hq hdet.symm

/-- Local real-analytic `y = g x` parameterization of `{P | nephroidStringLengthAt P = L₀}`
around `P₀ ∈ nephroidExteriorUpper` when `(u_N t₁ - u_N t₂).2 ≠ 0`. -/
theorem exists_analytic_levelCurve_nephroidStringLengthAt_snd {P₀ : ℝ × ℝ}
    (hP₀ : P₀ ∈ nephroidExteriorUpper)
    (hw₂ : (nephroidUnitTangent (nephroidUpperInv P₀).1 -
      nephroidUnitTangent (nephroidUpperInv P₀).2).2 ≠ 0) :
    let L₀ := nephroidStringLengthAt P₀
    ∃ (ε : ℝ) (V : Set (ℝ × ℝ)) (g : ℝ → ℝ),
      0 < ε ∧ IsOpen V ∧ P₀ ∈ V ∧ V ⊆ nephroidExteriorUpper ∧
        AnalyticOnNhd ℝ g (Set.Ioo (P₀.1 - ε) (P₀.1 + ε)) ∧ g P₀.1 = P₀.2 ∧
        (∀ x ∈ Set.Ioo (P₀.1 - ε) (P₀.1 + ε),
          (x, g x) ∈ nephroidExteriorUpper ∧ nephroidStringLengthAt (x, g x) = L₀) ∧
        (∀ P ∈ V, nephroidStringLengthAt P = L₀ ↔
          P.1 ∈ Set.Ioo (P₀.1 - ε) (P₀.1 + ε) ∧ P.2 = g P.1) := by
  intro L₀
  let f : ℝ × ℝ → ℝ := fun q ↦ nephroidStringLengthAt q - L₀
  have hf_an : AnalyticAt ℝ f P₀ :=
    (analyticOnNhd_nephroidStringLengthAt P₀ hP₀).sub analyticAt_const
  have hf_der : deriv (fun z ↦ f (P₀.1, z)) P₀.2 ≠ 0 := by
    have hfd := ((hasFDerivAt_nephroidStringLengthAt hP₀).sub_const L₀).comp_hasDerivAt P₀.2
      (hasDerivAt_prodMk (hasDerivAt_const P₀.2 P₀.1) (hasDerivAt_id' P₀.2))
    rw [show (fun z ↦ f (P₀.1, z)) =
        (fun x ↦ nephroidStringLengthAt x - L₀) ∘ fun z ↦ (P₀.1, z) from rfl, hfd.deriv]
    simpa using hw₂
  obtain ⟨g, hg_an, hg_val, hg_ev, hg_iff⟩ :=
    hf_an.exists_analyticAt_eventually_eq_zero_iff (sub_self L₀) hf_der
  have hx_nhd : ∀ᶠ x in 𝓝 P₀.1,
      AnalyticAt ℝ g x ∧ (x, g x) ∈ nephroidExteriorUpper ∧
        nephroidStringLengthAt (x, g x) = L₀ := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (x, g x)) P₀.1 :=
      continuousAt_id.prodMk hg_an.continuousAt
    have hext := hcont.preimage_mem_nhds
      (by simpa [hg_val] using isOpen_nephroidExteriorUpper.mem_nhds hP₀)
    filter_upwards [(isOpen_analyticAt ℝ g).mem_nhds hg_an, hext, hg_ev] with x hx1 hx2 hx3
    exact ⟨hx1, hx2, sub_eq_zero.mp hx3⟩
  obtain ⟨ε, hε, hε_ball⟩ := Metric.mem_nhds_iff.mp hx_nhd
  have hP_nhd : ∀ᶠ P in 𝓝 P₀,
      P ∈ nephroidExteriorUpper ∧ P.1 ∈ Set.Ioo (P₀.1 - ε) (P₀.1 + ε) ∧
        (nephroidStringLengthAt P = L₀ ↔ P.2 = g P.1) := by
    have hfst : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Set.Ioo (P₀.1 - ε) (P₀.1 + ε) ∈ 𝓝 P₀ :=
      continuous_fst.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩)
    filter_upwards [isOpen_nephroidExteriorUpper.mem_nhds hP₀, hfst, hg_iff] with P h1 h2 h3
    exact ⟨h1, h2, (sub_eq_zero (a := nephroidStringLengthAt P) (b := L₀)).symm.trans
      (h3.trans eq_comm)⟩
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp hP_nhd
  refine ⟨ε, Metric.ball P₀ r, g, hε, Metric.isOpen_ball, Metric.mem_ball_self hr,
    fun P hP ↦ (hr_ball hP).1,
    fun x hx ↦ (hε_ball (by rw [Real.ball_eq_Ioo]; exact hx)).1, hg_val,
    fun x hx ↦ (hε_ball (by rw [Real.ball_eq_Ioo]; exact hx)).2,
    fun P hP ↦ ⟨fun hL ↦ ⟨(hr_ball hP).2.1, (hr_ball hP).2.2.mp hL⟩,
      fun h ↦ (hr_ball hP).2.2.mpr h.2⟩⟩

/-- Local real-analytic `x = g y` parameterization of `{P | nephroidStringLengthAt P = L₀}`
around `P₀ ∈ nephroidExteriorUpper` when `(u_N t₁ - u_N t₂).1 ≠ 0`. -/
theorem exists_analytic_levelCurve_nephroidStringLengthAt_fst {P₀ : ℝ × ℝ}
    (hP₀ : P₀ ∈ nephroidExteriorUpper)
    (hw₁ : (nephroidUnitTangent (nephroidUpperInv P₀).1 -
      nephroidUnitTangent (nephroidUpperInv P₀).2).1 ≠ 0) :
    let L₀ := nephroidStringLengthAt P₀
    ∃ (ε : ℝ) (V : Set (ℝ × ℝ)) (g : ℝ → ℝ),
      0 < ε ∧ IsOpen V ∧ P₀ ∈ V ∧ V ⊆ nephroidExteriorUpper ∧
        AnalyticOnNhd ℝ g (Set.Ioo (P₀.2 - ε) (P₀.2 + ε)) ∧ g P₀.2 = P₀.1 ∧
        (∀ y ∈ Set.Ioo (P₀.2 - ε) (P₀.2 + ε),
          (g y, y) ∈ nephroidExteriorUpper ∧ nephroidStringLengthAt (g y, y) = L₀) ∧
        (∀ P ∈ V, nephroidStringLengthAt P = L₀ ↔
          P.2 ∈ Set.Ioo (P₀.2 - ε) (P₀.2 + ε) ∧ P.1 = g P.2) := by
  intro L₀
  let f : ℝ × ℝ → ℝ := fun q ↦ nephroidStringLengthAt (q.2, q.1) - L₀
  have hf_an : AnalyticAt ℝ f (P₀.2, P₀.1) := by
    have hswap : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ (q.2, q.1)) (P₀.2, P₀.1) :=
      analyticAt_snd.prod analyticAt_fst
    exact ((analyticOnNhd_nephroidStringLengthAt P₀ hP₀).comp hswap).sub analyticAt_const
  have hf_der : deriv (fun z ↦ f (P₀.2, z)) P₀.1 ≠ 0 := by
    have hfd := ((hasFDerivAt_nephroidStringLengthAt hP₀).sub_const L₀).comp_hasDerivAt P₀.1
      (hasDerivAt_prodMk (hasDerivAt_id' P₀.1) (hasDerivAt_const P₀.1 P₀.2))
    rw [show (fun z ↦ f (P₀.2, z)) =
        (fun x ↦ nephroidStringLengthAt x - L₀) ∘ fun z ↦ (z, P₀.2) from rfl, hfd.deriv]
    simpa using hw₁
  obtain ⟨g, hg_an, hg_val, hg_ev, hg_iff⟩ :=
    hf_an.exists_analyticAt_eventually_eq_zero_iff (sub_self L₀) hf_der
  have hy_nhd : ∀ᶠ y in 𝓝 P₀.2,
      AnalyticAt ℝ g y ∧ (g y, y) ∈ nephroidExteriorUpper ∧
        nephroidStringLengthAt (g y, y) = L₀ := by
    have hcont : ContinuousAt (fun y : ℝ ↦ (g y, y)) P₀.2 :=
      hg_an.continuousAt.prodMk continuousAt_id
    have hext := hcont.preimage_mem_nhds
      (by simpa [hg_val] using isOpen_nephroidExteriorUpper.mem_nhds hP₀)
    filter_upwards [(isOpen_analyticAt ℝ g).mem_nhds hg_an, hext, hg_ev] with y hy1 hy2 hy3
    exact ⟨hy1, hy2, sub_eq_zero.mp hy3⟩
  obtain ⟨ε, hε, hε_ball⟩ := Metric.mem_nhds_iff.mp hy_nhd
  have hP_nhd : ∀ᶠ P in 𝓝 P₀,
      P ∈ nephroidExteriorUpper ∧ P.2 ∈ Set.Ioo (P₀.2 - ε) (P₀.2 + ε) ∧
        (nephroidStringLengthAt P = L₀ ↔ P.1 = g P.2) := by
    have hsnd : (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Set.Ioo (P₀.2 - ε) (P₀.2 + ε) ∈ 𝓝 P₀ :=
      continuous_snd.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩)
    have hswap : ∀ᶠ P in 𝓝 P₀, f (P.2, P.1) = 0 ↔ g P.2 = P.1 :=
      (continuousAt_snd.prodMk continuousAt_fst :
        ContinuousAt (fun P : ℝ × ℝ ↦ (P.2, P.1)) P₀).eventually hg_iff
    filter_upwards [isOpen_nephroidExteriorUpper.mem_nhds hP₀, hsnd, hswap] with P h1 h2 h3
    exact ⟨h1, h2, (sub_eq_zero (a := nephroidStringLengthAt P) (b := L₀)).symm.trans
      (h3.trans eq_comm)⟩
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp hP_nhd
  refine ⟨ε, Metric.ball P₀ r, g, hε, Metric.isOpen_ball, Metric.mem_ball_self hr,
    fun P hP ↦ (hr_ball hP).1,
    fun y hy ↦ (hε_ball (by rw [Real.ball_eq_Ioo]; exact hy)).1, hg_val,
    fun y hy ↦ (hε_ball (by rw [Real.ball_eq_Ioo]; exact hy)).2,
    fun P hP ↦ ⟨fun hL ↦ ⟨(hr_ball hP).2.1, (hr_ball hP).2.2.mp hL⟩,
      fun h ↦ (hr_ball hP).2.2.mpr h.2⟩⟩

/-- **Local analytic level curve**: around every `P₀ ∈ nephroidExteriorUpper` with
`L₀ = nephroidStringLengthAt P₀`, `{P | nephroidStringLengthAt P = L₀}` is locally the graph
`y = g x` (when `(u₁ - u₂).2 ≠ 0`) or `x = g y` (when `(u₁ - u₂).1 ≠ 0`) of a real-analytic
function `g`. -/
theorem exists_analytic_levelCurve_nephroidStringLengthAt {P₀ : ℝ × ℝ}
    (hP₀ : P₀ ∈ nephroidExteriorUpper) :
    let w₀ := nephroidUnitTangent (nephroidUpperInv P₀).1 -
      nephroidUnitTangent (nephroidUpperInv P₀).2
    let L₀ := nephroidStringLengthAt P₀
    (w₀.2 ≠ 0 ∧ ∃ (ε : ℝ) (V : Set (ℝ × ℝ)) (g : ℝ → ℝ),
      0 < ε ∧ IsOpen V ∧ P₀ ∈ V ∧ V ⊆ nephroidExteriorUpper ∧
        AnalyticOnNhd ℝ g (Set.Ioo (P₀.1 - ε) (P₀.1 + ε)) ∧ g P₀.1 = P₀.2 ∧
        (∀ x ∈ Set.Ioo (P₀.1 - ε) (P₀.1 + ε),
          (x, g x) ∈ nephroidExteriorUpper ∧ nephroidStringLengthAt (x, g x) = L₀) ∧
        (∀ P ∈ V, nephroidStringLengthAt P = L₀ ↔
          P.1 ∈ Set.Ioo (P₀.1 - ε) (P₀.1 + ε) ∧ P.2 = g P.1)) ∨
    (w₀.1 ≠ 0 ∧ ∃ (ε : ℝ) (V : Set (ℝ × ℝ)) (g : ℝ → ℝ),
      0 < ε ∧ IsOpen V ∧ P₀ ∈ V ∧ V ⊆ nephroidExteriorUpper ∧
        AnalyticOnNhd ℝ g (Set.Ioo (P₀.2 - ε) (P₀.2 + ε)) ∧ g P₀.2 = P₀.1 ∧
        (∀ y ∈ Set.Ioo (P₀.2 - ε) (P₀.2 + ε),
          (g y, y) ∈ nephroidExteriorUpper ∧ nephroidStringLengthAt (g y, y) = L₀) ∧
        (∀ P ∈ V, nephroidStringLengthAt P = L₀ ↔
          P.2 ∈ Set.Ioo (P₀.2 - ε) (P₀.2 + ε) ∧ P.1 = g P.2)) := by
  by_cases hw₂ : (nephroidUnitTangent (nephroidUpperInv P₀).1 -
      nephroidUnitTangent (nephroidUpperInv P₀).2).2 ≠ 0
  · exact Or.inl ⟨hw₂, exists_analytic_levelCurve_nephroidStringLengthAt_snd hP₀ hw₂⟩
  · have hw₁ : (nephroidUnitTangent (nephroidUpperInv P₀).1 -
        nephroidUnitTangent (nephroidUpperInv P₀).2).1 ≠ 0 := fun h1 ↦
      nephroidUnitTangent_sub_ne_zero (nephroidUpperInv_mem hP₀)
        (Prod.ext h1 (not_not.mp hw₂))
    exact Or.inr ⟨hw₁, exists_analytic_levelCurve_nephroidStringLengthAt_fst hP₀ hw₁⟩

private lemma image_Ioo_contains_Ioo_of_deriv_pos {φ : ℝ → ℝ} {s₀ δ d : ℝ}
    (hδ : 0 < δ) (hcont : ContinuousOn φ (Set.Ioo (s₀ - δ) (s₀ + δ)))
    (hder : HasDerivAt φ d s₀) (hd : 0 < d) :
    ∃ η > 0, Set.Ioo (φ s₀ - η) (φ s₀ + η) ⊆ φ '' Set.Ioo (s₀ - δ) (s₀ + δ) := by
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hder).eventually (lt_mem_nhds hd)
  obtain ⟨t₁, ht₁_sl, ht₁⟩ := Filter.nonempty_of_mem (Filter.inter_mem
    (hsl.filter_mono (nhdsWithin_mono s₀ fun _ hx ↦ ne_of_lt hx))
    (Ioo_mem_nhdsLT (sub_lt_self s₀ hδ)))
  obtain ⟨t₂, ht₂_sl, ht₂⟩ := Filter.nonempty_of_mem (Filter.inter_mem
    (hsl.filter_mono (nhdsWithin_mono s₀ fun _ hx ↦ ne_of_gt hx))
    (Ioo_mem_nhdsGT (lt_add_of_pos_right s₀ hδ)))
  have h1 : φ t₁ < φ s₀ := by
    have hsl' : 0 < (t₁ - s₀)⁻¹ * (φ t₁ - φ s₀) := by
      simpa [slope_def_field, div_eq_inv_mul] using ht₁_sl
    have hinv : (t₁ - s₀)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr ht₁.2)
    nlinarith
  have h2 : φ s₀ < φ t₂ := by
    have hsl' : 0 < (t₂ - s₀)⁻¹ * (φ t₂ - φ s₀) := by
      simpa [slope_def_field, div_eq_inv_mul] using ht₂_sl
    have hinv : 0 < (t₂ - s₀)⁻¹ := inv_pos.mpr (sub_pos.mpr ht₂.1)
    nlinarith
  let η := min (φ s₀ - φ t₁) (φ t₂ - φ s₀)
  refine ⟨η, lt_min (sub_pos.mpr h1) (sub_pos.mpr h2), fun y hy ↦ ?_⟩
  have hy_uIcc : y ∈ Set.uIcc (φ t₁) (φ t₂) := by
    rw [Set.uIcc_of_le (h1.trans h2).le]
    exact ⟨by linarith [min_le_left (φ s₀ - φ t₁) (φ t₂ - φ s₀), hy.1],
      by linarith [min_le_right (φ s₀ - φ t₁) (φ t₂ - φ s₀), hy.2]⟩
  have huIcc_sub : Set.uIcc t₁ t₂ ⊆ Set.Ioo (s₀ - δ) (s₀ + δ) := by
    rw [Set.uIcc_of_le (ht₁.2.trans ht₂.1).le]
    exact fun t ht ↦ ⟨ht₁.1.trans_le ht.1, ht.2.trans_lt ht₂.2⟩
  obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc (hcont.mono huIcc_sub) hy_uIcc
  exact ⟨t, huIcc_sub ht, rfl⟩

lemma image_Ioo_contains_Ioo_of_deriv_ne_zero {φ : ℝ → ℝ} {s₀ δ d : ℝ}
    (hδ : 0 < δ) (hcont : ContinuousOn φ (Set.Ioo (s₀ - δ) (s₀ + δ)))
    (hder : HasDerivAt φ d s₀) (hd : d ≠ 0) :
    ∃ η > 0, Set.Ioo (φ s₀ - η) (φ s₀ + η) ⊆ φ '' Set.Ioo (s₀ - δ) (s₀ + δ) := by
  rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
  · obtain ⟨η, hη, hsub⟩ := image_Ioo_contains_Ioo_of_deriv_pos hδ hcont.neg hder.neg
      (neg_pos.mpr hd_neg)
    refine ⟨η, hη, fun y hy ↦ ?_⟩
    have hmem : -y ∈ Set.Ioo ((-φ) s₀ - η) ((-φ) s₀ + η) :=
      ⟨by change -φ s₀ - η < -y; linarith [hy.2], by change -y < -φ s₀ + η; linarith [hy.1]⟩
    obtain ⟨t, ht, hyt⟩ := hsub hmem
    exact ⟨t, ht, by change -φ t = -y at hyt; linarith⟩
  · exact image_Ioo_contains_Ioo_of_deriv_pos hδ hcont hder hd_pos

private lemma deriv_coord_ne_zero_of_ortho {Γ : ℝ → ℝ × ℝ} {s : ℝ}
    (hdiff : DifferentiableAt ℝ Γ s) (hreg : deriv Γ s ≠ 0) {w : ℝ × ℝ}
    (hdot : Dynamics.planarDot (deriv Γ s) w = 0) :
    (w.2 ≠ 0 → deriv (fun t ↦ (Γ t).1) s ≠ 0) ∧
      (w.1 ≠ 0 → deriv (fun t ↦ (Γ t).2) s ≠ 0) := by
  have hd1 : deriv (fun t ↦ (Γ t).1) s = (deriv Γ s).1 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hdiff.hasDerivAt).deriv
  have hd2 : deriv (fun t ↦ (Γ t).2) s = (deriv Γ s).2 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hdiff.hasDerivAt).deriv
  rw [Dynamics.planarDot_apply] at hdot
  constructor
  · intro hw2 h0
    rw [hd1] at h0
    exact hreg (Prod.ext h0 ((mul_eq_zero.mp (by linear_combination hdot - w.1 * h0)).resolve_right
      hw2))
  · intro hw1 h0
    rw [hd2] at h0
    exact hreg (Prod.ext ((mul_eq_zero.mp (by linear_combination hdot - w.2 * h0)).resolve_right
      hw1) h0)

private lemma injOn_of_deriv_ne_zero {φ : ℝ → ℝ} {a b : ℝ}
    (hdiff : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ φ t)
    (hne : ∀ t ∈ Set.Ioo a b, deriv φ t ≠ 0) : Set.InjOn φ (Set.Ioo a b) := by
  intro s hs t ht heq
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · have hsub : Set.Icc s t ⊆ Set.Ioo a b := fun r hr ↦
      ⟨lt_of_lt_of_le hs.1 hr.1, lt_of_le_of_lt hr.2 ht.2⟩
    obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hlt
      (fun r hr ↦ (hdiff r (hsub hr)).continuousAt.continuousWithinAt) heq
    exact False.elim (hne c (hsub (Ioo_subset_Icc_self hc)) hc0)
  · rfl
  · have hsub : Set.Icc t s ⊆ Set.Ioo a b := fun r hr ↦
      ⟨lt_of_lt_of_le ht.1 hr.1, lt_of_le_of_lt hr.2 hs.2⟩
    obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hgt
      (fun r hr ↦ (hdiff r (hsub hr)).continuousAt.continuousWithinAt) heq.symm
    exact False.elim (hne c (hsub (Ioo_subset_Icc_self hc)) hc0)

/-- **Local analytic-graph coincidence**: near any point `s₀ ∈ Set.Ioo a b` of an enclosing
nephroid billiard arc `Γ`, `Γ` strictly monotonically parameterizes a local real-analytic level
graph `y = g x` (when `(u₁ - u₂).2 ≠ 0`) or `x = g y` (when `(u₁ - u₂).1 ≠ 0`) of
`nephroidStringLengthAt`. -/
theorem local_analytic_graph_of_isCausticForCurve
    {Γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (hΓ_diff : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ Γ s)
    (hΓ_reg : ∀ s ∈ Set.Ioo a b, deriv Γ s ≠ 0)
    (hΓ_pos : ∀ s ∈ Set.Ioo a b, 0 < (Γ s).2)
    (hΓ_caus : IsCausticForCurve Γ nephroidHalfClosedCurve (Set.Ioo a b) Set.univ)
    (hΓ_enc : ∀ s ∈ Set.Ioo a b, ∀ q ∈ nephroidHalfRegion,
      Dynamics.planarDet (deriv Γ s) (q - Γ s) ≠ 0)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo a b) :
    let P₀ := Γ s₀
    let w₀ := nephroidUnitTangent (nephroidUpperInv P₀).1 -
      nephroidUnitTangent (nephroidUpperInv P₀).2
    let L₀ := nephroidStringLengthAt P₀
    (w₀.2 ≠ 0 ∧ ∃ (δ ε η : ℝ) (g : ℝ → ℝ), 0 < δ ∧ 0 < ε ∧ 0 < η ∧
      Set.Ioo (s₀ - δ) (s₀ + δ) ⊆ Set.Ioo a b ∧
      AnalyticOnNhd ℝ g (Set.Ioo (P₀.1 - ε) (P₀.1 + ε)) ∧ g P₀.1 = P₀.2 ∧
      (∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ),
        (Γ s).1 ∈ Set.Ioo (P₀.1 - ε) (P₀.1 + ε) ∧ Γ s = ((Γ s).1, g (Γ s).1) ∧
          deriv (fun t ↦ (Γ t).1) s ≠ 0) ∧
      Set.InjOn (fun t ↦ (Γ t).1) (Set.Ioo (s₀ - δ) (s₀ + δ)) ∧
      (∀ x ∈ Set.Ioo (P₀.1 - ε) (P₀.1 + ε),
        (x, g x) ∈ nephroidExteriorUpper ∧ nephroidStringLengthAt (x, g x) = L₀) ∧
      Set.Ioo (P₀.1 - η) (P₀.1 + η) ⊆ (fun t ↦ (Γ t).1) '' Set.Ioo (s₀ - δ) (s₀ + δ)) ∨
    (w₀.1 ≠ 0 ∧ ∃ (δ ε η : ℝ) (g : ℝ → ℝ), 0 < δ ∧ 0 < ε ∧ 0 < η ∧
      Set.Ioo (s₀ - δ) (s₀ + δ) ⊆ Set.Ioo a b ∧
      AnalyticOnNhd ℝ g (Set.Ioo (P₀.2 - ε) (P₀.2 + ε)) ∧ g P₀.2 = P₀.1 ∧
      (∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ),
        (Γ s).2 ∈ Set.Ioo (P₀.2 - ε) (P₀.2 + ε) ∧ Γ s = (g (Γ s).2, (Γ s).2) ∧
          deriv (fun t ↦ (Γ t).2) s ≠ 0) ∧
      Set.InjOn (fun t ↦ (Γ t).2) (Set.Ioo (s₀ - δ) (s₀ + δ)) ∧
      (∀ y ∈ Set.Ioo (P₀.2 - ε) (P₀.2 + ε),
        (g y, y) ∈ nephroidExteriorUpper ∧ nephroidStringLengthAt (g y, y) = L₀) ∧
      Set.Ioo (P₀.2 - η) (P₀.2 + η) ⊆ (fun t ↦ (Γ t).2) '' Set.Ioo (s₀ - δ) (s₀ + δ)) := by
  intro P₀ w₀ L₀
  obtain ⟨hΓ_ext, _, _, hL_const, hdot⟩ :=
    nephroidStringLengthAt_const_of_isCausticForCurve hab hΓ_diff hΓ_reg hΓ_pos hΓ_caus hΓ_enc
  have hL_eq : ∀ s ∈ Set.Ioo a b, nephroidStringLengthAt (Γ s) = L₀ := fun s hs ↦
    (hL_const s hs).trans (hL_const s₀ hs₀).symm
  have hP₀ : P₀ ∈ nephroidExteriorUpper := hΓ_ext s₀ hs₀
  have hw_cont : ContinuousAt (fun P : ℝ × ℝ ↦
      nephroidUnitTangent (nephroidUpperInv P).1 -
        nephroidUnitTangent (nephroidUpperInv P).2) P₀ := by
    have hinv := (analyticOnNhd_nephroidUpperInv P₀ hP₀).continuousAt
    have hu : Continuous nephroidUnitTangent := by
      rw [show nephroidUnitTangent = fun t ↦ (Real.cos (2 * t), -Real.sin (2 * t)) from
        funext nephroidUnitTangent_def]
      fun_prop
    exact (hu.continuousAt.comp (continuousAt_fst.comp hinv)).sub
      (hu.continuousAt.comp (continuousAt_snd.comp hinv))
  have hΓ_cont : ContinuousAt Γ s₀ := (hΓ_diff s₀ hs₀).continuousAt
  rcases exists_analytic_levelCurve_nephroidStringLengthAt hP₀ with
    ⟨hw₂, ε, V, g, hε, hV_open, hP₀_V, _, hg_an, hg_val, hg_ext, hg_iff⟩ |
    ⟨hw₁, ε, V, g, hε, hV_open, hP₀_V, _, hg_an, hg_val, hg_ext, hg_iff⟩
  · left
    have hw_s : ∀ᶠ s in 𝓝 s₀, (nephroidUnitTangent (nephroidUpperInv (Γ s)).1 -
        nephroidUnitTangent (nephroidUpperInv (Γ s)).2).2 ≠ 0 :=
      ((continuousAt_snd.comp hw_cont).comp hΓ_cont).eventually_ne hw₂
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (isOpen_Ioo.mem_nhds hs₀)
        (Filter.inter_mem (hΓ_cont.preimage_mem_nhds (hV_open.mem_nhds hP₀_V)) hw_s))
    have hIoo_sub : Set.Ioo (s₀ - δ) (s₀ + δ) ⊆ Set.Ioo a b := fun s hs ↦
      (hδ_ball (by rw [Real.ball_eq_Ioo]; exact hs)).1
    have hprop : ∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ),
        (Γ s).1 ∈ Set.Ioo (P₀.1 - ε) (P₀.1 + ε) ∧ Γ s = ((Γ s).1, g (Γ s).1) ∧
          deriv (fun t ↦ (Γ t).1) s ≠ 0 := fun s hs ↦ by
      have hm := hδ_ball (by rw [Real.ball_eq_Ioo]; exact hs)
      obtain ⟨hx1, hx2⟩ := (hg_iff (Γ s) hm.2.1).mp (hL_eq s hm.1)
      exact ⟨hx1, Prod.ext rfl hx2, (deriv_coord_ne_zero_of_ortho (hΓ_diff s hm.1)
        (hΓ_reg s hm.1) (hdot s hm.1)).1 hm.2.2⟩
    have hinj := injOn_of_deriv_ne_zero (fun s hs ↦ differentiableAt_fst.comp s
      (hΓ_diff s (hIoo_sub hs))) fun s hs ↦ (hprop s hs).2.2
    have hφ_cont : ContinuousOn (fun t ↦ (Γ t).1) (Set.Ioo (s₀ - δ) (s₀ + δ)) := fun s hs ↦
      (differentiableAt_fst.comp s (hΓ_diff s (hIoo_sub hs))).continuousAt.continuousWithinAt
    obtain ⟨η, hη, hη_sub⟩ := image_Ioo_contains_Ioo_of_deriv_ne_zero hδ hφ_cont
      (differentiableAt_fst.comp s₀ (hΓ_diff s₀ hs₀)).hasDerivAt
      (hprop s₀ ⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩).2.2
    exact ⟨hw₂, δ, ε, η, g, hδ, hε, hη, hIoo_sub, hg_an, hg_val, hprop, hinj, hg_ext, hη_sub⟩
  · right
    have hw_s : ∀ᶠ s in 𝓝 s₀, (nephroidUnitTangent (nephroidUpperInv (Γ s)).1 -
        nephroidUnitTangent (nephroidUpperInv (Γ s)).2).1 ≠ 0 :=
      ((continuousAt_fst.comp hw_cont).comp hΓ_cont).eventually_ne hw₁
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (isOpen_Ioo.mem_nhds hs₀)
        (Filter.inter_mem (hΓ_cont.preimage_mem_nhds (hV_open.mem_nhds hP₀_V)) hw_s))
    have hIoo_sub : Set.Ioo (s₀ - δ) (s₀ + δ) ⊆ Set.Ioo a b := fun s hs ↦
      (hδ_ball (by rw [Real.ball_eq_Ioo]; exact hs)).1
    have hprop : ∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ),
        (Γ s).2 ∈ Set.Ioo (P₀.2 - ε) (P₀.2 + ε) ∧ Γ s = (g (Γ s).2, (Γ s).2) ∧
          deriv (fun t ↦ (Γ t).2) s ≠ 0 := fun s hs ↦ by
      have hm := hδ_ball (by rw [Real.ball_eq_Ioo]; exact hs)
      obtain ⟨hy1, hy2⟩ := (hg_iff (Γ s) hm.2.1).mp (hL_eq s hm.1)
      exact ⟨hy1, Prod.ext hy2 rfl, (deriv_coord_ne_zero_of_ortho (hΓ_diff s hm.1)
        (hΓ_reg s hm.1) (hdot s hm.1)).2 hm.2.2⟩
    have hinj := injOn_of_deriv_ne_zero (fun s hs ↦ differentiableAt_snd.comp s
      (hΓ_diff s (hIoo_sub hs))) fun s hs ↦ (hprop s hs).2.2
    have hφ_cont : ContinuousOn (fun t ↦ (Γ t).2) (Set.Ioo (s₀ - δ) (s₀ + δ)) := fun s hs ↦
      (differentiableAt_snd.comp s (hΓ_diff s (hIoo_sub hs))).continuousAt.continuousWithinAt
    obtain ⟨η, hη, hη_sub⟩ := image_Ioo_contains_Ioo_of_deriv_ne_zero hδ hφ_cont
      (differentiableAt_snd.comp s₀ (hΓ_diff s₀ hs₀)).hasDerivAt
      (hprop s₀ ⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩).2.2
    exact ⟨hw₁, δ, ε, η, g, hδ, hε, hη, hIoo_sub, hg_an, hg_val, hprop, hinj, hg_ext, hη_sub⟩

private lemma local_uniqueness_coord
    {Γ₁ Γ₂ : ℝ → ℝ × ℝ} {a₁ b₁ a₂ b₂ s₁ s₂ : ℝ} (φ : ℝ × ℝ → ℝ)
    (hφ_cont : Continuous φ) (hφ_diff : ∀ {f : ℝ → ℝ × ℝ} {x : ℝ},
      DifferentiableAt ℝ f x → DifferentiableAt ℝ (fun t ↦ φ (f t)) x)
    (hs₁ : s₁ ∈ Set.Ioo a₁ b₁) (hs₂ : s₂ ∈ Set.Ioo a₂ b₂) (hP₀_eq : Γ₁ s₁ = Γ₂ s₂)
    (hΓ₁_diff : ∀ s ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ Γ₁ s)
    (hΓ₂_diff : ∀ t ∈ Set.Ioo a₂ b₂, DifferentiableAt ℝ Γ₂ t)
    (hder₁ : deriv (fun s ↦ φ (Γ₁ s)) s₁ ≠ 0) (hder₂ : deriv (fun t ↦ φ (Γ₂ t)) s₂ ≠ 0)
    {V : Set (ℝ × ℝ)} (hV_open : IsOpen V) (hP₀_V : Γ₁ s₁ ∈ V)
    {G : ℝ → ℝ × ℝ} (hG_eq₁ : ∀ s, Γ₁ s ∈ V →
      nephroidStringLengthAt (Γ₁ s) = nephroidStringLengthAt (Γ₁ s₁) → Γ₁ s = G (φ (Γ₁ s)))
    (hG_eq₂ : ∀ t, Γ₂ t ∈ V →
      nephroidStringLengthAt (Γ₂ t) = nephroidStringLengthAt (Γ₁ s₁) → Γ₂ t = G (φ (Γ₂ t)))
    (hL₁_eq : ∀ s ∈ Set.Ioo a₁ b₁,
      nephroidStringLengthAt (Γ₁ s) = nephroidStringLengthAt (Γ₁ s₁))
    (hL₂_eq : ∀ t ∈ Set.Ioo a₂ b₂,
      nephroidStringLengthAt (Γ₂ t) = nephroidStringLengthAt (Γ₁ s₁)) :
    ∃ δ₁ δ₂ δ₁' δ₂' : ℝ, 0 < δ₁ ∧ 0 < δ₂ ∧ 0 < δ₁' ∧ 0 < δ₂' ∧
      Set.Ioo (s₁ - δ₁) (s₁ + δ₁) ⊆ Set.Ioo a₁ b₁ ∧
      Set.Ioo (s₂ - δ₂) (s₂ + δ₂) ⊆ Set.Ioo a₂ b₂ ∧
      (∀ s ∈ Set.Ioo (s₁ - δ₁') (s₁ + δ₁'), ∃ t ∈ Set.Ioo (s₂ - δ₂) (s₂ + δ₂), Γ₁ s = Γ₂ t) ∧
      (∀ t ∈ Set.Ioo (s₂ - δ₂') (s₂ + δ₂'), ∃ s ∈ Set.Ioo (s₁ - δ₁) (s₁ + δ₁), Γ₂ t = Γ₁ s) := by
  have hcont₁ : ContinuousAt Γ₁ s₁ := (hΓ₁_diff s₁ hs₁).continuousAt
  have hcont₂ : ContinuousAt Γ₂ s₂ := (hΓ₂_diff s₂ hs₂).continuousAt
  obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem ((isOpen_Ioo (a := a₁) (b := b₁)).mem_nhds hs₁)
      (hcont₁.preimage_mem_nhds (hV_open.mem_nhds hP₀_V)))
  obtain ⟨δ₂, hδ₂, hδ₂_ball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem ((isOpen_Ioo (a := a₂) (b := b₂)).mem_nhds hs₂)
      (hcont₂.preimage_mem_nhds (hV_open.mem_nhds (by simpa [hP₀_eq] using hP₀_V))))
  have hsub₁ : Set.Ioo (s₁ - δ₁) (s₁ + δ₁) ⊆ Set.Ioo a₁ b₁ := fun s hs ↦
    (hδ₁_ball (by rw [Real.ball_eq_Ioo]; exact hs)).1
  have hsub₂ : Set.Ioo (s₂ - δ₂) (s₂ + δ₂) ⊆ Set.Ioo a₂ b₂ := fun t ht ↦
    (hδ₂_ball (by rw [Real.ball_eq_Ioo]; exact ht)).1
  have hgr₁ : ∀ s ∈ Set.Ioo (s₁ - δ₁) (s₁ + δ₁), Γ₁ s = G (φ (Γ₁ s)) := fun s hs ↦ by
    have hm := hδ₁_ball (by rw [Real.ball_eq_Ioo]; exact hs)
    exact hG_eq₁ s hm.2 (hL₁_eq s hm.1)
  have hgr₂ : ∀ t ∈ Set.Ioo (s₂ - δ₂) (s₂ + δ₂), Γ₂ t = G (φ (Γ₂ t)) := fun t ht ↦ by
    have hm := hδ₂_ball (by rw [Real.ball_eq_Ioo]; exact ht)
    exact hG_eq₂ t hm.2 (hL₂_eq t hm.1)
  obtain ⟨η₁, hη₁, hη₁_sub⟩ := image_Ioo_contains_Ioo_of_deriv_ne_zero hδ₁
    (fun s hs ↦ (hφ_diff (hΓ₁_diff s (hsub₁ hs))).continuousAt.continuousWithinAt)
    (hφ_diff (hΓ₁_diff s₁ hs₁)).hasDerivAt hder₁
  obtain ⟨η₂, hη₂, hη₂_sub⟩ := image_Ioo_contains_Ioo_of_deriv_ne_zero hδ₂
    (fun t ht ↦ (hφ_diff (hΓ₂_diff t (hsub₂ ht))).continuousAt.continuousWithinAt)
    (hφ_diff (hΓ₂_diff s₂ hs₂)).hasDerivAt hder₂
  have hpre₁ : (fun s ↦ φ (Γ₁ s)) ⁻¹' Set.Ioo (φ (Γ₂ s₂) - η₂) (φ (Γ₂ s₂) + η₂) ∈ 𝓝 s₁ :=
    (hφ_cont.continuousAt.comp hcont₁).preimage_mem_nhds (by
      rw [← hP₀_eq]; exact isOpen_Ioo.mem_nhds ⟨sub_lt_self _ hη₂, lt_add_of_pos_right _ hη₂⟩)
  have hpre₂ : (fun t ↦ φ (Γ₂ t)) ⁻¹' Set.Ioo (φ (Γ₁ s₁) - η₁) (φ (Γ₁ s₁) + η₁) ∈ 𝓝 s₂ :=
    (hφ_cont.continuousAt.comp hcont₂).preimage_mem_nhds (by
      rw [show (φ ∘ Γ₂) s₂ = φ (Γ₁ s₁) from congrArg φ hP₀_eq.symm]
      exact isOpen_Ioo.mem_nhds ⟨sub_lt_self _ hη₁, lt_add_of_pos_right _ hη₁⟩)
  obtain ⟨δ₁', hδ₁', hδ₁'_ball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem ((isOpen_Ioo (a := s₁ - δ₁) (b := s₁ + δ₁)).mem_nhds
      ⟨sub_lt_self s₁ hδ₁, lt_add_of_pos_right s₁ hδ₁⟩) hpre₁)
  obtain ⟨δ₂', hδ₂', hδ₂'_ball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem ((isOpen_Ioo (a := s₂ - δ₂) (b := s₂ + δ₂)).mem_nhds
      ⟨sub_lt_self s₂ hδ₂, lt_add_of_pos_right s₂ hδ₂⟩) hpre₂)
  refine ⟨δ₁, δ₂, δ₁', δ₂', hδ₁, hδ₂, hδ₁', hδ₂', hsub₁, hsub₂, fun s hs ↦ ?_, fun t ht ↦ ?_⟩
  · have hm := hδ₁'_ball (by rw [Real.ball_eq_Ioo]; exact hs)
    obtain ⟨t, ht, hxt⟩ := hη₂_sub hm.2
    exact ⟨t, ht, by rw [hgr₁ s hm.1, hgr₂ t ht]; exact congrArg G hxt.symm⟩
  · have hm := hδ₂'_ball (by rw [Real.ball_eq_Ioo]; exact ht)
    obtain ⟨s, hs, hxs⟩ := hη₁_sub hm.2
    exact ⟨s, hs, by rw [hgr₂ t hm.1, hgr₁ s hs]; exact congrArg G hxs.symm⟩

/-- **Local uniqueness of enclosing nephroid billiard arcs**: any two enclosing nephroid billiard
arcs `Γ₁`, `Γ₂` passing through `P₀ = Γ₁ s₁ = Γ₂ s₂` share the same local real-analytic trace near
`P₀`, so local neighborhoods of `s₁` and `s₂` are mutually reparameterized. -/
theorem local_uniqueness_nephroid_billiard
    {Γ₁ Γ₂ : ℝ → ℝ × ℝ} {a₁ b₁ a₂ b₂ s₁ s₂ : ℝ} (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (hΓ₁_diff : ∀ s ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ Γ₁ s)
    (hΓ₁_reg : ∀ s ∈ Set.Ioo a₁ b₁, deriv Γ₁ s ≠ 0)
    (hΓ₁_pos : ∀ s ∈ Set.Ioo a₁ b₁, 0 < (Γ₁ s).2)
    (hΓ₁_caus : IsCausticForCurve Γ₁ nephroidHalfClosedCurve (Set.Ioo a₁ b₁) Set.univ)
    (hΓ₁_enc : ∀ s ∈ Set.Ioo a₁ b₁, ∀ q ∈ nephroidHalfRegion,
      Dynamics.planarDet (deriv Γ₁ s) (q - Γ₁ s) ≠ 0)
    (hΓ₂_diff : ∀ s ∈ Set.Ioo a₂ b₂, DifferentiableAt ℝ Γ₂ s)
    (hΓ₂_reg : ∀ s ∈ Set.Ioo a₂ b₂, deriv Γ₂ s ≠ 0)
    (hΓ₂_pos : ∀ s ∈ Set.Ioo a₂ b₂, 0 < (Γ₂ s).2)
    (hΓ₂_caus : IsCausticForCurve Γ₂ nephroidHalfClosedCurve (Set.Ioo a₂ b₂) Set.univ)
    (hΓ₂_enc : ∀ s ∈ Set.Ioo a₂ b₂, ∀ q ∈ nephroidHalfRegion,
      Dynamics.planarDet (deriv Γ₂ s) (q - Γ₂ s) ≠ 0)
    (hs₁ : s₁ ∈ Set.Ioo a₁ b₁) (hs₂ : s₂ ∈ Set.Ioo a₂ b₂) (hP₀_eq : Γ₁ s₁ = Γ₂ s₂) :
    ∃ δ₁ δ₂ δ₁' δ₂' : ℝ, 0 < δ₁ ∧ 0 < δ₂ ∧ 0 < δ₁' ∧ 0 < δ₂' ∧
      Set.Ioo (s₁ - δ₁) (s₁ + δ₁) ⊆ Set.Ioo a₁ b₁ ∧
      Set.Ioo (s₂ - δ₂) (s₂ + δ₂) ⊆ Set.Ioo a₂ b₂ ∧
      (∀ s ∈ Set.Ioo (s₁ - δ₁') (s₁ + δ₁'), ∃ t ∈ Set.Ioo (s₂ - δ₂) (s₂ + δ₂), Γ₁ s = Γ₂ t) ∧
      (∀ t ∈ Set.Ioo (s₂ - δ₂') (s₂ + δ₂'), ∃ s ∈ Set.Ioo (s₁ - δ₁) (s₁ + δ₁), Γ₂ t = Γ₁ s) := by
  let P₀ := Γ₁ s₁
  have hP₀ : P₀ ∈ nephroidExteriorUpper :=
    mem_nephroidExteriorUpper_of_planarDet_ne_zero (hΓ₁_pos s₁ hs₁) (hΓ₁_enc s₁ hs₁)
  obtain ⟨_, _, _, hL₁_const, hdot₁⟩ :=
    nephroidStringLengthAt_const_of_isCausticForCurve hab₁ hΓ₁_diff hΓ₁_reg hΓ₁_pos hΓ₁_caus hΓ₁_enc
  obtain ⟨_, _, _, hL₂_const, hdot₂⟩ :=
    nephroidStringLengthAt_const_of_isCausticForCurve hab₂ hΓ₂_diff hΓ₂_reg hΓ₂_pos hΓ₂_caus hΓ₂_enc
  have hL₁_eq : ∀ s ∈ Set.Ioo a₁ b₁, nephroidStringLengthAt (Γ₁ s) = nephroidStringLengthAt P₀ :=
    fun s hs ↦ (hL₁_const s hs).trans (hL₁_const s₁ hs₁).symm
  have hL₂_eq : ∀ t ∈ Set.Ioo a₂ b₂, nephroidStringLengthAt (Γ₂ t) = nephroidStringLengthAt P₀ :=
    fun t ht ↦ (hL₂_const t ht).trans ((hL₂_const s₂ hs₂).symm.trans (by rw [← hP₀_eq]))
  have hdot₂_at := hdot₂ s₂ hs₂
  rw [← hP₀_eq] at hdot₂_at
  rcases exists_analytic_levelCurve_nephroidStringLengthAt hP₀ with
    ⟨hw₂, _, V, g, _, hV_open, hP₀_V, _, _, _, _, hg_iff⟩ |
    ⟨hw₁, _, V, g, _, hV_open, hP₀_V, _, _, _, _, hg_iff⟩
  · exact local_uniqueness_coord Prod.fst continuous_fst
      (fun {f x} hf ↦ differentiableAt_fst.comp x hf) hs₁ hs₂ hP₀_eq hΓ₁_diff hΓ₂_diff
      ((deriv_coord_ne_zero_of_ortho (hΓ₁_diff s₁ hs₁) (hΓ₁_reg s₁ hs₁) (hdot₁ s₁ hs₁)).1 hw₂)
      ((deriv_coord_ne_zero_of_ortho (hΓ₂_diff s₂ hs₂) (hΓ₂_reg s₂ hs₂) hdot₂_at).1 hw₂)
      hV_open hP₀_V (G := fun x ↦ (x, g x))
      (fun s hsV hsL ↦ Prod.ext rfl ((hg_iff (Γ₁ s) hsV).mp hsL).2)
      (fun t htV htL ↦ Prod.ext rfl ((hg_iff (Γ₂ t) htV).mp htL).2)
      hL₁_eq hL₂_eq
  · exact local_uniqueness_coord Prod.snd continuous_snd
      (fun {f x} hf ↦ differentiableAt_snd.comp x hf) hs₁ hs₂ hP₀_eq hΓ₁_diff hΓ₂_diff
      ((deriv_coord_ne_zero_of_ortho (hΓ₁_diff s₁ hs₁) (hΓ₁_reg s₁ hs₁) (hdot₁ s₁ hs₁)).2 hw₁)
      ((deriv_coord_ne_zero_of_ortho (hΓ₂_diff s₂ hs₂) (hΓ₂_reg s₂ hs₂) hdot₂_at).2 hw₁)
      hV_open hP₀_V (G := fun y ↦ (g y, y))
      (fun s hsV hsL ↦ Prod.ext ((hg_iff (Γ₁ s) hsV).mp hsL).2 rfl)
      (fun t htV htL ↦ Prod.ext ((hg_iff (Γ₂ t) htV).mp htL).2 rfl)
      hL₁_eq hL₂_eq

/-- **Graph smoothness and local uniqueness**: if two differentiable graph arcs `x ↦ (x, f₁ x)`
and `x ↦ (x, f₂ x)` on `Set.Ioo a b` have `nephroidHalfClosedCurve` as an enclosing caustic and
pass through `(x₀, f₁ x₀) = (x₀, f₂ x₀)` (`x₀ ∈ Set.Ioo a b`), then both `f₁` and `f₂` are
real-analytic (hence `C^∞` smooth) at `x₀` and agree on a neighborhood of `x₀`. -/
theorem local_uniqueness_nephroid_billiard_graph
    {f₁ f₂ : ℝ → ℝ} {a b x₀ : ℝ} (hab : a < b) (hx₀ : x₀ ∈ Set.Ioo a b)
    (hf₁_diff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f₁ x)
    (hf₂_diff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f₂ x)
    (hf₁_pos : ∀ x ∈ Set.Ioo a b, 0 < f₁ x)
    (hf₂_pos : ∀ x ∈ Set.Ioo a b, 0 < f₂ x)
    (hf₁_caus : IsCausticForCurve (fun x ↦ (x, f₁ x))
      nephroidHalfClosedCurve (Set.Ioo a b) Set.univ)
    (hf₂_caus : IsCausticForCurve (fun x ↦ (x, f₂ x))
      nephroidHalfClosedCurve (Set.Ioo a b) Set.univ)
    (hf₁_enc : ∀ x ∈ Set.Ioo a b, ∀ q ∈ nephroidHalfRegion,
      Dynamics.planarDet (deriv (fun t ↦ (t, f₁ t)) x) (q - (x, f₁ x)) ≠ 0)
    (hf₂_enc : ∀ x ∈ Set.Ioo a b, ∀ q ∈ nephroidHalfRegion,
      Dynamics.planarDet (deriv (fun t ↦ (t, f₂ t)) x) (q - (x, f₂ x)) ≠ 0)
    (heq : f₁ x₀ = f₂ x₀) :
    AnalyticAt ℝ f₁ x₀ ∧ AnalyticAt ℝ f₂ x₀ ∧
      ContDiffAt ℝ ∞ f₁ x₀ ∧ ContDiffAt ℝ ∞ f₂ x₀ ∧ f₁ =ᶠ[𝓝 x₀] f₂ := by
  let Γ₁ : ℝ → ℝ × ℝ := fun x ↦ (x, f₁ x)
  let Γ₂ : ℝ → ℝ × ℝ := fun x ↦ (x, f₂ x)
  have hΓ₁_diff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ Γ₁ x :=
    fun x hx ↦ differentiableAt_id.prodMk (hf₁_diff x hx)
  have hΓ₂_diff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ Γ₂ x :=
    fun x hx ↦ differentiableAt_id.prodMk (hf₂_diff x hx)
  have hΓ₁_reg : ∀ x ∈ Set.Ioo a b, deriv Γ₁ x ≠ 0 := fun x hx h0 ↦ by
    have h1 := (hasDerivAt_prodMk (hasDerivAt_id' x) (hf₁_diff x hx).hasDerivAt).deriv
    have hfst := congrArg Prod.fst (h1.symm.trans h0)
    norm_num at hfst
  have hΓ₂_reg : ∀ x ∈ Set.Ioo a b, deriv Γ₂ x ≠ 0 := fun x hx h0 ↦ by
    have h1 := (hasDerivAt_prodMk (hasDerivAt_id' x) (hf₂_diff x hx).hasDerivAt).deriv
    have hfst := congrArg Prod.fst (h1.symm.trans h0)
    norm_num at hfst
  obtain ⟨_, _, _, hL₁, hdot₁⟩ := nephroidStringLengthAt_const_of_isCausticForCurve hab
    hΓ₁_diff hΓ₁_reg hf₁_pos hf₁_caus hf₁_enc
  obtain ⟨_, _, _, hL₂, _⟩ := nephroidStringLengthAt_const_of_isCausticForCurve hab
    hΓ₂_diff hΓ₂_reg hf₂_pos hf₂_caus hf₂_enc
  let P₀ : ℝ × ℝ := (x₀, f₁ x₀)
  have hP₀ : P₀ ∈ nephroidExteriorUpper :=
    mem_nephroidExteriorUpper_of_planarDet_ne_zero (hf₁_pos x₀ hx₀) (hf₁_enc x₀ hx₀)
  have hw₂ : (nephroidUnitTangent (nephroidUpperInv P₀).1 -
      nephroidUnitTangent (nephroidUpperInv P₀).2).2 ≠ 0 := by
    intro hw0
    have h0 := hdot₁ x₀ hx₀
    rw [Dynamics.planarDot_apply] at h0
    have h1 : deriv Γ₁ x₀ = (1, deriv f₁ x₀) :=
      (hasDerivAt_prodMk (hasDerivAt_id' x₀) (hf₁_diff x₀ hx₀).hasDerivAt).deriv
    change (deriv Γ₁ x₀).1 * _ + (deriv Γ₁ x₀).2 * _ = 0 at h0
    rw [h1, hw0, mul_zero, add_zero, one_mul] at h0
    exact nephroidUnitTangent_sub_ne_zero (nephroidUpperInv_mem hP₀) (Prod.ext h0 hw0)
  obtain ⟨ε, V, g, hε, hV_open, hP₀_V, _, hg_an, _, _, hg_iff⟩ :=
    exists_analytic_levelCurve_nephroidStringLengthAt_snd hP₀ hw₂
  have hfg₁ : f₁ =ᶠ[𝓝 x₀] g := by
    filter_upwards [Filter.inter_mem (isOpen_Ioo.mem_nhds hx₀)
      ((hΓ₁_diff x₀ hx₀).continuousAt.preimage_mem_nhds (hV_open.mem_nhds hP₀_V))] with x hx
    exact ((hg_iff (Γ₁ x) hx.2).mp ((hL₁ x hx.1).trans (hL₁ x₀ hx₀).symm)).2
  have hfg₂ : f₂ =ᶠ[𝓝 x₀] g := by
    have hP₀_V' : Γ₂ x₀ ∈ V := by simpa [Γ₂, ← heq] using hP₀_V
    filter_upwards [Filter.inter_mem (isOpen_Ioo.mem_nhds hx₀)
      ((hΓ₂_diff x₀ hx₀).continuousAt.preimage_mem_nhds (hV_open.mem_nhds hP₀_V'))] with x hx
    have hLx : nephroidStringLengthAt (Γ₂ x) = nephroidStringLengthAt P₀ :=
      (hL₂ x hx.1).trans ((hL₂ x₀ hx₀).symm.trans (by simp [Γ₂, P₀, heq]))
    exact ((hg_iff (Γ₂ x) hx.2).mp hLx).2
  have hg_at : AnalyticAt ℝ g x₀ := hg_an x₀ ⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩
  have hf₁_at : AnalyticAt ℝ f₁ x₀ := hg_at.congr hfg₁.symm
  have hf₂_at : AnalyticAt ℝ f₂ x₀ := hg_at.congr hfg₂.symm
  exact ⟨hf₁_at, hf₂_at, hf₁_at.contDiffAt, hf₂_at.contDiffAt, hfg₁.trans hfg₂.symm⟩

end LocalLevelCurves

end Papers.arxiv_2608_07603

end
