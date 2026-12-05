module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Elbau, Noemi Naujoks, "Invertibility
   of the Fourier diffraction relation in raster scan diffraction tomography", arXiv:2602.17344,
   https://arxiv.org/abs/2602.17344, DOI: https://doi.org/10.1088/1361-6420/aea594. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17344.Defs
public import Papers.arxiv_2602_17344.ThreeDimImplicit

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Three-Dimensional Uniqueness for the Fourier Diffraction Relation

Uniqueness theory for the three-dimensional homogeneous Fourier diffraction system on
`regionYOne k₀ ω ν ∪ regionYTwo k₀ ω ν`.

## Main declarations

* `fourByFourMatrix`, `fourByFourMatrix_det`, `fourByFourMatrix_mulVec_eq_zero`: the closed `4 × 4`
  homogeneous linear system induced by the local implicit parameterization `(η̂, σ̂)` and its
  determinant formula.
* `exists_contDiffOn_log_near`: local `C²` logarithm branch of a nonvanishing `C²` coefficient
  function `b` near `σ ∈ Σ₂`.
* `thB`: second-order partial differential equation satisfied by `c = log b` at `σ` when the
  `4 × 4` determinant vanishes identically near `(0, 0, 0)`.
* `thC`: vanishing of the directional derivative `fderiv ℝ b σ (ν ×₃ σ)` when the `4 × 4`
  determinant vanishes near `(0, 0, 0)`.
* `eq_zero_of_fderiv_cross3_ne_zero`: pointwise vanishing `g (η - σ) = 0` at linearly independent
  triples `(η, σ, ν)` with `fderiv ℝ b σ (ν ×₃ σ) ≠ 0`.
* `eq_zero_on_union_three`: global uniqueness `g = 0` on `regionYOne k₀ ω ν ∪ regionYTwo k₀ ω ν`
  for continuous homogeneous solutions when `{σ ∈ Σ₂ | ∇b(σ) ∉ ℂ π_σ ν}` is dense in `Σ₂`.

## Source correspondence

`uniqueness.tex` (Section 5):
* `\label{cor:closed}`: `fourByFourMatrix`, `fourByFourMatrix_det`,
  `fourByFourMatrix_mulVec_eq_zero` (`fourByFourMatrix_mulVec_eq_zero` omits the unused
  `Continuous g` assumption, which is only used starting at `\label{prop:uq3}`).
* `\label{thB}`: `thB`.
* `\label{thC}`: `thC` (proved algebraically via polynomial elimination without complex
  analyticity).
* `\label{prop:uq3}`: `eq_zero_of_fderiv_cross3_ne_zero`.
* `\label{thm:uq3}`: `eq_zero_on_union_three`.

-/

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace Topology Matrix

namespace Papers.arxiv_2602_17344

/-! ### Four-by-four closed system (`\label{cor:closed}`) -/

/-- The `4 × 4` coefficient matrix `B(w, δ, ε)` associated with the local implicit
parameterization `σ̂` (`\label{cor:closed}`). -/
noncomputable def fourByFourMatrix (b : Euc 3 → ℂ) (σHat : Euc 3 × ℝ × ℝ → Euc 3)
    (w : Euc 3) (δ ε : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => b (σHat (w, 0, 0))
    | 0, 2 => 1
    | 1, 0 => b (σHat (w, 0, ε))
    | 1, 3 => 1
    | 2, 1 => b (σHat (w, δ, 0))
    | 2, 2 => 1
    | 3, 1 => b (σHat (w, δ, ε))
    | 3, 3 => 1
    | _, _ => 0

theorem fourByFourMatrix_def (b : Euc 3 → ℂ) (σHat : Euc 3 × ℝ × ℝ → Euc 3)
    (w : Euc 3) (δ ε : ℝ) :
    fourByFourMatrix b σHat w δ ε =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => b (σHat (w, 0, 0))
        | 0, 2 => 1
        | 1, 0 => b (σHat (w, 0, ε))
        | 1, 3 => 1
        | 2, 1 => b (σHat (w, δ, 0))
        | 2, 2 => 1
        | 3, 1 => b (σHat (w, δ, ε))
        | 3, 3 => 1
        | _, _ => 0 :=
  rfl

@[simp, grind =]
theorem fourByFourMatrix_apply (b : Euc 3 → ℂ) (σHat : Euc 3 × ℝ × ℝ → Euc 3)
    (w : Euc 3) (δ ε : ℝ) (i j : Fin 4) :
    fourByFourMatrix b σHat w δ ε i j =
      match i, j with
        | 0, 0 => b (σHat (w, 0, 0))
        | 0, 2 => 1
        | 1, 0 => b (σHat (w, 0, ε))
        | 1, 3 => 1
        | 2, 1 => b (σHat (w, δ, 0))
        | 2, 2 => 1
        | 3, 1 => b (σHat (w, δ, ε))
        | 3, 3 => 1
        | _, _ => 0 :=
  rfl

/-- Determinant of the `4 × 4` system matrix `fourByFourMatrix b σHat w δ ε`. -/
theorem fourByFourMatrix_det (b : Euc 3 → ℂ) (σHat : Euc 3 × ℝ × ℝ → Euc 3)
    (w : Euc 3) (δ ε : ℝ) :
    (fourByFourMatrix b σHat w δ ε).det =
      b (σHat (w, 0, ε)) * b (σHat (w, δ, 0)) - b (σHat (w, 0, 0)) * b (σHat (w, δ, ε)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  simp only [Fin.succAbove]
  norm_num
  ring

/-- Any homogeneous solution `g` satisfies the closed `4 × 4` linear system induced by
`threeDimSigmaHat` (`\label{cor:closed}`). Note that continuity of `g` is not needed here. -/
theorem fourByFourMatrix_mulVec_eq_zero {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3}
    (hν : ‖ν‖ = 1) (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) {b g : Euc 3 → ℂ}
    (hg : IsHomSolution k₀ ω ν b g) {w : Euc 3} (hw : w ∈ threeDimNbhdU k₀ ω ν η σ)
    {δ ε : ℝ} (hδ : δ ∈ threeDimNbhdJ k₀ ω ν η σ) (hε : ε ∈ threeDimNbhdJ k₀ ω ν η σ) :
    fourByFourMatrix b (threeDimSigmaHat k₀ ω ν η σ) w δ ε *ᵥ
        ![g ((η - σ) + w), g ((η - σ) + w + δ • ν),
          g ((η - householderReflect ν σ) + w), g ((η - householderReflect ν σ) + w + ε • ν)] =
      0 := by
  have h0J : (0 : ℝ) ∈ threeDimNbhdJ k₀ ω ν η σ := zero_mem_threeDimNbhdJ k₀ ω ν η σ
  have heq : ∀ δ' ∈ threeDimNbhdJ k₀ ω ν η σ, ∀ ε' ∈ threeDimNbhdJ k₀ ω ν η σ,
      b (threeDimSigmaHat k₀ ω ν η σ (w, δ', ε')) * g ((η - σ) + w + δ' • ν) +
        g ((η - householderReflect ν σ) + w + ε' • ν) = 0 := by
    intro δ' hδ' ε' hε'
    have hp : (w, δ', ε') ∈ threeDimNbhdU k₀ ω ν η σ ×ˢ
        (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ) := ⟨hw, hδ', hε'⟩
    have hη_mem := threeDimEtaHat_mem_hemisphere hk₀ hν hη hσ hlin hp
    have hσ_mem := threeDimSigmaHat_mem_sigmaTwo hk₀ hν hη hσ hlin hp
    have hsub1 := threeDimEtaHat_sub_threeDimSigmaHat hk₀ hν hη hσ hlin hp
    have hsub2 := threeDimEtaHat_sub_householderReflect_threeDimSigmaHat hk₀ hν hη hσ hlin hp
    have hsol := hg.2 _ hη_mem _ hσ_mem
    rwa [hsub1, hsub2] at hsol
  ext i
  fin_cases i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using by
      simpa [zero_smul, add_zero] using heq 0 h0J 0 h0J
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using by
      simpa [zero_smul, add_zero] using heq 0 h0J ε hε
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using by
      simpa [zero_smul, add_zero] using heq δ hδ 0 h0J
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using heq δ hδ ε hε

/-! ### Local logarithm and second-order PDE (`\label{thB}`) -/

/-- Existence of a local `C²` logarithm branch `c` of `b` near any `σ ∈ Σ₂`. -/
theorem exists_contDiffOn_log_near {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν σ : Euc 3} (hν : ‖ν‖ = 1)
    {χ : ℝ} (hχ : 0 < χ) (hχ₁ : χ < 1) {b : Euc 3 → ℂ}
    (hb_nv : NonvanishingOnSigmaTwoNbhd k₀ ω ν χ b)
    (hb_cd : ContDiffOn ℝ 2 b (sigmaTwoNbhd k₀ ω ν χ)) (hσ : σ ∈ sigmaTwo k₀ ω ν) :
    ∃ W : Set (Euc 3), IsOpen W ∧ σ ∈ W ∧ W ⊆ sigmaTwoNbhd k₀ ω ν χ ∧
      ∃ c : Euc 3 → ℂ, ContDiffOn ℝ 2 c W ∧ ∀ x ∈ W, Complex.exp (c x) = b x := by
  have hS_open : IsOpen (sigmaTwoNbhd k₀ ω ν χ) := isOpen_sigmaTwoNbhd hk₀ hν hχ₁
  have hσ_mem : σ ∈ sigmaTwoNbhd k₀ ω ν χ := subset_sigmaTwoNbhd hχ hσ
  have hbσ_ne : b σ ≠ 0 := ne_zero_of_nonvanishing hb_nv hχ hσ
  have hcont : ContinuousAt (fun x ↦ b x / b σ) σ :=
    (hb_cd.continuousOn.continuousAt (hS_open.mem_nhds hσ_mem)).div_const (b σ)
  have hslit_nhds : (fun x ↦ b x / b σ) ⁻¹' Complex.slitPlane ∈ 𝓝 σ :=
    hcont.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds (by
      rw [div_self hbσ_ne]; exact Complex.one_mem_slitPlane))
  obtain ⟨W₀, hW₀_sub, hW₀_open, hσ_W₀⟩ := mem_nhds_iff.1 hslit_nhds
  refine ⟨W₀ ∩ sigmaTwoNbhd k₀ ω ν χ, hW₀_open.inter hS_open, ⟨hσ_W₀, hσ_mem⟩,
    Set.inter_subset_right, fun x ↦ Complex.log (b x / b σ) + Complex.log (b σ), ?_, ?_⟩
  · intro x hx
    have hx_slit : b x / b σ ∈ Complex.slitPlane := hW₀_sub hx.1
    have hlog_cd : ContDiffAt ℝ 2 Complex.log (b x / b σ) :=
      (Complex.contDiffAt_log hx_slit).restrict_scalars ℝ
    have hdiv_cd : ContDiffAt ℝ 2 (fun y ↦ b y / b σ) x :=
      ((hb_cd.contDiffAt (hS_open.mem_nhds hx.2))).div_const (b σ)
    exact ((hlog_cd.comp x hdiv_cd).add contDiffAt_const).contDiffWithinAt
  · intro x hx
    have hx_slit : b x / b σ ∈ Complex.slitPlane := hW₀_sub hx.1
    have hx_ne : b x / b σ ≠ 0 := Complex.slitPlane_ne_zero hx_slit
    rw [Complex.exp_add, Complex.exp_log hx_ne, Complex.exp_log hbσ_ne, div_mul_cancel₀ _ hbσ_ne]

private lemma cross3_ne_zero_of_linearIndependent {η σ ν : Euc 3}
    (hlin : LinearIndependent ℝ ![η, σ, ν]) : cross3 ν σ ≠ 0 := by
  intro h0
  have htp := (triple_product_ne_zero_iff_linearIndependent η σ ν).2 hlin
  have h0' : cross3 σ ν = 0 := by rw [cross3_anticomm, h0, neg_zero]
  rw [h0', inner_zero_right] at htp
  exact htp rfl

private lemma norm_cos_smul_add_sin_smul {k₀ : ℝ} (hk₀ : 0 < k₀) {a b : Euc 3}
    (ha : ‖a‖ = k₀) (hb : ‖b‖ = k₀) (hab : ⟪a, b⟫_ℝ = 0) (θ : ℝ) :
    ‖Real.cos θ • a + Real.sin θ • b‖ = k₀ := by
  have hsq : ‖Real.cos θ • a + Real.sin θ • b‖ ^ 2 = k₀ ^ 2 := by
    have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm, hab]
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hab, hba, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, hb]
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith
  nlinarith [norm_nonneg (Real.cos θ • a + Real.sin θ • b), hk₀]

private lemma norm_rescaled_vec {k₀ : ℝ} (hk₀ : 0 < k₀) {v : Euc 3} (hv : v ≠ 0) :
    ‖(k₀ / ‖v‖) • v‖ = k₀ := by
  rw [norm_smul, Real.norm_of_nonneg (div_pos hk₀ (norm_pos_iff.2 hv)).le,
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]

private lemma inner_cos_smul_add_sin_smul_orth {k₀ : ℝ} {a v : Euc 3} (hv : v ≠ 0)
    (hav : ⟪a, v⟫_ℝ = 0) (θ : ℝ) :
    ⟪Real.cos θ • a + Real.sin θ • ((k₀ / ‖v‖) • v), v⟫_ℝ = Real.sin θ * (k₀ * ‖v‖) := by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hav, mul_zero, zero_add,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.2 hv]

private lemma isOpen_threeDimDomain (k₀ : ℝ) (ω ν η σ : Euc 3) :
    IsOpen (threeDimNbhdU k₀ ω ν η σ ×ˢ
      (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ)) :=
  (isOpen_threeDimNbhdU k₀ ω ν η σ).prod
    ((isOpen_threeDimNbhdJ k₀ ω ν η σ).prod (isOpen_threeDimNbhdJ k₀ ω ν η σ))

private lemma hasDerivAt_slice_eps_local {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3}
    (hν : ‖ν‖ = 1) (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) (p : Euc 3 × ℝ × ℝ)
    (hp : p ∈ threeDimNbhdU k₀ ω ν η σ ×ˢ
      (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ)) :
    HasDerivAt (fun e ↦ threeDimSigmaHat k₀ ω ν η σ (p.1, p.2.1, e))
      (partialEps (threeDimSigmaHat k₀ ω ν η σ) p) p.2.2 := by
  have hfAt : DifferentiableAt ℝ (threeDimSigmaHat k₀ ω ν η σ) p :=
    ((contDiffOn_threeDimSigmaHat hk₀ hν hη hσ hlin).contDiffAt
      ((isOpen_threeDimDomain k₀ ω ν η σ).mem_nhds hp)).differentiableAt (by simp)
  rw [partialEps_def, fderiv_apply_one_eq_deriv]
  exact (hfAt.comp p.2.2 ((differentiableAt_const p.1).prodMk
    ((differentiableAt_const p.2.1).prodMk differentiableAt_id))).hasDerivAt

private lemma hasDerivAt_slice_delta_local {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3}
    (hν : ‖ν‖ = 1) (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) (p : Euc 3 × ℝ × ℝ)
    (hp : p ∈ threeDimNbhdU k₀ ω ν η σ ×ˢ
      (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ)) :
    HasDerivAt (fun d ↦ threeDimSigmaHat k₀ ω ν η σ (p.1, d, p.2.2))
      (partialDelta (threeDimSigmaHat k₀ ω ν η σ) p) p.2.1 := by
  have hfAt : DifferentiableAt ℝ (threeDimSigmaHat k₀ ω ν η σ) p :=
    ((contDiffOn_threeDimSigmaHat hk₀ hν hη hσ hlin).contDiffAt
      ((isOpen_threeDimDomain k₀ ω ν η σ).mem_nhds hp)).differentiableAt (by simp)
  rw [partialDelta_def, fderiv_apply_one_eq_deriv]
  exact (hfAt.comp p.2.1 ((differentiableAt_const p.1).prodMk
    (differentiableAt_id.prodMk (differentiableAt_const p.2.2)))).hasDerivAt

private lemma hasDerivAt_partialEps_delta_local {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3}
    (hν : ‖ν‖ = 1) (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) (p : Euc 3 × ℝ × ℝ)
    (hp : p ∈ threeDimNbhdU k₀ ω ν η σ ×ˢ
      (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ)) :
    HasDerivAt (fun d ↦ partialEps (threeDimSigmaHat k₀ ω ν η σ) (p.1, d, p.2.2))
      (partialDeltaEps (threeDimSigmaHat k₀ ω ν η σ) p) p.2.1 := by
  let S := threeDimNbhdU k₀ ω ν η σ ×ˢ
    (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ)
  let σHat := threeDimSigmaHat k₀ ω ν η σ
  have hS : IsOpen S := (isOpen_threeDimNbhdU k₀ ω ν η σ).prod
    ((isOpen_threeDimNbhdJ k₀ ω ν η σ).prod (isOpen_threeDimNbhdJ k₀ ω ν η σ))
  have hcd := contDiffOn_threeDimSigmaHat hk₀ hν hη hσ hlin
  have hev : partialEps σHat =ᶠ[𝓝 p] fun q ↦ fderiv ℝ σHat q (0, 0, 1) := by
    filter_upwards [hS.mem_nhds hp] with q hq
    have hqAt : DifferentiableAt ℝ σHat q :=
      (hcd.contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp)
    have hcurve : HasDerivAt (fun e ↦ (q.1, q.2.1, e)) (0, 0, 1) q.2.2 :=
      (hasDerivAt_const q.2.2 q.1).prodMk
        ((hasDerivAt_const q.2.2 q.2.1).prodMk (hasDerivAt_id q.2.2))
    have hcomp : HasDerivAt (fun e ↦ σHat (q.1, q.2.1, e)) (fderiv ℝ σHat q (0, 0, 1)) q.2.2 :=
      hqAt.hasFDerivAt.comp_hasDerivAt q.2.2 hcurve
    rw [partialEps_def, fderiv_apply_one_eq_deriv, hcomp.deriv]
  have hdiff_fd : DifferentiableAt ℝ (fun q ↦ fderiv ℝ σHat q (0, 0, 1)) p :=
    ((hcd.contDiffAt (hS.mem_nhds hp)).hasFDerivAt_fderiv
      (by simp)).differentiableAt.clm_apply (differentiableAt_const _)
  have hdiff_pe : DifferentiableAt ℝ (partialEps σHat) p :=
    hdiff_fd.congr_of_eventuallyEq hev
  have hdiff_d : DifferentiableAt ℝ (fun d ↦ partialEps σHat (p.1, d, p.2.2)) p.2.1 := by
    change DifferentiableAt ℝ (partialEps σHat ∘ fun d ↦ (p.1, d, p.2.2)) p.2.1
    exact hdiff_pe.comp p.2.1
      ((differentiableAt_const p.1).prodMk
        (differentiableAt_id.prodMk (differentiableAt_const p.2.2)))
  rw [partialDeltaEps_def, partialDelta_def, fderiv_apply_one_eq_deriv]
  exact hdiff_d.hasDerivAt

private lemma fderiv_eq_exp_mul_fderiv_of_exp_eq {b c : Euc 3 → ℂ} {W : Set (Euc 3)}
    (hW : IsOpen W) {σ : Euc 3} (hσW : σ ∈ W) (hc_cd : ContDiffOn ℝ 2 c W)
    (hc_exp : ∀ x ∈ W, Complex.exp (c x) = b x) (v : Euc 3) :
    fderiv ℝ b σ v = Complex.exp (c σ) * fderiv ℝ c σ v := by
  have hc_diff : DifferentiableAt ℝ c σ :=
    (hc_cd.contDiffAt (hW.mem_nhds hσW)).differentiableAt (by norm_num)
  have hev : (fun x ↦ Complex.exp (c x)) =ᶠ[𝓝 σ] b :=
    Filter.eventuallyEq_of_mem (hW.mem_nhds hσW) fun x hx ↦ hc_exp x hx
  have hfd := (hc_diff.hasFDerivAt.cexp.congr_of_eventuallyEq hev.symm).fderiv
  simpa [smul_eq_mul] using congrArg (fun L : Euc 3 →L[ℝ] ℂ ↦ L v) hfd

private lemma fderiv_log_apply_self_eq_zero {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν σ : Euc 3}
    (hν : ‖ν‖ = 1) {χ : ℝ} (hχ : 0 < χ) (hχ₁ : χ < 1) {b c : Euc 3 → ℂ}
    (hb_rad : IsRadialOnSigmaTwo k₀ ω ν χ b)
    (hb_nv : NonvanishingOnSigmaTwoNbhd k₀ ω ν χ b)
    (hb_cd : ContDiffOn ℝ 2 b (sigmaTwoNbhd k₀ ω ν χ))
    (hσ : σ ∈ sigmaTwo k₀ ω ν) {W : Set (Euc 3)} (hW : IsOpen W) (hσW : σ ∈ W)
    (hc_cd : ContDiffOn ℝ 2 c W) (hc_exp : ∀ x ∈ W, Complex.exp (c x) = b x) :
    fderiv ℝ c σ σ = 0 := by
  have hb_diff : DifferentiableAt ℝ b σ :=
    (hb_cd.contDiffAt ((isOpen_sigmaTwoNbhd hk₀ hν hχ₁).mem_nhds
      (subset_sigmaTwoNbhd hχ hσ))).differentiableAt (by norm_num)
  have hf_eq := fderiv_eq_exp_mul_fderiv_of_exp_eq hW hσW hc_cd hc_exp σ
  have hb_zero : fderiv ℝ b σ σ = 0 :=
    fderiv_apply_self_eq_zero_of_isRadialOnSigmaTwo hb_rad hχ hσ hb_diff
  have hexp_ne : Complex.exp (c σ) ≠ 0 := by
    rw [hc_exp σ hσW]
    exact ne_zero_of_nonvanishing hb_nv hχ hσ
  rw [hb_zero, eq_comm, mul_eq_zero] at hf_eq
  exact hf_eq.resolve_left hexp_ne

/-- Second-order PDE satisfied by a local `C²` logarithm `c` of `b` when the `4 × 4`
determinant vanishes near `(0, 0, 0)` (`\label{thB}`). Note that the second term carries a `+`
sign (correcting the `-` typo in `uniqueness.tex` line 227). -/
theorem thB {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3} (hν : ‖ν‖ = 1) {χ : ℝ} (hχ : 0 < χ)
    (hχ₁ : χ < 1) {b : Euc 3 → ℂ} (hb_rad : IsRadialOnSigmaTwo k₀ ω ν χ b)
    (hb_nv : NonvanishingOnSigmaTwoNbhd k₀ ω ν χ b)
    (hb_cd : ContDiffOn ℝ 2 b (sigmaTwoNbhd k₀ ω ν χ))
    (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) {U' : Set (Euc 3)}
    (hU'sub : U' ⊆ threeDimNbhdU k₀ ω ν η σ) {J' : Set ℝ}
    (hJ' : IsOpen J') (h0J' : (0 : ℝ) ∈ J') (hJ'sub : J' ⊆ threeDimNbhdJ k₀ ω ν η σ)
    (hdet : ∀ w ∈ U', ∀ δ ∈ J', ∀ ε ∈ J',
      b (threeDimSigmaHat k₀ ω ν η σ (w, δ, ε)) /
          b (threeDimSigmaHat k₀ ω ν η σ (w, 0, ε)) =
        b (threeDimSigmaHat k₀ ω ν η σ (w, δ, 0)) /
          b (threeDimSigmaHat k₀ ω ν η σ (w, 0, 0)))
    {W : Set (Euc 3)} (hW : IsOpen W) (hσW : σ ∈ W) {c : Euc 3 → ℂ}
    (hc_cd : ContDiffOn ℝ 2 c W) (hc_exp : ∀ x ∈ W, Complex.exp (c x) = b x)
    {etaTilde : Euc 3} (hEtaTilde : etaTilde ∈ hemisphere k₀ (stdLastBasis 3))
    (hw : -η + etaTilde ∈ U') :
    (-((1 / (2 * coeffMu ν σ etaTilde) : ℝ) : ℂ)) *
        fderiv ℝ (fderiv ℝ c) σ (cross3 etaTilde σ) (cross3 etaTilde σ) +
      ((⟪etaTilde, ν⟫_ℝ / coeffMu ν σ etaTilde : ℝ) : ℂ) *
        fderiv ℝ (fderiv ℝ c) σ (cross3 etaTilde σ) (cross3 ν σ) +
      (coeffAlpha ν σ etaTilde : ℂ) * fderiv ℝ c σ (cross3 etaTilde σ) +
      (coeffBeta k₀ ν σ etaTilde : ℂ) * fderiv ℝ c σ (cross3 ν σ) = 0 := by
  let w : Euc 3 := -η + etaTilde
  let σHat := threeDimSigmaHat k₀ ω ν η σ
  have hwU : w ∈ threeDimNbhdU k₀ ω ν η σ := hU'sub hw
  have hS_open : IsOpen (threeDimNbhdU k₀ ω ν η σ ×ˢ
      (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ)) :=
    (isOpen_threeDimNbhdU k₀ ω ν η σ).prod
      ((isOpen_threeDimNbhdJ k₀ ω ν η σ).prod (isOpen_threeDimNbhdJ k₀ ω ν η σ))
  have hσ_sub : σHat (w, 0, 0) = σ :=
    threeDimSigmaHat_sub_eq hk₀ hν hη hσ hlin hEtaTilde hwU
  have hcont_w : ContinuousAt (fun q : ℝ × ℝ ↦ σHat (w, q.1, q.2)) (0, 0) := by
    have h0mem : (w, (0 : ℝ), (0 : ℝ)) ∈ threeDimNbhdU k₀ ω ν η σ ×ˢ
        (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ) :=
      ⟨hwU, zero_mem_threeDimNbhdJ k₀ ω ν η σ, zero_mem_threeDimNbhdJ k₀ ω ν η σ⟩
    exact ((contDiffOn_threeDimSigmaHat hk₀ hν hη hσ hlin).continuousOn.continuousAt
      (hS_open.mem_nhds h0mem)).comp
      (continuousAt_const.prodMk (continuousAt_fst.prodMk continuousAt_snd))
  have hpre : (fun q : ℝ × ℝ ↦ σHat (w, q.1, q.2)) ⁻¹' W ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
    hcont_w.preimage_mem_nhds (hW.mem_nhds (by simpa [hσ_sub] using hσW))
  have hpre_prod : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ᶠ ε in 𝓝 (0 : ℝ),
      δ ∈ J' ∧ ε ∈ J' ∧ σHat (w, δ, ε) ∈ W ∧ σHat (w, 0, ε) ∈ W := by
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 (hJ'.mem_nhds h0J')
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 hpre
    let r : ℝ := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with δ hδ
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with ε hε
    have hδ' : δ ∈ J' := hball₁ (Metric.ball_subset_ball (min_le_left _ _) hδ)
    have hε' : ε ∈ J' := hball₁ (Metric.ball_subset_ball (min_le_left _ _) hε)
    have hmem1 : (δ, ε) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r₂ := by
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff]
      exact ⟨(Metric.mem_ball.1 hδ).trans_le (min_le_right _ _),
        (Metric.mem_ball.1 hε).trans_le (min_le_right _ _)⟩
    have hmem0 : (0, ε) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r₂ := by
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff]
      exact ⟨by simpa using hr₂, (Metric.mem_ball.1 hε).trans_le (min_le_right _ _)⟩
    exact ⟨hδ', hε', hball₂ hmem1, hball₂ hmem0⟩
  have hconst_eps : ∀ᶠ δ in 𝓝 (0 : ℝ), δ ∈ J' ∧ σHat (w, δ, 0) ∈ W ∧
      fderiv ℝ c (σHat (w, δ, 0)) (partialEps σHat (w, δ, 0)) =
        fderiv ℝ c (σHat (w, 0, 0)) (partialEps σHat (w, 0, 0)) := by
    filter_upwards [hpre_prod] with δ hδ_all
    have hδ0 := hδ_all.self_of_nhds
    have h_deriv_fun : ∀ δ₀ ∈ J', σHat (w, δ₀, 0) ∈ W →
        HasDerivAt (fun e ↦ c (σHat (w, δ₀, e)))
          (fderiv ℝ c (σHat (w, δ₀, 0)) (partialEps σHat (w, δ₀, 0))) 0 := by
      intro δ₀ hδ₀ hW₀
      have hcAt : DifferentiableAt ℝ c (σHat (w, δ₀, 0)) :=
        (hc_cd.contDiffAt (hW.mem_nhds hW₀)).differentiableAt (by norm_num)
      have hsAt := hasDerivAt_slice_eps_local hk₀ hν hη hσ hlin (w, δ₀, 0)
        ⟨hwU, hJ'sub hδ₀, zero_mem_threeDimNbhdJ k₀ ω ν η σ⟩
      exact hcAt.hasFDerivAt.comp_hasDerivAt 0 hsAt
    have h0W : σHat (w, 0, 0) ∈ W := by simpa [hσ_sub] using hσW
    have hd_sub := (h_deriv_fun δ hδ0.1 hδ0.2.2.1).sub (h_deriv_fun 0 h0J' h0W)
    have hexp_deriv : HasDerivAt
        (fun e ↦ Complex.exp (c (σHat (w, δ, e)) - c (σHat (w, 0, e))))
        (Complex.exp (c (σHat (w, δ, 0)) - c (σHat (w, 0, 0))) *
          (fderiv ℝ c (σHat (w, δ, 0)) (partialEps σHat (w, δ, 0)) -
            fderiv ℝ c (σHat (w, 0, 0)) (partialEps σHat (w, 0, 0))))
        0 :=
      (Complex.hasDerivAt_exp _).comp_of_eq (𝕜 := ℝ) 0 hd_sub rfl
    have hev_const : (fun e ↦ Complex.exp (c (σHat (w, δ, e)) - c (σHat (w, 0, e)))) =ᶠ[𝓝 0]
        fun _ ↦ b (σHat (w, δ, 0)) / b (σHat (w, 0, 0)) := by
      filter_upwards [hδ_all] with e ⟨_, heJ, hWde, hW0e⟩
      rw [Complex.exp_sub, hc_exp _ hWde, hc_exp _ hW0e]
      exact hdet w hw δ hδ0.1 e heJ
    have hzero := ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev_const).unique hexp_deriv
    have hzero' : Complex.exp (c (σHat (w, δ, 0)) - c (σHat (w, 0, 0))) *
        (fderiv ℝ c (σHat (w, δ, 0)) (partialEps σHat (w, δ, 0)) -
          fderiv ℝ c (σHat (w, 0, 0)) (partialEps σHat (w, 0, 0))) = 0 := hzero.symm
    exact ⟨hδ0.1, hδ0.2.2.1, sub_eq_zero.1 ((mul_eq_zero.1 hzero').resolve_left
      (Complex.exp_ne_zero _))⟩
  have hderiv_fc : HasDerivAt (fun d ↦ fderiv ℝ c (σHat (w, d, 0)))
      (fderiv ℝ (fderiv ℝ c) σ (partialDelta σHat (w, 0, 0))) 0 := by
    have hfcAt : HasFDerivAt (fderiv ℝ c) (fderiv ℝ (fderiv ℝ c) σ) (σHat (w, 0, 0)) := by
      rw [hσ_sub]; exact (hc_cd.contDiffAt (hW.mem_nhds hσW)).hasFDerivAt_fderiv le_rfl
    exact hfcAt.comp_hasDerivAt 0 (hasDerivAt_slice_delta_local hk₀ hν hη hσ hlin (w, 0, 0)
      ⟨hwU, zero_mem_threeDimNbhdJ k₀ ω ν η σ, zero_mem_threeDimNbhdJ k₀ ω ν η σ⟩)
  have hderiv_pe : HasDerivAt (fun d ↦ partialEps σHat (w, d, 0))
      (partialDeltaEps σHat (w, 0, 0)) 0 :=
    hasDerivAt_partialEps_delta_local hk₀ hν hη hσ hlin (w, 0, 0)
      ⟨hwU, zero_mem_threeDimNbhdJ k₀ ω ν η σ, zero_mem_threeDimNbhdJ k₀ ω ν η σ⟩
  have hderiv_clm : HasDerivAt
      (fun d ↦ fderiv ℝ c (σHat (w, d, 0)) (partialEps σHat (w, d, 0)))
      (fderiv ℝ (fderiv ℝ c) σ (partialDelta σHat (w, 0, 0)) (partialEps σHat (w, 0, 0)) +
        fderiv ℝ c σ (partialDeltaEps σHat (w, 0, 0))) 0 := by
    simpa [hσ_sub] using hderiv_fc.clm_apply hderiv_pe
  have hev_const_d : (fun d ↦ fderiv ℝ c (σHat (w, d, 0)) (partialEps σHat (w, d, 0))) =ᶠ[𝓝 0]
      fun _ ↦ fderiv ℝ c (σHat (w, 0, 0)) (partialEps σHat (w, 0, 0)) :=
    hconst_eps.mono fun _ hd ↦ hd.2.2
  have hmain : fderiv ℝ (fderiv ℝ c) σ (partialDelta σHat (w, 0, 0)) (partialEps σHat (w, 0, 0)) +
      fderiv ℝ c σ (partialDeltaEps σHat (w, 0, 0)) = 0 :=
    (((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev_const_d).unique hderiv_clm).symm
  have hsymm' : fderiv ℝ (fderiv ℝ c) σ (partialDelta σHat (w, 0, 0)) (partialEps σHat (w, 0, 0)) =
      fderiv ℝ (fderiv ℝ c) σ (partialEps σHat (w, 0, 0)) (partialDelta σHat (w, 0, 0)) :=
    ((hc_cd.contDiffAt (hW.mem_nhds hσW)).isSymmSndFDerivAt (by simp)).eq _ _
  have hself : fderiv ℝ c σ σ = 0 :=
    fderiv_log_apply_self_eq_zero hk₀ hν hχ hχ₁ hb_rad hb_nv hb_cd hσ hW hσW hc_cd hc_exp
  have hpi_eq : fderiv ℝ c σ (partialDeltaEps σHat (w, 0, 0)) =
      fderiv ℝ c σ (piProj σ (partialDeltaEps σHat (w, 0, 0))) := by
    obtain ⟨r, hr⟩ := piProj_eq_sub_smul σ (partialDeltaEps σHat (w, 0, 0))
    have hdec : partialDeltaEps σHat (w, 0, 0) =
        piProj σ (partialDeltaEps σHat (w, 0, 0)) + r • σ := by rw [hr]; abel
    conv_lhs => rw [hdec, map_add, map_smul, hself, smul_zero, add_zero]
  rw [hsymm', hpi_eq,
    partialEps_threeDimSigmaHat_eq hk₀ hν hη hσ hlin hEtaTilde hwU,
    partialDelta_threeDimSigmaHat_eq hk₀ hν hη hσ hlin hEtaTilde hwU,
    piProj_partialDeltaEps_threeDimSigmaHat_eq hk₀ hν hη hσ hlin hEtaTilde hwU] at hmain
  simp only [map_add, map_smul, FunLike.coe_smul, Pi.smul_apply,
    Complex.real_smul] at hmain
  have hp0 : (w, (0 : ℝ), (0 : ℝ)) ∈ threeDimNbhdU k₀ ω ν η σ ×ˢ
      (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ) :=
    ⟨hwU, zero_mem_threeDimNbhdJ k₀ ω ν η σ, zero_mem_threeDimNbhdJ k₀ ω ν η σ⟩
  have hlin_tilde : LinearIndependent ℝ ![etaTilde, σ, ν] := by
    have h := linearIndependent_threeDim_on hk₀ hν hη hσ hlin hp0
    rwa [threeDimEtaHat_sub_eq hk₀ hν hη hσ hlin hEtaTilde hwU,
      threeDimSigmaHat_sub_eq hk₀ hν hη hσ hlin hEtaTilde hwU] at h
  have htriple : ⟪cross3 ν etaTilde, σ⟫_ℝ ≠ 0 := by
    rw [real_inner_comm, inner_cross3_comm σ ν etaTilde]
    exact (triple_product_ne_zero_iff_linearIndependent etaTilde σ ν).2 hlin_tilde
  have hmu_ne : (coeffMu ν σ etaTilde : ℂ) ≠ 0 := by
    rw [coeffMu_def]
    exact Complex.ofReal_ne_zero.mpr (one_div_ne_zero htriple)
  have hscaled := congrArg ((2 / (coeffMu ν σ etaTilde : ℂ) ^ 3) * ·) hmain
  simp only [mul_zero] at hscaled
  rw [← hscaled]
  push_cast
  field_simp [hmu_ne]
  ring

/-! ### Vanishing along `ν ×₃ σ` (`\label{thC}`) -/

private lemma exists_etaStar_mem_hemisphere {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3}
    (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) {U' : Set (Euc 3)} (hU' : IsOpen U')
    (h0U' : (0 : Euc 3) ∈ U') :
    ∃ etaStar ∈ hemisphere k₀ (stdLastBasis 3),
      -η + etaStar ∈ U' ∧ etaCoord₂ ν σ etaStar ≠ 0 ∧ etaCoord₃ ν σ etaStar ≠ 0 := by
  have hcross := cross3_ne_zero_of_linearIndependent hlin
  have hcoord2_η : etaCoord₂ ν σ η ≠ 0 := by
    rw [etaCoord₂_def, cross3_anticomm, inner_neg_right, neg_ne_zero]
    exact (triple_product_ne_zero_iff_linearIndependent η σ ν).2 hlin
  by_cases hcoord3_η : etaCoord₃ ν σ η ≠ 0
  · refine ⟨η, hη, by simpa using h0U', hcoord2_η, hcoord3_η⟩
  · push Not at hcoord3_η
    have hσ_norm : ‖σ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
    let v₃ : Euc 3 := cross3 σ (cross3 ν σ)
    have hv₃_norm : ‖v₃‖ = k₀ * ‖cross3 ν σ‖ := by
      have hsq : ‖v₃‖ ^ 2 = (k₀ * ‖cross3 ν σ‖) ^ 2 := by
        rw [norm_cross3_sq, inner_cross3_right, hσ_norm]; ring
      nlinarith [norm_nonneg v₃, mul_nonneg hk₀.le (norm_nonneg (cross3 ν σ))]
    have hv₃_ne : v₃ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hv₃_norm
      linarith [mul_pos hk₀ (norm_pos_iff.2 hcross)]
    let u : Euc 3 := (k₀ / ‖v₃‖) • v₃
    have hu_norm : ‖u‖ = k₀ := norm_rescaled_vec hk₀ hv₃_ne
    have hv3_η : ⟪η, v₃⟫_ℝ = 0 := by
      have := hcoord3_η
      rw [etaCoord₃_def, hσ_norm, div_eq_zero_iff] at this
      exact this.resolve_right (pow_ne_zero 2 hk₀.ne')
    have hη_u : ⟪η, u⟫_ℝ = 0 := by simp only [u, real_inner_smul_right, hv3_η, mul_zero]
    let curve : ℝ → Euc 3 := fun θ ↦ Real.cos θ • η + Real.sin θ • u
    have hcurve_cont : Continuous curve :=
      (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    have hcurve_0 : curve 0 = η := by simp [curve]
    have hev_U' : ∀ᶠ θ in 𝓝 (0 : ℝ), -η + curve θ ∈ U' :=
      ((continuous_const.add hcurve_cont).continuousAt).preimage_mem_nhds
        (hU'.mem_nhds (by simpa [hcurve_0] using h0U'))
    have hev_hem : ∀ᶠ θ in 𝓝 (0 : ℝ), 0 < ⟪curve θ, stdLastBasis 3⟫_ℝ :=
      (hcurve_cont.inner continuous_const).continuousAt.eventually
        ((isOpen_lt continuous_const continuous_id).mem_nhds
          (by simpa [hcurve_0] using inner_pos_of_mem_hemisphere hη))
    have hev_c2 : ∀ᶠ θ in 𝓝 (0 : ℝ), etaCoord₂ ν σ (curve θ) ≠ 0 :=
      ((by simpa [etaCoord₂_def] using hcurve_cont.inner continuous_const :
        Continuous (fun θ ↦ etaCoord₂ ν σ (curve θ)))).continuousAt.eventually
        (isOpen_ne.mem_nhds (by simpa [hcurve_0] using hcoord2_η))
    have hev_pos : ∀ᶠ θ in 𝓝 (0 : ℝ), θ ∈ Set.Ioo (0 : ℝ) Real.pi →
        -η + curve θ ∈ U' ∧ 0 < ⟪curve θ, stdLastBasis 3⟫_ℝ ∧ etaCoord₂ ν σ (curve θ) ≠ 0 :=
      (hev_U'.and (hev_hem.and hev_c2)).mono fun θ h _ ↦ h
    obtain ⟨r, hr, hr_spec⟩ := Metric.mem_nhds_iff.1 hev_pos
    let θ₀ : ℝ := min (r / 2) (Real.pi / 2)
    have hθ₀_pos : 0 < θ₀ := lt_min (half_pos hr) (half_pos Real.pi_pos)
    have hθ₀_pi : θ₀ < Real.pi := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
    have hθ₀_ball : θ₀ ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hθ₀_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    obtain ⟨h1, h2, h3⟩ := hr_spec hθ₀_ball ⟨hθ₀_pos, hθ₀_pi⟩
    have hnorm_curve : ‖curve θ₀‖ = k₀ :=
      norm_cos_smul_add_sin_smul hk₀ (norm_eq_of_mem_hemisphere hη) hu_norm hη_u θ₀
    have hcoord3_curve : etaCoord₃ ν σ (curve θ₀) ≠ 0 := by
      have hsin : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀_pos hθ₀_pi
      have hinner_v3 : ⟪curve θ₀, v₃⟫_ℝ = Real.sin θ₀ * (k₀ * ‖v₃‖) :=
        inner_cos_smul_add_sin_smul_orth hv₃_ne hv3_η θ₀
      rw [etaCoord₃_def, hσ_norm, hinner_v3]
      exact div_ne_zero (mul_ne_zero hsin.ne' (mul_ne_zero hk₀.ne' (norm_ne_zero_iff.2 hv₃_ne)))
        (pow_ne_zero 2 hk₀.ne')
    exact ⟨curve θ₀, mem_hemisphere.2 ⟨hnorm_curve, h2⟩, h1, h3, hcoord3_curve⟩

private lemma exists_coord_box_mem_hemisphere {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3}
    (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) {U' : Set (Euc 3)} (hU' : IsOpen U')
    (h0U' : (0 : Euc 3) ∈ U') :
    let a := ‖cross3 ν σ‖ ^ 2
    ∃ (t₁₀ t₂₀ sgn r : ℝ) (etaParam : ℝ → ℝ → Euc 3),
      0 < r ∧ sgn ^ 2 = 1 ∧
      ∀ t₁ ∈ Set.Ioo (t₁₀ - r) (t₁₀ + r), ∀ t₂ ∈ Set.Ioo (t₂₀ - r) (t₂₀ + r),
        let t₃ := sgn * Real.sqrt (a * (1 - t₁ ^ 2) - t₂ ^ 2 / k₀ ^ 2)
        etaParam t₁ t₂ ∈ hemisphere k₀ (stdLastBasis 3) ∧
        -η + etaParam t₁ t₂ ∈ U' ∧
        etaCoord₁ σ (etaParam t₁ t₂) = t₁ ∧
        etaCoord₂ ν σ (etaParam t₁ t₂) = t₂ ∧
        etaCoord₃ ν σ (etaParam t₁ t₂) = t₃ ∧
        t₃ ^ 2 = a * (1 - t₁ ^ 2) - t₂ ^ 2 / k₀ ^ 2 := by
  have hcross := cross3_ne_zero_of_linearIndependent hlin
  obtain ⟨etaStar, hEtaStar_hem, hEtaStar_U', _, hEtaStar_c3⟩ :=
    exists_etaStar_mem_hemisphere hk₀ hη hσ hlin hU' h0U'
  let a : ℝ := ‖cross3 ν σ‖ ^ 2
  have ha_pos : 0 < a := pow_pos (norm_pos_iff.2 hcross) 2
  have hσ_norm : ‖σ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
  let t₁₀ : ℝ := etaCoord₁ σ etaStar
  let t₂₀ : ℝ := etaCoord₂ ν σ etaStar
  let t₃₀ : ℝ := etaCoord₃ ν σ etaStar
  let sgn : ℝ := if 0 < t₃₀ then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by by_cases h : 0 < t₃₀ <;> simp [sgn, h]
  let rad : ℝ → ℝ → ℝ := fun t₁ t₂ ↦ a * (1 - t₁ ^ 2) - t₂ ^ 2 / k₀ ^ 2
  let t₃Fun : ℝ → ℝ → ℝ := fun t₁ t₂ ↦ sgn * Real.sqrt (rad t₁ t₂)
  let e₂ : Euc 3 := (1 / a) • cross3 ν σ
  let e₃ : Euc 3 := (1 / a) • cross3 σ (cross3 ν σ)
  let etaParam : ℝ → ℝ → Euc 3 := fun t₁ t₂ ↦ t₁ • σ + t₂ • e₂ + t₃Fun t₁ t₂ • e₃
  have hrad_star : rad t₁₀ t₂₀ = t₃₀ ^ 2 := by
    have hsph := etaCoord_sphere_eq hσ_norm hcross (norm_eq_of_mem_hemisphere hEtaStar_hem)
    dsimp only [rad, t₁₀, t₂₀, t₃₀, a]
    field_simp [hk₀.ne', ha_pos.ne'] at hsph ⊢
    linarith [hsph]
  have hrad_pos : 0 < rad t₁₀ t₂₀ := by rw [hrad_star]; exact sq_pos_iff.2 hEtaStar_c3
  have ht₃₀_eq : t₃Fun t₁₀ t₂₀ = t₃₀ := by
    rw [show t₃Fun t₁₀ t₂₀ = sgn * Real.sqrt (rad t₁₀ t₂₀) from rfl, hrad_star]
    by_cases h : 0 < t₃₀
    · simp [sgn, h, Real.sqrt_sq h.le]
    · have hlt : t₃₀ < 0 := lt_of_le_of_ne (not_lt.1 h) hEtaStar_c3
      simp [sgn, h, Real.sqrt_sq_eq_abs, abs_of_neg hlt]
  have heta_star_eq : etaParam t₁₀ t₂₀ = etaStar := by
    rw [show etaParam t₁₀ t₂₀ = t₁₀ • σ + t₂₀ • e₂ + t₃Fun t₁₀ t₂₀ • e₃ from rfl, ht₃₀_eq]
    exact (eq_etaCoord_sum hcross etaStar).symm
  have hrad_cont : Continuous (fun p : ℝ × ℝ ↦ rad p.1 p.2) :=
    (continuous_const.mul (continuous_const.sub (continuous_fst.pow 2))).sub
      ((continuous_snd.pow 2).div_const _)
  have heta_cont : Continuous (fun p : ℝ × ℝ ↦ etaParam p.1 p.2) :=
    ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)).add
      ((continuous_const.mul (Real.continuous_sqrt.comp hrad_cont)).smul continuous_const)
  have hev_all : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₁₀, t₂₀),
      0 < rad p.1 p.2 ∧ 0 < ⟪etaParam p.1 p.2, stdLastBasis 3⟫_ℝ ∧
        -η + etaParam p.1 p.2 ∈ U' :=
    (hrad_cont.continuousAt.eventually
      ((isOpen_lt continuous_const continuous_id).mem_nhds hrad_pos)).and
      (((heta_cont.inner continuous_const).continuousAt.eventually
        ((isOpen_lt continuous_const continuous_id).mem_nhds
          (by simpa [heta_star_eq] using inner_pos_of_mem_hemisphere hEtaStar_hem))).and
        ((continuous_const.add heta_cont).continuousAt.preimage_mem_nhds
          (hU'.mem_nhds (by simpa [heta_star_eq] using hEtaStar_U'))))
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.1 hev_all
  refine ⟨t₁₀, t₂₀, sgn, r, etaParam, hr, hsgn_sq, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hball : (t₁, t₂) ∈ Metric.ball (t₁₀, t₂₀) r := by
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff]
    constructor <;> simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, abs_sub_lt_iff]
    · exact ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
    · exact ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
  obtain ⟨hrad_t, hhem_t, hU'_t⟩ := hr_ball hball
  have ht3_sq : t₃Fun t₁ t₂ ^ 2 = rad t₁ t₂ := by
    rw [show t₃Fun t₁ t₂ = sgn * Real.sqrt (rad t₁ t₂) from rfl, mul_pow, hsgn_sq, one_mul,
      Real.sq_sqrt hrad_t.le]
  have hnorm_e3 : ‖cross3 σ (cross3 ν σ)‖ ^ 2 = k₀ ^ 2 * a := by
    rw [norm_cross3_sq, inner_cross3_right, hσ_norm]; ring
  have h12 : ⟪σ, e₂⟫_ℝ = 0 := by simp [e₂, real_inner_smul_right]
  have h21 : ⟪e₂, σ⟫_ℝ = 0 := by rw [real_inner_comm, h12]
  have h13 : ⟪σ, e₃⟫_ℝ = 0 := by simp [e₃, real_inner_smul_right]
  have h31 : ⟪e₃, σ⟫_ℝ = 0 := by rw [real_inner_comm, h13]
  have h23 : ⟪e₂, e₃⟫_ℝ = 0 := by simp [e₂, e₃, real_inner_smul_left, real_inner_smul_right]
  have h32 : ⟪e₃, e₂⟫_ℝ = 0 := by rw [real_inner_comm, h23]
  have he2_sq : ‖e₂‖ ^ 2 = 1 / a := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 ha_pos.le), mul_pow,
      show ‖cross3 ν σ‖ ^ 2 = a from rfl]
    field_simp [ha_pos.ne']
  have he3_sq : ‖e₃‖ ^ 2 = k₀ ^ 2 / a := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 ha_pos.le), mul_pow, hnorm_e3]
    field_simp [ha_pos.ne']
  have hnorm_sq : ‖etaParam t₁ t₂‖ ^ 2 = k₀ ^ 2 := by
    dsimp only [etaParam]
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h12, h21, h13, h31, h23, h32, mul_zero, add_zero, zero_add]
    rw [real_inner_self_eq_norm_sq σ, real_inner_self_eq_norm_sq e₂,
      real_inner_self_eq_norm_sq e₃, hσ_norm, he2_sq, he3_sq]
    have h3_sq : t₃Fun t₁ t₂ * (t₃Fun t₁ t₂ * (k₀ ^ 2 / a)) = rad t₁ t₂ * (k₀ ^ 2 / a) := by
      rw [← mul_assoc, ← sq, ht3_sq]
    rw [h3_sq]
    dsimp only [rad]
    field_simp [ha_pos.ne', hk₀.ne']
    ring
  have hnorm_t : ‖etaParam t₁ t₂‖ = k₀ := by nlinarith [norm_nonneg (etaParam t₁ t₂), hk₀]
  have hc1 : etaCoord₁ σ (etaParam t₁ t₂) = t₁ := by
    rw [etaCoord₁_def]
    dsimp only [etaParam]
    rw [inner_add_left, inner_add_left, real_inner_smul_left _ _ t₁,
      real_inner_smul_left _ _ t₂, real_inner_smul_left _ _ (t₃Fun t₁ t₂),
      h21, h31, mul_zero, mul_zero, add_zero, add_zero, real_inner_self_eq_norm_sq, hσ_norm]
    field_simp [hk₀.ne']
  have hc2 : etaCoord₂ ν σ (etaParam t₁ t₂) = t₂ := by
    rw [etaCoord₂_def]
    dsimp only [etaParam]
    have h3c : ⟪e₃, cross3 ν σ⟫_ℝ = 0 := by simp [e₃, real_inner_smul_left]
    rw [inner_add_left, inner_add_left, real_inner_smul_left _ _ t₁,
      real_inner_smul_left _ _ t₂, real_inner_smul_left _ _ (t₃Fun t₁ t₂),
      inner_cross3_right, h3c, mul_zero, mul_zero, zero_add, add_zero]
    simp only [e₂, real_inner_smul_left, real_inner_self_eq_norm_sq,
      show ‖cross3 ν σ‖ ^ 2 = a from rfl]
    field_simp [ha_pos.ne']
  have hc3 : etaCoord₃ ν σ (etaParam t₁ t₂) = t₃Fun t₁ t₂ := by
    rw [etaCoord₃_def, hσ_norm]
    dsimp only [etaParam]
    have h2c : ⟪e₂, cross3 σ (cross3 ν σ)⟫_ℝ = 0 := by simp [e₂, real_inner_smul_left]
    rw [inner_add_left, inner_add_left, real_inner_smul_left _ _ t₁,
      real_inner_smul_left _ _ t₂, real_inner_smul_left _ _ (t₃Fun t₁ t₂),
      inner_cross3_left, h2c, mul_zero, mul_zero, zero_add, zero_add]
    simp only [e₃, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm_e3]
    field_simp [ha_pos.ne', hk₀.ne']
  exact ⟨mem_hemisphere.2 ⟨hnorm_t, hhem_t⟩, hU'_t, hc1, hc2, hc3, ht3_sq⟩

private noncomputable def evalPolyHom (t₁ t₂ : ℂ) :
    Polynomial (Polynomial ℂ) →+* ℂ :=
  (Polynomial.evalRingHom t₂).comp (Polynomial.mapRingHom (Polynomial.evalRingHom t₁))

private lemma evalPolyHom_C_C (t₁ t₂ z : ℂ) :
    evalPolyHom t₁ t₂ (Polynomial.C (Polynomial.C z)) = z := by
  simp [evalPolyHom]

private lemma evalPolyHom_T₁ (t₁ t₂ : ℂ) :
    evalPolyHom t₁ t₂ (Polynomial.C Polynomial.X) = t₁ := by
  simp [evalPolyHom]

private lemma evalPolyHom_T₂ (t₁ t₂ : ℂ) :
    evalPolyHom t₁ t₂ Polynomial.X = t₂ := by
  simp [evalPolyHom]

private noncomputable def thCRadPoly (k₀ a : ℝ) : Polynomial (Polynomial ℂ) :=
  Polynomial.C (Polynomial.C (a : ℂ)) * (1 - Polynomial.C Polynomial.X ^ 2) -
    Polynomial.C (Polynomial.C ((k₀ : ℂ) ^ 2)⁻¹) * Polynomial.X ^ 2

private noncomputable def thCGamma₀ (k₀ a : ℝ) : Polynomial (Polynomial ℂ) :=
  (-Polynomial.C (Polynomial.C ((2 * a : ℝ) : ℂ)⁻¹)) * Polynomial.X ^ 2 +
    Polynomial.C (Polynomial.C ((1 - k₀ ^ 2 / (2 * a) : ℝ) : ℂ)) * thCRadPoly k₀ a

private noncomputable def thCGamma₁ (s : ℝ) : Polynomial (Polynomial ℂ) :=
  Polynomial.C (Polynomial.C (s : ℂ)) * Polynomial.C Polynomial.X

private noncomputable def thCPoly₀ (k₀ a s : ℝ) (C₁ C₂ A₁₁ A₁₂ A₂₂ : ℂ) :
    Polynomial (Polynomial ℂ) :=
  let T₁ : Polynomial (Polynomial ℂ) := Polynomial.C Polynomial.X
  let T₂ : Polynomial (Polynomial ℂ) := Polynomial.X
  let R := thCRadPoly k₀ a
  let γ₀ := thCGamma₀ k₀ a
  let γ₁ := thCGamma₁ s
  let k₂ := Polynomial.C (Polynomial.C ((k₀ : ℂ) ^ 2))
  let k₄ := Polynomial.C (Polynomial.C ((k₀ : ℂ) ^ 4))
  let a₁ := Polynomial.C (Polynomial.C ((a : ℂ)⁻¹))
  let a₂ := Polynomial.C (Polynomial.C ((a : ℂ) ^ 2)⁻¹)
  let half := Polynomial.C (Polynomial.C ((2 : ℂ)⁻¹))
  let sc := Polynomial.C (Polynomial.C (s : ℂ))
  (half * T₂ * (k₄ * a₂ * R * Polynomial.C (Polynomial.C A₁₁) +
      a₂ * T₂ ^ 2 * Polynomial.C (Polynomial.C A₂₂)) -
    T₂ * a₁ * (k₂ * R * Polynomial.C (Polynomial.C A₁₁) -
      T₁ * T₂ * sc * Polynomial.C (Polynomial.C A₁₂)) +
    sc * a₁ * (γ₁ * k₂ * R * Polynomial.C (Polynomial.C C₁) -
      γ₀ * T₂ * Polynomial.C (Polynomial.C C₂)) +
    (T₂ ^ 2 - k₂ * (T₁ - 1) * γ₀) * Polynomial.C (Polynomial.C C₁))

private noncomputable def thCPoly₁ (k₀ a s : ℝ) (C₁ C₂ A₁₁ A₁₂ : ℂ) :
    Polynomial (Polynomial ℂ) :=
  let T₁ : Polynomial (Polynomial ℂ) := Polynomial.C Polynomial.X
  let T₂ : Polynomial (Polynomial ℂ) := Polynomial.X
  let γ₀ := thCGamma₀ k₀ a
  let γ₁ := thCGamma₁ s
  let k₂ := Polynomial.C (Polynomial.C ((k₀ : ℂ) ^ 2))
  let a₁ := Polynomial.C (Polynomial.C ((a : ℂ)⁻¹))
  let a₂ := Polynomial.C (Polynomial.C ((a : ℂ) ^ 2)⁻¹)
  let sc := Polynomial.C (Polynomial.C (s : ℂ))
  (-(k₂ * a₂ * T₂ ^ 2 * Polynomial.C (Polynomial.C A₁₂)) -
    T₂ * a₁ * (k₂ * T₁ * sc * Polynomial.C (Polynomial.C A₁₁) -
      T₂ * Polynomial.C (Polynomial.C A₁₂)) +
    sc * a₁ * (γ₀ * k₂ * Polynomial.C (Polynomial.C C₁) -
      γ₁ * T₂ * Polynomial.C (Polynomial.C C₂)) -
    k₂ * (T₁ - 1) * γ₁ * Polynomial.C (Polynomial.C C₁))

private lemma thCPoly₀_eval_zero {k₀ a s : ℝ} (ha : a ≠ 0) (hs : s ^ 2 + a = k₀ ^ 2)
    (C₁ C₂ A₁₁ A₁₂ A₂₂ : ℂ) :
    (thCPoly₀ k₀ a s C₁ C₂ A₁₁ A₁₂ A₂₂).eval 0 =
      Polynomial.C (C₁ * (k₀ : ℂ) ^ 2) * (1 - Polynomial.X ^ 2) *
        (Polynomial.C ((a - k₀ ^ 2 / 2 : ℝ) : ℂ) +
          Polynomial.C ((3 / 2 * k₀ ^ 2 - 2 * a : ℝ) : ℂ) * Polynomial.X) := by
  have hs_c : (s : ℂ) ^ 2 = (k₀ : ℂ) ^ 2 - (a : ℂ) := by
    have h := congrArg (fun x : ℝ ↦ (x : ℂ)) hs
    push_cast at h
    linear_combination h
  have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  simp only [thCPoly₀, thCGamma₀, thCGamma₁, thCRadPoly, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_mul, sub_zero, add_zero, zero_add, zero_sub]
  have h1 : Polynomial.C ((1 - k₀ ^ 2 / (2 * a) : ℝ) : ℂ) * Polynomial.C (a : ℂ) =
      Polynomial.C ((a - k₀ ^ 2 / 2 : ℝ) : ℂ) := by
    rw [← Polynomial.C_mul]
    congr 1
    push_cast
    field_simp [ha_c]
  have hac : Polynomial.C (a : ℂ)⁻¹ * Polynomial.C (a : ℂ) = 1 := by
    rw [← Polynomial.C_mul, inv_mul_cancel₀ ha_c, Polynomial.C_1]
  have hstep : Polynomial.C (s : ℂ) * Polynomial.C (a : ℂ)⁻¹ *
      (Polynomial.C (s : ℂ) * Polynomial.X * Polynomial.C ((k₀ : ℂ) ^ 2) *
        (Polynomial.C (a : ℂ) * (1 - Polynomial.X ^ 2)) * Polynomial.C C₁) +
      -(Polynomial.C ((k₀ : ℂ) ^ 2) * (Polynomial.X - 1) *
        (Polynomial.C ((1 - k₀ ^ 2 / (2 * a) : ℝ) : ℂ) *
          (Polynomial.C (a : ℂ) * (1 - Polynomial.X ^ 2)))) * Polynomial.C C₁ =
      Polynomial.C C₁ * Polynomial.C ((k₀ : ℂ) ^ 2) * (1 - Polynomial.X ^ 2) *
        ((Polynomial.C (s : ℂ)) ^ 2 * Polynomial.X +
          Polynomial.C ((1 - k₀ ^ 2 / (2 * a) : ℝ) : ℂ) * Polynomial.C (a : ℂ) *
            (1 - Polynomial.X)) := by
    linear_combination (Polynomial.C C₁ * Polynomial.C ((k₀ : ℂ) ^ 2) *
      (Polynomial.C (s : ℂ)) ^ 2 * Polynomial.X * (1 - Polynomial.X ^ 2)) * hac
  rw [hstep, h1, ← Polynomial.C_pow, hs_c, Polynomial.C_mul]
  have h12 : (Polynomial.C (2⁻¹ : ℂ) : Polynomial ℂ) * 2 = 1 := by
    rw [← Polynomial.C_ofNat 2, ← Polynomial.C_mul]; norm_num
  have hlin : Polynomial.C ((k₀ : ℂ) ^ 2 - (a : ℂ)) * Polynomial.X +
      Polynomial.C ((a - k₀ ^ 2 / 2 : ℝ) : ℂ) * (1 - Polynomial.X) =
      Polynomial.C ((a - k₀ ^ 2 / 2 : ℝ) : ℂ) +
        Polynomial.C ((3 / 2 * k₀ ^ 2 - 2 * a : ℝ) : ℂ) * Polynomial.X := by
    push_cast
    simp only [div_eq_mul_inv, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_ofNat]
    linear_combination -(Polynomial.C ((k₀ : ℂ) ^ 2) * Polynomial.X) * h12
  rw [hlin]

private lemma thB_eq_evalPoly {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν σ : Euc 3}
    (hσ : σ ∈ sigmaTwo k₀ ω ν) (hcross : cross3 ν σ ≠ 0) {W : Set (Euc 3)} (hW : IsOpen W)
    (hσW : σ ∈ W) {c : Euc 3 → ℂ} (hc_cd : ContDiffOn ℝ 2 c W) {etaTilde : Euc 3}
    (ht3_sq : etaCoord₃ ν σ etaTilde ^ 2 =
      ‖cross3 ν σ‖ ^ 2 * (1 - etaCoord₁ σ etaTilde ^ 2) -
        etaCoord₂ ν σ etaTilde ^ 2 / k₀ ^ 2)
    (ht2_ne : etaCoord₂ ν σ etaTilde ≠ 0) :
    let a := ‖cross3 ν σ‖ ^ 2
    let s := ⟪σ, ν⟫_ℝ
    let C₁ := fderiv ℝ c σ (cross3 ν σ)
    let C₂ := fderiv ℝ c σ (cross3 σ (cross3 ν σ))
    let A₁₁ := fderiv ℝ (fderiv ℝ c) σ (cross3 ν σ) (cross3 ν σ)
    let A₁₂ := fderiv ℝ (fderiv ℝ c) σ (cross3 ν σ) (cross3 σ (cross3 ν σ))
    let A₂₂ := fderiv ℝ (fderiv ℝ c) σ (cross3 σ (cross3 ν σ)) (cross3 σ (cross3 ν σ))
    let t₁ := (etaCoord₁ σ etaTilde : ℂ)
    let t₂ := (etaCoord₂ ν σ etaTilde : ℂ)
    let t₃ := (etaCoord₃ ν σ etaTilde : ℂ)
    (-((1 / (2 * coeffMu ν σ etaTilde) : ℝ) : ℂ)) *
        fderiv ℝ (fderiv ℝ c) σ (cross3 etaTilde σ) (cross3 etaTilde σ) +
      ((⟪etaTilde, ν⟫_ℝ / coeffMu ν σ etaTilde : ℝ) : ℂ) *
        fderiv ℝ (fderiv ℝ c) σ (cross3 etaTilde σ) (cross3 ν σ) +
      (coeffAlpha ν σ etaTilde : ℂ) * fderiv ℝ c σ (cross3 etaTilde σ) +
      (coeffBeta k₀ ν σ etaTilde : ℂ) * fderiv ℝ c σ (cross3 ν σ) =
      evalPolyHom t₁ t₂ (thCPoly₀ k₀ a s C₁ C₂ A₁₁ A₁₂ A₂₂) +
        t₃ * evalPolyHom t₁ t₂ (thCPoly₁ k₀ a s C₁ C₂ A₁₁ A₁₂) := by
  have hσ_norm : ‖σ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
  have ha0_c : (‖cross3 ν σ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.2 hcross)
  have hk_c : (k₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk₀.ne'
  have hsymm := ((hc_cd.contDiffAt (hW.mem_nhds hσW)).isSymmSndFDerivAt (by simp)).eq
  have hA21 : fderiv ℝ (fderiv ℝ c) σ (cross3 σ (cross3 ν σ)) (cross3 ν σ) =
      fderiv ℝ (fderiv ℝ c) σ (cross3 ν σ) (cross3 σ (cross3 ν σ)) :=
    hsymm _ _
  have hcross_eq := cross3_eta_sigma_eq_etaCoord hσ_norm hcross etaTilde
  have hD1 : fderiv ℝ c σ (cross3 etaTilde σ) =
      ((-etaCoord₂ ν σ etaTilde / ‖cross3 ν σ‖ ^ 2 : ℝ) : ℂ) *
          fderiv ℝ c σ (cross3 σ (cross3 ν σ)) +
        ((k₀ ^ 2 * etaCoord₃ ν σ etaTilde / ‖cross3 ν σ‖ ^ 2 : ℝ) : ℂ) *
          fderiv ℝ c σ (cross3 ν σ) := by
    rw [hcross_eq, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hD2_1 : fderiv ℝ (fderiv ℝ c) σ (cross3 etaTilde σ) (cross3 ν σ) =
      ((-etaCoord₂ ν σ etaTilde / ‖cross3 ν σ‖ ^ 2 : ℝ) : ℂ) *
          fderiv ℝ (fderiv ℝ c) σ (cross3 σ (cross3 ν σ)) (cross3 ν σ) +
        ((k₀ ^ 2 * etaCoord₃ ν σ etaTilde / ‖cross3 ν σ‖ ^ 2 : ℝ) : ℂ) *
          fderiv ℝ (fderiv ℝ c) σ (cross3 ν σ) (cross3 ν σ) := by
    rw [hcross_eq]
    simp only [map_add, map_smul, add_apply, smul_apply, Complex.real_smul]
  have hD2_self : fderiv ℝ (fderiv ℝ c) σ (cross3 etaTilde σ) (cross3 etaTilde σ) =
      ((-etaCoord₂ ν σ etaTilde / ‖cross3 ν σ‖ ^ 2 : ℝ) : ℂ) ^ 2 *
          fderiv ℝ (fderiv ℝ c) σ (cross3 σ (cross3 ν σ)) (cross3 σ (cross3 ν σ)) +
        2 * ((-etaCoord₂ ν σ etaTilde / ‖cross3 ν σ‖ ^ 2 : ℝ) : ℂ) *
          ((k₀ ^ 2 * etaCoord₃ ν σ etaTilde / ‖cross3 ν σ‖ ^ 2 : ℝ) : ℂ) *
          fderiv ℝ (fderiv ℝ c) σ (cross3 ν σ) (cross3 σ (cross3 ν σ)) +
        ((k₀ ^ 2 * etaCoord₃ ν σ etaTilde / ‖cross3 ν σ‖ ^ 2 : ℝ) : ℂ) ^ 2 *
          fderiv ℝ (fderiv ℝ c) σ (cross3 ν σ) (cross3 ν σ) := by
    conv_lhs => rw [hcross_eq]
    simp only [map_add, map_smul, add_apply, smul_apply, Complex.real_smul, hA21]
    ring
  have hmu_inv : (coeffMu ν σ etaTilde)⁻¹ = -etaCoord₂ ν σ etaTilde := by
    rw [coeffMu_eq_etaCoord]
    field_simp [ht2_ne]
  have hnu : ⟪etaTilde, ν⟫_ℝ = etaCoord₁ σ etaTilde * ⟪σ, ν⟫_ℝ + etaCoord₃ ν σ etaTilde :=
    inner_eta_nu_eq_etaCoord hk₀ hσ_norm etaTilde
  have hgamma := coeffGamma_eq_etaCoord hk₀ hσ_norm hcross etaTilde
  have halpha := coeffAlpha_eq_etaCoord hk₀ hσ_norm hcross etaTilde
  have hbeta := coeffBeta_eq_etaCoord hk₀ (ν := ν) hσ_norm etaTilde
  have hrad_c : (etaCoord₃ ν σ etaTilde : ℂ) ^ 2 =
      (‖cross3 ν σ‖ : ℂ) ^ 2 * (1 - (etaCoord₁ σ etaTilde : ℂ) ^ 2) -
        (etaCoord₂ ν σ etaTilde : ℂ) ^ 2 / (k₀ : ℂ) ^ 2 := by
    have h := congrArg (fun x : ℝ ↦ (x : ℂ)) ht3_sq
    push_cast at h
    exact h
  rw [hD1, hD2_1, hD2_self, hA21, halpha, hbeta, hgamma, hnu]
  have h1mu : (1 / (2 * coeffMu ν σ etaTilde) : ℝ) = -etaCoord₂ ν σ etaTilde / 2 := by
    rw [div_eq_mul_inv, mul_inv, hmu_inv]; ring
  have h2mu : ((etaCoord₁ σ etaTilde * ⟪σ, ν⟫_ℝ + etaCoord₃ ν σ etaTilde) /
      coeffMu ν σ etaTilde : ℝ) =
      -(etaCoord₁ σ etaTilde * ⟪σ, ν⟫_ℝ + etaCoord₃ ν σ etaTilde) * etaCoord₂ ν σ etaTilde := by
    rw [div_eq_mul_inv, hmu_inv]; ring
  rw [h1mu, h2mu]
  simp only [thCPoly₀, thCPoly₁, thCGamma₀, thCGamma₁, thCRadPoly, map_add, map_sub, map_mul,
    map_neg, map_pow, map_one, evalPolyHom_C_C, evalPolyHom_T₁, evalPolyHom_T₂]
  push_cast
  field_simp [ha0_c, hk_c]
  ring_nf
  have ht3_pow2 : (etaCoord₃ ν σ etaTilde : ℂ) ^ 2 =
      (‖cross3 ν σ‖ : ℂ) ^ 2 * (1 - (etaCoord₁ σ etaTilde : ℂ) ^ 2) -
        (etaCoord₂ ν σ etaTilde : ℂ) ^ 2 * (k₀ : ℂ)⁻¹ ^ 2 := by
    simpa [div_eq_mul_inv, inv_pow] using hrad_c
  have ht3_pow3 : (etaCoord₃ ν σ etaTilde : ℂ) ^ 3 =
      (etaCoord₃ ν σ etaTilde : ℂ) *
        ((‖cross3 ν σ‖ : ℂ) ^ 2 * (1 - (etaCoord₁ σ etaTilde : ℂ) ^ 2) -
          (etaCoord₂ ν σ etaTilde : ℂ) ^ 2 * (k₀ : ℂ)⁻¹ ^ 2) := by
    rw [← ht3_pow2]
    ring
  rw [ht3_pow3, ht3_pow2]
  field_simp [ha0_c, hk_c]
  ring

private lemma eq_zero_of_box_vanish {t₁₀ t₂₀ r : ℝ} (hr : 0 < r)
    {Q : Polynomial (Polynomial ℂ)}
    (hQ : ∀ t₁ ∈ Set.Ioo (t₁₀ - r) (t₁₀ + r), ∀ t₂ ∈ Set.Ioo (t₂₀ - r) (t₂₀ + r),
      evalPolyHom (t₁ : ℂ) (t₂ : ℂ) Q = 0) :
    Q = 0 := by
  have hinf_set : ∀ (c₀ : ℝ),
      Set.Infinite (((fun x : ℝ ↦ (x : ℂ)) '' Set.Ioo (c₀ - r) (c₀ + r))) := fun c₀ ↦
    (Set.Ioo_infinite (by linarith)).image Complex.ofReal_injective.injOn
  have hslice : ∀ t₁ ∈ Set.Ioo (t₁₀ - r) (t₁₀ + r),
      Q.map (Polynomial.evalRingHom (t₁ : ℂ)) = 0 := by
    intro t₁ ht₁
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((hinf_set t₂₀).mono ?_)
    rintro z ⟨t₂, ht₂, rfl⟩
    exact hQ t₁ ht₁ t₂ ht₂
  ext j i
  have hcoeff_j : Q.coeff j = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((hinf_set t₁₀).mono ?_)
    rintro z ⟨t₁, ht₁, rfl⟩
    have hj := congrArg (fun p : Polynomial ℂ ↦ p.coeff j) (hslice t₁ ht₁)
    simpa using hj
  simp [hcoeff_j]

private lemma eq_zero_of_sq_eq_one_sub_X_sq_mul_sq {a : ℂ} (ha : a ≠ 0)
    {f g : Polynomial ℂ}
    (hfg : f ^ 2 = Polynomial.C a * (1 - Polynomial.X ^ 2) * g ^ 2) :
    f = 0 := by
  by_cases hg : g = 0
  · rw [hg, zero_pow two_ne_zero, mul_zero, sq_eq_zero_iff] at hfg
    exact hfg
  · have h1x_ne : (1 - Polynomial.X ^ 2 : Polynomial ℂ) ≠ 0 := by
      intro h0
      have hev := congrArg (Polynomial.eval 0) h0
      simp at hev
    have hrhs_ne : Polynomial.C a * (1 - Polynomial.X ^ 2) * g ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.2 ha) h1x_ne) (pow_ne_zero 2 hg)
    have hf_ne : f ≠ 0 := by
      intro hf0
      rw [hf0, zero_pow two_ne_zero] at hfg
      exact hrhs_ne hfg.symm
    have hfac : (1 - Polynomial.X ^ 2 : Polynomial ℂ) =
        Polynomial.C (-1 : ℂ) * ((Polynomial.X - Polynomial.C 1) *
          (Polynomial.X - Polynomial.C (-1))) := by
      simp only [map_neg, map_one]; ring
    have hroots_1x : (1 - Polynomial.X ^ 2 : Polynomial ℂ).roots = {1, -1} := by
      rw [hfac, Polynomial.roots_C_mul _ (by norm_num),
        Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1)
          (Polynomial.X_sub_C_ne_zero (-1))),
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      rfl
    have hcount := congrArg (fun p : Polynomial ℂ ↦ p.roots.count (1 : ℂ)) hfg
    nth_rw 1 [sq] at hcount
    nth_rw 2 [sq] at hcount
    rw [Polynomial.roots_mul (mul_ne_zero hf_ne hf_ne),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.2 ha) h1x_ne)
        (mul_ne_zero hg hg)),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.C_ne_zero.2 ha) h1x_ne),
      Polynomial.roots_C, zero_add, hroots_1x, Polynomial.roots_mul (mul_ne_zero hg hg)] at hcount
    simp only [Multiset.count_add] at hcount
    have hc1 : Multiset.count (1 : ℂ) {1, -1} = 1 := by
      simp [Multiset.insert_eq_cons, show (1 : ℂ) ≠ -1 by norm_num]
    rw [hc1] at hcount
    omega

/-- Vanishing of the tangential derivative `fderiv ℝ b σ (ν ×₃ σ)` whenever the `4 × 4`
determinant vanishes identically near `(0, 0, 0)` (`\label{thC}`). -/
theorem thC {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3} (hν : ‖ν‖ = 1) {χ : ℝ} (hχ : 0 < χ)
    (hχ₁ : χ < 1) {b : Euc 3 → ℂ} (hb_rad : IsRadialOnSigmaTwo k₀ ω ν χ b)
    (hb_nv : NonvanishingOnSigmaTwoNbhd k₀ ω ν χ b)
    (hb_cd : ContDiffOn ℝ 2 b (sigmaTwoNbhd k₀ ω ν χ))
    (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) {U' : Set (Euc 3)} (hU' : IsOpen U')
    (h0U' : (0 : Euc 3) ∈ U') (hU'sub : U' ⊆ threeDimNbhdU k₀ ω ν η σ) {J' : Set ℝ}
    (hJ' : IsOpen J') (h0J' : (0 : ℝ) ∈ J') (hJ'sub : J' ⊆ threeDimNbhdJ k₀ ω ν η σ)
    (hdet : ∀ w ∈ U', ∀ δ ∈ J', ∀ ε ∈ J',
      b (threeDimSigmaHat k₀ ω ν η σ (w, δ, ε)) /
          b (threeDimSigmaHat k₀ ω ν η σ (w, 0, ε)) =
        b (threeDimSigmaHat k₀ ω ν η σ (w, δ, 0)) /
          b (threeDimSigmaHat k₀ ω ν η σ (w, 0, 0))) :
    fderiv ℝ b σ (cross3 ν σ) = 0 := by
  obtain ⟨W, hW, hσW, _, c, hc_cd, hc_exp⟩ :=
    exists_contDiffOn_log_near hk₀ hν hχ hχ₁ hb_nv hb_cd hσ
  have hcross := cross3_ne_zero_of_linearIndependent hlin
  obtain ⟨t₁₀, t₂₀, sgn, r, etaParam, hr, _, hbox⟩ :=
    exists_coord_box_mem_hemisphere hk₀ hη hσ hlin hU' h0U'
  let a : ℝ := ‖cross3 ν σ‖ ^ 2
  let s : ℝ := ⟪σ, ν⟫_ℝ
  let C₁ : ℂ := fderiv ℝ c σ (cross3 ν σ)
  let C₂ : ℂ := fderiv ℝ c σ (cross3 σ (cross3 ν σ))
  let A₁₁ : ℂ := fderiv ℝ (fderiv ℝ c) σ (cross3 ν σ) (cross3 ν σ)
  let A₁₂ : ℂ := fderiv ℝ (fderiv ℝ c) σ (cross3 ν σ) (cross3 σ (cross3 ν σ))
  let A₂₂ : ℂ := fderiv ℝ (fderiv ℝ c) σ (cross3 σ (cross3 ν σ)) (cross3 σ (cross3 ν σ))
  let P₀ : Polynomial (Polynomial ℂ) := thCPoly₀ k₀ a s C₁ C₂ A₁₁ A₁₂ A₂₂
  let P₁ : Polynomial (Polynomial ℂ) := thCPoly₁ k₀ a s C₁ C₂ A₁₁ A₁₂
  let Q : Polynomial (Polynomial ℂ) := P₀ ^ 2 - thCRadPoly k₀ a * P₁ ^ 2
  have hQ_box : ∀ t₁ ∈ Set.Ioo (t₁₀ - r) (t₁₀ + r), ∀ t₂ ∈ Set.Ioo (t₂₀ - r) (t₂₀ + r),
      evalPolyHom (t₁ : ℂ) (t₂ : ℂ) Q = 0 := by
    intro t₁ ht₁ t₂ ht₂
    obtain ⟨hhem, hU'_m, hc1, hc2, hc3, ht3_sq⟩ := hbox t₁ ht₁ t₂ ht₂
    have hthB := thB hk₀ hν hχ hχ₁ hb_rad hb_nv hb_cd hη hσ hlin hU'sub
      hJ' h0J' hJ'sub hdet hW hσW hc_cd hc_exp hhem hU'_m
    have hlin_t : LinearIndependent ℝ ![etaParam t₁ t₂, σ, ν] := by
      have hp0 : (-η + etaParam t₁ t₂, (0 : ℝ), (0 : ℝ)) ∈ threeDimNbhdU k₀ ω ν η σ ×ˢ
          (threeDimNbhdJ k₀ ω ν η σ ×ˢ threeDimNbhdJ k₀ ω ν η σ) :=
        ⟨hU'sub hU'_m, zero_mem_threeDimNbhdJ k₀ ω ν η σ, zero_mem_threeDimNbhdJ k₀ ω ν η σ⟩
      have h := linearIndependent_threeDim_on hk₀ hν hη hσ hlin hp0
      rwa [threeDimEtaHat_sub_eq hk₀ hν hη hσ hlin hhem (hU'sub hU'_m),
        threeDimSigmaHat_sub_eq hk₀ hν hη hσ hlin hhem (hU'sub hU'_m)] at h
    have ht2_ne : etaCoord₂ ν σ (etaParam t₁ t₂) ≠ 0 := by
      rw [etaCoord₂_def, cross3_anticomm, inner_neg_right, neg_ne_zero]
      exact (triple_product_ne_zero_iff_linearIndependent _ _ _).2 hlin_t
    have ht3_coord_sq : etaCoord₃ ν σ (etaParam t₁ t₂) ^ 2 =
        ‖cross3 ν σ‖ ^ 2 * (1 - etaCoord₁ σ (etaParam t₁ t₂) ^ 2) -
          etaCoord₂ ν σ (etaParam t₁ t₂) ^ 2 / k₀ ^ 2 := by
      rw [hc1, hc2, hc3]; exact ht3_sq
    have hpoly := thB_eq_evalPoly hk₀ hσ hcross hW hσW hc_cd ht3_coord_sq ht2_ne
    rw [hthB, hc1, hc2, hc3] at hpoly
    let t₃ : ℝ := sgn * Real.sqrt (a * (1 - t₁ ^ 2) - t₂ ^ 2 / k₀ ^ 2)
    have hsum : evalPolyHom (t₁ : ℂ) (t₂ : ℂ) P₀ =
        -(t₃ : ℂ) * evalPolyHom (t₁ : ℂ) (t₂ : ℂ) P₁ := by
      change (0 : ℂ) = evalPolyHom (t₁ : ℂ) (t₂ : ℂ) P₀ +
          (t₃ : ℂ) * evalPolyHom (t₁ : ℂ) (t₂ : ℂ) P₁ at hpoly
      linear_combination -hpoly
    have ht3_c : (t₃ : ℂ) ^ 2 = evalPolyHom (t₁ : ℂ) (t₂ : ℂ) (thCRadPoly k₀ a) := by
      simp only [thCRadPoly, map_sub, map_mul, map_pow, map_one, evalPolyHom_C_C, evalPolyHom_T₁,
        evalPolyHom_T₂]
      have h := congrArg (fun x : ℝ ↦ (x : ℂ)) ht3_sq
      push_cast at h
      simpa [t₃, a, div_eq_mul_inv, mul_comm] using h
    have hsq_eq : evalPolyHom (t₁ : ℂ) (t₂ : ℂ) (P₀ ^ 2) =
        evalPolyHom (t₁ : ℂ) (t₂ : ℂ) (thCRadPoly k₀ a * P₁ ^ 2) := by
      simp only [map_mul, map_pow]
      have hp0_sq : evalPolyHom (t₁ : ℂ) (t₂ : ℂ) P₀ ^ 2 =
          (t₃ : ℂ) ^ 2 * evalPolyHom (t₁ : ℂ) (t₂ : ℂ) P₁ ^ 2 := by
        rw [hsum]; ring
      rw [hp0_sq, ht3_c]
    dsimp only [Q]
    rw [map_sub, hsq_eq, sub_self]
  have hQ_zero : Q = 0 := eq_zero_of_box_vanish hr hQ_box
  have hQ0 : Q.eval 0 = 0 := by rw [hQ_zero, Polynomial.eval_zero]
  have hspec0 : (P₀.eval 0) ^ 2 =
      Polynomial.C (a : ℂ) * (1 - Polynomial.X ^ 2) * (P₁.eval 0) ^ 2 := by
    have hrad0 : (thCRadPoly k₀ a).eval 0 = Polynomial.C (a : ℂ) * (1 - Polynomial.X ^ 2) := by
      simp [thCRadPoly]
    dsimp only [Q] at hQ0
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_pow,
      hrad0, sub_eq_zero] at hQ0
    exact hQ0
  have ha_ne : a ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hcross)
  have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_ne
  have hP0_zero : P₀.eval 0 = 0 := eq_zero_of_sq_eq_one_sub_X_sq_mul_sq ha_c hspec0
  have hs_rel : s ^ 2 + a = k₀ ^ 2 := by
    have hσ_norm : ‖σ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
    dsimp only [s, a]
    rw [norm_cross3_sq, hν, hσ_norm, real_inner_comm]
    ring
  rw [show P₀ = thCPoly₀ k₀ a s C₁ C₂ A₁₁ A₁₂ A₂₂ from rfl,
    thCPoly₀_eval_zero ha_ne hs_rel C₁ C₂ A₁₁ A₁₂ A₂₂] at hP0_zero
  have hev_half := congrArg (Polynomial.eval (1 / 2 : ℂ)) hP0_zero
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at hev_half
  have hC1 : C₁ = 0 := by
    have hk_c : (k₀ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk₀.ne')
    have h14 : (1 - (1 / 2 : ℂ) ^ 2) ≠ 0 := by norm_num
    have hlin_val : ((a - k₀ ^ 2 / 2 : ℝ) : ℂ) +
        ((3 / 2 * k₀ ^ 2 - 2 * a : ℝ) : ℂ) * (1 / 2 : ℂ) = ((k₀ ^ 2 / 4 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hlin_val] at hev_half
    have hval_ne : ((k₀ ^ 2 / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    exact (mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 hev_half).resolve_right
      hval_ne)).resolve_right h14)).resolve_right hk_c
  rw [fderiv_eq_exp_mul_fderiv_of_exp_eq hW hσW hc_cd hc_exp (cross3 ν σ),
    show fderiv ℝ c σ (cross3 ν σ) = C₁ from rfl, hC1, mul_zero]

/-! ### Pointwise and global 3D uniqueness (`\label{prop:uq3}`, `\label{thm:uq3}`) -/

/-- Pointwise vanishing `g (η - σ) = 0` for a continuous homogeneous solution at any linearly
independent triple `(η, σ, ν)` with `fderiv ℝ b σ (ν ×₃ σ) ≠ 0` (`\label{prop:uq3}`). -/
theorem eq_zero_of_fderiv_cross3_ne_zero {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν η σ : Euc 3}
    (hν : ‖ν‖ = 1) {χ : ℝ} (hχ : 0 < χ) (hχ₁ : χ < 1) {b g : Euc 3 → ℂ}
    (hb_rad : IsRadialOnSigmaTwo k₀ ω ν χ b)
    (hb_nv : NonvanishingOnSigmaTwoNbhd k₀ ω ν χ b)
    (hb_cd : ContDiffOn ℝ 2 b (sigmaTwoNbhd k₀ ω ν χ))
    (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hlin : LinearIndependent ℝ ![η, σ, ν]) (hg_cont : Continuous g)
    (hg : IsHomSolution k₀ ω ν b g) (hderiv : fderiv ℝ b σ (cross3 ν σ) ≠ 0) :
    g (η - σ) = 0 := by
  by_contra hne
  let U' : Set (Euc 3) := threeDimNbhdU k₀ ω ν η σ ∩ {w | g ((η - σ) + w) ≠ 0}
  let J' : Set ℝ := threeDimNbhdJ k₀ ω ν η σ
  have hU' : IsOpen U' := (isOpen_threeDimNbhdU k₀ ω ν η σ).inter
    (isOpen_ne.preimage (hg_cont.comp (continuous_const.add continuous_id)))
  have h0U' : (0 : Euc 3) ∈ U' := ⟨zero_mem_threeDimNbhdU k₀ ω ν η σ, by simpa using hne⟩
  have hdet : ∀ w ∈ U', ∀ δ ∈ J', ∀ ε ∈ J',
      b (threeDimSigmaHat k₀ ω ν η σ (w, δ, ε)) /
          b (threeDimSigmaHat k₀ ω ν η σ (w, 0, ε)) =
        b (threeDimSigmaHat k₀ ω ν η σ (w, δ, 0)) /
          b (threeDimSigmaHat k₀ ω ν η σ (w, 0, 0)) := by
    intro w hw δ hδ ε hε
    have hmul := fourByFourMatrix_mulVec_eq_zero hk₀ hν hη hσ hlin hg hw.1 hδ hε
    have hv_ne : ![g ((η - σ) + w), g ((η - σ) + w + δ • ν),
        g ((η - householderReflect ν σ) + w),
        g ((η - householderReflect ν σ) + w + ε • ν)] ≠ 0 := by
      intro h0
      have h0' := congrFun h0 0
      exact hw.2 h0'
    have hdet0 : (fourByFourMatrix b (threeDimSigmaHat k₀ ω ν η σ) w δ ε).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hv_ne, hmul⟩
    rw [fourByFourMatrix_det] at hdet0
    have h0J : (0 : ℝ) ∈ J' := zero_mem_threeDimNbhdJ k₀ ω ν η σ
    have hne_0e : b (threeDimSigmaHat k₀ ω ν η σ (w, 0, ε)) ≠ 0 :=
      ne_zero_of_nonvanishing hb_nv hχ
        (threeDimSigmaHat_mem_sigmaTwo hk₀ hν hη hσ hlin ⟨hw.1, h0J, hε⟩)
    have hne_00 : b (threeDimSigmaHat k₀ ω ν η σ (w, 0, 0)) ≠ 0 :=
      ne_zero_of_nonvanishing hb_nv hχ
        (threeDimSigmaHat_mem_sigmaTwo hk₀ hν hη hσ hlin ⟨hw.1, h0J, h0J⟩)
    rw [div_eq_div_iff hne_0e hne_00]
    linear_combination -hdet0
  exact hderiv (thC hk₀ hν hχ hχ₁ hb_rad hb_nv hb_cd hη hσ hlin hU' h0U'
    Set.inter_subset_left (isOpen_threeDimNbhdJ k₀ ω ν η σ)
    (zero_mem_threeDimNbhdJ k₀ ω ν η σ) Set.Subset.rfl hdet)

private lemma fderiv_cross3_ne_zero_iff_complexGrad_not_mem_span {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν τ : Euc 3} (hν : ‖ν‖ = 1) {χ : ℝ} (hχ : 0 < χ) (hχ₁ : χ < 1) {b : Euc 3 → ℂ}
    (hb_rad : IsRadialOnSigmaTwo k₀ ω ν χ b)
    (hb_cd : ContDiffOn ℝ 2 b (sigmaTwoNbhd k₀ ω ν χ))
    (hτ : τ ∈ sigmaTwo k₀ ω ν) (hcross : cross3 ν τ ≠ 0) :
    fderiv ℝ b τ (cross3 ν τ) ≠ 0 ↔
      complexGrad b τ ∉
        (Submodule.span ℂ {complexOfRealVec 3 (piProj τ ν)} :
          Set (EuclideanSpace ℂ (Fin 3))) := by
  have hb_diff : DifferentiableAt ℝ b τ :=
    (hb_cd.contDiffAt ((isOpen_sigmaTwoNbhd hk₀ hν hχ₁).mem_nhds
      (subset_sigmaTwoNbhd hχ hτ))).differentiableAt (by norm_num)
  have hτ_self := fderiv_apply_self_eq_zero_of_isRadialOnSigmaTwo hb_rad hχ hτ hb_diff
  obtain ⟨hgrad_re, hgrad_im⟩ := gradient_re_im_inner_eq_zero_of_fderiv hb_diff hτ_self
  have hτ_norm : ‖τ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hτ)
  have hmem_iff : ∀ w : Euc 3, ⟪w, τ⟫_ℝ = 0 →
      (w ∈ (ℝ ∙ piProj τ ν : Submodule ℝ (Euc 3)) ↔ ⟪w, cross3 ν τ⟫_ℝ = 0) := by
    intro w hwτ
    constructor
    · rintro hw
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [real_inner_smul_left, piProj_def, inner_sub_left, real_inner_smul_left,
        inner_cross3_left, inner_cross3_right, mul_zero, sub_zero, mul_zero]
    · intro hw_cross
      have hexp := eq_etaCoord_sum hcross w
      have hc1 : etaCoord₁ τ w = 0 := by rw [etaCoord₁_def, hwτ, zero_div]
      have hc2 : etaCoord₂ ν τ w = 0 := by rw [etaCoord₂_def, hw_cross]
      rw [hc1, hc2, zero_smul, zero_smul, zero_add, zero_add] at hexp
      have hcross3 : cross3 τ (cross3 ν τ) = ‖τ‖ ^ 2 • piProj τ ν := by
        rw [cross3_cross3_right, real_inner_self_eq_norm_sq, piProj_def, smul_sub, smul_smul,
          real_inner_comm τ ν, mul_div_cancel₀ _ (by rw [hτ_norm]; exact pow_ne_zero 2 hk₀.ne')]
      rw [hexp, smul_smul, hcross3, smul_smul]
      exact Submodule.mem_span_singleton.2 ⟨_, rfl⟩
  rw [SetLike.mem_coe, complexGrad_mem_span_iff, hmem_iff _ hgrad_re, hmem_iff _ hgrad_im,
    not_and_or, ← not_and_or]
  refine not_congr ?_
  rw [fderiv_apply_eq_complexGrad_inner hb_diff]
  exact ⟨fun hz ↦ ⟨by simpa using congrArg Complex.re hz, by simpa using congrArg Complex.im hz⟩,
    fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩

private lemma exists_sigmaTwo_fderiv_cross3_ne_zero_near {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν σ : Euc 3} (hν : ‖ν‖ = 1) {χ : ℝ} (hχ : 0 < χ) (hχ₁ : χ < 1) {b : Euc 3 → ℂ}
    (hb_rad : IsRadialOnSigmaTwo k₀ ω ν χ b)
    (hb_cd : ContDiffOn ℝ 2 b (sigmaTwoNbhd k₀ ω ν χ))
    (hdense : sigmaTwo k₀ ω ν ⊆ closure {τ ∈ sigmaTwo k₀ ω ν |
      complexGrad b τ ∉ (Submodule.span ℂ {complexOfRealVec 3 (piProj τ ν)} :
        Set (EuclideanSpace ℂ (Fin 3)))})
    (hσ : σ ∈ sigmaTwo k₀ ω ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ ∈ sigmaTwo k₀ ω ν, dist τ σ < ε ∧ fderiv ℝ b τ (cross3 ν τ) ≠ 0 := by
  have hσ_norm : ‖σ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
  let e₀ : Euc 3 := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : Euc 3 := EuclideanSpace.single 1 (1 : ℝ)
  have h_not_both : piProj σ e₀ ≠ 0 ∨ piProj σ e₁ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have h0 : e₀ = (⟪e₀, σ⟫_ℝ / ‖σ‖ ^ 2) • σ := sub_eq_zero.1 hboth.1
    have h1 : e₁ = (⟪e₁, σ⟫_ℝ / ‖σ‖ ^ 2) • σ := sub_eq_zero.1 hboth.2
    have he01 : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
    rw [h0, h1, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hσ_norm] at he01
    rcases mul_eq_zero.1 he01 with hc0 | hmul
    · rw [hσ_norm, hc0, zero_smul] at h0
      have := congrArg (fun v : Euc 3 ↦ v 0) h0; simp [e₀] at this
    · rw [hσ_norm, (mul_eq_zero.1 hmul).resolve_right (pow_ne_zero 2 hk₀.ne'), zero_smul] at h1
      have := congrArg (fun v : Euc 3 ↦ v 1) h1; simp [e₁] at this
  obtain ⟨v, hv_ne, hv_orth⟩ : ∃ v : Euc 3, v ≠ 0 ∧ ⟪v, σ⟫_ℝ = 0 :=
    h_not_both.elim (fun h0 ↦ ⟨piProj σ e₀, h0, inner_piProj_self σ e₀⟩)
      (fun h1 ↦ ⟨piProj σ e₁, h1, inner_piProj_self σ e₁⟩)
  let u : Euc 3 := (k₀ / ‖v‖) • v
  have hu_norm : ‖u‖ = k₀ := norm_rescaled_vec hk₀ hv_ne
  have hu_orth : ⟪σ, u⟫_ℝ = 0 := by
    change ⟪σ, (k₀ / ‖v‖) • v⟫_ℝ = 0
    rw [real_inner_smul_right, real_inner_comm, hv_orth, mul_zero]
  have hu_orth' : ⟪u, σ⟫_ℝ = 0 := by rw [real_inner_comm, hu_orth]
  let curve : ℝ → Euc 3 := fun θ ↦ Real.cos θ • σ + Real.sin θ • u
  have hcurve_cont : Continuous curve :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have hcurve_0 : curve 0 = σ := by simp [curve]
  have hev_ball : ∀ᶠ θ in 𝓝 (0 : ℝ), curve θ ∈ Metric.ball σ (ε / 2) := by
    have hct : Filter.Tendsto curve (𝓝 0) (𝓝 σ) := hcurve_0 ▸ hcurve_cont.continuousAt
    exact hct (Metric.ball_mem_nhds σ (half_pos hε))
  have hev_s1 : ∀ᶠ θ in 𝓝 (0 : ℝ), 0 < ⟪curve θ, ω⟫_ℝ :=
    (hcurve_cont.inner continuous_const).continuousAt.eventually
      ((isOpen_lt continuous_const continuous_id).mem_nhds
        (by simpa [hcurve_0] using inner_pos_of_mem_hemisphere hσ.1))
  have hev_s2 : ∀ᶠ θ in 𝓝 (0 : ℝ), 0 < ⟪householderReflect ν (curve θ), ω⟫_ℝ :=
    ((continuous_householderReflect ν).comp hcurve_cont).inner continuous_const
      |>.continuousAt.eventually ((isOpen_lt continuous_const continuous_id).mem_nhds
        (by simpa [hcurve_0] using inner_pos_of_mem_hemisphere hσ.2))
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.1 (hev_ball.and (hev_s1.and hev_s2))
  let δ : ℝ := min (r / 2) (Real.pi / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hr) (by positivity)
  have h_mem_ball : ∀ θ ∈ Set.Ioo (0 : ℝ) δ, θ ∈ Metric.ball (0 : ℝ) r := fun θ hθ ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hθ.1.le]
    exact hθ.2.trans ((min_le_left _ _).trans_lt (half_lt_self hr))
  have h_in_s2 : ∀ θ ∈ Set.Ioo (0 : ℝ) δ,
      curve θ ∈ sigmaTwo k₀ ω ν ∩ Metric.ball σ (ε / 2) := fun θ hθ ↦ by
    obtain ⟨hb_t, hs1_t, hs2_t⟩ := hr_ball (h_mem_ball θ hθ)
    have hnorm_t : ‖curve θ‖ = k₀ := norm_cos_smul_add_sin_smul hk₀ hσ_norm hu_norm hu_orth θ
    have hmem_s2 : curve θ ∈ sigmaTwo k₀ ω ν :=
      mem_sigmaTwo.2 ⟨mem_hemisphere.2 ⟨hnorm_t, hs1_t⟩,
        mem_hemisphere.2 ⟨(norm_householderReflect hν _).trans hnorm_t, hs2_t⟩⟩
    exact ⟨hmem_s2, hb_t⟩
  have hinj : ∀ θ₁ θ₂, θ₁ ∈ Set.Ioo (0 : ℝ) δ → θ₂ ∈ Set.Ioo (0 : ℝ) δ →
      curve θ₁ = curve θ₂ → θ₁ = θ₂ := by
    intro θ₁ θ₂ h1 h2 heq
    have hi (θ : ℝ) : ⟪curve θ, σ⟫_ℝ = Real.cos θ * k₀ ^ 2 := by
      dsimp only [curve]
      rw [inner_add_left, real_inner_smul_left _ _ (Real.cos θ),
        real_inner_smul_left _ _ (Real.sin θ), hu_orth', mul_zero, add_zero,
        real_inner_self_eq_norm_sq, hσ_norm]
    have hcos : Real.cos θ₁ = Real.cos θ₂ := by
      have hieq := congrArg (fun x ↦ ⟪x, σ⟫_ℝ) heq
      rw [hi θ₁, hi θ₂] at hieq
      exact mul_right_cancel₀ (pow_ne_zero 2 hk₀.ne') hieq
    have hpi1 : θ₁ ≤ Real.pi := h1.2.le.trans ((min_le_right _ _).trans (by linarith [Real.pi_pos]))
    have hpi2 : θ₂ ≤ Real.pi := h2.2.le.trans ((min_le_right _ _).trans (by linarith [Real.pi_pos]))
    exact Real.injOn_cos ⟨h1.1.le, hpi1⟩ ⟨h2.1.le, hpi2⟩ hcos
  let θ₁ := δ / 4
  let θ₂ := δ / 2
  let θ₃ := 3 * δ / 4
  have hθ₁ : θ₁ ∈ Set.Ioo (0 : ℝ) δ := by
    dsimp only [θ₁]; exact ⟨by linarith [hδ_pos], by linarith [hδ_pos]⟩
  have hθ₂ : θ₂ ∈ Set.Ioo (0 : ℝ) δ := by
    dsimp only [θ₂]; exact ⟨by linarith [hδ_pos], by linarith [hδ_pos]⟩
  have hθ₃ : θ₃ ∈ Set.Ioo (0 : ℝ) δ := by
    dsimp only [θ₃]; exact ⟨by linarith [hδ_pos], by linarith [hδ_pos]⟩
  have hne12 : curve θ₁ ≠ curve θ₂ := fun h ↦ by
    have h' := hinj θ₁ θ₂ hθ₁ hθ₂ h; dsimp only [θ₁, θ₂] at h'; linarith [hδ_pos]
  have hne13 : curve θ₁ ≠ curve θ₃ := fun h ↦ by
    have h' := hinj θ₁ θ₃ hθ₁ hθ₃ h; dsimp only [θ₁, θ₃] at h'; linarith [hδ_pos]
  have hne23 : curve θ₂ ≠ curve θ₃ := fun h ↦ by
    have h' := hinj θ₂ θ₃ hθ₂ hθ₃ h; dsimp only [θ₂, θ₃] at h'; linarith [hδ_pos]
  have exists_not_pair : ∃ σ₁ ∈ sigmaTwo k₀ ω ν ∩ Metric.ball σ (ε / 2),
      σ₁ ≠ k₀ • ν ∧ σ₁ ≠ (-k₀) • ν := by
    by_contra hnone
    push Not at hnone
    have hmem (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) δ) : curve θ = k₀ • ν ∨ curve θ = (-k₀) • ν := by
      by_contra hnot
      push Not at hnot
      exact hnot.2 (hnone (curve θ) (h_in_s2 θ hθ) hnot.1)
    rcases hmem θ₁ hθ₁ with h1 | h1 <;> rcases hmem θ₂ hθ₂ with h2 | h2 <;>
      rcases hmem θ₃ hθ₃ with h3 | h3 <;>
      first | exact hne12 (h1.trans h2.symm) | exact hne13 (h1.trans h3.symm) |
        exact hne23 (h2.trans h3.symm)
  obtain ⟨σ₁, ⟨hσ₁_s2, hσ₁_ball⟩, hσ₁_ne1, hσ₁_ne2⟩ := exists_not_pair
  have hopen_nbhd : IsOpen (Metric.ball σ ε ∩ ({k₀ • ν, (-k₀) • ν} : Set (Euc 3))ᶜ) :=
    Metric.isOpen_ball.inter (({k₀ • ν, (-k₀) • ν} : Set (Euc 3)).toFinite.isClosed.isOpen_compl)
  have hσ₁_in : σ₁ ∈ Metric.ball σ ε ∩ ({k₀ • ν, (-k₀) • ν} : Set (Euc 3))ᶜ := by
    refine ⟨Metric.ball_subset_ball (by linarith) hσ₁_ball, ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hσ₁_ne1, hσ₁_ne2⟩
  obtain ⟨τ, ⟨hτ_ball, hτ_not⟩, hτ_s2, hτ_grad⟩ :=
    mem_closure_iff.1 (hdense hσ₁_s2) _ hopen_nbhd hσ₁_in
  have hcross_τ : cross3 ν τ ≠ 0 := by
    intro h0
    have hdep : ¬ LinearIndependent ℝ ![ν, τ] :=
      (cross3_ne_zero_iff_linearIndependent ν τ).not.1 (not_not.2 h0)
    have hτ_span : τ ∈ (ℝ ∙ ν : Set (Euc 3)) := by
      by_contra hnotin
      apply hdep
      have hν_ne : ν ≠ 0 := by intro h; rw [h, norm_zero] at hν; norm_num at hν
      refine LinearIndependent.pair_iff.2 fun a b hab ↦ ?_
      have hb0 : b = 0 := by
        by_contra hb
        apply hnotin
        refine Submodule.mem_span_singleton.2 ⟨-a / b, ?_⟩
        apply smul_right_injective (Euc 3) hb
        dsimp only
        have h1 : b • ((-a / b) • ν) = -a • ν := by
          rw [smul_smul, mul_div_cancel₀ _ hb, neg_smul]
        rw [h1, neg_smul]
        exact (eq_neg_of_add_eq_zero_right hab).symm
      subst hb0
      rw [zero_smul, add_zero, smul_eq_zero] at hab
      exact ⟨hab.resolve_right hν_ne, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hτ_span
    have hnorm_τ : ‖r • ν‖ = k₀ :=
      norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hτ_s2)
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs] at hnorm_τ
    rcases abs_eq hk₀.le |>.1 hnorm_τ with rfl | rfl
    · exact hτ_not (by simp)
    · exact hτ_not (by simp)
  exact ⟨τ, hτ_s2, hτ_ball,
    (fderiv_cross3_ne_zero_iff_complexGrad_not_mem_span hk₀ hν hχ hχ₁ hb_rad hb_cd
      hτ_s2 hcross_τ).2 hτ_grad⟩

private lemma exists_hemisphere_linearIndependent_near {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ν η τ : Euc 3} (hη : η ∈ hemisphere k₀ (stdLastBasis 3)) (hcross : cross3 ν τ ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η' ∈ hemisphere k₀ (stdLastBasis 3), dist η' η < ε ∧ LinearIndependent ℝ ![η', τ, ν] := by
  by_cases hlin : LinearIndependent ℝ ![η, τ, ν]
  · exact ⟨η, hη, by simpa using hε, hlin⟩
  · have hη_orth : ⟪η, cross3 τ ν⟫_ℝ = 0 := by
      by_contra hne
      exact hlin ((triple_product_ne_zero_iff_linearIndependent η τ ν).1 hne)
    let v : Euc 3 := cross3 τ ν
    have hv_ne : v ≠ 0 := by
      intro h0
      apply hcross
      rw [cross3_anticomm, neg_eq_zero]
      exact h0
    let u : Euc 3 := (k₀ / ‖v‖) • v
    have hu_norm : ‖u‖ = k₀ := norm_rescaled_vec hk₀ hv_ne
    have hu_orth : ⟪η, u⟫_ℝ = 0 := by
      change ⟪η, (k₀ / ‖v‖) • v⟫_ℝ = 0
      rw [real_inner_smul_right, show ⟪η, v⟫_ℝ = 0 from hη_orth, mul_zero]
    let curve : ℝ → Euc 3 := fun θ ↦ Real.cos θ • η + Real.sin θ • u
    have hcurve_cont : Continuous curve :=
      (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    have hcurve_0 : curve 0 = η := by simp [curve]
    have hev_ball : ∀ᶠ θ in 𝓝 (0 : ℝ), curve θ ∈ Metric.ball η ε := by
      have hct : Filter.Tendsto curve (𝓝 0) (𝓝 η) := hcurve_0 ▸ hcurve_cont.continuousAt
      exact hct (Metric.ball_mem_nhds η hε)
    have hev_hem : ∀ᶠ θ in 𝓝 (0 : ℝ), 0 < ⟪curve θ, stdLastBasis 3⟫_ℝ :=
      (hcurve_cont.inner continuous_const).continuousAt.eventually
        ((isOpen_lt continuous_const continuous_id).mem_nhds
          (by simpa [hcurve_0] using inner_pos_of_mem_hemisphere hη))
    obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.1 (hev_ball.and hev_hem)
    let θ₀ : ℝ := min (r / 2) (Real.pi / 2)
    have hθ₀_pos : 0 < θ₀ := lt_min (half_pos hr) (half_pos Real.pi_pos)
    have hθ₀_pi : θ₀ < Real.pi := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
    have hθ₀_ball : θ₀ ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hθ₀_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    obtain ⟨hball, hhem⟩ := hr_ball hθ₀_ball
    have hnorm_curve : ‖curve θ₀‖ = k₀ :=
      norm_cos_smul_add_sin_smul hk₀ (norm_eq_of_mem_hemisphere hη) hu_norm hu_orth θ₀
    have hlin_curve : LinearIndependent ℝ ![curve θ₀, τ, ν] := by
      rw [← triple_product_ne_zero_iff_linearIndependent]
      have hsin := Real.sin_pos_of_pos_of_lt_pi hθ₀_pos hθ₀_pi
      have hinner : ⟪curve θ₀, v⟫_ℝ = Real.sin θ₀ * (k₀ * ‖v‖) :=
        inner_cos_smul_add_sin_smul_orth hv_ne hη_orth θ₀
      change ⟪curve θ₀, v⟫_ℝ ≠ 0
      rw [hinner]
      exact mul_ne_zero hsin.ne' (mul_ne_zero hk₀.ne' (norm_ne_zero_iff.2 hv_ne))
    exact ⟨curve θ₀, mem_hemisphere.2 ⟨hnorm_curve, hhem⟩, hball, hlin_curve⟩

/-- Global three-dimensional uniqueness on `𝒴₁ ∪ 𝒴₂` for continuous homogeneous solutions
when `{σ ∈ Σ₂ | ∇b(σ) ∉ ℂ π_σ ν}` is dense in `Σ₂` (`\label{thm:uq3}`). -/
theorem eq_zero_on_union_three {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν : Euc 3} (hν : ‖ν‖ = 1)
    {χ : ℝ} (hχ : 0 < χ) (hχ₁ : χ < 1) {b g : Euc 3 → ℂ}
    (hb_rad : IsRadialOnSigmaTwo k₀ ω ν χ b)
    (hb_nv : NonvanishingOnSigmaTwoNbhd k₀ ω ν χ b)
    (hb_cd : ContDiffOn ℝ 2 b (sigmaTwoNbhd k₀ ω ν χ))
    (hdense : sigmaTwo k₀ ω ν ⊆ closure {σ ∈ sigmaTwo k₀ ω ν |
      complexGrad b σ ∉ (Submodule.span ℂ {complexOfRealVec 3 (piProj σ ν)} :
        Set (EuclideanSpace ℂ (Fin 3)))})
    (hg_cont : Continuous g) (hg : IsHomSolution k₀ ω ν b g) :
    ∀ y ∈ regionYOne k₀ ω ν ∪ regionYTwo k₀ ω ν, g y = 0 := by
  rintro y (hy1 | hy2)
  · exact eq_zero_on_regionYOne_of_isHomSolution hg y hy1
  · obtain ⟨η, hη, σ, hσ, rfl⟩ := mem_regionYTwo.1 hy2
    by_contra hne
    have hnorm_pos : 0 < ‖g (η - σ)‖ := norm_pos_iff.2 hne
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.continuousAt_iff.1 (hg_cont.continuousAt) (‖g (η - σ)‖) hnorm_pos
    obtain ⟨τ, hτ_s2, hτ_dist, hτ_deriv⟩ :=
      exists_sigmaTwo_fderiv_cross3_ne_zero_near hk₀ hν hχ hχ₁ hb_rad hb_cd hdense hσ
        (half_pos hδ_pos)
    have hcross_τ : cross3 ν τ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hτ_deriv
      exact hτ_deriv rfl
    obtain ⟨η', hη'_hem, hη'_dist, hlin'⟩ :=
      exists_hemisphere_linearIndependent_near hk₀ hη hcross_τ (half_pos hδ_pos)
    have hg0 : g (η' - τ) = 0 :=
      eq_zero_of_fderiv_cross3_ne_zero hk₀ hν hχ hχ₁ hb_rad hb_nv hb_cd hη'_hem hτ_s2 hlin'
        hg_cont hg hτ_deriv
    have hdist_sub : dist (η' - τ) (η - σ) < δ := by
      calc dist (η' - τ) (η - σ) = ‖(η' - η) - (τ - σ)‖ := by rw [dist_eq_norm]; congr 1; abel
        _ ≤ ‖η' - η‖ + ‖τ - σ‖ := norm_sub_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add (by simpa [dist_eq_norm] using hη'_dist)
            (by simpa [dist_eq_norm] using hτ_dist)
        _ = δ := add_halves δ
    have hlt := hδ_ball hdist_sub
    rw [hg0, dist_zero_left] at hlt
    exact lt_irrefl _ hlt

end Papers.arxiv_2602_17344

end
