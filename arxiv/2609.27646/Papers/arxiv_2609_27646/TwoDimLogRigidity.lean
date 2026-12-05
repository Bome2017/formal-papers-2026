module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bang-Yen Chen, Sharief Deshmukh, Nasser Bin
   Turki, Alina-Daniela Vîlcu, Gabriel-Eduard Vîlcu, "A Rigidity Theorem for Flat Graph
   Hypersurfaces of Variable-Returns-to-Scale Cobb--Douglas Production Functions",
   arXiv:2609.27646, https://arxiv.org/abs/2609.27646. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Two-Dimensional Logarithmic Rigidity for Flat Cobb--Douglas Graphs

Formalization of two-dimensional logarithmic rigidity for variable-returns-to-scale Cobb--Douglas
production models from Bang-Yen Chen, Sharief Deshmukh, Nasser Bin Turki, Alina-Daniela Vîlcu,
and Gabriel-Eduard Vîlcu, *A Rigidity Theorem for Flat Graph Hypersurfaces of
Variable-Returns-to-Scale Cobb--Douglas Production Functions*
(`A_Rigidity_Theorem_for_Flat_Graph_Hypersurfaces.tex`).

## Main declarations

- `Papers.arxiv_2609_27646.isOpen_logRatioImage2D`: openness of the log-ratio image
  `{Real.log (p 0 / p 1) | p ∈ V}` for an open subset `V` of the positive quadrant in `ℝ²`.
- `Papers.arxiv_2609_27646.isPreconnected_logRatioImage2D`: preconnectedness of the log-ratio
  image for a preconnected subset `V` of the positive quadrant in `ℝ²`.
- `Papers.arxiv_2609_27646.secondFDeriv_eq_mul_add_fderiv_mul`: second Fréchet derivative
  identity `D²G(p)(u, v) = G(p) * (D²g(p)(u, v) + Dg(p)(u) * Dg(p)(v))` for `g = Real.log ∘ G`.
- `Papers.arxiv_2609_27646.det_hessian_logRepresentation_eq`: explicit `2 × 2` determinant
  formula for `(e_i, e_j) ↦ D²g(p)(e_i, e_j) + Dg(p)(e_i) * Dg(p)(e_j)` at
  `p = !₂[Real.exp (s + w), Real.exp w]` in terms of `s`, `w`, and derivatives of `ℋ` and `ρ`.
- `Papers.arxiv_2609_27646.sub_one_mul_deriv_sq_eq_zero_of_det_hessian_eq_zero`: vanishing of
  `(ρ s - 1) * (deriv ρ s) ^ 2` on the log-ratio image under vanishing Hessian determinant.
- `Papers.arxiv_2609_27646.const_of_det_hessian_eq_zero_of_logRepresentation`: constancy of `ρ`
  on the log-ratio image for a positive `C²` function `G` admitting the logarithmic representation
  `Real.log (G p) = ℋ (Real.log (p 0 / p 1)) + ρ (Real.log (p 0 / p 1)) * Real.log (p 1)`
  with vanishing Hessian determinant.

## Source correspondence

From `A_Rigidity_Theorem_for_Flat_Graph_Hypersurfaces.tex`,
Section 5.1 (`\label{S5.1}`, lines 872–1015):
- Log-ratio image openness and connectedness (lines 978–1004):
  `Papers.arxiv_2609_27646.isOpen_logRatioImage2D`,
  `Papers.arxiv_2609_27646.isPreconnected_logRatioImage2D`.
- Exponential Hessian and `2 × 2` determinant identity (lines 918–976):
  `Papers.arxiv_2609_27646.secondFDeriv_eq_mul_add_fderiv_mul`,
  `Papers.arxiv_2609_27646.det_hessian_logRepresentation_eq`.
- Leading coefficient vanishing and constancy of `ρ` (`\label{lem:2d-log-rigidity}`, lines
  878–915, 978–1014):
  `Papers.arxiv_2609_27646.sub_one_mul_deriv_sq_eq_zero_of_det_hessian_eq_zero`,
  `Papers.arxiv_2609_27646.const_of_det_hessian_eq_zero_of_logRepresentation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27646

open Filter Set
open scoped Topology ContDiff

noncomputable section

/-! ### Log-ratio image openness and preconnectedness -/

private def expCoord2D (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.exp (q.1 + q.2), Real.exp q.2]

private lemma expCoord2D_apply_zero (q : ℝ × ℝ) :
    expCoord2D q 0 = Real.exp (q.1 + q.2) := rfl

private lemma expCoord2D_apply_one (q : ℝ × ℝ) :
    expCoord2D q 1 = Real.exp q.2 := rfl

private lemma continuous_expCoord2D : Continuous expCoord2D := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact Real.continuous_exp.comp (continuous_fst.add continuous_snd)
  · exact Real.continuous_exp.comp continuous_snd

private lemma log_ratio_expCoord2D (q : ℝ × ℝ) :
    Real.log (expCoord2D q 0 / expCoord2D q 1) = q.1 := by
  rw [expCoord2D_apply_zero, expCoord2D_apply_one, ← Real.exp_sub, add_sub_cancel_right,
    Real.log_exp]

private lemma expCoord2D_log_eq {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) :
    expCoord2D (Real.log (p 0 / p 1), Real.log (p 1)) = p := by
  ext i
  fin_cases i
  · simp [expCoord2D, Real.exp_add, Real.exp_log (div_pos hp0 hp1), Real.exp_log hp1,
      div_mul_cancel₀ _ hp1.ne']
  · simp [expCoord2D, Real.exp_log hp1]

private lemma image_logRatio_eq_fst_preimage
    {V : Set (EuclideanSpace ℝ (Fin 2))} (hV_pos : ∀ p ∈ V, ∀ i : Fin 2, 0 < p i) :
    (fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / p 1)) '' V =
      Prod.fst '' (expCoord2D ⁻¹' V) := by
  ext s
  constructor
  · rintro ⟨p, hpV, rfl⟩
    refine ⟨(Real.log (p 0 / p 1), Real.log (p 1)), ?_, rfl⟩
    simpa [Set.mem_preimage, expCoord2D_log_eq (hV_pos p hpV 0) (hV_pos p hpV 1)] using hpV
  · rintro ⟨q, hqV, rfl⟩
    exact ⟨expCoord2D q, hqV, log_ratio_expCoord2D q⟩

/-- If `V` is an open subset of the positive quadrant in `ℝ²`, then the image of `V` under the
log-ratio map `p ↦ Real.log (p 0 / p 1)` is open in `ℝ`. -/
theorem isOpen_logRatioImage2D {V : Set (EuclideanSpace ℝ (Fin 2))}
    (hV_open : IsOpen V) (hV_pos : ∀ p ∈ V, ∀ i : Fin 2, 0 < p i) :
    IsOpen ((fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / p 1)) '' V) := by
  rw [image_logRatio_eq_fst_preimage hV_pos]
  exact isOpenMap_fst _ (hV_open.preimage continuous_expCoord2D)

/-- If `V` is a preconnected subset of the positive quadrant in `ℝ²`, then the image of `V` under
the log-ratio map `p ↦ Real.log (p 0 / p 1)` is preconnected in `ℝ`. -/
theorem isPreconnected_logRatioImage2D {V : Set (EuclideanSpace ℝ (Fin 2))}
    (hV_conn : IsPreconnected V) (hV_pos : ∀ p ∈ V, ∀ i : Fin 2, 0 < p i) :
    IsPreconnected ((fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / p 1)) '' V) := by
  refine hV_conn.image _ fun p hpV ↦ ?_
  have hp0 : 0 < p 0 := hV_pos p hpV 0
  have hp1 : 0 < p 1 := hV_pos p hpV 1
  have hdiv : p 0 / p 1 ≠ 0 := (div_pos hp0 hp1).ne'
  have hc0 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) p :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt
  have hc1 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) p :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousAt
  exact ((hc0.div hc1 hp1.ne').log hdiv).continuousWithinAt

/-! ### Second Fréchet derivative of `G = exp ∘ g` -/

/-- If `G` is `C²` and positive on an open set `V`, and `g = Real.log ∘ G` on `V`, then
`D²G(p)(u, v) = G(p) * (D²g(p)(u, v) + Dg(p)(u) * Dg(p)(v))` at every `p ∈ V`. -/
theorem secondFDeriv_eq_mul_add_fderiv_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} (hV_open : IsOpen V)
    {G g : E → ℝ} (hG_cd : ContDiffOn ℝ 2 G V) (hG_pos : ∀ p ∈ V, 0 < G p)
    (hg : ∀ p ∈ V, g p = Real.log (G p)) {p : E} (hp : p ∈ V) (u v : E) :
    fderiv ℝ (fderiv ℝ G) p u v =
      G p * (fderiv ℝ (fderiv ℝ g) p u v + fderiv ℝ g p u * fderiv ℝ g p v) := by
  have hG_fderiv : ∀ q ∈ V, fderiv ℝ G q = G q • fderiv ℝ g q := by
    intro q hqV
    have hGq_cd : ContDiffAt ℝ 2 G q := hG_cd.contDiffAt (hV_open.mem_nhds hqV)
    have hGq_diff : HasFDerivAt G (fderiv ℝ G q) q :=
      (hGq_cd.differentiableAt (by simp)).hasFDerivAt
    have hgq_log : HasFDerivAt (fun y ↦ Real.log (G y)) ((G q)⁻¹ • fderiv ℝ G q) q :=
      hGq_diff.log (hG_pos q hqV).ne'
    have h_ev : g =ᶠ[𝓝 q] fun y ↦ Real.log (G y) :=
      Filter.eventually_of_mem (hV_open.mem_nhds hqV) fun y hyV ↦ hg y hyV
    have hgq : fderiv ℝ g q = (G q)⁻¹ • fderiv ℝ G q :=
      (hgq_log.congr_of_eventuallyEq h_ev).fderiv
    rw [hgq, smul_smul, mul_inv_cancel₀ (hG_pos q hqV).ne', one_smul]
  have hGp_cd : ContDiffAt ℝ 2 G p := hG_cd.contDiffAt (hV_open.mem_nhds hp)
  have hGp_diff : HasFDerivAt G (fderiv ℝ G p) p :=
    (hGp_cd.differentiableAt (by simp)).hasFDerivAt
  have hg_ev : g =ᶠ[𝓝 p] fun y ↦ Real.log (G y) :=
    Filter.eventually_of_mem (hV_open.mem_nhds hp) fun y hyV ↦ hg y hyV
  have hgp_cd : ContDiffAt ℝ 2 g p :=
    (hGp_cd.log (hG_pos p hp).ne').congr_of_eventuallyEq hg_ev
  have hgp'_diff : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) p) p :=
    ((hgp_cd.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt_one).hasFDerivAt
  have hsmul : HasFDerivAt (fun q ↦ G q • fderiv ℝ g q)
      (G p • fderiv ℝ (fderiv ℝ g) p + (fderiv ℝ G p).smulRight (fderiv ℝ g p)) p :=
    hGp_diff.smul hgp'_diff
  have hfderiv_ev : fderiv ℝ G =ᶠ[𝓝 p] fun q ↦ G q • fderiv ℝ g q :=
    Filter.eventually_of_mem (hV_open.mem_nhds hp) fun q hqV ↦ hG_fderiv q hqV
  have hD2G : fderiv ℝ (fderiv ℝ G) p =
      G p • fderiv ℝ (fderiv ℝ g) p + (fderiv ℝ G p).smulRight (fderiv ℝ g p) :=
    (hsmul.congr_of_eventuallyEq hfderiv_ev).fderiv
  have hD1G : fderiv ℝ G p = G p • fderiv ℝ g p := hG_fderiv p hp
  rw [hD2G]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, hD1G]
  ring

/-! ### Determinant of the logarithmic Hessian in 2D -/

private abbrev proj2D (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma hasFDerivAt_proj2D (i : Fin 2) (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) (proj2D i) q :=
  (proj2D i).hasFDerivAt

private lemma proj2D_apply (i : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) :
    proj2D i u = u i := rfl

private lemma proj2D_single (i j : Fin 2) :
    proj2D i (EuclideanSpace.single j (1 : ℝ)) = if i = j then 1 else 0 := by
  simp [proj2D, PiLp.single_apply]

private def logRatioDiff2D (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (q 0)⁻¹ • proj2D 0 - (q 1)⁻¹ • proj2D 1

private def logSndDiff2D (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (q 1)⁻¹ • proj2D 1

private def logGradCoeffA (ℋ ρ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  deriv ℋ (Real.log (q 0 / q 1)) + deriv ρ (Real.log (q 0 / q 1)) * Real.log (q 1)

private def logGradCoeff0 (ℋ ρ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  logGradCoeffA ℋ ρ q * (q 0)⁻¹

private def logGradCoeff1 (ℋ ρ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (ρ (Real.log (q 0 / q 1)) - logGradCoeffA ℋ ρ q) * (q 1)⁻¹

private def logGradCoeffA' (ℋ ρ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (deriv (deriv ℋ) (Real.log (q 0 / q 1)) +
      deriv (deriv ρ) (Real.log (q 0 / q 1)) * Real.log (q 1)) • logRatioDiff2D q +
    deriv ρ (Real.log (q 0 / q 1)) • logSndDiff2D q

private def logGradCoeff0' (ℋ ρ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  logGradCoeffA ℋ ρ q • (-(q 0 ^ 2)⁻¹ • proj2D 0) + (q 0)⁻¹ • logGradCoeffA' ℋ ρ q

private def logGradCoeff1' (ℋ ρ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ρ (Real.log (q 0 / q 1)) - logGradCoeffA ℋ ρ q) • (-(q 1 ^ 2)⁻¹ • proj2D 1) +
    (q 1)⁻¹ • (deriv ρ (Real.log (q 0 / q 1)) • logRatioDiff2D q - logGradCoeffA' ℋ ρ q)

private lemma hasFDerivAt_logRatio2D {q : EuclideanSpace ℝ (Fin 2)}
    (hq0 : q 0 ≠ 0) (hq1 : q 1 ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (y 0 / y 1))
      (logRatioDiff2D q) q := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (y 0))
      ((q 0)⁻¹ • proj2D 0) q :=
    (hasFDerivAt_proj2D 0 q).log hq0
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (y 1))
      ((q 1)⁻¹ • proj2D 1) q :=
    (hasFDerivAt_proj2D 1 q).log hq1
  have hc0 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) q :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt
  have hc1 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) q :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousAt
  have h_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (y 0 / y 1)) =ᶠ[𝓝 q]
      fun y ↦ Real.log (y 0) - Real.log (y 1) := by
    filter_upwards [hc0.eventually_ne hq0, hc1.eventually_ne hq1] with y hy0 hy1
    exact Real.log_div hy0 hy1
  exact (h0.sub h1).congr_of_eventuallyEq h_eq

private lemma hasFDerivAt_logSnd2D {q : EuclideanSpace ℝ (Fin 2)} (hq1 : q 1 ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (y 1)) (logSndDiff2D q) q :=
  (hasFDerivAt_proj2D 1 q).log hq1

private lemma contDiffAt_of_mem_image_logRatio
    {V : Set (EuclideanSpace ℝ (Fin 2))} (hV_open : IsOpen V)
    (hV_pos : ∀ p ∈ V, ∀ i : Fin 2, 0 < p i)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ ((fun p : EuclideanSpace ℝ (Fin 2) ↦
      Real.log (p 0 / p 1)) '' V))
    {q : EuclideanSpace ℝ (Fin 2)} (hqV : q ∈ V) :
    ContDiffAt ℝ 2 φ (Real.log (q 0 / q 1)) := by
  have hI_open : IsOpen ((fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / p 1)) '' V) :=
    isOpen_logRatioImage2D hV_open hV_pos
  exact hφ.contDiffAt (hI_open.mem_nhds (Set.mem_image_of_mem _ hqV))

private lemma hasFDerivAt_g_logRep
    {V : Set (EuclideanSpace ℝ (Fin 2))} (hV_open : IsOpen V)
    (hV_pos : ∀ p ∈ V, ∀ i : Fin 2, 0 < p i)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} {ℋ ρ : ℝ → ℝ}
    (hℋ : ContDiffOn ℝ 2 ℋ ((fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / p 1)) '' V))
    (hρ : ContDiffOn ℝ 2 ρ ((fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / p 1)) '' V))
    (hg : ∀ p ∈ V, g p = ℋ (Real.log (p 0 / p 1)) + ρ (Real.log (p 0 / p 1)) * Real.log (p 1))
    {q : EuclideanSpace ℝ (Fin 2)} (hqV : q ∈ V) :
    HasFDerivAt g (logGradCoeff0 ℋ ρ q • proj2D 0 + logGradCoeff1 ℋ ρ q • proj2D 1) q := by
  have hq0 : q 0 ≠ 0 := (hV_pos q hqV 0).ne'
  have hq1 : q 1 ≠ 0 := (hV_pos q hqV 1).ne'
  have hs_diff := hasFDerivAt_logRatio2D hq0 hq1
  have hw_diff := hasFDerivAt_logSnd2D hq1
  have hℋ_at := contDiffAt_of_mem_image_logRatio hV_open hV_pos hℋ hqV
  have hρ_at := contDiffAt_of_mem_image_logRatio hV_open hV_pos hρ hqV
  have hℋ_d : HasDerivAt ℋ (deriv ℋ (Real.log (q 0 / q 1))) (Real.log (q 0 / q 1)) :=
    (hℋ_at.differentiableAt (by simp)).hasDerivAt
  have hρ_d : HasDerivAt ρ (deriv ρ (Real.log (q 0 / q 1))) (Real.log (q 0 / q 1)) :=
    (hρ_at.differentiableAt (by simp)).hasDerivAt
  have hℋs := hℋ_d.comp_hasFDerivAt q hs_diff
  have hρs := hρ_d.comp_hasFDerivAt q hs_diff
  have hsum := hℋs.add (hρs.fun_mul hw_diff)
  have h_ev : g =ᶠ[𝓝 q]
      fun y ↦ ℋ (Real.log (y 0 / y 1)) + ρ (Real.log (y 0 / y 1)) * Real.log (y 1) :=
    Filter.eventually_of_mem (hV_open.mem_nhds hqV) fun y hyV ↦ hg y hyV
  refine (hsum.congr_of_eventuallyEq h_ev).congr_fderiv ?_
  ext u
  simp only [add_apply, sub_apply, smul_apply, Function.comp_apply, proj2D_apply, smul_eq_mul,
    logRatioDiff2D, logSndDiff2D, logGradCoeff0, logGradCoeff1, logGradCoeffA]
  ring

private lemma hasFDerivAt_logGradCoeffs
    {V : Set (EuclideanSpace ℝ (Fin 2))} (hV_open : IsOpen V)
    (hV_pos : ∀ p ∈ V, ∀ i : Fin 2, 0 < p i)
    {ℋ ρ : ℝ → ℝ}
    (hℋ : ContDiffOn ℝ 2 ℋ ((fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / p 1)) '' V))
    (hρ : ContDiffOn ℝ 2 ρ ((fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / p 1)) '' V))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ V) :
    HasFDerivAt (logGradCoeff0 ℋ ρ) (logGradCoeff0' ℋ ρ p) p ∧
      HasFDerivAt (logGradCoeff1 ℋ ρ) (logGradCoeff1' ℋ ρ p) p := by
  have hp0 : p 0 ≠ 0 := (hV_pos p hp 0).ne'
  have hp1 : p 1 ≠ 0 := (hV_pos p hp 1).ne'
  have hs_diff := hasFDerivAt_logRatio2D hp0 hp1
  have hw_diff := hasFDerivAt_logSnd2D hp1
  have hℋ_at := contDiffAt_of_mem_image_logRatio hV_open hV_pos hℋ hp
  have hρ_at := contDiffAt_of_mem_image_logRatio hV_open hV_pos hρ hp
  have hℋ'_d : HasDerivAt (deriv ℋ) (deriv (deriv ℋ) (Real.log (p 0 / p 1)))
      (Real.log (p 0 / p 1)) :=
    ((hℋ_at.derivWithin (m := 1) (by norm_num)).differentiableAt_one).hasDerivAt
  have hρ'_d : HasDerivAt (deriv ρ) (deriv (deriv ρ) (Real.log (p 0 / p 1)))
      (Real.log (p 0 / p 1)) :=
    ((hρ_at.derivWithin (m := 1) (by norm_num)).differentiableAt_one).hasDerivAt
  have hρ_d : HasDerivAt ρ (deriv ρ (Real.log (p 0 / p 1))) (Real.log (p 0 / p 1)) :=
    (hρ_at.differentiableAt (by simp)).hasDerivAt
  have hA_diff : HasFDerivAt (logGradCoeffA ℋ ρ) (logGradCoeffA' ℋ ρ p) p := by
    have h1 := hℋ'_d.comp_hasFDerivAt p hs_diff
    have h2 := hρ'_d.comp_hasFDerivAt p hs_diff
    refine (h1.add (h2.fun_mul hw_diff)).congr_fderiv ?_
    ext u
    simp only [logGradCoeffA', add_apply, smul_apply, Function.comp_apply, smul_eq_mul]
    ring
  have hinv0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0)⁻¹)
      (-(p 0 ^ 2)⁻¹ • proj2D 0) p :=
    (hasDerivAt_inv hp0).comp_hasFDerivAt p (hasFDerivAt_proj2D 0 p)
  have hinv1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1)⁻¹)
      (-(p 1 ^ 2)⁻¹ • proj2D 1) p :=
    (hasDerivAt_inv hp1).comp_hasFDerivAt p (hasFDerivAt_proj2D 1 p)
  have hρs := hρ_d.comp_hasFDerivAt p hs_diff
  exact ⟨hA_diff.fun_mul hinv0, (hρs.sub hA_diff).fun_mul hinv1⟩

private lemma secondFDeriv_g_logRep
    {V : Set (EuclideanSpace ℝ (Fin 2))} (hV_open : IsOpen V)
    (hV_pos : ∀ p ∈ V, ∀ i : Fin 2, 0 < p i)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} {ℋ ρ : ℝ → ℝ}
    (hℋ : ContDiffOn ℝ 2 ℋ ((fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / p 1)) '' V))
    (hρ : ContDiffOn ℝ 2 ρ ((fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / p 1)) '' V))
    (hg : ∀ p ∈ V, g p = ℋ (Real.log (p 0 / p 1)) + ρ (Real.log (p 0 / p 1)) * Real.log (p 1))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ V) :
    fderiv ℝ (fderiv ℝ g) p =
      (logGradCoeff0' ℋ ρ p).smulRight (proj2D 0) +
        (logGradCoeff1' ℋ ρ p).smulRight (proj2D 1) := by
  have hcoeffs := hasFDerivAt_logGradCoeffs hV_open hV_pos hℋ hρ hp
  have hsum := (hcoeffs.1.smul_const (proj2D 0)).add (hcoeffs.2.smul_const (proj2D 1))
  have h_ev : fderiv ℝ g =ᶠ[𝓝 p] fun q ↦
      logGradCoeff0 ℋ ρ q • proj2D 0 + logGradCoeff1 ℋ ρ q • proj2D 1 :=
    Filter.eventually_of_mem (hV_open.mem_nhds hp) fun q hqV ↦
      (hasFDerivAt_g_logRep hV_open hV_pos hℋ hρ hg hqV).fderiv
  exact (hsum.congr_of_eventuallyEq h_ev).fderiv

private lemma logHessian_entry_eq {ℋ ρ : ℝ → ℝ} {s w : ℝ} (i j : Fin 2) :
    let p : EuclideanSpace ℝ (Fin 2) := !₂[Real.exp (s + w), Real.exp w]
    let A := deriv ℋ s + deriv ρ s * w
    let A' := deriv (deriv ℋ) s + deriv (deriv ρ) s * w
    let b := ρ s
    let b' := deriv ρ s
    ((logGradCoeff0' ℋ ρ p).smulRight (proj2D 0) +
        (logGradCoeff1' ℋ ρ p).smulRight (proj2D 1))
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      (logGradCoeff0 ℋ ρ p • proj2D 0 + logGradCoeff1 ℋ ρ p • proj2D 1)
          (EuclideanSpace.single i 1) *
        (logGradCoeff0 ℋ ρ p • proj2D 0 + logGradCoeff1 ℋ ρ p • proj2D 1)
          (EuclideanSpace.single j 1) =
      match i, j with
      | 0, 0 => (A' - A + A ^ 2) / Real.exp (s + w) ^ 2
      | 0, 1 => (b' - A' + A * (b - A)) / (Real.exp (s + w) * Real.exp w)
      | 1, 0 => (b' - A' + A * (b - A)) / (Real.exp (s + w) * Real.exp w)
      | 1, 1 => (A' - 2 * b' + A - b + (b - A) ^ 2) / Real.exp w ^ 2 := by
  intro p A A' b b'
  have hp0 : p 0 = Real.exp (s + w) := rfl
  have hp1 : p 1 = Real.exp w := rfl
  have hs_eq : Real.log (p 0 / p 1) = s := log_ratio_expCoord2D (s, w)
  have hw_eq : Real.log (p 1) = w := by rw [hp1, Real.log_exp]
  have hexp0 : Real.exp (s + w) ≠ 0 := (Real.exp_pos _).ne'
  have hexp1 : Real.exp w ≠ 0 := (Real.exp_pos _).ne'
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, proj2D_single,
    smul_eq_mul, logGradCoeff0', logGradCoeff1', logGradCoeffA', logRatioDiff2D, logSndDiff2D,
    logGradCoeff0, logGradCoeff1, logGradCoeffA]
  rw [hs_eq, hw_eq, hp0, hp1]
  fin_cases i <;> fin_cases j <;>
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.reduceEq,
        mul_one, mul_zero, add_zero, zero_add, sub_zero]
      field_simp [hexp0, hexp1]
      ring

/-- Explicit `2 × 2` determinant identity for the logarithmic Hessian
`D²g(p) + Dg(p) ⊗ Dg(p)` at `p = !₂[Real.exp (s + w), Real.exp w]` when `g` admits the
representation `g(p) = ℋ(s) + ρ(s) * w` with `s = Real.log (p 0 / p 1)` and `w = Real.log (p 1)`.
-/
theorem det_hessian_logRepresentation_eq
    {V : Set (EuclideanSpace ℝ (Fin 2))} (hV_open : IsOpen V)
    (hV_pos : ∀ p ∈ V, ∀ i : Fin 2, 0 < p i)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} {ℋ ρ : ℝ → ℝ}
    (hℋ : ContDiffOn ℝ 2 ℋ ((fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / p 1)) '' V))
    (hρ : ContDiffOn ℝ 2 ρ ((fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / p 1)) '' V))
    (hg : ∀ p ∈ V, g p =
      ℋ (Real.log (p 0 / p 1)) + ρ (Real.log (p 0 / p 1)) * Real.log (p 1))
    {s w : ℝ} (hp : !₂[Real.exp (s + w), Real.exp w] ∈ V) :
    (Matrix.of fun i j : Fin 2 ↦
      fderiv ℝ (fderiv ℝ g) !₂[Real.exp (s + w), Real.exp w]
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ g !₂[Real.exp (s + w), Real.exp w] (EuclideanSpace.single i 1) *
          fderiv ℝ g !₂[Real.exp (s + w), Real.exp w] (EuclideanSpace.single j 1)).det =
      Real.exp (-2 * s - 4 * w) *
        (((ρ s - 1) * deriv ρ s ^ 2) * w ^ 2 +
          ((ρ s - 1) * (ρ s * deriv (deriv ρ) s + (2 * deriv ℋ s - ρ s) * deriv ρ s -
            2 * deriv ρ s ^ 2)) * w +
          ((ρ s - 1) * (deriv ℋ s ^ 2 + ρ s * (deriv (deriv ℋ) s - deriv ℋ s) -
            2 * deriv ℋ s * deriv ρ s) - deriv ρ s ^ 2)) := by
  have hD1g := (hasFDerivAt_g_logRep hV_open hV_pos hℋ hρ hg hp).fderiv
  have hD2g := secondFDeriv_g_logRep hV_open hV_pos hℋ hρ hg hp
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.isValue, hD1g, hD2g]
  rw [logHessian_entry_eq 0 0, logHessian_entry_eq 0 1, logHessian_entry_eq 1 0,
    logHessian_entry_eq 1 1]
  dsimp only
  have hexp0 : Real.exp (s + w) ≠ 0 := (Real.exp_pos _).ne'
  have hexp1 : Real.exp w ≠ 0 := (Real.exp_pos _).ne'
  have hexp_inv : (Real.exp (s + w) ^ 2 * Real.exp w ^ 2)⁻¹ = Real.exp (-2 * s - 4 * w) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_neg]
    congr 1
    ring
  rw [← hexp_inv]
  field_simp [hexp0, hexp1]
  ring

/-! ### Extraction of `(ρ - 1) * (ρ')^2 = 0` and constancy of `ρ` -/

/-- Under the hypotheses of two-dimensional logarithmic rigidity, `(ρ s - 1) * (deriv ρ s) ^ 2 = 0`
at every point `s` of the log-ratio image. -/
theorem sub_one_mul_deriv_sq_eq_zero_of_det_hessian_eq_zero
    {V : Set (EuclideanSpace ℝ (Fin 2))} (hV_open : IsOpen V)
    (hV_pos : ∀ p ∈ V, ∀ i : Fin 2, 0 < p i)
    {G : EuclideanSpace ℝ (Fin 2) → ℝ} (hG_cd : ContDiffOn ℝ 2 G V)
    (hG_pos : ∀ p ∈ V, 0 < G p)
    {ℋ ρ : ℝ → ℝ}
    (hℋ : ContDiffOn ℝ 2 ℋ ((fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / p 1)) '' V))
    (hρ : ContDiffOn ℝ 2 ρ ((fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / p 1)) '' V))
    (hrep : ∀ p ∈ V, Real.log (G p) =
      ℋ (Real.log (p 0 / p 1)) + ρ (Real.log (p 0 / p 1)) * Real.log (p 1))
    (hdet : ∀ p ∈ V,
      (Matrix.of fun i j : Fin 2 ↦
        fderiv ℝ (fderiv ℝ G) p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det = 0) :
    ∀ s ∈ (fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / p 1)) '' V,
      (ρ s - 1) * deriv ρ s ^ 2 = 0 := by
  intro s hsI
  rcases hsI with ⟨p₀, hp₀V, rfl⟩
  set s : ℝ := Real.log (p₀ 0 / p₀ 1)
  let W : Set ℝ := {w : ℝ | expCoord2D (s, w) ∈ V}
  have hW_open : IsOpen W :=
    hV_open.preimage (continuous_expCoord2D.comp (continuous_const.prodMk continuous_id))
  have hw₀ : Real.log (p₀ 1) ∈ W := by
    change expCoord2D (s, Real.log (p₀ 1)) ∈ V
    rwa [expCoord2D_log_eq (hV_pos p₀ hp₀V 0) (hV_pos p₀ hp₀V 1)]
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hW_open (Real.log (p₀ 1)) hw₀
  let w₀ : ℝ := Real.log (p₀ 1)
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hδ_lt : δ < r := half_lt_self hr_pos
  have h_quad : ∀ w ∈ W,
      ((ρ s - 1) * deriv ρ s ^ 2) * w ^ 2 +
        ((ρ s - 1) * (ρ s * deriv (deriv ρ) s + (2 * deriv ℋ s - ρ s) * deriv ρ s -
          2 * deriv ρ s ^ 2)) * w +
        ((ρ s - 1) * (deriv ℋ s ^ 2 + ρ s * (deriv (deriv ℋ) s - deriv ℋ s) -
          2 * deriv ℋ s * deriv ρ s) - deriv ρ s ^ 2) = 0 := by
    intro w hwW
    have hpW : !₂[Real.exp (s + w), Real.exp w] ∈ V := hwW
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ Real.log (G p)
    have hG_det : (Matrix.of fun i j : Fin 2 ↦
        fderiv ℝ (fderiv ℝ G) !₂[Real.exp (s + w), Real.exp w]
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det = 0 := hdet _ hpW
    have h_scale : (Matrix.of fun i j : Fin 2 ↦
        fderiv ℝ (fderiv ℝ G) !₂[Real.exp (s + w), Real.exp w]
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det =
        G !₂[Real.exp (s + w), Real.exp w] ^ 2 *
          (Matrix.of fun i j : Fin 2 ↦
            fderiv ℝ (fderiv ℝ g) !₂[Real.exp (s + w), Real.exp w]
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
              fderiv ℝ g !₂[Real.exp (s + w), Real.exp w] (EuclideanSpace.single i 1) *
                fderiv ℝ g !₂[Real.exp (s + w), Real.exp w] (EuclideanSpace.single j 1)).det := by
      simp only [Matrix.det_fin_two, Matrix.of_apply]
      rw [secondFDeriv_eq_mul_add_fderiv_mul hV_open hG_cd hG_pos (fun _ _ ↦ rfl) hpW,
        secondFDeriv_eq_mul_add_fderiv_mul hV_open hG_cd hG_pos (fun _ _ ↦ rfl) hpW,
        secondFDeriv_eq_mul_add_fderiv_mul hV_open hG_cd hG_pos (fun _ _ ↦ rfl) hpW,
        secondFDeriv_eq_mul_add_fderiv_mul hV_open hG_cd hG_pos (fun _ _ ↦ rfl) hpW]
      ring
    have hg_det : (Matrix.of fun i j : Fin 2 ↦
        fderiv ℝ (fderiv ℝ g) !₂[Real.exp (s + w), Real.exp w]
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ g !₂[Real.exp (s + w), Real.exp w] (EuclideanSpace.single i 1) *
            fderiv ℝ g !₂[Real.exp (s + w), Real.exp w] (EuclideanSpace.single j 1)).det = 0 := by
      have hG_sq_ne : G !₂[Real.exp (s + w), Real.exp w] ^ 2 ≠ 0 :=
        pow_ne_zero 2 (hG_pos _ hpW).ne'
      rw [hG_det] at h_scale
      exact (mul_eq_zero.mp h_scale.symm).resolve_left hG_sq_ne
    rw [det_hessian_logRepresentation_eq hV_open hV_pos hℋ hρ (fun p hpV ↦ hrep p hpV) hpW]
      at hg_det
    exact (mul_eq_zero.mp hg_det).resolve_left (Real.exp_pos _).ne'
  have hmem_minus : w₀ - δ ∈ W := by
    apply hr_sub
    rw [Metric.mem_ball, Real.dist_eq, show w₀ - δ - w₀ = -δ by ring, abs_neg,
      abs_of_pos hδ_pos]
    exact hδ_lt
  have hmem_mid : w₀ ∈ W := hw₀
  have hmem_plus : w₀ + δ ∈ W := by
    apply hr_sub
    rw [Metric.mem_ball, Real.dist_eq, show w₀ + δ - w₀ = δ by ring, abs_of_pos hδ_pos]
    exact hδ_lt
  have h1 := h_quad (w₀ - δ) hmem_minus
  have h2 := h_quad w₀ hmem_mid
  have h3 := h_quad (w₀ + δ) hmem_plus
  have hdiff : ((ρ s - 1) * deriv ρ s ^ 2) * (2 * δ ^ 2) = 0 := by
    linear_combination h3 - 2 * h2 + h1
  have htwo_delta : 2 * δ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hδ_pos.ne')
  exact (mul_eq_zero.mp hdiff).resolve_right htwo_delta

/-- Two-dimensional logarithmic rigidity: if a positive `C²` function `G` on an open
preconnected subset `V` of the positive quadrant in `ℝ²` has the logarithmic representation
`Real.log (G p) = ℋ (Real.log (p 0 / p 1)) + ρ (Real.log (p 0 / p 1)) * Real.log (p 1)` with
`C²` coefficients `ℋ, ρ` on the log-ratio image `I` and everywhere vanishing Hessian determinant,
then `ρ` is constant on `I`. -/
theorem const_of_det_hessian_eq_zero_of_logRepresentation
    {V : Set (EuclideanSpace ℝ (Fin 2))} (hV_open : IsOpen V) (hV_conn : IsPreconnected V)
    (hV_pos : ∀ p ∈ V, ∀ i : Fin 2, 0 < p i)
    {G : EuclideanSpace ℝ (Fin 2) → ℝ} (hG_cd : ContDiffOn ℝ 2 G V)
    (hG_pos : ∀ p ∈ V, 0 < G p)
    {ℋ ρ : ℝ → ℝ}
    (hℋ : ContDiffOn ℝ 2 ℋ ((fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / p 1)) '' V))
    (hρ : ContDiffOn ℝ 2 ρ ((fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / p 1)) '' V))
    (hrep : ∀ p ∈ V, Real.log (G p) =
      ℋ (Real.log (p 0 / p 1)) + ρ (Real.log (p 0 / p 1)) * Real.log (p 1))
    (hdet : ∀ p ∈ V,
      (Matrix.of fun i j : Fin 2 ↦
        fderiv ℝ (fderiv ℝ G) p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det = 0) :
    ∃ c : ℝ, ∀ s ∈ (fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / p 1)) '' V, ρ s = c := by
  let I : Set ℝ := (fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p 0 / p 1)) '' V
  have hI_open : IsOpen I := isOpen_logRatioImage2D hV_open hV_pos
  have hI_conn : IsPreconnected I := isPreconnected_logRatioImage2D hV_conn hV_pos
  have h_eq0 : ∀ s ∈ I, (ρ s - 1) * deriv ρ s ^ 2 = 0 :=
    sub_one_mul_deriv_sq_eq_zero_of_det_hessian_eq_zero hV_open hV_pos hG_cd hG_pos hℋ hρ hrep hdet
  by_cases hAllOne : ∀ s ∈ I, ρ s = 1
  · exact ⟨1, hAllOne⟩
  · push Not at hAllOne
    obtain ⟨s₀, hs₀I, hs₀_ne⟩ := hAllOne
    let c : ℝ := ρ s₀
    have hc_ne : c ≠ 1 := hs₀_ne
    let E : Set ℝ := I ∩ ρ ⁻¹' {1}ᶜ
    have hρ_diff : DifferentiableOn ℝ ρ I :=
      fun s hsI ↦ ((hρ.contDiffAt (hI_open.mem_nhds hsI)).differentiableAt
        (by simp)).differentiableWithinAt
    have hρ_cont : ContinuousOn ρ I := hρ_diff.continuousOn
    have hE_open : IsOpen E := hρ_cont.isOpen_inter_preimage hI_open isOpen_compl_singleton
    have hE_deriv : E.EqOn (deriv ρ) 0 := by
      intro s hsE
      have hprod := h_eq0 s hsE.1
      have hsub : ρ s - 1 ≠ 0 := sub_ne_zero.mpr hsE.2
      have hsq : deriv ρ s ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_left hsub
      exact sq_eq_zero_iff.mp hsq
    let U : Set ℝ := E ∩ ρ ⁻¹' {c}
    let W : Set ℝ := I ∩ ρ ⁻¹' {c}ᶜ
    have hU_open : IsOpen U :=
      hE_open.isOpen_inter_preimage_of_deriv_eq_zero (hρ_diff.mono Set.inter_subset_left)
        hE_deriv {c}
    have hW_open : IsOpen W := hρ_cont.isOpen_inter_preimage hI_open isOpen_compl_singleton
    have hI_sub : I ⊆ U ∪ W := by
      intro s hsI
      by_cases hsc : ρ s = c
      · left
        exact ⟨⟨hsI, by simpa [hsc] using hc_ne⟩, hsc⟩
      · right
        exact ⟨hsI, hsc⟩
    have hIU_nonempty : (I ∩ U).Nonempty :=
      ⟨s₀, hs₀I, ⟨hs₀I, hs₀_ne⟩, rfl⟩
    refine ⟨c, fun s hsI ↦ ?_⟩
    by_contra hsc
    have hIW_nonempty : (I ∩ W).Nonempty := ⟨s, hsI, hsI, hsc⟩
    obtain ⟨x, -, hxU, hxW⟩ := hI_conn U W hU_open hW_open hI_sub hIU_nonempty hIW_nonempty
    exact hxW.2 hxU.2

end

end Papers.arxiv_2609_27646
