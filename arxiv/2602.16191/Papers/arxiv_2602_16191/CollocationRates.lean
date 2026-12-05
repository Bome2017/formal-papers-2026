module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank K. Shukla, Gobinda Rakshit, Akshay
   S. Rane, "Projection-based approximations for eigenvalue problems of Fredholm integral
   operators with Green's kernels", arXiv:2602.16191, https://arxiv.org/abs/2602.16191. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16191.BanachOsborn
public import Papers.arxiv_2602_16191.ModifiedCollocationR0

import PaperLib.Analysis.Normed.ComplexificationSpectrum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Collocation and Modified Collocation Convergence Rates for Green's Kernels

Formalizes Section 4.2 (`Lemma \ref{lem3}`, `Lemma \ref{lem4}`, `Theorem \ref{tc1}`, and the
second `Theorem \ref{tc2}`, lines 817--953) of `SKS-GR-ASR_v3.tex`
(`arXiv:2602.16191v3`), building on `CollocationBounds.lean` (`Proposition \ref{pro2}`),
`CollocationR0Deriv.lean`, and `ModifiedCollocationR0.lean`:

* Operator-norm bounds on `R(E_0)` for collocation `Q_n K` (`collocation_opNorm_bounds`,
  Lemma `lem3`) and Kulkarni's modified collocation `K_n^M`
  (`modifiedCollocation_opNorm_bounds_unconditional`, `modifiedCollocation_opNorm_bounds`,
  Lemma `lem4`).
* Simple-eigenvalue and eigenvector convergence orders for collocation / iterated collocation
  (`collocation_simple_eigenvalue_rates`, Theorem `tc1`) and modified / iterated modified
  collocation (`modifiedCollocation_simple_eigenvalue_rates`, Theorem `tc2`).
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Metric Set Topology TauCeti.Contour
open scoped BigOperators ContDiff BoundedContinuousFunction Interval ENNReal Real Polynomial

namespace Papers.arxiv_2602_16191

/-! ## 1. Operator-Norm Bounds on `R(E_0)` (`Lemma \ref{lem3}` and `Lemma \ref{lem4}`) -/

private lemma apply_mem_range_rieszProjection_of_mem_rates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {K : E →L[ℂ] E} {W : Set ℂ} {C : TauCeti.Contour.Cycle}
    (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle W C) {y : E}
    (hy : y ∈ LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) :
    K y ∈ LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap := by
  obtain ⟨u, hu⟩ := hy
  refine ⟨K u, ?_⟩
  have hcomm := LinearPMap.rieszProjection_apply_comm hC.isIn_resolventSet
    (⟨u, Submodule.mem_top⟩ : (K.toLinearMap.toPMap ⊤).domain)
  change ((K.toLinearMap.toPMap ⊤).rieszProjection C) (K u) =
    K (((K.toLinearMap.toPMap ⊤).rieszProjection C) u) at hcomm
  change ((K.toLinearMap.toPMap ⊤).rieszProjection C) u = y at hu
  change ((K.toLinearMap.toPMap ⊤).rieszProjection C) (K u) = K y
  rw [hcomm, hu]

private lemma exists_normC2r2_bound_of_mem_range_rieszProjection {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) {C : TauCeti.Contour.Cycle} {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0)
    (hC : ((fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C) :
    ∃ M_E : ℝ, 0 < M_E ∧
      ∀ z ∈ LinearMap.range
          (((fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap,
        ∃ φ_re φ_im : C(unitIcc, ℝ),
          z.re = unitContToLInf φ_re ∧ z.im = unitContToLInf φ_im ∧
          ContDiffOn ℝ (2 * r + 2 : ℕ)
            (fun t ↦ φ_re (Set.projIcc 0 1 zero_le_one t)) unitIcc ∧
          ContDiffOn ℝ (2 * r + 2 : ℕ)
            (fun t ↦ φ_im (Set.projIcc 0 1 zero_le_one t)) unitIcc ∧
          normC2r2 r φ_re ≤ M_E * ‖z‖ ∧ normC2r2 r φ_im ≤ M_E * ‖z‖ := by
  obtain ⟨M_E, hM_E_pos, hreg⟩ := exists_contDiffOn_of_mem_range_rieszProjection hκ hμ₀ hC
  refine ⟨M_E, hM_E_pos, fun z hz ↦ ?_⟩
  obtain ⟨φ_re, φ_im, hre, him, hcd_re, hcd_im, hbd_re, hbd_im⟩ := hreg z hz
  refine ⟨φ_re, φ_im, hre, him, hcd_re, hcd_im, ?_, ?_⟩
  · refine Finset.sup'_le _ _ fun q hq ↦
      csSup_le (Set.Nonempty.image _ ⟨0, ⟨le_rfl, zero_le_one⟩⟩) ?_
    rintro _ ⟨t, ht, rfl⟩; rw [Finset.mem_range] at hq; exact hbd_re q (by omega) t ht
  · refine Finset.sup'_le _ _ fun q hq ↦
      csSup_le (Set.Nonempty.image _ ⟨0, ⟨le_rfl, zero_le_one⟩⟩) ?_
    rintro _ ⟨t, ht, rfl⟩; rw [Finset.mem_range] at hq; exact hbd_im q (by omega) t ht

private lemma norm_complexify_apply_le_of_rieszBound {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : TauCeti.Contour.Cycle}
    (hC : ((fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    {M_E B : ℝ}
    (hreg : ∀ z ∈ LinearMap.range
        (((fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap,
      ∃ φ_re φ_im : C(unitIcc, ℝ),
        z.re = unitContToLInf φ_re ∧ z.im = unitContToLInf φ_im ∧
        ContDiffOn ℝ (2 * r + 2 : ℕ) (fun t ↦ φ_re (Set.projIcc 0 1 zero_le_one t)) unitIcc ∧
        ContDiffOn ℝ (2 * r + 2 : ℕ) (fun t ↦ φ_im (Set.projIcc 0 1 zero_le_one t)) unitIcc ∧
        normC2r2 r φ_re ≤ M_E * ‖z‖ ∧ normC2r2 r φ_im ≤ M_E * ‖z‖)
    (T : UnitLInf →L[ℝ] UnitLInf) {w : TauCeti.Complexification UnitLInf}
    (hw : w ∈ LinearMap.range
      (((fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)
    (hT : ∀ φ : C(unitIcc, ℝ),
      ContDiffOn ℝ (2 * r + 2 : ℕ) (fun t ↦ φ (Set.projIcc 0 1 zero_le_one t)) unitIcc →
      normC2r2 r φ ≤ M_E * ‖w‖ → ‖T (unitContToLInf φ)‖ ≤ B) :
    ‖T.complexify w‖ ≤ 2 * B := by
  have _ := hμ₀; have _ := hC
  obtain ⟨φ_re, φ_im, hre, him, hcd_re, hcd_im, hbd_re, hbd_im⟩ := hreg w hw
  refine (TauCeti.Complexification.norm_le_norm_re_add_norm_im _).trans ?_
  rw [ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im, hre, him]
  linarith [hT φ_re hcd_re hbd_re, hT φ_im hcd_im hbd_im]

private lemma opNorm_complexify_mul_pow_comp_rieszRange_le {r m k : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : TauCeti.Contour.Cycle}
    (hC : ((fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    {M_E : ℝ} (hM_E_pos : 0 < M_E)
    (hreg : ∀ z ∈ LinearMap.range
        (((fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap,
      ∃ φ_re φ_im : C(unitIcc, ℝ),
        z.re = unitContToLInf φ_re ∧ z.im = unitContToLInf φ_im ∧
        ContDiffOn ℝ (2 * r + 2 : ℕ) (fun t ↦ φ_re (Set.projIcc 0 1 zero_le_one t)) unitIcc ∧
        ContDiffOn ℝ (2 * r + 2 : ℕ) (fun t ↦ φ_im (Set.projIcc 0 1 zero_le_one t)) unitIcc ∧
        normC2r2 r φ_re ≤ M_E * ‖z‖ ∧ normC2r2 r φ_im ≤ M_E * ‖z‖)
    (T : UnitLInf →L[ℝ] UnitLInf) {A : ℝ} (hA : 0 ≤ A) {n : ℕ} (_hn : 1 ≤ n)
    (hT : ∀ φ : C(unitIcc, ℝ),
      ContDiffOn ℝ (2 * r + 2 : ℕ) (fun t ↦ φ (Set.projIcc 0 1 zero_le_one t)) unitIcc →
      ‖T (unitContToLInf φ)‖ ≤ A * normC2r2 r φ * (meshStep n) ^ k) :
    ‖(T.complexify * ((fredholmLInfOp hκ).complexify ^ m)).comp
      (LinearMap.range (((fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤).rieszProjection
        C).toLinearMap).subtypeL‖ ≤
      (2 * A * M_E * ‖(fredholmLInfOp hκ).complexify‖ ^ m + 1) * (meshStep n) ^ k := by
  let K := (fredholmLInfOp hκ).complexify
  have hh : 0 ≤ meshStep n := meshStep_nonneg n
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  let w : TauCeti.Complexification UnitLInf := (K ^ m) (y : TauCeti.Complexification UnitLInf)
  have hw_mem : w ∈ LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap := by
    dsimp only [w]; induction m with
    | zero => simp only [pow_zero, one_apply_eq_self, SetLike.coe_mem]
    | succ d ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact apply_mem_range_rieszProjection_of_mem_rates hC ih
  have hw_norm : ‖w‖ ≤ ‖K‖ ^ m * ‖y‖ := by
    dsimp only [w]
    suffices h : ∀ d : ℕ, ‖(K ^ d) (y : TauCeti.Complexification UnitLInf)‖ ≤ ‖K‖ ^ d * ‖y‖ from
      h m
    intro d; induction d with
    | zero => simp only [pow_zero, one_apply_eq_self, one_mul]; rfl
    | succ d ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact (K.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left ih (norm_nonneg K)).trans_eq
          (by rw [pow_succ', mul_assoc]))
  change ‖T.complexify w‖ ≤ _
  refine (norm_complexify_apply_le_of_rieszBound hκ hμ₀ hC hreg
    (B := A * (M_E * ‖K‖ ^ m * ‖y‖) * (meshStep n) ^ k) T hw_mem fun φ hcd hbd ↦
    (hT φ hcd).trans ?_).trans ?_
  · have hbd' : normC2r2 r φ ≤ M_E * ‖K‖ ^ m * ‖y‖ :=
      calc normC2r2 r φ ≤ M_E * ‖w‖ := hbd
        _ ≤ M_E * (‖K‖ ^ m * ‖y‖) := by gcongr
        _ = M_E * ‖K‖ ^ m * ‖y‖ := by ring
    gcongr
  · have hnn : 0 ≤ (meshStep n) ^ k * ‖y‖ := by positivity
    calc 2 * (A * (M_E * ‖K‖ ^ m * ‖y‖) * (meshStep n) ^ k)
        = (2 * A * M_E * ‖K‖ ^ m) * ((meshStep n) ^ k * ‖y‖) := by ring
      _ ≤ (2 * A * M_E * ‖K‖ ^ m + 1) * ((meshStep n) ^ k * ‖y‖) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hnn
      _ = (2 * A * M_E * ‖K‖ ^ m + 1) * (meshStep n) ^ k * ‖y‖ := by ring

private lemma complexify_mul_eq (S T : UnitLInf →L[ℝ] UnitLInf) :
    S.complexify * T.complexify = (S * T).complexify :=
  (ContinuousLinearMap.complexify_comp S T).symm

private lemma complexify_one_eq :
    (1 : TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf) =
      (1 : UnitLInf →L[ℝ] UnitLInf).complexify :=
  ContinuousLinearMap.complexify_id.symm

private lemma collocation_complexify_one_sub (n r : ℕ) (hn : 1 ≤ n) :
    ((1 : TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf) -
        (if hn' : 1 ≤ n then (interpProjUnitLInf n r hn').complexify else 0)) =
      ((1 : UnitLInf →L[ℝ] UnitLInf) - interpProjUnitLInf n r hn).complexify := by
  simp only [hn, ↓reduceDIte]
  rw [complexify_one_eq, ← ContinuousLinearMap.complexify_sub]

/-- **`Lemma \ref{lem3}` (Collocation product-norm bounds):** On the Riesz spectral subspace
$\mathcal{R}(E_0)$ associated with a nonzero isolated eigenvalue $\mu_0$ of
$\mathcal{K}_{\mathbb{C}}$,
$\|(\mathcal{K} - Q_n \mathcal{K})\mathcal{K}|_{\mathcal{R}(E_0)}\| = O(h^{2r+1})$ and
$\|\mathcal{K}(\mathcal{K} - Q_n \mathcal{K})\mathcal{K}|_{\mathcal{R}(E_0)}\| = O(h^{2r+2})$. -/
theorem collocation_opNorm_bounds {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreensKernel r κ₁ κ₂)
    {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : TauCeti.Contour.Cycle}
    (hC : ((fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C) :
    let K := (fredholmLInfOp hκ).complexify
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    let Q_n : ℕ → TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
      fun n ↦ if hn : 1 ≤ n then (interpProjUnitLInf n r hn).complexify else 0
    (∃ C₁ > 0, ∀ (n : ℕ) (_ : 1 ≤ n),
      ‖((K - Q_n n * K) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL‖ ≤
        C₁ * (meshStep n) ^ (2 * r + 1)) ∧
    (∃ C₂ > 0, ∀ (n : ℕ) (_ : 1 ≤ n),
      ‖(K * (K - Q_n n * K) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL‖ ≤
        C₂ * (meshStep n) ^ (2 * r + 2)) := by
  intro K E₀ Q_n
  obtain ⟨M_E, hM_E_pos, hreg⟩ := exists_normC2r2_bound_of_mem_range_rieszProjection hκ hμ₀ hC
  obtain ⟨C₄, hC₄_pos, hC₄⟩ := exists_interpProjLInf_error_const r (2 * r + 1) (by omega) le_rfl
  let C_ker : ℝ := greensKernelConst r κ₁ κ₂
  have hC_ker : 0 ≤ C_ker := greensKernelConst_nonneg r κ₁ κ₂
  refine ⟨⟨2 * C₄ * M_E * ‖K‖ ^ 2 + 1, by positivity, fun n hn ↦ ?_⟩,
    ⟨4 * C_ker * M_E * ‖K‖ ^ 2 + 1, by positivity, fun n hn ↦ ?_⟩⟩
  · have heq : (K - Q_n n * K) * K =
        ((1 : UnitLInf →L[ℝ] UnitLInf) - interpProjUnitLInf n r hn).complexify * K ^ 2 := by
      have hsub := collocation_complexify_one_sub n r hn
      rw [show K - Q_n n * K = (1 - Q_n n) * K by noncomm_ring, hsub, pow_two, mul_assoc]
    rw [heq]
    exact opNorm_complexify_mul_pow_comp_rieszRange_le (m := 2) (k := 2 * r + 1)
      hκ hμ₀ hC hM_E_pos hreg _ hC₄_pos.le hn fun φ hcd ↦
        norm_sub_interpProj_unitContToLInf_le (r := r) (k := 2 * r + 1) hn (by omega) (by omega)
          hC₄_pos hC₄ φ (hcd.of_le (by exact_mod_cast (by omega : 2 * r + 1 ≤ 2 * r + 2)))
          (fun t ht ↦ abs_iteratedDerivWithin_le_normC2r2 hcd (by omega) ht)
  · have heq : K * (K - Q_n n * K) * K =
        (fredholmLInfOp hκ *
          ((1 : UnitLInf →L[ℝ] UnitLInf) - interpProjUnitLInf n r hn)).complexify * K ^ 2 := by
      have hsub := collocation_complexify_one_sub n r hn
      rw [show K * (K - Q_n n * K) * K = K * (1 - Q_n n) * K ^ 2 by rw [pow_two]; noncomm_ring,
        hsub, complexify_mul_eq]
    rw [heq]
    refine (opNorm_complexify_mul_pow_comp_rieszRange_le (m := 2) (k := 2 * r + 2)
      hκ hμ₀ hC hM_E_pos hreg _ (by positivity : 0 ≤ 2 * C_ker) hn fun φ hcd ↦ ?_).trans_eq
      (by ring)
    rw [mul_apply_eq_comp, sub_apply, one_apply_eq_self, map_sub]
    exact norm_fredholmLInfOp_sub_interpProj_le hκ hn φ hcd

private lemma modifiedCollocation_r0_eq_K_sq {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (n : ℕ) (hn : 1 ≤ n) :
    let K := (fredholmLInfOp hκ).complexify
    let Q_n : TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
      if hn' : 1 ≤ n then (interpProjUnitLInf n r hn').complexify else 0
    let K_nM := modifiedOp Q_n K
    (K - K_nM) * K =
      (((1 : UnitLInf →L[ℝ] UnitLInf) - interpProjUnitLInf n r hn) * fredholmLInfOp hκ *
        ((1 : UnitLInf →L[ℝ] UnitLInf) - interpProjUnitLInf n r hn)).complexify * K ^ 1 ∧
    K * (K - K_nM) * K =
      (fredholmLInfOp hκ * ((1 : UnitLInf →L[ℝ] UnitLInf) - interpProjUnitLInf n r hn) *
        fredholmLInfOp hκ *
        ((1 : UnitLInf →L[ℝ] UnitLInf) - interpProjUnitLInf n r hn)).complexify * K ^ 1 := by
  intro K Q_n K_nM
  have hsub : 1 - Q_n = ((1 : UnitLInf →L[ℝ] UnitLInf) - interpProjUnitLInf n r hn).complexify :=
    collocation_complexify_one_sub n r hn
  constructor
  · dsimp only [K_nM]; rw [sub_modifiedOp_eq, hsub]
    simp only [K, complexify_mul_eq, pow_one]
  · dsimp only [K_nM]; rw [sub_modifiedOp_eq, hsub]
    simp only [K, complexify_mul_eq, pow_one, mul_assoc]

/-- Unconditional `O(h^3)` product-norm bounds for Kulkarni's modified collocation operator
$\mathcal{K}_n^M = Q_n \mathcal{K} + \mathcal{K} Q_n - Q_n \mathcal{K} Q_n$ at $r = 0$ under
`IsGreensKernel 0 κ₁ κ₂` alone (without extra $C^3$ regularity of $\partial_{ss}\kappa$). -/
theorem modifiedCollocation_opNorm_bounds_unconditional {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : TauCeti.Contour.Cycle}
    (hC : ((fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C) :
    let K := (fredholmLInfOp hκ).complexify
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    let Q_n (n : ℕ) :
        TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
      if hn : 1 ≤ n then (interpProjUnitLInf n r hn).complexify else 0
    let K_nM (n : ℕ) :
        TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
      modifiedOp (Q_n n) K
    (∃ C₁ > 0, ∀ (n : ℕ) (_ : 1 ≤ n),
      ‖((K - K_nM n) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL‖ ≤
        C₁ * (meshStep n) ^ (if r = 0 then 3 else 2 * r + 2)) ∧
    (∃ C₂ > 0, ∀ (n : ℕ) (_ : 1 ≤ n),
      ‖(K * (K - K_nM n) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL‖ ≤
        C₂ * (meshStep n) ^ (if r = 0 then 3 else 2 * r + 3)) := by
  intro K E₀ Q_n K_nM
  obtain ⟨C_prod, hC_prod_pos, hprod⟩ := norm_fredholmLInfOp_mul_sub_interpProj_le hκ
  obtain ⟨M_E, hM_E_pos, hreg⟩ := exists_normC2r2_bound_of_mem_range_rieszProjection hκ hμ₀ hC
  obtain ⟨C₄, hC₄_pos, hC₄⟩ := exists_interpProjLInf_error_const r (2 * r + 1) (by omega) le_rfl
  let C_ker : ℝ := greensKernelConst r κ₁ κ₂
  have hC_ker : 0 ≤ C_ker := greensKernelConst_nonneg r κ₁ κ₂
  let Λ : ℝ := Lagrange.lebesgueConstant 0 1 (refNode r)
  have hΛ : 0 ≤ Λ := Lagrange.lebesgueConstant_nonneg 0 1 (refNode r)
  rcases eq_or_ne r 0 with rfl | hr0
  · obtain ⟨C₃_r0, hC₃_r0_pos, h3⟩ := norm_fredholmLInfOp_sub_interpProj_sq_r0_le_three hκ
    obtain ⟨C₄_0, hC₄_0_pos, hC₄_0⟩ := exists_interpProjLInf_error_const 0 1 le_rfl (by omega)
    let C_ker0 : ℝ := greensKernelConst 0 κ₁ κ₂
    have hC_ker0 : 0 ≤ C_ker0 := greensKernelConst_nonneg 0 κ₁ κ₂
    refine ⟨⟨2 * (2 * C₄_0 * C_ker0) * M_E * ‖K‖ ^ 1 + 1, by positivity, fun n hn ↦ ?_⟩,
      ⟨2 * C₃_r0 * M_E * ‖K‖ ^ 1 + 1, by positivity, fun n hn ↦ ?_⟩⟩
    · simp only [↓reduceIte]
      rw [(modifiedCollocation_r0_eq_K_sq hκ n hn).1]
      refine opNorm_complexify_mul_pow_comp_rieszRange_le (m := 1) (k := 3)
        hκ hμ₀ hC hM_E_pos hreg _ (by positivity) hn fun φ hcd ↦ ?_
      rw [mul_apply_eq_comp, mul_apply_eq_comp]
      let z : C(unitIcc, ℝ) :=
        fredholmLInfToCont hκ ((1 - interpProjUnitLInf n 0 hn) (unitContToLInf φ))
      change ‖((1 : UnitLInf →L[ℝ] UnitLInf) - interpProjUnitLInf n 0 hn)
        (unitContToLInf z)‖ ≤ _
      refine (norm_sub_interpProj_unitContToLInf_le (r := 0) hn le_rfl (by omega) hC₄_0_pos hC₄_0
        z (contDiffOn_one_fredholmLInfToCont hκ _)
        (fun s hs ↦ abs_iteratedDerivWithin_one_fredholmLInfToCont_sub_interpProj_r0_le
          hκ hn φ hcd hs)).trans_eq ?_
      rw [pow_one, show (3 : ℕ) = 2 + 1 by omega, pow_succ]; ring
    · simp only [↓reduceIte]
      rw [(modifiedCollocation_r0_eq_K_sq hκ n hn).2]
      refine opNorm_complexify_mul_pow_comp_rieszRange_le (m := 1) (k := 3)
        hκ hμ₀ hC hM_E_pos hreg _ hC₃_r0_pos.le hn fun φ hcd ↦ ?_
      rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, fredholmLInfOp_apply]
      exact h3 n hn φ hcd
  · let C_step2 : ℝ := 4 * C_ker * M_E * ‖K‖ ^ 1 + 1
    let C_step1 : ℝ := 2 * C₄ * M_E * ‖K‖ ^ 1 + 1
    refine ⟨⟨(1 + Λ) * C_step2 + 1, by positivity, fun n hn ↦ ?_⟩,
      ⟨C_prod * C_step1 + 1, by positivity, fun n hn ↦ ?_⟩⟩
    · simp only [hr0, ↓reduceIte]; have hh : 0 ≤ meshStep n := meshStep_nonneg n
      have hsub := collocation_complexify_one_sub n r hn
      have hQn : Q_n n = (interpProjUnitLInf n r hn).complexify := by
        simp only [Q_n, hn, ↓reduceDIte]
      have h1Qn_norm : ‖1 - Q_n n‖ ≤ 1 + Λ :=
        (norm_sub_le _ _).trans (add_le_add norm_id_le
          (by rw [hQn, ContinuousLinearMap.norm_complexify]; exact norm_interpProjLInf_le n r hn))
      have hK1QnK : ‖(K * (1 - Q_n n) * K).comp
            (LinearMap.range E₀.toLinearMap).subtypeL‖ ≤
          C_step2 * (meshStep n) ^ (2 * r + 2) := by
        have heq : K * (1 - Q_n n) * K =
            (fredholmLInfOp hκ *
              ((1 : UnitLInf →L[ℝ] UnitLInf) - interpProjUnitLInf n r hn)).complexify * K ^ 1 := by
          dsimp only [Q_n]; rw [hsub, complexify_mul_eq, pow_one]
        rw [heq]
        refine (opNorm_complexify_mul_pow_comp_rieszRange_le (m := 1) (k := 2 * r + 2)
          hκ hμ₀ hC hM_E_pos hreg _ (by positivity : 0 ≤ 2 * C_ker) hn fun φ hcd ↦ ?_).trans_eq
          (by dsimp only [C_step2]; ring)
        rw [mul_apply_eq_comp, sub_apply, one_apply_eq_self, map_sub]
        exact norm_fredholmLInfOp_sub_interpProj_le hκ hn φ hcd
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
      have happ : (((K - K_nM n) * K).comp
            (LinearMap.range E₀.toLinearMap).subtypeL) y =
          (1 - Q_n n) (((K * (1 - Q_n n) * K).comp
            (LinearMap.range E₀.toLinearMap).subtypeL) y) := by
        dsimp only [K_nM]; rw [sub_modifiedOp_eq]
        simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
          mul_apply_eq_comp, sub_apply, one_apply_eq_self]
      rw [happ]
      have hstep2 := (((K * (1 - Q_n n) * K).comp
        (LinearMap.range E₀.toLinearMap).subtypeL).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right hK1QnK (norm_nonneg y))
      have hnn : 0 ≤ (meshStep n) ^ (2 * r + 2) * ‖y‖ := by positivity
      calc ‖(1 - Q_n n) (((K * (1 - Q_n n) * K).comp
              (LinearMap.range E₀.toLinearMap).subtypeL) y)‖
          ≤ ‖1 - Q_n n‖ *
              ‖((K * (1 - Q_n n) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL) y‖ :=
            (1 - Q_n n).le_opNorm _
        _ ≤ (1 + Λ) * (C_step2 * (meshStep n) ^ (2 * r + 2) * ‖y‖) :=
            mul_le_mul h1Qn_norm hstep2 (norm_nonneg _) (by positivity)
        _ ≤ ((1 + Λ) * C_step2 + 1) * ((meshStep n) ^ (2 * r + 2) * ‖y‖) := by
            nlinarith [le_add_of_nonneg_right zero_le_one (a := (1 + Λ) * C_step2)]
        _ = ((1 + Λ) * C_step2 + 1) * (meshStep n) ^ (2 * r + 2) * ‖y‖ := by ring
    · simp only [hr0, ↓reduceIte]; have hh : 0 ≤ meshStep n := meshStep_nonneg n
      have hsub := collocation_complexify_one_sub n r hn
      have hK1QnK_norm : ‖K * (1 - Q_n n) * K‖ ≤ C_prod * (meshStep n) ^ 2 := by
        have heq : K * (1 - Q_n n) * K =
            (fredholmLInfOp hκ * ((1 : UnitLInf →L[ℝ] UnitLInf) - interpProjUnitLInf n r hn) *
              fredholmLInfOp hκ).complexify := by
          dsimp only [Q_n]; rw [hsub, complexify_mul_eq, complexify_mul_eq]
        rw [heq, ContinuousLinearMap.norm_complexify]; exact hprod n hn
      have h1QnK : ‖((1 - Q_n n) * K).comp
            (LinearMap.range E₀.toLinearMap).subtypeL‖ ≤
          C_step1 * (meshStep n) ^ (2 * r + 1) := by
        have heq : (1 - Q_n n) * K =
            ((1 : UnitLInf →L[ℝ] UnitLInf) - interpProjUnitLInf n r hn).complexify * K ^ 1 := by
          dsimp only [Q_n]; rw [hsub, pow_one]
        rw [heq]
        exact opNorm_complexify_mul_pow_comp_rieszRange_le (m := 1) (k := 2 * r + 1)
          hκ hμ₀ hC hM_E_pos hreg _ hC₄_pos.le hn fun φ hcd ↦
            norm_sub_interpProj_unitContToLInf_le (r := r) (k := 2 * r + 1) hn (by omega)
              (by omega) hC₄_pos hC₄ φ
              (hcd.of_le (by exact_mod_cast (by omega : 2 * r + 1 ≤ 2 * r + 2)))
              (fun t ht ↦ abs_iteratedDerivWithin_le_normC2r2 hcd (by omega) ht)
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
      have happ : ((K * (K - K_nM n) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL) y =
          (K * (1 - Q_n n) * K)
            ((((1 - Q_n n) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL) y) := by
        dsimp only [K_nM]; rw [sub_modifiedOp_eq]
        simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
          mul_apply_eq_comp, sub_apply, one_apply_eq_self]
      rw [happ]
      have hstep1 := ((((1 - Q_n n) * K).comp
        (LinearMap.range E₀.toLinearMap).subtypeL).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right h1QnK (norm_nonneg y))
      have hpow : (meshStep n) ^ 2 * (meshStep n) ^ (2 * r + 1) = (meshStep n) ^ (2 * r + 3) := by
        rw [← pow_add, show 2 + (2 * r + 1) = 2 * r + 3 by omega]
      have hnn : 0 ≤ (meshStep n) ^ (2 * r + 3) * ‖y‖ := by positivity
      calc ‖(K * (1 - Q_n n) * K)
              ((((1 - Q_n n) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL) y)‖
          ≤ ‖K * (1 - Q_n n) * K‖ *
              ‖(((1 - Q_n n) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL) y‖ :=
            (K * (1 - Q_n n) * K).le_opNorm _
        _ ≤ (C_prod * (meshStep n) ^ 2) * (C_step1 * (meshStep n) ^ (2 * r + 1) * ‖y‖) :=
            mul_le_mul hK1QnK_norm hstep1 (norm_nonneg _) (by positivity)
        _ = (C_prod * C_step1) * ((meshStep n) ^ (2 * r + 3) * ‖y‖) := by
            calc _ = (C_prod * C_step1) *
                  ((meshStep n) ^ 2 * (meshStep n) ^ (2 * r + 1) * ‖y‖) := by ring
              _ = _ := by rw [hpow]
        _ ≤ (C_prod * C_step1 + 1) * ((meshStep n) ^ (2 * r + 3) * ‖y‖) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hnn
        _ = (C_prod * C_step1 + 1) * (meshStep n) ^ (2 * r + 3) * ‖y‖ := by ring

/-- **`Lemma \ref{lem4}` (Modified collocation product-norm bounds):** For Kulkarni's modified
collocation operator $\mathcal{K}_n^M = Q_n \mathcal{K} + \mathcal{K} Q_n - Q_n \mathcal{K} Q_n$,
$\|(\mathcal{K} - \mathcal{K}_n^M)\mathcal{K}|_{\mathcal{R}(E_0)}\| = O(h^{2r+2})$ (or $O(h^3)$
for $r = 0$) and $\|\mathcal{K}(\mathcal{K} - \mathcal{K}_n^M)\mathcal{K}|_{\mathcal{R}(E_0)}\|
= O(h^{2r+3})$ (or $O(h^4)$ for $r = 0$, under piecewise-$C^1$ regularity of
$\partial_{ss}\kappa_i$ as in Kulkarni--Nidhin Proposition 3.7). -/
theorem modifiedCollocation_opNorm_bounds {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂)
    (hκ3_lo : r = 0 → ContDiffOn ℝ 1 (partialDerivWithin2D 2 0 κ₁ omegaLower) omegaLower)
    (hκ3_hi : r = 0 → ContDiffOn ℝ 1 (partialDerivWithin2D 2 0 κ₂ omegaUpper) omegaUpper)
    {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : TauCeti.Contour.Cycle}
    (hC : ((fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C) :
    let K := (fredholmLInfOp hκ).complexify
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    let Q_n : ℕ → TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
      fun n ↦ if hn : 1 ≤ n then (interpProjUnitLInf n r hn).complexify else 0
    let K_nM := fun n ↦ modifiedOp (Q_n n) K
    (∃ C₁ > 0, ∀ (n : ℕ) (_ : 1 ≤ n),
      ‖((K - K_nM n) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL‖ ≤
        C₁ * (meshStep n) ^ (if r = 0 then 3 else 2 * r + 2)) ∧
    (∃ C₂ > 0, ∀ (n : ℕ) (_ : 1 ≤ n),
      ‖(K * (K - K_nM n) * K).comp (LinearMap.range E₀.toLinearMap).subtypeL‖ ≤
        C₂ * (meshStep n) ^ (if r = 0 then 4 else 2 * r + 3)) := by
  have huncond := modifiedCollocation_opNorm_bounds_unconditional hκ hμ₀ hC
  refine ⟨huncond.1, ?_⟩
  rcases eq_or_ne r 0 with rfl | hr0
  · obtain ⟨C₄_r0, hC₄_r0_pos, h4⟩ :=
      norm_fredholmLInfOp_sub_interpProj_sq_r0_le_four hκ (hκ3_lo rfl) (hκ3_hi rfl)
    obtain ⟨M_E, hM_E_pos, hreg⟩ := exists_normC2r2_bound_of_mem_range_rieszProjection hκ hμ₀ hC
    refine ⟨2 * C₄_r0 * M_E * ‖(fredholmLInfOp hκ).complexify‖ ^ 1 + 1, by positivity,
      fun n hn ↦ ?_⟩
    simp only [↓reduceIte]
    rw [(modifiedCollocation_r0_eq_K_sq hκ n hn).2]
    refine opNorm_complexify_mul_pow_comp_rieszRange_le (m := 1) (k := 4)
      hκ hμ₀ hC hM_E_pos hreg _ hC₄_r0_pos.le hn fun φ hcd ↦ ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, fredholmLInfOp_apply]
    exact h4 n hn φ hcd
  · obtain ⟨C₂_u, hC₂_u_pos, hlem2_u⟩ := huncond.2
    exact ⟨C₂_u, hC₂_u_pos, fun n hn ↦ by simpa only [hr0, ↓reduceIte] using hlem2_u n hn⟩

/-! ## 2. Simple Eigenvalue and Eigenvector Convergence Rates
(`Theorem \ref{tc1}`, `Theorem \ref{tc2}`) -/

private lemma tendsto_sub_interpProj_complexify_mul {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) :
    let K := (fredholmLInfOp hκ).complexify
    let Q_n : ℕ → TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
      fun n ↦ if hn : 1 ≤ n then (interpProjUnitLInf n r hn).complexify else 0
    Tendsto (fun n ↦ ‖(1 - Q_n n) * K‖) atTop (𝓝 0) := by
  intro K Q_n
  obtain ⟨C₄, hC₄_pos, hC₄⟩ := exists_interpProjLInf_error_const r 1 le_rfl (by omega)
  let C₁ : ℝ := greensKernelConst r κ₁ κ₂
  have hC₁ : 0 ≤ C₁ := greensKernelConst_nonneg r κ₁ κ₂
  have hbd10 := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 1) (k := 0) (by omega)
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    (by simpa only [mul_zero] using
      tendsto_one_div_atTop_nhds_zero_nat.const_mul (3 * C₄ * C₁))
  have hsub := collocation_complexify_one_sub n r hn
  have heq : (1 - Q_n n) * K =
      (((1 : UnitLInf →L[ℝ] UnitLInf) - interpProjUnitLInf n r hn) *
        fredholmLInfOp hκ).complexify := by
    dsimp only [Q_n]; rw [hsub, complexify_mul_eq]
  rw [heq, ContinuousLinearMap.norm_complexify]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  let y : C(unitIcc, ℝ) := fredholmLInfToCont hκ u
  have hy_bd : ∀ s ∈ unitIcc,
      |iteratedDerivWithin 1 (fun w ↦ y (Set.projIcc 0 1 zero_le_one w)) unitIcc s| ≤
        3 * C₁ * ‖u‖ := fun s hs ↦ by
    rw [iteratedDerivWithin_one_fredholmLInfToCont hκ u hs, kernelDerivTerm0_def]
    have h1 := norm_integral_mul_unitLInf_colloc_le hs.1 le_rfl hs.2 hC₁ u fun t ht ↦
      hbd10.1 (s, t) ⟨ht.1.le, ht.2, hs.2⟩
    have h2 := norm_integral_mul_unitLInf_colloc_le hs.2 hs.1 le_rfl hC₁ u fun t ht ↦
      hbd10.2 (s, t) ⟨hs.1, ht.1.le, ht.2⟩
    rw [sub_zero] at h1
    exact (abs_add_le _ _).trans (by nlinarith [mul_nonneg hC₁ (norm_nonneg u)])
  have hq := norm_sub_interpProj_unitContToLInf_le (r := r) hn le_rfl (by omega) hC₄_pos hC₄ y
    (contDiffOn_one_fredholmLInfToCont hκ u) hy_bd
  rw [mul_apply_eq_comp, fredholmLInfOp_apply]
  refine hq.trans ?_
  rw [pow_one, meshStep_def]
  exact le_of_eq (by ring)

private lemma eigenMean_eq_of_finrank_eq_one_colloc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {W : Set ℂ} {C : TauCeti.Contour.Cycle}
    (hCA : (A.toLinearMap.toPMap ⊤).IsSpectralCycle W C)
    (hm : Module.finrank ℂ
      (LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) = 1)
    {μ : ℂ} (hμA : μ ∈ spectrum ℂ A) (hμw : TauCeti.Contour.Cycle.windingNumber μ C = 1) :
    eigenMean hCA = μ := by
  let M := LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap
  have : FiniteDimensional ℂ M := Module.finite_of_finrank_pos (hm ▸ zero_lt_one)
  let B : M →L[ℂ] M := LinearPMap.spectralPartOnRange hCA
  have hcard : B.toLinearMap.charpoly.roots.card = 1 := by
    rw [← (IsAlgClosed.splits B.toLinearMap.charpoly).natDegree_eq_card_roots,
      LinearMap.charpoly_natDegree, hm]
  obtain ⟨lam, hlam⟩ := Multiset.card_eq_one.mp hcard
  have hμW : μ ∈ W := by_contra fun hnot ↦ one_ne_zero (hμw.symm.trans
    (hCA.windingNumber_eq_zero μ (by rw [spectrum_toPMap_top]; exact ⟨hμA, hnot⟩)))
  have hμ_root : μ ∈ B.toLinearMap.charpoly.roots := by
    rw [Polynomial.mem_roots B.toLinearMap.charpoly_monic.ne_zero,
      ← Module.End.mem_spectrum_iff_isRoot_charpoly, ← spectrum_eq,
      LinearPMap.spectrum_spectralPartOnRange hCA]; exact hμW
  have hμ_eq : μ = lam := by rwa [hlam, Multiset.mem_singleton] at hμ_root
  rw [eigenMean_eq_sum_roots_charpoly hCA, hlam, Multiset.sum_singleton, hm, hμ_eq]
  simp only [Nat.cast_one, div_one]

private lemma simple_eigenvalue_rates_of_gap_bounds_colloc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {K : E →L[ℂ] E} {T_n : ℕ → E →L[ℂ] E} {μ₀ : ℂ} {C : TauCeti.Contour.Cycle}
    (hC : (K.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    (h0tr : (0 : ℂ) ∉ TauCeti.Contour.Cycle.trace C)
    (h0w : TauCeti.Contour.Cycle.windingNumber 0 C = 0)
    (hsimple : Module.finrank ℂ (LinearMap.range
      ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) = 1)
    (hK_comp : IsCompactOperator K)
    (hC0 : ∃ C₀, ∀ n, ‖T_n n‖ ≤ C₀)
    (hTn_comp : ∀ n, IsCompactOperator (T_n n))
    (hmov : Tendsto (fun n ↦ ‖(T_n n - K) * T_n n‖) atTop (𝓝 0))
    (hfix : Tendsto (fun n ↦ ‖(T_n n - K) * K‖) atTop (𝓝 0))
    {p_ev p_it : ℕ}
    {C₁ C₂ : ℝ} (hC₁_pos : 0 < C₁) (hC₂_pos : 0 < C₂)
    (hlem1 : ∀ (n : ℕ) (_ : 1 ≤ n),
      ‖((K - T_n n) * K).comp
        (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖ ≤
        C₁ * (meshStep n) ^ p_ev)
    (hlem2 : ∀ (n : ℕ) (_ : 1 ≤ n),
      ‖(K * (K - T_n n) * K).comp
        (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖ ≤
        C₂ * (meshStep n) ^ p_it)
    (hgap : ∃ C_18 > 0, ∀ᶠ n in atTop,
      (∀ φ_n ∈ LinearMap.range (((T_n n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap,
        ‖φ_n - ((K.toLinearMap.toPMap ⊤).rieszProjection C) φ_n‖ ≤
          ‖(1 : E →L[ℂ] E) - (K.toLinearMap.toPMap ⊤).rieszProjection C‖ *
            subspaceGap
              (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)
              (LinearMap.range (((T_n n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) *
            ‖φ_n‖) ∧
      subspaceGap
        (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)
        (LinearMap.range (((T_n n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) ≤
        C_18 * ‖((K - T_n n) * K).comp
          (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖)
    (hit : ∃ C_19 > 0, ∀ᶠ n in atTop,
      (∀ φ_n ∈ LinearMap.range (((T_n n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap,
        ‖K φ_n - ((K.toLinearMap.toPMap ⊤).rieszProjection C) (K φ_n)‖ ≤
          ‖(1 : E →L[ℂ] E) - (K.toLinearMap.toPMap ⊤).rieszProjection C‖ *
            directedGap
              (Submodule.map K.toLinearMap
                (LinearMap.range (((T_n n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap))
              (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) *
            ‖K φ_n‖) ∧
      directedGap
        (Submodule.map K.toLinearMap
          (LinearMap.range (((T_n n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap))
        (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) ≤
        C_19 * ‖(K * (K - T_n n) * K).comp
          (LinearMap.range ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖)
    (heig : ∃ C_20 > 0, ∀ᶠ n in atTop,
      ∀ {W_n : Set ℂ} (hn_cyc : ((T_n n).toLinearMap.toPMap ⊤).IsSpectralCycle W_n C),
        ‖μ₀ - eigenMean hn_cyc‖ ≤
          C_20 * ‖(K * (K - T_n n) * K).comp
            (LinearMap.range
              ((K.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖) :
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    let E_n : ℕ → E →L[ℂ] E := fun n ↦ ((T_n n).toLinearMap.toPMap ⊤).rieszProjection C
    ∃ (C_ev C_it C_eig : ℝ), 0 < C_ev ∧ 0 < C_it ∧ 0 < C_eig ∧
      ∀ᶠ n in atTop,
        (∃! lam_n : ℂ, lam_n ∈ spectrum ℂ (T_n n) ∧
          lam_n ∉ TauCeti.Contour.Cycle.trace C ∧
          TauCeti.Contour.Cycle.windingNumber lam_n C = 1 ∧
          ‖μ₀ - lam_n‖ ≤ C_eig * (meshStep n) ^ p_it) ∧
        (∀ φ_n ∈ LinearMap.range (E_n n).toLinearMap,
          ‖φ_n - E₀ φ_n‖ ≤ C_ev * ‖φ_n‖ * (meshStep n) ^ p_ev) ∧
        (∀ φ_n ∈ LinearMap.range (E_n n).toLinearMap,
          ‖K φ_n - E₀ (K φ_n)‖ ≤ C_it * ‖K φ_n‖ * (meshStep n) ^ p_it) := by
  intro E₀ E_n
  obtain ⟨C_18, hC18_pos, hgap_ev⟩ := hgap
  obtain ⟨C_19, hC19_pos, hit_ev⟩ := hit
  obtain ⟨C_20, hC20_pos, heig_ev⟩ := heig
  let C_ev : ℝ := (‖(1 : E →L[ℂ] E) - E₀‖ + 1) * C_18 * C₁
  let C_it : ℝ := (‖(1 : E →L[ℂ] E) - E₀‖ + 1) * C_19 * C₂
  let C_eig : ℝ := C_20 * C₂
  refine ⟨C_ev, C_it, C_eig, by positivity, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    eventually_isSpectralCycle_of_prod_tendsto hC0 hmov hfix hC h0tr h0w,
    eventually_finrank_range_rieszProjection_eq_of_prod_tendsto hK_comp hC0
      hTn_comp hmov hfix hC h0tr h0w,
    hgap_ev, hit_ev, heig_ev] with n hn hn_cyc hn_rank ⟨hgap_pt, hgap_bd⟩ ⟨hit_pt, hit_bd⟩ heig_bd
  obtain ⟨lam₀, ⟨hlam₀_spec, hlam₀_tr, hlam₀_w, hlam₀_mean⟩, hlam₀_uniq⟩ :=
    existsUnique_eigenvalue_of_finrank_eq_one hn_cyc (hn_rank.trans hsimple)
  have hlam₀_err : ‖μ₀ - lam₀‖ ≤ C_eig * (meshStep n) ^ p_it := by
    rw [← hlam₀_mean]
    exact (heig_bd hn_cyc).trans ((mul_le_mul_of_nonneg_left (hlem2 n hn) hC20_pos.le).trans_eq
      (by dsimp only [C_eig]; ring))
  refine ⟨⟨lam₀, ⟨hlam₀_spec, hlam₀_tr, hlam₀_w, hlam₀_err⟩,
      fun μ ⟨hμ_spec, hμ_tr, hμ_w, _⟩ ↦ hlam₀_uniq μ ⟨hμ_spec, hμ_tr, hμ_w,
        eigenMean_eq_of_finrank_eq_one_colloc hn_cyc (hn_rank.trans hsimple) hμ_spec hμ_w⟩⟩,
    fun φ_n hφ_n ↦ ?_, fun φ_n hφ_n ↦ ?_⟩
  · have h2 :
        subspaceGap (LinearMap.range E₀.toLinearMap) (LinearMap.range (E_n n).toLinearMap) ≤
          C_18 * C₁ * (meshStep n) ^ p_ev :=
      hgap_bd.trans ((mul_le_mul_of_nonneg_left (hlem1 n hn) hC18_pos.le).trans_eq (by ring))
    have h3 : ‖(1 : E →L[ℂ] E) - E₀‖ *
        subspaceGap (LinearMap.range E₀.toLinearMap) (LinearMap.range (E_n n).toLinearMap) ≤
        C_ev * (meshStep n) ^ p_ev :=
      (mul_le_mul (le_add_of_nonneg_right zero_le_one) h2 (subspaceGap_nonneg _ _)
        (by positivity)).trans_eq (by dsimp only [C_ev]; ring)
    exact (hgap_pt φ_n hφ_n).trans
      ((mul_le_mul_of_nonneg_right h3 (norm_nonneg φ_n)).trans_eq (by ring))
  · have h2 :
        directedGap (Submodule.map K.toLinearMap (LinearMap.range (E_n n).toLinearMap))
          (LinearMap.range E₀.toLinearMap) ≤ C_19 * C₂ * (meshStep n) ^ p_it :=
      hit_bd.trans ((mul_le_mul_of_nonneg_left (hlem2 n hn) hC19_pos.le).trans_eq (by ring))
    have h3 : ‖(1 : E →L[ℂ] E) - E₀‖ *
        directedGap (Submodule.map K.toLinearMap (LinearMap.range (E_n n).toLinearMap))
          (LinearMap.range E₀.toLinearMap) ≤ C_it * (meshStep n) ^ p_it :=
      (mul_le_mul (le_add_of_nonneg_right zero_le_one) h2 (directedGap_nonneg _ _)
        (by positivity)).trans_eq (by dsimp only [C_it]; ring)
    exact (hit_pt φ_n hφ_n).trans
      ((mul_le_mul_of_nonneg_right h3 (norm_nonneg (K φ_n))).trans_eq (by ring))

private lemma collocationProj_common_hypotheses {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) :
    let K := (fredholmLInfOp hκ).complexify
    let Q_n : ℕ → TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
      fun n ↦ if hn : 1 ≤ n then (interpProjUnitLInf n r hn).complexify else 0
    let K_nM : ℕ → TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
      fun n ↦ modifiedOp (Q_n n) K
    let C_P : ℝ := Lagrange.lebesgueConstant 0 1 (refNode r)
    (∀ n, ‖Q_n n‖ ≤ C_P) ∧
    (∀ n, IsIdempotentElem (Q_n n)) ∧
    Tendsto (fun n ↦ ‖(1 - Q_n n) * K‖) atTop (𝓝 0) ∧
    (∃ C₀, ∀ n, ‖K_nM n‖ ≤ C₀) ∧
    (∀ n, IsCompactOperator (K_nM n)) ∧
    Tendsto (fun n ↦ ‖(K_nM n - K) * K_nM n‖) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ‖(K_nM n - K) * K‖) atTop (𝓝 0) := by
  intro K Q_n K_nM C_P
  have hK_comp : IsCompactOperator K := (isCompactOperator_fredholmLInfOp hκ).complexify
  have hP0 : 0 ≤ C_P := Lagrange.lebesgueConstant_nonneg 0 1 (refNode r)
  have hQn_le : ∀ n, ‖Q_n n‖ ≤ C_P := fun n ↦ by
    dsimp only [Q_n]; split_ifs with hn
    · rw [ContinuousLinearMap.norm_complexify]; exact norm_interpProjLInf_le n r hn
    · rw [norm_zero]; exact hP0
  have hP_idem : ∀ n, IsIdempotentElem (Q_n n) := fun n ↦ by
    by_cases hn : 1 ≤ n
    · simp only [Q_n, hn, ↓reduceDIte, IsIdempotentElem, complexify_mul_eq]
      congr 1; exact interpProjLInf_idem n r hn
    · simp only [Q_n, hn, ↓reduceDIte, IsIdempotentElem, zero_mul]
  have h_approx : Tendsto (fun n ↦ ‖(1 - Q_n n) * K‖) atTop (𝓝 0) :=
    tendsto_sub_interpProj_complexify_mul hκ
  have h1P : ∀ n, ‖(1 : TauCeti.Complexification UnitLInf →L[ℂ] _) - Q_n n‖ ≤ 1 + C_P := fun n ↦
    (norm_sub_le _ _).trans (add_le_add norm_id_le (hQn_le n))
  let C₀ : ℝ := (2 * C_P + C_P ^ 2) * ‖K‖
  have hC0 : ∀ n, ‖K_nM n‖ ≤ C₀ := fun n ↦ by
    have hP := hQn_le n
    have h1 := (norm_mul_le (Q_n n) K).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg K))
    have h2 := (norm_mul_le K (Q_n n)).trans (mul_le_mul_of_nonneg_left hP (norm_nonneg K))
    have h3 := (norm_mul_le (Q_n n * K) (Q_n n)).trans
      (mul_le_mul h1 hP (norm_nonneg _) (mul_nonneg hP0 (norm_nonneg K)))
    dsimp only [K_nM]; rw [modifiedOp_def]
    exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add h1 h2)) h3)).trans_eq (by dsimp only [C₀]; ring)
  refine ⟨hQn_le, hP_idem, h_approx, ⟨C₀, hC0⟩, ?_, ?_, ?_⟩
  · intro n; dsimp only [K_nM]; rw [modifiedOp_def]
    exact ((hK_comp.mul_left _).add (hK_comp.mul_right _)).sub ((hK_comp.mul_left _).mul_right _)
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using h_approx.mul_const ((1 + C_P) * C₀))
    rw [← norm_neg ((K_nM n - K) * K_nM n), ← neg_mul, neg_sub]
    dsimp only [K_nM]; rw [sub_modifiedOp_eq, mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul (h1P n) (hC0 n) (norm_nonneg _) (by positivity)))
      (norm_nonneg _))
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using h_approx.mul h_approx)
    rw [← norm_neg ((K_nM n - K) * K), ← neg_mul, neg_sub]
    dsimp only [K_nM]; rw [sub_modifiedOp_eq, mul_assoc]
    exact norm_mul_le _ _

/-- **`Theorem \ref{tc1}` (Collocation and iterated collocation simple eigenvalue rates):**
For a simple nonzero eigenvalue $\mu_0$ of $\mathcal{K}_{\mathbb{C}}$ isolated by a spectral
cycle $C$ excluding $0$, for all sufficiently large $n$:
1. $Q_n \mathcal{K}$ has a unique simple eigenvalue $\lambda_n^C$ inside $C$ with
   $|\mu_0 - \lambda_n^C| = O(h^{2r+2})$;
2. Collocation eigenvectors $\varphi_n \in \mathcal{R}(E_n)$ satisfy
   $\|\varphi_n - E_0 \varphi_n\| \le C_{\mathrm{ev}} \|\varphi_n\| h^{2r+1}$;
3. Iterated collocation vectors $\mathcal{K}\varphi_n$ satisfy
   $\|\mathcal{K}\varphi_n - E_0(\mathcal{K}\varphi_n)\| \le C_{\mathrm{it}}
   \|\mathcal{K}\varphi_n\| h^{2r+2}$. -/
theorem collocation_simple_eigenvalue_rates {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : TauCeti.Contour.Cycle}
    (hC : ((fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    (h0tr : (0 : ℂ) ∉ TauCeti.Contour.Cycle.trace C)
    (h0w : TauCeti.Contour.Cycle.windingNumber 0 C = 0)
    (hsimple : Module.finrank ℂ (LinearMap.range
      (((fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) = 1) :
    let K := (fredholmLInfOp hκ).complexify
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    let Q_n : ℕ → TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
      fun n ↦ if hn : 1 ≤ n then (interpProjUnitLInf n r hn).complexify else 0
    let E_n : ℕ → TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
      fun n ↦ ((Q_n n * K).toLinearMap.toPMap ⊤).rieszProjection C
    ∃ (C_ev C_it C_eig : ℝ), 0 < C_ev ∧ 0 < C_it ∧ 0 < C_eig ∧
      ∀ᶠ n in atTop,
        (∃! lam_n : ℂ, lam_n ∈ spectrum ℂ (Q_n n * K) ∧
          lam_n ∉ TauCeti.Contour.Cycle.trace C ∧
          TauCeti.Contour.Cycle.windingNumber lam_n C = 1 ∧
          ‖μ₀ - lam_n‖ ≤ C_eig * (meshStep n) ^ (2 * r + 2)) ∧
        (∀ φ_n ∈ LinearMap.range (E_n n).toLinearMap,
          ‖φ_n - E₀ φ_n‖ ≤ C_ev * ‖φ_n‖ * (meshStep n) ^ (2 * r + 1)) ∧
        (∀ φ_n ∈ LinearMap.range (E_n n).toLinearMap,
          ‖K φ_n - E₀ (K φ_n)‖ ≤ C_it * ‖K φ_n‖ * (meshStep n) ^ (2 * r + 2)) := by
  intro K E₀ Q_n E_n
  have hK_comp : IsCompactOperator K := (isCompactOperator_fredholmLInfOp hκ).complexify
  obtain ⟨hQn_le, -, h_approx, -, -, -, -⟩ := collocationProj_common_hypotheses hκ
  let C_P : ℝ := Lagrange.lebesgueConstant 0 1 (refNode r)
  have hP_bdd : ∃ C_P', ∀ n, ‖Q_n n‖ ≤ C_P' := ⟨C_P, hQn_le⟩
  have hC0 : ∃ C₀, ∀ n, ‖Q_n n * K‖ ≤ C₀ := ⟨C_P * ‖K‖, fun n ↦
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hQn_le n) (norm_nonneg K))⟩
  have hmov : Tendsto (fun n ↦ ‖(Q_n n * K - K) * (Q_n n * K)‖) atTop (𝓝 0) := by
    obtain ⟨C₀, hC₀⟩ := hC0
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using h_approx.mul_const C₀)
    rw [show (Q_n n * K - K) * (Q_n n * K) = -(((1 - Q_n n) * K) * (Q_n n * K)) by noncomm_ring,
      norm_neg]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hC₀ n) (norm_nonneg _))
  have hfix : Tendsto (fun n ↦ ‖(Q_n n * K - K) * K‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using h_approx.mul_const ‖K‖)
    rw [show (Q_n n * K - K) * K = -(((1 - Q_n n) * K) * K) by noncomm_ring, norm_neg]
    exact norm_mul_le _ _
  obtain ⟨⟨C₁, hC₁_pos, hlem1⟩, ⟨C₂, hC₂_pos, hlem2⟩⟩ := collocation_opNorm_bounds hκ hμ₀ hC
  exact simple_eigenvalue_rates_of_gap_bounds_colloc hC h0tr h0w hsimple hK_comp hC0
    (fun n ↦ hK_comp.mul_left (Q_n n)) hmov hfix hC₁_pos hC₂_pos hlem1 hlem2
    (proj_eigenvector_sub_rieszProjection_le hK_comp hP_bdd h_approx hμ₀ hC h0tr h0w)
    (iterated_proj_eigenvector_sub_rieszProjection_le hK_comp hP_bdd h_approx hμ₀ hC h0tr h0w)
    (proj_eigenMean_sub_le hK_comp hP_bdd h_approx hμ₀ hC h0tr h0w)

/-- **`Theorem \ref{tc2}` (Modified and iterated modified collocation simple eigenvalue rates):**
For a simple nonzero eigenvalue $\mu_0$ of $\mathcal{K}_{\mathbb{C}}$ isolated by a spectral
cycle $C$ excluding $0$, for all sufficiently large $n$:
1. $\mathcal{K}_n^M$ has a unique simple eigenvalue $\lambda_n^M$ inside $C$ with
   $|\mu_0 - \lambda_n^M| = O(h^{2r+3})$ (or $O(h^4)$ for $r = 0$);
2. Modified collocation eigenvectors $\varphi_n^M \in \mathcal{R}(E_n^M)$ satisfy
   $\|\varphi_n^M - E_0 \varphi_n^M\| \le C_{\mathrm{ev}} \|\varphi_n^M\| h^{2r+2}$ (or $O(h^3)$
   for $r = 0$);
3. Iterated modified collocation vectors $\mathcal{K}\varphi_n^M$ satisfy
   $\|\mathcal{K}\varphi_n^M - E_0(\mathcal{K}\varphi_n^M)\| \le C_{\mathrm{it}}
   \|\mathcal{K}\varphi_n^M\| h^{2r+3}$ (or $O(h^4)$ for $r = 0$). -/
theorem modifiedCollocation_simple_eigenvalue_rates {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂)
    (hκ3_lo : r = 0 → ContDiffOn ℝ 1 (partialDerivWithin2D 2 0 κ₁ omegaLower) omegaLower)
    (hκ3_hi : r = 0 → ContDiffOn ℝ 1 (partialDerivWithin2D 2 0 κ₂ omegaUpper) omegaUpper)
    {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : TauCeti.Contour.Cycle}
    (hC : ((fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C)
    (h0tr : (0 : ℂ) ∉ TauCeti.Contour.Cycle.trace C)
    (h0w : TauCeti.Contour.Cycle.windingNumber 0 C = 0)
    (hsimple : Module.finrank ℂ (LinearMap.range
      (((fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) = 1) :
    let K := (fredholmLInfOp hκ).complexify
    let E₀ := (K.toLinearMap.toPMap ⊤).rieszProjection C
    let Q_n : ℕ → TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf :=
      fun n ↦ if hn : 1 ≤ n then (interpProjUnitLInf n r hn).complexify else 0
    let K_nM := fun n ↦ modifiedOp (Q_n n) K
    let E_nM := fun n ↦ ((K_nM n).toLinearMap.toPMap ⊤).rieszProjection C
    ∃ (C_ev C_it C_eig : ℝ), 0 < C_ev ∧ 0 < C_it ∧ 0 < C_eig ∧
      ∀ᶠ n in atTop,
        (∃! lam_n : ℂ, lam_n ∈ spectrum ℂ (K_nM n) ∧
          lam_n ∉ TauCeti.Contour.Cycle.trace C ∧
          TauCeti.Contour.Cycle.windingNumber lam_n C = 1 ∧
          ‖μ₀ - lam_n‖ ≤ C_eig * (meshStep n) ^ (if r = 0 then 4 else 2 * r + 3)) ∧
        (∀ φ_n ∈ LinearMap.range (E_nM n).toLinearMap,
          ‖φ_n - E₀ φ_n‖ ≤
            C_ev * ‖φ_n‖ * (meshStep n) ^ (if r = 0 then 3 else 2 * r + 2)) ∧
        (∀ φ_n ∈ LinearMap.range (E_nM n).toLinearMap,
          ‖K φ_n - E₀ (K φ_n)‖ ≤
            C_it * ‖K φ_n‖ * (meshStep n) ^ (if r = 0 then 4 else 2 * r + 3)) := by
  have hK_comp : IsCompactOperator (fredholmLInfOp hκ).complexify :=
    (isCompactOperator_fredholmLInfOp hκ).complexify
  obtain ⟨hQn_le, hP_idem, h_approx, hC0, hKnM_comp, hmov, hfix⟩ :=
    collocationProj_common_hypotheses hκ
  have hP_bdd : ∃ C_P', ∀ n,
      ‖if hn : 1 ≤ n then (interpProjUnitLInf n r hn).complexify else 0‖ ≤ C_P' :=
    ⟨Lagrange.lebesgueConstant 0 1 (refNode r), hQn_le⟩
  obtain ⟨⟨C₁, hC₁_pos, hlem1⟩, ⟨C₂, hC₂_pos, hlem2⟩⟩ :=
    modifiedCollocation_opNorm_bounds hκ hκ3_lo hκ3_hi hμ₀ hC
  exact simple_eigenvalue_rates_of_gap_bounds_colloc hC h0tr h0w hsimple hK_comp hC0
    hKnM_comp hmov hfix hC₁_pos hC₂_pos hlem1 hlem2
    (modifiedProj_eigenvector_sub_rieszProjection_le hK_comp hP_bdd h_approx hμ₀ hC h0tr h0w)
    (iterated_modifiedProj_eigenvector_sub_rieszProjection_le
      hK_comp hP_idem hP_bdd h_approx hμ₀ hC h0tr h0w)
    (modifiedProj_eigenMean_sub_le hK_comp hP_idem hP_bdd h_approx hμ₀ hC h0tr h0w)

end Papers.arxiv_2602_16191

end
