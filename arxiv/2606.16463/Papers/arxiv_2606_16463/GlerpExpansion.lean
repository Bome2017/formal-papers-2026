module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "Geodesic Interpolation on
   the Grassmann Manifold: GLERP and Recursive GIDER Interpolants", arXiv:2606.16463,
   https://arxiv.org/abs/2606.16463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16463.NormalCharts

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Hadamard Logarithm Factorization and Local Coordinate Expansion of `GLERP`

This module formalizes the smooth Hadamard factorization `logHadamardFactor` of the local chart
logarithm and the second-order local coordinate expansion of `GLERP` (Section 5, proof of Lemma
5.2 `\label{lemma:local_stability}` and Remark 5.5 `\label{rem:normal_coordinate_interpretation}`)
of Shingyu Leung, *"Geodesic Interpolation on the Grassmann Manifold: GLERP and Recursive GIDER
Interpolants"* (`arXiv:2606.16463v1`).

## Main declarations

* `Papers.«arxiv-2606.16463».logHadamardFactor`,
  `Papers.«arxiv-2606.16463».contDiffOn_logHadamardFactor`,
  `Papers.«arxiv-2606.16463».logHadamardFactor_apply_sub`: $C^\infty$ integral factor satisfying
  $\mathrm{logHadamardFactor}(x, y)(y - x) = \mathrm{logChart}(x, y)$.
* `Papers.«arxiv-2606.16463».glerp_coord_chart_bridge`: smooth local chart logarithm and
  exponential coordinates $(L_\phi, H_\phi)$ compatible with `glerp`.
* `Papers.«arxiv-2606.16463».glerp_coord_expansion`,
  `Papers.«arxiv-2606.16463».glerp_chart_expansion`: local coordinate expansion
  $G(x, y; \lambda) = (1 - \lambda) x + \lambda y + \mathcal{R}(x, y; \lambda)$ with
  $\|\partial_\lambda^q \mathcal{R}(x, y; \lambda)\| \le C_q \|x - y\|^2$ for all $q \in
  \mathbb{N}$ uniformly on compact balls and bounded parameter intervals.
* `Papers.«arxiv-2606.16463».glerp_normal_coord_expansion`: normal-coordinate expansion
  (Remark 5.5) $\mathrm{Log}_q(\mathrm{GLERP}(\mathrm{Exp}_q u, \mathrm{Exp}_q v; \lambda)) =
  (1 - \lambda) u + \lambda v + \mathcal{R}(u, v; \lambda)$ with
  $\|\mathcal{R}(u, v; \lambda)\| \le C (\|u\| + \|v\|)^2$.

## Source correspondence

* `leu26_NoFormat.tex` (`arXiv:2606.16463v1`):
  - Section 5 (`\label{sec:accuracy}`): local expansion of $G(x, y; \lambda)$ in the proof of
    Lemma 5.2 (`\label{lemma:local_stability}`) and Remark 5.5
    (`\label{rem:normal_coordinate_interpretation}`).
-/

public section

open Bundle Matrix MeasureTheory Set TauCeti TauCeti.finiteGrassmannian TauCeti.Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2606_16463

/-! ### 1. Hadamard Integral Factor for Chart Logarithms -/

/-- Hadamard integral factor for a chart logarithm `logChart : E × E → E` vanishing on the
diagonal: $\mathrm{logHadamardFactor}(x, y) = \int_0^1 D_2 \mathrm{logChart}(x, (1 - \theta) x +
\theta y)\,d\theta \in \mathcal{L}(E, E)$. -/
def logHadamardFactor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (logChart : E × E → E) (x y : E) : E →L[ℝ] E :=
  ∫ θ in (0 : ℝ)..1,
    (fderiv ℝ logChart (x, (1 - θ) • x + θ • y)).comp (ContinuousLinearMap.inr ℝ E E)

/-- Smoothness ($C^\infty$) of `logHadamardFactor` on `U ×ˢ U` when `U` is open and convex and
`logChart` is $C^\infty$ on `U ×ˢ U`. -/
theorem contDiffOn_logHadamardFactor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {logChart : E × E → E} {U : Set E} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) (hlog : ContDiffOn ℝ ∞ logChart (U ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun p : E × E ↦ logHadamardFactor logChart p.1 p.2) (U ×ˢ U) := by
  have hU_uniq : UniqueDiffOn ℝ U := hU_open.uniqueDiffOn
  have hUU_open : IsOpen (U ×ˢ U) := hU_open.prod hU_open
  let compR : (E × E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (E × E) E).flip (ContinuousLinearMap.inr ℝ E E)
  have hfderiv : ContDiffOn ℝ ∞ (fun q : E × E ↦ compR (fderiv ℝ logChart q)) (U ×ˢ U) :=
    compR.contDiff.comp_contDiffOn (hlog.fderiv_of_isOpen hUU_open (by simp))
  let F : (E × E) × ℝ → E →L[ℝ] E := fun z ↦
    compR (fderiv ℝ logChart (z.1.1, (1 - z.2) • z.1.1 + z.2 • z.1.2))
  have hF : ContDiffOn ℝ ∞ F ((U ×ˢ U) ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hmap : ContDiff ℝ ∞ (fun z : (E × E) × ℝ ↦
        (z.1.1, (1 - z.2) • z.1.1 + z.2 • z.1.2)) :=
      (contDiff_fst.comp contDiff_fst).prodMk
        (((contDiff_const.sub contDiff_snd).smul (contDiff_fst.comp contDiff_fst)).add
          (contDiff_snd.smul (contDiff_snd.comp contDiff_fst)))
    exact hfderiv.comp hmap.contDiffOn fun z hz ↦ ⟨hz.1.1,
      hU_conv hz.1.1 hz.1.2 (sub_nonneg.2 hz.2.2) hz.2.1 (by ring)⟩
  have h1_int : Integrable (fun _ : unitInterval ↦ (1 : ℝ)) volume :=
    (continuous_const : Continuous (fun _ : unitInterval ↦ (1 : ℝ)))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hres := (hU_conv.prod hU_conv).contDiffOn_integral_smul_of_contDiffOn
    (μ := (volume : Measure unitInterval)) (ι := Subtype.val) (F := F)
    h1_int continuous_subtype_val (hU_uniq.prod hU_uniq)
    ((hU_uniq.prod hU_uniq).prod (uniqueDiffOn_Icc zero_lt_one))
    hF fun z hz θ ↦ ⟨hz, θ.2⟩
  have hcompR_eq : ∀ T : E × E →L[ℝ] E,
      compR T = T.comp (ContinuousLinearMap.inr ℝ E E) := fun _ ↦ rfl
  refine hres.congr fun p _ ↦ ?_
  simp only [one_smul, F, logHadamardFactor, hcompR_eq]
  exact TauCeti.intervalIntegral_eq_integral_unitInterval
    (fun θ ↦ (fderiv ℝ logChart (p.1, (1 - θ) • p.1 + θ • p.2)).comp
      (ContinuousLinearMap.inr ℝ E E))

/-- Exact Hadamard factorization identity:
`logHadamardFactor logChart x y (y - x) = logChart (x, y)` whenever `x, y ∈ U` and
`logChart (x, x) = 0`. -/
theorem logHadamardFactor_apply_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {logChart : E × E → E} {U : Set E} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) (hlog : ContDiffOn ℝ ∞ logChart (U ×ˢ U))
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) (hdiag : logChart (x, x) = 0) :
    logHadamardFactor logChart x y (y - x) = logChart (x, y) := by
  let compR : (E × E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (E × E) E).flip (ContinuousLinearMap.inr ℝ E E)
  let g : ℝ → E →L[ℝ] E := fun θ ↦
    compR (fderiv ℝ logChart (x, (1 - θ) • x + θ • y))
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    have hUU_open : IsOpen (U ×ˢ U) := hU_open.prod hU_open
    have hfderiv : ContinuousOn (fun q : E × E ↦ compR (fderiv ℝ logChart q)) (U ×ˢ U) :=
      compR.continuous.comp_continuousOn
        (hlog.fderiv_of_isOpen hUU_open (m := ∞) (by simp)).continuousOn
    refine hfderiv.comp ?_ fun θ hθ ↦ ⟨hx, hU_conv hx hy (sub_nonneg.2 hθ.2) hθ.1 (by ring)⟩
    exact continuousOn_const.prodMk
      (((continuousOn_const.sub continuousOn_id).smul continuousOn_const).add
        (continuousOn_id.smul continuousOn_const))
  have hg_int : IntervalIntegrable g volume 0 1 := hg_cont.intervalIntegrable_of_Icc zero_le_one
  rw [logHadamardFactor]
  change (ContinuousLinearMap.apply ℝ E (y - x)) (∫ θ in (0 : ℝ)..1, g θ) = logChart (x, y)
  rw [← (ContinuousLinearMap.apply ℝ E (y - x)).intervalIntegral_comp_comm hg_int]
  let φ : ℝ → E := fun θ ↦ logChart (x, (1 - θ) • x + θ • y)
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := by
    refine hlog.continuousOn.comp ?_ fun θ hθ ↦ ⟨hx, hU_conv hx hy (sub_nonneg.2 hθ.2) hθ.1
      (by ring)⟩
    exact continuousOn_const.prodMk
      (((continuousOn_const.sub continuousOn_id).smul continuousOn_const).add
        (continuousOn_id.smul continuousOn_const))
  have hφ_deriv : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (g θ (y - x)) θ := fun θ hθ ↦ by
    have hmem : (1 - θ) • x + θ • y ∈ U :=
      hU_conv hx hy (sub_nonneg.2 hθ.2.le) hθ.1.le (by ring)
    have hfat : HasFDerivAt logChart (fderiv ℝ logChart (x, (1 - θ) • x + θ • y))
        (x, (1 - θ) • x + θ • y) :=
      ((hlog.contDiffAt ((hU_open.prod hU_open).mem_nhds ⟨hx, hmem⟩)).differentiableAt
        (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ (x, (1 - s) • x + s • y)) ((0 : E), y - x) θ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x) ((-1 : ℝ) • x) θ :=
        ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).smul_const x |>.congr_deriv
          (by simp)
      have h2 : HasDerivAt (fun s : ℝ ↦ s • y) ((1 : ℝ) • y) θ :=
        (hasDerivAt_id θ).smul_const y
      have hsum : HasDerivAt (fun s : ℝ ↦ (1 - s) • x + s • y) (y - x) θ :=
        (h1.add h2).congr_deriv (by simp only [neg_smul, one_smul]; abel)
      exact (hasDerivAt_const θ x).prodMk hsum
    exact hfat.comp_hasDerivAt θ hline
  have hg_int_app : IntervalIntegrable (fun θ ↦ g θ (y - x)) volume 0 1 :=
    ((ContinuousLinearMap.apply ℝ E (y - x)).continuous.comp_continuousOn
      hg_cont).intervalIntegrable_of_Icc zero_le_one
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hφ_cont
    hφ_deriv hg_int_app
  have hφ0 : φ 0 = 0 := by simp [φ, hdiag]
  have hφ1 : φ 1 = logChart (x, y) := by simp [φ]
  rw [hφ0, hφ1, sub_zero] at hint
  exact hint

/-! ### 2. Second-Order Coordinate Expansion of `GLERP` -/

private lemma iter_deriv_remainder_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B_open B_closed : Set E} {I_τ T_cc : Set ℝ}
    (hB_open : IsOpen B_open) (hI_open : IsOpen I_τ) (hB_conv : Convex ℝ B_closed)
    (hB_sub : B_closed ⊆ B_open) (hT_sub : T_cc ⊆ I_τ)
    (hB_comp : IsCompact B_closed) (hT_comp : IsCompact T_cc)
    (hB_ne : B_closed.Nonempty) (hT_ne : T_cc.Nonempty)
    {R : (E × E) × ℝ → E}
    (hR : ContDiffOn ℝ ∞ R ((B_open ×ˢ B_open) ×ˢ I_τ))
    (hR_diag : ∀ x ∈ B_open, ∀ τ ∈ I_τ, R ((x, x), τ) = 0)
    (hR_Dy : ∀ x ∈ B_open, ∀ τ ∈ I_τ, ∀ w : E, fderiv ℝ R ((x, x), τ) ((0, w), 0) = 0) :
    ∀ q : ℕ, ∃ C_q ≥ 0,
      ∀ x ∈ B_closed, ∀ y ∈ B_closed, ∀ τ ∈ T_cc,
        ‖iteratedDeriv q (fun t ↦ R ((x, y), t)) τ‖ ≤ C_q * ‖x - y‖ ^ 2 := by
  let W_open : Set ((E × E) × ℝ) := (B_open ×ˢ B_open) ×ˢ I_τ
  have hW_open : IsOpen W_open := (hB_open.prod hB_open).prod hI_open
  let R_seq : ℕ → ((E × E) × ℝ → E) := Nat.rec R (fun _ fn z ↦ fderiv ℝ fn z ((0, 0), 1))
  have hRseq : ∀ k : ℕ, ContDiffOn ℝ ∞ (R_seq k) W_open ∧
      (∀ z ∈ W_open, R_seq k z = iteratedDeriv k (fun t ↦ R (z.1, t)) z.2) ∧
      (∀ x ∈ B_open, ∀ τ ∈ I_τ, R_seq k ((x, x), τ) = 0) ∧
      (∀ x ∈ B_open, ∀ τ ∈ I_τ, ∀ w : E,
        fderiv ℝ (R_seq k) ((x, x), τ) ((0, w), 0) = 0) := fun k ↦ by
    induction k with
    | zero => exact ⟨hR, fun _ _ ↦ by simp [R_seq], hR_diag, hR_Dy⟩
    | succ k ih =>
        obtain ⟨hcd_k, hiter_k, hdiag_k, hDy_k⟩ := ih
        have hcd_s : ContDiffOn ℝ ∞ (R_seq (k + 1)) W_open :=
          (hcd_k.fderiv_of_isOpen hW_open (m := ∞) (by simp)).clm_apply contDiffOn_const
        have hiter_s : ∀ z ∈ W_open,
            R_seq (k + 1) z = iteratedDeriv (k + 1) (fun t ↦ R (z.1, t)) z.2 := fun z hz ↦ by
          rw [iteratedDeriv_succ]
          have hev : (fun t ↦ iteratedDeriv k (fun s ↦ R (z.1, s)) t) =ᶠ[𝓝 z.2]
              (fun t ↦ R_seq k (z.1, t)) := by
            have hopen_t : IsOpen {t : ℝ | (z.1, t) ∈ W_open} :=
              hW_open.preimage (continuous_const.prodMk continuous_id)
            filter_upwards [hopen_t.mem_nhds hz] with t ht
            exact (hiter_k (z.1, t) ht).symm
          rw [hev.deriv_eq]
          have hfd_k : HasFDerivAt (R_seq k) (fderiv ℝ (R_seq k) z) z :=
            ((hcd_k.contDiffAt (hW_open.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
          have hline : HasDerivAt (fun t : ℝ ↦ (z.1, t)) ((0, 0), 1) z.2 :=
            (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
          exact (hfd_k.comp_hasDerivAt z.2 hline).deriv.symm
        have hdiag_s : ∀ x ∈ B_open, ∀ τ ∈ I_τ, R_seq (k + 1) ((x, x), τ) = 0 := fun x hx τ hτ ↦ by
          have hfd_k : HasFDerivAt (R_seq k) (fderiv ℝ (R_seq k) ((x, x), τ)) ((x, x), τ) :=
            ((hcd_k.contDiffAt (hW_open.mem_nhds ⟨⟨hx, hx⟩, hτ⟩)).differentiableAt
              (by simp)).hasFDerivAt
          have hline : HasDerivAt (fun t : ℝ ↦ ((x, x), t)) ((0, 0), 1) τ :=
            (hasDerivAt_const τ (x, x)).prodMk (hasDerivAt_id τ)
          have hev0 : (fun t : ℝ ↦ R_seq k ((x, x), t)) =ᶠ[𝓝 τ] (fun _ ↦ (0 : E)) := by
            filter_upwards [hI_open.mem_nhds hτ] with t ht
            exact hdiag_k x hx t ht
          exact ((hfd_k.comp_hasDerivAt τ hline).congr_of_eventuallyEq hev0.symm).unique
            (hasDerivAt_const τ 0)
        have hDy_s : ∀ x ∈ B_open, ∀ τ ∈ I_τ, ∀ w : E,
            fderiv ℝ (R_seq (k + 1)) ((x, x), τ) ((0, w), 0) = 0 := fun x hx τ hτ w ↦ by
          let z₀ : (E × E) × ℝ := ((x, x), τ)
          have hz₀ : z₀ ∈ W_open := ⟨⟨hx, hx⟩, hτ⟩
          have hR_c2 : ContDiffAt ℝ 2 (R_seq k) z₀ :=
            (hcd_k.contDiffAt (hW_open.mem_nhds hz₀)).of_le (by simp)
          have hDf_at : HasFDerivAt (fderiv ℝ (R_seq k))
              (fderiv ℝ (fderiv ℝ (R_seq k)) z₀) z₀ :=
            ((hcd_k.fderiv_of_isOpen hW_open (m := ∞) (by simp)).contDiffAt
              (hW_open.mem_nhds hz₀)).differentiableAt (by simp) |>.hasFDerivAt
          let ev1 : ((E × E) × ℝ →L[ℝ] E) →L[ℝ] E :=
            ContinuousLinearMap.apply ℝ E ((0, 0), 1)
          have hclm₁ : HasFDerivAt (fun z ↦ fderiv ℝ (R_seq k) z ((0, 0), 1))
              (ev1.comp (fderiv ℝ (fderiv ℝ (R_seq k)) z₀)) z₀ :=
            ev1.hasFDerivAt.comp z₀ hDf_at
          have hsymm := (hR_c2.isSymmSndFDerivAt (by simp)).eq ((0, w), 0) ((0, 0), 1)
          let evW : ((E × E) × ℝ →L[ℝ] E) →L[ℝ] E :=
            ContinuousLinearMap.apply ℝ E ((0, w), 0)
          have hclm₂ : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (R_seq k) ((x, x), t) ((0, w), 0))
              (fderiv ℝ (fderiv ℝ (R_seq k)) z₀ ((0, 0), 1) ((0, w), 0)) τ := by
            have hline : HasDerivAt (fun t : ℝ ↦ ((x, x), t)) ((0, 0), 1) τ :=
              (hasDerivAt_const τ (x, x)).prodMk (hasDerivAt_id τ)
            exact (evW.hasFDerivAt.comp z₀ hDf_at).comp_hasDerivAt τ hline
          have hev0 : (fun t : ℝ ↦ fderiv ℝ (R_seq k) ((x, x), t) ((0, w), 0)) =ᶠ[𝓝 τ]
              (fun _ ↦ (0 : E)) := by
            filter_upwards [hI_open.mem_nhds hτ] with t ht
            exact hDy_k x hx t ht w
          have hderiv0 := (hclm₂.congr_of_eventuallyEq hev0.symm).unique (hasDerivAt_const τ 0)
          change fderiv ℝ (fun z ↦ fderiv ℝ (R_seq k) z ((0, 0), 1)) z₀ ((0, w), 0) = 0
          rw [hclm₁.fderiv]
          change fderiv ℝ (fderiv ℝ (R_seq k)) z₀ ((0, w), 0) ((0, 0), 1) = 0
          rw [hsymm]
          exact hderiv0
        exact ⟨hcd_s, hiter_s, hdiag_s, hDy_s⟩
  intro q
  obtain ⟨hcd_q, hiter_q, hdiag_q, hDy_q⟩ := hRseq q
  let K_R : Set ((E × E) × ℝ) := (B_closed ×ˢ B_closed) ×ˢ T_cc
  have hKR_comp : IsCompact K_R := (hB_comp.prod hB_comp).prod hT_comp
  have hKR_ne : K_R.Nonempty := (hB_ne.prod hB_ne).prod hT_ne
  have hKR_sub : K_R ⊆ W_open := fun z hz ↦
    ⟨⟨hB_sub hz.1.1, hB_sub hz.1.2⟩, hT_sub hz.2⟩
  have hD2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ (R_seq q))) W_open :=
    ((hcd_q.fderiv_of_isOpen hW_open (m := ∞) (by simp)).fderiv_of_isOpen hW_open
      (m := ∞) (by simp)).continuousOn
  obtain ⟨z₀, _, hz₀⟩ := hKR_comp.exists_isMaxOn hKR_ne (hD2_cont.mono hKR_sub).norm
  let C_q : ℝ := max ‖fderiv ℝ (fderiv ℝ (R_seq q)) z₀‖ 0
  have hCq_nn : 0 ≤ C_q := le_max_right _ _
  refine ⟨C_q, hCq_nn, fun x hx y hy τ hτ ↦ ?_⟩
  rw [← hiter_q ((x, y), τ) (hKR_sub ⟨⟨hx, hy⟩, hτ⟩)]
  let g : E → E := fun y' ↦ R_seq q ((x, y'), τ)
  let Dg : E → (E →L[ℝ] E) := fun y' ↦ fderiv ℝ g y'
  let j_emb : E →L[ℝ] (E × E) × ℝ :=
    (ContinuousLinearMap.inl ℝ (E × E) ℝ).comp (ContinuousLinearMap.inr ℝ E E)
  have hj_norm : ‖j_emb‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    simp [j_emb, Prod.norm_def]
  have hmap_deriv : ∀ u : E, HasFDerivAt (fun s : E ↦ ((x, s), τ)) j_emb u := fun u ↦ by
    have h01 : HasFDerivAt (fun _ : E ↦ x) (0 : E →L[ℝ] E) u := hasFDerivAt_const x u
    have hid : HasFDerivAt (fun s : E ↦ s) (ContinuousLinearMap.id ℝ E) u := hasFDerivAt_id u
    have h02 : HasFDerivAt (fun _ : E ↦ τ) (0 : E →L[ℝ] ℝ) u := hasFDerivAt_const τ u
    convert (h01.prodMk hid).prodMk h02 using 1
    ext w <;> simp [j_emb]
  have hD1_eq : ∀ u ∈ B_open, Dg u = (fderiv ℝ (R_seq q) ((x, u), τ)).comp j_emb := fun u hu ↦ by
    have hfd_R : HasFDerivAt (R_seq q) (fderiv ℝ (R_seq q) ((x, u), τ)) ((x, u), τ) :=
      ((hcd_q.contDiffAt (hW_open.mem_nhds ⟨⟨hB_sub hx, hu⟩, hT_sub hτ⟩)).differentiableAt
        (by simp)).hasFDerivAt
    exact (hfd_R.comp u (hmap_deriv u)).fderiv
  have hDg_diffAt : ∀ y' ∈ B_closed, DifferentiableAt ℝ Dg y' := fun y' hy' ↦ by
    have hmap_cd : ContDiff ℝ ∞ (fun s : E ↦ ((x, s), τ)) :=
      (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
    have hcomp := (hcd_q.fderiv_of_isOpen hW_open (m := ∞) (by simp)).comp hmap_cd.contDiffOn
      (s := B_open) fun u hu ↦ ⟨⟨hB_sub hx, hu⟩, hT_sub hτ⟩
    let compJ : ((E × E) × ℝ →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
      (ContinuousLinearMap.compL ℝ E ((E × E) × ℝ) E).flip j_emb
    have hpost : ContDiffAt ℝ 1 (fun u : E ↦ compJ (fderiv ℝ (R_seq q) ((x, u), τ))) y' :=
      ((compJ.contDiff.comp_contDiffOn hcomp).contDiffAt
        (hB_open.mem_nhds (hB_sub hy'))).of_le (by simp)
    refine (hpost.congr_of_eventuallyEq ?_).differentiableAt (by simp)
    filter_upwards [hB_open.mem_nhds (hB_sub hy')] with u hu
    exact hD1_eq u hu
  have hDg_norm : ∀ y' ∈ B_closed, ‖fderiv ℝ Dg y'‖ ≤ C_q := fun y' hy' ↦ by
    have hz' : ((x, y'), τ) ∈ K_R := ⟨⟨hx, hy'⟩, hτ⟩
    have hDf2_at : HasFDerivAt (fderiv ℝ (R_seq q))
        (fderiv ℝ (fderiv ℝ (R_seq q)) ((x, y'), τ)) ((x, y'), τ) :=
      ((hcd_q.fderiv_of_isOpen hW_open (m := ∞) (by simp)).contDiffAt
        (hW_open.mem_nhds (hKR_sub hz'))).differentiableAt (by simp) |>.hasFDerivAt
    let compJ : ((E × E) × ℝ →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
      (ContinuousLinearMap.compL ℝ E ((E × E) × ℝ) E).flip j_emb
    have hDg_at : HasFDerivAt Dg (compJ.comp ((fderiv ℝ (fderiv ℝ (R_seq q)) ((x, y'), τ)).comp
        j_emb)) y' := by
      refine (compJ.hasFDerivAt.comp y' (hDf2_at.comp y' (hmap_deriv y'))).congr_of_eventuallyEq ?_
      filter_upwards [hB_open.mem_nhds (hB_sub hy')] with u hu
      exact hD1_eq u hu
    rw [hDg_at.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hCq_nn fun w₁ ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hCq_nn (norm_nonneg w₁)) fun w₂ ↦ ?_
    change ‖fderiv ℝ (fderiv ℝ (R_seq q)) ((x, y'), τ) (j_emb w₁) (j_emb w₂)‖ ≤
      C_q * ‖w₁‖ * ‖w₂‖
    have hbnd := (fderiv ℝ (fderiv ℝ (R_seq q)) ((x, y'), τ) (j_emb w₁)).le_opNorm (j_emb w₂)
    have hbnd1 := (fderiv ℝ (fderiv ℝ (R_seq q)) ((x, y'), τ)).le_opNorm (j_emb w₁)
    have hmax_z : ‖fderiv ℝ (fderiv ℝ (R_seq q)) ((x, y'), τ)‖ ≤ C_q :=
      (hz₀ hz').trans (le_max_left _ _)
    have hw1 : ‖j_emb w₁‖ ≤ ‖w₁‖ :=
      (j_emb.le_opNorm w₁).trans (mul_le_of_le_one_left (norm_nonneg w₁) hj_norm)
    have hw2 : ‖j_emb w₂‖ ≤ ‖w₂‖ :=
      (j_emb.le_opNorm w₂).trans (mul_le_of_le_one_left (norm_nonneg w₂) hj_norm)
    calc ‖fderiv ℝ (fderiv ℝ (R_seq q)) ((x, y'), τ) (j_emb w₁) (j_emb w₂)‖
        ≤ ‖fderiv ℝ (fderiv ℝ (R_seq q)) ((x, y'), τ) (j_emb w₁)‖ * ‖j_emb w₂‖ := hbnd
      _ ≤ (‖fderiv ℝ (fderiv ℝ (R_seq q)) ((x, y'), τ)‖ * ‖j_emb w₁‖) * ‖j_emb w₂‖ :=
          mul_le_mul_of_nonneg_right hbnd1 (norm_nonneg _)
      _ ≤ (C_q * ‖w₁‖) * ‖w₂‖ := by
          refine mul_le_mul ?_ hw2 (norm_nonneg _) (mul_nonneg hCq_nn (norm_nonneg w₁))
          exact mul_le_mul hmax_z hw1 (norm_nonneg _) hCq_nn
      _ = C_q * ‖w₁‖ * ‖w₂‖ := rfl
  have hDg_x : Dg x = 0 := by
    ext w
    rw [hD1_eq x (hB_sub hx)]
    exact hDy_q x (hB_sub hx) τ (hT_sub hτ) w
  have hg_diffAt : ∀ y' ∈ B_closed, DifferentiableAt ℝ g y' := fun y' hy' ↦ by
    have hfd_R : HasFDerivAt (R_seq q) (fderiv ℝ (R_seq q) ((x, y'), τ)) ((x, y'), τ) :=
      ((hcd_q.contDiffAt (hW_open.mem_nhds ⟨⟨hB_sub hx, hB_sub hy'⟩, hT_sub hτ⟩)).differentiableAt
        (by simp)).hasFDerivAt
    exact (hfd_R.comp y' (hmap_deriv y')).differentiableAt
  have hDg_seg : ∀ y' ∈ segment ℝ x y, ‖fderiv ℝ g y'‖ ≤ C_q * ‖y - x‖ := fun y' hy' ↦ by
    have hy'_B : y' ∈ B_closed := hB_conv.segment_subset hx hy hy'
    have hmvt := hB_conv.norm_image_sub_le_of_norm_fderiv_le hDg_diffAt hDg_norm hx hy'_B
    rw [hDg_x, sub_zero] at hmvt
    rw [segment_eq_image ℝ x y] at hy'
    obtain ⟨θ, ⟨hθ0, hθ1⟩, hy'_eq⟩ := hy'
    dsimp only at hy'_eq
    have hy'x_eq : y' - x = θ • (y - x) := by
      rw [← hy'_eq, sub_smul, one_smul, smul_sub]
      abel
    have hy'x : ‖y' - x‖ ≤ ‖y - x‖ := by
      rw [hy'x_eq, norm_smul, Real.norm_of_nonneg hθ0]
      exact mul_le_of_le_one_left (norm_nonneg _) hθ1
    exact hmvt.trans (mul_le_mul_of_nonneg_left hy'x hCq_nn)
  have hmvt2 := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
    (fun y' hy' ↦ hg_diffAt y' (hB_conv.segment_subset hx hy hy')) hDg_seg
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hgx0 : g x = 0 := hdiag_q x (hB_sub hx) τ (hT_sub hτ)
  rw [hgx0, sub_zero] at hmvt2
  have heq_sq : (C_q * ‖y - x‖) * ‖y - x‖ = C_q * ‖x - y‖ ^ 2 := by
    rw [norm_sub_rev]; ring
  exact hmvt2.trans_eq heq_sq

private lemma glerp_coord_deriv_y_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S₀ : Set E} {Ω_φ : Set (E × E)} {B_open : Set E} {I_τ : Set ℝ}
    (hS₀_open : IsOpen S₀) (hΩ_open : IsOpen Ω_φ)
    (hB_open : IsOpen B_open) (hBopen_S₀ : B_open ⊆ S₀) (h1_mem : (1 : ℝ) ∈ I_τ)
    {L_φ H_φ : E × E → E} {G R : (E × E) × ℝ → E}
    (hL_cd : ContDiffOn ℝ ∞ L_φ (S₀ ×ˢ S₀)) (hL_diag : ∀ u ∈ S₀, L_φ (u, u) = 0)
    (hH_cd : ContDiffOn ℝ ∞ H_φ Ω_φ)
    (hH_L_eq : ∀ u ∈ S₀, ∀ v ∈ S₀, (u, L_φ (u, v)) ∈ Ω_φ ∧ H_φ (u, L_φ (u, v)) = v)
    (hG_eq : ∀ z ∈ (B_open ×ˢ B_open) ×ˢ I_τ, G z = H_φ (z.1.1, z.2 • L_φ z.1))
    (hR_eq : R = fun z ↦ G z - ((1 - z.2) • z.1.1 + z.2 • z.1.2))
    (hR_Wopen : ContDiffOn ℝ ∞ R ((B_open ×ˢ B_open) ×ˢ I_τ))
    (hWopen_open : IsOpen ((B_open ×ˢ B_open) ×ˢ I_τ)) :
    ∀ x ∈ B_open, ∀ τ ∈ I_τ, ∀ w : E, fderiv ℝ R ((x, x), τ) ((0, w), 0) = 0 := by
  intro x hx τ hτ w
  have hxS : x ∈ S₀ := hBopen_S₀ hx
  have hG_diff_y : ∀ τ' ∈ I_τ, HasFDerivAt (fun y : E ↦ G ((x, y), τ'))
      ((fderiv ℝ (fun v : E ↦ H_φ (x, v)) 0).comp
        (τ' • fderiv ℝ (fun y : E ↦ L_φ (x, y)) x)) x := fun τ' hτ' ↦ by
    have hH_at : HasFDerivAt (fun v : E ↦ H_φ (x, v))
        (fderiv ℝ (fun v : E ↦ H_φ (x, v)) 0) 0 := by
      have hmem0 : (x, (0 : E)) ∈ Ω_φ := by
        have := (hH_L_eq x hxS x hxS).1
        rwa [hL_diag x hxS] at this
      have hcd := hH_cd.comp (contDiffOn_const.prodMk contDiffOn_id)
        (s := {v : E | (x, v) ∈ Ω_φ}) fun _ h ↦ h
      have hopen0 : IsOpen {v : E | (x, v) ∈ Ω_φ} :=
        hΩ_open.preimage (continuous_const.prodMk continuous_id)
      exact ((hcd.contDiffAt (hopen0.mem_nhds hmem0)).differentiableAt (by simp)).hasFDerivAt
    have hL_at : HasFDerivAt (fun y : E ↦ L_φ (x, y))
        (fderiv ℝ (fun y : E ↦ L_φ (x, y)) x) x := by
      have hcd := hL_cd.comp (contDiffOn_const.prodMk contDiffOn_id)
        (s := S₀) fun y hy ↦ ⟨hxS, hy⟩
      exact ((hcd.contDiffAt (hS₀_open.mem_nhds hxS)).differentiableAt (by simp)).hasFDerivAt
    have hL_at0 : HasFDerivAt (fun y : E ↦ τ' • L_φ (x, y))
        (τ' • fderiv ℝ (fun y : E ↦ L_φ (x, y)) x) x := hL_at.const_smul τ'
    have hH_at' : HasFDerivAt (fun v : E ↦ H_φ (x, v))
        (fderiv ℝ (fun v : E ↦ H_φ (x, v)) 0) ((fun y : E ↦ τ' • L_φ (x, y)) x) := by
      dsimp only
      rw [hL_diag x hxS, smul_zero]
      exact hH_at
    have hcomp := hH_at'.comp x hL_at0
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hB_open.mem_nhds hx] with y hy
    exact hG_eq ((x, y), τ') ⟨⟨hx, hy⟩, hτ'⟩
  have h_id_eq : (fderiv ℝ (fun v : E ↦ H_φ (x, v)) 0).comp
      (fderiv ℝ (fun y : E ↦ L_φ (x, y)) x) = ContinuousLinearMap.id ℝ E := by
    have h1 := hG_diff_y 1 h1_mem
    rw [one_smul] at h1
    have h2 : HasFDerivAt (fun y : E ↦ G ((x, y), 1)) (ContinuousLinearMap.id ℝ E) x := by
      refine (hasFDerivAt_id x).congr_of_eventuallyEq ?_
      filter_upwards [hB_open.mem_nhds hx] with y hy
      rw [hG_eq ((x, y), 1) ⟨⟨hx, hy⟩, h1_mem⟩, one_smul]
      exact (hH_L_eq x hxS y (hBopen_S₀ hy)).2
    exact h1.unique h2
  have hG_atτ := hG_diff_y τ hτ
  have hsmul_id : ((fderiv ℝ (fun v : E ↦ H_φ (x, v)) 0).comp
      (τ • fderiv ℝ (fun y : E ↦ L_φ (x, y)) x)) = τ • ContinuousLinearMap.id ℝ E := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul,
      ContinuousLinearMap.id_apply]
    have := ContinuousLinearMap.ext_iff.1 h_id_eq v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    rw [this]
  rw [hsmul_id] at hG_atτ
  have hR_y : HasFDerivAt (fun y : E ↦ R ((x, y), τ)) (0 : E →L[ℝ] E) x := by
    have hlin : HasFDerivAt (fun y : E ↦ (1 - τ) • x + τ • y)
        (τ • ContinuousLinearMap.id ℝ E) x := by
      have h0 : HasFDerivAt (fun _ : E ↦ (1 - τ) • x) (0 : E →L[ℝ] E) x :=
        hasFDerivAt_const ((1 - τ) • x) x
      have h1 : HasFDerivAt (fun y : E ↦ τ • y) (τ • ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id (𝕜 := ℝ) x).const_smul τ
      have hadd : HasFDerivAt (fun y : E ↦ (1 - τ) • x + τ • y)
          ((0 : E →L[ℝ] E) + τ • ContinuousLinearMap.id ℝ E) x := h0.add h1
      simpa only [zero_add] using hadd
    have hsub : HasFDerivAt (fun y : E ↦ G ((x, y), τ) - ((1 - τ) • x + τ • y))
        (0 : E →L[ℝ] E) x := by
      have hsub' : HasFDerivAt (fun y : E ↦ G ((x, y), τ) - ((1 - τ) • x + τ • y))
          (τ • ContinuousLinearMap.id ℝ E - τ • ContinuousLinearMap.id ℝ E) x :=
        hG_atτ.sub hlin
      simpa only [sub_self] using hsub'
    exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by rw [hR_eq])
  have hR_at : HasFDerivAt R (fderiv ℝ R ((x, x), τ)) ((x, x), τ) :=
    ((hR_Wopen.contDiffAt (hWopen_open.mem_nhds ⟨⟨hx, hx⟩, hτ⟩)).differentiableAt
      (by simp)).hasFDerivAt
  have hline_x : HasFDerivAt (fun s : E ↦ ((x, s), τ))
      ((ContinuousLinearMap.inl ℝ (E × E) ℝ).comp (ContinuousLinearMap.inr ℝ E E)) x := by
    have h0x : HasFDerivAt (fun _ : E ↦ x) (0 : E →L[ℝ] E) x := hasFDerivAt_const x x
    have hid : HasFDerivAt (fun s : E ↦ s) (ContinuousLinearMap.id ℝ E) x := hasFDerivAt_id x
    have h0τ : HasFDerivAt (fun _ : E ↦ τ) (0 : E →L[ℝ] ℝ) x := hasFDerivAt_const τ x
    convert (h0x.prodMk hid).prodMk h0τ using 1
    ext w <;> simp
  have hchain := hR_at.comp x hline_x
  exact ContinuousLinearMap.ext_iff.1 (hchain.unique hR_y) w

/-- **Smooth coordinate bridge for `GLERP`**: around any basepoint $p_0 \in U$ in a
`SmoothCoordChart r m U`, there exist open neighborhoods $S_0 \ni \phi(p_0)$ and $\Omega_\phi
\subseteq E \times E$ and $C^\infty$ local logarithm and exponential representations $L_\phi,
H_\phi$ matching `glerp` in coordinates. -/
theorem glerp_coord_chart_bridge {r m : ℕ} {U : Set (Grassmannian r m)}
    (φ : SmoothCoordChart r m U) {p₀ : Grassmannian r m} (hp₀ : p₀ ∈ U) :
    ∃ (S₀ : Set (GrassmannModelSpace r m))
      (Ω_φ : Set (GrassmannModelSpace r m × GrassmannModelSpace r m))
      (L_φ H_φ : GrassmannModelSpace r m × GrassmannModelSpace r m → GrassmannModelSpace r m),
      IsOpen S₀ ∧ IsOpen Ω_φ ∧ φ p₀ ∈ S₀ ∧ S₀ ⊆ φ.toOpenPartialHomeomorph.target ∧
      (∀ x ∈ S₀, ∀ y ∈ S₀,
        dist (φ.toOpenPartialHomeomorph.symm x) (φ.toOpenPartialHomeomorph.symm y) <
          Real.pi / 2) ∧
      ContDiffOn ℝ ∞ L_φ (S₀ ×ˢ S₀) ∧ (∀ u ∈ S₀, L_φ (u, u) = 0) ∧
      ContDiffOn ℝ ∞ H_φ Ω_φ ∧
      (∀ u ∈ S₀, ∀ v ∈ S₀, (u, L_φ (u, v)) ∈ Ω_φ ∧ H_φ (u, L_φ (u, v)) = v) ∧
      (∀ u ∈ S₀, ∀ v ∈ S₀, ∀ τ : ℝ, (u, τ • L_φ (u, v)) ∈ Ω_φ →
        H_φ (u, τ • L_φ (u, v)) =
          φ (glerp (φ.toOpenPartialHomeomorph.symm u) (φ.toOpenPartialHomeomorph.symm v) τ) ∧
        glerp (φ.toOpenPartialHomeomorph.symm u) (φ.toOpenPartialHomeomorph.symm v) τ ∈ U) := by
  let E := GrassmannModelSpace r m
  let M_gr := Grassmannian r m
  let I_gr := GrassmannModel r m
  let c := chartAt E p₀
  obtain ⟨r₁, ρ₀, V₀, logChart, expChart, _, hr₁_pi, _, hV₀_open, hp₀_V₀, hV₀_sub, hcV₀,
    hB_sub, _, _, hlog_smooth, hexp_smooth, hdist_lt, hlog_self, hlog_exp⟩ :=
    exists_local_normalChart_data p₀
  let U_E : Set E := Metric.ball (c p₀) (2 * ρ₀)
  let W₀ : Set M_gr := V₀ ∩ U
  have hW₀_open : IsOpen W₀ := hV₀_open.inter φ.isOpen_source
  have hp₀_W₀ : p₀ ∈ W₀ := ⟨hp₀_V₀, hp₀⟩
  let S₀ : Set E := φ.toOpenPartialHomeomorph.target ∩ φ.toOpenPartialHomeomorph.symm ⁻¹' W₀
  have hS₀_open : IsOpen S₀ :=
    φ.contMDiffOn_symm.continuousOn.isOpen_inter_preimage φ.isOpen_target hW₀_open
  have hφp₀_S₀ : φ p₀ ∈ S₀ :=
    ⟨φ.mapsTo hp₀, by simpa only [Set.mem_preimage, φ.left_inv hp₀] using hp₀_W₀⟩
  have hS₀_symm_W₀ : ∀ u ∈ S₀, φ.toOpenPartialHomeomorph.symm u ∈ W₀ := fun _ hu ↦ hu.2
  have hS₀_c_mem : ∀ u ∈ S₀, c (φ.toOpenPartialHomeomorph.symm u) ∈ U_E := fun u hu ↦ by
    have hV : φ.toOpenPartialHomeomorph.symm u ∈ V₀ := (hS₀_symm_W₀ u hu).1
    have hc_ball : c (φ.toOpenPartialHomeomorph.symm u) ∈ Metric.ball (c p₀) ρ₀ :=
      hcV₀ ▸ ⟨φ.toOpenPartialHomeomorph.symm u, hV, rfl⟩
    exact hB_sub (Metric.ball_subset_closedBall hc_ball)
  let ψ : E → E := fun u ↦ c (φ.toOpenPartialHomeomorph.symm u)
  have hψ_cd : ContDiffOn ℝ ∞ ψ S₀ := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_chart (I := I_gr) (x := p₀)).comp
      (φ.contMDiffOn_symm.mono Set.inter_subset_left) fun u hu ↦
        hV₀_sub (hS₀_symm_W₀ u hu).1
  let L_φ : E × E → E := fun p ↦ logChart (ψ p.1, ψ p.2)
  have hL_cd : ContDiffOn ℝ ∞ L_φ (S₀ ×ˢ S₀) :=
    hlog_smooth.comp (hψ_cd.prodMap hψ_cd) fun p hp ↦ ⟨hS₀_c_mem p.1 hp.1, hS₀_c_mem p.2 hp.2⟩
  have hL_diag : ∀ u ∈ S₀, L_φ (u, u) = 0 := fun u hu ↦ hlog_self (ψ u) (hS₀_c_mem u hu)
  let Ω_φ : Set (E × E) :=
    (S₀ ×ˢ Set.univ) ∩ (fun p : E × E ↦ expChart (ψ p.1, p.2)) ⁻¹' U
  have hψ_exp_cont : ContinuousOn (fun p : E × E ↦ expChart (ψ p.1, p.2)) (S₀ ×ˢ Set.univ) := by
    refine hexp_smooth.continuousOn.comp ?_ fun p hp ↦ ⟨hS₀_c_mem p.1 hp.1, Set.mem_univ _⟩
    exact (hψ_cd.continuousOn.comp continuousOn_fst
      fun (p : E × E) (hp : p ∈ S₀ ×ˢ Set.univ) ↦ hp.1).prodMk continuousOn_snd
  have hΩ_open : IsOpen Ω_φ :=
    hψ_exp_cont.isOpen_inter_preimage (hS₀_open.prod isOpen_univ) φ.isOpen_source
  let H_φ : E × E → E := fun p ↦ φ (expChart (ψ p.1, p.2))
  have hH_cd : ContDiffOn ℝ ∞ H_φ Ω_φ := by
    rw [← contMDiffOn_iff_contDiffOn]
    have hid_prod : ContMDiff 𝓘(ℝ, E × E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (fun p : E × E ↦ p) :=
      (ContinuousLinearMap.fst ℝ E E).contMDiff.prodMk
        (ContinuousLinearMap.snd ℝ E E).contMDiff
    have hψ_md : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : E × E ↦ ψ p.1) Ω_φ :=
      (contMDiffOn_iff_contDiffOn.2 hψ_cd).comp contMDiff_fst.contMDiffOn
        fun (p : E × E) (hp : p ∈ Ω_φ) ↦ hp.1.1
    have hexp_md : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) I_gr ∞
        (fun p : E × E ↦ expChart (ψ p.1, p.2)) Ω_φ :=
      hexp_smooth.comp (hψ_md.prodMk contMDiffOn_snd) fun p hp ↦
        ⟨hS₀_c_mem p.1 hp.1.1, Set.mem_univ _⟩
    exact (φ.contMDiffOn_toFun.comp hexp_md fun (p : E × E) (hp : p ∈ Ω_φ) ↦ hp.2).comp
      hid_prod.contMDiffOn fun (p : E × E) (hp : p ∈ Ω_φ) ↦ hp
  have hS₀_dist : ∀ x ∈ S₀, ∀ y ∈ S₀,
      dist (φ.toOpenPartialHomeomorph.symm x) (φ.toOpenPartialHomeomorph.symm y) <
        Real.pi / 2 := fun x hx y hy ↦ by
    have hd := hdist_lt (ψ x) (hS₀_c_mem x hx) (ψ y) (hS₀_c_mem y hy)
    have hxs : c.symm (ψ x) = φ.toOpenPartialHomeomorph.symm x :=
      c.left_inv (hV₀_sub (hS₀_symm_W₀ x hx).1)
    have hys : c.symm (ψ y) = φ.toOpenPartialHomeomorph.symm y :=
      c.left_inv (hV₀_sub (hS₀_symm_W₀ y hy).1)
    rw [hxs, hys] at hd
    exact hd.trans_le hr₁_pi
  have hH_L_eq : ∀ u ∈ S₀, ∀ v ∈ S₀,
      (u, L_φ (u, v)) ∈ Ω_φ ∧ H_φ (u, L_φ (u, v)) = v := fun u hu v hv ↦ by
    have h1 := (hlog_exp (ψ u) (hS₀_c_mem u hu) (ψ v) (hS₀_c_mem v hv)).1
    have hv_symm : c.symm (ψ v) = φ.toOpenPartialHomeomorph.symm v :=
      c.left_inv (hV₀_sub (hS₀_symm_W₀ v hv).1)
    change expChart (ψ u, L_φ (u, v)) = c.symm (ψ v) at h1
    rw [hv_symm] at h1
    refine ⟨⟨⟨hu, Set.mem_univ _⟩, by rw [Set.mem_preimage, h1]; exact (hS₀_symm_W₀ v hv).2⟩, ?_⟩
    dsimp only [H_φ]
    rw [h1, φ.right_inv hv.1]
  have hH_smul_eq : ∀ u ∈ S₀, ∀ v ∈ S₀, ∀ τ : ℝ, (u, τ • L_φ (u, v)) ∈ Ω_φ →
      H_φ (u, τ • L_φ (u, v)) =
        φ (glerp (φ.toOpenPartialHomeomorph.symm u) (φ.toOpenPartialHomeomorph.symm v) τ) ∧
      glerp (φ.toOpenPartialHomeomorph.symm u) (φ.toOpenPartialHomeomorph.symm v) τ ∈ U := by
    intro u hu v hv τ hmem
    have h2 := (hlog_exp (ψ u) (hS₀_c_mem u hu) (ψ v) (hS₀_c_mem v hv)).2 τ
    have hu_symm : c.symm (ψ u) = φ.toOpenPartialHomeomorph.symm u :=
      c.left_inv (hV₀_sub (hS₀_symm_W₀ u hu).1)
    have hv_symm : c.symm (ψ v) = φ.toOpenPartialHomeomorph.symm v :=
      c.left_inv (hV₀_sub (hS₀_symm_W₀ v hv).1)
    change expChart (ψ u, τ • L_φ (u, v)) = glerp (c.symm (ψ u)) (c.symm (ψ v)) τ at h2
    rw [hu_symm, hv_symm] at h2
    refine ⟨?_, ?_⟩
    · dsimp only [H_φ]; rw [h2]
    · have hU := hmem.2
      rw [Set.mem_preimage, h2] at hU
      exact hU
  exact ⟨S₀, Ω_φ, L_φ, H_φ, hS₀_open, hΩ_open, hφp₀_S₀, fun _ h ↦ h.1, hS₀_dist, hL_cd, hL_diag,
    hH_cd, hH_L_eq, hH_smul_eq⟩

private lemma glerp_coord_expansion_abstract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E]
    (pE₀ : E) (M : ℝ) (hM : 0 ≤ M) (S₀ : Set E) (Ω_φ : Set (E × E))
    (L_φ H_φ : E × E → E) (G : (E × E) × ℝ → E)
    (hS₀_open : IsOpen S₀) (hΩ_open : IsOpen Ω_φ) (hpE₀ : pE₀ ∈ S₀)
    (hL_cd : ContDiffOn ℝ ∞ L_φ (S₀ ×ˢ S₀)) (hL_diag : ∀ u ∈ S₀, L_φ (u, u) = 0)
    (hH_cd : ContDiffOn ℝ ∞ H_φ Ω_φ)
    (hH_L_eq : ∀ u ∈ S₀, ∀ v ∈ S₀, (u, L_φ (u, v)) ∈ Ω_φ ∧ H_φ (u, L_φ (u, v)) = v)
    (hG_eq : ∀ u ∈ S₀, ∀ v ∈ S₀, ∀ τ : ℝ,
      (u, τ • L_φ (u, v)) ∈ Ω_φ → G ((u, v), τ) = H_φ (u, τ • L_φ (u, v)))
    (hG_diag : ∀ x ∈ S₀, ∀ τ : ℝ, G ((x, x), τ) = x) :
    let R : (E × E) × ℝ → E := fun z ↦ G z - ((1 - z.2) • z.1.1 + z.2 • z.1.2)
    ∃ ρ > 0, Metric.closedBall pE₀ ρ ⊆ S₀ ∧
      (∀ x ∈ Metric.closedBall pE₀ ρ, ∀ y ∈ Metric.closedBall pE₀ ρ,
        ∀ τ ∈ Set.Icc (-M) M, (x, τ • L_φ (x, y)) ∈ Ω_φ) ∧
      ContDiffOn ℝ ∞ G
        ((Metric.closedBall pE₀ ρ ×ˢ Metric.closedBall pE₀ ρ) ×ˢ Set.Icc (-M) M) ∧
      ContDiffOn ℝ ∞ R
        ((Metric.closedBall pE₀ ρ ×ˢ Metric.closedBall pE₀ ρ) ×ˢ Set.Icc (-M) M) ∧
      (∀ x ∈ Metric.closedBall pE₀ ρ, ∀ τ : ℝ, R ((x, x), τ) = 0) ∧
      (∀ q : ℕ, ∃ C_q ≥ 0,
        ∀ x ∈ Metric.closedBall pE₀ ρ, ∀ y ∈ Metric.closedBall pE₀ ρ,
          ∀ τ ∈ Set.Icc (-M) M,
            ‖iteratedDeriv q (fun t ↦ R ((x, y), t)) τ‖ ≤ C_q * ‖x - y‖ ^ 2) := by
  let M' : ℝ := max M 1
  have hM'_ge : 1 ≤ M' := le_max_right _ _
  have hM_le_M' : M ≤ M' := le_max_left _ _
  let I_big : Set ℝ := Set.Ioo (-M' - 2) (M' + 2)
  let W_full : Set ((E × E) × ℝ) :=
    ((S₀ ×ˢ S₀) ×ˢ I_big) ∩ (fun z : (E × E) × ℝ ↦ (z.1.1, z.2 • L_φ z.1)) ⁻¹' Ω_φ
  have hWfull_open : IsOpen W_full := by
    have hmap_cont : ContinuousOn (fun z : (E × E) × ℝ ↦ (z.1.1, z.2 • L_φ z.1))
        ((S₀ ×ˢ S₀) ×ˢ I_big) :=
      (continuous_fst.comp continuous_fst).continuousOn.prodMk
        (continuousOn_snd.smul (hL_cd.continuousOn.comp continuousOn_fst
          fun (z : (E × E) × ℝ) (hz : z ∈ (S₀ ×ˢ S₀) ×ˢ I_big) ↦ hz.1))
    exact hmap_cont.isOpen_inter_preimage ((hS₀_open.prod hS₀_open).prod isOpen_Ioo) hΩ_open
  let K_diag : Set ((E × E) × ℝ) := {(pE₀, pE₀)} ×ˢ Set.Icc (-M' - 1) (M' + 1)
  have hKdiag_compact : IsCompact K_diag := isCompact_singleton.prod isCompact_Icc
  have hKdiag_sub : K_diag ⊆ W_full := fun z hz ↦ by
    rcases hz with ⟨hxy, hτ⟩
    simp only [Set.mem_singleton_iff] at hxy
    have hmem_I : z.2 ∈ I_big := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hL0 : L_φ z.1 = 0 := by rw [hxy]; exact hL_diag pE₀ hpE₀
    have hz11 : z.1.1 = pE₀ := congrArg Prod.fst hxy
    have hz12 : z.1.2 = pE₀ := congrArg Prod.snd hxy
    refine ⟨⟨⟨hz11 ▸ hpE₀, hz12 ▸ hpE₀⟩, hmem_I⟩, ?_⟩
    rw [Set.mem_preimage, hL0, smul_zero, hz11]
    have h0 := (hH_L_eq pE₀ hpE₀ pE₀ hpE₀).1
    rwa [hL_diag pE₀ hpE₀] at h0
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hKdiag_compact.exists_thickening_subset_open hWfull_open hKdiag_sub
  let ρ : ℝ := δ / 4
  have hρ_pos : 0 < ρ := by positivity
  let B_closed : Set E := Metric.closedBall pE₀ ρ
  let B_open : Set E := Metric.ball pE₀ (2 * ρ)
  let I_τ : Set ℝ := Set.Ioo (-M' - 1 / 2) (M' + 1 / 2)
  let W_open : Set ((E × E) × ℝ) := (B_open ×ˢ B_open) ×ˢ I_τ
  have hB_sub_Bopen : B_closed ⊆ B_open := Metric.closedBall_subset_ball (by linarith)
  have hW_sub : W_open ⊆ W_full := fun z hz ↦ by
    rcases hz with ⟨⟨hx, hy⟩, hτ⟩
    have hτ_in : z.2 ∈ Set.Icc (-M' - 1) (M' + 1) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    refine hδ_sub (Metric.mem_thickening_iff.2 ⟨((pE₀, pE₀), z.2), ⟨rfl, hτ_in⟩, ?_⟩)
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, by simp [hδ_pos]⟩
    rw [Prod.dist_eq, max_lt_iff]
    rw [Metric.mem_ball] at hx hy
    exact ⟨hx.trans (by dsimp only [ρ]; linarith), hy.trans (by dsimp only [ρ]; linarith)⟩
  have hBopen_S₀ : B_open ⊆ S₀ := fun x hx ↦
    (@hW_sub ((x, x), (0 : ℝ))
      ⟨⟨hx, hx⟩, ⟨by linarith [hM'_ge], by linarith [hM'_ge]⟩⟩).1.1.1
  have hBclosed_S₀ : B_closed ⊆ S₀ := fun x hx ↦ hBopen_S₀ (hB_sub_Bopen hx)
  have hIcc_Iτ : Set.Icc (-M) M ⊆ I_τ := fun τ hτ ↦
    ⟨by linarith [hτ.1, hM_le_M'], by linarith [hτ.2, hM_le_M']⟩
  have hmem_Ω : ∀ x ∈ B_closed, ∀ y ∈ B_closed, ∀ τ ∈ Set.Icc (-M) M,
      (x, τ • L_φ (x, y)) ∈ Ω_φ := fun x hx y hy τ hτ ↦
    (@hW_sub ((x, y), τ) ⟨⟨hB_sub_Bopen hx, hB_sub_Bopen hy⟩, hIcc_Iτ hτ⟩).2
  let R : (E × E) × ℝ → E := fun z ↦ G z - ((1 - z.2) • z.1.1 + z.2 • z.1.2)
  have hGW_eq : ∀ z ∈ W_open, G z = H_φ (z.1.1, z.2 • L_φ z.1) := fun z hz ↦ by
    have hzW := hW_sub hz
    exact hG_eq z.1.1 hzW.1.1.1 z.1.2 hzW.1.1.2 z.2 hzW.2
  have hG_Wopen : ContDiffOn ℝ ∞ G W_open := by
    have hmap : ContDiffOn ℝ ∞ (fun z : (E × E) × ℝ ↦ (z.1.1, z.2 • L_φ z.1)) W_open :=
      (contDiff_fst.comp contDiff_fst).contDiffOn.prodMk
        (contDiff_snd.contDiffOn.smul
          (hL_cd.comp contDiff_fst.contDiffOn fun z hz ↦ (hW_sub hz).1.1))
    exact (hH_cd.comp hmap fun z hz ↦ (hW_sub hz).2).congr hGW_eq
  have haff_cd : ContDiff ℝ ∞ (fun z : (E × E) × ℝ ↦ (1 - z.2) • z.1.1 + z.2 • z.1.2) :=
    ((contDiff_const.sub contDiff_snd).smul (contDiff_fst.comp contDiff_fst)).add
      (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))
  have hR_Wopen : ContDiffOn ℝ ∞ R W_open := hG_Wopen.sub haff_cd.contDiffOn
  have hdiag_val : ∀ x ∈ B_closed, ∀ τ : ℝ, R ((x, x), τ) = 0 := fun x hx τ ↦ by
    dsimp only [R]
    rw [hG_diag x (hBclosed_S₀ hx) τ, ← add_smul, sub_add_cancel, one_smul, sub_self]
  have hR_diag_open : ∀ x ∈ B_open, ∀ τ ∈ I_τ, R ((x, x), τ) = 0 := fun x hx τ _ ↦ by
    dsimp only [R]
    rw [hG_diag x (hBopen_S₀ hx) τ, ← add_smul, sub_add_cancel, one_smul, sub_self]
  have hWopen_open : IsOpen W_open := (Metric.isOpen_ball.prod Metric.isOpen_ball).prod isOpen_Ioo
  have h1_Iτ : (1 : ℝ) ∈ I_τ := ⟨by linarith [hM'_ge], by linarith [hM'_ge]⟩
  have hR_D0 : ∀ x ∈ B_open, ∀ τ ∈ I_τ, ∀ w : E,
      fderiv ℝ R ((x, x), τ) ((0, w), 0) = 0 :=
    glerp_coord_deriv_y_diag hS₀_open hΩ_open Metric.isOpen_ball hBopen_S₀ h1_Iτ
      hL_cd hL_diag hH_cd hH_L_eq hGW_eq rfl hR_Wopen hWopen_open
  let K_R_sub : (B_closed ×ˢ B_closed) ×ˢ Set.Icc (-M) M ⊆ W_open := fun z hz ↦
    ⟨⟨hB_sub_Bopen hz.1.1, hB_sub_Bopen hz.1.2⟩, hIcc_Iτ hz.2⟩
  refine ⟨ρ, hρ_pos, hBclosed_S₀, hmem_Ω, hG_Wopen.mono K_R_sub, hR_Wopen.mono K_R_sub,
    hdiag_val, ?_⟩
  exact iter_deriv_remainder_bound Metric.isOpen_ball isOpen_Ioo (convex_closedBall _ _)
    hB_sub_Bopen hIcc_Iτ (isCompact_closedBall _ _) isCompact_Icc
    ⟨pE₀, Metric.mem_closedBall_self hρ_pos.le⟩ ⟨0, by linarith, by linarith⟩
    hR_Wopen hR_diag_open hR_D0

/-- **General local coordinate expansion of `GLERP`**: around any $p_0 \in U$ in any smooth
coordinate chart $\phi : U \to \mathbb{R}^{r(m - r)}$, on a small closed ball
$\overline{B}(\phi(p_0), \rho)$ and bounded parameter interval $[-M, M]$,
$\mathrm{GLERP}(\phi^{-1}(x), \phi^{-1}(y); \tau)$ remains in $U$, has $C^\infty$ coordinate
representation $G(x, y; \tau) = (1 - \tau) x + \tau y + \mathcal{R}(x, y; \tau)$, and
satisfies $\|\partial_\tau^q \mathcal{R}(x, y; \tau)\| \le C_q \|x - y\|^2$ for every
$q \in \mathbb{N}$. -/
theorem glerp_coord_expansion {r m : ℕ} {U : Set (Grassmannian r m)}
    (φ : SmoothCoordChart r m U) {p₀ : Grassmannian r m} (hp₀ : p₀ ∈ U) (M : ℝ) (hM : 0 ≤ M) :
    let E := GrassmannModelSpace r m
    ∃ ρ > 0, Metric.closedBall (φ p₀) ρ ⊆ φ.toOpenPartialHomeomorph.target ∧
      (∀ x ∈ Metric.closedBall (φ p₀) ρ, ∀ y ∈ Metric.closedBall (φ p₀) ρ,
        dist (φ.toOpenPartialHomeomorph.symm x) (φ.toOpenPartialHomeomorph.symm y) <
          Real.pi / 2) ∧
      (∀ x ∈ Metric.closedBall (φ p₀) ρ, ∀ y ∈ Metric.closedBall (φ p₀) ρ,
        ∀ τ ∈ Set.Icc (-M) M,
          glerp (φ.toOpenPartialHomeomorph.symm x) (φ.toOpenPartialHomeomorph.symm y) τ ∈ U) ∧
      let G : (E × E) × ℝ → E := fun z ↦
        φ (glerp (φ.toOpenPartialHomeomorph.symm z.1.1)
          (φ.toOpenPartialHomeomorph.symm z.1.2) z.2)
      let R : (E × E) × ℝ → E := fun z ↦ G z - ((1 - z.2) • z.1.1 + z.2 • z.1.2)
      ContDiffOn ℝ ∞ G
        ((Metric.closedBall (φ p₀) ρ ×ˢ Metric.closedBall (φ p₀) ρ) ×ˢ Set.Icc (-M) M) ∧
      ContDiffOn ℝ ∞ R
        ((Metric.closedBall (φ p₀) ρ ×ˢ Metric.closedBall (φ p₀) ρ) ×ˢ Set.Icc (-M) M) ∧
      (∀ x ∈ Metric.closedBall (φ p₀) ρ, ∀ τ : ℝ, R ((x, x), τ) = 0) ∧
      (∀ q : ℕ, ∃ C_q ≥ 0,
        ∀ x ∈ Metric.closedBall (φ p₀) ρ, ∀ y ∈ Metric.closedBall (φ p₀) ρ,
          ∀ τ ∈ Set.Icc (-M) M,
            ‖iteratedDeriv q (fun t ↦ R ((x, y), t)) τ‖ ≤ C_q * ‖x - y‖ ^ 2) := by
  obtain ⟨S₀, Ω_φ, L_φ, H_φ, hS₀_open, hΩ_open, hφp₀_S₀, hS₀_target, hS₀_dist, hL_cd, hL_diag,
    hH_cd, hH_L_eq, hH_smul_eq⟩ := glerp_coord_chart_bridge φ hp₀
  let G : (GrassmannModelSpace r m × GrassmannModelSpace r m) × ℝ → GrassmannModelSpace r m :=
    fun z ↦ φ (glerp (φ.toOpenPartialHomeomorph.symm z.1.1)
      (φ.toOpenPartialHomeomorph.symm z.1.2) z.2)
  have hG_eq : ∀ u ∈ S₀, ∀ v ∈ S₀, ∀ τ : ℝ, (u, τ • L_φ (u, v)) ∈ Ω_φ →
      G ((u, v), τ) = H_φ (u, τ • L_φ (u, v)) := fun u hu v hv τ hmem ↦
    (hH_smul_eq u hu v hv τ hmem).1.symm
  have hG_diag : ∀ x ∈ S₀, ∀ τ : ℝ, G ((x, x), τ) = x := fun x hx τ ↦ by
    dsimp only [G]
    rw [glerp_self, φ.right_inv (hS₀_target hx)]
  obtain ⟨ρ, hρ_pos, hB_S₀, hmem_Ω, hG_cd, hR_cd, hdiag, hrem⟩ :=
    glerp_coord_expansion_abstract (φ p₀) M hM S₀ Ω_φ L_φ H_φ G hS₀_open hΩ_open hφp₀_S₀
      hL_cd hL_diag hH_cd hH_L_eq hG_eq hG_diag
  refine ⟨ρ, hρ_pos, fun x hx ↦ hS₀_target (hB_S₀ hx),
    fun x hx y hy ↦ hS₀_dist x (hB_S₀ hx) y (hB_S₀ hy),
    fun x hx y hy τ hτ ↦ (hH_smul_eq x (hB_S₀ hx) y (hB_S₀ hy) τ (hmem_Ω x hx y hy τ hτ)).2,
    hG_cd, hR_cd, hdiag, hrem⟩

/-- **Local coordinate expansion of `GLERP`**: around any $p_0 \in \mathrm{Gr}(r, m)$, in
`c = chartAt p₀` on a small closed ball $\overline{B}(c(p_0), \rho)$ and for bounded parameters
$\lambda \in [-M, M]$,
$G(x, y; \lambda) = (1 - \lambda) x + \lambda y + \mathcal{R}(x, y; \lambda)$ is $C^\infty$
with $\|\partial_\lambda^q \mathcal{R}(x, y; \lambda)\| \le C_q \|x - y\|^2$ for every
$q \in \mathbb{N}$. -/
theorem glerp_chart_expansion {r m : ℕ} (p₀ : Grassmannian r m) (M : ℝ) (hM : 0 ≤ M) :
    let c := chartAt (GrassmannModelSpace r m) p₀
    ∃ ρ > 0, Metric.closedBall (c p₀) ρ ⊆ c.target ∧
      (∀ x ∈ Metric.closedBall (c p₀) ρ, ∀ y ∈ Metric.closedBall (c p₀) ρ,
        dist (c.symm x) (c.symm y) < Real.pi / 2) ∧
      let G : (GrassmannModelSpace r m × GrassmannModelSpace r m) × ℝ →
          GrassmannModelSpace r m := fun z ↦ c (glerp (c.symm z.1.1) (c.symm z.1.2) z.2)
      let R : (GrassmannModelSpace r m × GrassmannModelSpace r m) × ℝ →
          GrassmannModelSpace r m := fun z ↦ G z - ((1 - z.2) • z.1.1 + z.2 • z.1.2)
      ContDiffOn ℝ ∞ G
        ((Metric.closedBall (c p₀) ρ ×ˢ Metric.closedBall (c p₀) ρ) ×ˢ Set.Icc (-M) M) ∧
      ContDiffOn ℝ ∞ R
        ((Metric.closedBall (c p₀) ρ ×ˢ Metric.closedBall (c p₀) ρ) ×ˢ Set.Icc (-M) M) ∧
      (∀ x ∈ Metric.closedBall (c p₀) ρ, ∀ τ : ℝ, R ((x, x), τ) = 0) ∧
      (∀ q : ℕ, ∃ C_q ≥ 0,
        ∀ x ∈ Metric.closedBall (c p₀) ρ, ∀ y ∈ Metric.closedBall (c p₀) ρ,
          ∀ τ ∈ Set.Icc (-M) M,
            ‖iteratedDeriv q (fun t ↦ R ((x, y), t)) τ‖ ≤ C_q * ‖x - y‖ ^ 2) := by
  obtain ⟨ρ, hρ, hsub, hdist, _, hG, hR, hdiag, hrem⟩ :=
    glerp_coord_expansion (SmoothCoordChart.ofChartAt p₀) (mem_chart_source _ p₀) M hM
  simp only [SmoothCoordChart.ofChartAt_toOpenPartialHomeomorph] at hsub hdist hG hR hdiag hrem
  exact ⟨ρ, hρ, hsub, hdist, hG, hR, hdiag, hrem⟩

/-- **Normal-coordinate expansion of `GLERP`**: around any basepoint $q \in \mathrm{Gr}(r, m)$
and for any bounded parameter range $\lambda \in [-M, M]$ ($M \ge 0$), there exist a radius
$\rho_q > 0$ and constant $C \ge 0$ such that for all $u, v \in B(0, \rho_q) \subseteq
T_q\mathrm{Gr}(r, m)$ and $\lambda \in [-M, M]$,
$$\mathrm{Log}_q\bigl(\mathrm{GLERP}(\mathrm{Exp}_q u, \mathrm{Exp}_q v; \lambda)\bigr)
= (1 - \lambda) u + \lambda v + \mathcal{R}(u, v; \lambda),$$
with $\|\mathcal{R}(u, v; \lambda)\| \le C \|u - v\|^2 \le C (\|u\| + \|v\|)^2$. -/
theorem glerp_normal_coord_expansion {r m : ℕ} (q : Grassmannian r m) (M : ℝ) (hM : 0 ≤ M) :
    ∃ ρ_q > 0, ρ_q ≤ Real.pi / 2 ∧
      ∃ C ≥ 0, ∀ u ∈ Metric.ball (0 : TangentSpace (GrassmannModel r m) q) ρ_q,
        ∀ v ∈ Metric.ball (0 : TangentSpace (GrassmannModel r m) q) ρ_q,
          ∀ τ ∈ Set.Icc (-M) M,
            let R_val := grassmannLog q (glerp (grassmannExp q u) (grassmannExp q v) τ) -
              ((1 - τ) • u + τ • v)
            ‖R_val‖ ≤ C * ‖u - v‖ ^ 2 ∧ ‖R_val‖ ≤ C * (‖u‖ + ‖v‖) ^ 2 := by
  let I_gr := GrassmannModel r m
  let M_gr := Grassmannian r m
  let E := GrassmannModelSpace r m
  have : IsContinuousRiemannianBundle E (fun x : M_gr ↦ TangentSpace I_gr x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I_gr) (n := ∞)
  obtain ⟨r₀, hr₀, hdom⟩ := TauCeti.Manifold.exists_isNormalDomain_ball (I := I_gr) (M := M_gr) q
  let r₁ := min r₀ (Real.pi / 2)
  have hr₁ : 0 < r₁ := lt_min hr₀ (by positivity)
  have hr₁_pi : r₁ ≤ Real.pi / 2 := min_le_right _ _
  have hdom₁ : TauCeti.Manifold.IsNormalDomain I_gr M_gr q (Metric.ball 0 r₁) :=
    hdom.ball (Metric.ball_subset_ball (min_le_left _ _)) hr₁
  let φ := SmoothCoordChart.ofNormalDomain hdom₁
  have hq_mem : q ∈ TauCeti.Manifold.riemannianExp I_gr M_gr q '' Metric.ball 0 r₁ :=
    hdom₁.self_mem_image
  obtain ⟨ρ, hρ, _, _, hglerp_U, _, _, _, hrem⟩ :=
    glerp_coord_expansion φ hq_mem M hM
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := hrem 0
  let triv := trivializationAt E (TangentSpace I_gr) q
  have htriv : q ∈ triv.baseSet := mem_baseSet_trivializationAt E (TangentSpace I_gr) q
  let L : TangentSpace I_gr q ≃L[ℝ] E := triv.continuousLinearEquivAt ℝ q htriv
  let L_clm : TangentSpace I_gr q →L[ℝ] E := L
  let Linv_clm : E →L[ℝ] TangentSpace I_gr q := L.symm
  let ρ_q := min r₁ (ρ / (‖L_clm‖ + 1))
  have hρ_q_pos : 0 < ρ_q := lt_min hr₁ (div_pos hρ (by positivity))
  have hρ_q_le_r1 : ρ_q ≤ r₁ := min_le_left _ _
  have hφ_q : φ q = 0 := by
    rw [SmoothCoordChart.ofNormalDomain_apply hdom₁ q]
    change L (TauCeti.Manifold.riemannianLog I_gr M_gr q (Metric.ball 0 r₁) q) = 0
    rw [hdom₁.riemannianLog_self, L.map_zero]
  let C : ℝ := ‖Linv_clm‖ * C₀ * ‖L_clm‖ ^ 2
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨ρ_q, hρ_q_pos, hρ_q_le_r1.trans hr₁_pi, C, hC_nn, fun u hu v hv τ hτ ↦ ?_⟩
  have hu_ball : u ∈ Metric.ball (0 : TangentSpace I_gr q) r₁ :=
    Metric.ball_subset_ball hρ_q_le_r1 hu
  have hv_ball : v ∈ Metric.ball (0 : TangentSpace I_gr q) r₁ :=
    Metric.ball_subset_ball hρ_q_le_r1 hv
  have hLu_mem : L u ∈ Metric.closedBall (φ q) ρ := by
    rw [hφ_q, mem_closedBall_zero_iff]
    have h1 := L_clm.le_opNorm u
    have h2 : ‖u‖ ≤ ρ / (‖L_clm‖ + 1) := (mem_ball_zero_iff.1 hu).le.trans (min_le_right _ _)
    have h3 : ‖L_clm‖ * (ρ / (‖L_clm‖ + 1)) ≤ ρ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg L_clm, hρ]
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans h3)
  have hLv_mem : L v ∈ Metric.closedBall (φ q) ρ := by
    rw [hφ_q, mem_closedBall_zero_iff]
    have h1 := L_clm.le_opNorm v
    have h2 : ‖v‖ ≤ ρ / (‖L_clm‖ + 1) := (mem_ball_zero_iff.1 hv).le.trans (min_le_right _ _)
    have h3 : ‖L_clm‖ * (ρ / (‖L_clm‖ + 1)) ≤ ρ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg L_clm, hρ]
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans h3)
  have hsymm_u : φ.toOpenPartialHomeomorph.symm (L u) = grassmannExp q u := by
    rw [SmoothCoordChart.ofNormalDomain_symm_apply hdom₁ (L u)]
    change TauCeti.Manifold.riemannianExp I_gr M_gr q (L.symm (L u)) = grassmannExp q u
    rw [L.symm_apply_apply, grassmannExp_eq_riemannianExp]
  have hsymm_v : φ.toOpenPartialHomeomorph.symm (L v) = grassmannExp q v := by
    rw [SmoothCoordChart.ofNormalDomain_symm_apply hdom₁ (L v)]
    change TauCeti.Manifold.riemannianExp I_gr M_gr q (L.symm (L v)) = grassmannExp q v
    rw [L.symm_apply_apply, grassmannExp_eq_riemannianExp]
  have hgl_mem : glerp (grassmannExp q u) (grassmannExp q v) τ ∈
      TauCeti.Manifold.riemannianExp I_gr M_gr q '' Metric.ball 0 r₁ := by
    rw [← hsymm_u, ← hsymm_v]
    exact hglerp_U (L u) hLu_mem (L v) hLv_mem τ hτ
  have hgl_norm :
      ‖TauCeti.Manifold.riemannianLog I_gr M_gr q (Metric.ball 0 r₁)
        (glerp (grassmannExp q u) (grassmannExp q v) τ)‖ < Real.pi / 2 :=
    (mem_ball_zero_iff.1 (TauCeti.Manifold.riemannianLog_mem hgl_mem)).trans_le hr₁_pi
  have hlog_gl : grassmannLog q (glerp (grassmannExp q u) (grassmannExp q v) τ) =
      Linv_clm (φ (glerp (φ.toOpenPartialHomeomorph.symm (L u))
        (φ.toOpenPartialHomeomorph.symm (L v)) τ)) := by
    rw [grassmannLog_eq_riemannianLog_of_norm_lt hgl_mem hgl_norm, hsymm_u, hsymm_v]
    change _ = Linv_clm (φ (glerp (grassmannExp q u) (grassmannExp q v) τ))
    rw [SmoothCoordChart.ofNormalDomain_apply hdom₁ _]
    change _ = L.symm (L (TauCeti.Manifold.riemannianLog I_gr M_gr q (Metric.ball 0 r₁)
      (glerp (grassmannExp q u) (grassmannExp q v) τ)))
    rw [L.symm_apply_apply]
  have haff_eq : (1 - τ) • u + τ • v = Linv_clm ((1 - τ) • L u + τ • L v) := by
    rw [map_add, map_smul, map_smul]
    change (1 - τ) • u + τ • v = (1 - τ) • L.symm (L u) + τ • L.symm (L v)
    simp only [L.symm_apply_apply]
  have hR_eq : grassmannLog q (glerp (grassmannExp q u) (grassmannExp q v) τ) -
      ((1 - τ) • u + τ • v) =
      Linv_clm (φ (glerp (φ.toOpenPartialHomeomorph.symm (L u))
        (φ.toOpenPartialHomeomorph.symm (L v)) τ) - ((1 - τ) • L u + τ • L v)) := by
    rw [hlog_gl, haff_eq, ← map_sub]
  have h0_bound := hC₀ (L u) hLu_mem (L v) hLv_mem τ hτ
  simp only [iteratedDeriv_zero] at h0_bound
  have hnorm_uv : ‖L u - L v‖ ^ 2 ≤ (‖L_clm‖ * ‖u - v‖) ^ 2 := by
    have : ‖L u - L v‖ ≤ ‖L_clm‖ * ‖u - v‖ := by
      have hsub : L u - L v = L_clm (u - v) := (L_clm.map_sub u v).symm
      rw [hsub]
      exact L_clm.le_opNorm (u - v)
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have h1 : ‖grassmannLog q (glerp (grassmannExp q u) (grassmannExp q v) τ) -
      ((1 - τ) • u + τ • v)‖ ≤ C * ‖u - v‖ ^ 2 := by
    rw [hR_eq]
    calc ‖Linv_clm (φ (glerp (φ.toOpenPartialHomeomorph.symm (L u))
          (φ.toOpenPartialHomeomorph.symm (L v)) τ) - ((1 - τ) • L u + τ • L v))‖
        ≤ ‖Linv_clm‖ * ‖φ (glerp (φ.toOpenPartialHomeomorph.symm (L u))
          (φ.toOpenPartialHomeomorph.symm (L v)) τ) - ((1 - τ) • L u + τ • L v)‖ :=
            Linv_clm.le_opNorm _
      _ ≤ ‖Linv_clm‖ * (C₀ * ‖L u - L v‖ ^ 2) := mul_le_mul_of_nonneg_left h0_bound (norm_nonneg _)
      _ ≤ ‖Linv_clm‖ * (C₀ * (‖L_clm‖ * ‖u - v‖) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_uv hC₀_nn)
              (norm_nonneg Linv_clm)
      _ = C * ‖u - v‖ ^ 2 := by dsimp only [C]; ring
  refine ⟨h1, h1.trans (mul_le_mul_of_nonneg_left ?_ hC_nn)⟩
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2

end Papers.arxiv_2606_16463
