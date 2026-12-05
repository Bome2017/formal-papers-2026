module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Boarotto, "Strong Legendre
   regularity and short-time analysis of abnormal curves", arXiv:2610.10813,
   https://arxiv.org/abs/2610.10813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10813.ReducedHessian
public import Papers.arxiv_2610_10813.LocalizationDefect
public import Papers.arxiv_2610_10813.Simplices
public import Papers.arxiv_2610_10813.ThirdOrderTerms

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Third-Order Expansion Along the Abnormal Direction (`arXiv:2610.10813`)

Formalization of Lemma `lem:cubicremainder` from Section 5.1 of Boarotto
(*Strong Legendre regularity and short-time analysis of abnormal curves*, `arXiv:2610.10813`),
using standard Lean axioms.

## Main declarations

* `perturbationVectorField`: integrated perturbation field `W_v(z) = ∫₀ᵗ Z^τ(z) dτ`.
* `secondOrderChartTerm`: second-order chart operator term `S^t(v)`.
* `cubicRemainderTerm`: third-order simplex remainder `R^t(v)`.
* `cubic_remainder_expansion`: exact third-order expansion and remainder/second-order estimates
  uniform in `t ∈ (0, A.t₀]` and admissible `v`.

## Source correspondence

* `Legendre_paper.tex`: Section 5.1.
-/

noncomputable section

namespace Papers.arxiv_2610_10813

open AdaptedNormalization Bundle Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Manifold NNReal Topology

public section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x} {q₀ : M}
  {u : ℝ → EuclideanSpace ℝ (Fin d)} {q : ℝ → M}
  {lam : ℝ → TauCeti.CotangentBundle I M} {c : ℝ}

/-! ### Third-order cubic remainder estimate (`|R^t(v)|`) and main expansion -/

private def cubicIterField (A : AdaptedNormalization X q₀ u q lam c) (k j i : Fin d)
    (s₃ s₂ s₁ : ℝ) (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  vfApply (fun w ↦ H_joint A k (s₃, w))
    (vfApply (fun w ↦ H_joint A j (s₂, w)) (fun w ↦ H_joint A i (s₁, w))) z

private lemma contDiffOn_cubicIterField (A : AdaptedNormalization X q₀ u q lam c)
    (k j i : Fin d) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
      cubicIterField A k j i p.1.1 p.1.2.1 p.1.2.2 p.2)
      ((A.U_t ×ˢ A.U_t ×ˢ A.U_t) ×ˢ A.U_B) := by
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let Q := (A.U_t ×ˢ A.U_t ×ˢ A.U_t) ×ˢ A.U_B
  have hQ_open : IsOpen Q := (A.hUt_open.prod (A.hUt_open.prod A.hUt_open)).prod A.hUB_open
  have hU_open : IsOpen (A.U_t ×ˢ A.U_B) := A.hUt_open.prod A.hUB_open
  let DHi : ℝ × F_κ → (F_κ →L[ℝ] F_κ) := fun p ↦
    (fderiv ℝ (H_joint A i) p).comp (ContinuousLinearMap.inr ℝ ℝ F_κ)
  have hDHi_cd : ContDiffOn ℝ ∞ DHi (A.U_t ×ˢ A.U_B) :=
    ((ContinuousLinearMap.compL ℝ F_κ (ℝ × F_κ) F_κ).flip
      (ContinuousLinearMap.inr ℝ ℝ F_κ)).contDiff.comp_contDiffOn
      ((contDiffOn_H_joint' A i).fderiv_of_isOpen hU_open le_rfl)
  let G₁ : (ℝ × ℝ × ℝ) × F_κ → F_κ := fun p ↦
    DHi (p.1.2.2, p.2) (H_joint A j (p.1.2.1, p.2))
  have hG₁_cd : ContDiffOn ℝ ∞ G₁ Q :=
    (hDHi_cd.comp (((contDiff_snd.comp (contDiff_snd.comp
      (contDiff_fst (𝕜 := ℝ) (E := ℝ × ℝ × ℝ) (F := F_κ)))).prodMk
      contDiff_snd).contDiffOn (s := Q)) fun _ hp ↦ ⟨hp.1.2.2, hp.2⟩).clm_apply
      ((contDiffOn_H_joint' A j).comp
        (((contDiff_fst.comp (contDiff_snd.comp
          (contDiff_fst (𝕜 := ℝ) (E := ℝ × ℝ × ℝ) (F := F_κ)))).prodMk
          contDiff_snd).contDiffOn (s := Q))
        fun _ hp ↦ ⟨hp.1.2.1, hp.2⟩)
  have hG₁_eq : ∀ p ∈ Q,
      vfApply (fun w ↦ H_joint A j (p.1.2.1, w)) (fun w ↦ H_joint A i (p.1.2.2, w)) p.2 = G₁ p :=
    fun p hp ↦ by
      rw [vfApply_apply]
      have hdiff : DifferentiableAt ℝ (H_joint A i) (p.1.2.2, p.2) :=
        ((contDiffOn_H_joint' A i).contDiffAt
          (hU_open.mem_nhds ⟨hp.1.2.2, hp.2⟩)).differentiableAt (by simp)
      have hcomp := hdiff.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1.2.2 p.2)
      exact (hcomp.fderiv ▸ rfl :
        fderiv ℝ (fun y ↦ H_joint A i (p.1.2.2, y)) p.2 (H_joint A j (p.1.2.1, p.2)) = G₁ p)
  let DG₁ : (ℝ × ℝ × ℝ) × F_κ → (F_κ →L[ℝ] F_κ) := fun p ↦
    (fderiv ℝ G₁ p).comp ((0 : F_κ →L[ℝ] (ℝ × ℝ × ℝ)).prod (ContinuousLinearMap.id ℝ F_κ))
  have hDG₁_cd : ContDiffOn ℝ ∞ DG₁ Q :=
    ((ContinuousLinearMap.compL ℝ F_κ ((ℝ × ℝ × ℝ) × F_κ) F_κ).flip
      ((0 : F_κ →L[ℝ] (ℝ × ℝ × ℝ)).prod
        (ContinuousLinearMap.id ℝ F_κ))).contDiff.comp_contDiffOn
      (hG₁_cd.fderiv_of_isOpen hQ_open le_rfl)
  let G₂ : (ℝ × ℝ × ℝ) × F_κ → F_κ := fun p ↦ DG₁ p (H_joint A k (p.1.1, p.2))
  have hG₂_cd : ContDiffOn ℝ ∞ G₂ Q :=
    hDG₁_cd.clm_apply ((contDiffOn_H_joint' A k).comp
      ((contDiff_fst.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ × ℝ × ℝ) (F := F_κ))).prodMk
        contDiff_snd).contDiffOn
      fun _ hp ↦ ⟨hp.1.1, hp.2⟩)
  refine hG₂_cd.congr fun p hp ↦ ?_
  dsimp only [cubicIterField]
  rw [vfApply_apply]
  have h_eq_slice : (fun w ↦ vfApply (fun z ↦ H_joint A j (p.1.2.1, z))
      (fun z ↦ H_joint A i (p.1.2.2, z)) w) =ᶠ[𝓝 p.2] fun w ↦ G₁ (p.1, w) :=
    Eventually.mono (A.hUB_open.mem_nhds hp.2) fun w hw ↦ hG₁_eq (p.1, w) ⟨hp.1, hw⟩
  rw [h_eq_slice.fderiv_eq]
  have hdiff : DifferentiableAt ℝ G₁ p :=
    (hG₁_cd.contDiffAt (hQ_open.mem_nhds hp)).differentiableAt (by simp)
  have hmap : HasFDerivAt (fun w : F_κ ↦ (p.1, w))
      ((0 : F_κ →L[ℝ] (ℝ × ℝ × ℝ)).prod (ContinuousLinearMap.id ℝ F_κ)) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hcomp := hdiff.hasFDerivAt.comp p.2 hmap
  exact (hcomp.fderiv ▸ rfl :
    fderiv ℝ (fun w : F_κ ↦ G₁ (p.1, w)) p.2 (H_joint A k (p.1.1, p.2)) = G₂ p)

private lemma exists_cubicIterField_bounds (A : AdaptedNormalization X q₀ u q lam c) :
    ∃ Λ_C > 0, ∀ k j i : Fin d, ∀ t ∈ Icc 0 A.t₀, ∀ τ₁ ∈ Icc 0 t, ∀ τ₂ ∈ Icc 0 t,
      ∀ τ₃ ∈ Icc 0 t, ∀ z ∈ adaptedBaseChart I q₀ '' closure A.O₁,
        |A.chartCovector t (cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) z)| ≤ Λ_C ∧
        ‖fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
          A.chartCovector t (cubicIterField A k j i (p.1 - t) (τ₂ - t) (τ₁ - t) p.2)) (τ₃, z)‖ ≤
          Λ_C := by
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let K_img : Set F_κ := adaptedBaseChart I q₀ '' closure A.O₁
  have hκ_cont : ContinuousOn (adaptedBaseChart I q₀) (closure A.O₁) := by
    rw [adaptedBaseChart_def]
    exact (modelChartEquiv E).continuous.comp_continuousOn
      ((continuousOn_extChartAt q₀).mono (A.hO₁_sub.trans A.hO_src))
  let I_s := Icc (-2 * A.t₀) (2 * A.t₀)
  let K_prod := (I_s ×ˢ I_s ×ˢ I_s) ×ˢ K_img
  have hK_compact : IsCompact K_prod :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
      (A.hK₁_compact.image_of_continuousOn hκ_cont)
  have hK_sub : K_prod ⊆ (A.U_t ×ˢ A.U_t ×ˢ A.U_t) ×ˢ A.U_B :=
    prod_mono (prod_mono A.hUt_sub (prod_mono A.hUt_sub A.hUt_sub))
      (hκ_cont.image_closure.trans A.hUB_sub)
  have hQ_open : IsOpen ((A.U_t ×ˢ A.U_t ×ˢ A.U_t) ×ˢ A.U_B) :=
    (A.hUt_open.prod (A.hUt_open.prod A.hUt_open)).prod A.hUB_open
  let L_in : (ℝ × F_κ) →L[ℝ] ((ℝ × ℝ × ℝ) × F_κ) :=
    ((ContinuousLinearMap.fst ℝ ℝ F_κ).prod (0 : (ℝ × F_κ) →L[ℝ] (ℝ × ℝ))).prod
      (ContinuousLinearMap.snd ℝ ℝ F_κ)
  let D_s : Fin d → Fin d → Fin d →
      ((ℝ × ℝ × ℝ) × F_κ) → ((ℝ × F_κ) →L[ℝ] F_κ) := fun k j i p ↦
    (fderiv ℝ (fun q : (ℝ × ℝ × ℝ) × F_κ ↦
      cubicIterField A k j i q.1.1 q.1.2.1 q.1.2.2 q.2) p).comp L_in
  choose B₀ hB₀ using fun k j i : Fin d ↦ hK_compact.exists_bound_of_continuousOn
    (((contDiffOn_cubicIterField A k j i).continuousOn).mono hK_sub)
  choose B₁ hB₁ using fun k j i : Fin d ↦ by
    have hcd := ((contDiffOn_cubicIterField A k j i).continuousOn_fderiv_of_isOpen hQ_open
      (by simp))
    have hcomp := (((ContinuousLinearMap.compL ℝ (ℝ × F_κ) ((ℝ × ℝ × ℝ) × F_κ) F_κ).flip
      L_in).continuous.continuousOn.comp hcd (mapsTo_univ _ _))
    exact hK_compact.exists_bound_of_continuousOn (hcomp.mono hK_sub)
  let M₀ : ℝ := ∑ k : Fin d, ∑ j : Fin d, ∑ i : Fin d,
    (max (B₀ k j i) 0 + max (B₁ k j i) 0)
  let Λ_C : ℝ := A.C_ell * (1 + M₀)
  refine ⟨Λ_C, mul_pos A.hC_ell_pos (by positivity),
    fun k j i t ht τ₁ hτ₁ τ₂ hτ₂ τ₃ hτ₃ z hz ↦ ?_⟩
  have hp_mem : ((τ₃ - t, τ₂ - t, τ₁ - t), z) ∈ K_prod :=
    ⟨⟨shifted_time_mem_Icc' A ht hτ₃, shifted_time_mem_Icc' A ht hτ₂,
      shifted_time_mem_Icc' A ht hτ₁⟩, hz⟩
  have h_sum_tri : ∀ (f : Fin d → Fin d → Fin d → ℝ), (∀ k' j' i', 0 ≤ f k' j' i') →
      f k j i ≤ ∑ k' : Fin d, ∑ j' : Fin d, ∑ i' : Fin d, f k' j' i' := fun f hf ↦
    (Finset.single_le_sum (fun i' _ ↦ hf k j i') (Finset.mem_univ i)).trans <|
    (Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun i' _ ↦ hf k j' i')
      (Finset.mem_univ j)).trans <|
    Finset.single_le_sum (fun k' _ ↦ Finset.sum_nonneg fun j' _ ↦
      Finset.sum_nonneg fun i' _ ↦ hf k' j' i') (Finset.mem_univ k)
  have hb0_le : ‖cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) z‖ ≤ 1 + M₀ := by
    have h1 := (hB₀ k j i _ hp_mem).trans (le_max_left (B₀ k j i) 0)
    have h2 : max (B₀ k j i) 0 ≤ M₀ :=
      (le_add_of_nonneg_right (le_max_right _ _)).trans
        (h_sum_tri (fun k' j' i' ↦ max (B₀ k' j' i') 0 + max (B₁ k' j' i') 0)
          fun _ _ _ ↦ add_nonneg (le_max_right _ _) (le_max_right _ _))
    linarith
  have hb1_le : ‖D_s k j i ((τ₃ - t, τ₂ - t, τ₁ - t), z)‖ ≤ 1 + M₀ := by
    have h1 : ‖D_s k j i ((τ₃ - t, τ₂ - t, τ₁ - t), z)‖ ≤ B₁ k j i := hB₁ k j i _ hp_mem
    have h2 : max (B₁ k j i) 0 ≤ M₀ :=
      (le_add_of_nonneg_left (le_max_right _ _)).trans
        (h_sum_tri (fun k' j' i' ↦ max (B₀ k' j' i') 0 + max (B₁ k' j' i') 0)
          fun _ _ _ ↦ add_nonneg (le_max_right _ _) (le_max_right _ _))
    linarith [le_max_left (B₁ k j i) 0]
  refine ⟨?_, ?_⟩
  · calc |A.chartCovector t (cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) z)|
      _ ≤ ‖A.chartCovector t‖ * ‖cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) z‖ :=
          (A.chartCovector t).le_opNorm _
      _ ≤ A.C_ell * (1 + M₀) :=
          mul_le_mul (A.hC_ell_bnd t ht) hb0_le (norm_nonneg _) A.hC_ell_pos.le
  · have hdiff : DifferentiableAt ℝ (fun q : (ℝ × ℝ × ℝ) × F_κ ↦
        cubicIterField A k j i q.1.1 q.1.2.1 q.1.2.2 q.2) ((τ₃ - t, τ₂ - t, τ₁ - t), z) :=
      ((contDiffOn_cubicIterField A k j i).contDiffAt
        (hQ_open.mem_nhds (hK_sub hp_mem))).differentiableAt (by simp)
    have hmap : HasFDerivAt (fun p : ℝ × F_κ ↦ ((p.1 - t, τ₂ - t, τ₁ - t), p.2)) L_in (τ₃, z) :=
      (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := F_κ)).sub_const t).prodMk
        (hasFDerivAt_const (τ₂ - t, τ₁ - t) (τ₃, z))).prodMk
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := F_κ))
    have hcomp1 := hdiff.hasFDerivAt.comp (τ₃, z) hmap
    have hcomp2 := (A.chartCovector t).hasFDerivAt.comp (τ₃, z) hcomp1
    have hfd_eq : fderiv ℝ (fun p : ℝ × F_κ ↦
        A.chartCovector t (cubicIterField A k j i (p.1 - t) (τ₂ - t) (τ₁ - t) p.2)) (τ₃, z) =
        (A.chartCovector t).comp (D_s k j i ((τ₃ - t, τ₂ - t, τ₁ - t), z)) := by
      simpa only [Function.comp_def] using hcomp2.fderiv
    rw [hfd_eq]
    calc ‖(A.chartCovector t).comp (D_s k j i ((τ₃ - t, τ₂ - t, τ₁ - t), z))‖
      _ ≤ ‖A.chartCovector t‖ * ‖D_s k j i ((τ₃ - t, τ₂ - t, τ₁ - t), z)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ A.C_ell * (1 + M₀) :=
          mul_le_mul (A.hC_ell_bnd t ht) hb1_le (norm_nonneg _) A.hC_ell_pos.le

private lemma cubicIterField_expand_at (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht_icc : t ∈ Icc 0 A.t₀) (v : ℝ → EuclideanSpace ℝ (Fin d))
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ A.U_B)
    {τ₃ τ₂ τ₁ : ℝ} (hτ₂ : τ₂ ∈ Icc 0 t) (hτ₁ : τ₁ ∈ Icc 0 t) :
    let Z : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      fun τ w ↦ ∑ i : Fin d, v τ i • H_joint A i (τ - t, w)
    vfApply (Z τ₃) (vfApply (Z τ₂) (Z τ₁)) z =
      ∑ k : Fin d, ∑ j : Fin d, ∑ i : Fin d,
        (v τ₃ k * v τ₂ j * v τ₁ i) •
          cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) z := by
  intro Z
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hU_open : IsOpen (A.U_t ×ˢ A.U_B) := A.hUt_open.prod A.hUB_open
  dsimp only [Z, cubicIterField]
  rw [vfApply_sum_left]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h_in_eq : (fun w ↦ vfApply (fun y ↦ ∑ j : Fin d, v τ₂ j • H_joint A j (τ₂ - t, y))
      (fun y ↦ ∑ i : Fin d, v τ₁ i • H_joint A i (τ₁ - t, y)) w) =ᶠ[𝓝 z]
      fun w ↦ ∑ j : Fin d, ∑ i : Fin d, (v τ₂ j * v τ₁ i) •
        vfApply (fun y ↦ H_joint A j (τ₂ - t, y)) (fun y ↦ H_joint A i (τ₁ - t, y)) w := by
    filter_upwards [A.hUB_open.mem_nhds hz] with w hw
    rw [vfApply_sum_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [vfApply_apply]
    have h_fd : fderiv ℝ (fun y ↦ ∑ i : Fin d, v τ₁ i • H_joint A i (τ₁ - t, y)) w =
        ∑ i : Fin d, v τ₁ i • fderiv ℝ (fun y ↦ H_joint A i (τ₁ - t, y)) w := by
      refine (HasFDerivAt.fun_sum fun i _ ↦ ?_).fderiv
      have hd := (differentiableAt_transportedCoord A i ht_icc
        ⟨hτ₁.1, hτ₁.2.trans ht_icc.2⟩ hw).hasFDerivAt.fun_const_smul (v τ₁ i)
      have h_eq_fn : transportedCoord A i t τ₁ = fun y ↦ H_joint A i (τ₁ - t, y) :=
        funext fun y ↦ transportedCoord_apply A i t τ₁ y
      rw [h_eq_fn] at hd
      exact hd
    rw [h_fd, sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, smul_smul, vfApply_apply]
  rw [vfApply_apply, h_in_eq.fderiv_eq]
  have h_fd2 : fderiv ℝ (fun w ↦ ∑ j : Fin d, ∑ i : Fin d, (v τ₂ j * v τ₁ i) •
      vfApply (fun y ↦ H_joint A j (τ₂ - t, y))
        (fun y ↦ H_joint A i (τ₁ - t, y)) w) z =
      ∑ j : Fin d, ∑ i : Fin d, (v τ₂ j * v τ₁ i) •
        fderiv ℝ (fun w ↦ vfApply (fun y ↦ H_joint A j (τ₂ - t, y))
          (fun y ↦ H_joint A i (τ₁ - t, y)) w) z := by
    have h_term_cd : ∀ j i : Fin d, ContDiffOn ℝ ∞ (fun w ↦
        vfApply (fun y ↦ H_joint A j (τ₂ - t, y))
          (fun y ↦ H_joint A i (τ₁ - t, y)) w) A.U_B := fun j i ↦ by
      let g : F_κ → F_κ := fun w ↦
        (fderiv ℝ (H_joint A i) (τ₁ - t, w)).comp (ContinuousLinearMap.inr ℝ ℝ F_κ)
          (H_joint A j (τ₂ - t, w))
      have hg_cd : ContDiffOn ℝ ∞ g A.U_B :=
        ((((ContinuousLinearMap.compL ℝ F_κ (ℝ × F_κ) F_κ).flip
          (ContinuousLinearMap.inr ℝ ℝ F_κ)).contDiff.comp_contDiffOn
          ((contDiffOn_H_joint' A i).fderiv_of_isOpen hU_open le_rfl)).comp
          (contDiff_const.prodMk contDiff_id).contDiffOn
          fun _ hw ↦ ⟨A.hUt_sub (shifted_time_mem_Icc' A ht_icc hτ₁), hw⟩).clm_apply
          ((contDiffOn_H_joint' A j).comp (contDiff_const.prodMk contDiff_id).contDiffOn
            fun _ hw ↦ ⟨A.hUt_sub (shifted_time_mem_Icc' A ht_icc hτ₂), hw⟩)
      refine hg_cd.congr fun w hw ↦ ?_
      rw [vfApply_apply]
      have hdiff : DifferentiableAt ℝ (H_joint A i) (τ₁ - t, w) :=
        ((contDiffOn_H_joint' A i).contDiffAt (hU_open.mem_nhds
          ⟨A.hUt_sub (shifted_time_mem_Icc' A ht_icc hτ₁), hw⟩)).differentiableAt (by simp)
      have hcomp := hdiff.hasFDerivAt.comp w (hasFDerivAt_prodMk_right (τ₁ - t) w)
      exact (hcomp.fderiv ▸ rfl :
        fderiv ℝ (fun y ↦ H_joint A i (τ₁ - t, y)) w (H_joint A j (τ₂ - t, w)) = g w)
    refine (HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.fun_sum fun i _ ↦ ?_).fderiv
    exact (((h_term_cd j i).contDiffAt (A.hUB_open.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.fun_const_smul _
  rw [h_fd2, sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_smul, ← mul_assoc, vfApply_apply (fun w ↦ H_joint A k (τ₃ - t, w))]

private lemma continuousOn_cubicIterField_comp {α : Type*} [TopologicalSpace α]
    (A : AdaptedNormalization X q₀ u q lam c) {t : ℝ} (ht_icc : t ∈ Icc 0 A.t₀)
    {S : Set α} {s₃ s₂ s₁ : α → ℝ} {y : α → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hs₃ : ContinuousOn s₃ S) (hs₂ : ContinuousOn s₂ S) (hs₁ : ContinuousOn s₁ S)
    (hy : ContinuousOn y S) (hm₃ : ∀ a ∈ S, s₃ a ∈ Icc 0 t)
    (hm₂ : ∀ a ∈ S, s₂ a ∈ Icc 0 t) (hm₁ : ∀ a ∈ S, s₁ a ∈ Icc 0 t)
    (hy_UB : ∀ a ∈ S, y a ∈ A.U_B) (k j i : Fin d) :
    ContinuousOn (fun a ↦
      cubicIterField A k j i (s₃ a - t) (s₂ a - t) (s₁ a - t) (y a)) S :=
  (contDiffOn_cubicIterField A k j i).continuousOn.comp
    (((hs₃.sub continuousOn_const).prodMk
      ((hs₂.sub continuousOn_const).prodMk (hs₁.sub continuousOn_const))).prodMk hy)
    fun a ha ↦ ⟨⟨A.hUt_sub (shifted_time_mem_Icc' A ht_icc (hm₃ a ha)),
      ⟨A.hUt_sub (shifted_time_mem_Icc' A ht_icc (hm₂ a ha)),
      A.hUt_sub (shifted_time_mem_Icc' A ht_icc (hm₁ a ha))⟩⟩, hy_UB a ha⟩

private lemma cubic_inner_integral_eq (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht_icc : t ∈ Icc 0 A.t₀) {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv_int : IntegrableOn v (Icc 0 t))
    {y : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy_cont : ContinuousOn y (Icc 0 t)) (hy_UB : ∀ τ ∈ Icc 0 t, y τ ∈ A.U_B)
    {τ₂ τ₁ : ℝ} (hτ₂ : τ₂ ∈ Icc 0 t) (hτ₁ : τ₁ ∈ Icc 0 t) :
    let Z : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      fun τ z ↦ ∑ i : Fin d, v τ i • H_joint A i (τ - t, z)
    (∫ τ₃ in (0 : ℝ)..τ₂,
      A.chartCovector t (vfApply (Z τ₃) (vfApply (Z τ₂) (Z τ₁)) (y τ₃))) =
      ∑ k : Fin d, ∑ j : Fin d, ∑ i : Fin d,
        (∫ τ₃ in (0 : ℝ)..τ₂,
          A.chartCovector t (cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) (y τ₃)) *
            v τ₃ k) * v τ₂ j * v τ₁ i := by
  intro Z
  have hsub_icc : Icc 0 τ₂ ⊆ Icc 0 t := Icc_subset_Icc_right hτ₂.2
  have h_ii : ∀ k j i : Fin d, IntervalIntegrable (fun τ₃ ↦
      (A.chartCovector t (cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) (y τ₃)) *
        v τ₃ k) * v τ₂ j * v τ₁ i) volume 0 τ₂ := fun k j i ↦ by
    have hc : ContinuousOn (fun τ₃ ↦
        A.chartCovector t (cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) (y τ₃))) (Icc 0 τ₂) :=
      (A.chartCovector t).continuous.continuousOn.comp
        (continuousOn_cubicIterField_comp A ht_icc continuousOn_id continuousOn_const
          continuousOn_const (hy_cont.mono hsub_icc) (fun _ h ↦ hsub_icc h) (fun _ _ ↦ hτ₂)
          (fun _ _ ↦ hτ₁) (fun _ h ↦ hy_UB _ (hsub_icc h)) k j i)
        (mapsTo_univ _ _)
    have h1 : IntervalIntegrable (fun τ₃ ↦
        v τ₃ k • A.chartCovector t (cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) (y τ₃)))
        volume 0 τ₂ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ₂.1).mpr
        (integrableOn_smul_continuousOn ((integrableOn_coord hv_int k).mono_set hsub_icc) hc)
    have h1' : IntervalIntegrable (fun τ₃ ↦
        A.chartCovector t (cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) (y τ₃)) * v τ₃ k)
        volume 0 τ₂ :=
      h1.congr fun τ₃ _ ↦ by rw [smul_eq_mul, mul_comm]
    exact (h1'.mul_const _).mul_const _
  have h_ii_j : ∀ k j : Fin d, IntervalIntegrable (fun τ₃ ↦ ∑ i : Fin d,
      (A.chartCovector t (cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) (y τ₃)) *
        v τ₃ k) * v τ₂ j * v τ₁ i) volume 0 τ₂ := fun k j ↦ by
    have h := IntervalIntegrable.sum Finset.univ fun i _ ↦ h_ii k j i
    exact h.congr fun τ₃ _ ↦ Finset.sum_apply τ₃ Finset.univ _
  have h_ii_k : ∀ k : Fin d, IntervalIntegrable (fun τ₃ ↦ ∑ j : Fin d, ∑ i : Fin d,
      (A.chartCovector t (cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) (y τ₃)) *
        v τ₃ k) * v τ₂ j * v τ₁ i) volume 0 τ₂ := fun k ↦ by
    have h := IntervalIntegrable.sum Finset.univ fun j _ ↦ h_ii_j k j
    exact h.congr fun τ₃ _ ↦ Finset.sum_apply τ₃ Finset.univ _
  have h_congr : (∫ τ₃ in (0 : ℝ)..τ₂,
      A.chartCovector t (vfApply (Z τ₃) (vfApply (Z τ₂) (Z τ₁)) (y τ₃))) =
      ∫ τ₃ in (0 : ℝ)..τ₂, ∑ k : Fin d, ∑ j : Fin d, ∑ i : Fin d,
        (A.chartCovector t (cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) (y τ₃)) *
          v τ₃ k) * v τ₂ j * v τ₁ i :=
    intervalIntegral.integral_congr fun τ₃ hτ₃ ↦ by
      have hτ₃_t := hsub_icc (uIcc_of_le hτ₂.1 ▸ hτ₃)
      rw [cubicIterField_expand_at A ht_icc v (hy_UB τ₃ hτ₃_t) hτ₂ hτ₁, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]; ring
  rw [h_congr, intervalIntegral.integral_finsetSum fun k _ ↦ h_ii_k k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ h_ii_j k j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ h_ii k j i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]

private lemma aestronglyMeasurable_cubicPrefix (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht_icc : t ∈ Icc 0 A.t₀) {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv_int : IntegrableOn v (Icc 0 t))
    {y : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy_cont : ContinuousOn y (Icc 0 t)) (hy_UB : ∀ τ ∈ Icc 0 t, y τ ∈ A.U_B)
    (k j i : Fin d) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ∫ τ₃ in (0 : ℝ)..p.1,
      A.chartCovector t (cubicIterField A k j i (τ₃ - t) (p.1 - t) (p.2 - t) (y τ₃)) * v τ₃ k)
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  have hpr2 : μ.prod μ = volume.restrict (Ioc 0 t ×ˢ Ioc 0 t) := Measure.prod_restrict _ _
  have hpr3 : (μ.prod μ).prod μ = volume.restrict ((Ioc 0 t ×ˢ Ioc 0 t) ×ˢ Ioc 0 t) := by
    rw [hpr2, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hk := (integrableOn_coord hv_int k).mono_set Ioc_subset_Icc_self
  have h_all_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦
      A.chartCovector t (cubicIterField A k j i (q.2 - t) (q.1.1 - t) (q.1.2 - t) (y q.2)))
      ((Icc 0 t ×ˢ Icc 0 t) ×ˢ Icc 0 t) :=
    (A.chartCovector t).continuous.continuousOn.comp
      (continuousOn_cubicIterField_comp A ht_icc
        (continuousOn_snd (s := (Icc 0 t ×ˢ Icc 0 t) ×ˢ Icc 0 t))
        ((continuousOn_fst (s := Icc 0 t ×ˢ Icc 0 t)).comp
          (continuousOn_fst (s := (Icc 0 t ×ˢ Icc 0 t) ×ˢ Icc 0 t)) fun _ hq ↦ hq.1)
        ((continuousOn_snd (s := Icc 0 t ×ˢ Icc 0 t)).comp
          (continuousOn_fst (s := (Icc 0 t ×ˢ Icc 0 t) ×ˢ Icc 0 t)) fun _ hq ↦ hq.1)
        (hy_cont.comp (continuousOn_snd (s := (Icc 0 t ×ˢ Icc 0 t) ×ˢ Icc 0 t)) fun _ hq ↦ hq.2)
        (fun _ hq ↦ hq.2) (fun _ hq ↦ hq.1.1) (fun _ hq ↦ hq.1.2)
        (fun _ hq ↦ hy_UB _ hq.2) k j i)
      (mapsTo_univ _ _)
  obtain ⟨M, hM⟩ :=
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).exists_bound_of_continuousOn h_all_cont
  have h_ind_int : Integrable ({q : (ℝ × ℝ) × ℝ | q.2 ≤ q.1.1}.indicator (fun q ↦
      A.chartCovector t (cubicIterField A k j i (q.2 - t) (q.1.1 - t) (q.1.2 - t) (y q.2)) *
        v q.2 k)) ((μ.prod μ).prod μ) := by
    refine Integrable.indicator ?_
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
    have h_const : Integrable (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (μ.prod μ) := integrable_const 1
    rw [hpr3]
    refine (hpr3 ▸ h_const.mul_prod (hk.norm.mul_const (max M 0))).mono' ?_ ?_
    · have hm1 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦
          A.chartCovector t (cubicIterField A k j i (q.2 - t) (q.1.1 - t) (q.1.2 - t) (y q.2)))
          (volume.restrict ((Ioc 0 t ×ˢ Ioc 0 t) ×ˢ Ioc 0 t)) :=
        (h_all_cont.mono (prod_mono (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
          Ioc_subset_Icc_self)).aestronglyMeasurable
          ((measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc)
      have hm2 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ v q.2 k) ((μ.prod μ).prod μ) :=
        hk.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      exact hm1.mul (hpr3 ▸ hm2)
    · filter_upwards [ae_restrict_mem
        ((measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc)] with q hq
      rw [Real.norm_eq_abs, abs_mul, one_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left ((hM q ⟨⟨Ioc_subset_Icc_self hq.1.1,
        Ioc_subset_Icc_self hq.1.2⟩, Ioc_subset_Icc_self hq.2⟩).trans (le_max_left M 0))
        (abs_nonneg _)
  refine h_ind_int.integral_prod_left.aestronglyMeasurable.congr ?_
  rw [hpr2]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
  rw [intervalIntegral.integral_of_le hp.1.1.le]
  have h_eq' : (fun τ₃ ↦ ({q : (ℝ × ℝ) × ℝ | q.2 ≤ q.1.1}.indicator (fun q ↦
      A.chartCovector t (cubicIterField A k j i (q.2 - t) (q.1.1 - t) (q.1.2 - t) (y q.2)) *
        v q.2 k)) (p, τ₃)) = (Iic p.1).indicator (fun τ₃ ↦
      A.chartCovector t (cubicIterField A k j i (τ₃ - t) (p.1 - t) (p.2 - t) (y τ₃)) *
        v τ₃ k) := by
    ext τ₃; simp [Set.indicator]
  rw [h_eq', MeasureTheory.integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_eq hp.1.2]

private lemma cubic_chartCovector_simplex3_eq (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht_icc : t ∈ Icc 0 A.t₀) {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv_int : IntegrableOn v (Icc 0 t))
    {y : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy_cont : ContinuousOn y (Icc 0 t)) (hy_UB : ∀ τ ∈ Icc 0 t, y τ ∈ A.U_B)
    (hy_eq : ∀ τ, y τ = adaptedBaseChart I q₀ (TauCeti.flowOf A.Y₀ (t - τ)
      (controlledTrajectory A.Y q₀ (fun s ↦ e1Vec d + v s) 0 t τ))) :
    let Z : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      fun τ z ↦ ∑ i : Fin d, v τ i • H_joint A i (τ - t, z)
    A.chartCovector t (simplex3Integral t (fun τ₃ τ₂ τ₁ ↦
      vfApply (Z τ₃) (vfApply (Z τ₂) (Z τ₁)) (y τ₃))) =
      cubicRemainderTerm A t v := by
  intro Z
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have ht_nonneg : 0 ≤ t := ht_icc.1
  let L := A.chartCovector t
  let f3 : ℝ → ℝ → ℝ → F_κ := fun τ₃ τ₂ τ₁ ↦ vfApply (Z τ₃) (vfApply (Z τ₂) (Z τ₁)) (y τ₃)
  have hf3_prod : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ f3 q.2 q.1.1 q.1.2)
      (((volume.restrict (Icc 0 t)).prod (volume.restrict (Icc 0 t))).prod
        (volume.restrict (Icc 0 t))) := by
    have h_eq : EqOn (fun q : (ℝ × ℝ) × ℝ ↦ f3 q.2 q.1.1 q.1.2)
        (fun q : (ℝ × ℝ) × ℝ ↦ ∑ k : Fin d, ∑ j : Fin d, ∑ i : Fin d,
          (v q.2 k * v q.1.1 j * v q.1.2 i) •
            cubicIterField A k j i (q.2 - t) (q.1.1 - t) (q.1.2 - t) (y q.2))
        ((Icc 0 t ×ˢ Icc 0 t) ×ˢ Icc 0 t) :=
      fun q hq ↦ cubicIterField_expand_at A ht_icc v (hy_UB q.2 hq.2) hq.1.1 hq.1.2
    have hpr2 : (volume.restrict (Icc 0 t)).prod (volume.restrict (Icc 0 t)) =
        volume.restrict (Icc 0 t ×ˢ Icc 0 t) := Measure.prod_restrict _ _
    have hpr3 : ((volume.restrict (Icc 0 t)).prod (volume.restrict (Icc 0 t))).prod
        (volume.restrict (Icc 0 t)) =
        volume.restrict ((Icc 0 t ×ˢ Icc 0 t) ×ˢ Icc 0 t) := by
      rw [hpr2, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hpr3]
    have h_sum : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ ∑ k : Fin d, ∑ j : Fin d, ∑ i : Fin d,
        (v q.2 k * v q.1.1 j * v q.1.2 i) •
          cubicIterField A k j i (q.2 - t) (q.1.1 - t) (q.1.2 - t) (y q.2))
        ((Icc 0 t ×ˢ Icc 0 t) ×ˢ Icc 0 t) := by
      refine integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun i _ ↦ ?_
      have hk := integrableOn_coord hv_int k
      have hj := integrableOn_coord hv_int j
      have hi := integrableOn_coord hv_int i
      have hc : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦
          cubicIterField A k j i (q.2 - t) (q.1.1 - t) (q.1.2 - t) (y q.2))
          ((Icc 0 t ×ˢ Icc 0 t) ×ˢ Icc 0 t) :=
        continuousOn_cubicIterField_comp A ht_icc
          (continuousOn_snd (s := (Icc 0 t ×ˢ Icc 0 t) ×ˢ Icc 0 t))
          ((continuousOn_fst (s := Icc 0 t ×ˢ Icc 0 t)).comp
            (continuousOn_fst (s := (Icc 0 t ×ˢ Icc 0 t) ×ˢ Icc 0 t)) fun _ hq ↦ hq.1)
          ((continuousOn_snd (s := Icc 0 t ×ˢ Icc 0 t)).comp
            (continuousOn_fst (s := (Icc 0 t ×ˢ Icc 0 t) ×ˢ Icc 0 t)) fun _ hq ↦ hq.1)
          (hy_cont.comp (continuousOn_snd (s := (Icc 0 t ×ˢ Icc 0 t) ×ˢ Icc 0 t)) fun _ hq ↦ hq.2)
          (fun _ hq ↦ hq.2) (fun _ hq ↦ hq.1.1) (fun _ hq ↦ hq.1.2)
          (fun _ hq ↦ hy_UB _ hq.2) k j i
      obtain ⟨M, hM⟩ :=
        ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).exists_bound_of_continuousOn hc
      have hint_base : Integrable (fun q : (ℝ × ℝ) × ℝ ↦
          ((v q.1.1 j * v q.1.2 i) * v q.2 k) •
            cubicIterField A k j i (q.2 - t) (q.1.1 - t) (q.1.2 - t) (y q.2))
          (volume.restrict ((Icc 0 t ×ˢ Icc 0 t) ×ˢ Icc 0 t)) := by
        rw [← hpr3]
        refine (((hj.norm.mul_prod hi.norm).mul_prod hk.norm).mul_const (max M 0)).mono'
          ((((hj.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst).mul
            (hi.aestronglyMeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd)).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst).mul
            (hk.aestronglyMeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd) |>.smul
            (hpr3 ▸ hc.aestronglyMeasurable
              ((measurableSet_Icc.prod measurableSet_Icc).prod measurableSet_Icc))) ?_
        rw [hpr3]
        filter_upwards [ae_restrict_mem
          ((measurableSet_Icc.prod measurableSet_Icc).prod measurableSet_Icc)] with q hq
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left ((hM q hq).trans (le_max_left M 0)) (by positivity)
      exact hint_base.congr (Eventually.of_forall fun q ↦ by dsimp only; rw [mul_comm, ← mul_assoc])
    exact h_sum.congr_fun (fun q hq ↦ (h_eq hq).symm)
      ((measurableSet_Icc.prod measurableSet_Icc).prod measurableSet_Icc)
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  have hpr2 : μ.prod μ = volume.restrict (Ioc 0 t ×ˢ Ioc 0 t) := Measure.prod_restrict _ _
  have hf3_ioc : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ f3 q.2 q.1.1 q.1.2) ((μ.prod μ).prod μ) := by
    refine hf3_prod.mono_measure (Measure.prod_mono (Measure.prod_mono ?_ ?_) ?_)
    all_goals exact Measure.restrict_mono Ioc_subset_Icc_self le_rfl
  have hf3_ind : Integrable ({q : (ℝ × ℝ) × ℝ | q.2 ≤ q.1.1}.indicator (fun q ↦ f3 q.2 q.1.1 q.1.2))
      ((μ.prod μ).prod μ) :=
    hf3_ioc.indicator (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  have hf3_mid : Integrable (fun p : ℝ × ℝ ↦ ∫ τ₃ in (0 : ℝ)..p.1, f3 τ₃ p.1 p.2) (μ.prod μ) := by
    refine hf3_ind.integral_prod_left.congr ?_
    rw [hpr2]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    rw [intervalIntegral.integral_of_le hp.1.1.le]
    have h_eq : (fun τ₃ ↦ ({q : (ℝ × ℝ) × ℝ | q.2 ≤ q.1.1}.indicator
        (fun q ↦ f3 q.2 q.1.1 q.1.2)) (p, τ₃)) = (Iic p.1).indicator (fun τ₃ ↦ f3 τ₃ p.1 p.2) := by
      ext τ₃; simp [Set.indicator]
    rw [h_eq, MeasureTheory.integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_eq hp.1.2]
  have hf3_out : IntervalIntegrable (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..τ₁, ∫ τ₃ in (0 : ℝ)..τ₂,
      f3 τ₃ τ₂ τ₁) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht_nonneg]
    have h_ind2 : Integrable ({p : ℝ × ℝ | p.1 ≤ p.2}.indicator
        (fun p ↦ ∫ τ₃ in (0 : ℝ)..p.1, f3 τ₃ p.1 p.2)) (μ.prod μ) :=
      hf3_mid.indicator (measurableSet_le measurable_fst measurable_snd)
    refine h_ind2.integral_prod_right.congr
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ₁ hτ₁ ↦ ?_))
    change (∫ τ₂, {p : ℝ × ℝ | p.1 ≤ p.2}.indicator
      (fun p ↦ ∫ τ₃ in (0 : ℝ)..p.1, f3 τ₃ p.1 p.2) (τ₂, τ₁) ∂μ) =
      ∫ τ₂ in (0 : ℝ)..τ₁, ∫ τ₃ in (0 : ℝ)..τ₂, f3 τ₃ τ₂ τ₁
    rw [intervalIntegral.integral_of_le hτ₁.1.le,
      show (fun τ₂ ↦ ({p : ℝ × ℝ | p.1 ≤ p.2}.indicator
        (fun p ↦ ∫ τ₃ in (0 : ℝ)..p.1, f3 τ₃ p.1 p.2)) (τ₂, τ₁)) =
        (Iic τ₁).indicator (fun τ₂ ↦ ∫ τ₃ in (0 : ℝ)..τ₂, f3 τ₃ τ₂ τ₁) from
        funext fun τ₂ ↦ by simp [Set.indicator],
      MeasureTheory.integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_eq hτ₁.2]
  have hae1 : ∀ᵐ τ₁ ∂μ, Integrable (fun τ₂ ↦ ∫ τ₃ in (0 : ℝ)..τ₂, f3 τ₃ τ₂ τ₁) μ :=
    hf3_mid.prod_left_ae
  have hae2 : ∀ᵐ τ₁ ∂μ, ∀ᵐ τ₂ ∂μ, Integrable (fun τ₃ ↦ f3 τ₃ τ₂ τ₁) μ := by
    have h_all : ∀ τ₂ ∈ Icc 0 t, ∀ τ₁ ∈ Icc 0 t, IntegrableOn (fun τ₃ ↦ f3 τ₃ τ₂ τ₁) (Icc 0 t) := by
      intro τ₂ hτ₂ τ₁ hτ₁
      have h_eq : EqOn (fun τ₃ ↦ f3 τ₃ τ₂ τ₁) (fun τ₃ ↦ ∑ k : Fin d, ∑ j : Fin d, ∑ i : Fin d,
          (v τ₃ k * v τ₂ j * v τ₁ i) •
            cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) (y τ₃)) (Icc 0 t) :=
        fun τ₃ hτ₃ ↦ cubicIterField_expand_at A ht_icc v (hy_UB τ₃ hτ₃) hτ₂ hτ₁
      have hsum : IntegrableOn (fun τ₃ ↦ ∑ k : Fin d, ∑ j : Fin d, ∑ i : Fin d,
          (v τ₃ k * v τ₂ j * v τ₁ i) •
            cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) (y τ₃)) (Icc 0 t) := by
        refine integrable_finsetSum Finset.univ fun k _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun i _ ↦ ?_
        have hk := integrableOn_coord hv_int k
        have hc := continuousOn_cubicIterField_comp A ht_icc continuousOn_id continuousOn_const
          continuousOn_const hy_cont (fun _ h ↦ h) (fun _ _ ↦ hτ₂) (fun _ _ ↦ hτ₁) hy_UB k j i
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
        refine (hk.norm.mul_const (max M 0 * |v τ₂ j * v τ₁ i|)).mono'
          (((hk.aestronglyMeasurable.mul_const (v τ₂ j)).mul_const (v τ₁ i)).smul
            (hc.aestronglyMeasurable measurableSet_Icc)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ₃ hτ₃
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul]
        calc |v τ₃ k| * |v τ₂ j| * |v τ₁ i| *
              ‖cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) (y τ₃)‖
          _ ≤ |v τ₃ k| * |v τ₂ j| * |v τ₁ i| * max M 0 :=
              mul_le_mul_of_nonneg_left ((hM τ₃ hτ₃).trans (le_max_left M 0)) (by positivity)
          _ = |v τ₃ k| * (max M 0 * |v τ₂ j * v τ₁ i|) := by rw [abs_mul]; ring
      exact hsum.congr_fun (fun τ₃ hτ₃ ↦ (h_eq hτ₃).symm) measurableSet_Icc
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ₁ hτ₁
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ₂ hτ₂
    exact (h_all τ₂ (Ioc_subset_Icc_self hτ₂) τ₁ (Ioc_subset_Icc_self hτ₁)).mono_set
      Ioc_subset_Icc_self
  rw [cubicRemainderTerm_def]
  dsimp only
  rw [simplex3Integral_apply, simplex3Integral_apply, ← L.intervalIntegral_comp_comm hf3_out]
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le ht_nonneg, ← ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hae1, hae2] with τ₁ hτ₁ h_mid_int h_in_int
  have hτ₁_ii : IntervalIntegrable (fun τ₂ ↦ ∫ τ₃ in (0 : ℝ)..τ₂, f3 τ₃ τ₂ τ₁) volume 0 τ₁ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ₁.1.le).mpr
      (h_mid_int.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hτ₁.2) le_rfl))
  rw [← L.intervalIntegral_comp_comm hτ₁_ii]
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le hτ₁.1.le, ← ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hτ₁.2) le_rfl) h_in_int] with
    τ₂ hτ₂ h_in2
  have hτ₂_ii : IntervalIntegrable (fun τ₃ ↦ f3 τ₃ τ₂ τ₁) volume 0 τ₂ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ₂.1.le).mpr
      (h_in2.mono_measure (Measure.restrict_mono
        (Ioc_subset_Ioc_right (hτ₂.2.trans hτ₁.2)) le_rfl))
  rw [← L.intervalIntegral_comp_comm hτ₂_ii]
  simp only [L, f3, Z, hy_eq]

private lemma cubic_inner_ibp_bound (A : AdaptedNormalization X q₀ u q lam c)
    {Λ_C : ℝ} (hΛ_C_pos : 0 < Λ_C)
    (hΛ_C : ∀ k j i : Fin d, ∀ t ∈ Icc 0 A.t₀, ∀ τ₁ ∈ Icc 0 t, ∀ τ₂ ∈ Icc 0 t,
      ∀ τ₃ ∈ Icc 0 t, ∀ z ∈ adaptedBaseChart I q₀ '' closure A.O₁,
        |A.chartCovector t (cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) z)| ≤ Λ_C ∧
        ‖fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
          A.chartCovector t (cubicIterField A k j i (p.1 - t) (τ₂ - t) (τ₁ - t) p.2)) (τ₃, z)‖ ≤
          Λ_C)
    {t : ℝ} (ht_icc : t ∈ Icc 0 A.t₀) {v : ℝ → EuclideanSpace ℝ (Fin d)}
    {y : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy_UB : ∀ τ ∈ Icc 0 t, y τ ∈ A.U_B)
    (hy_img : ∀ τ ∈ Icc 0 t, y τ ∈ adaptedBaseChart I q₀ '' closure A.O₁)
    (hy_ac : AbsolutelyContinuousOnInterval y 0 t)
    (hy_deriv : ∀ᵐ τ, τ ∈ uIoc 0 t → HasDerivAt y
      (∑ i : Fin d, v τ i • H_joint A i (τ - t, y τ)) τ)
    (hZy_ae_bound : ∀ᵐ τ ∂volume.restrict (Icc 0 t),
      ‖∑ i : Fin d, v τ i • H_joint A i (τ - t, y τ)‖ ≤ 2 * A.L₀)
    (hV_ac : ∀ k : Fin d, AbsolutelyContinuousOnInterval (fun τ ↦ primitive v τ k) 0 t ∧
      ∀ᵐ τ, τ ∈ uIoc 0 t → HasDerivAt (fun τ ↦ primitive v τ k) (v τ k) τ)
    (k j i : Fin d) {τ₂ τ₁ : ℝ} (hτ₂ : τ₂ ∈ Icc 0 t) (hτ₁ : τ₁ ∈ Icc 0 t) :
    |∫ τ₃ in (0 : ℝ)..τ₂,
      A.chartCovector t (cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) (y τ₃)) * v τ₃ k| ≤
      Λ_C * |primitive v τ₂ k| +
        Λ_C * (1 + 2 * A.L₀) * ∫ τ₃ in (0 : ℝ)..τ₂, |primitive v τ₃ k| := by
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let Z : ℝ → F_κ → F_κ := fun τ z ↦ ∑ l : Fin d, v τ l • H_joint A l (τ - t, z)
  let V := primitive v
  have ht_nonneg : 0 ≤ t := ht_icc.1
  let φ : ℝ → F_κ → ℝ := fun τ₃ z ↦
    A.chartCovector t (cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) z)
  have hU_open : IsOpen ((A.U_t ×ˢ A.U_t ×ˢ A.U_t) ×ˢ A.U_B) :=
    (A.hUt_open.prod (A.hUt_open.prod A.hUt_open)).prod A.hUB_open
  have hφ_at : ∀ τ₃ ∈ Icc 0 t, DifferentiableAt ℝ (fun p : ℝ × F_κ ↦ φ p.1 p.2) (τ₃, y τ₃) :=
    fun τ₃ hτ₃ ↦ by
      have hp_mem : ((τ₃ - t, τ₂ - t, τ₁ - t), y τ₃) ∈ (A.U_t ×ˢ A.U_t ×ˢ A.U_t) ×ˢ A.U_B :=
        ⟨⟨A.hUt_sub (shifted_time_mem_Icc' A ht_icc hτ₃),
          A.hUt_sub (shifted_time_mem_Icc' A ht_icc hτ₂),
          A.hUt_sub (shifted_time_mem_Icc' A ht_icc hτ₁)⟩, hy_UB τ₃ hτ₃⟩
      have hdiff1 : DifferentiableAt ℝ (fun q : (ℝ × ℝ × ℝ) × F_κ ↦
          cubicIterField A k j i q.1.1 q.1.2.1 q.1.2.2 q.2) ((τ₃ - t, τ₂ - t, τ₁ - t), y τ₃) :=
        ((contDiffOn_cubicIterField A k j i).contDiffAt
          (hU_open.mem_nhds hp_mem)).differentiableAt (by simp)
      have hdiff2 : DifferentiableAt ℝ (fun p : ℝ × F_κ ↦ ((p.1 - t, τ₂ - t, τ₁ - t), p.2))
          (τ₃, y τ₃) :=
        (((differentiableAt_fst.sub_const t).prodMk
          ((differentiableAt_const (τ₂ - t)).prodMk (differentiableAt_const (τ₁ - t)))).prodMk
          differentiableAt_snd)
      exact ((A.chartCovector t).differentiableAt.hasFDerivAt.comp (τ₃, y τ₃)
        (hdiff1.hasFDerivAt.comp (τ₃, y τ₃) hdiff2.hasFDerivAt)).differentiableAt
  have hh_ac : AbsolutelyContinuousOnInterval (fun τ₃ ↦ φ τ₃ (y τ₃)) 0 τ₂ := by
    have hsub : uIcc 0 τ₂ ⊆ Icc 0 t := by
      rw [uIcc_of_le hτ₂.1]; exact Icc_subset_Icc_right hτ₂.2
    have hy_ac' : AbsolutelyContinuousOnInterval y 0 τ₂ :=
      hy_ac.mono (by
        rw [uIcc_of_le hτ₂.1, uIcc_of_le ht_nonneg]
        exact Icc_subset_Icc_right hτ₂.2)
    have hpair_ac : AbsolutelyContinuousOnInterval (fun τ₃ : ℝ ↦ (τ₃, y τ₃)) 0 τ₂ :=
      (LipschitzWith.id).lipschitzOnWith.absolutelyContinuousOnInterval.prodMk hy_ac'
    have h_cd_open : ContDiffOn ℝ 1 (fun p : ℝ × F_κ ↦ φ p.1 p.2)
        ({τ : ℝ | τ - t ∈ A.U_t} ×ˢ A.U_B) := by
      have hsub' : MapsTo (fun p : ℝ × F_κ ↦ ((p.1 - t, τ₂ - t, τ₁ - t), p.2))
          ({τ : ℝ | τ - t ∈ A.U_t} ×ˢ A.U_B) ((A.U_t ×ˢ A.U_t ×ˢ A.U_t) ×ˢ A.U_B) :=
        fun p hp ↦ ⟨⟨hp.1, A.hUt_sub (shifted_time_mem_Icc' A ht_icc hτ₂),
          A.hUt_sub (shifted_time_mem_Icc' A ht_icc hτ₁)⟩, hp.2⟩
      have hmap : ContDiffOn ℝ ∞ (fun p : ℝ × F_κ ↦ ((p.1 - t, τ₂ - t, τ₁ - t), p.2))
          ({τ : ℝ | τ - t ∈ A.U_t} ×ˢ A.U_B) :=
        (((contDiff_fst.sub contDiff_const).prodMk
          (contDiff_const.prodMk contDiff_const)).prodMk contDiff_snd).contDiffOn
      exact ((A.chartCovector t).contDiff.comp_contDiffOn
        ((contDiffOn_cubicIterField A k j i).comp hmap hsub')).of_le (by simp)
    have h_open : IsOpen ({τ : ℝ | τ - t ∈ A.U_t} ×ˢ A.U_B) :=
      (shiftedUt_isOpen A t).prod A.hUB_open
    exact hpair_ac.comp_of_contDiffAt fun p hp ↦ by
      rcases hp with ⟨τ₃, hτ₃, rfl⟩
      have hτ₃_t : τ₃ ∈ Icc 0 t := hsub hτ₃
      exact (h_cd_open.contDiffAt (h_open.mem_nhds
        ⟨A.hUt_sub (shifted_time_mem_Icc' A ht_icc hτ₃_t), hy_UB τ₃ hτ₃_t⟩)).of_le le_rfl
  let h' : ℝ → ℝ := fun τ₃ ↦
    fderiv ℝ (fun p : ℝ × F_κ ↦ φ p.1 p.2) (τ₃, y τ₃) (1, Z τ₃ (y τ₃))
  have hh_deriv : ∀ᵐ τ₃, τ₃ ∈ uIoc 0 τ₂ → HasDerivAt (fun τ ↦ φ τ (y τ)) (h' τ₃) τ₃ := by
    have hsub_uioc : uIoc 0 τ₂ ⊆ uIoc 0 t := by
      rw [uIoc_of_le hτ₂.1, uIoc_of_le ht_nonneg]; exact Ioc_subset_Ioc_right hτ₂.2
    filter_upwards [hy_deriv] with τ₃ hy₃ hτ₃_uioc
    have hτ₃_icc : τ₃ ∈ Icc 0 t := by
      rw [uIoc_of_le hτ₂.1] at hτ₃_uioc
      exact ⟨hτ₃_uioc.1.le, hτ₃_uioc.2.trans hτ₂.2⟩
    have h_pair :=
      ((hasDerivAt_id τ₃).hasFDerivAt.prodMk (hy₃ (hsub_uioc hτ₃_uioc)).hasFDerivAt).hasDerivAt
    have h_comp := (hφ_at τ₃ hτ₃_icc).hasFDerivAt.comp_hasDerivAt τ₃ h_pair
    refine h_comp.congr_deriv ?_
    simp only [h', Z, ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul]
  have hsub_icc : Icc 0 τ₂ ⊆ Icc 0 t := Icc_subset_Icc_right hτ₂.2
  have hh'bnd : ∀ᵐ τ₃ ∂volume.restrict (Icc 0 τ₂), |h' τ₃| ≤ Λ_C * (1 + 2 * A.L₀) := by
    have hZy' : ∀ᵐ τ₃ ∂volume.restrict (Icc 0 τ₂), ‖Z τ₃ (y τ₃)‖ ≤ 2 * A.L₀ :=
      ae_mono (Measure.restrict_mono hsub_icc le_rfl) hZy_ae_bound
    filter_upwards [ae_restrict_mem measurableSet_Icc, hZy'] with τ₃ hτ₃ hZy3
    have hτ₃_t : τ₃ ∈ Icc 0 t := hsub_icc hτ₃
    have hfd_bnd := (hΛ_C k j i t ht_icc τ₁ hτ₁ τ₂ hτ₂ τ₃ hτ₃_t (y τ₃) (hy_img τ₃ hτ₃_t)).2
    have hvec_norm : ‖((1 : ℝ), Z τ₃ (y τ₃))‖ ≤ 1 + 2 * A.L₀ := by
      rw [Prod.norm_def, Real.norm_eq_abs, abs_one]
      exact max_le (by linarith [A.hL₀_pos]) (by linarith)
    calc |h' τ₃|
      _ = ‖fderiv ℝ (fun p : ℝ × F_κ ↦ φ p.1 p.2) (τ₃, y τ₃) ((1 : ℝ), Z τ₃ (y τ₃))‖ :=
          Real.norm_eq_abs _
      _ ≤ ‖fderiv ℝ (fun p : ℝ × F_κ ↦ φ p.1 p.2) (τ₃, y τ₃)‖ * ‖((1 : ℝ), Z τ₃ (y τ₃))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ Λ_C * (1 + 2 * A.L₀) := mul_le_mul hfd_bnd hvec_norm (norm_nonneg _) hΛ_C_pos.le
  have hsub_uicc : uIcc 0 τ₂ ⊆ uIcc 0 t := by
    rw [uIcc_of_le hτ₂.1, uIcc_of_le ht_nonneg]; exact hsub_icc
  have hsub_uioc : uIoc 0 τ₂ ⊆ uIoc 0 t := by
    rw [uIoc_of_le hτ₂.1, uIoc_of_le ht_nonneg]; exact Ioc_subset_Ioc_right hτ₂.2
  have hVk_ac : AbsolutelyContinuousOnInterval (fun τ ↦ V τ k) 0 τ₂ := (hV_ac k).1.mono hsub_uicc
  have hibp := hh_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hVk_ac hh_deriv
    ((hV_ac k).2.mono fun _ hτ hmem ↦ hτ (hsub_uioc hmem))
  have hV0 : V 0 k = 0 := by simp [V]
  rw [hV0, mul_zero, sub_zero] at hibp
  rw [show (fun τ₃ ↦ A.chartCovector t
      (cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) (y τ₃)) * v τ₃ k) =
      fun τ₃ ↦ φ τ₃ (y τ₃) * v τ₃ k from rfl, hibp]
  have h1 : |φ τ₂ (y τ₂) * V τ₂ k| ≤ Λ_C * |V τ₂ k| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      (hΛ_C k j i t ht_icc τ₁ hτ₁ τ₂ hτ₂ τ₂ hτ₂ (y τ₂) (hy_img τ₂ hτ₂)).1 (abs_nonneg _)
  have hVk_cont : ContinuousOn (fun τ₃ ↦ |V τ₃ k|) (Icc 0 τ₂) :=
    (uIcc_of_le hτ₂.1 ▸ hVk_ac.continuousOn).abs
  have h_rhs_ii : IntervalIntegrable (fun τ₃ ↦ (Λ_C * (1 + 2 * A.L₀)) * |V τ₃ k|) volume 0 τ₂ :=
    (continuousOn_const.mul hVk_cont).intervalIntegrable_of_Icc hτ₂.1
  have h2 : |∫ τ₃ in (0 : ℝ)..τ₂, h' τ₃ * V τ₃ k| ≤
      Λ_C * (1 + 2 * A.L₀) * ∫ τ₃ in (0 : ℝ)..τ₂, |V τ₃ k| := by
    rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hτ₂.1 ?_ h_rhs_ii
    rw [← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hh'bnd] with τ₃ h3
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private lemma cubicRemainderTerm_le (A : AdaptedNormalization X q₀ u q lam c)
    {Λ_C : ℝ} (hΛ_C_pos : 0 < Λ_C)
    (hΛ_C : ∀ k j i : Fin d, ∀ t ∈ Icc 0 A.t₀, ∀ τ₁ ∈ Icc 0 t, ∀ τ₂ ∈ Icc 0 t,
      ∀ τ₃ ∈ Icc 0 t, ∀ z ∈ adaptedBaseChart I q₀ '' closure A.O₁,
        |A.chartCovector t (cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) z)| ≤ Λ_C ∧
        ‖fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
          A.chartCovector t (cubicIterField A k j i (p.1 - t) (τ₂ - t) (τ₁ - t) p.2)) (τ₃, z)‖ ≤
          Λ_C)
    {t : ℝ} (ht : t ∈ Ioc 0 A.t₀) {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : IsAdmissibleVariation t v) :
    |cubicRemainderTerm A t v| ≤
      (2 * (Λ_C + Λ_C * (1 + 2 * A.L₀)) * (d : ℝ) ^ 4) * √t * hNormSq t (primitive v) := by
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let z_t := adaptedBaseChart I q₀ (q t)
  let V := primitive v
  have ht_nonneg : 0 ≤ t := ht.1.le
  have ht_icc : t ∈ Icc 0 A.t₀ := ⟨ht_nonneg, ht.2⟩
  obtain ⟨_, hloc_mem, hint_Zy, hsol_y, _⟩ := localization_admissible A ht hv
  dsimp only at hloc_mem hint_Zy hsol_y
  let y : ℝ → F_κ := fun τ ↦
    adaptedBaseChart I q₀ (TauCeti.flowOf A.Y₀ (t - τ)
      (controlledTrajectory A.Y q₀ (fun s ↦ e1Vec d + v s) 0 t τ))
  let Z : ℝ → F_κ → F_κ := fun τ z ↦ ∑ i : Fin d, v τ i • H_joint A i (τ - t, z)
  have hy_UB : ∀ τ ∈ Icc 0 t, y τ ∈ A.U_B := fun τ hτ ↦
    ball_delta_subset_UB A ht_icc (hloc_mem τ hτ).2.2.1
  have hy_img : ∀ τ ∈ Icc 0 t, y τ ∈ adaptedBaseChart I q₀ '' closure A.O₁ := fun τ hτ ↦
    ⟨_, subset_closure (hloc_mem τ hτ).2.1, rfl⟩
  have hy_cont : ContinuousOn y (Icc 0 t) := by
    have hc := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le ht_nonneg ▸ hint_Zy)
    rw [uIcc_of_le ht_nonneg] at hc
    exact (continuousOn_const.add hc).congr fun s hs ↦ hsol_y s hs
  have hv_mem : MemLp v 2 (volume.restrict (Icc 0 t)) := (isAdmissibleVariation_iff t v).mp hv |>.1
  have hv_int : IntegrableOn v (Icc 0 t) := hv_mem.integrable one_le_two
  have hZy_ae_bound : ∀ᵐ τ ∂volume.restrict (Icc 0 t), ‖Z τ (y τ)‖ ≤ 2 * A.L₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, admissible_norm_ae_le hv] with τ hτ hvτ
    have hτ' : τ ∈ Icc 0 A.t₀ := ⟨hτ.1, hτ.2.trans ht.2⟩
    have hL := A.hL₀_bnd t ht_icc τ hτ' (y τ) (hy_img τ hτ) (v τ)
    have hL' : ‖Z τ (y τ)‖ ≤ A.L₀ * ‖v τ‖ := by
      refine hL.trans_eq' (congrArg norm (Finset.sum_congr rfl fun i _ ↦ ?_))
      rw [A.transported_eq_shift i t τ (y τ) ht_icc hτ' (hy_UB τ hτ), H_joint_apply]
      simp [AdaptedNormalization.Y₀_def]
    calc ‖Z τ (y τ)‖
      _ ≤ A.L₀ * ‖v τ‖ := hL'
      _ ≤ A.L₀ * 2 := mul_le_mul_of_nonneg_left hvτ A.hL₀_pos.le
      _ = 2 * A.L₀ := by ring
  have hy_ac : AbsolutelyContinuousOnInterval y 0 t := by
    have h1 := ((intervalIntegrable_iff_integrableOn_Icc_of_le ht_nonneg).mpr
      hint_Zy).absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ z_t) 0 t :=
      (LipschitzWith.const z_t).lipschitzOnWith.absolutelyContinuousOnInterval
    exact (h2.add h1).congr fun s hs ↦ (hsol_y s (uIcc_of_le ht_nonneg ▸ hs)).symm
  have hint_Zy_ii : IntervalIntegrable (fun r ↦ Z r (y r)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht_nonneg).mpr hint_Zy
  have hy_deriv : ∀ᵐ τ, τ ∈ uIoc 0 t → HasDerivAt y (Z τ (y τ)) τ :=
    ae_hasDerivAt_intervalIntegral_zero ht_nonneg hint_Zy_ii hsol_y
  have hV_ac : ∀ k : Fin d, AbsolutelyContinuousOnInterval (fun τ ↦ V τ k) 0 t ∧
      ∀ᵐ τ, τ ∈ uIoc 0 t → HasDerivAt (fun τ ↦ V τ k) (v τ k) τ := fun k ↦ by
    have hk_ii : IntervalIntegrable (fun s ↦ v s k) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht_nonneg).mpr (integrableOn_coord hv_int k)
    have h_eq : ∀ τ ∈ Icc 0 t, V τ k = 0 + ∫ s in (0 : ℝ)..τ, v s k := fun τ hτ ↦ by
      rw [zero_add]; dsimp only [V]; rw [primitive_apply]
      exact ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
          (hv_int.mono_set (Icc_subset_Icc_right hτ.2)))).symm
    refine ⟨(hk_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).congr
      (fun τ hτ ↦ (zero_add _).symm.trans (h_eq τ (uIcc_of_le ht_nonneg ▸ hτ)).symm),
      ae_hasDerivAt_intervalIntegral_zero ht_nonneg hk_ii h_eq⟩
  have hV_cont : ContinuousOn V (Icc 0 t) := by
    have hp := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le ht_nonneg ▸ hv_int)
    rw [uIcc_of_le ht_nonneg] at hp
    exact hp.congr fun τ _ ↦ primitive_apply v τ
  have hV_mem : MemLp V 2 (volume.restrict (Icc 0 t)) := memLp_of_continuousOn_Icc hV_cont
  let I₃ : ℝ → ℝ → ℝ := fun τ₂ τ₁ ↦
    ∫ τ₃ in (0 : ℝ)..τ₂, A.chartCovector t (vfApply (Z τ₃) (vfApply (Z τ₂) (Z τ₁)) (y τ₃))
  have h_inner_norm : ∀ τ₂ ∈ Icc 0 t, ∀ τ₁ ∈ Icc 0 t,
      |I₃ τ₂ τ₁| ≤
        (d : ℝ) ^ 4 * (Λ_C * ‖V τ₂‖ + Λ_C * (1 + 2 * A.L₀) * ∫ τ₃ in (0 : ℝ)..t, ‖V τ₃‖) *
          ‖v τ₂‖ * ‖v τ₁‖ := by
    intro τ₂ hτ₂ τ₁ hτ₁
    have hV_sum : ∑ k : Fin d, |V τ₂ k| ≤ √(d : ℝ) * ‖V τ₂‖ := sum_abs_le_sqrt_mul_norm (V τ₂)
    have hsub_icc : Icc 0 τ₂ ⊆ Icc 0 t := Icc_subset_Icc_right hτ₂.2
    have hV_int_sum : (∑ k : Fin d, ∫ τ₃ in (0 : ℝ)..τ₂, |V τ₃ k|) ≤
        √(d : ℝ) * ∫ τ₃ in (0 : ℝ)..t, ‖V τ₃‖ := by
      rw [← intervalIntegral.integral_finsetSum fun k _ ↦
        ((uIcc_of_le hτ₂.1 ▸ ((hV_ac k).1.mono (by
          rw [uIcc_of_le hτ₂.1,
            uIcc_of_le ht_nonneg]; exact hsub_icc)).continuousOn).abs).intervalIntegrable_of_Icc
          hτ₂.1]
      calc ∫ τ₃ in (0 : ℝ)..τ₂, ∑ k : Fin d, |V τ₃ k|
        _ ≤ ∫ τ₃ in (0 : ℝ)..τ₂, √(d : ℝ) * ‖V τ₃‖ :=
            intervalIntegral.integral_mono_on hτ₂.1
              ((continuousOn_finsetSum Finset.univ fun k _ ↦
                (uIcc_of_le hτ₂.1 ▸ ((hV_ac k).1.mono (by
                  rw [uIcc_of_le hτ₂.1, uIcc_of_le ht_nonneg]
                  exact hsub_icc)).continuousOn).abs).intervalIntegrable_of_Icc
                hτ₂.1)
              (((hV_cont.mono hsub_icc).norm.const_mul √(d : ℝ)).intervalIntegrable_of_Icc hτ₂.1)
              (fun τ₃ _ ↦ sum_abs_le_sqrt_mul_norm (V τ₃))
        _ = √(d : ℝ) * ∫ τ₃ in (0 : ℝ)..τ₂, ‖V τ₃‖ := intervalIntegral.integral_const_mul _ _
        _ ≤ √(d : ℝ) * ∫ τ₃ in (0 : ℝ)..t, ‖V τ₃‖ :=
            mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl hτ₂.1 hτ₂.2
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hV_cont.norm.intervalIntegrable_of_Icc ht_nonneg)) (Real.sqrt_nonneg _)
    let S_k : ℝ := Λ_C * (∑ k : Fin d, |V τ₂ k|) +
      Λ_C * (1 + 2 * A.L₀) * (∑ k : Fin d, ∫ τ₃ in (0 : ℝ)..τ₂, |V τ₃ k|)
    have hSk_nn : 0 ≤ S_k := add_nonneg
      (mul_nonneg hΛ_C_pos.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      (mul_nonneg (mul_nonneg hΛ_C_pos.le (by linarith [A.hL₀_pos]))
        (Finset.sum_nonneg fun _ _ ↦ intervalIntegral.integral_nonneg hτ₂.1 fun _ _ ↦ abs_nonneg _))
    have h_pre : |I₃ τ₂ τ₁| ≤
        (d : ℝ) ^ 2 * S_k * (∑ j : Fin d, |v τ₂ j|) * (∑ i : Fin d, |v τ₁ i|) := by
      dsimp only [I₃]
      rw [cubic_inner_integral_eq A ht_icc hv_int hy_cont hy_UB hτ₂ hτ₁]
      calc |∑ k : Fin d, ∑ j : Fin d, ∑ i : Fin d,
            (∫ τ₃ in (0 : ℝ)..τ₂, A.chartCovector t
              (cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) (y τ₃)) * v τ₃ k) *
              v τ₂ j * v τ₁ i|
        _ ≤ ∑ k : Fin d, ∑ j : Fin d, ∑ i : Fin d,
            |∫ τ₃ in (0 : ℝ)..τ₂, A.chartCovector t
              (cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) (y τ₃)) * v τ₃ k| *
              |v τ₂ j| * |v τ₁ i| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
                  rw [abs_mul, abs_mul])))
        _ ≤ ∑ k : Fin d, ∑ j : Fin d, ∑ i : Fin d,
            (Λ_C * |V τ₂ k| + Λ_C * (1 + 2 * A.L₀) * ∫ τ₃ in (0 : ℝ)..τ₂, |V τ₃ k|) *
              |v τ₂ j| * |v τ₁ i| :=
            Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (cubic_inner_ibp_bound A hΛ_C_pos hΛ_C ht_icc hy_UB
                  hy_img hy_ac hy_deriv hZy_ae_bound hV_ac k j i hτ₂ hτ₁) (abs_nonneg _))
                (abs_nonneg _)
        _ = S_k * (∑ j : Fin d, |v τ₂ j|) * (∑ i : Fin d, |v τ₁ i|) := by
            have h1 : ∀ k : Fin d,
                (∑ j : Fin d, ∑ i : Fin d,
                  (Λ_C * |V τ₂ k| + Λ_C * (1 + 2 * A.L₀) * ∫ τ₃ in (0 : ℝ)..τ₂, |V τ₃ k|) *
                    |v τ₂ j| * |v τ₁ i|) =
                (Λ_C * |V τ₂ k| + Λ_C * (1 + 2 * A.L₀) * ∫ τ₃ in (0 : ℝ)..τ₂, |V τ₃ k|) *
                  (∑ j : Fin d, |v τ₂ j|) * (∑ i : Fin d, |v τ₁ i|) := fun k ↦ by
              simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_assoc, ← Finset.sum_mul]
              rw [← mul_assoc]
            rw [Finset.sum_congr rfl fun k _ ↦ h1 k, ← Finset.sum_mul, ← Finset.sum_mul]
            congr 2
            dsimp only [S_k]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ ((d : ℝ) ^ 2 * S_k) * (∑ j : Fin d, |v τ₂ j|) * (∑ i : Fin d, |v τ₁ i|) := by
            by_cases hd0 : d = 0
            · subst hd0; simp
            · have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
                have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero hd0
                nlinarith
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (le_mul_of_one_le_left hSk_nn hd1) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
                (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hS_le : S_k ≤
        √(d : ℝ) * (Λ_C * ‖V τ₂‖ + Λ_C * (1 + 2 * A.L₀) * ∫ τ₃ in (0 : ℝ)..t, ‖V τ₃‖) := by
      dsimp only [S_k]
      calc Λ_C * ∑ k : Fin d, |V τ₂ k| +
          Λ_C * (1 + 2 * A.L₀) * ∑ k : Fin d, ∫ τ₃ in (0 : ℝ)..τ₂, |V τ₃ k|
        _ ≤ Λ_C * (√(d : ℝ) * ‖V τ₂‖) +
            Λ_C * (1 + 2 * A.L₀) * (√(d : ℝ) * ∫ τ₃ in (0 : ℝ)..t, ‖V τ₃‖) :=
            add_le_add (mul_le_mul_of_nonneg_left hV_sum hΛ_C_pos.le)
              (mul_le_mul_of_nonneg_left hV_int_sum
                (mul_nonneg hΛ_C_pos.le (by linarith [A.hL₀_pos])))
        _ = √(d : ℝ) * (Λ_C * ‖V τ₂‖ + Λ_C * (1 + 2 * A.L₀) * ∫ τ₃ in (0 : ℝ)..t, ‖V τ₃‖) := by
            ring
    have hS_nn : 0 ≤ Λ_C * ‖V τ₂‖ + Λ_C * (1 + 2 * A.L₀) * ∫ τ₃ in (0 : ℝ)..t, ‖V τ₃‖ :=
      add_nonneg (mul_nonneg hΛ_C_pos.le (norm_nonneg _))
        (mul_nonneg (mul_nonneg hΛ_C_pos.le (by linarith [A.hL₀_pos]))
          (intervalIntegral.integral_nonneg ht_nonneg fun _ _ ↦ norm_nonneg _))
    have h_d_pow : (d : ℝ) ^ 2 * √(d : ℝ) * √(d : ℝ) * √(d : ℝ) ≤ (d : ℝ) ^ 4 := by
      have hsq : √(d : ℝ) * √(d : ℝ) = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
      have hrt : √(d : ℝ) ≤ (d : ℝ) := by
        by_cases hd0 : d = 0
        · subst hd0; simp
        · exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg d, by
            have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero hd0
            nlinarith⟩
      calc (d : ℝ) ^ 2 * √(d : ℝ) * √(d : ℝ) * √(d : ℝ)
        _ = (d : ℝ) ^ 2 * (√(d : ℝ) * √(d : ℝ)) * √(d : ℝ) := by ring
        _ = (d : ℝ) ^ 3 * √(d : ℝ) := by rw [hsq]; ring
        _ ≤ (d : ℝ) ^ 3 * (d : ℝ) :=
            mul_le_mul_of_nonneg_left hrt (pow_nonneg (Nat.cast_nonneg d) 3)
        _ = (d : ℝ) ^ 4 := by ring
    calc |I₃ τ₂ τ₁|
      _ ≤ (d : ℝ) ^ 2 * S_k * (∑ j : Fin d, |v τ₂ j|) * (∑ i : Fin d, |v τ₁ i|) := h_pre
      _ ≤ (d : ℝ) ^ 2 * (√(d : ℝ) * (Λ_C * ‖V τ₂‖ +
          Λ_C * (1 + 2 * A.L₀) * ∫ τ₃ in (0 : ℝ)..t, ‖V τ₃‖)) *
          (√(d : ℝ) * ‖v τ₂‖) * (√(d : ℝ) * ‖v τ₁‖) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hS_le (sq_nonneg _))
            (sum_abs_le_sqrt_mul_norm (v τ₂)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (mul_nonneg (sq_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hS_nn)))
            (sum_abs_le_sqrt_mul_norm (v τ₁)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hS_nn))
              (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
      _ = ((d : ℝ) ^ 2 * √(d : ℝ) * √(d : ℝ) * √(d : ℝ)) *
          (Λ_C * ‖V τ₂‖ + Λ_C * (1 + 2 * A.L₀) * ∫ τ₃ in (0 : ℝ)..t, ‖V τ₃‖) *
          ‖v τ₂‖ * ‖v τ₁‖ := by ring
      _ ≤ (d : ℝ) ^ 4 * (Λ_C * ‖V τ₂‖ + Λ_C * (1 + 2 * A.L₀) * ∫ τ₃ in (0 : ℝ)..t, ‖V τ₃‖) *
          ‖v τ₂‖ * ‖v τ₁‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h_d_pow hS_nn) (norm_nonneg _)) (norm_nonneg _)
  let C_V_int : ℝ := ∫ τ₃ in (0 : ℝ)..t, ‖V τ₃‖
  let G₂ : ℝ → ℝ := fun τ₂ ↦
    (d : ℝ) ^ 4 * (Λ_C * ‖V τ₂‖ + Λ_C * (1 + 2 * A.L₀) * C_V_int) * ‖v τ₂‖
  have h1_Vv : IntegrableOn (fun τ₂ ↦ ‖V τ₂‖ * ‖v τ₂‖) (Icc 0 t) :=
    hV_mem.norm.integrable_mul hv_mem.norm
  have h2_v : IntegrableOn (fun τ₂ ↦ ‖v τ₂‖) (Icc 0 t) := hv_mem.norm.integrable one_le_two
  have hG₂_int : IntervalIntegrable G₂ volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht_nonneg]
    have h_eq : (fun τ₂ ↦ ((d : ℝ) ^ 4 * Λ_C) * (‖V τ₂‖ * ‖v τ₂‖) +
        ((d : ℝ) ^ 4 * (Λ_C * (1 + 2 * A.L₀) * C_V_int)) * ‖v τ₂‖) = G₂ := by
      ext τ₂; dsimp only [G₂]; ring
    rw [← h_eq]
    exact (h1_Vv.const_mul _).add (h2_v.const_mul _)
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  have hpr2 : μ.prod μ = volume.restrict (Ioc 0 t ×ˢ Ioc 0 t) := Measure.prod_restrict _ _
  have hI₃_meas : AEStronglyMeasurable (Function.uncurry I₃) (μ.prod μ) := by
    have h_eq : EqOn (Function.uncurry I₃) (fun p : ℝ × ℝ ↦ ∑ k : Fin d, ∑ j : Fin d, ∑ i : Fin d,
        (∫ τ₃ in (0 : ℝ)..p.1, A.chartCovector t
          (cubicIterField A k j i (τ₃ - t) (p.1 - t) (p.2 - t) (y τ₃)) * v τ₃ k) *
          v p.1 j * v p.2 i) (Ioc 0 t ×ˢ Ioc 0 t) :=
      fun p hp ↦ cubic_inner_integral_eq A ht_icc hv_int hy_cont hy_UB
        (Ioc_subset_Icc_self hp.1) (Ioc_subset_Icc_self hp.2)
    have hsum_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        ∑ k : Fin d, ∑ j : Fin d, ∑ i : Fin d,
          (∫ τ₃ in (0 : ℝ)..p.1, A.chartCovector t
            (cubicIterField A k j i (τ₃ - t) (p.1 - t) (p.2 - t) (y τ₃)) * v τ₃ k) *
            v p.1 j * v p.2 i) (μ.prod μ) := by
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
      have hj := (integrableOn_coord hv_int j).mono_set Ioc_subset_Icc_self
      have hi := (integrableOn_coord hv_int i).mono_set Ioc_subset_Icc_self
      exact ((aestronglyMeasurable_cubicPrefix A ht_icc hv_int hy_cont hy_UB k j i).mul
        (hj.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst)).mul
        (hi.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    rw [hpr2] at hsum_meas ⊢
    exact hsum_meas.congr ((ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
      (Eventually.of_forall fun p hp ↦ (h_eq hp).symm))
  have hI₃_prod : IntegrableOn (Function.uncurry I₃) (Icc 0 t ×ˢ Icc 0 t) := by
    have h_ioc : Integrable (Function.uncurry I₃) (μ.prod μ) := by
      have h_dom : Integrable (fun p : ℝ × ℝ ↦ G₂ p.1 * ‖v p.2‖) (μ.prod μ) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_nonneg).mp hG₂_int).mul_prod
          (h2_v.mono_set Ioc_subset_Icc_self)
      refine h_dom.mono' hI₃_meas ?_
      rw [hpr2]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      rw [Real.norm_eq_abs]
      exact h_inner_norm p.1 (Ioc_subset_Icc_self hp.1) p.2 (Ioc_subset_Icc_self hp.2)
    rw [IntegrableOn, Measure.volume_eq_prod,
      ← Measure.restrict_congr_set (Measure.set_prod_ae_eq Ioc_ae_eq_Icc Ioc_ae_eq_Icc),
      ← Measure.prod_restrict]
    exact h_ioc
  have hI₃_slice : ∀ τ₁ ∈ Icc 0 t, IntervalIntegrable (fun τ₂ ↦ I₃ τ₂ τ₁) volume 0 t := by
    intro τ₁ hτ₁
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht_nonneg]
    have h_dom : IntegrableOn (fun τ₂ ↦ G₂ τ₂ * ‖v τ₁‖) (Ioc 0 t) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_nonneg).mp hG₂_int).mul_const _
    have h_meas : AEStronglyMeasurable (fun τ₂ ↦ I₃ τ₂ τ₁) μ := by
      have h_eq : EqOn (fun τ₂ ↦ I₃ τ₂ τ₁)
          (fun τ₂ ↦ ∑ k : Fin d, ∑ j : Fin d, ∑ i : Fin d,
            (∫ τ₃ in (0 : ℝ)..τ₂, A.chartCovector t
              (cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) (y τ₃)) * v τ₃ k) *
              v τ₂ j * v τ₁ i) (Ioc 0 t) :=
        fun τ₂ hτ₂ ↦ cubic_inner_integral_eq A ht_icc hv_int hy_cont hy_UB
          (Ioc_subset_Icc_self hτ₂) hτ₁
      have h_meas_pref : ∀ k j i : Fin d, AEStronglyMeasurable (fun τ₂ ↦
          ∫ τ₃ in (0 : ℝ)..τ₂, A.chartCovector t
            (cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) (y τ₃)) * v τ₃ k) μ := by
        intro k j i
        have h_all_cont : ContinuousOn (fun p : ℝ × ℝ ↦
            A.chartCovector t (cubicIterField A k j i (p.2 - t) (p.1 - t) (τ₁ - t) (y p.2)))
            (Icc 0 t ×ˢ Icc 0 t) :=
          (A.chartCovector t).continuous.continuousOn.comp
            (continuousOn_cubicIterField_comp A ht_icc
              (continuousOn_snd (s := Icc 0 t ×ˢ Icc 0 t))
              (continuousOn_fst (s := Icc 0 t ×ˢ Icc 0 t))
              continuousOn_const
              (hy_cont.comp (continuousOn_snd (s := Icc 0 t ×ˢ Icc 0 t)) fun _ hp ↦ hp.2)
              (fun _ hp ↦ hp.2) (fun _ hp ↦ hp.1) (fun _ _ ↦ hτ₁)
              (fun _ hp ↦ hy_UB _ hp.2) k j i)
            (mapsTo_univ _ _)
        obtain ⟨M, hM⟩ :=
          (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h_all_cont
        have hk := (integrableOn_coord hv_int k).mono_set Ioc_subset_Icc_self
        have h_ind : Integrable ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p ↦
            A.chartCovector t (cubicIterField A k j i (p.2 - t) (p.1 - t) (τ₁ - t) (y p.2)) *
              v p.2 k)) (μ.prod μ) := by
          refine Integrable.indicator ?_ (measurableSet_le measurable_snd measurable_fst)
          rw [hpr2]
          refine (hpr2 ▸ (integrable_const (1 : ℝ)).mul_prod (hk.norm.mul_const (max M 0))).mono'
            (((h_all_cont.mono (prod_mono Ioc_subset_Icc_self
              Ioc_subset_Icc_self)).aestronglyMeasurable
              (measurableSet_Ioc.prod measurableSet_Ioc)).mul
              (hpr2 ▸ (hk.aestronglyMeasurable.comp_quasiMeasurePreserving
                Measure.quasiMeasurePreserving_snd))) ?_
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
          rw [Real.norm_eq_abs, abs_mul, one_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left ((hM p ⟨Ioc_subset_Icc_self hp.1,
            Ioc_subset_Icc_self hp.2⟩).trans (le_max_left M 0)) (abs_nonneg _)
        refine h_ind.integral_prod_left.aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ₂ hτ₂
        rw [intervalIntegral.integral_of_le hτ₂.1.le]
        have h_eq' : (fun τ₃ ↦ ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p ↦
            A.chartCovector t (cubicIterField A k j i (p.2 - t) (p.1 - t) (τ₁ - t) (y p.2)) *
              v p.2 k)) (τ₂, τ₃)) = (Iic τ₂).indicator (fun τ₃ ↦
            A.chartCovector t (cubicIterField A k j i (τ₃ - t) (τ₂ - t) (τ₁ - t) (y τ₃)) *
              v τ₃ k) := by
          ext τ₃; simp [Set.indicator]
        rw [h_eq', MeasureTheory.integral_indicator measurableSet_Iic,
          Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_eq hτ₂.2]
      refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          ((h_meas_pref k j i).mul ((integrableOn_coord hv_int j).mono_set
            Ioc_subset_Icc_self).aestronglyMeasurable).mul_const ((v τ₁).ofLp i)).congr
        ((ae_restrict_iff' measurableSet_Ioc).mpr
          (Eventually.of_forall fun τ₂ hτ₂ ↦ (h_eq hτ₂).symm))
    refine h_dom.mono' h_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ₂ hτ₂
    rw [Real.norm_eq_abs]
    exact h_inner_norm τ₂ (Ioc_subset_Icc_self hτ₂) τ₁ hτ₁
  have h_simp2_le : ‖simplex2Integral t I₃‖ ≤
      ∫ τ₁ in (0 : ℝ)..t, ∫ τ₂ in (0 : ℝ)..t, ‖I₃ τ₂ τ₁‖ :=
    simplex2Integral_norm_le_of_integrableOn_prod ht_nonneg hI₃_prod
      (fun τ₁ hτ₁ ↦ hI₃_slice τ₁ (Ioc_subset_Icc_self hτ₁))
  have hv_norm_int : IntervalIntegrable (fun τ₁ ↦ ‖v τ₁‖) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht_nonneg).mpr
      (hv_mem.norm.integrable one_le_two)
  have h_double_le : (∫ τ₁ in (0 : ℝ)..t, ∫ τ₂ in (0 : ℝ)..t, ‖I₃ τ₂ τ₁‖) ≤
      (∫ τ₂ in (0 : ℝ)..t, G₂ τ₂) * (∫ τ₁ in (0 : ℝ)..t, ‖v τ₁‖) := by
    have h_inner_mono : ∀ τ₁ ∈ Icc 0 t,
        (∫ τ₂ in (0 : ℝ)..t, ‖I₃ τ₂ τ₁‖) ≤ (∫ τ₂ in (0 : ℝ)..t, G₂ τ₂) * ‖v τ₁‖ :=
      fun τ₁ hτ₁ ↦ by
        rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_mono_on ht_nonneg (hI₃_slice τ₁ hτ₁).norm
          (hG₂_int.mul_const _) fun τ₂ hτ₂ ↦ ?_
        rw [Real.norm_eq_abs]
        exact h_inner_norm τ₂ hτ₂ τ₁ hτ₁
    have h_outer_int : IntervalIntegrable (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..t, ‖I₃ τ₂ τ₁‖) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht_nonneg]
      have hpr : (volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t)) =
          volume.restrict (Ioc 0 t ×ˢ Ioc 0 t) := Measure.prod_restrict _ _
      have h_ioc : Integrable (Function.uncurry I₃)
          ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
        rw [hpr]
        exact hI₃_prod.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      exact h_ioc.norm.integral_prod_right.congr ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun τ₁ _ ↦ (intervalIntegral.integral_of_le ht_nonneg).symm))
    calc ∫ τ₁ in (0 : ℝ)..t, ∫ τ₂ in (0 : ℝ)..t, ‖I₃ τ₂ τ₁‖
      _ ≤ ∫ τ₁ in (0 : ℝ)..t, (∫ τ₂ in (0 : ℝ)..t, G₂ τ₂) * ‖v τ₁‖ :=
          intervalIntegral.integral_mono_on ht_nonneg h_outer_int
            (hv_norm_int.const_mul _) h_inner_mono
      _ = (∫ τ₂ in (0 : ℝ)..t, G₂ τ₂) * (∫ τ₁ in (0 : ℝ)..t, ‖v τ₁‖) :=
          intervalIntegral.integral_const_mul _ _
  let L_V : ℝ := √(∫ τ in (0 : ℝ)..t, ‖V τ‖ ^ 2)
  let L_v : ℝ := √(∫ τ in (0 : ℝ)..t, ‖v τ‖ ^ 2)
  have hLV_le : L_V ≤ hNorm t V := by
    rw [hNorm_apply]; refine Real.sqrt_le_sqrt ?_; rw [hNormSq_apply]
    linarith [sq_nonneg ‖V t‖]
  have hLv_sq : L_v ^ 2 ≤ 2 * hNorm t V := by
    rw [Real.sq_sqrt (intervalIntegral.integral_nonneg ht_nonneg fun _ _ ↦ sq_nonneg _)]
    exact admissible_l2_norm_sq_le_hNorm A.hd_pos ht_nonneg hv
  have hCV_le : C_V_int ≤ √t * L_V := l1_norm_le_sqrt_mul_l2 ht_nonneg hV_mem
  have hvL1_le : (∫ τ₁ in (0 : ℝ)..t, ‖v τ₁‖) ≤ √t * L_v :=
    l1_norm_le_sqrt_mul_l2 ht_nonneg hv_mem
  have hG₂_le : (∫ τ₂ in (0 : ℝ)..t, G₂ τ₂) ≤
      (d : ℝ) ^ 4 * (Λ_C + Λ_C * (1 + 2 * A.L₀)) * L_V * L_v := by
    have h_eq : (∫ τ₂ in (0 : ℝ)..t, G₂ τ₂) =
        ((d : ℝ) ^ 4 * Λ_C) * (∫ τ₂ in (0 : ℝ)..t, ‖V τ₂‖ * ‖v τ₂‖) +
          ((d : ℝ) ^ 4 * (Λ_C * (1 + 2 * A.L₀) * C_V_int)) * (∫ τ₂ in (0 : ℝ)..t, ‖v τ₂‖) := by
      have h1 : IntervalIntegrable (fun τ₂ ↦ ((d : ℝ) ^ 4 * Λ_C) * (‖V τ₂‖ * ‖v τ₂‖))
          volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht_nonneg).mpr (h1_Vv.const_mul _)
      have h2 : IntervalIntegrable
          (fun τ₂ ↦ ((d : ℝ) ^ 4 * (Λ_C * (1 + 2 * A.L₀) * C_V_int)) * ‖v τ₂‖) volume 0 t :=
        hv_norm_int.const_mul _
      have hfun : G₂ = fun τ₂ ↦ ((d : ℝ) ^ 4 * Λ_C) * (‖V τ₂‖ * ‖v τ₂‖) +
          ((d : ℝ) ^ 4 * (Λ_C * (1 + 2 * A.L₀) * C_V_int)) * ‖v τ₂‖ := by
        ext τ₂; dsimp only [G₂]; ring
      rw [hfun, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have hcs_Vv := l2_inner_norm_le ht_nonneg hV_mem hv_mem
    have h_sqrt_t_le : √t ≤ 1 :=
      (Real.sqrt_le_sqrt (ht.2.trans A.ht₀_le)).trans_eq Real.sqrt_one
    have hCV_le_one : C_V_int ≤ L_V := by
      calc C_V_int ≤ √t * L_V := hCV_le
        _ ≤ 1 * L_V := mul_le_mul_of_nonneg_right h_sqrt_t_le (Real.sqrt_nonneg _)
        _ = L_V := one_mul _
    have h_term1 : ((d : ℝ) ^ 4 * Λ_C) * (∫ τ₂ in (0 : ℝ)..t, ‖V τ₂‖ * ‖v τ₂‖) ≤
        ((d : ℝ) ^ 4 * Λ_C) * (L_V * L_v) :=
      mul_le_mul_of_nonneg_left hcs_Vv (mul_nonneg (pow_nonneg (Nat.cast_nonneg d) 4) hΛ_C_pos.le)
    have h_term2 : ((d : ℝ) ^ 4 * (Λ_C * (1 + 2 * A.L₀) * C_V_int)) *
        (∫ τ₂ in (0 : ℝ)..t, ‖v τ₂‖) ≤
        ((d : ℝ) ^ 4 * (Λ_C * (1 + 2 * A.L₀))) * (L_V * L_v) := by
      have hvL1_le_one : (∫ τ₂ in (0 : ℝ)..t, ‖v τ₂‖) ≤ L_v := by
        calc (∫ τ₂ in (0 : ℝ)..t, ‖v τ₂‖) ≤ √t * L_v := hvL1_le
          _ ≤ 1 * L_v := mul_le_mul_of_nonneg_right h_sqrt_t_le (Real.sqrt_nonneg _)
          _ = L_v := one_mul _
      have hcoef_nn : 0 ≤ (d : ℝ) ^ 4 * (Λ_C * (1 + 2 * A.L₀)) :=
        mul_nonneg (pow_nonneg (Nat.cast_nonneg d) 4)
          (mul_nonneg hΛ_C_pos.le (by linarith [A.hL₀_pos]))
      calc ((d : ℝ) ^ 4 * (Λ_C * (1 + 2 * A.L₀) * C_V_int)) * (∫ τ₂ in (0 : ℝ)..t, ‖v τ₂‖)
        _ = ((d : ℝ) ^ 4 * (Λ_C * (1 + 2 * A.L₀))) * (C_V_int * (∫ τ₂ in (0 : ℝ)..t, ‖v τ₂‖)) := by
            ring
        _ ≤ ((d : ℝ) ^ 4 * (Λ_C * (1 + 2 * A.L₀))) * (L_V * L_v) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hCV_le_one hvL1_le_one
              (intervalIntegral.integral_nonneg ht_nonneg fun _ _ ↦ norm_nonneg _)
              (Real.sqrt_nonneg _)) hcoef_nn
    rw [h_eq]
    calc ((d : ℝ) ^ 4 * Λ_C) * (∫ τ₂ in (0 : ℝ)..t, ‖V τ₂‖ * ‖v τ₂‖) +
        ((d : ℝ) ^ 4 * (Λ_C * (1 + 2 * A.L₀) * C_V_int)) * (∫ τ₂ in (0 : ℝ)..t, ‖v τ₂‖)
      _ ≤ ((d : ℝ) ^ 4 * Λ_C) * (L_V * L_v) +
          ((d : ℝ) ^ 4 * (Λ_C * (1 + 2 * A.L₀))) * (L_V * L_v) := add_le_add h_term1 h_term2
      _ = (d : ℝ) ^ 4 * (Λ_C + Λ_C * (1 + 2 * A.L₀)) * L_V * L_v := by ring
  have hR_eq : cubicRemainderTerm A t v = simplex2Integral t I₃ := by
    rw [cubicRemainderTerm_def, simplex3Integral_apply, simplex2Integral_apply]
  rw [hR_eq, ← Real.norm_eq_abs]
  have hC_nn : 0 ≤ (d : ℝ) ^ 4 * (Λ_C + Λ_C * (1 + 2 * A.L₀)) :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg d) 4)
      (add_nonneg hΛ_C_pos.le (mul_nonneg hΛ_C_pos.le (by linarith [A.hL₀_pos])))
  have hRHS_nn : 0 ≤ (d : ℝ) ^ 4 * (Λ_C + Λ_C * (1 + 2 * A.L₀)) * L_V * L_v :=
    mul_nonneg (mul_nonneg hC_nn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  calc ‖simplex2Integral t I₃‖
    _ ≤ ∫ τ₁ in (0 : ℝ)..t, ∫ τ₂ in (0 : ℝ)..t, ‖I₃ τ₂ τ₁‖ := h_simp2_le
    _ ≤ (∫ τ₂ in (0 : ℝ)..t, G₂ τ₂) * (∫ τ₁ in (0 : ℝ)..t, ‖v τ₁‖) := h_double_le
    _ ≤ ((d : ℝ) ^ 4 * (Λ_C + Λ_C * (1 + 2 * A.L₀)) * L_V * L_v) * (√t * L_v) :=
        mul_le_mul hG₂_le hvL1_le
          (intervalIntegral.integral_nonneg ht_nonneg fun _ _ ↦ norm_nonneg _) hRHS_nn
    _ = ((d : ℝ) ^ 4 * (Λ_C + Λ_C * (1 + 2 * A.L₀))) * √t * (L_V * L_v ^ 2) := by ring
    _ ≤ ((d : ℝ) ^ 4 * (Λ_C + Λ_C * (1 + 2 * A.L₀))) * √t * (hNorm t V * (2 * hNorm t V)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hLV_le hLv_sq (sq_nonneg _)
          (hNorm_nonneg t V)) (mul_nonneg hC_nn (Real.sqrt_nonneg _))
    _ = (2 * (Λ_C + Λ_C * (1 + 2 * A.L₀)) * (d : ℝ) ^ 4) * √t * hNormSq t V := by
        calc ((d : ℝ) ^ 4 * (Λ_C + Λ_C * (1 + 2 * A.L₀))) * √t * (hNorm t V * (2 * hNorm t V))
          _ = (2 * (Λ_C + Λ_C * (1 + 2 * A.L₀)) * (d : ℝ) ^ 4) * √t * (hNorm t V ^ 2) := by ring
          _ = (2 * (Λ_C + Λ_C * (1 + 2 * A.L₀)) * (d : ℝ) ^ 4) * √t * hNormSq t V := by
              rw [hNorm_sq ht_nonneg V]

/-- **Third-order expansion along the abnormal direction**:
for every `t ∈ (0, A.t₀]` and admissible variation `v`, `a_t(G^t_{q(t)}(v))` expands as
`(1 / 2) * reducedHessian A t v + secondOrderChartTerm A t v + cubicRemainderTerm A t v`,
with uniform estimates `|R^t(v)| ≤ C_R √t ‖V‖_H²` and
`|S^t(v)| ≤ C_S ‖V‖_H (|G^t_{q(t)}(v)| + C_Q t ‖V‖_H)`. -/
theorem cubic_remainder_expansion (A : AdaptedNormalization X q₀ u q lam c) :
    ∃ C_Q > 0, ∃ C_R > 0, ∃ C_S > 0,
      ∀ t ∈ Ioc 0 A.t₀, ∀ v : ℝ → EuclideanSpace ℝ (Fin d),
        IsAdmissibleVariation t v →
          A.chartCovector t (centeredEndpoint A t v) =
            (1 / 2 : ℝ) * reducedHessian A t v +
              secondOrderChartTerm A t v + cubicRemainderTerm A t v ∧
          |cubicRemainderTerm A t v| ≤ C_R * √t * hNormSq t (primitive v) ∧
          |secondOrderChartTerm A t v| ≤
            C_S * hNorm t (primitive v) *
              (‖centeredEndpoint A t v‖ + C_Q * t * hNorm t (primitive v)) := by
  obtain ⟨C_Q, hCQ_pos, hCQ⟩ := defect_estimate A
  obtain ⟨Λ_D, hΛ_D_pos, hΛ_D⟩ := exists_bound_fderiv_transported_and_dTransported A
  obtain ⟨Λ_C, hΛ_C_pos, hΛ_C⟩ := exists_cubicIterField_bounds A
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr A.hd_pos
  let C_R : ℝ := 2 * (Λ_C + Λ_C * (1 + 2 * A.L₀)) * (d : ℝ) ^ 4
  let C_S : ℝ := A.C_ell * (√(d : ℝ) * Λ_D)
  have hCR_pos : 0 < C_R := mul_pos (mul_pos (by positivity)
    (add_pos hΛ_C_pos (mul_pos hΛ_C_pos (by linarith [A.hL₀_pos])))) (pow_pos hd_pos 4)
  refine ⟨C_Q, hCQ_pos, C_R, hCR_pos, C_S,
    mul_pos A.hC_ell_pos (mul_pos (Real.sqrt_pos.mpr hd_pos) hΛ_D_pos), fun t ht v hv ↦ ?_⟩
  have ht_nonneg : 0 ≤ t := ht.1.le
  have ht_icc : t ∈ Icc 0 A.t₀ := ⟨ht_nonneg, ht.2⟩
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let z_t := adaptedBaseChart I q₀ (q t)
  have hz_t_UB : z_t ∈ A.U_B := qt_chart_mem_UB A ht_icc
  obtain ⟨_, hloc_mem, hint_Zy, hsol_y, hend_eq⟩ := localization_admissible A ht hv
  dsimp only at hloc_mem hint_Zy hsol_y hend_eq
  let y : ℝ → F_κ := fun τ ↦
    adaptedBaseChart I q₀ (TauCeti.flowOf A.Y₀ (t - τ)
      (controlledTrajectory A.Y q₀ (fun s ↦ e1Vec d + v s) 0 t τ))
  let Z : ℝ → F_κ → F_κ := fun τ z ↦ ∑ i : Fin d, v τ i • H_joint A i (τ - t, z)
  have hv_mem : MemLp v 2 (volume.restrict (Icc 0 t)) := (isAdmissibleVariation_iff t v).mp hv |>.1
  have hv_int : IntegrableOn v (Icc 0 t) := hv_mem.integrable one_le_two
  have hy_UB : ∀ τ ∈ Icc 0 t, y τ ∈ A.U_B := fun τ hτ ↦
    ball_delta_subset_UB A ht_icc (hloc_mem τ hτ).2.2.1
  have hy_cont : ContinuousOn y (Icc 0 t) := by
    have hc := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le ht_nonneg ▸ hint_Zy)
    rw [uIcc_of_le ht_nonneg] at hc
    exact (continuousOn_const.add hc).congr fun s hs ↦ hsol_y s hs
  have hZy0_int : IntegrableOn (fun τ ↦ Z τ z_t) (Icc 0 t) :=
    integrableOn_Z_at A ht_icc hv_int hz_t_UB
  have hDZ_int : IntegrableOn (fun τ ↦ fderiv ℝ (Z τ) z_t) (Icc 0 t) := by
    have hfd_cont : ∀ i : Fin d,
        ContinuousOn (fun τ ↦ fderiv ℝ (fun z ↦ H_joint A i (τ - t, z)) z_t) (Icc 0 t) :=
      fun i ↦ (continuousOn_fderiv_transportedCoord_prod A i ht_icc).comp
        (continuousOn_id.prodMk continuousOn_const) fun _ hτ ↦ ⟨hτ, hz_t_UB⟩
    have h_eq : EqOn (fun τ ↦ ∑ i : Fin d, v τ i • fderiv ℝ (fun z ↦ H_joint A i (τ - t, z)) z_t)
        (fun τ ↦ fderiv ℝ (Z τ) z_t) (Icc 0 t) := fun τ hτ ↦ by
      have hτ' : τ ∈ Icc 0 A.t₀ := ⟨hτ.1, hτ.2.trans ht.2⟩
      have hd_base : ∀ i : Fin d, HasFDerivAt (fun z ↦ H_joint A i (τ - t, z))
          (fderiv ℝ (fun z ↦ H_joint A i (τ - t, z)) z_t) z_t := fun i ↦ by
        have h_eq_fn : (fun z ↦ H_joint A i (τ - t, z)) = transportedCoord A i t τ :=
          funext fun z ↦ (transportedCoord_apply A i t τ z).symm
        rw [h_eq_fn]
        exact (differentiableAt_transportedCoord A i ht_icc hτ' hz_t_UB).hasFDerivAt
      have hd : HasFDerivAt (Z τ)
          (∑ i : Fin d, v τ i • fderiv ℝ (fun z ↦ H_joint A i (τ - t, z)) z_t) z_t :=
        HasFDerivAt.fun_sum fun i _ ↦ (hd_base i).fun_const_smul (v τ i)
      exact hd.fderiv.symm
    exact (integrableOn_sum_u_smul_continuousOn hv_int hfd_cont).congr_fun h_eq measurableSet_Icc
  have hZ_cd : ∀ τ ∈ Icc 0 t, ContDiffOn ℝ 2 (Z τ) A.U_B := fun τ hτ ↦
    ContDiffOn.sum fun i _ ↦
      ((contDiffOn_transportedCoord_slice A i
        (Icc_subset_shiftedUt' A ht_icc ⟨hτ.1, hτ.2.trans ht.2⟩)).of_le
        (by simp)).const_smul (v τ i) |>.congr fun z _ ↦ by
        simp only [transportedCoord_apply]
  have hvolt := volterra_expansion_two ht_nonneg A.hUB_open hy_UB hint_Zy hZy0_int hDZ_int
    hsol_y hZ_cd (contDiff_id.contDiffOn (s := A.U_B))
  have h_end_eq : centeredEndpoint A t v = y t - z_t := hend_eq.symm
  have h_exp : A.chartCovector t (centeredEndpoint A t v) =
      (1 / 2 : ℝ) * reducedHessian A t v +
        secondOrderChartTerm A t v + cubicRemainderTerm A t v := by
    rw [h_end_eq, map_sub]
    have hvolt' := congrArg (A.chartCovector t) hvolt
    dsimp only [id_eq] at hvolt'
    rw [sub_eq_iff_eq_add', hvolt', map_add, map_add, map_add]
    have h1 : A.chartCovector t (∫ τ₁ in (0 : ℝ)..t, vfApply (Z τ₁) id z_t) = 0 := by
      rw [intervalIntegral.integral_congr fun τ₁ _ ↦ vfApply_id (Z τ₁) z_t]
      simpa only [perturbationVectorField_apply] using
        chartCovector_first_term_eq_zero A ht_icc hv_int
    have h2 : A.chartCovector t
        (simplex2Integral t (fun τ₂ τ₁ ↦ vfApply (Z τ₂) (vfApply (Z τ₁) id) z_t)) =
        (1 / 2 : ℝ) * reducedHessian A t v + secondOrderChartTerm A t v := by
      have hid : ∀ τ₁, vfApply (Z τ₁) (id : F_κ → F_κ) = Z τ₁ :=
        fun τ₁ ↦ funext fun x ↦ vfApply_id (Z τ₁) x
      simp_rw [hid]
      exact chartCovector_second_term_eq A ht_icc hv_int
    have h3 : A.chartCovector t (simplex3Integral t (fun τ₃ τ₂ τ₁ ↦
        vfApply (Z τ₃) (vfApply (Z τ₂) (vfApply (Z τ₁) id)) (y τ₃))) =
        cubicRemainderTerm A t v := by
      have hid : ∀ τ₁, vfApply (Z τ₁) (id : F_κ → F_κ) = Z τ₁ :=
        fun τ₁ ↦ funext fun x ↦ vfApply_id (Z τ₁) x
      simp_rw [hid]
      exact cubic_chartCovector_simplex3_eq A ht_icc hv_int hy_cont hy_UB (fun _ ↦ rfl)
    rw [h1, h2, h3]; ring
  exact ⟨h_exp, cubicRemainderTerm_le A hΛ_C_pos hΛ_C ht hv,
    secondOrderChartTerm_le A hCQ hΛ_D_pos hΛ_D ht hv⟩

end
end Papers.arxiv_2610_10813
