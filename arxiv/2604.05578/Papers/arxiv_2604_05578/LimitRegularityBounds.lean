/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Ariela Briani, Hitoshi
   Ishii, "Fully nonlinear elliptic PDEs in thin domains with oblique-Dirichlet mixed boundary
   conditions", arXiv:2604.05578v1, https://arxiv.org/abs/2604.05578v1, DOI:
   https://doi.org/10.3934/dcds.2026137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05578.LimitProblem

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Analytical and Matrix Bounds for Limit Regularity

Provides bounded-Lipschitz cutoff estimates on `closure Ω`, uniform continuity modulus extraction
on compact `closure Ω`, Frobenius and trace inequalities for limit coefficients, and continuity
lemmas for matrix-valued coefficient maps used in proving `\eqref{l.3}` and Section 7.1 of
`arXiv:2604.05578`.

## Main declarations

* `Papers.«arxiv-2604.05578».exists_bdd_lipschitz_of_isContDiffOnClosure_one`: uniform bound and
  Lipschitz constant on `closure Ω` from `IsContDiffOnClosure 1`.
* `Papers.«arxiv-2604.05578».exists_uniformModulus_of_continuousOn`: modulus of continuity on
  compact `closure Ω`.
* `Papers.«arxiv-2604.05578».exists_bdd_lipschitz_rec_sub`: boundedness and Lipschitz regularity
  of `(g⁺ - g⁻)⁻¹` under `IsHeightRegularity`.
* `Papers.«arxiv-2604.05578».abs_matrixTraceSpatialOp_transpose_mul_sub_le`: trace perturbation
  bound for `tr(σᵀ σ X)` on `SpatialVec N`.

## Source correspondence

Corresponds to `Ver20bliqueDirchletJanuary2026DCDS.tex`
(`arXiv:2604.05578v1`), Section 4.1 (`\label{Limit-prob}`, `\eqref{l.3}`) and Section 7.1.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_05578

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace

section CutoffAndModulusBounds

theorem exists_bdd_lipschitz_of_isContDiffOnClosure_one {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set (SpatialVec N)}
    (hbdd : Bornology.IsBounded Ω) {f : SpatialVec N → F}
    (hf : IsContDiffOnClosure 1 f (closure Ω)) :
    ∃ M ≥ (0 : ℝ), (∀ x ∈ closure Ω, ‖f x‖ ≤ M) ∧
      ∀ x ∈ closure Ω, ∀ x' ∈ closure Ω, ‖f x - f x'‖ ≤ M * ‖x - x'‖ := by
  obtain ⟨U, hU, hKU, hfU⟩ := isContDiffOnClosure_iff.mp hf
  obtain ⟨ψ, hψ, -, hψV, hψcpt, hψU⟩ :=
    IsCompact.exists_contDiff_cutoff hbdd.isCompact_closure hU hKU
  let fExt : SpatialVec N → F := fun x ↦ ψ x • f x
  have hfExt_cd : ContDiff ℝ 1 fExt :=
    hfU.contDiff_smul_of_tsupport_subset hU ((hψ.of_le (by simp)).contDiffOn) hψU
  have hfExt_cpt : HasCompactSupport fExt :=
    hψcpt.mono fun x hx ↦ by
      simp only [fExt, Function.mem_support, ne_eq] at hx ⊢
      exact fun h0 ↦ hx (by simp [h0])
  obtain ⟨C₀, hC₀⟩ := hfExt_cd.continuous.norm.bddAbove_range_of_hasCompactSupport hfExt_cpt.norm
  obtain ⟨C₁, hC₁⟩ :=
    (hfExt_cd.continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
      (hfExt_cpt.fderiv ℝ).norm
  refine ⟨max 0 (max C₀ C₁), le_max_left _ _, fun x hx ↦ ?_, fun x hx x' hx' ↦ ?_⟩
  · have hψ1 : ψ x = 1 := interior_subset (hψV hx)
    have hfx : fExt x = f x := by simp [fExt, hψ1]
    rw [← hfx]
    exact (hC₀ ⟨x, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hψ1 : ψ x = 1 := interior_subset (hψV hx)
    have hψ1' : ψ x' = 1 := interior_subset (hψV hx')
    have hfx : fExt x = f x := by simp [fExt, hψ1]
    have hfx' : fExt x' = f x' := by simp [fExt, hψ1']
    rw [← hfx, ← hfx']
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ (hfExt_cd.differentiable one_ne_zero) y)
      (fun y _ ↦ (hC₁ ⟨y, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _)))
      (mem_univ x') (mem_univ x)

theorem isContDiffOnClosure_of_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m n : WithTop ℕ∞} {K : Set E}
    {f : E → F} (hmn : m ≤ n) (hf : IsContDiffOnClosure n f K) :
    IsContDiffOnClosure m f K := by
  obtain ⟨U, hU, hKU, hfU⟩ := isContDiffOnClosure_iff.mp hf
  exact isContDiffOnClosure_iff.mpr ⟨U, hU, hKU, hfU.of_le hmn⟩

theorem isContDiffOnClosure_fderiv_of_two {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} {f : E → F}
    (hf : IsContDiffOnClosure 2 f K) : IsContDiffOnClosure 1 (fderiv ℝ f) K := by
  obtain ⟨U, hU, hKU, hfU⟩ := isContDiffOnClosure_iff.mp hf
  exact isContDiffOnClosure_iff.mpr ⟨U, hU, hKU, fun x hx ↦
    ((hfU.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).contDiffWithinAt⟩

theorem isContDiffOnClosure_gradient_of_two {N : ℕ} {K : Set (SpatialVec N)}
    {f : SpatialVec N → ℝ} (hf : IsContDiffOnClosure 2 f K) :
    IsContDiffOnClosure 1 (∇ f) K := by
  obtain ⟨U, hU, hKU, hfU⟩ := isContDiffOnClosure_iff.mp hf
  refine isContDiffOnClosure_iff.mpr ⟨U, hU, hKU, fun x hx ↦ ?_⟩
  exact ((hfU.contDiffAt (hU.mem_nhds hx)).gradient_right (m := 1) (by norm_num)).contDiffWithinAt

theorem exists_uniformModulus_of_continuousOn {N : ℕ} {Ω : Set (SpatialVec N)}
    (hbdd : Bornology.IsBounded Ω) {h : SpatialVec N → ℝ} (hh : ContinuousOn h (closure Ω)) :
    ∃ ω : ℝ → ℝ, IsUniformModulus ω ∧
      ∀ x ∈ closure Ω, ∀ x' ∈ closure Ω, |h x - h x'| ≤ ω ‖x - x'‖ := by
  have hK := hbdd.isCompact_closure
  have hu := hK.uniformContinuousOn_of_continuous hh
  let S : ℝ → Set ℝ := fun t ↦
    insert 0 {d : ℝ | ∃ x ∈ closure Ω, ∃ x' ∈ closure Ω, ‖x - x'‖ ≤ t ∧ d = |h x - h x'|}
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn hh
  let M : ℝ := max 0 (2 * M₁)
  have hM0 : 0 ≤ M := le_max_left _ _
  have hS_bdd : ∀ t : ℝ, BddAbove (S t) := fun t ↦ by
    refine ⟨M, ?_⟩
    rintro d (rfl | ⟨x, hx, x', hx', _, rfl⟩)
    · exact hM0
    · have a1 := Real.norm_eq_abs _ ▸ hM₁ x hx
      have a2 := Real.norm_eq_abs _ ▸ hM₁ x' hx'
      exact (abs_sub _ _).trans (by linarith [le_max_right 0 (2 * M₁)])
  let ω : ℝ → ℝ := fun t ↦ sSup (S t)
  have hw_nn : ∀ t : ℝ, 0 ≤ ω t := fun t ↦ le_csSup (hS_bdd t) (Or.inl rfl)
  have hw0 : ω 0 = 0 := by
    refine le_antisymm (csSup_le (Set.insert_nonempty _ _) ?_) (hw_nn 0)
    rintro d (rfl | ⟨x, _, x', _, hle, rfl⟩)
    · exact le_rfl
    · simp [sub_eq_zero.mp (norm_le_zero_iff.mp hle)]
  refine ⟨ω, isUniformModulus_iff.mpr ⟨hw0, fun t _ ↦ hw_nn t, ?_, ?_⟩, fun x hx x' hx' ↦ ?_⟩
  · intro a _ b _ hab
    refine csSup_le_csSup (hS_bdd b) (Set.insert_nonempty _ _) ?_
    rintro d (rfl | ⟨x, hx, x', hx', hle, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨x, hx, x', hx', hle.trans hab, rfl⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    rw [Metric.uniformContinuousOn_iff] at hu
    obtain ⟨δ, hδ, hd⟩ := hu (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun t ht_mem ht_dist ↦ ?_⟩
    have ht_lt : t < δ := by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mem_Ici.mp ht_mem)] at ht_dist
    have hle_half : ω t ≤ ε / 2 := by
      refine csSup_le (Set.insert_nonempty _ _) ?_
      rintro d (rfl | ⟨x, hx, x', hx', hle, rfl⟩)
      · exact (half_pos hε).le
      · have hdist : dist x x' < δ := by rw [dist_eq_norm]; exact hle.trans_lt ht_lt
        exact (Real.dist_eq _ _ ▸ hd x hx x' hx' hdist).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hw_nn t)]
    linarith
  · exact le_csSup (hS_bdd ‖x - x'‖) (Or.inr ⟨x, hx, x', hx', le_rfl, rfl⟩)

theorem exists_bdd_lipschitz_rec_sub {N : ℕ} {Ω : Set (SpatialVec N)}
    (hbdd : Bornology.IsBounded Ω) {gMinus gPlus : SpatialVec N → ℝ}
    (hh : IsHeightRegularity Ω gMinus gPlus) :
    ∃ D ≥ (0 : ℝ), (∀ x ∈ closure Ω, |(gPlus x - gMinus x)⁻¹| ≤ D) ∧
      ∀ x ∈ closure Ω, ∀ x' ∈ closure Ω,
        |(gPlus x - gMinus x)⁻¹ - (gPlus x' - gMinus x')⁻¹| ≤ D * ‖x - x'‖ := by
  obtain ⟨hgM_cd, hgP_cd, hlt⟩ := isHeightRegularity_iff.mp hh
  obtain ⟨M₁, hM₁_nn, -, hM₁_lip⟩ :=
    exists_bdd_lipschitz_of_isContDiffOnClosure_one hbdd hgM_cd
  obtain ⟨M₂, hM₂_nn, -, hM₂_lip⟩ :=
    exists_bdd_lipschitz_of_isContDiffOnClosure_one hbdd hgP_cd
  rcases (closure Ω).eq_empty_or_nonempty with hempty | hne
  · exact ⟨0, le_rfl, fun x hx ↦ (hempty ▸ hx).elim, fun x hx ↦ (hempty ▸ hx).elim⟩
  have hcont : ContinuousOn (fun x ↦ gPlus x - gMinus x) (closure Ω) :=
    hgP_cd.continuousOn.sub hgM_cd.continuousOn
  obtain ⟨x₀, hx₀, hmin⟩ := hbdd.isCompact_closure.exists_isMinOn hne hcont
  set δ : ℝ := gPlus x₀ - gMinus x₀
  have hδ : 0 < δ := sub_pos.mpr (hlt x₀ hx₀)
  have hge : ∀ x ∈ closure Ω, δ ≤ gPlus x - gMinus x := fun x hx ↦ hmin hx
  let D : ℝ := max δ⁻¹ (δ⁻¹ ^ 2 * (M₂ + M₁))
  refine ⟨D, le_trans (by positivity) (le_max_left _ _), fun x hx ↦ ?_, fun x hx x' hx' ↦ ?_⟩
  · have hx_pos : 0 < gPlus x - gMinus x := sub_pos.mpr (hlt x hx)
    rw [abs_of_pos (inv_pos.mpr hx_pos)]
    exact ((inv_le_inv₀ hx_pos hδ).mpr (hge x hx)).trans (le_max_left _ _)
  · have hx_pos : 0 < gPlus x - gMinus x := sub_pos.mpr (hlt x hx)
    have hx'_pos : 0 < gPlus x' - gMinus x' := sub_pos.mpr (hlt x' hx')
    have hid : (gPlus x - gMinus x)⁻¹ - (gPlus x' - gMinus x')⁻¹ =
        ((gPlus x' - gPlus x) - (gMinus x' - gMinus x)) /
          ((gPlus x - gMinus x) * (gPlus x' - gMinus x')) := by
      field_simp [hx_pos.ne', hx'_pos.ne']; ring
    rw [hid, abs_div, abs_of_pos (mul_pos hx_pos hx'_pos)]
    have hnum : |(gPlus x' - gPlus x) - (gMinus x' - gMinus x)| ≤ (M₂ + M₁) * ‖x - x'‖ := by
      have h1 : |gPlus x' - gPlus x| ≤ M₂ * ‖x - x'‖ := by
        simpa [Real.norm_eq_abs, norm_sub_rev x' x] using hM₂_lip x' hx' x hx
      have h2 : |gMinus x' - gMinus x| ≤ M₁ * ‖x - x'‖ := by
        simpa [Real.norm_eq_abs, norm_sub_rev x' x] using hM₁_lip x' hx' x hx
      exact (abs_sub _ _).trans (by linarith)
    have hden : δ ^ 2 ≤ (gPlus x - gMinus x) * (gPlus x' - gMinus x') := by
      have h1 := hge x hx; have h2 := hge x' hx'; nlinarith [hδ]
    calc |(gPlus x' - gPlus x) - (gMinus x' - gMinus x)| /
          ((gPlus x - gMinus x) * (gPlus x' - gMinus x'))
        ≤ ((M₂ + M₁) * ‖x - x'‖) / δ ^ 2 :=
          div_le_div₀ (mul_nonneg (add_nonneg hM₂_nn hM₁_nn) (norm_nonneg _))
            hnum (sq_pos_of_pos hδ) hden
      _ = (δ⁻¹ ^ 2 * (M₂ + M₁)) * ‖x - x'‖ := by rw [div_eq_mul_inv, inv_pow]; ring
      _ ≤ D * ‖x - x'‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end CutoffAndModulusBounds

section MatrixAndContinuityBounds

theorem spatialOpToMatrix_sub {N : ℕ} (X Y : SpatialVec N →L[ℝ] SpatialVec N) :
    spatialOpToMatrix (X - Y) = spatialOpToMatrix X - spatialOpToMatrix Y := by
  rw [spatialOpToMatrix_def, spatialOpToMatrix_def, spatialOpToMatrix_def, map_sub]

theorem norm_rowVecToThin_zero_sub {N : ℕ} (x x' : SpatialVec N) :
    ‖rowVecToThin x 0 - rowVecToThin x' 0‖ = ‖x - x'‖ := by
  have hsq : ‖rowVecToThin x 0 - rowVecToThin x' 0‖ ^ 2 = ‖x - x'‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [rowVecToThin_apply]
  simpa [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hsq

theorem mem_thinProd_zero {N : ℕ} {Ω : Set (SpatialVec N)} {x : SpatialVec N}
    (hx : x ∈ closure Ω) : rowVecToThin x 0 ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1) := by
  rw [mem_thinProd_iff]; simp only [rowVecToThin_apply]; exact ⟨hx, by norm_num⟩

theorem abs_snd_le_thinVec {N : ℕ} (z : ThinVec N) : |z.snd| ≤ ‖z‖ := by
  have hsq : |z.snd| ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [sq_abs, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hrt

theorem frobenius_norm_sq_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  simp [Real.norm_eq_abs]

theorem continuousOn_matrix_iff {N m n : ℕ} {K : Set (SpatialVec N)}
    {F : SpatialVec N → Matrix (Fin m) (Fin n) ℝ} :
    ContinuousOn F K ↔ ∀ i j, ContinuousOn (fun x ↦ F x i j) K := by
  change ContinuousOn (fun x (i : Fin m) (j : Fin n) ↦ F x i j) K ↔
    ∀ i j, ContinuousOn (fun x ↦ F x i j) K
  rw [continuousOn_pi]
  exact forall_congr' fun i ↦ continuousOn_pi

theorem continuousOn_matrix_transpose {N m n : ℕ} {K : Set (SpatialVec N)}
    {F : SpatialVec N → Matrix (Fin m) (Fin n) ℝ} (hF : ContinuousOn F K) :
    ContinuousOn (fun x ↦ (F x)ᵀ) K := by
  rw [continuousOn_matrix_iff] at hF ⊢
  exact fun i j ↦ hF j i

theorem continuousOn_matrix_mul {N m k n : ℕ} {K : Set (SpatialVec N)}
    {A : SpatialVec N → Matrix (Fin m) (Fin k) ℝ}
    {B : SpatialVec N → Matrix (Fin k) (Fin n) ℝ}
    (hA : ContinuousOn A K) (hB : ContinuousOn B K) :
    ContinuousOn (fun x ↦ A x * B x) K := by
  rw [continuousOn_matrix_iff] at hA hB ⊢
  intro i j
  simp_rw [Matrix.mul_apply]
  exact continuousOn_finsetSum _ fun a _ ↦ (hA i a).mul (hB a j)

theorem continuousOn_matrix_toEuclideanLin {N m n : ℕ} {K : Set (SpatialVec N)}
    {M_f : SpatialVec N → Matrix (Fin m) (Fin n) ℝ}
    {v_f : SpatialVec N → EuclideanSpace ℝ (Fin n)}
    (hM : ContinuousOn M_f K) (hv : ContinuousOn v_f K) :
    ContinuousOn (fun x ↦ Matrix.toEuclideanLin (M_f x) (v_f x)) K := by
  have heqv : (fun x ↦ Matrix.toEuclideanLin (M_f x) (v_f x)) =
      fun x ↦ WithLp.toLp 2 (fun i : Fin m ↦ ∑ j : Fin n, M_f x i j * v_f x j) := by
    ext x i; simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  rw [heqv]
  rw [continuousOn_matrix_iff] at hM
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp_continuousOn
    (continuousOn_pi.mpr fun i ↦ ?_)
  exact continuousOn_finsetSum _ fun j _ ↦
    (hM i j).mul ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp_continuousOn hv)

theorem norm_obliqueProjMat_le {N : ℕ} {γ₀ : SpatialVec N → SpatialVec N} {x : SpatialVec N}
    {M : ℝ} (hM : 0 ≤ M) (hγ : ‖γ₀ x‖ ≤ M) :
    ‖obliqueProjMat γ₀ x‖ ≤ Real.sqrt (N : ℝ) + M := by
  have hsq : ‖obliqueProjMat γ₀ x‖ ^ 2 ≤ (Real.sqrt (N : ℝ) + M) ^ 2 := by
    rw [frobenius_norm_sq_eq]
    simp_rw [Fin.sum_univ_castSucc, obliqueProjMat_last, obliqueProjMat_castSucc]
    have hsum_diag : ∑ i : Fin N, (∑ k : Fin N, (if i = k then (1 : ℝ) else 0) ^ 2 +
        (-(γ₀ x i)) ^ 2) = (N : ℝ) + ‖γ₀ x‖ ^ 2 := by
      have h1 : ∀ i : Fin N, ∑ k : Fin N, (if i = k then (1 : ℝ) else 0) ^ 2 = 1 := fun i ↦ by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki.symm]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, neg_sq]
      congr 1; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    rw [hsum_diag]
    have hγsq : ‖γ₀ x‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hγ 2
    have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
    nlinarith [Real.sqrt_nonneg (N : ℝ), hsqN]
  have hnn : 0 ≤ Real.sqrt (N : ℝ) + M := add_nonneg (Real.sqrt_nonneg _) hM
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hnn] using Real.sqrt_le_sqrt hsq

theorem norm_obliqueProjMat_sub_eq {N : ℕ} (γ₀ : SpatialVec N → SpatialVec N)
    (x x' : SpatialVec N) :
    ‖obliqueProjMat γ₀ x - obliqueProjMat γ₀ x'‖ = ‖γ₀ x - γ₀ x'‖ := by
  have hsq : ‖obliqueProjMat γ₀ x - obliqueProjMat γ₀ x'‖ ^ 2 = ‖γ₀ x - γ₀ x'‖ ^ 2 := by
    rw [frobenius_norm_sq_eq]
    simp_rw [Fin.sum_univ_castSucc, Matrix.sub_apply, obliqueProjMat_last, obliqueProjMat_castSucc]
    have h0 : ∀ i : Fin N, ∑ k : Fin N,
        ((if i = k then (1 : ℝ) else 0) - if i = k then 1 else 0) ^ 2 = 0 := fun i ↦ by simp
    simp_rw [h0, zero_add]
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs]; ring
  simpa [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hsq

theorem norm_jacGammaLiftMat_eq {N : ℕ} (γ₀ : SpatialVec N → SpatialVec N)
    (x : SpatialVec N) :
    ‖jacGammaLiftMat γ₀ x‖ = ‖spatialOpToMatrix (fderiv ℝ γ₀ x)‖ := by
  have hsq : ‖jacGammaLiftMat γ₀ x‖ ^ 2 = ‖spatialOpToMatrix (fderiv ℝ γ₀ x)‖ ^ 2 := by
    rw [frobenius_norm_sq_eq, frobenius_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Fin.sum_univ_castSucc]
  simpa [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hsq

theorem norm_jacGammaLiftMat_sub_eq {N : ℕ} (γ₀ : SpatialVec N → SpatialVec N)
    (x x' : SpatialVec N) :
    ‖jacGammaLiftMat γ₀ x - jacGammaLiftMat γ₀ x'‖ =
      ‖spatialOpToMatrix (fderiv ℝ γ₀ x) - spatialOpToMatrix (fderiv ℝ γ₀ x')‖ := by
  have hsq : ‖jacGammaLiftMat γ₀ x - jacGammaLiftMat γ₀ x'‖ ^ 2 =
      ‖spatialOpToMatrix (fderiv ℝ γ₀ x) - spatialOpToMatrix (fderiv ℝ γ₀ x')‖ ^ 2 := by
    rw [frobenius_norm_sq_eq, frobenius_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Fin.sum_univ_castSucc]
  simpa [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hsq

theorem norm_spatialOpToMatrix_le {N : ℕ} (X : SpatialVec N →L[ℝ] SpatialVec N) :
    ‖spatialOpToMatrix X‖ ≤ (N : ℝ) * ‖X‖ := by
  have hsq : ‖spatialOpToMatrix X‖ ^ 2 ≤ ((N : ℝ) * ‖X‖) ^ 2 := by
    rw [frobenius_norm_sq_eq]
    have hterm : ∀ i j : Fin N, (spatialOpToMatrix X i j) ^ 2 ≤ ‖X‖ ^ 2 := fun i j ↦ by
      rw [spatialOpToMatrix_apply]
      have h1 : |⟪X (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ| ≤ ‖X‖ := by
        calc |⟪X (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ|
            ≤ ‖X (EuclideanSpace.single j 1)‖ * ‖EuclideanSpace.single i 1‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (‖X‖ * ‖EuclideanSpace.single j 1‖) * ‖EuclideanSpace.single i 1‖ :=
              mul_le_mul_of_nonneg_right (X.le_opNorm _) (norm_nonneg _)
          _ = ‖X‖ := by simp [PiLp.norm_single]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc ∑ i : Fin N, ∑ j : Fin N, (spatialOpToMatrix X i j) ^ 2
        ≤ ∑ _i : Fin N, ∑ _j : Fin N, ‖X‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = ((N : ℝ) * ‖X‖) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hnn : 0 ≤ (N : ℝ) * ‖X‖ := mul_nonneg (Nat.cast_nonneg N) (norm_nonneg X)
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hnn] using Real.sqrt_le_sqrt hsq

theorem norm_toEuclideanLin_mat_le {m n : ℕ}
    (S : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin S v‖ ≤ ‖S‖ * ‖v‖ := by
  have hsq : ‖Matrix.toEuclideanLin S v‖ ^ 2 ≤ (‖S‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrow : ∀ i : Fin m, ‖(Matrix.toEuclideanLin S v) i‖ ^ 2 ≤
        (∑ j : Fin n, S i j ^ 2) * ‖v‖ ^ 2 := fun i ↦ by
      have happ : (Matrix.toEuclideanLin S v) i = ∑ j : Fin n, S i j * v j := by
        simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      rw [Real.norm_eq_abs, happ]
      calc |∑ j : Fin n, S i j * v j| ^ 2
          ≤ (∑ j : Fin n, |S i j * v j|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2
        _ ≤ (∑ j : Fin n, |S i j| ^ 2) * (∑ j : Fin n, |v j| ^ 2) := by
            simpa only [abs_mul] using
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ |S i j|) (fun j ↦ |v j|)
        _ = (∑ j : Fin n, S i j ^ 2) * ‖v‖ ^ 2 := by
            simp_rw [sq_abs]; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    calc ∑ i : Fin m, ‖(Matrix.toEuclideanLin S v) i‖ ^ 2
        ≤ ∑ i : Fin m, (∑ j : Fin n, S i j ^ 2) * ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (∑ i : Fin m, ∑ j : Fin n, S i j ^ 2) * ‖v‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = (‖S‖ * ‖v‖) ^ 2 := by rw [← frobenius_norm_sq_eq S]; ring
  have hnn : 0 ≤ ‖S‖ * ‖v‖ := mul_nonneg (norm_nonneg S) (norm_nonneg v)
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hnn] using Real.sqrt_le_sqrt hsq

theorem abs_trace_mul_le_frobenius {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    |(A * B).trace| ≤ ‖A‖ * ‖B‖ := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  have h1 : |∑ i : Fin m, ∑ j : Fin n, A i j * B j i| ≤
      ∑ i : Fin m, ∑ j : Fin n, |A i j| * |B j i| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _))
  have hsq : (∑ i : Fin m, ∑ j : Fin n, |A i j| * |B j i|) ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin n))
      (fun p ↦ |A p.1 p.2|) (fun p ↦ |B p.2 p.1|)
    have hsum1 : ∑ p : Fin m × Fin n, |A p.1 p.2| * |B p.2 p.1| =
        ∑ i : Fin m, ∑ j : Fin n, |A i j| * |B j i| := Fintype.sum_prod_type _
    have hA_sq : ∑ p : Fin m × Fin n, |A p.1 p.2| ^ 2 = ‖A‖ ^ 2 := by
      rw [Fintype.sum_prod_type, frobenius_norm_sq_eq]; simp_rw [sq_abs]
    have hB_sq : ∑ p : Fin m × Fin n, |B p.2 p.1| ^ 2 = ‖B‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, frobenius_norm_sq_eq]; simp_rw [sq_abs]
    rw [hsum1, hA_sq, hB_sq] at hcs
    linarith [hcs, show ‖A‖ ^ 2 * ‖B‖ ^ 2 = (‖A‖ * ‖B‖) ^ 2 by ring]
  have h2 := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_sq (mul_nonneg (norm_nonneg A) (norm_nonneg B))] at h2
  exact h1.trans h2

theorem norm_limitLiftMatC_le {N : ℕ} (gMinus gPlus : SpatialVec N → ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (β₀ lPlus lMinus : SpatialVec N → ℝ)
    (x : SpatialVec N) :
    ‖limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x‖ ≤
      |limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus x| + 2 * ‖∇ β₀ x‖ := by
  have hsq : ‖limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x‖ ^ 2 ≤
      (|limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus x| + 2 * ‖∇ β₀ x‖) ^ 2 := by
    rw [frobenius_norm_sq_eq, limitLiftMatC_def]
    simp only [Fin.sum_univ_castSucc, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    have hnorm_sq : ∑ a : Fin N, ∇ β₀ x a ^ 2 = ‖∇ β₀ x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    simp only [zero_add, hnorm_sq]
    nlinarith [abs_nonneg (limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus x), norm_nonneg (∇ β₀ x),
      sq_abs (limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus x)]
  have hnn : 0 ≤ |limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus x| + 2 * ‖∇ β₀ x‖ := by positivity
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hnn] at hrt

theorem norm_limitLiftMatC_sub_le {N : ℕ} (gMinus gPlus : SpatialVec N → ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (β₀ lPlus lMinus : SpatialVec N → ℝ)
    (x x' : SpatialVec N) :
    ‖limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x -
        limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x'‖ ≤
      |limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus x -
        limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus x'| + 2 * ‖∇ β₀ x - ∇ β₀ x'‖ := by
  have hsq : ‖limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x -
        limitLiftMatC gMinus gPlus γ₀ β₀ lPlus lMinus x'‖ ^ 2 ≤
      (|limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus x -
        limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus x'| + 2 * ‖∇ β₀ x - ∇ β₀ x'‖) ^ 2 := by
    rw [frobenius_norm_sq_eq, limitLiftMatC_def, limitLiftMatC_def]
    simp only [Fin.sum_univ_castSucc, Matrix.sub_apply, Matrix.of_apply, Fin.lastCases_castSucc,
      Fin.lastCases_last, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    have hnorm_sq : ∑ a : Fin N, (∇ β₀ x a - ∇ β₀ x' a) ^ 2 = ‖∇ β₀ x - ∇ β₀ x'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    simp only [zero_add, hnorm_sq]
    nlinarith [abs_nonneg (limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus x -
        limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus x'), norm_nonneg (∇ β₀ x - ∇ β₀ x'),
      sq_abs (limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus x -
        limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus x')]
  have hnn : 0 ≤ |limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus x -
      limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus x'| + 2 * ‖∇ β₀ x - ∇ β₀ x'‖ := by positivity
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hnn] at hrt

theorem abs_matrixTraceSpatialOp_transpose_mul_sub_le {N k : ℕ}
    (σ₁ σ₂ : Matrix (Fin k) (Fin N) ℝ) (X₁ X₂ : SpatialVec N →L[ℝ] SpatialVec N) :
    |matrixTraceSpatialOp (σ₁ᵀ * σ₁) X₁ - matrixTraceSpatialOp (σ₂ᵀ * σ₂) X₂| ≤
      ‖X₁ - X₂‖ * ‖σ₁‖ ^ 2 + ‖X₂‖ * ‖σ₁ - σ₂‖ * (‖σ₁‖ + ‖σ₂‖) := by
  rw [matrixTraceSpatialOp_transpose_mul, matrixTraceSpatialOp_transpose_mul,
    ← Finset.sum_sub_distrib]
  let r₁ : Fin k → SpatialVec N := fun i ↦ WithLp.toLp 2 (σ₁ i)
  let r₂ : Fin k → SpatialVec N := fun i ↦ WithLp.toLp 2 (σ₂ i)
  have hsum_sq : ∀ S : Matrix (Fin k) (Fin N) ℝ,
      ∑ i : Fin k, ‖(WithLp.toLp 2 (S i) : SpatialVec N)‖ ^ 2 = ‖S‖ ^ 2 := fun S ↦ by
    rw [frobenius_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  have hterm : ∀ i : Fin k, |⟪X₁ (r₁ i), r₁ i⟫_ℝ - ⟪X₂ (r₂ i), r₂ i⟫_ℝ| ≤
      ‖X₁ - X₂‖ * ‖r₁ i‖ ^ 2 + ‖X₂‖ * ‖r₁ i - r₂ i‖ * (‖r₁ i‖ + ‖r₂ i‖) := fun i ↦ by
    have hid : ⟪X₁ (r₁ i), r₁ i⟫_ℝ - ⟪X₂ (r₂ i), r₂ i⟫_ℝ =
        ⟪(X₁ - X₂) (r₁ i), r₁ i⟫_ℝ + ⟪X₂ (r₁ i - r₂ i), r₁ i⟫_ℝ +
          ⟪X₂ (r₂ i), r₁ i - r₂ i⟫_ℝ := by
      simp only [sub_apply, inner_sub_left, map_sub, inner_sub_right]; ring
    have h1 : |⟪(X₁ - X₂) (r₁ i), r₁ i⟫_ℝ| ≤ ‖X₁ - X₂‖ * ‖r₁ i‖ ^ 2 := by
      calc |⟪(X₁ - X₂) (r₁ i), r₁ i⟫_ℝ|
          ≤ ‖(X₁ - X₂) (r₁ i)‖ * ‖r₁ i‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖X₁ - X₂‖ * ‖r₁ i‖) * ‖r₁ i‖ :=
            mul_le_mul_of_nonneg_right ((X₁ - X₂).le_opNorm _) (norm_nonneg _)
        _ = ‖X₁ - X₂‖ * ‖r₁ i‖ ^ 2 := by ring
    have h2 : |⟪X₂ (r₁ i - r₂ i), r₁ i⟫_ℝ| ≤ ‖X₂‖ * ‖r₁ i - r₂ i‖ * ‖r₁ i‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (X₂.le_opNorm _) (norm_nonneg _))
    have h3 : |⟪X₂ (r₂ i), r₁ i - r₂ i⟫_ℝ| ≤ ‖X₂‖ * ‖r₁ i - r₂ i‖ * ‖r₂ i‖ :=
      (abs_real_inner_le_norm _ _).trans (by
        calc ‖X₂ (r₂ i)‖ * ‖r₁ i - r₂ i‖ ≤ (‖X₂‖ * ‖r₂ i‖) * ‖r₁ i - r₂ i‖ :=
              mul_le_mul_of_nonneg_right (X₂.le_opNorm _) (norm_nonneg _)
          _ = ‖X₂‖ * ‖r₁ i - r₂ i‖ * ‖r₂ i‖ := by ring)
    rw [hid]
    linarith [abs_add_le (⟪(X₁ - X₂) (r₁ i), r₁ i⟫_ℝ + ⟪X₂ (r₁ i - r₂ i), r₁ i⟫_ℝ)
      ⟪X₂ (r₂ i), r₁ i - r₂ i⟫_ℝ,
      abs_add_le ⟪(X₁ - X₂) (r₁ i), r₁ i⟫_ℝ ⟪X₂ (r₁ i - r₂ i), r₁ i⟫_ℝ]
  have hsum_diff : ∑ i : Fin k, ‖r₁ i - r₂ i‖ ^ 2 = ‖σ₁ - σ₂‖ ^ 2 := by
    have heq : ∀ i : Fin k, r₁ i - r₂ i = WithLp.toLp 2 ((σ₁ - σ₂) i) := fun _ ↦ rfl
    simp_rw [heq]; exact hsum_sq (σ₁ - σ₂)
  have hsum_prod : ∀ a b : Fin k → ℝ,
      ∑ i : Fin k, a i * b i ≤ Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2) := fun a b ↦ by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b)
  have hcs1 : ∑ i : Fin k, ‖r₁ i - r₂ i‖ * ‖r₁ i‖ ≤ ‖σ₁ - σ₂‖ * ‖σ₁‖ := by
    refine (hsum_prod _ _).trans_eq ?_
    rw [hsum_diff, hsum_sq σ₁, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hcs2 : ∑ i : Fin k, ‖r₁ i - r₂ i‖ * ‖r₂ i‖ ≤ ‖σ₁ - σ₂‖ * ‖σ₂‖ := by
    refine (hsum_prod _ _).trans_eq ?_
    rw [hsum_diff, hsum_sq σ₂, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  calc |∑ i : Fin k, (⟪X₁ (r₁ i), r₁ i⟫_ℝ - ⟪X₂ (r₂ i), r₂ i⟫_ℝ)|
      ≤ ∑ i : Fin k, |⟪X₁ (r₁ i), r₁ i⟫_ℝ - ⟪X₂ (r₂ i), r₂ i⟫_ℝ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin k, (‖X₁ - X₂‖ * ‖r₁ i‖ ^ 2 + ‖X₂‖ * ‖r₁ i - r₂ i‖ * (‖r₁ i‖ + ‖r₂ i‖)) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ‖X₁ - X₂‖ * (∑ i : Fin k, ‖r₁ i‖ ^ 2) +
          ‖X₂‖ * ((∑ i : Fin k, ‖r₁ i - r₂ i‖ * ‖r₁ i‖) +
            (∑ i : Fin k, ‖r₁ i - r₂ i‖ * ‖r₂ i‖)) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, Finset.sum_add_distrib,
          mul_assoc, ← Finset.mul_sum]
    _ ≤ ‖X₁ - X₂‖ * ‖σ₁‖ ^ 2 + ‖X₂‖ * (‖σ₁ - σ₂‖ * ‖σ₁‖ + ‖σ₁ - σ₂‖ * ‖σ₂‖) := by
        rw [hsum_sq σ₁]; gcongr
    _ = ‖X₁ - X₂‖ * ‖σ₁‖ ^ 2 + ‖X₂‖ * ‖σ₁ - σ₂‖ * (‖σ₁‖ + ‖σ₂‖) := by ring

theorem limitAuxVec_bounds {N : ℕ} {Ω : Set (SpatialVec N)}
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ kPlus kMinus : SpatialVec N → SpatialVec N)
    {Mγ MDγ MkP MkM MgM MgP Mrec : ℝ}
    (hMDγ_nn : 0 ≤ MDγ) (hMgM_nn : 0 ≤ MgM) (hMgP_nn : 0 ≤ MgP) (hMrec_nn : 0 ≤ Mrec)
    (hMγ_b : ∀ x ∈ closure Ω, ‖γ₀ x‖ ≤ Mγ)
    (hMγ_lip : ∀ x ∈ closure Ω, ∀ x' ∈ closure Ω, ‖γ₀ x - γ₀ x'‖ ≤ Mγ * ‖x - x'‖)
    (hMDγ_b : ∀ x ∈ closure Ω, ‖fderiv ℝ γ₀ x‖ ≤ MDγ)
    (hMDγ_lip : ∀ x ∈ closure Ω, ∀ x' ∈ closure Ω,
      ‖fderiv ℝ γ₀ x - fderiv ℝ γ₀ x'‖ ≤ MDγ * ‖x - x'‖)
    (hMkP_b : ∀ x ∈ closure Ω, ‖kPlus x‖ ≤ MkP)
    (hMkP_lip : ∀ x ∈ closure Ω, ∀ x' ∈ closure Ω, ‖kPlus x - kPlus x'‖ ≤ MkP * ‖x - x'‖)
    (hMkM_b : ∀ x ∈ closure Ω, ‖kMinus x‖ ≤ MkM)
    (hMkM_lip : ∀ x ∈ closure Ω, ∀ x' ∈ closure Ω, ‖kMinus x - kMinus x'‖ ≤ MkM * ‖x - x'‖)
    (hMgM_b : ∀ x ∈ closure Ω, ‖gMinus x‖ ≤ MgM)
    (hMgM_lip : ∀ x ∈ closure Ω, ∀ x' ∈ closure Ω, ‖gMinus x - gMinus x'‖ ≤ MgM * ‖x - x'‖)
    (hMgP_b : ∀ x ∈ closure Ω, ‖gPlus x‖ ≤ MgP)
    (hMgP_lip : ∀ x ∈ closure Ω, ∀ x' ∈ closure Ω, ‖gPlus x - gPlus x'‖ ≤ MgP * ‖x - x'‖)
    (hMrec_b : ∀ x ∈ closure Ω, |(gPlus x - gMinus x)⁻¹| ≤ Mrec)
    (hMrec_lip : ∀ x ∈ closure Ω, ∀ x' ∈ closure Ω,
      |(gPlus x - gMinus x)⁻¹ - (gPlus x' - gMinus x')⁻¹| ≤ Mrec * ‖x - x'‖) :
    (∀ x ∈ closure Ω, ‖limitAuxVec gMinus gPlus γ₀ kPlus kMinus x‖ ≤
      MDγ * Mγ + Mrec * (MgP * MkP + MgM * MkM)) ∧
    (∀ x ∈ closure Ω, ∀ x' ∈ closure Ω,
      ‖limitAuxVec gMinus gPlus γ₀ kPlus kMinus x -
        limitAuxVec gMinus gPlus γ₀ kPlus kMinus x'‖ ≤
        (MDγ * Mγ + MDγ * Mγ + Mrec * (MgP * MkP + MgM * MkM) +
          Mrec * (MgP * MkP + MgP * MkP + MgM * MkM + MgM * MkM)) * ‖x - x'‖) := by
  refine ⟨fun x hx ↦ ?_, fun x hx x' hx' ↦ ?_⟩
  · rw [limitAuxVec_apply]
    have h1 : ‖fderiv ℝ γ₀ x (γ₀ x)‖ ≤ MDγ * Mγ :=
      ((fderiv ℝ γ₀ x).le_opNorm _).trans
        (mul_le_mul (hMDγ_b x hx) (hMγ_b x hx) (norm_nonneg _) hMDγ_nn)
    have h2 : ‖(gPlus x - gMinus x)⁻¹ • (gPlus x • kPlus x + gMinus x • kMinus x)‖ ≤
        Mrec * (MgP * MkP + MgM * MkM) := by
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul (hMrec_b x hx) ((norm_add_le _ _).trans ?_) (norm_nonneg _) hMrec_nn
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add
        (mul_le_mul (Real.norm_eq_abs _ ▸ hMgP_b x hx) (hMkP_b x hx) (norm_nonneg _) hMgP_nn)
        (mul_le_mul (Real.norm_eq_abs _ ▸ hMgM_b x hx) (hMkM_b x hx) (norm_nonneg _) hMgM_nn)
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  · rw [limitAuxVec_apply, limitAuxVec_apply]
    have h1 : ‖fderiv ℝ γ₀ x (γ₀ x) - fderiv ℝ γ₀ x' (γ₀ x')‖ ≤
        (MDγ * Mγ + MDγ * Mγ) * ‖x - x'‖ := by
      have hid : fderiv ℝ γ₀ x (γ₀ x) - fderiv ℝ γ₀ x' (γ₀ x') =
          (fderiv ℝ γ₀ x - fderiv ℝ γ₀ x') (γ₀ x) + fderiv ℝ γ₀ x' (γ₀ x - γ₀ x') := by
        simp [map_sub]
      have ha : ‖(fderiv ℝ γ₀ x - fderiv ℝ γ₀ x') (γ₀ x)‖ ≤ MDγ * Mγ * ‖x - x'‖ := by
        calc ‖(fderiv ℝ γ₀ x - fderiv ℝ γ₀ x') (γ₀ x)‖
            ≤ ‖fderiv ℝ γ₀ x - fderiv ℝ γ₀ x'‖ * ‖γ₀ x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (MDγ * ‖x - x'‖) * Mγ :=
              mul_le_mul (hMDγ_lip x hx x' hx') (hMγ_b x hx) (norm_nonneg _) (by positivity)
          _ = MDγ * Mγ * ‖x - x'‖ := by ring
      have hb : ‖fderiv ℝ γ₀ x' (γ₀ x - γ₀ x')‖ ≤ MDγ * Mγ * ‖x - x'‖ := by
        calc ‖fderiv ℝ γ₀ x' (γ₀ x - γ₀ x')‖
            ≤ ‖fderiv ℝ γ₀ x'‖ * ‖γ₀ x - γ₀ x'‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ MDγ * (Mγ * ‖x - x'‖) :=
              mul_le_mul (hMDγ_b x' hx') (hMγ_lip x hx x' hx') (norm_nonneg _) hMDγ_nn
          _ = MDγ * Mγ * ‖x - x'‖ := by ring
      rw [hid]; exact (norm_add_le _ _).trans (by linarith)
    set r₁ := (gPlus x - gMinus x)⁻¹
    set r₂ := (gPlus x' - gMinus x')⁻¹
    set v₁ := gPlus x • kPlus x + gMinus x • kMinus x
    set v₂ := gPlus x' • kPlus x' + gMinus x' • kMinus x'
    have h2 : ‖r₁ • v₁ - r₂ • v₂‖ ≤
        (Mrec * (MgP * MkP + MgM * MkM) +
          Mrec * (MgP * MkP + MgP * MkP + MgM * MkM + MgM * MkM)) * ‖x - x'‖ := by
      have hv1_b : ‖v₁‖ ≤ MgP * MkP + MgM * MkM := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact add_le_add
          (mul_le_mul (Real.norm_eq_abs _ ▸ hMgP_b x hx) (hMkP_b x hx) (norm_nonneg _) hMgP_nn)
          (mul_le_mul (Real.norm_eq_abs _ ▸ hMgM_b x hx) (hMkM_b x hx) (norm_nonneg _) hMgM_nn)
      have hv_diff : ‖v₁ - v₂‖ ≤
          (MgP * MkP + MgP * MkP + MgM * MkM + MgM * MkM) * ‖x - x'‖ := by
        have hidP : gPlus x • kPlus x - gPlus x' • kPlus x' =
            (gPlus x - gPlus x') • kPlus x + gPlus x' • (kPlus x - kPlus x') := by
          rw [sub_smul, smul_sub]; abel
        have hidM : gMinus x • kMinus x - gMinus x' • kMinus x' =
            (gMinus x - gMinus x') • kMinus x + gMinus x' • (kMinus x - kMinus x') := by
          rw [sub_smul, smul_sub]; abel
        have hp : ‖gPlus x • kPlus x - gPlus x' • kPlus x'‖ ≤
            (MgP * MkP + MgP * MkP) * ‖x - x'‖ := by
          rw [hidP]; refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          have h1' : |gPlus x - gPlus x'| * ‖kPlus x‖ ≤ MgP * MkP * ‖x - x'‖ := by
            calc |gPlus x - gPlus x'| * ‖kPlus x‖ ≤ (MgP * ‖x - x'‖) * MkP :=
                  mul_le_mul (Real.norm_eq_abs _ ▸ hMgP_lip x hx x' hx')
                    (hMkP_b x hx) (norm_nonneg _) (by positivity)
              _ = MgP * MkP * ‖x - x'‖ := by ring
          have h2' : |gPlus x'| * ‖kPlus x - kPlus x'‖ ≤ MgP * MkP * ‖x - x'‖ := by
            calc |gPlus x'| * ‖kPlus x - kPlus x'‖ ≤ MgP * (MkP * ‖x - x'‖) :=
                  mul_le_mul (Real.norm_eq_abs _ ▸ hMgP_b x' hx')
                    (hMkP_lip x hx x' hx') (norm_nonneg _) hMgP_nn
              _ = MgP * MkP * ‖x - x'‖ := by ring
          linarith
        have hm : ‖gMinus x • kMinus x - gMinus x' • kMinus x'‖ ≤
            (MgM * MkM + MgM * MkM) * ‖x - x'‖ := by
          rw [hidM]; refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          have h1' : |gMinus x - gMinus x'| * ‖kMinus x‖ ≤ MgM * MkM * ‖x - x'‖ := by
            calc |gMinus x - gMinus x'| * ‖kMinus x‖ ≤ (MgM * ‖x - x'‖) * MkM :=
                  mul_le_mul (Real.norm_eq_abs _ ▸ hMgM_lip x hx x' hx')
                    (hMkM_b x hx) (norm_nonneg _) (by positivity)
              _ = MgM * MkM * ‖x - x'‖ := by ring
          have h2' : |gMinus x'| * ‖kMinus x - kMinus x'‖ ≤ MgM * MkM * ‖x - x'‖ := by
            calc |gMinus x'| * ‖kMinus x - kMinus x'‖ ≤ MgM * (MkM * ‖x - x'‖) :=
                  mul_le_mul (Real.norm_eq_abs _ ▸ hMgM_b x' hx')
                    (hMkM_lip x hx x' hx') (norm_nonneg _) hMgM_nn
              _ = MgM * MkM * ‖x - x'‖ := by ring
          linarith
        have hv_eq : v₁ - v₂ = (gPlus x • kPlus x - gPlus x' • kPlus x') +
            (gMinus x • kMinus x - gMinus x' • kMinus x') := by simp only [v₁, v₂]; abel
        rw [hv_eq]; exact (norm_add_le _ _).trans (by linarith)
      have hidr : r₁ • v₁ - r₂ • v₂ = (r₁ - r₂) • v₁ + r₂ • (v₁ - v₂) := by
        rw [sub_smul, smul_sub]; abel
      rw [hidr]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have ha : |r₁ - r₂| * ‖v₁‖ ≤ Mrec * (MgP * MkP + MgM * MkM) * ‖x - x'‖ := by
        calc |r₁ - r₂| * ‖v₁‖ ≤ (Mrec * ‖x - x'‖) * (MgP * MkP + MgM * MkM) :=
              mul_le_mul (hMrec_lip x hx x' hx') hv1_b (norm_nonneg _) (by positivity)
          _ = Mrec * (MgP * MkP + MgM * MkM) * ‖x - x'‖ := by ring
      have hb : |r₂| * ‖v₁ - v₂‖ ≤
          Mrec * (MgP * MkP + MgP * MkP + MgM * MkM + MgM * MkM) * ‖x - x'‖ := by
        calc |r₂| * ‖v₁ - v₂‖ ≤
              Mrec * ((MgP * MkP + MgP * MkP + MgM * MkM + MgM * MkM) * ‖x - x'‖) :=
              mul_le_mul (hMrec_b x' hx') hv_diff (norm_nonneg _) hMrec_nn
          _ = Mrec * (MgP * MkP + MgP * MkP + MgM * MkM + MgM * MkM) * ‖x - x'‖ := by ring
      linarith
    have hsub_eq : (fderiv ℝ γ₀ x (γ₀ x) - r₁ • v₁) - (fderiv ℝ γ₀ x' (γ₀ x') - r₂ • v₂) =
        (fderiv ℝ γ₀ x (γ₀ x) - fderiv ℝ γ₀ x' (γ₀ x')) - (r₁ • v₁ - r₂ • v₂) := by abel
    rw [hsub_eq]; exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans (by linarith)

end MatrixAndContinuityBounds

end Papers.arxiv_2604_05578
