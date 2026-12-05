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

public import Papers.arxiv_2604_05578.Step1BarrierBounds

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Step 1 Strict Barriers for Zero Limit Oblique Field

Formalizes the main theorems of Section 6, Step 1 and Remark `\ref{after Step1}` of
`arXiv:2604.05578`, constructing classical strict supersolutions and subsolutions for `(D_ε)`
on general graph-bounded thin domains and on `Ω_ε` when the limiting tangential oblique field
`γ₀` vanishes on `closure Ω`.

## Main declarations

* `Papers.«arxiv-2604.05578».exists_strictBarriers_graph_step1`: existence of `C^2` strict
  supersolution and subsolution barriers `\overline{\psi_\varepsilon}` and
  `\underline{\psi_\varepsilon}` satisfying `\eqref{m.1}`–`\eqref{m.8}` on general
  graph-bounded thin domains under Remark `\ref{after Step1}`.
* `Papers.«arxiv-2604.05578».exists_strictBarriers_of_gammaZero_eq_zero`: specialization of
  Step 1 strict barriers to the standard thin domain `Ω_ε` when `γ₀ = 0` on `closure Ω`.

## Source correspondence

Corresponds to `Ver20bliqueDirchletJanuary2026DCDS.tex`:
* Section 6, Step 1 (`\label{gamma00}`, `\label{positive**}`, `\label{eq9}`, `\label{psi_x}`,
  `\label{psi_y}`, `\label{O^+}`, `\label{strict-top}`, `\label{alpah-zero}`): strict barrier
  construction on `Ω_ε` when `γ₀ = 0`.
* Section 6, Remark `\ref{after Step1}`: minimal hypotheses for Step 1 on general graph thin
  domains.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_05578

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### Section 1: Main Step 1 Strict Barrier Theorems -/

section Step1MainTheorems

/-- Main Step 1 / Remark `\ref{after Step1}` theorem on general graph-bounded thin domains:
under the six conditions of Remark `\ref{after Step1}` (`IsBellmanIsaacsRegular`,
`IsCoeffNonneg`, `IsGlobalEllipticWith` with `γ₀ = 0` on `closure Ω`, `IsContDiffOnClosure 2 β₀`,
`O(|y|)` asymptotic bounds for `(γ±, β±)` with `γ₂± = ±1`, and a `C^2` separator `h` strictly
between `gEpsMinus` and `gEpsPlus` of order `O(ε)`), produces `r ∈ (0, 1)`, `ε₁ ∈ (0, ε₀)`,
`C > 0`, and `C^2` barriers `\overline{\psi_\varepsilon}, \underline{\psi_\varepsilon}`
satisfying `\eqref{m.1}`–`\eqref{m.7}` on `graphThinDomain Ω (gEpsMinus ε) (gEpsPlus ε)` and
`\eqref{m.8}` on `frontier Ω × [-r, r]` for all `ε ∈ (0, ε₁)`. -/
theorem exists_strictBarriers_graph_step1 {N k : ℕ} {L M : Type*} [Nonempty L] [Nonempty M]
    {Ω : Set (SpatialVec N)} (hbdd : Bornology.IsBounded Ω)
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F)
    (hc_nonneg : IsCoeffNonneg Ω c)
    {γ₀ : SpatialVec N → SpatialVec N} {s : SpatialVec N → ℝ}
    (hglob : IsGlobalEllipticWith Ω σ γ₀ s) (hγ₀ : ∀ x ∈ closure Ω, γ₀ x = 0)
    {β : ThinVec N → ℝ} (hβ_cont : ContinuousOn β (thinProd (closure Ω) (Icc (-1 : ℝ) 1)))
    {β₀ : SpatialVec N → ℝ} (hβ₀ : IsContDiffOnClosure 2 β₀ (closure Ω))
    {γPlus γMinus : ThinVec N → ThinVec N} {βPlus βMinus : ThinVec N → ℝ}
    {C_γ C_β : ℝ}
    (hγ_snd : ∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1), (γPlus z).snd = 1 ∧ (γMinus z).snd = -1)
    (hasymp : ∀ x ∈ closure Ω, ∀ y ∈ Icc (-1 : ℝ) 1,
      ‖(γPlus (rowVecToThin x y)).fst‖ ≤ C_γ * |y| ∧
      ‖(γMinus (rowVecToThin x y)).fst‖ ≤ C_γ * |y| ∧
      |βPlus (rowVecToThin x y) - β₀ x| ≤ C_β * |y| ∧
      |βMinus (rowVecToThin x y) + β₀ x| ≤ C_β * |y|)
    {gEpsMinus gEpsPlus : ℝ → SpatialVec N → ℝ}
    {ε₀ δ_g C_g : ℝ} (hε₀ : 0 < ε₀) (hδ_g : 0 < δ_g)
    {h : SpatialVec N → ℝ} (hh : IsContDiffOnClosure 2 h (closure Ω))
    (hg_cont : ∀ ε ∈ Ioo 0 ε₀,
      ContinuousOn (gEpsMinus ε) (closure Ω) ∧ ContinuousOn (gEpsPlus ε) (closure Ω))
    (hg_sep : ∀ ε ∈ Ioo 0 ε₀, ∀ x ∈ closure Ω,
      gEpsMinus ε x + δ_g * ε ≤ ε * h x ∧ ε * h x ≤ gEpsPlus ε x - δ_g * ε)
    (hg_bdd : ∀ ε ∈ Ioo 0 ε₀, ∀ x ∈ closure Ω,
      |gEpsMinus ε x| ≤ C_g * ε ∧ |gEpsPlus ε x| ≤ C_g * ε) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ ε₁ ∈ Ioo (0 : ℝ) ε₀, ∃ C > 0,
      ∃ ψBar ψSub : ℝ → ThinVec N → ℝ,
        ∀ ε ∈ Ioo 0 ε₁,
          IsContDiffOnClosure 2 (ψBar ε) (thinProd (closure Ω) (Icc (-r) r)) ∧
          IsContDiffOnClosure 2 (ψSub ε) (thinProd (closure Ω) (Icc (-r) r)) ∧
          (∀ z ∈ graphTopBoundary Ω (gEpsPlus ε),
            0 < ⟪γPlus z, ∇ (ψBar ε) z⟫_ℝ - βPlus z) ∧
          (∀ z ∈ graphBottomBoundary Ω (gEpsMinus ε),
            0 < ⟪γMinus z, ∇ (ψBar ε) z⟫_ℝ - βMinus z) ∧
          (∀ z ∈ closure (graphThinDomain Ω (gEpsMinus ε) (gEpsPlus ε)),
            0 < bellmanIsaacsOp σ b c f z (ψBar ε z) (∇ (ψBar ε) z)
              (TauCeti.hessianOperator (ψBar ε) z)) ∧
          (∀ z ∈ graphTopBoundary Ω (gEpsPlus ε),
            ⟪γPlus z, ∇ (ψSub ε) z⟫_ℝ - βPlus z < 0) ∧
          (∀ z ∈ graphBottomBoundary Ω (gEpsMinus ε),
            ⟪γMinus z, ∇ (ψSub ε) z⟫_ℝ - βMinus z < 0) ∧
          (∀ z ∈ closure (graphThinDomain Ω (gEpsMinus ε) (gEpsPlus ε)),
            bellmanIsaacsOp σ b c f z (ψSub ε z) (∇ (ψSub ε) z)
              (TauCeti.hessianOperator (ψSub ε) z) < 0) ∧
          (∀ z ∈ closure (graphThinDomain Ω (gEpsMinus ε) (gEpsPlus ε)),
            -C < ψSub ε z ∧ ψSub ε z < ψBar ε z ∧ ψBar ε z < C) ∧
          (∀ z ∈ thinProd (frontier Ω) (Icc (-r) r),
            ψSub ε z < β z ∧ β z < ψBar ε z) := by
  rcases (closure Ω).eq_empty_or_nonempty with hempty | hne
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ε₀ / 2, ⟨half_pos hε₀, half_lt_self hε₀⟩,
      1, zero_lt_one, fun _ _ ↦ 0, fun _ _ ↦ 0, fun ε hε ↦ ?_⟩
    have hcl := closure_graphThinDomain_eq (hg_cont ε ⟨hε.1, hε.2.trans (half_lt_self hε₀)⟩).1
      (hg_cont ε ⟨hε.1, hε.2.trans (half_lt_self hε₀)⟩).2 fun x hx ↦ (hempty ▸ hx).elim
    refine ⟨isContDiffOnClosure_of_contDiff contDiff_const _,
      isContDiffOnClosure_of_contDiff contDiff_const _,
      fun z hz ↦ (hempty ▸ (mem_graphTopBoundary_iff.mp hz).1).elim,
      fun z hz ↦ (hempty ▸ (mem_graphBottomBoundary_iff.mp hz).1).elim,
      fun z hz ↦ by rw [hcl] at hz; exact (hempty ▸ hz.1).elim,
      fun z hz ↦ (hempty ▸ (mem_graphTopBoundary_iff.mp hz).1).elim,
      fun z hz ↦ (hempty ▸ (mem_graphBottomBoundary_iff.mp hz).1).elim,
      fun z hz ↦ by rw [hcl] at hz; exact (hempty ▸ hz.1).elim,
      fun z hz ↦ by rw [hcl] at hz; exact (hempty ▸ hz.1).elim,
      fun z hz ↦ (hempty ▸ frontier_subset_closure (mem_thinProd_iff.mp hz).1).elim⟩
  obtain ⟨s₁, r₁, hr₁, hs₁, hs₁_nn, hs₁_ell⟩ :=
    exists_scaled_potential_of_gammaZero_eq_zero hbdd hreg hglob hγ₀
  obtain ⟨U₁, hU₁, hKU₁, hs₁U⟩ := isContDiffOnClosure_iff.mp hs₁
  obtain ⟨U₂, hU₂, hKU₂, hβ₀U⟩ := isContDiffOnClosure_iff.mp hβ₀
  obtain ⟨U₃, hU₃, hKU₃, hhU⟩ := isContDiffOnClosure_iff.mp hh
  let U : Set (SpatialVec N) := U₁ ∩ (U₂ ∩ U₃)
  have hU_open : IsOpen U := hU₁.inter (hU₂.inter hU₃)
  have hKU : closure Ω ⊆ U := fun x hx ↦ ⟨hKU₁ hx, hKU₂ hx, hKU₃ hx⟩
  have hs₁U' : ContDiffOn ℝ 2 s₁ U := hs₁U.mono inter_subset_left
  have hβ₀U' : ContDiffOn ℝ 2 β₀ U := hβ₀U.mono (inter_subset_right.trans inter_subset_left)
  have hhU' : ContDiffOn ℝ 2 h U := hhU.mono (inter_subset_right.trans inter_subset_right)
  have hK_comp : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hs₁_cont : ContinuousOn s₁ (closure Ω) := hs₁U'.continuousOn.mono hKU
  have hDs1_cont : ContinuousOn (∇ s₁) (closure Ω) := fun x hx ↦
    ((hs₁U'.contDiffAt (hU_open.mem_nhds (hKU hx))).gradient_right (m := 1)
      (by norm_num)).continuousAt.continuousWithinAt
  have hHs1_cont : ContinuousOn (TauCeti.hessianOperator s₁) (closure Ω) := fun x hx ↦
    ((hs₁U'.contDiffAt (hU_open.mem_nhds (hKU hx))).contDiffAt_hessianOperator (m := 0)
      le_rfl).continuousAt.continuousWithinAt
  have hβ₀_cont : ContinuousOn β₀ (closure Ω) := hβ₀U'.continuousOn.mono hKU
  have hDb0_cont : ContinuousOn (∇ β₀) (closure Ω) := fun x hx ↦
    ((hβ₀U'.contDiffAt (hU_open.mem_nhds (hKU hx))).gradient_right (m := 1)
      (by norm_num)).continuousAt.continuousWithinAt
  have hHb0_cont : ContinuousOn (TauCeti.hessianOperator β₀) (closure Ω) := fun x hx ↦
    ((hβ₀U'.contDiffAt (hU_open.mem_nhds (hKU hx))).contDiffAt_hessianOperator (m := 0)
      le_rfl).continuousAt.continuousWithinAt
  have hh_cont : ContinuousOn h (closure Ω) := hhU'.continuousOn.mono hKU
  have hDh_cont : ContinuousOn (∇ h) (closure Ω) := fun x hx ↦
    ((hhU'.contDiffAt (hU_open.mem_nhds (hKU hx))).gradient_right (m := 1)
      (by norm_num)).continuousAt.continuousWithinAt
  have hHh_cont : ContinuousOn (TauCeti.hessianOperator h) (closure Ω) := fun x hx ↦
    ((hhU'.contDiffAt (hU_open.mem_nhds (hKU hx))).contDiffAt_hessianOperator (m := 0)
      le_rfl).continuousAt.continuousWithinAt
  obtain ⟨B1, hB1⟩ := hK_comp.exists_bound_of_continuousOn hs₁_cont
  obtain ⟨B2, hB2⟩ := hK_comp.exists_bound_of_continuousOn hDs1_cont
  obtain ⟨B3, hB3⟩ := hK_comp.exists_bound_of_continuousOn hHs1_cont
  let M_s1 : ℝ := max (max B1 (max B2 B3)) 1
  have hMs1 : 1 ≤ M_s1 := le_max_right _ _
  obtain ⟨B4, hB4⟩ := hK_comp.exists_bound_of_continuousOn hβ₀_cont
  obtain ⟨B5, hB5⟩ := hK_comp.exists_bound_of_continuousOn hDb0_cont
  obtain ⟨B6, hB6⟩ := hK_comp.exists_bound_of_continuousOn hHb0_cont
  let M_b0 : ℝ := max (max B4 (max B5 B6)) 1
  have hMb0 : 1 ≤ M_b0 := le_max_right _ _
  obtain ⟨B7, hB7⟩ := hK_comp.exists_bound_of_continuousOn hh_cont
  obtain ⟨B8, hB8⟩ := hK_comp.exists_bound_of_continuousOn hDh_cont
  obtain ⟨B9, hB9⟩ := hK_comp.exists_bound_of_continuousOn hHh_cont
  let M_h : ℝ := max (max B7 (max B8 B9)) 1
  have hMh : 1 ≤ M_h := le_max_right _ _
  obtain ⟨Bβ, hBβ⟩ :=
    (isCompact_thinProd hK_comp isCompact_Icc).exists_bound_of_continuousOn hβ_cont
  let M_β : ℝ := max Bβ 0
  have hMβ_nn : 0 ≤ M_β := le_max_right _ _
  have hDs1_b : ∀ x ∈ closure Ω, ‖∇ s₁ x‖ ≤ M_s1 := fun x hx ↦
    (hB2 x hx).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hHs1_b : ∀ x ∈ closure Ω, ‖TauCeti.hessianOperator s₁ x‖ ≤ M_s1 := fun x hx ↦
    (hB3 x hx).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hb0_b : ∀ x ∈ closure Ω, |β₀ x| ≤ M_b0 := fun x hx ↦
    (Real.norm_eq_abs _ ▸ hB4 x hx).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hDb0_b : ∀ x ∈ closure Ω, ‖∇ β₀ x‖ ≤ M_b0 := fun x hx ↦
    (hB5 x hx).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hHb0_b : ∀ x ∈ closure Ω, ‖TauCeti.hessianOperator β₀ x‖ ≤ M_b0 := fun x hx ↦
    (hB6 x hx).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hh_b : ∀ x ∈ closure Ω, |h x| ≤ M_h := fun x hx ↦
    (Real.norm_eq_abs _ ▸ hB7 x hx).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hDh_b : ∀ x ∈ closure Ω, ‖∇ h x‖ ≤ M_h := fun x hx ↦
    (hB8 x hx).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hHh_b : ∀ x ∈ closure Ω, ‖TauCeti.hessianOperator h x‖ ≤ M_h := fun x hx ↦
    (hB9 x hx).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  let K_γ : ℝ := max C_γ 0
  let K_β : ℝ := max C_β 0
  let K_g : ℝ := max C_g 1
  have hKg : 1 ≤ K_g := le_max_right _ _
  obtain ⟨hCF, _, _, hbdd_coeff, _⟩ := isBellmanIsaacsRegular_iff.mp hreg
  let B_b0 : ℝ := K_γ * K_g * (M_s1 + M_b0 + 2 * (K_g + M_h) * M_h) + K_β * K_g
  let B_b2 : ℝ := K_γ * K_g * (K_g + M_h) ^ 2 * M_s1
  let Λ₀ : ℝ := max 1 ((B_b0 + 2) / (2 * δ_g))
  have hΛ₀ : 1 ≤ Λ₀ := le_max_left _ _
  let δ₀ : ℝ := min (1 / 2 : ℝ) (1 / (B_b2 * Λ₀ + 1))
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  let K_hess : ℝ := M_s1 + 3 * M_b0 + (K_g + M_h) ^ 2 * M_s1 ^ 2 +
    (K_g + M_h) ^ 2 * M_s1 + 4 * (K_g + M_h) * M_s1 * (1 + M_h) +
    2 * (K_g + M_h) * M_h + 2 * Λ₀ * (1 + M_h) ^ 2
  let K_grad : ℝ := M_s1 + 2 * M_b0 + (K_g + M_h) ^ 2 * M_s1 + 2 * (K_g + M_h) * M_h +
    2 * (K_g + M_h)
  let B_pde : ℝ := C_F ^ 2 * K_hess + C_F * K_grad + C_F
  let α₀ : ℝ := max 1 (B_pde + 1)
  have hα₀ : 1 ≤ α₀ := le_max_left _ _
  let C_α : ℝ := Real.exp (α₀ * M_s1)
  let C_D : ℝ := M_b0 + M_β + 2
  let r : ℝ := min r₁ (1 / 2 : ℝ)
  have hr_mem : r ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hr₁.1 (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  let ε₁ : ℝ := min (ε₀ / 2) (min (δ₀ / (α₀ ^ 2 * Λ₀)) (min (r / K_g) 1))
  have hε₁_mem : ε₁ ∈ Ioo (0 : ℝ) ε₀ :=
    ⟨lt_min (half_pos hε₀)
      (lt_min (div_pos hδ₀ (by positivity))
        (lt_min (div_pos hr_mem.1 (by positivity)) zero_lt_one)),
      (min_le_left _ _).trans_lt (half_lt_self hε₀)⟩
  let C : ℝ := C_D + C_α + M_b0 + α₀ * Λ₀ * C_α * (1 + M_h) ^ 2 + 1
  refine ⟨r, hr_mem, ε₁, hε₁_mem, C, by positivity,
    fun ε ↦ step1UpperBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε,
    fun ε ↦ step1LowerBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε,
    fun ε hε ↦ ?_⟩
  have hε_eps0 : ε ∈ Ioo 0 ε₀ := ⟨hε.1, hε.2.trans hε₁_mem.2⟩
  have hεα2Λ_δ0 : ε * (α₀ ^ 2 * Λ₀) ≤ δ₀ := (le_div_iff₀ (by positivity)).mp
    (hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεαΛ : ε * α₀ ^ 2 * Λ₀ ≤ 1 := by
    linarith [hεα2Λ_δ0, (min_le_left (1 / 2 : ℝ) (1 / (B_b2 * Λ₀ + 1))),
      show ε * α₀ ^ 2 * Λ₀ = ε * (α₀ ^ 2 * Λ₀) by ring]
  have hεα_δ0 : ε * α₀ ≤ δ₀ := by
    have h1 : 1 ≤ α₀ * Λ₀ := one_le_mul_of_one_le_of_one_le hα₀ hΛ₀
    have h2 : ε * α₀ ≤ ε * (α₀ ^ 2 * Λ₀) := by
      calc ε * α₀ = (ε * α₀) * 1 := (mul_one _).symm
        _ ≤ (ε * α₀) * (α₀ * Λ₀) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hε.1.le (by positivity))
        _ = ε * (α₀ ^ 2 * Λ₀) := by ring
    exact h2.trans hεα2Λ_δ0
  have hKgε_r : K_g * ε ≤ r := by
    rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (hε.2.le.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hε1 : ε ≤ 1 := hε.2.le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hΛ₀_bdy : 2 ≤ 2 * δ_g * Λ₀ - B_b0 := by
    have := (div_le_iff₀ (by positivity : 0 < 2 * δ_g)).mp
      (le_max_right 1 ((B_b0 + 2) / (2 * δ_g)))
    linarith
  have hα₀_bdy : B_b2 * (ε * α₀) * Λ₀ ≤ 1 := by
    have h1 : δ₀ * (B_b2 * Λ₀ + 1) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have h2 : B_b2 * (ε * α₀) * Λ₀ ≤ B_b2 * δ₀ * Λ₀ := by
      have : 0 ≤ B_b2 * Λ₀ := by positivity
      nlinarith
    nlinarith [show 0 ≤ δ₀ by positivity]
  have hχ_ge : ∀ x ∈ closure Ω, 1 ≤ step1Chi s₁ α₀ x := fun x hx ↦ by
    rw [step1Chi_apply]; exact Real.one_le_exp (mul_nonneg (by positivity) (hs₁_nn x hx))
  have hχ_le : ∀ x ∈ closure Ω, step1Chi s₁ α₀ x ≤ C_α := fun x hx ↦ by
    rw [step1Chi_apply]; dsimp [C_α]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hB1 x hx).trans
        ((le_max_left _ _).trans (le_max_left _ _))))
      (by positivity))
  have hhasymp_K : ∀ x ∈ closure Ω, ∀ y ∈ Icc (-1 : ℝ) 1,
      ‖(γPlus (rowVecToThin x y)).fst‖ ≤ K_γ * |y| ∧
      ‖(γMinus (rowVecToThin x y)).fst‖ ≤ K_γ * |y| ∧
      |βPlus (rowVecToThin x y) - β₀ x| ≤ K_β * |y| ∧
      |βMinus (rowVecToThin x y) + β₀ x| ≤ K_β * |y| := fun x hx y hy ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hasymp x hx y hy
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)),
      h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)),
      h4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))⟩
  have hgbdd_K : ∀ x ∈ closure Ω, |gEpsMinus ε x| ≤ K_g * ε ∧ |gEpsPlus ε x| ≤ K_g * ε :=
    fun x hx ↦ ⟨(hg_bdd ε hε_eps0 x hx).1.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le),
      (hg_bdd ε hε_eps0 x hx).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le)⟩
  have hCD_le : M_b0 + 1 ≤ C_D := by dsimp only [C_D]; linarith
  have hbar_valid := step1UpperBarrier_valid hU_open hKU hCF hbdd_coeff hc_nonneg
    hs₁U' hβ₀U' hhU' hs₁_nn hr₁ hs₁_ell hMs1 hMb0 hMh (le_max_right _ _) (le_max_right _ _)
    hKg hδ_g hDs1_b hHs1_b hb0_b hDb0_b hHb0_b hh_b hDh_b hHh_b
    hγ_snd hhasymp_K (hg_cont ε hε_eps0) (hg_sep ε hε_eps0) hgbdd_K hχ_le hΛ₀ hΛ₀_bdy
    hα₀ hα₀_bdy (le_max_right _ _) hCD_le hε.1 hε1
    hεαΛ (hKgε_r.trans (min_le_left _ _))
  have hsub_valid := step1UpperBarrier_valid (f := fun lam mu z ↦ -f lam mu z)
    (β₀ := -β₀) (βPlus := fun z ↦ -βPlus z) (βMinus := fun z ↦ -βMinus z)
    hU_open hKU hCF
    (fun z hz lam mu ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hbdd_coeff z hz lam mu
      exact ⟨h1, h2, h3, by simpa only [abs_neg] using h4⟩)
    hc_nonneg hs₁U' hβ₀U'.neg hhU' hs₁_nn hr₁ hs₁_ell hMs1 hMb0 hMh
    (le_max_right _ _) (le_max_right _ _) hKg hδ_g hDs1_b hHs1_b
    (fun x hx ↦ by simpa only [Pi.neg_apply, abs_neg] using hb0_b x hx)
    (fun x hx ↦ by rw [TauCeti.gradient_neg, norm_neg]; exact hDb0_b x hx)
    (fun x hx ↦ by
      have hneg_hess : TauCeti.hessianOperator (-β₀) x = -TauCeti.hessianOperator β₀ x := by
        rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
        have hfun : ∇ (-β₀) = -∇ β₀ := funext fun _ ↦ TauCeti.gradient_neg
        rw [hfun, fderiv_neg]
      rw [hneg_hess, norm_neg]; exact hHb0_b x hx)
    hh_b hDh_b hHh_b hγ_snd
    (fun x hx y hy ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hhasymp_K x hx y hy
      refine ⟨h1, h2, ?_, ?_⟩
      · simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using h3
      · have heq : -βMinus (rowVecToThin x y) + (-β₀) x =
            -(βMinus (rowVecToThin x y) + β₀ x) := by
          simp only [Pi.neg_apply]; ring
        rw [heq, abs_neg]; exact h4)
    (hg_cont ε hε_eps0) (hg_sep ε hε_eps0) hgbdd_K hχ_le hΛ₀ hΛ₀_bdy
    hα₀ hα₀_bdy (le_max_right _ _) hCD_le hε.1 hε1
    hεαΛ (hKgε_r.trans (min_le_left _ _))
  have hsub_eq : step1LowerBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε =
      -(step1UpperBarrier s₁ (-β₀) h α₀ Λ₀ C_D C_α ε) :=
    funext (step1LowerBarrier_eq_neg_upperBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε)
  have hg_lt : ∀ x ∈ closure Ω, gEpsMinus ε x < gEpsPlus ε x := fun x hx ↦ by
    have hs := hg_sep ε hε_eps0 x hx; linarith [mul_pos hδ_g hε.1]
  have hcl_eq := closure_graphThinDomain_eq (hg_cont ε hε_eps0).1 (hg_cont ε hε_eps0).2 hg_lt
  have hy_cl_b : ∀ z : ThinVec N, z.fst ∈ closure Ω →
      gEpsMinus ε z.fst ≤ z.snd → z.snd ≤ gEpsPlus ε z.fst → |z.snd| ≤ 1 := by
    intro z hx hlow hhigh
    have h1 : |z.snd| ≤ K_g * ε := by
      rw [abs_le]; constructor
      · linarith [(abs_le.mp (hgbdd_K z.fst hx).1).1]
      · linarith [(abs_le.mp (hgbdd_K z.fst hx).2).2]
    exact h1.trans (hKgε_r.trans ((min_le_right _ _).trans (by norm_num)))
  refine ⟨isContDiffOnClosure_step1UpperBarrier hs₁ hβ₀ hh α₀ Λ₀ C_D C_α ε
      (fun z hz ↦ (mem_thinProd_iff.mp hz).1),
    isContDiffOnClosure_step1LowerBarrier hs₁ hβ₀ hh α₀ Λ₀ C_D C_α ε
      (fun z hz ↦ (mem_thinProd_iff.mp hz).1),
    hbar_valid.1, hbar_valid.2.1, fun z hz ↦ ?_,
    fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · dsimp only
    rw [bellmanIsaacsOp_def]
    refine lt_of_lt_of_le zero_lt_one (le_csInf (Set.range_nonempty _) ?_)
    rintro _ ⟨lam, rfl⟩
    obtain ⟨mu₀⟩ := ‹Nonempty M›
    rw [hcl_eq] at hz
    have hzp : z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1) :=
      mem_thinProd_iff.mpr ⟨hz.1, abs_le.mp (hy_cl_b z hz.1 hz.2.1 hz.2.2)⟩
    have hb_sup := bddAbove_bellmanIsaacsOpTerm_range (hbdd_coeff z hzp) lam
      (step1UpperBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε z)
      (∇ (step1UpperBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε) z)
      (TauCeti.hessianOperator (step1UpperBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε) z)
    exact (hbar_valid.2.2 z (hcl_eq ▸ hz) lam mu₀).trans (le_csSup hb_sup ⟨mu₀, rfl⟩)
  · dsimp only
    have h1 := hsub_valid.1 z hz
    dsimp only [C_D] at hsub_eq ⊢
    rw [hsub_eq, TauCeti.gradient_neg, inner_neg_right]; linarith
  · dsimp only
    have h1 := hsub_valid.2.1 z hz
    dsimp only [C_D] at hsub_eq ⊢
    rw [hsub_eq, TauCeti.gradient_neg, inner_neg_right]; linarith
  · dsimp only
    rw [bellmanIsaacsOp_def]
    obtain ⟨lam₀⟩ := ‹Nonempty L›
    have hz' := hcl_eq ▸ hz
    have hzp : z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1) :=
      mem_thinProd_iff.mpr ⟨hz'.1, abs_le.mp (hy_cl_b z hz'.1 hz'.2.1 hz'.2.2)⟩
    have hb_out := bddBelow_bellmanIsaacsOp_outer_range (hbdd_coeff z hzp)
      (step1LowerBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε z)
      (∇ (step1LowerBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε) z)
      (TauCeti.hessianOperator (step1LowerBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε) z)
    have hsup_le : sSup (Set.range fun mu : M ↦
        bellmanIsaacsOpTerm (σ lam₀ mu z) (b lam₀ mu z) (c lam₀ mu z) (f lam₀ mu z)
          (step1LowerBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε z)
          (∇ (step1LowerBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε) z)
          (TauCeti.hessianOperator (step1LowerBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε) z)) ≤ -1 := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨mu, rfl⟩
      have h1 := hsub_valid.2.2 z hz lam₀ mu
      have hhess_neg : TauCeti.hessianOperator (step1LowerBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε) z =
          -TauCeti.hessianOperator (step1UpperBarrier s₁ (-β₀) h α₀ Λ₀ C_D C_α ε) z := by
        rw [hsub_eq, ← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
        have hfun : ∇ (-step1UpperBarrier s₁ (-β₀) h α₀ Λ₀ C_D C_α ε) =
            -∇ (step1UpperBarrier s₁ (-β₀) h α₀ Λ₀ C_D C_α ε) :=
          funext fun _ ↦ TauCeti.gradient_neg
        rw [hfun, fderiv_neg]
      have htr_neg : matrixTraceThinOp ((σ lam₀ mu z)ᵀ * σ lam₀ mu z)
          (-TauCeti.hessianOperator (step1UpperBarrier s₁ (-β₀) h α₀ Λ₀ C_D C_α ε) z) =
          -matrixTraceThinOp ((σ lam₀ mu z)ᵀ * σ lam₀ mu z)
            (TauCeti.hessianOperator (step1UpperBarrier s₁ (-β₀) h α₀ Λ₀ C_D C_α ε) z) := by
        simp only [matrixTraceThinOp_transpose_mul]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [neg_apply, inner_neg_left]
      dsimp only
      rw [bellmanIsaacsOpTerm_def, hhess_neg, htr_neg, hsub_eq, Pi.neg_apply,
        TauCeti.gradient_neg, inner_neg_right]
      rw [bellmanIsaacsOpTerm_def] at h1
      change 1 ≤ -matrixTraceThinOp ((σ lam₀ mu z)ᵀ * σ lam₀ mu z)
            (TauCeti.hessianOperator (step1UpperBarrier s₁ (-β₀) h α₀ Λ₀ C_D C_α ε) z) -
          ⟪b lam₀ mu z, ∇ (step1UpperBarrier s₁ (-β₀) h α₀ Λ₀ C_D C_α ε) z⟫ +
        c lam₀ mu z * step1UpperBarrier s₁ (-β₀) h α₀ Λ₀ C_D C_α ε z - (-f lam₀ mu z) at h1
      linarith
    exact (csInf_le hb_out ⟨lam₀, rfl⟩).trans_lt (by linarith)
  · rw [hcl_eq] at hz
    have hy_b := hy_cl_b z hz.1 hz.2.1 hz.2.2
    have hρ1 : C_D ≤ step1Rho s₁ α₀ C_D C_α z.fst := by
      rw [step1Rho_apply]; linarith [hχ_le z.fst hz.1]
    have hρ2 : step1Rho s₁ α₀ C_D C_α z.fst ≤ C_D + C_α := by
      rw [step1Rho_apply]; linarith [hχ_ge z.fst hz.1]
    have hb0_z : |β₀ z.fst * z.snd| ≤ M_b0 := by
      rw [abs_mul]; exact (mul_le_mul (hb0_b z.fst hz.1) hy_b (abs_nonneg _)
        (by positivity)).trans_eq (mul_one _)
    have hquad_b : 0 ≤ α₀ * Λ₀ * step1Chi s₁ α₀ z.fst * (z.snd - ε * h z.fst) ^ 2 ∧
        α₀ * Λ₀ * step1Chi s₁ α₀ z.fst * (z.snd - ε * h z.fst) ^ 2 ≤
          α₀ * Λ₀ * C_α * (1 + M_h) ^ 2 := by
      refine ⟨mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (lt_of_lt_of_le zero_lt_one (hχ_ge z.fst hz.1)).le) (sq_nonneg _), ?_⟩
      have hw : |z.snd - ε * h z.fst| ≤ 1 + M_h := by
        have h1 := abs_sub z.snd (ε * h z.fst)
        rw [abs_mul, abs_of_pos hε.1] at h1
        nlinarith [hh_b z.fst hz.1, abs_nonneg (h z.fst)]
      have hwsq : (z.snd - ε * h z.fst) ^ 2 ≤ (1 + M_h) ^ 2 := by
        rw [← sq_abs (z.snd - ε * h z.fst)]
        exact pow_le_pow_left₀ (abs_nonneg _) hw 2
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hχ_le z.fst hz.1) (by positivity))
        hwsq (sq_nonneg _) (by positivity)
    dsimp only
    rw [step1LowerBarrier_apply, step1UpperBarrier_apply]
    have h1 := abs_le.mp hb0_z
    dsimp [C, C_D] at *
    refine ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨hfr, hy_r⟩ := mem_thinProd_iff.mp hz
    have hx := frontier_subset_closure hfr
    have hy_1 : z.snd ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [hr_mem.2, hy_r.1], by linarith [hr_mem.2, hy_r.2]⟩
    have hzp : z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1) := mem_thinProd_iff.mpr ⟨hx, hy_1⟩
    have hβ_b : |β z| ≤ M_β := (Real.norm_eq_abs _ ▸ hBβ z hzp).trans (le_max_left _ _)
    have hρ1 : C_D ≤ step1Rho s₁ α₀ C_D C_α z.fst := by
      rw [step1Rho_apply]; linarith [hχ_le z.fst hx]
    have hb0_z : |β₀ z.fst * z.snd| ≤ M_b0 := by
      rw [abs_mul]; exact (mul_le_mul (hb0_b z.fst hx) (abs_le.mpr hy_1) (abs_nonneg _)
        (by positivity)).trans_eq (mul_one _)
    have hquad_nn :
        0 ≤ α₀ * Λ₀ * step1Chi s₁ α₀ z.fst * (z.snd - ε * h z.fst) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (lt_of_lt_of_le zero_lt_one (hχ_ge z.fst hx)).le) (sq_nonneg _)
    dsimp only
    rw [step1LowerBarrier_apply, step1UpperBarrier_apply]
    have h1 := abs_le.mp hb0_z
    have h2 := abs_le.mp hβ_b
    dsimp [C_D] at hρ1
    refine ⟨by linarith, by linarith⟩

/-- Direct specialization of Step 1 strict barriers to the standard thin domain `Ω_ε` when
`γ₀ = 0` on `closure Ω`. -/
theorem exists_strictBarriers_of_gammaZero_eq_zero {N k : ℕ} {L M : Type*} [Nonempty L] [Nonempty M]
    {Ω : Set (SpatialVec N)} (hbdd : Bornology.IsBounded Ω)
    {gMinus gPlus : SpatialVec N → ℝ}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F)
    (hc_nonneg : IsCoeffNonneg Ω c)
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N}
    {β₀ : SpatialVec N → ℝ} {kPlus kMinus : SpatialVec N → SpatialVec N}
    {lPlus lMinus : SpatialVec N → ℝ}
    (hbdy : IsBoundaryRegularity Ω β γPlus γMinus βPlus βMinus γ₀ β₀ kPlus kMinus lPlus lMinus)
    {s : SpatialVec N → ℝ} (hglob : IsGlobalEllipticWith Ω σ γ₀ s)
    (hγ₀ : ∀ x ∈ closure Ω, γ₀ x = 0)
    (hh : IsHeightRegularity Ω gMinus gPlus) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ ε₁ ∈ Ioo (0 : ℝ) ε₀, ∃ C > 0,
      ∃ ψBar ψSub : ℝ → ThinVec N → ℝ,
        ∀ ε ∈ Ioo 0 ε₁,
          IsContDiffOnClosure 2 (ψBar ε) (thinProd (closure Ω) (Icc (-r) r)) ∧
          IsContDiffOnClosure 2 (ψSub ε) (thinProd (closure Ω) (Icc (-r) r)) ∧
          (∀ z ∈ topBoundary Ω gPlus ε,
            0 < ⟪γPlus z, ∇ (ψBar ε) z⟫_ℝ - βPlus z) ∧
          (∀ z ∈ bottomBoundary Ω gMinus ε,
            0 < ⟪γMinus z, ∇ (ψBar ε) z⟫_ℝ - βMinus z) ∧
          (∀ z ∈ closure (thinDomain Ω gMinus gPlus ε),
            0 < bellmanIsaacsOp σ b c f z (ψBar ε z) (∇ (ψBar ε) z)
              (TauCeti.hessianOperator (ψBar ε) z)) ∧
          (∀ z ∈ topBoundary Ω gPlus ε,
            ⟪γPlus z, ∇ (ψSub ε) z⟫_ℝ - βPlus z < 0) ∧
          (∀ z ∈ bottomBoundary Ω gMinus ε,
            ⟪γMinus z, ∇ (ψSub ε) z⟫_ℝ - βMinus z < 0) ∧
          (∀ z ∈ closure (thinDomain Ω gMinus gPlus ε),
            bellmanIsaacsOp σ b c f z (ψSub ε z) (∇ (ψSub ε) z)
              (TauCeti.hessianOperator (ψSub ε) z) < 0) ∧
          (∀ z ∈ closure (thinDomain Ω gMinus gPlus ε),
            -C < ψSub ε z ∧ ψSub ε z < ψBar ε z ∧ ψBar ε z < C) ∧
          (∀ z ∈ thinProd (frontier Ω) (Icc (-r) r),
            ψSub ε z < β z ∧ β z < ψBar ε z) := by
  obtain ⟨h, hh_top, hh_sep⟩ := exists_contDiff_between_of_isHeightRegularity hbdd hh
  have hh_cd : IsContDiffOnClosure 2 h (closure Ω) :=
    isContDiffOnClosure_of_contDiff (hh_top.of_le (by simp)) (closure Ω)
  obtain ⟨hgM_cd, hgP_cd, _⟩ := isHeightRegularity_iff.mp hh
  obtain ⟨hβ_c, hγP_c, hγM_c, hβP_c, hβM_c, hγ_snd, _,
      hβ₀_cd, hkP_cd, hkM_cd, hlP_c, hlM_c, hexp⟩ :=
    isBoundaryRegularity_iff.mp hbdy
  rcases (closure Ω).eq_empty_or_nonempty with hempty | hne
  · obtain ⟨r, hr, ε₁, hε₁, C, hC, ψBar, ψSub, hmain⟩ :=
      exists_strictBarriers_graph_step1 hbdd hreg hc_nonneg hglob hγ₀ hβ_c hβ₀_cd
        (C_γ := 0) (C_β := 0) hγ_snd (fun x hx ↦ (hempty ▸ hx).elim)
        (gEpsMinus := fun ε x ↦ ε * gMinus x) (gEpsPlus := fun ε x ↦ ε * gPlus x)
        hε₀ (δ_g := 1) (C_g := 1) zero_lt_one hh_cd
        (fun ε _ ↦ ⟨continuousOn_const.mul hgM_cd.continuousOn,
          continuousOn_const.mul hgP_cd.continuousOn⟩)
        (fun _ _ x hx ↦ (hempty ▸ hx).elim) (fun _ _ x hx ↦ (hempty ▸ hx).elim)
    refine ⟨r, hr, ε₁, hε₁, C, hC, ψBar, ψSub, fun ε hε ↦ ?_⟩
    simpa only [graphTopBoundary_mul, graphBottomBoundary_mul, graphThinDomain_mul] using
      hmain ε hε
  have hK_comp : IsCompact (closure Ω) := hbdd.isCompact_closure
  obtain ⟨x₁, hx₁, hmin1⟩ := hK_comp.exists_isMinOn hne
    (hh_top.continuous.continuousOn.sub hgM_cd.continuousOn)
  obtain ⟨x₂, hx₂, hmin2⟩ := hK_comp.exists_isMinOn hne
    (hgP_cd.continuousOn.sub hh_top.continuous.continuousOn)
  let δ_g : ℝ := min (h x₁ - gMinus x₁) (gPlus x₂ - h x₂)
  have hδ_g : 0 < δ_g := lt_min (sub_pos.mpr (hh_sep x₁ hx₁).1) (sub_pos.mpr (hh_sep x₂ hx₂).2)
  obtain ⟨BgM, hBgM⟩ := hK_comp.exists_bound_of_continuousOn hgM_cd.continuousOn
  obtain ⟨BgP, hBgP⟩ := hK_comp.exists_bound_of_continuousOn hgP_cd.continuousOn
  let C_g : ℝ := max (max BgM BgP) 1
  obtain ⟨δ₁, hδ₁, hexp1⟩ := hexp 1 zero_lt_one
  obtain ⟨BkP, hBkP⟩ := hK_comp.exists_bound_of_continuousOn hkP_cd.continuousOn
  obtain ⟨BkM, hBkM⟩ := hK_comp.exists_bound_of_continuousOn hkM_cd.continuousOn
  obtain ⟨BlP, hBlP⟩ := hK_comp.exists_bound_of_continuousOn hlP_c
  obtain ⟨BlM, hBlM⟩ := hK_comp.exists_bound_of_continuousOn hlM_c
  let M_kl : ℝ := max (max (max BkP BkM) (max BlP BlM)) 0
  have hMkl_nn : 0 ≤ M_kl := le_max_right _ _
  have hK_prod : IsCompact (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) :=
    isCompact_thinProd hK_comp isCompact_Icc
  obtain ⟨BγP, hBγP⟩ := hK_prod.exists_bound_of_continuousOn hγP_c
  obtain ⟨BγM, hBγM⟩ := hK_prod.exists_bound_of_continuousOn hγM_c
  obtain ⟨BβP, hBβP⟩ := hK_prod.exists_bound_of_continuousOn hβP_c
  obtain ⟨BβM, hBβM⟩ := hK_prod.exists_bound_of_continuousOn hβM_c
  obtain ⟨Bβ0, hBβ0⟩ := hK_comp.exists_bound_of_continuousOn hβ₀_cd.continuousOn
  let M_bdy : ℝ := max (max (max BγP BγM) (max (max BβP BβM) Bβ0)) 0
  have hMbdy_nn : 0 ≤ M_bdy := le_max_right _ _
  let C_γ : ℝ := max (1 + M_kl) (M_bdy / δ₁)
  let C_β : ℝ := max (1 + M_kl) (2 * M_bdy / δ₁)
  have hasymp : ∀ x ∈ closure Ω, ∀ y ∈ Icc (-1 : ℝ) 1,
      ‖(γPlus (rowVecToThin x y)).fst‖ ≤ C_γ * |y| ∧
      ‖(γMinus (rowVecToThin x y)).fst‖ ≤ C_γ * |y| ∧
      |βPlus (rowVecToThin x y) - β₀ x| ≤ C_β * |y| ∧
      |βMinus (rowVecToThin x y) + β₀ x| ≤ C_β * |y| := by
    intro x hx y hy
    have hzp : rowVecToThin x y ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1) := by
      rw [mem_thinProd_iff]; simp only [rowVecToThin_apply]; exact ⟨hx, hy⟩
    by_cases hylt : |y| < δ₁
    · obtain ⟨e1, e2, e3, e4⟩ := hexp1 x hx y hy hylt
      rw [hγ₀ x hx, zero_add] at e1
      rw [hγ₀ x hx, neg_zero, zero_add] at e2
      have hkP_b : ‖y • kPlus x‖ ≤ M_kl * |y| := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((hBkP x hx).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
          (abs_nonneg _)
      have hkM_b : ‖y • kMinus x‖ ≤ M_kl * |y| := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((hBkM x hx).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
          (abs_nonneg _)
      have hlP_b : |y * lPlus x| ≤ M_kl * |y| := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _ ▸ hBlP x hx).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))) (abs_nonneg _)
      have hlM_b : |y * lMinus x| ≤ M_kl * |y| := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _ ▸ hBlM x hx).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))) (abs_nonneg _)
      refine ⟨?_, ?_, ?_, ?_⟩
      · have htri := norm_add_le ((γPlus (rowVecToThin x y)).fst - y • kPlus x) (y • kPlus x)
        rw [sub_add_cancel] at htri
        exact (htri.trans (by linarith)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      · have htri := norm_add_le ((γMinus (rowVecToThin x y)).fst - y • kMinus x) (y • kMinus x)
        rw [sub_add_cancel] at htri
        exact (htri.trans (by linarith)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      · have h1 : βPlus (rowVecToThin x y) - β₀ x =
            (βPlus (rowVecToThin x y) - (β₀ x + y * lPlus x)) + y * lPlus x := by ring
        rw [h1]; exact ((abs_add_le _ _).trans (by linarith)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      · have h1 : βMinus (rowVecToThin x y) + β₀ x =
            (βMinus (rowVecToThin x y) - (-β₀ x + y * lMinus x)) + y * lMinus x := by ring
        rw [h1]; exact ((abs_add_le _ _).trans (by linarith)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    · have hyge : δ₁ ≤ |y| := not_lt.mp hylt
      have h1 : M_bdy ≤ (M_bdy / δ₁) * |y| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ₁]; nlinarith
      have h2 : 2 * M_bdy ≤ (2 * M_bdy / δ₁) * |y| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ₁]; nlinarith
      have hγPf : ‖(γPlus (rowVecToThin x y)).fst‖ ≤ M_bdy := by
        have hsq : ‖(γPlus (rowVecToThin x y)).fst‖ ≤ ‖γPlus (rowVecToThin x y)‖ := by
          have : ‖γPlus (rowVecToThin x y)‖ ^ 2 =
              ‖(γPlus (rowVecToThin x y)).fst‖ ^ 2 + |(γPlus (rowVecToThin x y)).snd| ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
          nlinarith [norm_nonneg (γPlus (rowVecToThin x y)),
            norm_nonneg (γPlus (rowVecToThin x y)).fst,
            sq_nonneg |(γPlus (rowVecToThin x y)).snd|]
        exact hsq.trans ((hBγP _ hzp).trans
          ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
      have hγMf : ‖(γMinus (rowVecToThin x y)).fst‖ ≤ M_bdy := by
        have hsq : ‖(γMinus (rowVecToThin x y)).fst‖ ≤ ‖γMinus (rowVecToThin x y)‖ := by
          have : ‖γMinus (rowVecToThin x y)‖ ^ 2 =
              ‖(γMinus (rowVecToThin x y)).fst‖ ^ 2 + |(γMinus (rowVecToThin x y)).snd| ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
          nlinarith [norm_nonneg (γMinus (rowVecToThin x y)),
            norm_nonneg (γMinus (rowVecToThin x y)).fst,
            sq_nonneg |(γMinus (rowVecToThin x y)).snd|]
        exact hsq.trans ((hBγM _ hzp).trans
          ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
      have hβP_b : |βPlus (rowVecToThin x y)| ≤ M_bdy :=
        (Real.norm_eq_abs _ ▸ hBβP _ hzp).trans
          ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
            (le_max_left _ _))))
      have hβM_b : |βMinus (rowVecToThin x y)| ≤ M_bdy :=
        (Real.norm_eq_abs _ ▸ hBβM _ hzp).trans
          ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
            (le_max_left _ _))))
      have hβ0_b : |β₀ x| ≤ M_bdy :=
        (Real.norm_eq_abs _ ▸ hBβ0 x hx).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
      refine ⟨(hγPf.trans h1).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)),
        (hγMf.trans h1).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)),
        ?_, ?_⟩
      · exact (((abs_sub (βPlus (rowVecToThin x y)) (β₀ x)).trans (by linarith)).trans h2).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
      · exact (((abs_add_le (βMinus (rowVecToThin x y)) (β₀ x)).trans (by linarith)).trans h2).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  obtain ⟨r, hr, ε₁, hε₁, C, hC, ψBar, ψSub, hmain⟩ :=
    exists_strictBarriers_graph_step1 hbdd hreg hc_nonneg hglob hγ₀ hβ_c hβ₀_cd
      (C_γ := C_γ) (C_β := C_β) hγ_snd hasymp
      (gEpsMinus := fun ε x ↦ ε * gMinus x) (gEpsPlus := fun ε x ↦ ε * gPlus x)
      hε₀ hδ_g (C_g := C_g) hh_cd
      (fun ε _ ↦ ⟨continuousOn_const.mul hgM_cd.continuousOn,
        continuousOn_const.mul hgP_cd.continuousOn⟩)
      (fun ε hε x hx ↦ ⟨by
          dsimp only [δ_g]
          have hm1 : min (h x₁ - gMinus x₁) (gPlus x₂ - h x₂) ≤ h x - gMinus x :=
            (min_le_left _ _).trans (hmin1 hx)
          nlinarith [hε.1],
        by
          dsimp only [δ_g]
          have hm2 : min (h x₁ - gMinus x₁) (gPlus x₂ - h x₂) ≤ gPlus x - h x :=
            (min_le_right _ _).trans (hmin2 hx)
          nlinarith [hε.1]⟩)
      (fun ε hε x hx ↦ ⟨by
          rw [abs_mul, abs_of_pos hε.1, mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((Real.norm_eq_abs _ ▸ hBgM x hx).trans ((le_max_left _ _).trans (le_max_left _ _)))
            hε.1.le,
        by
          rw [abs_mul, abs_of_pos hε.1, mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((Real.norm_eq_abs _ ▸ hBgP x hx).trans ((le_max_right _ _).trans (le_max_left _ _)))
            hε.1.le⟩)
  refine ⟨r, hr, ε₁, hε₁, C, hC, ψBar, ψSub, fun ε hε ↦ ?_⟩
  simpa only [graphTopBoundary_mul, graphBottomBoundary_mul, graphThinDomain_mul] using
    hmain ε hε

end Step1MainTheorems

end Papers.arxiv_2604_05578
