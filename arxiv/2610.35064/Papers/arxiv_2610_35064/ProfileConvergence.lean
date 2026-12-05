/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Yu Ye, Xiao-Liu Wang, "Type-II
   Singularities of Immersed Locally Convex Curves Evolving under Generalized Anisotropic Gage
   Area-Preserving Flows with Slow Curvature Speeds", arXiv:2610.35064,
   https://arxiv.org/abs/2610.35064. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35064.HamiltonHarnack

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Blow-Up Profile Subsequential Convergence

Subsequential extraction for the angle-shifted rescaled curvature speed
`u_j(ξ, τ) = v_j(θ_j + ξ, τ)` along Hamilton's blow-up rescaling sequence
(`Section 4.5` of Ye–Wang, `arXiv:2610.35064`).

## Main declarations

* `Papers.«arxiv-2610.35064».shiftedRescaledSpeed`: angle-shifted rescaled speed
  `u_j(ξ, τ) = v_j(θ_j + ξ, τ)` together with periodicity, positivity, smoothness, and PDE.
* `Papers.«arxiv-2610.35064».cantor_diagonal_subseq`: Cantor diagonal subsequence extraction.
* `Papers.«arxiv-2610.35064».exists_rescaledSpeed_subseq`: Cantor diagonalization and
  Arzelà–Ascoli extraction of a strictly monotone subsequence `φ : ℕ → ℕ`, a limiting blow-up
  direction `θ_* ∈ [0, 2mπ]`, and a continuous time-monotone limit `u_∞ : ℝ → ℝ → ℝ` with
  `0 ≤ u_∞ ≤ 1`, `u_∞(0, τ) = 1` (`τ ≥ 0`), and uniform convergence `u_{φ(j)} → u_∞` on
  `[-R, R] × [-R, R]` for every `R > 0`.

## Source correspondence

* Source: `Type-II_Singularitiy_under_Anisotropic_Gage_flow.tex`
  (`arXiv:2610.35064`), Section 4.5 (`\eqref{eq:theta-limit}`–`\eqref{eq:u-origin-one}`).

-/

public section

noncomputable section

namespace Papers.arxiv_2610_35064

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff NNReal Real

/-! ### 1. Angle-shifted rescaled speed and equicontinuity -/

/-- Angle-shifted rescaled curvature speed `u_j(ξ, τ) = v_j(θ_j + ξ, τ)`. -/
def shiftedRescaledSpeed {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (j : ℕ) (ξ τ : ℝ) : ℝ :=
  rescaledSpeed flow seq j (seq.θ_j j + ξ) τ

theorem shiftedRescaledSpeed_def {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (j : ℕ) (ξ τ : ℝ) :
    shiftedRescaledSpeed flow seq j ξ τ = rescaledSpeed flow seq j (seq.θ_j j + ξ) τ := by
  rw [shiftedRescaledSpeed]

lemma shiftedRescaledSpeed_zero_zero {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow) (j : ℕ) :
    shiftedRescaledSpeed flow seq j 0 0 = 1 := by
  rw [shiftedRescaledSpeed_def, add_zero]
  exact rescaledSpeed_self_zero flow seq j

lemma shiftedRescaledSpeed_zero_pos {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow) (j : ℕ) (ξ : ℝ) :
    0 < shiftedRescaledSpeed flow seq j ξ 0 := by
  rw [shiftedRescaledSpeed_def]
  exact rescaledSpeed_zero_pos flow seq j (seq.θ_j j + ξ)

lemma shiftedRescaledSpeed_zero_le_one {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow) (j : ℕ) (ξ : ℝ) :
    shiftedRescaledSpeed flow seq j ξ 0 ≤ 1 := by
  rw [shiftedRescaledSpeed_def]
  exact rescaledSpeed_zero_le_one flow seq j (seq.θ_j j + ξ)

/-- Positivity `0 < shiftedRescaledSpeed flow seq j ξ τ` while `rescaledTime flow seq j τ ∈ [0, T)`.
-/
lemma shiftedRescaledSpeed_pos {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    {j : ℕ} (ξ : ℝ) {τ : ℝ} (ht : rescaledTime flow seq j τ ∈ Ico 0 T) :
    0 < shiftedRescaledSpeed flow seq j ξ τ := by
  rw [shiftedRescaledSpeed_def]
  exact rescaledSpeed_pos flow seq (seq.θ_j j + ξ) ht

/-- `2mπ`-periodicity of `ξ ↦ shiftedRescaledSpeed flow seq j ξ τ` while `rescaledTime flow seq j τ
∈ [0, T)`. -/
lemma shiftedRescaledSpeed_periodic {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    {j : ℕ} {τ : ℝ} (ht : rescaledTime flow seq j τ ∈ Ico 0 T) :
    Periodic (fun ξ ↦ shiftedRescaledSpeed flow seq j ξ τ) (period m) := fun ξ ↦ by
  dsimp only
  rw [shiftedRescaledSpeed_def, shiftedRescaledSpeed_def, ← add_assoc]
  exact rescaledSpeed_periodic flow seq ht (seq.θ_j j + ξ)

/-- Joint `C^∞` smoothness of `(ξ, τ) ↦ shiftedRescaledSpeed flow seq j ξ τ` on the rescaled
space-time domain. -/
lemma shiftedRescaledSpeed_smoothOn {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow) (j : ℕ) :
    ContDiffOn ℝ ∞ (uncurry (shiftedRescaledSpeed flow seq j))
      (univ ×ˢ Ioo (-(seq.q_j j) ^ flow.p * seq.t_j j)
        ((seq.q_j j) ^ flow.p * (T - seq.t_j j))) := by
  have heq : uncurry (shiftedRescaledSpeed flow seq j) =
      uncurry (rescaledSpeed flow seq j) ∘ fun p : ℝ × ℝ ↦ (seq.θ_j j + p.1, p.2) := by
    ext ⟨ξ, τ⟩; exact shiftedRescaledSpeed_def flow seq j ξ τ
  rw [heq]
  have hshift : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (seq.θ_j j + p.1, p.2)) :=
    (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  exact (rescaledSpeed_smoothOn flow seq j).comp hshift.contDiffOn fun p hp ↦ ⟨mem_univ _, hp.2⟩

/-- Spatial `C^∞` smoothness of `ξ ↦ shiftedRescaledSpeed flow seq j ξ τ` while `rescaledTime flow
seq j τ ∈ [0, T)`. -/
lemma shiftedRescaledSpeed_slice_smooth {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    {j : ℕ} {τ : ℝ} (ht : rescaledTime flow seq j τ ∈ Ico 0 T) :
    ContDiff ℝ ∞ (fun ξ ↦ shiftedRescaledSpeed flow seq j ξ τ) := by
  have heq : (fun ξ ↦ shiftedRescaledSpeed flow seq j ξ τ) =
      (fun θ ↦ rescaledSpeed flow seq j θ τ) ∘ fun ξ ↦ seq.θ_j j + ξ := by
    ext ξ; exact shiftedRescaledSpeed_def flow seq j ξ τ
  rw [heq]
  exact (rescaledSpeed_slice_smooth flow seq ht).comp (contDiff_const.add contDiff_id)

/-- Parabolic PDE satisfied by the angle-shifted rescaled speed `u_j(ξ, τ) = v_j(θ_j + ξ, τ)`. -/
lemma deriv_shiftedRescaledSpeed_eq {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    {j : ℕ} {ξ τ : ℝ} (ht : rescaledTime flow seq j τ ∈ Ioo 0 T) :
    deriv (shiftedRescaledSpeed flow seq j ξ) τ =
      (α / a.φ (seq.θ_j j + ξ)) * (shiftedRescaledSpeed flow seq j ξ τ) ^ flow.p *
        (deriv (deriv (fun r ↦ shiftedRescaledSpeed flow seq j r τ)) ξ +
          shiftedRescaledSpeed flow seq j ξ τ - rescaledNonlocal flow seq j τ) := by
  have ht_ico : rescaledTime flow seq j τ ∈ Ico 0 T := Ioo_subset_Ico_self ht
  have hv_s : ContDiff ℝ ∞ (fun θ' ↦ rescaledSpeed flow seq j θ' τ) :=
    rescaledSpeed_slice_smooth flow seq ht_ico
  have hv1_s : ContDiff ℝ ∞ (deriv (fun θ' ↦ rescaledSpeed flow seq j θ' τ)) := by
    simpa using hv_s.iterate_deriv 1
  have hplus : HasDerivAt (fun r : ℝ ↦ seq.θ_j j + r) 1 ξ := by
    simpa using (hasDerivAt_id ξ).const_add (seq.θ_j j)
  have hd1 : deriv (fun r ↦ shiftedRescaledSpeed flow seq j r τ) =
      fun r ↦ deriv (fun θ' ↦ rescaledSpeed flow seq j θ' τ) (seq.θ_j j + r) := by
    ext r
    have hr : HasDerivAt (fun x : ℝ ↦ seq.θ_j j + x) 1 r := by
      simpa using (hasDerivAt_id r).const_add (seq.θ_j j)
    have hfun : (fun x ↦ shiftedRescaledSpeed flow seq j x τ) =
        fun x ↦ rescaledSpeed flow seq j (seq.θ_j j + x) τ := by
      ext x; exact shiftedRescaledSpeed_def flow seq j x τ
    rw [hfun]
    simpa [Function.comp_def] using
      ((hv_s.differentiable (by simp) (seq.θ_j j + r)).hasDerivAt.comp r hr).deriv
  have hd2 : deriv (deriv (fun r ↦ shiftedRescaledSpeed flow seq j r τ)) ξ =
      deriv (deriv (fun θ' ↦ rescaledSpeed flow seq j θ' τ)) (seq.θ_j j + ξ) := by
    rw [hd1]
    simpa [Function.comp_def] using
      ((hv1_s.differentiable (by simp) (seq.θ_j j + ξ)).hasDerivAt.comp ξ hplus).deriv
  have htime : deriv (shiftedRescaledSpeed flow seq j ξ) τ =
      deriv (rescaledSpeed flow seq j (seq.θ_j j + ξ)) τ := by
    have hfun : shiftedRescaledSpeed flow seq j ξ = rescaledSpeed flow seq j (seq.θ_j j + ξ) := by
      ext s; exact shiftedRescaledSpeed_def flow seq j ξ s
    rw [hfun]
  rw [htime, deriv_rescaledSpeed_eq flow seq ht, hd2, shiftedRescaledSpeed_def]
  ring

private lemma shiftedRescaledSpeed_space_lip {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    {j : ℕ} {τ M_R : ℝ} (ht : rescaledTime flow seq j τ ∈ Ico 0 T)
    (hgrad : ∀ θ : ℝ, |deriv (fun θ' ↦ rescaledSpeed flow seq j θ' τ) θ| ≤ M_R)
    (ξ₁ ξ₂ : ℝ) :
    |shiftedRescaledSpeed flow seq j ξ₂ τ - shiftedRescaledSpeed flow seq j ξ₁ τ| ≤
      M_R * |ξ₂ - ξ₁| := by
  have hv_d := (rescaledSpeed_slice_smooth flow seq ht).differentiable (by simp)
  have hdiff : ∀ a_pt b_pt : ℝ, a_pt < b_pt →
      |shiftedRescaledSpeed flow seq j b_pt τ - shiftedRescaledSpeed flow seq j a_pt τ| ≤
        M_R * (b_pt - a_pt) := by
    intro a_pt b_pt hab
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun x ↦ rescaledSpeed flow seq j (seq.θ_j j + x) τ)
      (fun x ↦ deriv (fun θ' ↦ rescaledSpeed flow seq j θ' τ) (seq.θ_j j + x)) hab
      ((hv_d.continuous.comp (continuous_const.add continuous_id)).continuousOn)
      fun x _ ↦ by
        have hr : HasDerivAt (fun y : ℝ ↦ seq.θ_j j + y) 1 x := by
          simpa using (hasDerivAt_id x).const_add (seq.θ_j j)
        exact ((hv_d (seq.θ_j j + x)).hasDerivAt.scomp x hr).congr_deriv (by ring)
    have hpos : 0 < b_pt - a_pt := sub_pos.mpr hab
    have heq : shiftedRescaledSpeed flow seq j b_pt τ - shiftedRescaledSpeed flow seq j a_pt τ =
        deriv (fun θ' ↦ rescaledSpeed flow seq j θ' τ) (seq.θ_j j + c) * (b_pt - a_pt) := by
      rw [shiftedRescaledSpeed_def, shiftedRescaledSpeed_def, hslope, div_mul_cancel₀ _ hpos.ne']
    rw [heq, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (hgrad (seq.θ_j j + c)) hpos.le
  rcases lt_trichotomy ξ₁ ξ₂ with hlt | rfl | hgt
  · rw [abs_of_pos (sub_pos.mpr hlt)]; exact hdiff ξ₁ ξ₂ hlt
  · simp
  · rw [abs_sub_comm (shiftedRescaledSpeed flow seq j ξ₂ τ), abs_sub_comm ξ₂ ξ₁,
      abs_of_pos (sub_pos.mpr hgt)]
    exact hdiff ξ₂ ξ₁ hgt

/-- Uniform upper bound and joint spatial-Lipschitz / temporal-`1/2`-Hölder equicontinuity of
`shiftedRescaledSpeed` on `ℝ × [-R, R]` for large `j`. -/
lemma shiftedRescaledSpeed_equicont {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (hl₀ : ∃ l₀ > 0, ∀ t ∈ Ico 0 T, l₀ ≤ flow.L t)
    {R : ℝ} (hR : 0 < R) :
    ∃ M_R C_R : ℝ, 0 < M_R ∧ 0 < C_R ∧ ∃ J : ℕ, ∀ j ≥ J,
      ∀ ξ₁ ξ₂ : ℝ, ∀ τ₁ ∈ Icc (-R) R, ∀ τ₂ ∈ Icc (-R) R,
        0 < shiftedRescaledSpeed flow seq j ξ₁ τ₁ ∧
        shiftedRescaledSpeed flow seq j ξ₁ τ₁ ≤ M_R ∧
        |shiftedRescaledSpeed flow seq j ξ₂ τ₂ - shiftedRescaledSpeed flow seq j ξ₁ τ₁| ≤
          M_R * |ξ₂ - ξ₁| + C_R * |τ₂ - τ₁| ^ (1 / 2 : ℝ) := by
  obtain ⟨M_R, hMR_pos, J₀, hJ₀⟩ := rescaled_gradient_bound flow seq hR
  obtain ⟨C_R, hCR_pos, J₁, hJ₁⟩ := rescaled_time_equicont flow seq hl₀ hR
  obtain ⟨J₂, hJ₂⟩ := eventually_rescaledTime_mem_Ioo flow seq hR
  refine ⟨M_R, C_R, hMR_pos, hCR_pos, max J₀ (max J₁ J₂), fun j hj ξ₁ ξ₂ τ₁ hτ₁ τ₂ hτ₂ ↦ ?_⟩
  have hj₀ := le_of_max_le_left hj
  have hj₁ := le_of_max_le_left (le_of_max_le_right hj)
  have hj₂ := le_of_max_le_right (le_of_max_le_right hj)
  have ht₁ : rescaledTime flow seq j τ₁ ∈ Ico 0 T :=
    ⟨(hJ₂ j hj₂ τ₁ hτ₁).1.le, lt_trans (hJ₂ j hj₂ τ₁ hτ₁).2 (seq.T_j_lt_T j)⟩
  have ht₂ : rescaledTime flow seq j τ₂ ∈ Ico 0 T :=
    ⟨(hJ₂ j hj₂ τ₂ hτ₂).1.le, lt_trans (hJ₂ j hj₂ τ₂ hτ₂).2 (seq.T_j_lt_T j)⟩
  have hspace := shiftedRescaledSpeed_space_lip flow seq ht₂
    (fun θ ↦ (hJ₀ j hj₀ θ τ₂ hτ₂).2) ξ₁ ξ₂
  have htime : |shiftedRescaledSpeed flow seq j ξ₁ τ₂ - shiftedRescaledSpeed flow seq j ξ₁ τ₁| ≤
      C_R * |τ₂ - τ₁| ^ (1 / 2 : ℝ) := by
    rw [shiftedRescaledSpeed_def, shiftedRescaledSpeed_def]
    exact hJ₁ j hj₁ (seq.θ_j j + ξ₁) τ₁ hτ₁ τ₂ hτ₂
  refine ⟨shiftedRescaledSpeed_pos flow seq ξ₁ ht₁, ?_, ?_⟩
  · rw [shiftedRescaledSpeed_def]; exact (hJ₀ j hj₀ (seq.θ_j j + ξ₁) τ₁ hτ₁).1
  · have htri := abs_sub_le (shiftedRescaledSpeed flow seq j ξ₂ τ₂)
      (shiftedRescaledSpeed flow seq j ξ₁ τ₂) (shiftedRescaledSpeed flow seq j ξ₁ τ₁)
    linarith

/-! ### 2. Cantor diagonalization and Arzelà–Ascoli extraction -/

/-- Cantor diagonal extraction of a common strictly monotone subsequence along which a countable
family of sequences converges. -/
lemma cantor_diagonal_subseq {f : ℕ → ℕ → ℝ}
    (hex : ∀ (k : ℕ) (σ : ℕ → ℕ), StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ l : ℝ, Tendsto (fun j ↦ f k (σ (τ j))) atTop (𝓝 l)) :
    ∃ (ρ : ℕ → ℕ) (L : ℕ → ℝ),
      StrictMono ρ ∧ ∀ k : ℕ, Tendsto (fun j ↦ f k (ρ j)) atTop (𝓝 (L k)) := by
  let step : (k : ℕ) → (σ : {σ : ℕ → ℕ // StrictMono σ}) →
      {p : {τ : ℕ → ℕ // StrictMono τ} × ℝ //
        Tendsto (fun j ↦ f k (σ.1 (p.1.1 j))) atTop (𝓝 p.2)} := fun k σ ↦
    let h := hex k σ.1 σ.2
    ⟨⟨⟨Classical.choose h, (Classical.choose_spec h).1⟩,
      Classical.choose (Classical.choose_spec h).2⟩,
      (Classical.choose_spec (Classical.choose_spec h).2)⟩
  let seqAt : ℕ → {σ : ℕ → ℕ // StrictMono σ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun k prev ↦
      ⟨prev.1 ∘ (step k prev).1.1.1, prev.2.comp (step k prev).1.1.2⟩
  let L : ℕ → ℝ := fun k ↦ (step k (seqAt k)).1.2
  have hsub_rel : ∀ k : ℕ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (seqAt (k + 1)).1 = (seqAt k).1 ∘ ψ :=
    fun k ↦ ⟨(step k (seqAt k)).1.1.1, (step k (seqAt k)).1.1.2, rfl⟩
  have htower : ∀ (k d : ℕ), ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (seqAt (k + d)).1 = (seqAt k).1 ∘ ψ := by
    intro k d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨ψ₁, hψ₁_m, hψ₁_eq⟩ := ih
      obtain ⟨ψ₂, hψ₂_m, hψ₂_eq⟩ := hsub_rel (k + d)
      refine ⟨ψ₁ ∘ ψ₂, hψ₁_m.comp hψ₂_m, ?_⟩
      rw [← Nat.add_assoc, hψ₂_eq, hψ₁_eq, Function.comp_assoc]
  let ρ : ℕ → ℕ := fun j ↦ (seqAt j).1 j
  have hρ_mono : StrictMono ρ := by
    refine strictMono_nat_of_lt_succ fun j ↦ ?_
    obtain ⟨ψ, hψ_m, hψ_eq⟩ := hsub_rel j
    change (seqAt j).1 j < (seqAt (j + 1)).1 (j + 1)
    rw [hψ_eq, Function.comp_apply]
    exact (seqAt j).2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (hψ_m.id_le _))
  refine ⟨ρ, L, hρ_mono, fun k ↦ ?_⟩
  have hlim_k : Tendsto (fun j ↦ f k ((seqAt (k + 1)).1 j)) atTop (𝓝 (L k)) :=
    (step k (seqAt k)).2
  have htail : ∀ m : ℕ, ∃ n : ℕ, ρ (k + 1 + m) = (seqAt (k + 1)).1 n ∧ m ≤ n := fun m ↦ by
    obtain ⟨ψ, hψ_m, hψ_eq⟩ := htower (k + 1) m
    refine ⟨ψ (k + 1 + m), ?_, ?_⟩
    · change (seqAt (k + 1 + m)).1 (k + 1 + m) = _
      rw [hψ_eq, Function.comp_apply]
    · exact le_trans (Nat.le_add_left m (k + 1)) (hψ_m.id_le _)
  let idx : ℕ → ℕ := fun m ↦ Classical.choose (htail m)
  have hidx_eq : ∀ m, ρ (k + 1 + m) = (seqAt (k + 1)).1 (idx m) :=
    fun m ↦ (Classical.choose_spec (htail m)).1
  have hidx_tendsto : Tendsto idx atTop atTop :=
    tendsto_atTop_mono (fun m ↦ (Classical.choose_spec (htail m)).2) tendsto_natCast_atTop_atTop
  have hshift_lim : Tendsto (fun m ↦ f k (ρ (k + 1 + m))) atTop (𝓝 (L k)) := by
    simp_rw [hidx_eq]
    exact hlim_k.comp hidx_tendsto
  exact (tendsto_add_atTop_iff_nat (k + 1)).mp (by simpa [Nat.add_comm] using hshift_lim)

private lemma uniformCauchySeqOn_of_rat_lim {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (hl₀ : ∃ l₀ > 0, ∀ t ∈ Ico 0 T, l₀ ≤ flow.L t)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hq_pt_lim : ∀ q : ℚ × ℚ, ∃ l : ℝ,
      Tendsto (fun j ↦ shiftedRescaledSpeed flow seq (φ j) q.1 q.2) atTop (𝓝 l))
    {R : ℝ} (hR : 0 < R) :
    UniformCauchySeqOn
      (fun j (p : ℝ × ℝ) ↦ shiftedRescaledSpeed flow seq (φ j) p.1 p.2) atTop
      (Icc (-R) R ×ˢ Icc (-R) R) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨M_R, C_R, hMR_pos, hCR_pos, J_R, hJ_R⟩ :=
    shiftedRescaledSpeed_equicont flow seq hl₀ (by linarith : 0 < R + 1)
  set δ : ℝ := min (1 / 2 : ℝ) (min (ε / (12 * M_R)) ((ε / (12 * C_R)) ^ 2))
  have hδ_pos : 0 < δ := by positivity
  have hK_comp : IsCompact (Icc (-R) R ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨S, hS_cov⟩ :=
    hK_comp.elim_finite_subcover (fun z : ℝ × ℝ ↦ Metric.ball z δ)
      (fun _ ↦ Metric.isOpen_ball)
      (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self hδ_pos⟩)
  have hdense : DenseRange (fun q : ℚ × ℚ ↦ ((q.1 : ℝ), (q.2 : ℝ))) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have hq_pick : ∀ z : ℝ × ℝ, ∃ q : ℚ × ℚ, dist z ((q.1 : ℝ), (q.2 : ℝ)) < δ := fun z ↦ by
    obtain ⟨_, ⟨q, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp (hdense.closure_range ▸ Set.mem_univ z) δ hδ_pos
    exact ⟨q, hdist⟩
  let qOf : ℝ × ℝ → ℚ × ℚ := fun z ↦ Classical.choose (hq_pick z)
  have hqOf_dist : ∀ z : ℝ × ℝ, dist z ((qOf z).1, (qOf z).2) < δ :=
    fun z ↦ Classical.choose_spec (hq_pick z)
  have hmod_le : ∀ p z : ℝ × ℝ, p ∈ Icc (-R) R ×ˢ Icc (-R) R → dist p z < δ →
      ∀ j ≥ J_R,
        |shiftedRescaledSpeed flow seq (φ j) p.1 p.2 -
          shiftedRescaledSpeed flow seq (φ j) (qOf z).1 (qOf z).2| < ε / 3 := by
    intro p z hp hpz j hj
    have hj_φ : J_R ≤ φ j := le_trans hj (hφ_mono.id_le j)
    have hpq : dist p ((qOf z).1, (qOf z).2) < 2 * δ := by
      linarith [dist_triangle p z ((qOf z).1, (qOf z).2), hqOf_dist z]
    have hξ_diff : |(p.1 : ℝ) - (qOf z).1| ≤ 2 * δ := by
      have h1 : dist p.1 ((qOf z).1 : ℝ) ≤ dist p ((qOf z).1, (qOf z).2) := by
        rw [Prod.dist_eq]; exact le_max_left _ _
      exact Real.dist_eq p.1 (qOf z).1 ▸ h1.trans hpq.le
    have hτ_diff : |(p.2 : ℝ) - (qOf z).2| ≤ 2 * δ := by
      have h2 : dist p.2 ((qOf z).2 : ℝ) ≤ dist p ((qOf z).1, (qOf z).2) := by
        rw [Prod.dist_eq]; exact le_max_right _ _
      exact Real.dist_eq p.2 (qOf z).2 ▸ h2.trans hpq.le
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hp2_mem : p.2 ∈ Icc (-(R + 1)) (R + 1) :=
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    have hq2_mem : ((qOf z).2 : ℝ) ∈ Icc (-(R + 1)) (R + 1) := by
      have habs := abs_sub_le_iff.mp hτ_diff
      constructor <;> linarith [hp.2.1, hp.2.2]
    have heq_bd := (hJ_R (φ j) hj_φ ((qOf z).1) p.1 ((qOf z).2 : ℝ) hq2_mem p.2 hp2_mem).2.2
    have h1 : M_R * |p.1 - ((qOf z).1 : ℝ)| ≤ ε / 6 := by
      have hδ_le1 : δ ≤ ε / (12 * M_R) := (min_le_right _ _).trans (min_le_left _ _)
      have hdiv : 2 * (ε / (12 * M_R)) = ε / (6 * M_R) := by ring
      have hδ1 : 2 * δ ≤ ε / (6 * M_R) := by linarith
      calc M_R * |p.1 - ((qOf z).1 : ℝ)| ≤ M_R * (2 * δ) :=
            mul_le_mul_of_nonneg_left hξ_diff hMR_pos.le
        _ ≤ M_R * (ε / (6 * M_R)) := mul_le_mul_of_nonneg_left hδ1 hMR_pos.le
        _ = ε / 6 := by field_simp [hMR_pos.ne']
    have h2 : C_R * |p.2 - ((qOf z).2 : ℝ)| ^ (1 / 2 : ℝ) < ε / 6 := by
      have hδ_le2 : δ ≤ (ε / (12 * C_R)) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hpos6 : 0 < ε / (6 * C_R) := by positivity
      have hsq_eq : (ε / (12 * C_R)) ^ 2 = (ε / (6 * C_R)) ^ 2 / 4 := by ring
      have hδ2 : 2 * δ < (ε / (6 * C_R)) ^ 2 := by
        nlinarith [sq_pos_of_pos hpos6]
      have hpow_lt : |p.2 - ((qOf z).2 : ℝ)| ^ (1 / 2 : ℝ) < ε / (6 * C_R) := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' hpos6]; linarith
      calc C_R * |p.2 - ((qOf z).2 : ℝ)| ^ (1 / 2 : ℝ)
          < C_R * (ε / (6 * C_R)) := mul_lt_mul_of_pos_left hpow_lt hCR_pos
        _ = ε / 6 := by field_simp [hCR_pos.ne']
    linarith
  have hfin_cauchy : ∀ z ∈ S, ∃ N_z : ℕ, ∀ j ≥ N_z, ∀ j' ≥ N_z,
      |shiftedRescaledSpeed flow seq (φ j) (qOf z).1 (qOf z).2 -
        shiftedRescaledSpeed flow seq (φ j') (qOf z).1 (qOf z).2| < ε / 3 := fun z _ ↦ by
    obtain ⟨l, hl⟩ := hq_pt_lim (qOf z)
    obtain ⟨N_z, hN_z⟩ := Metric.tendsto_atTop.mp hl (ε / 6) (by positivity)
    refine ⟨N_z, fun j hj j' hj' ↦ ?_⟩
    have h1 := hN_z j hj; have h2 := hN_z j' hj'
    rw [Real.dist_eq] at h1 h2
    linarith [abs_sub_le (shiftedRescaledSpeed flow seq (φ j) (qOf z).1 (qOf z).2) l
      (shiftedRescaledSpeed flow seq (φ j') (qOf z).1 (qOf z).2), abs_sub_comm l
      (shiftedRescaledSpeed flow seq (φ j') (qOf z).1 (qOf z).2)]
  choose N_of hN_of using hfin_cauchy
  let N_max : ℕ := max J_R (S.attach.sup fun z ↦ N_of z.1 z.2)
  refine ⟨N_max, fun j hj j' hj' p hp ↦ ?_⟩
  obtain ⟨z, hzS, hpz⟩ := Set.mem_iUnion₂.mp (hS_cov hp)
  have hNz_le : N_of z hzS ≤ N_max :=
    (Finset.le_sup (f := fun w : {w : ℝ × ℝ // w ∈ S} ↦ N_of w.1 w.2)
      (Finset.mem_attach S ⟨z, hzS⟩)).trans (le_max_right _ _)
  have h1 := hmod_le p z hp hpz j (le_trans (le_max_left _ _) hj)
  have h2 := hN_of z hzS j (le_trans hNz_le hj) j' (le_trans hNz_le hj')
  have h3 := hmod_le p z hp hpz j' (le_trans (le_max_left _ _) hj')
  rw [abs_sub_comm] at h3; rw [Real.dist_eq]
  have htri1 := abs_sub_le (shiftedRescaledSpeed flow seq (φ j) p.1 p.2)
    (shiftedRescaledSpeed flow seq (φ j) (qOf z).1 (qOf z).2)
    (shiftedRescaledSpeed flow seq (φ j') p.1 p.2)
  have htri2 := abs_sub_le (shiftedRescaledSpeed flow seq (φ j) (qOf z).1 (qOf z).2)
    (shiftedRescaledSpeed flow seq (φ j') (qOf z).1 (qOf z).2)
    (shiftedRescaledSpeed flow seq (φ j') p.1 p.2)
  linarith

private lemma rescaledLimit_time_mono {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (hl₀ : ∃ l₀ > 0, ∀ t ∈ Ico 0 T, l₀ ≤ flow.L t)
    {φ : ℕ → ℕ} {uInf : ℝ → ℝ → ℝ}
    (hφ_mono : StrictMono φ)
    (hu_pt_lim : ∀ ξ τ : ℝ,
      Tendsto (fun j ↦ shiftedRescaledSpeed flow seq (φ j) ξ τ) atTop (𝓝 (uInf ξ τ)))
    (ξ τ₁ τ₂ : ℝ) (hτ₁₂ : τ₁ < τ₂) :
    uInf ξ τ₁ ≤ uInf ξ τ₂ := by
  have hR_bound : ∀ R : ℝ, max |τ₁| |τ₂| + 1 ≤ R →
      ((R + τ₁) / (R + τ₂)) * uInf ξ τ₁ ≤ uInf ξ τ₂ := fun R hR ↦ by
    have hR_pos : 0 < R := by linarith [le_max_left |τ₁| |τ₂|, abs_nonneg τ₁]
    obtain ⟨ε_j, _, hε_lim, J_h, hJ_h⟩ := rescaled_integrated_harnack flow seq hl₀ hR_pos
    have hε_φ : Tendsto (ε_j ∘ φ) atTop (𝓝 0) := hε_lim.comp hφ_mono.tendsto_atTop
    have hexp_lim : Tendsto (fun j ↦ Real.exp (-Real.sqrt (ε_j (φ j)) * (τ₂ - τ₁)))
        atTop (𝓝 1) := by
      have h0 : Tendsto (fun j ↦ -Real.sqrt (ε_j (φ j)) * (τ₂ - τ₁)) atTop (𝓝 0) := by
        simpa using ((Real.continuous_sqrt.tendsto 0).comp hε_φ).neg.mul_const (τ₂ - τ₁)
      simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp h0
    have hlhs_lim : Tendsto (fun j ↦ ((R + τ₁) / (R + τ₂)) *
        Real.exp (-Real.sqrt (ε_j (φ j)) * (τ₂ - τ₁)) *
        shiftedRescaledSpeed flow seq (φ j) ξ τ₁)
        atTop (𝓝 (((R + τ₁) / (R + τ₂)) * uInf ξ τ₁)) := by
      simpa [mul_one] using (tendsto_const_nhds.mul hexp_lim).mul (hu_pt_lim ξ τ₁)
    refine le_of_tendsto_of_tendsto hlhs_lim (hu_pt_lim ξ τ₂)
      (eventually_atTop.mpr ⟨J_h, fun j hj ↦ ?_⟩)
    dsimp only
    rw [shiftedRescaledSpeed_def, shiftedRescaledSpeed_def]
    exact hJ_h (φ j) (le_trans hj (hφ_mono.id_le j)) (seq.θ_j (φ j) + ξ) τ₁ τ₂
      (by linarith [neg_abs_le τ₁, le_max_left |τ₁| |τ₂|]) hτ₁₂
      (by linarith [le_abs_self τ₂, le_max_right |τ₁| |τ₂|])
  let R_seq : ℕ → ℝ := fun k ↦ max |τ₁| |τ₂| + 1 + (k : ℝ)
  have hR_lim : Tendsto (fun k : ℕ ↦ ((R_seq k + τ₁) / (R_seq k + τ₂)) * uInf ξ τ₁)
      atTop (𝓝 (uInf ξ τ₁)) := by
    have hR_atTop : Tendsto R_seq atTop atTop :=
      tendsto_atTop_add_const_left atTop _ tendsto_natCast_atTop_atTop
    have hratio : Tendsto (fun k : ℕ ↦ (R_seq k + τ₁) / (R_seq k + τ₂)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 + τ₁ / R_seq k) / (1 + τ₂ / R_seq k)) atTop (𝓝 1) := by
        have ht1 : Tendsto (fun k : ℕ ↦ 1 + τ₁ / R_seq k) atTop (𝓝 (1 + 0)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := τ₁)).div_atTop hR_atTop)
        have ht2 : Tendsto (fun k : ℕ ↦ 1 + τ₂ / R_seq k) atTop (𝓝 (1 + 0)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := τ₂)).div_atTop hR_atTop)
        have hdiv : Tendsto (fun k : ℕ ↦ (1 + τ₁ / R_seq k) / (1 + τ₂ / R_seq k))
            atTop (𝓝 ((1 + 0) / (1 + 0))) :=
          (ht1.div ht2 (by norm_num : (1 : ℝ) + 0 ≠ 0)).congr fun _ ↦ rfl
        simpa using hdiv
      refine h1.congr' ?_
      filter_upwards [tendsto_atTop.mp hR_atTop (max |τ₁| |τ₂| + 1)] with k hk
      have hRk_pos : 0 < R_seq k := by linarith [le_max_left |τ₁| |τ₂|, abs_nonneg τ₁]
      have hRk2_pos : 0 < R_seq k + τ₂ := by linarith [neg_abs_le τ₂, le_max_right |τ₁| |τ₂|]
      field_simp [hRk_pos.ne', hRk2_pos.ne']
    simpa using hratio.mul_const (uInf ξ τ₁)
  exact le_of_tendsto hR_lim (Eventually.of_forall fun k ↦
    hR_bound (R_seq k) (by dsimp [R_seq]; linarith [Nat.cast_nonneg (α := ℝ) k]))

/-- Subsequential convergence of the angle-shifted rescaled speed `u_j(ξ, τ) = v_j(θ_j + ξ, τ)`. -/
theorem exists_rescaledSpeed_subseq {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (hl₀ : ∃ l₀ > 0, ∀ t ∈ Ico 0 T, l₀ ≤ flow.L t) :
    ∃ (φ : ℕ → ℕ) (θStar : ℝ) (uInf : ℝ → ℝ → ℝ),
      StrictMono φ ∧
      θStar ∈ Icc 0 (period m) ∧
      Tendsto (seq.θ_j ∘ φ) atTop (𝓝 θStar) ∧
      Continuous (uncurry uInf) ∧
      (∀ R > 0, TendstoUniformlyOn
        (fun j (p : ℝ × ℝ) ↦ shiftedRescaledSpeed flow seq (φ j) p.1 p.2)
        (uncurry uInf) atTop (Icc (-R) R ×ˢ Icc (-R) R)) ∧
      (∀ ξ τ : ℝ, 0 ≤ uInf ξ τ ∧ uInf ξ τ ≤ 1) ∧
      uInf 0 0 = 1 ∧
      (∀ τ : ℝ, Periodic (fun ξ ↦ uInf ξ τ) (period m)) ∧
      (∀ ξ τ₁ τ₂ : ℝ, τ₁ < τ₂ → uInf ξ τ₁ ≤ uInf ξ τ₂) ∧
      (∀ τ : ℝ, 0 ≤ τ → uInf 0 τ = 1) := by
  have : Denumerable (ℚ × ℚ) := Denumerable.ofEncodableOfInfinite (ℚ × ℚ)
  obtain ⟨θStar, hθ_mem, ψ, hψ_mono, hθ_lim⟩ :=
    isCompact_Icc.tendsto_subseq seq.θ_mem
  let enumQ : ℕ → ℚ × ℚ := (Denumerable.eqv (ℚ × ℚ)).symm
  obtain ⟨ρ, L_q, hρ_mono, hrat_lim⟩ := cantor_diagonal_subseq
    (f := fun k j ↦ shiftedRescaledSpeed flow seq (ψ j) (enumQ k).1 (enumQ k).2)
    fun k σ hσ_mono ↦ by
      set R_k : ℝ := |((enumQ k).2 : ℝ)| + 1
      obtain ⟨M_k, _, hMk_pos, _, J_k, hJ_k⟩ :=
        shiftedRescaledSpeed_equicont flow seq hl₀ (by positivity : 0 < R_k)
      let B_k : ℝ := max M_k
        ((Finset.range (J_k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
          fun j ↦ |shiftedRescaledSpeed flow seq (ψ (σ j)) (enumQ k).1 (enumQ k).2|)
      have hBk_nn : 0 ≤ B_k := hMk_pos.le.trans (le_max_left _ _)
      have hmem_k : ∀ j : ℕ,
          shiftedRescaledSpeed flow seq (ψ (σ j)) (enumQ k).1 (enumQ k).2 ∈ Icc (-B_k) B_k :=
        fun j ↦ by
          by_cases hj : J_k ≤ j
          · have hsub : J_k ≤ ψ (σ j) := le_trans hj ((hψ_mono.comp hσ_mono).id_le j)
            have hτ : ((enumQ k).2 : ℝ) ∈ Icc (-R_k) R_k := by
              dsimp only [R_k]; constructor <;> linarith [neg_abs_le ((enumQ k).2 : ℝ),
                le_abs_self ((enumQ k).2 : ℝ)]
            obtain ⟨hpos, hle, _⟩ := hJ_k (ψ (σ j)) hsub
              ((enumQ k).1 : ℝ) ((enumQ k).1 : ℝ) ((enumQ k).2 : ℝ) hτ ((enumQ k).2 : ℝ) hτ
            exact ⟨by linarith, hle.trans (le_max_left _ _)⟩
          · push Not at hj
            have hmem_r : j ∈ Finset.range (J_k + 1) := Finset.mem_range.mpr (by omega)
            have habs_le : |shiftedRescaledSpeed flow seq (ψ (σ j)) (enumQ k).1 (enumQ k).2| ≤
                B_k := (Finset.le_sup' (fun i ↦ |shiftedRescaledSpeed flow seq (ψ (σ i))
                  (enumQ k).1 (enumQ k).2|) hmem_r).trans (le_max_right _ _)
            exact abs_le.mp habs_le
      obtain ⟨l, _, τ, hτ_mono, hl_lim⟩ := isCompact_Icc.tendsto_subseq hmem_k
      exact ⟨τ, hτ_mono, l, hl_lim⟩
  let φ : ℕ → ℕ := ψ ∘ ρ
  have hφ_mono : StrictMono φ := hψ_mono.comp hρ_mono
  have hq_pt_lim : ∀ q : ℚ × ℚ, ∃ l : ℝ,
      Tendsto (fun j ↦ shiftedRescaledSpeed flow seq (φ j) q.1 q.2) atTop (𝓝 l) := fun q ↦ by
    obtain ⟨k, rfl⟩ := (Denumerable.eqv (ℚ × ℚ)).symm.surjective q
    exact ⟨L_q k, hrat_lim k⟩
  have hunif_cauchy := fun R (hR : 0 < R) ↦
    uniformCauchySeqOn_of_rat_lim flow seq hl₀ hφ_mono hq_pt_lim hR
  have hpt_cauchy : ∀ p : ℝ × ℝ,
      CauchySeq (fun j ↦ shiftedRescaledSpeed flow seq (φ j) p.1 p.2) := fun p ↦ by
    set R : ℝ := max |p.1| |p.2| + 1
    have hp_mem : p ∈ Icc (-R) R ×ˢ Icc (-R) R := by
      dsimp only [R]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        linarith [neg_abs_le p.1, le_abs_self p.1, neg_abs_le p.2, le_abs_self p.2,
          le_max_left |p.1| |p.2|, le_max_right |p.1| |p.2|]
    exact (hunif_cauchy R (by positivity)).cauchySeq hp_mem
  let uInf : ℝ → ℝ → ℝ := fun ξ τ ↦
    limUnder atTop (fun j ↦ shiftedRescaledSpeed flow seq (φ j) ξ τ)
  have hu_pt_lim : ∀ ξ τ : ℝ,
      Tendsto (fun j ↦ shiftedRescaledSpeed flow seq (φ j) ξ τ) atTop (𝓝 (uInf ξ τ)) :=
    fun ξ τ ↦ tendsto_nhds_limUnder
      (by simpa using cauchySeq_tendsto_of_complete (hpt_cauchy (ξ, τ)))
  have hu_unif : ∀ R > 0, TendstoUniformlyOn
      (fun j (p : ℝ × ℝ) ↦ shiftedRescaledSpeed flow seq (φ j) p.1 p.2)
      (uncurry uInf) atTop (Icc (-R) R ×ˢ Icc (-R) R) := fun R hR ↦
    (hunif_cauchy R hR).tendstoUniformlyOn_of_tendsto fun p _ ↦ hu_pt_lim p.1 p.2
  have hu_cont : Continuous (uncurry uInf) := by
    rw [continuous_iff_continuousAt]
    intro p
    set R : ℝ := max |p.1| |p.2| + 1
    have hnhds : Icc (-R) R ×ˢ Icc (-R) R ∈ 𝓝 p := by
      have hx : Ioo (-R) R ∈ 𝓝 p.1 := Ioo_mem_nhds (by
        dsimp only [R]; linarith [neg_abs_le p.1, le_max_left |p.1| |p.2|]) (by
        dsimp only [R]; linarith [le_abs_self p.1, le_max_left |p.1| |p.2|])
      have hy : Ioo (-R) R ∈ 𝓝 p.2 := Ioo_mem_nhds (by
        dsimp only [R]; linarith [neg_abs_le p.2, le_max_right |p.1| |p.2|]) (by
        dsimp only [R]; linarith [le_abs_self p.2, le_max_right |p.1| |p.2|])
      exact Filter.mem_of_superset (prod_mem_nhds hx hy)
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have hcont_on : ContinuousOn (uncurry uInf) (Icc (-R) R ×ˢ Icc (-R) R) := by
      refine (hu_unif R (by positivity)).continuousOn ?_
      obtain ⟨J₂, hJ₂⟩ := eventually_rescaledTime_mem_Ioo flow seq (by positivity : 0 < R)
      refine (eventually_atTop.mpr ⟨J₂, fun j hj ↦ ?_⟩).frequently
      have hj_φ : J₂ ≤ φ j := le_trans hj (hφ_mono.id_le j)
      refine (shiftedRescaledSpeed_smoothOn flow seq (φ j)).continuousOn.mono fun q hq ↦ ?_
      exact ⟨mem_univ _, (rescaledTime_mem_Ioo_T_iff flow seq (φ j) q.2).mp
        ⟨(hJ₂ (φ j) hj_φ q.2 hq.2).1, lt_trans (hJ₂ (φ j) hj_φ q.2 hq.2).2 (seq.T_j_lt_T (φ j))⟩⟩
    exact hcont_on.continuousAt hnhds
  have hu_bounds : ∀ ξ τ : ℝ, 0 ≤ uInf ξ τ ∧ uInf ξ τ ≤ 1 := fun ξ τ ↦ by
    set R : ℝ := |τ| + 1
    obtain ⟨J₂, hJ₂⟩ := eventually_rescaledTime_mem_Ioo flow seq (by positivity : 0 < R)
    obtain ⟨J_H, hJ_H⟩ :=
      eventually_atTop.mp (tendsto_atTop.mp seq.H_tendsto (|τ| + 1))
    have hτ_mem : τ ∈ Icc (-R) R := by
      dsimp only [R]; constructor <;> linarith [neg_abs_le τ, le_abs_self τ]
    have hnn : 0 ≤ uInf ξ τ := by
      refine ge_of_tendsto (hu_pt_lim ξ τ) (eventually_atTop.mpr ⟨J₂, fun j hj ↦ ?_⟩)
      have hj_φ : J₂ ≤ φ j := le_trans hj (hφ_mono.id_le j)
      rw [shiftedRescaledSpeed_def]
      exact (rescaledSpeed_pos flow seq (seq.θ_j (φ j) + ξ)
        ⟨(hJ₂ (φ j) hj_φ τ hτ_mem).1.le,
         lt_trans (hJ₂ (φ j) hj_φ τ hτ_mem).2 (seq.T_j_lt_T (φ j))⟩).le
    have hp_pos : 0 < flow.p := by linarith [flow.two_le_p]
    have hrpow_lim : Tendsto (fun j ↦ (shiftedRescaledSpeed flow seq (φ j) ξ τ) ^ flow.p)
        atTop (𝓝 ((uInf ξ τ) ^ flow.p)) :=
      ((Real.continuous_rpow_const hp_pos.le).tendsto (uInf ξ τ)).comp (hu_pt_lim ξ τ)
    have hH_ratio_lim : Tendsto (fun j ↦ seq.H_j (φ j) / (seq.H_j (φ j) - τ)) atTop (𝓝 1) := by
      have hH_φ : Tendsto (seq.H_j ∘ φ) atTop atTop := seq.H_tendsto.comp hφ_mono.tendsto_atTop
      have hsub_lim : Tendsto (fun j ↦ (1 - τ / seq.H_j (φ j))⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hH_φ)).inv₀
          (by norm_num : (1 : ℝ) - 0 ≠ 0)
      refine hsub_lim.congr' ?_
      filter_upwards [eventually_atTop.mpr
        ⟨J_H, fun j hj ↦ hJ_H (φ j) (le_trans hj (hφ_mono.id_le j))⟩] with j hH
      have hH_pos : 0 < seq.H_j (φ j) := by linarith [abs_nonneg τ]
      have hH_sub_pos : 0 < seq.H_j (φ j) - τ := by linarith [le_abs_self τ]
      have h1 : 1 - τ / seq.H_j (φ j) = (seq.H_j (φ j) - τ) / seq.H_j (φ j) := by
        field_simp [hH_pos.ne']
      rw [h1, inv_div]
    have hrpow_le_one : (uInf ξ τ) ^ flow.p ≤ 1 := by
      refine le_of_tendsto_of_tendsto hrpow_lim hH_ratio_lim
        (eventually_atTop.mpr ⟨max J₂ J_H, fun j hj ↦ ?_⟩)
      have hj₂ : J₂ ≤ φ j := le_trans (le_of_max_le_left hj) (hφ_mono.id_le j)
      have hjH : J_H ≤ φ j := le_trans (le_of_max_le_right hj) (hφ_mono.id_le j)
      have hH := hJ_H (φ j) hjH
      dsimp only
      rw [shiftedRescaledSpeed_def]
      exact rescaledSpeed_rpow_p_le flow seq (seq.θ_j (φ j) + ξ)
        ⟨(hJ₂ (φ j) hj₂ τ hτ_mem).1.le, (hJ₂ (φ j) hj₂ τ hτ_mem).2.le⟩
        (by linarith [le_abs_self τ])
    refine ⟨hnn, ?_⟩
    by_contra hgt; push Not at hgt
    exact not_lt_of_ge hrpow_le_one (Real.one_lt_rpow hgt hp_pos)
  have hu_00 : uInf 0 0 = 1 := by
    have hconst : (fun j ↦ shiftedRescaledSpeed flow seq (φ j) 0 0) = fun _ ↦ (1 : ℝ) :=
      funext fun j ↦ shiftedRescaledSpeed_zero_zero flow seq (φ j)
    have hlim := hu_pt_lim 0 0
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hu_per : ∀ τ : ℝ, Periodic (fun ξ ↦ uInf ξ τ) (period m) := fun τ ξ ↦ by
    set R : ℝ := |τ| + 1
    obtain ⟨J₂, hJ₂⟩ := eventually_rescaledTime_mem_Ioo flow seq (by positivity : 0 < R)
    have hτ_mem : τ ∈ Icc (-R) R := by
      dsimp only [R]; constructor <;> linarith [neg_abs_le τ, le_abs_self τ]
    refine tendsto_nhds_unique (hu_pt_lim (ξ + period m) τ) ((hu_pt_lim ξ τ).congr' ?_)
    refine eventually_atTop.mpr ⟨J₂, fun j hj ↦ ?_⟩
    have hj_φ : J₂ ≤ φ j := le_trans hj (hφ_mono.id_le j)
    have ht_ico : rescaledTime flow seq (φ j) τ ∈ Ico 0 T :=
      ⟨(hJ₂ (φ j) hj_φ τ hτ_mem).1.le, lt_trans (hJ₂ (φ j) hj_φ τ hτ_mem).2 (seq.T_j_lt_T (φ j))⟩
    exact (shiftedRescaledSpeed_periodic flow seq ht_ico ξ).symm
  have hu_mono := rescaledLimit_time_mono flow seq hl₀ hφ_mono hu_pt_lim
  have hu_origin : ∀ τ : ℝ, 0 ≤ τ → uInf 0 τ = 1 := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ with rfl | hpos
    · exact hu_00
    · exact le_antisymm (hu_bounds 0 τ).2 (hu_00 ▸ hu_mono 0 0 τ hpos)
  exact ⟨φ, θStar, uInf, hφ_mono, hθ_mem, hθ_lim.comp hρ_mono.tendsto_atTop, hu_cont, hu_unif,
    hu_bounds, hu_00, hu_per, hu_mono, hu_origin⟩

end Papers.arxiv_2610_35064

end
