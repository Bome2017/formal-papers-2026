module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Cheng, Baixiang Wu, Jun Xian, "Stable
   phase retrieval from short-time linear canonical transforms of signals in Gaussian
   shift-invariant spaces", arXiv:2605.07842, https://arxiv.org/abs/2605.07842. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07842.DiscreteError
public import Papers.arxiv_2605_07842.GlobalStability

/-!
# Discrete STLCT Reconstruction Algorithm and Uniform Local Error Bounds

This module formalizes Algorithm 1 and the uniform local discretization error
bound (Eq. (5.9)--Eq. (5.10)) from Subsections 5.1--5.2 of
`arXiv:2605.07842`:

1. **Algorithm 1**: `anchorDetector` (`𝒜`), `IsValidAnchorSelection`,
   `anchorMag` (`A_j`), `localRecon` (`R_j`), `phaseTransition` (`ρ_j`), and
   `stlctReconstruct` (`ℛ`), together with piecewise evaluation identities on the middle, left,
   and right anchor subintervals.
2. **Uniform local discretization bound**: `localDiscError` (`E_j`), explicit constants
   `discConstD1`--`discConstD4` (`D_1, D_2, D_3, D_4`), and `localDiscError_uniform_le`.

## Main declarations

* `anchorDetector`, `IsValidAnchorSelection`, `anchorMag`, `localRecon`, `phaseTransition`,
  `stlctReconstruct`
* `localDiscError`, `discConstD1`, `discConstD2`, `discConstD3`, `discConstD4`,
  `localDiscError_le_sum_discConst`, `localDiscError_uniform_le`

## Source correspondence

Corresponds to Subsections 5.1--5.2 of
`stlct_pr_arXiv.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform Real InnerProductSpace ComplexConjugate MatrixGroups

namespace Papers.arxiv_2605_07842

/-! ### Subsection 5.1: Reconstruction Algorithm -/

/-- Anchor detector `𝒜(t) := h ∑_{n = -N}^N ∑_{k = -H}^H Y_{n,k} T_{(β/2) n} φ̃_0(t)`
(Eq. (5.2), and Step 1 of Algorithm 1). -/
def anchorDetector (σ β h : ℝ) (N H : ℕ) (Y : ℤ → ℤ → ℝ) (t : ℝ) : ℝ :=
  h * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
      Y n k * (dualTensorGaussian σ β 0 (t - (β / 2) * (n : ℝ))).re

theorem anchorDetector_def (σ β h : ℝ) (N H : ℕ) (Y : ℤ → ℤ → ℝ) (t : ℝ) :
    anchorDetector σ β h N H Y t =
      h * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          Y n k * (dualTensorGaussian σ β 0 (t - (β / 2) * (n : ℝ))).re := by rfl

@[simp, grind =]
theorem anchorDetector_apply (σ β h : ℝ) (N H : ℕ) (Y : ℤ → ℤ → ℝ) (t : ℝ) :
    anchorDetector σ β h N H Y t =
      h * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          Y n k * (dualTensorGaussian σ β 0 (t - (β / 2) * (n : ℝ))).re := by rfl

/-- Complex cast identity `(anchorDetector σ β h N H Y t : ℂ) = localDiscApprox A σ β h N H Y t 0`.
-/
theorem ofReal_anchorDetector_eq_localDiscApprox_zero (A : SL(2, ℝ)) (σ β h : ℝ) (N H : ℕ)
    (Y : ℤ → ℤ → ℝ) (t : ℝ) :
    (anchorDetector σ β h N H Y t : ℂ) = localDiscApprox A σ β h N H Y t 0 := by
  rw [anchorDetector_apply, localDiscApprox_apply]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hre : ((dualTensorGaussian σ β 0 (t - (β / 2) * (n : ℝ))).re : ℂ) =
      dualTensorGaussian σ β 0 (t - (β / 2) * (n : ℝ)) :=
    Complex.ext rfl
      (by simpa using (dualTensorGaussian_im_eq_zero σ β 0 (t - (β / 2) * (n : ℝ))).symm)
  simp only [mul_zero, zero_div, Complex.exp_zero, one_mul, zero_mul, mul_one, add_zero, hre,
    Finset.sum_mul]

/-- Step 2 of Algorithm 1: anchor points `-s = p_0 < ⋯ < p_{J-1} = s`
(`2 ≤ J`) satisfying `𝒜(p_j) ≥ γ̃`, `p_{j+1} - p_j ≤ r`, and `p_{j+2} - p_j ≥ r` whenever
`j + 2 < J`. -/
def IsValidAnchorSelection (σ β h : ℝ) (N H : ℕ) (Y : ℤ → ℤ → ℝ) (r γ_tilde s : ℝ)
    {J : ℕ} (p : Fin J → ℝ) : Prop :=
  ∃ hJ : 2 ≤ J,
    StrictMono p ∧
    p ⟨0, by omega⟩ = -s ∧
    p ⟨J - 1, by omega⟩ = s ∧
    (∀ j : Fin J, γ_tilde ≤ anchorDetector σ β h N H Y (p j)) ∧
    (∀ j : ℕ, (hj : j + 1 < J) → p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩ ≤ r) ∧
    (∀ j : ℕ, (hj : j + 2 < J) → r ≤ p ⟨j + 2, hj⟩ - p ⟨j, by omega⟩)

theorem isValidAnchorSelection_iff {σ β h : ℝ} {N H : ℕ} {Y : ℤ → ℤ → ℝ} {r γ_tilde s : ℝ}
    {J : ℕ} {p : Fin J → ℝ} :
    IsValidAnchorSelection σ β h N H Y r γ_tilde s p ↔
      ∃ hJ : 2 ≤ J,
        StrictMono p ∧
        p ⟨0, by omega⟩ = -s ∧
        p ⟨J - 1, by omega⟩ = s ∧
        (∀ j : Fin J, γ_tilde ≤ anchorDetector σ β h N H Y (p j)) ∧
        (∀ j : ℕ, (hj : j + 1 < J) → p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩ ≤ r) ∧
        (∀ j : ℕ, (hj : j + 2 < J) → r ≤ p ⟨j + 2, hj⟩ - p ⟨j, by omega⟩) := Iff.rfl

/-- Discrete anchor magnitude `A_j := 𝒜(p_j)` (Eq. (5.3)). -/
def anchorMag (σ β h : ℝ) (N H : ℕ) (Y : ℤ → ℤ → ℝ) {J : ℕ} (p : Fin J → ℝ) (j : Fin J) : ℝ :=
  anchorDetector σ β h N H Y (p j)

theorem anchorMag_def (σ β h : ℝ) (N H : ℕ) (Y : ℤ → ℤ → ℝ) {J : ℕ} (p : Fin J → ℝ)
    (j : Fin J) :
    anchorMag σ β h N H Y p j = anchorDetector σ β h N H Y (p j) := by rfl

@[simp, grind =]
theorem anchorMag_apply (σ β h : ℝ) (N H : ℕ) (Y : ℤ → ℤ → ℝ) {J : ℕ} (p : Fin J → ℝ)
    (j : Fin J) :
    anchorMag σ β h N H Y p j = anchorDetector σ β h N H Y (p j) := by rfl

/-- Local discrete reconstruction `R_j(ξ)` near anchor `p_j` (Eq. (5.4)). -/
def localRecon (A : SL(2, ℝ)) (σ β h : ℝ) (N H : ℕ) (Y : ℤ → ℤ → ℝ) {J : ℕ} (p : Fin J → ℝ)
    (j : Fin J) (ξ : ℝ) : ℂ :=
  ((h / Real.sqrt (anchorMag σ β h N H Y p j) : ℝ) : ℂ) *
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Complex.exp (-Real.pi * Complex.I * (A 0 0 : ℂ) * (β : ℂ) * (n : ℂ) * (ξ : ℂ) /
        (A 0 1 : ℂ)) *
      (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        (Y n k : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (h : ℂ) * (k : ℂ) / (A 0 1 : ℂ))) *
      dualTensorGaussian σ β ξ (p j + ξ - (β / 2) * (n : ℝ))

theorem localRecon_def (A : SL(2, ℝ)) (σ β h : ℝ) (N H : ℕ) (Y : ℤ → ℤ → ℝ) {J : ℕ}
    (p : Fin J → ℝ) (j : Fin J) (ξ : ℝ) :
    localRecon A σ β h N H Y p j ξ =
      ((h / Real.sqrt (anchorMag σ β h N H Y p j) : ℝ) : ℂ) *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Complex.exp (-Real.pi * Complex.I * (A 0 0 : ℂ) * (β : ℂ) * (n : ℂ) * (ξ : ℂ) /
            (A 0 1 : ℂ)) *
          (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            (Y n k : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (h : ℂ) * (k : ℂ) /
                (A 0 1 : ℂ))) *
          dualTensorGaussian σ β ξ (p j + ξ - (β / 2) * (n : ℝ)) := by rfl

/-- Conjugate relation `localRecon A σ β h N H Y p j ξ = star (𝒢_{p_j}(ξ)) / √A_j`
(Section 5.2, line 1119). -/
theorem localRecon_eq_star_localDiscApprox_div (A : SL(2, ℝ)) (σ β h : ℝ) (N H : ℕ)
    (Y : ℤ → ℤ → ℝ) {J : ℕ} (p : Fin J → ℝ) (j : Fin J) (ξ : ℝ) :
    localRecon A σ β h N H Y p j ξ =
      star (localDiscApprox A σ β h N H Y (p j) ξ) /
        ((Real.sqrt (anchorMag σ β h N H Y p j) : ℝ) : ℂ) := by
  rw [localRecon_def, localDiscApprox_apply]
  have hstar_sum :
      star ((h : ℂ) * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Complex.exp (Real.pi * Complex.I * (A 0 0 : ℂ) * (β : ℂ) * (n : ℂ) * (ξ : ℂ) /
          (A 0 1 : ℂ)) *
        (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          (Y n k : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (h : ℂ) * (k : ℂ) /
              (A 0 1 : ℂ))) *
        dualTensorGaussian σ β ξ (p j + ξ - (β / 2) * (n : ℝ))) =
      (h : ℂ) * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Complex.exp (-Real.pi * Complex.I * (A 0 0 : ℂ) * (β : ℂ) * (n : ℂ) * (ξ : ℂ) /
          (A 0 1 : ℂ)) *
        (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          (Y n k : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (h : ℂ) * (k : ℂ) / (A 0 1 : ℂ))) *
        dualTensorGaussian σ β ξ (p j + ξ - (β / 2) * (n : ℝ)) := by
    simp only [Complex.star_def, map_mul, map_sum, Complex.conj_ofReal]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hdual : (starRingEnd ℂ) (dualTensorGaussian σ β ξ (p j + ξ - (β / 2) * (n : ℝ))) =
        dualTensorGaussian σ β ξ (p j + ξ - (β / 2) * (n : ℝ)) :=
      Complex.conj_eq_iff_im.mpr (dualTensorGaussian_im_eq_zero σ β ξ _)
    rw [hdual, ← Complex.exp_conj]
    congr 2
    · congr 1
      simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast]
      ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.exp_conj]
      congr 2
      simp only [map_div₀, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
        map_intCast, map_ofNat]
      ring
  rw [hstar_sum]
  push_cast
  ring

/-- Phase transition factor `ρ_k := R_k(p_{k+1} - p_k) / ‖R_k(p_{k+1} - p_k)‖` for
`k : Fin (J - 1)` (Eq. (5.5)). -/
def phaseTransition (A : SL(2, ℝ)) (σ β h : ℝ) (N H : ℕ) (Y : ℤ → ℤ → ℝ) {J : ℕ}
    (p : Fin J → ℝ) (k : Fin (J - 1)) : ℂ :=
  let w := localRecon A σ β h N H Y p ⟨k.1, by omega⟩ (p ⟨k.1 + 1, by omega⟩ - p ⟨k.1, by omega⟩)
  w / (‖w‖ : ℂ)

theorem phaseTransition_def (A : SL(2, ℝ)) (σ β h : ℝ) (N H : ℕ) (Y : ℤ → ℤ → ℝ) {J : ℕ}
    (p : Fin J → ℝ) (k : Fin (J - 1)) :
    phaseTransition A σ β h N H Y p k =
      let w := localRecon A σ β h N H Y p ⟨k.1, by omega⟩
        (p ⟨k.1 + 1, by omega⟩ - p ⟨k.1, by omega⟩)
      w / (‖w‖ : ℂ) := by rfl

/-- Global reconstructed signal `ℛ(t)` produced by Step 4 of Algorithm 1
(Eq. (5.6)). With `0`-based midpoint index `μ₀ = (J - 1) / 2`
(corresponding to `1`-based `μ = ⌈J / 2⌉`), `ℛ` evaluates `R_{μ₀}` on `[p_{μ₀}, p_{μ₀+1}]`,
propagates phases leftward by `conj (ρ_j ⋯ ρ_{μ₀ - 1})` on `[p_j, p_{j+1})` for `j < μ₀`, and
propagates phases rightward by `ρ_{μ₀} ⋯ ρ_{j - 1}` on `(p_j, p_{j+1}]` for `j > μ₀`. -/
def stlctReconstruct (A : SL(2, ℝ)) (σ β h : ℝ) (N H : ℕ) (Y : ℤ → ℤ → ℝ) {J : ℕ}
    (p : Fin J → ℝ) (t : ℝ) : ℂ :=
  if hJ : 2 ≤ J then
    let μ₀ : ℕ := (J - 1) / 2
    if t ∈ Set.Icc (p ⟨μ₀, by omega⟩) (p ⟨μ₀ + 1, by omega⟩) then
      localRecon A σ β h N H Y p ⟨μ₀, by omega⟩ (t - p ⟨μ₀, by omega⟩)
    else
      ∑ j : Fin (J - 1),
        if j.1 < μ₀ ∧ t ∈ Set.Ico (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩) then
          star (∏ k ∈ Finset.univ.filter (fun k : Fin (J - 1) ↦ j.1 ≤ k.1 ∧ k.1 < μ₀),
            phaseTransition A σ β h N H Y p k) *
            localRecon A σ β h N H Y p ⟨j.1, by omega⟩ (t - p ⟨j.1, by omega⟩)
        else if μ₀ < j.1 ∧ t ∈ Set.Ioc (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩) then
          (∏ k ∈ Finset.univ.filter (fun k : Fin (J - 1) ↦ μ₀ ≤ k.1 ∧ k.1 < j.1),
            phaseTransition A σ β h N H Y p k) *
            localRecon A σ β h N H Y p ⟨j.1, by omega⟩ (t - p ⟨j.1, by omega⟩)
        else 0
  else 0

theorem stlctReconstruct_middle (A : SL(2, ℝ)) (σ β h : ℝ) (N H : ℕ) (Y : ℤ → ℤ → ℝ)
    {J : ℕ} (hJ : 2 ≤ J) (p : Fin J → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (p ⟨(J - 1) / 2, by omega⟩) (p ⟨(J - 1) / 2 + 1, by omega⟩)) :
    stlctReconstruct A σ β h N H Y p t =
      localRecon A σ β h N H Y p ⟨(J - 1) / 2, by omega⟩
        (t - p ⟨(J - 1) / 2, by omega⟩) := by
  simp only [stlctReconstruct, hJ, ↓reduceDIte]
  rw [ite_eq_left ht]

theorem stlctReconstruct_left (A : SL(2, ℝ)) (σ β h : ℝ) (N H : ℕ) (Y : ℤ → ℤ → ℝ)
    {J : ℕ} (hJ : 2 ≤ J) {p : Fin J → ℝ} (hp : StrictMono p)
    (j : Fin (J - 1)) (hj : j.1 < (J - 1) / 2) {t : ℝ}
    (ht : t ∈ Set.Ico (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩)) :
    stlctReconstruct A σ β h N H Y p t =
      star (∏ k ∈ Finset.univ.filter (fun k : Fin (J - 1) ↦ j.1 ≤ k.1 ∧ k.1 < (J - 1) / 2),
        phaseTransition A σ β h N H Y p k) *
        localRecon A σ β h N H Y p ⟨j.1, by omega⟩ (t - p ⟨j.1, by omega⟩) := by
  let μ₀ : ℕ := (J - 1) / 2
  have hp_le_μ : p ⟨j.1 + 1, by omega⟩ ≤ p ⟨μ₀, by omega⟩ :=
    hp.monotone (by simp only [Fin.le_def]; omega)
  have ht_not_mid : t ∉ Set.Icc (p ⟨μ₀, by omega⟩) (p ⟨μ₀ + 1, by omega⟩) := fun hm ↦
    not_lt_of_ge (hp_le_μ.trans hm.1) ht.2
  simp only [stlctReconstruct, hJ, ↓reduceDIte]
  rw [ite_eq_right ht_not_mid, Finset.sum_eq_single j]
  · rw [ite_eq_left ⟨hj, ht⟩]
  · intro b _ hbj
    have hne_val : b.1 ≠ j.1 := fun heq ↦ hbj (Fin.ext heq)
    have hnot1 : ¬(b.1 < μ₀ ∧ t ∈ Set.Ico (p ⟨b.1, by omega⟩) (p ⟨b.1 + 1, by omega⟩)) := by
      rintro ⟨_, htb⟩
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have hle : p ⟨b.1 + 1, by omega⟩ ≤ p ⟨j.1, by omega⟩ :=
          hp.monotone (by simp only [Fin.le_def]; omega)
        linarith [htb.2, ht.1]
      · have hle : p ⟨j.1 + 1, by omega⟩ ≤ p ⟨b.1, by omega⟩ :=
          hp.monotone (by simp only [Fin.le_def]; omega)
        linarith [ht.2, htb.1]
    have hnot2 : ¬(μ₀ < b.1 ∧ t ∈ Set.Ioc (p ⟨b.1, by omega⟩) (p ⟨b.1 + 1, by omega⟩)) := by
      rintro ⟨hbμ, htb⟩
      have hle : p ⟨μ₀, by omega⟩ ≤ p ⟨b.1, by omega⟩ :=
        hp.monotone (by simp only [Fin.le_def]; omega)
      linarith [ht.2, hp_le_μ, htb.1]
    rw [ite_eq_right hnot1, ite_eq_right hnot2]
  · intro habs; exact False.elim (habs (Finset.mem_univ j))

theorem stlctReconstruct_right (A : SL(2, ℝ)) (σ β h : ℝ) (N H : ℕ) (Y : ℤ → ℤ → ℝ)
    {J : ℕ} (hJ : 2 ≤ J) {p : Fin J → ℝ} (hp : StrictMono p)
    (j : Fin (J - 1)) (hj : (J - 1) / 2 < j.1) {t : ℝ}
    (ht : t ∈ Set.Ioc (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩)) :
    stlctReconstruct A σ β h N H Y p t =
      (∏ k ∈ Finset.univ.filter (fun k : Fin (J - 1) ↦ (J - 1) / 2 ≤ k.1 ∧ k.1 < j.1),
        phaseTransition A σ β h N H Y p k) *
        localRecon A σ β h N H Y p ⟨j.1, by omega⟩ (t - p ⟨j.1, by omega⟩) := by
  let μ₀ : ℕ := (J - 1) / 2
  have hp_ge_μ : p ⟨μ₀ + 1, by omega⟩ ≤ p ⟨j.1, by omega⟩ :=
    hp.monotone (by simp only [Fin.le_def]; omega)
  have ht_not_mid : t ∉ Set.Icc (p ⟨μ₀, by omega⟩) (p ⟨μ₀ + 1, by omega⟩) := fun hm ↦
    not_lt_of_ge (hm.2.trans hp_ge_μ) ht.1
  simp only [stlctReconstruct, hJ, ↓reduceDIte]
  rw [ite_eq_right ht_not_mid, Finset.sum_eq_single j]
  · have hnotL : ¬(j.1 < μ₀ ∧ t ∈ Set.Ico (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩)) :=
      fun hL ↦ by omega
    rw [ite_eq_right hnotL, ite_eq_left ⟨hj, ht⟩]
  · intro b _ hbj
    have hne_val : b.1 ≠ j.1 := fun heq ↦ hbj (Fin.ext heq)
    have hnot1 : ¬(b.1 < μ₀ ∧ t ∈ Set.Ico (p ⟨b.1, by omega⟩) (p ⟨b.1 + 1, by omega⟩)) := by
      rintro ⟨hbμ, htb⟩
      have hle : p ⟨b.1 + 1, by omega⟩ ≤ p ⟨μ₀ + 1, by omega⟩ :=
        hp.monotone (by simp only [Fin.le_def]; omega)
      linarith [htb.2, hp_ge_μ, ht.1]
    have hnot2 : ¬(μ₀ < b.1 ∧ t ∈ Set.Ioc (p ⟨b.1, by omega⟩) (p ⟨b.1 + 1, by omega⟩)) := by
      rintro ⟨_, htb⟩
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have hle : p ⟨b.1 + 1, by omega⟩ ≤ p ⟨j.1, by omega⟩ :=
          hp.monotone (by simp only [Fin.le_def]; omega)
        linarith [htb.2, ht.1]
      · have hle : p ⟨j.1 + 1, by omega⟩ ≤ p ⟨b.1, by omega⟩ :=
          hp.monotone (by simp only [Fin.le_def]; omega)
        linarith [ht.2, htb.1]
    rw [ite_eq_right hnot1, ite_eq_right hnot2]
  · intro habs; exact False.elim (habs (Finset.mem_univ j))

/-! ### Subsection 5.2: Local Discretization Error `E_j` and Constants `D_1, D_2, D_3, D_4` -/

/-- Local discrete reconstruction error `E_j(ξ) := ‖f_ξ(p_j + ξ) - 𝒢_{p_j}(ξ)‖`
(Eq. (5.7)). -/
def localDiscError (A : SL(2, ℝ)) (σ β h : ℝ) (N H : ℕ) (f : ℝ → ℂ) (Y : ℤ → ℤ → ℝ)
    {J : ℕ} (p : Fin J → ℝ) (j : Fin J) (ξ : ℝ) : ℝ :=
  ‖tensorProd f ξ (p j + ξ) - localDiscApprox A σ β h N H Y (p j) ξ‖

theorem localDiscError_def (A : SL(2, ℝ)) (σ β h : ℝ) (N H : ℕ) (f : ℝ → ℂ) (Y : ℤ → ℤ → ℝ)
    {J : ℕ} (p : Fin J → ℝ) (j : Fin J) (ξ : ℝ) :
    localDiscError A σ β h N H f Y p j ξ =
      ‖tensorProd f ξ (p j + ξ) - localDiscApprox A σ β h N H Y (p j) ξ‖ := by rfl

theorem localDiscError_nonneg (A : SL(2, ℝ)) (σ β h : ℝ) (N H : ℕ) (f : ℝ → ℂ) (Y : ℤ → ℤ → ℝ)
    {J : ℕ} (p : Fin J → ℝ) (j : Fin J) (ξ : ℝ) :
    0 ≤ localDiscError A σ β h N H f Y p j ξ := norm_nonneg _

/-- Evaluation at `ξ = 0`: `E_j(0) = |‖f(p_j)‖² - A_j|` (Step 1 of Theorem 5.4, line 1313). -/
theorem localDiscError_zero_eq (A : SL(2, ℝ)) (σ β h : ℝ) (N H : ℕ) (f : ℝ → ℂ) (Y : ℤ → ℤ → ℝ)
    {J : ℕ} (p : Fin J → ℝ) (j : Fin J) :
    localDiscError A σ β h N H f Y p j 0 = |‖f (p j)‖ ^ 2 - anchorMag σ β h N H Y p j| := by
  rw [localDiscError_def, anchorMag_apply, ← ofReal_anchorDetector_eq_localDiscApprox_zero A,
    add_zero, tensorProd_apply, sub_zero]
  have hsq : f (p j) * star (f (p j)) = ((‖f (p j)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.conj_mul']; norm_cast
  rw [hsq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- Discretization constant `D_1` (Eq. (5.10)). -/
def discConstD1 (σ β r : ℝ) : ℝ :=
  (4 * Real.sqrt Real.pi * σ / (dualDecayRate σ β * β)) * dualDecayConst σ β *
    Real.exp (r ^ 2 / (4 * σ ^ 2)) * (1 + 2 * Real.sqrt (2 * Real.pi) * σ / β) ^ 2

/-- Discretization constant `D_2` (Eq. (5.10)). -/
def discConstD2 (σ β r : ℝ) : ℝ :=
  4 * Real.sqrt Real.pi * dualDecayConst σ β * σ * Real.exp (r ^ 2 / (4 * σ ^ 2)) *
    (1 + 2 * Real.sqrt (2 * Real.pi) * σ / β) ^ 2 * (1 + 2 / (dualDecayRate σ β * β)) *
    Real.exp (1 + r / σ)

/-- Discretization constant `D_3` (Eq. (5.10)). -/
def discConstD3 (σ β r : ℝ) : ℝ :=
  2 * Real.sqrt Real.pi * dualDecayConst σ β * σ * Real.exp (r ^ 2 / (4 * σ ^ 2)) *
    (1 + 2 * Real.sqrt (2 * Real.pi) * σ / β) ^ 2 * (1 + 2 / (dualDecayRate σ β * β))

/-- Discretization constant `D_4` (Eq. (5.10)). -/
def discConstD4 (σ β r : ℝ) : ℝ :=
  2 * Real.sqrt 2 * dualDecayConst σ β * Real.exp (r ^ 2 / (4 * σ ^ 2)) *
    (1 + 2 / (dualDecayRate σ β * β))

theorem discConstD1_pos {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (r : ℝ) :
    0 < discConstD1 σ β r := by
  have hK := dualDecayConst_pos hσ hβ
  have hν := dualDecayRate_pos hσ hβ
  unfold discConstD1; positivity

theorem discConstD2_pos {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (r : ℝ) :
    0 < discConstD2 σ β r := by
  have hK := dualDecayConst_pos hσ hβ
  have hν := dualDecayRate_pos hσ hβ
  unfold discConstD2; positivity

theorem discConstD3_pos {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (r : ℝ) :
    0 < discConstD3 σ β r := by
  have hK := dualDecayConst_pos hσ hβ
  have hν := dualDecayRate_pos hσ hβ
  unfold discConstD3; positivity

theorem discConstD4_pos {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (r : ℝ) :
    0 < discConstD4 σ β r := by
  have hK := dualDecayConst_pos hσ hβ
  have hν := dualDecayRate_pos hσ hβ
  unfold discConstD4; positivity

/-- Pointwise bound on `localDiscError` across `p_j ∈ [-s, s]` and `ξ ∈ [-r, r]` in terms of
`D_1, D_2, D_3, D_4` (Eq. (5.9)--Eq. (5.10)). -/
theorem localDiscError_le_sum_discConst {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β s r h : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hs : 0 < s) (hr : 0 < r) (hh : 0 < h)
    {c : ℤ → ℂ} (hc : Memℓp c ⊤) (η : ℤ → ℤ → ℝ) (N H q : ℕ)
    (hH : ⌈|A 0 0| * β * (N : ℝ) / (2 * h)⌉ + (q : ℤ) ≤ (H : ℤ))
    {J : ℕ} {p : Fin J → ℝ} (j : Fin J) (hpj : p j ∈ Set.Icc (-s) s)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-r) r) :
    let f := shiftInvariantSeries (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) β c
    let Y := noisyStlctSamples A σ β h f η
    let m : ℤ := (N : ℤ) - ⌈(2 / β) * (s + r / 2)⌉
    localDiscError A σ β h N H f Y p j ξ ≤
      discConstD1 σ β r * seqSupNorm c ^ 2 *
          Real.exp (-(dualDecayRate σ β * β / 2) * (m : ℝ)) +
        discConstD2 σ β r * seqSupNorm c ^ 2 * (1 / (Real.exp (A 0 1 / (σ * h)) - 1)) +
        discConstD3 σ β r * seqSupNorm c ^ 2 *
          Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2) +
        discConstD4 σ β r * h * sampleMatrixInfNorm N H η := by
  intro f Y m
  have hpt := local_discrete_error_of_int_offset hb hσ hβ hs hr hh hc η N H q hH hpj hξ
  have hK := dualDecayConst_pos hσ hβ
  have hν := dualDecayRate_pos hσ hβ
  have hξ_abs : |ξ| ≤ r := abs_le.mpr hξ
  have hξ_sq : ξ ^ 2 ≤ r ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg ξ) hξ_abs 2
  have hexp_r2 : Real.exp (ξ ^ 2 / (4 * σ ^ 2)) ≤ Real.exp (r ^ 2 / (4 * σ ^ 2)) :=
    Real.exp_le_exp.mpr (by gcongr)
  have hexp_r1 : Real.exp (1 + |ξ| / σ) ≤ Real.exp (1 + r / σ) :=
    Real.exp_le_exp.mpr (by gcongr)
  have hden_pos : 0 < Real.exp (A 0 1 / (σ * h)) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hη_nn := sampleMatrixInfNorm_nonneg N H η
  rw [localDiscError_def]
  refine hpt.trans ?_
  have hmono1 :
      dualDecayConst σ β * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) *
        ((4 * Real.sqrt Real.pi * σ / (dualDecayRate σ β * β)) * seqSupNorm c ^ 2 *
            (1 + 2 * Real.sqrt (2 * Real.pi) * σ / β) ^ 2 *
            Real.exp (-(dualDecayRate σ β * β / 2) * (m : ℝ)) +
          2 * Real.sqrt 2 * h * (1 + 2 / (dualDecayRate σ β * β)) * sampleMatrixInfNorm N H η +
          2 * Real.sqrt Real.pi * σ * seqSupNorm c ^ 2 *
            (1 + 2 * Real.sqrt (2 * Real.pi) * σ / β) ^ 2 *
            (1 + 2 / (dualDecayRate σ β * β)) *
            (2 * Real.exp (1 + |ξ| / σ) / (Real.exp (A 0 1 / (σ * h)) - 1) +
              Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2))) ≤
      dualDecayConst σ β * Real.exp (r ^ 2 / (4 * σ ^ 2)) *
        ((4 * Real.sqrt Real.pi * σ / (dualDecayRate σ β * β)) * seqSupNorm c ^ 2 *
            (1 + 2 * Real.sqrt (2 * Real.pi) * σ / β) ^ 2 *
            Real.exp (-(dualDecayRate σ β * β / 2) * (m : ℝ)) +
          2 * Real.sqrt 2 * h * (1 + 2 / (dualDecayRate σ β * β)) * sampleMatrixInfNorm N H η +
          2 * Real.sqrt Real.pi * σ * seqSupNorm c ^ 2 *
            (1 + 2 * Real.sqrt (2 * Real.pi) * σ / β) ^ 2 *
            (1 + 2 / (dualDecayRate σ β * β)) *
            (2 * Real.exp (1 + r / σ) / (Real.exp (A 0 1 / (σ * h)) - 1) +
              Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2))) := by
    gcongr
  refine hmono1.trans_eq ?_
  unfold discConstD1 discConstD2 discConstD3 discConstD4
  ring

/-- **Uniform Local Discretization Error Bound (Eq. (5.9))**:
uniform `L^∞([0, p_{j+1} - p_j])` control of `E_j` across all anchor intervals `0 ≤ j < J - 1`. -/
theorem localDiscError_uniform_le {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β s r h : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hs : 0 < s) (hr : 0 < r) (hh : 0 < h)
    {c : ℤ → ℂ} (hc : Memℓp c ⊤) (η : ℤ → ℤ → ℝ) (m q : ℕ)
    {J : ℕ} {p : Fin J → ℝ} (hp_in : ∀ j : Fin J, p j ∈ Set.Icc (-s) s)
    (hp_gap : ∀ k : Fin (J - 1),
      0 ≤ p ⟨k.1 + 1, by omega⟩ - p ⟨k.1, by omega⟩ ∧
        p ⟨k.1 + 1, by omega⟩ - p ⟨k.1, by omega⟩ ≤ r)
    (k : Fin (J - 1)) :
    let N : ℕ := (⌈(2 / β) * (s + r / 2)⌉).toNat + m
    let H : ℕ := (⌈|A 0 0| * β * (N : ℝ) / (2 * h)⌉).toNat + q
    let f := shiftInvariantSeries (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) β c
    let Y := noisyStlctSamples A σ β h f η
    linftyNormOn (Set.Icc 0 (p ⟨k.1 + 1, by omega⟩ - p ⟨k.1, by omega⟩))
        (fun ξ ↦ (localDiscError A σ β h N H f Y p ⟨k.1, by omega⟩ ξ : ℂ)) ≤
      discConstD1 σ β r * seqSupNorm c ^ 2 *
          Real.exp (-(dualDecayRate σ β * β / 2) * (m : ℝ)) +
        discConstD2 σ β r * seqSupNorm c ^ 2 * (1 / (Real.exp (A 0 1 / (σ * h)) - 1)) +
        discConstD3 σ β r * seqSupNorm c ^ 2 *
          Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2) +
        discConstD4 σ β r * h * sampleMatrixInfNorm N H η := by
  intro N H f Y
  have hceil_N : 0 ≤ ⌈(2 / β) * (s + r / 2)⌉ := Int.ceil_nonneg (by positivity)
  have hceil_H : 0 ≤ ⌈|A 0 0| * β * (N : ℝ) / (2 * h)⌉ := Int.ceil_nonneg (by positivity)
  have hH_le : ⌈|A 0 0| * β * (N : ℝ) / (2 * h)⌉ + (q : ℤ) ≤ (H : ℤ) := by
    dsimp only [H]; push_cast; rw [Int.toNat_of_nonneg hceil_H]
  have hm_eq : (((N : ℤ) - ⌈(2 / β) * (s + r / 2)⌉ : ℤ) : ℝ) = (m : ℝ) := by
    have h1 : (N : ℤ) - ⌈(2 / β) * (s + r / 2)⌉ = (m : ℤ) := by dsimp only [N]; omega
    exact_mod_cast h1
  let B_rhs : ℝ :=
    discConstD1 σ β r * seqSupNorm c ^ 2 *
        Real.exp (-(dualDecayRate σ β * β / 2) * (m : ℝ)) +
      discConstD2 σ β r * seqSupNorm c ^ 2 * (1 / (Real.exp (A 0 1 / (σ * h)) - 1)) +
      discConstD3 σ β r * seqSupNorm c ^ 2 *
        Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2) +
      discConstD4 σ β r * h * sampleMatrixInfNorm N H η
  have hB_nn : 0 ≤ B_rhs := by
    have hD1 := discConstD1_pos hσ hβ r
    have hD2 := discConstD2_pos hσ hβ r
    have hD3 := discConstD3_pos hσ hβ r
    have hD4 := discConstD4_pos hσ hβ r
    have hden : 0 < Real.exp (A 0 1 / (σ * h)) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    have hη := sampleMatrixInfNorm_nonneg N H η
    dsimp only [B_rhs]; positivity
  refine linftyNormOn_le_of_forall_le measurableSet_Icc hB_nn fun ξ hξ ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (localDiscError_nonneg A σ β h N H f Y p _ ξ)]
  have hξ_r : ξ ∈ Set.Icc (-r) r :=
    ⟨by linarith [hξ.1, hr], hξ.2.trans (hp_gap k).2⟩
  have hpt := localDiscError_le_sum_discConst hb hσ hβ hs hr hh hc η N H q hH_le
    ⟨k.1, by omega⟩ (hp_in ⟨k.1, by omega⟩) hξ_r
  simpa only [hm_eq] using hpt


end Papers.arxiv_2605_07842
