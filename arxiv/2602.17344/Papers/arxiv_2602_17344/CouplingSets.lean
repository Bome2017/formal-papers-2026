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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Coupling Sets and Density of Non-Degenerate Fourier Vectors

Structural properties of the coupling sets `F_y` and level coupling sets `C_{y,λ}` for the
homogeneous Fourier diffraction system in dimension `d ≥ 2`, together with the openness and
density of `(𝒴₂ ∩ ℬ^d_{2k₀}) \ ℝν` in `𝒴₂`.

## Main declarations

* `couplingSet_eq_image`, `mem_couplingSet_symm`, `mem_couplingSet_iff_nonempty_levelCoupling`:
  explicit parameterization, symmetry, and level-set characterization of `F_y`.
* `isHomSolution_snd_iff_forall_levelCoupling`, `isHomSolution_iff_forall_levelCoupling`:
  reformulation of the homogeneous system on `Σ₂` in terms of `F_y` and `C_{y,λ}`.
* `isOpen_regionYTwo_inter_ball_sdiff_zero`, `isOpen_regionYTwo_inter_ball_sdiff_span`,
  `dense_regionYTwo_inter_ball_sdiff_span`: openness of `(𝒴₂ ∩ ℬ^d_{2k₀}) \ {0}` and
  `(𝒴₂ ∩ ℬ^d_{2k₀}) \ ℝν` in `ℝ^d` and density of the latter in `𝒴₂`.

## Source correspondence

`coupling.tex`, `uniqueness.tex`:
* `\label{lem:Fy}` (`coupling.tex:19-32`):
  `couplingSet_eq_image`, `mem_couplingSet_symm`, `mem_couplingSet_iff_nonempty_levelCoupling`.
* `\label{eq:homFy}` (`coupling.tex:50-53`):
  `isHomSolution_snd_iff_forall_levelCoupling`, `isHomSolution_iff_forall_levelCoupling`.
* Unnamed openness and density lemma (`uniqueness.tex:61-70`):
  `isOpen_regionYTwo_inter_ball_sdiff_zero`, `isOpen_regionYTwo_inter_ball_sdiff_span`,
  `dense_regionYTwo_inter_ball_sdiff_span` (the two openness theorems hold in every dimension `d`).

-/

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace Topology Pointwise

namespace Papers.arxiv_2602_17344

/-! ### Coupling sets and equivalent homogeneous system -/

/-- Explicit parameterization of the coupling set `F_y` as the image of `Σ₂ ∩ (S_{e_d} - y)`
under `σ ↦ y + 2⟪σ, ν⟫ν`. -/
theorem couplingSet_eq_image {d : ℕ} (k₀ : ℝ) (ω ν y : Euc d) :
    couplingSet k₀ ω ν y =
      (fun σ ↦ y + (2 * ⟪σ, ν⟫_ℝ) • ν) ''
        (sigmaTwo k₀ ω ν ∩ ((fun s ↦ s - y) '' hemisphere k₀ (stdLastBasis d))) := by
  ext z; simp only [mem_couplingSet, Set.mem_image, Set.mem_inter_iff]
  constructor
  · rintro ⟨η, hη, σ, hσ, rfl, rfl⟩
    exact ⟨σ, ⟨hσ, ⟨η, hη, by abel⟩⟩, by rw [householderReflect_def]; abel⟩
  · rintro ⟨σ, ⟨hσ, ⟨η, hη, hsub⟩⟩, rfl⟩
    have hy : y = η - σ := by rw [← hsub]; abel
    exact ⟨η, hη, σ, hσ, hy, by rw [hy, householderReflect_def]; abel⟩

/-- Symmetry of the coupling relation when `‖ν‖ = 1`: `z ∈ F_y` if and only if `y ∈ F_z`. -/
theorem mem_couplingSet_symm {d : ℕ} {k₀ : ℝ} {ω ν y z : Euc d} (hν : ‖ν‖ = 1) :
    z ∈ couplingSet k₀ ω ν y ↔ y ∈ couplingSet k₀ ω ν z := by
  constructor <;> rintro ⟨η, hη, σ, hσ, hy, hz⟩ <;>
    exact ⟨η, hη, householderReflect ν σ, (householderReflect_mem_sigmaTwo_iff hν).2 hσ, hz,
      by rw [hy, householderReflect_householderReflect hν]⟩

/-- Characterization of membership in `F_y` via non-emptiness of level coupling sets `C_{y,t}`. -/
theorem mem_couplingSet_iff_nonempty_levelCoupling {d : ℕ} {k₀ : ℝ} {ω ν y z : Euc d} :
    z ∈ couplingSet k₀ ω ν y ↔
      ∃ t : ℝ, z = y + (2 * t) • ν ∧ (levelCoupling k₀ ω ν y t).Nonempty := by
  rw [couplingSet_eq_image]
  constructor
  · rintro ⟨σ, ⟨hσ, ⟨η, hη, hsub⟩⟩, rfl⟩
    exact ⟨⟪σ, ν⟫_ℝ, rfl, σ, mem_levelCoupling.2 ⟨hσ, (eq_add_of_sub_eq hsub) ▸ hη, rfl⟩⟩
  · rintro ⟨t, rfl, σ, hσ⟩
    rw [mem_levelCoupling] at hσ
    exact ⟨σ, ⟨hσ.1, ⟨σ + y, hσ.2.1, by dsimp only; abel⟩⟩, by dsimp only; rw [hσ.2.2]⟩

/-- Equivalence between the second equation of the homogeneous system on `S_{e_d} × Σ₂` and the
level-coupling formulation over `y ∈ ℝ^d`, `z ∈ F_y`, and `σ ∈ C_{y, (1/2)⟪z - y, ν⟫}` when
`‖ν‖ = 1`. -/
theorem isHomSolution_snd_iff_forall_levelCoupling {d : ℕ} {k₀ : ℝ} {ω ν : Euc d}
    (hν : ‖ν‖ = 1) (b g : Euc d → ℂ) :
    (∀ η ∈ hemisphere k₀ (stdLastBasis d), ∀ σ ∈ sigmaTwo k₀ ω ν,
      b σ * g (η - σ) + g (η - householderReflect ν σ) = 0) ↔
      ∀ y : Euc d, ∀ z ∈ couplingSet k₀ ω ν y,
        ∀ σ ∈ levelCoupling k₀ ω ν y ((1 / 2 : ℝ) * ⟪z - y, ν⟫_ℝ), b σ * g y + g z = 0 := by
  constructor
  · intro h y z hz σ hσ
    obtain ⟨σ', _, hz_eq⟩ := (couplingSet_eq_image k₀ ω ν y).subset hz
    dsimp only at hz_eq
    have hhalf : (1 / 2 : ℝ) * ⟪z - y, ν⟫_ℝ = ⟪σ', ν⟫_ℝ := by
      rw [← hz_eq]; simp [real_inner_smul_left, hν]
    rw [mem_levelCoupling] at hσ
    have hsub1 : (σ + y) - σ = y := by abel
    have hsub2 : (σ + y) - householderReflect ν σ = z := by
      rw [householderReflect_def, ← hz_eq, hσ.2.2.trans hhalf]; abel
    simpa [hsub1, hsub2] using h (σ + y) hσ.2.1 σ hσ.1
  · intro h η hη σ hσ
    let y := η - σ; let z := η - householderReflect ν σ
    have hdiff : z - y = (2 * ⟪σ, ν⟫_ℝ) • ν := by
      dsimp only [y, z]; rw [householderReflect_def]; abel
    have hhalf : (1 / 2 : ℝ) * ⟪z - y, ν⟫_ℝ = ⟪σ, ν⟫_ℝ := by
      rw [hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; ring
    exact h y z (mem_couplingSet.2 ⟨η, hη, σ, hσ, rfl, rfl⟩) σ
      (mem_levelCoupling.2 ⟨hσ, (by dsimp only [y]; abel : σ + y = η) ▸ hη, hhalf.symm⟩)

/-- Full reformulation of `IsHomSolution` in terms of vanishing on `𝒴₁` and level-coupling
equations on `F_y` when `‖ν‖ = 1`. -/
theorem isHomSolution_iff_forall_levelCoupling {d : ℕ} {k₀ : ℝ} {ω ν : Euc d}
    (hν : ‖ν‖ = 1) (b g : Euc d → ℂ) :
    IsHomSolution k₀ ω ν b g ↔
      (∀ y ∈ regionYOne k₀ ω ν, g y = 0) ∧
        ∀ y : Euc d, ∀ z ∈ couplingSet k₀ ω ν y,
          ∀ σ ∈ levelCoupling k₀ ω ν y ((1 / 2 : ℝ) * ⟪z - y, ν⟫_ℝ), b σ * g y + g z = 0 := by
  rw [isHomSolution_def, isHomSolution_snd_iff_forall_levelCoupling hν]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h y hy; obtain ⟨η, hη, σ, hσ, rfl⟩ := mem_regionYOne.1 hy; exact h η hη σ hσ
  · intro h η hη σ hσ; exact h (η - σ) (mem_regionYOne.2 ⟨η, hη, σ, hσ, rfl⟩)

/-! ### Geometric and linear-algebraic helpers -/

private lemma norm_unit_smul {d : ℕ} {v : Euc d} (hv : v ≠ 0) : ‖(1 / ‖v‖) • v‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 (norm_nonneg v)),
    one_div_mul_cancel (norm_ne_zero_iff.2 hv)]

private lemma norm_smul_unit_smul {d : ℕ} {v : Euc d} (hv : v ≠ 0) :
    ‖v‖ • ((1 / ‖v‖) • v) = v := by
  rw [smul_smul, mul_one_div, div_self (norm_ne_zero_iff.2 hv), one_smul]

private lemma inner_proj_sub_self {d : ℕ} {w e : Euc d} (he : ‖e‖ = 1) :
    ⟪w - ⟪w, e⟫_ℝ • e, e⟫_ℝ = 0 := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring

private lemma norm_add_sq_ortho {d : ℕ} {x y : Euc d} (hxy : ⟪x, y⟫_ℝ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by rw [norm_add_sq_real, hxy]; ring

private lemma mid_inner_eq_zero_and_norm_sq {d : ℕ} {k₀ : ℝ} {y σ : Euc d}
    (hσ : ‖σ‖ = k₀) (hη : ‖σ + y‖ = k₀) :
    ⟪σ + (1 / 2 : ℝ) • y, y⟫_ℝ = 0 ∧ ‖σ + (1 / 2 : ℝ) • y‖ ^ 2 = k₀ ^ 2 - ‖y‖ ^ 2 / 4 := by
  have hsum_sq := norm_add_sq_real σ y
  rw [hσ, hη] at hsum_sq
  have hinner : ⟪σ, y⟫_ℝ = -(‖y‖ ^ 2 / 2) := by linarith
  refine ⟨by rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hinner]; ring,
    by rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num),
      hσ, hinner]; ring⟩

private lemma norm_eq_of_ortho_mid {d : ℕ} {k₀ : ℝ} (hk₀ : 0 ≤ k₀) {w y : Euc d}
    (hw_ortho : ⟪w, y⟫_ℝ = 0) (hw_sq : ‖w‖ ^ 2 = k₀ ^ 2 - ‖y‖ ^ 2 / 4) :
    ‖-(1 / 2 : ℝ) • y + w‖ = k₀ ∧ ‖-(1 / 2 : ℝ) • y + w + y‖ = k₀ := by
  have hwy : ⟪y, w⟫_ℝ = 0 := by rw [real_inner_comm]; exact hw_ortho
  have h1 : ‖-(1 / 2 : ℝ) • y + w‖ ^ 2 = k₀ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_left, hwy, mul_pow,
      show |-(1 / 2 : ℝ)| ^ 2 = (1 / 4 : ℝ) by norm_num, hw_sq]; ring
  have h2 : ‖-(1 / 2 : ℝ) • y + w + y‖ ^ 2 = k₀ ^ 2 := by
    rw [show -(1 / 2 : ℝ) • y + w + y = (1 / 2 : ℝ) • y + w by module, norm_add_sq_real,
      norm_smul, Real.norm_of_nonneg (by norm_num), real_inner_smul_left, hwy, mul_pow, hw_sq]; ring
  exact ⟨(sq_eq_sq₀ (norm_nonneg _) hk₀).1 h1, (sq_eq_sq₀ (norm_nonneg _) hk₀).1 h2⟩

private lemma mem_sigmaTwo_and_add_mem_hemisphere_iff {d : ℕ} {k₀ : ℝ} {ω ν y σ : Euc d}
    (hν : ‖ν‖ = 1) :
    σ ∈ sigmaTwo k₀ ω ν ∧ σ + y ∈ hemisphere k₀ (stdLastBasis d) ↔
      ‖σ‖ = k₀ ∧ ‖σ + y‖ = k₀ ∧ 0 < ⟪σ, ω⟫_ℝ ∧ 0 < ⟪σ, householderReflect ν ω⟫_ℝ ∧
        0 < ⟪σ + y, stdLastBasis d⟫_ℝ := by
  rw [sigmaTwo_eq_inter_openHalfSpace hν, mem_hemisphere]
  simp only [Set.mem_inter_iff, Metric.mem_sphere, dist_zero_right, mem_openHalfSpace]; tauto

private lemma exists_unit_ortho_singleton {d : ℕ} (hd : 2 ≤ d) (a : Euc d) :
    ∃ u : Euc d, ‖u‖ = 1 ∧ ⟪u, a⟫_ℝ = 0 := by
  by_cases ha : a = 0
  · refine ⟨stdLastBasis d, norm_stdLastBasis (by omega), by simp [ha]⟩
  · have hlt : Module.finrank ℝ (ℝ ∙ a) < Module.finrank ℝ (Euc d) := by
      calc Module.finrank ℝ (ℝ ∙ a) ≤ ({a} : Set (Euc d)).toFinset.card :=
            finrank_span_le_card ({a} : Set (Euc d))
        _ = 1 := by simp
        _ < d := by omega
        _ = Module.finrank ℝ (Euc d) := finrank_euclideanSpace_fin.symm
    obtain ⟨w, hw⟩ : ∃ w : Euc d, w ∉ (ℝ ∙ a : Submodule ℝ (Euc d)) := by
      by_contra h; push Not at h
      have htop : (ℝ ∙ a : Submodule ℝ (Euc d)) = ⊤ := eq_top_iff.2 fun x _ ↦ h x
      rw [htop, finrank_top] at hlt; exact lt_irrefl _ hlt
    let r := w - (⟪w, a⟫_ℝ / ‖a‖ ^ 2) • a
    have hr_ne : r ≠ 0 := fun hr0 ↦ hw (by
      rw [sub_eq_zero.1 hr0]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton a)))
    have hr_ortho : ⟪r, a⟫_ℝ = 0 := by
      dsimp only [r]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 ha)), sub_self]
    exact ⟨(1 / ‖r‖) • r, norm_unit_smul hr_ne, by rw [real_inner_smul_left, hr_ortho, mul_zero]⟩

/-! ### Openness and density of `(𝒴₂ ∩ ℬ^d_{2k₀}) \ ℝν` -/

private noncomputable def openWitnessUnit {d : ℕ} (u₀ y' : Euc d) : Euc d :=
  let e₀ := (1 / ‖y'‖) • y'
  let uPerp := u₀ - ⟪u₀, e₀⟫_ℝ • e₀
  (1 / ‖uPerp‖) • uPerp

private noncomputable def openWitnessSigma {d : ℕ} (k₀ : ℝ) (u₀ y' : Euc d) : Euc d :=
  -(1 / 2 : ℝ) • y' + Real.sqrt (k₀ ^ 2 - ‖y'‖ ^ 2 / 4) • openWitnessUnit u₀ y'

private lemma continuousAt_openWitnessSigma {d : ℕ} (k₀ : ℝ) {u₀ y : Euc d} (hy : y ≠ 0)
    (hu_ne : u₀ - ⟪u₀, (1 / ‖y‖) • y⟫_ℝ • ((1 / ‖y‖) • y) ≠ 0) :
    ContinuousAt (openWitnessSigma k₀ u₀) y := by
  have he₀ : ContinuousAt (fun y' : Euc d ↦ (1 / ‖y'‖) • y') y :=
    (continuousAt_const.div continuous_norm.continuousAt
      (norm_ne_zero_iff.2 hy)).smul continuousAt_id
  have huPerp : ContinuousAt (fun y' : Euc d ↦
      u₀ - ⟪u₀, (1 / ‖y'‖) • y'⟫_ℝ • ((1 / ‖y'‖) • y')) y :=
    continuousAt_const.sub ((continuousAt_const.inner (𝕜 := ℝ) he₀).smul he₀)
  have hu : ContinuousAt (openWitnessUnit u₀) y :=
    (continuousAt_const.div huPerp.norm (norm_ne_zero_iff.2 hu_ne)).smul huPerp
  exact ((continuousAt_const : ContinuousAt (fun _ : Euc d ↦ -(1 / 2 : ℝ)) y).smul
    continuousAt_id).add
    (((continuousAt_const.sub ((continuous_norm.continuousAt.pow 2).div_const 4)).sqrt).smul hu)

private lemma norm_openWitnessSigma {d : ℕ} {k₀ : ℝ} (hk₀ : 0 ≤ k₀) {u₀ y' : Euc d}
    (hy' : y' ≠ 0) (hy'_ball : ‖y'‖ < 2 * k₀)
    (huPerp_ne : u₀ - ⟪u₀, (1 / ‖y'‖) • y'⟫_ℝ • ((1 / ‖y'‖) • y') ≠ 0) :
    ‖openWitnessSigma k₀ u₀ y'‖ = k₀ ∧ ‖openWitnessSigma k₀ u₀ y' + y'‖ = k₀ := by
  have hu₁_norm : ‖openWitnessUnit u₀ y'‖ = 1 := norm_unit_smul huPerp_ne
  have hu₁_ortho_y' : ⟪openWitnessUnit u₀ y', y'⟫_ℝ = 0 := by
    conv_lhs => rhs; rw [← norm_smul_unit_smul hy']
    rw [openWitnessUnit, real_inner_smul_right, real_inner_smul_left,
      inner_proj_sub_self (norm_unit_smul hy'), mul_zero, mul_zero]
  have hrSq_pos : 0 ≤ k₀ ^ 2 - ‖y'‖ ^ 2 / 4 := by
    have hsq : ‖y'‖ ^ 2 < (2 * k₀) ^ 2 := (sq_lt_sq₀ (norm_nonneg y') (by positivity)).2 hy'_ball
    linarith
  have hw_sq : ‖Real.sqrt (k₀ ^ 2 - ‖y'‖ ^ 2 / 4) • openWitnessUnit u₀ y'‖ ^ 2 =
      k₀ ^ 2 - ‖y'‖ ^ 2 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hu₁_norm, mul_one,
      Real.sq_sqrt hrSq_pos]
  exact norm_eq_of_ortho_mid hk₀ (by rw [real_inner_smul_left, hu₁_ortho_y', mul_zero]) hw_sq

private lemma exists_ball_regionYTwo_sdiff_zero {d : ℕ} {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν y σ u₀ : Euc d} (hν : ‖ν‖ = 1) (hy_ne : y ≠ 0) (hy_ball : ‖y‖ < 2 * k₀)
    (hu₀_norm : ‖u₀‖ = 1) (hu₀_e₀ : ⟪u₀, (1 / ‖y‖) • y⟫_ℝ = 0)
    (hσ'_at : openWitnessSigma k₀ u₀ y = σ)
    (hσω : 0 < ⟪σ, ω⟫_ℝ) (hσHω : 0 < ⟪σ, householderReflect ν ω⟫_ℝ)
    (hηe : 0 < ⟪σ + y, stdLastBasis d⟫_ℝ) :
    ∃ r > 0, ∀ y' ∈ Metric.ball y r,
      y' ∈ (regionYTwo k₀ ω ν ∩ Metric.ball 0 (2 * k₀)) \ {0} := by
  have huPerp_at : u₀ - ⟪u₀, (1 / ‖y‖) • y⟫_ℝ • ((1 / ‖y‖) • y) = u₀ := by
    rw [hu₀_e₀, zero_smul, sub_zero]
  have huPerp_ne_at : u₀ - ⟪u₀, (1 / ‖y‖) • y⟫_ℝ • ((1 / ‖y‖) • y) ≠ 0 := by
    rw [huPerp_at]; exact norm_ne_zero_iff.1 (by simp [hu₀_norm])
  have hcont_uPerp : ContinuousAt (fun y' : Euc d ↦
      u₀ - ⟪u₀, (1 / ‖y'‖) • y'⟫_ℝ • ((1 / ‖y'‖) • y')) y := by
    have he₀ : ContinuousAt (fun y' : Euc d ↦ (1 / ‖y'‖) • y') y :=
      (continuousAt_const.div continuous_norm.continuousAt
        (norm_ne_zero_iff.2 hy_ne)).smul continuousAt_id
    exact continuousAt_const.sub ((continuousAt_const.inner (𝕜 := ℝ) he₀).smul he₀)
  obtain ⟨δ₁, hδ₁, hball₁⟩ :=
    Metric.continuousAt_iff.1 hcont_uPerp (1 / 2 : ℝ) (by norm_num)
  let ε : ℝ := min (⟪σ, ω⟫_ℝ / (‖ω‖ + 1))
    (min (⟪σ, householderReflect ν ω⟫_ℝ / (‖householderReflect ν ω‖ + 1))
      (⟪σ + y, stdLastBasis d⟫_ℝ / (2 * (‖stdLastBasis d‖ + 1))))
  have hε_pos : 0 < ε := lt_min (div_pos hσω (by positivity))
    (lt_min (div_pos hσHω (by positivity)) (div_pos hηe (by positivity)))
  obtain ⟨δ₂, hδ₂, hball₂⟩ :=
    Metric.continuousAt_iff.1 (continuousAt_openWitnessSigma k₀ hy_ne huPerp_ne_at) ε hε_pos
  let r : ℝ := min (‖y‖ / 2) (min (2 * k₀ - ‖y‖) (min δ₁ (min δ₂ ε)))
  have hr_pos : 0 < r := lt_min (half_pos (norm_pos_iff.2 hy_ne))
    (lt_min (sub_pos.2 hy_ball) (lt_min hδ₁ (lt_min hδ₂ hε_pos)))
  refine ⟨r, hr_pos, fun y' hy' ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy'
  have hy'_ne : y' ≠ 0 := fun h0 ↦ by
    rw [h0, zero_sub, norm_neg] at hy'
    linarith [lt_of_lt_of_le hy' (min_le_left _ _), norm_pos_iff.2 hy_ne]
  have hy'_ball : ‖y'‖ < 2 * k₀ := by
    have : ‖y'‖ - ‖y‖ ≤ ‖y' - y‖ := norm_sub_norm_le y' y
    linarith [lt_of_lt_of_le hy' (le_trans (min_le_right _ _) (min_le_left _ _))]
  have huPerp_ne : u₀ - ⟪u₀, (1 / ‖y'‖) • y'⟫_ℝ • ((1 / ‖y'‖) • y') ≠ 0 := fun h0 ↦ by
    have hdist : dist (u₀ - ⟪u₀, (1 / ‖y'‖) • y'⟫_ℝ • ((1 / ‖y'‖) • y'))
        (u₀ - ⟪u₀, (1 / ‖y‖) • y⟫_ℝ • ((1 / ‖y‖) • y)) < 1 / 2 :=
      hball₁ (lt_of_lt_of_le hy'
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    rw [h0, huPerp_at, dist_zero_left, hu₀_norm] at hdist
    norm_num at hdist
  have hσ'_dist : ‖openWitnessSigma k₀ u₀ y' - σ‖ < ε := by
    rw [← hσ'_at, ← dist_eq_norm]
    exact hball₂ (lt_of_lt_of_le hy'
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)))))
  have hinner_pos {v : Euc d} {x diff : Euc d} (hd_lt : ‖diff‖ < ⟪x, v⟫_ℝ / (‖v‖ + 1)) :
      0 < ⟪x + diff, v⟫_ℝ := by
    have hcs := (abs_le.1 (abs_real_inner_le_norm diff v)).1
    have h1 : ‖diff‖ * ‖v‖ ≤ ‖diff‖ * (‖v‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    have h2 : ‖diff‖ * (‖v‖ + 1) < ⟪x, v⟫_ℝ :=
      (lt_div_iff₀ (by positivity : 0 < ‖v‖ + 1)).1 hd_lt
    rw [inner_add_left]; linarith
  have hy'_ω : 0 < ⟪openWitnessSigma k₀ u₀ y', ω⟫_ℝ :=
    (add_sub_cancel σ (openWitnessSigma k₀ u₀ y')) ▸
      hinner_pos (lt_of_lt_of_le hσ'_dist (min_le_left _ _))
  have hy'_Hω : 0 < ⟪openWitnessSigma k₀ u₀ y', householderReflect ν ω⟫_ℝ :=
    (add_sub_cancel σ (openWitnessSigma k₀ u₀ y')) ▸
      hinner_pos (lt_of_lt_of_le hσ'_dist (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hy'_ed : 0 < ⟪openWitnessSigma k₀ u₀ y' + y', stdLastBasis d⟫_ℝ := by
    let diff := (openWitnessSigma k₀ u₀ y' - σ) + (y' - y)
    have hsum_eq : (σ + y) + diff = openWitnessSigma k₀ u₀ y' + y' := by dsimp only [diff]; abel
    have hdiff_lt : ‖diff‖ < 2 * ε := by
      calc ‖diff‖ ≤ ‖openWitnessSigma k₀ u₀ y' - σ‖ + ‖y' - y‖ := norm_add_le _ _
        _ < ε + ε := add_lt_add hσ'_dist (lt_of_lt_of_le hy'
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
            (le_trans (min_le_right _ _) (min_le_right _ _)))))
        _ = 2 * ε := by ring
    have hε_le : 2 * ε ≤ ⟪σ + y, stdLastBasis d⟫_ℝ / (‖stdLastBasis d‖ + 1) := by
      have h1 : ε ≤ ⟪σ + y, stdLastBasis d⟫_ℝ / (2 * (‖stdLastBasis d‖ + 1)) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hne : ‖stdLastBasis d‖ + 1 ≠ 0 := by positivity
      calc 2 * ε ≤ 2 * (⟪σ + y, stdLastBasis d⟫_ℝ / (2 * (‖stdLastBasis d‖ + 1))) := by linarith
        _ = ⟪σ + y, stdLastBasis d⟫_ℝ / (‖stdLastBasis d‖ + 1) := by field_simp [hne]
    rw [← hsum_eq]
    exact hinner_pos (lt_of_lt_of_le hdiff_lt hε_le)
  obtain ⟨hσ'_norm, hη'_norm⟩ := norm_openWitnessSigma hk₀.le hy'_ne hy'_ball huPerp_ne
  have hmem := (mem_sigmaTwo_and_add_mem_hemisphere_iff hν).2
    ⟨hσ'_norm, hη'_norm, hy'_ω, hy'_Hω, hy'_ed⟩
  exact ⟨⟨mem_regionYTwo.2 ⟨openWitnessSigma k₀ u₀ y' + y', hmem.2,
    openWitnessSigma k₀ u₀ y', hmem.1, (add_sub_cancel_left _ _).symm⟩,
    by rw [Metric.mem_ball, dist_zero_right]; exact hy'_ball⟩,
    by rw [Set.mem_singleton_iff]; exact hy'_ne⟩

/-- The set `(𝒴₂ ∩ ℬ^d_{2k₀}) \ {0}` is open in `ℝ^d`. -/
theorem isOpen_regionYTwo_inter_ball_sdiff_zero {d : ℕ} {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν : Euc d} (hν : ‖ν‖ = 1) :
    IsOpen ((regionYTwo k₀ ω ν ∩ Metric.ball 0 (2 * k₀)) \ {0}) := by
  rw [Metric.isOpen_iff]
  rintro y ⟨⟨hy_Y2, hy_ball⟩, hy_ne⟩
  rw [Metric.mem_ball, dist_zero_right] at hy_ball
  rw [Set.mem_singleton_iff] at hy_ne
  obtain ⟨η, hη, σ, hσ, hy_eq⟩ := mem_regionYTwo.1 hy_Y2
  have hsum : σ + y = η := by rw [hy_eq]; abel
  have hσ_mem := (mem_sigmaTwo_and_add_mem_hemisphere_iff hν).1 ⟨hσ, by rwa [hsum]⟩
  obtain ⟨hσ_norm, hη_norm, hσω, hσHω, hηe⟩ := hσ_mem
  have hmid := mid_inner_eq_zero_and_norm_sq hσ_norm hη_norm
  set w₀ := σ + (1 / 2 : ℝ) • y
  have hw₀_norm : ‖w₀‖ = Real.sqrt (k₀ ^ 2 - ‖y‖ ^ 2 / 4) := by
    rw [← hmid.2, Real.sqrt_sq (norm_nonneg w₀)]
  have hw₀_ne : w₀ ≠ 0 := by
    intro hw0
    have hsq := (sq_lt_sq₀ (norm_nonneg y) (by positivity)).2 hy_ball
    have hsq0 : ‖w₀‖ ^ 2 = 0 := by simp [hw0]
    linarith [hmid.2, hsq]
  let u₀ : Euc d := (1 / ‖w₀‖) • w₀
  have hu₀_norm : ‖u₀‖ = 1 := norm_unit_smul hw₀_ne
  have hu₀_e₀ : ⟪u₀, (1 / ‖y‖) • y⟫_ℝ = 0 := by
    simp [u₀, real_inner_smul_left, real_inner_smul_right, hmid.1]
  have hu_at : openWitnessUnit u₀ y = u₀ := by
    dsimp only [openWitnessUnit]; rw [hu₀_e₀, zero_smul, sub_zero, hu₀_norm, div_one, one_smul]
  have hσ'_at : openWitnessSigma k₀ u₀ y = σ := by
    dsimp only [openWitnessSigma]; rw [hu_at, ← hw₀_norm]
    dsimp only [u₀]; rw [norm_smul_unit_smul hw₀_ne]; dsimp only [w₀]; module
  exact exists_ball_regionYTwo_sdiff_zero hk₀ hν hy_ne hy_ball hu₀_norm hu₀_e₀
    hσ'_at hσω hσHω hηe

/-- The set `(𝒴₂ ∩ ℬ^d_{2k₀}) \ ℝν` is open in `ℝ^d`. -/
theorem isOpen_regionYTwo_inter_ball_sdiff_span {d : ℕ} {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν : Euc d} (hν : ‖ν‖ = 1) :
    IsOpen ((regionYTwo k₀ ω ν ∩ Metric.ball 0 (2 * k₀)) \ (ℝ ∙ ν : Set (Euc d))) := by
  have h_eq :
      (regionYTwo k₀ ω ν ∩ Metric.ball 0 (2 * k₀)) \ (ℝ ∙ ν : Set (Euc d)) =
        ((regionYTwo k₀ ω ν ∩ Metric.ball 0 (2 * k₀)) \ {0}) \ (ℝ ∙ ν : Set (Euc d)) := by
    ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, hS⟩ ↦ ⟨⟨hx, fun h0 ↦ hS (h0 ▸ Submodule.zero_mem _)⟩, hS⟩,
      fun ⟨⟨hx, _⟩, hS⟩ ↦ ⟨hx, hS⟩⟩
  rw [h_eq]
  exact (isOpen_regionYTwo_inter_ball_sdiff_zero hk₀ hν).sdiff
    (Submodule.isClosed_of_finiteDimensional (ℝ ∙ ν : Submodule ℝ (Euc d)))

private lemma interior_proper_submodule_eq_empty {d : ℕ} (S : Submodule ℝ (Euc d))
    (hS : S ≠ ⊤) : interior (S : Set (Euc d)) = ∅ := by
  ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
  obtain ⟨w, hw⟩ : ∃ w : Euc d, w ∉ S := by
    by_contra h; push Not at h; exact hS (eq_top_iff.2 fun z _ ↦ h z)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  let t : ℝ := r / (2 * (‖w‖ + 1))
  have ht_pos : 0 < t := div_pos hr_pos (by positivity)
  have hball : x + t • w ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have hlt : ‖w‖ < 2 * (‖w‖ + 1) := by linarith [norm_nonneg w]
    calc t * ‖w‖ = r * (‖w‖ / (2 * (‖w‖ + 1))) := by dsimp only [t]; ring
      _ < r * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 hlt) hr_pos
      _ = r := mul_one r
  have htwS : t • w ∈ S := by simpa using S.sub_mem (hr_sub hball) (interior_subset hx)
  exact hw (by simpa [ht_pos.ne'] using S.smul_mem t⁻¹ htwS)

private lemma dense_regionYTwo_sdiff_zero {d : ℕ} (hd : 2 ≤ d) {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν : Euc d} (hν : ‖ν‖ = 1) :
    regionYTwo k₀ ω ν ⊆ closure ((regionYTwo k₀ ω ν ∩ Metric.ball 0 (2 * k₀)) \ {0}) := by
  intro y hy
  by_cases hyA : y ∈ (regionYTwo k₀ ω ν ∩ Metric.ball 0 (2 * k₀)) \ {0}
  · exact subset_closure hyA
  · obtain ⟨η, hη, σ, hσ, rfl⟩ := mem_regionYTwo.1 hy
    have hsum : σ + (η - σ) = η := by abel
    have hσ_mem := (mem_sigmaTwo_and_add_mem_hemisphere_iff hν).1 ⟨hσ, by rwa [hsum]⟩
    obtain ⟨hσ_norm, _, hσω, hσHω, _⟩ := hσ_mem
    obtain ⟨u, hu_norm, hu_ortho⟩ := exists_unit_ortho_singleton hd σ
    have hσu : ⟪σ, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact hu_ortho
    let γ : ℝ → Euc d := fun t ↦ (Real.cos t) • σ + (k₀ * Real.sin t) • u
    have hγ_norm (t : ℝ) : ‖γ t‖ = k₀ := by
      have hortho : ⟪(Real.cos t) • σ, (k₀ * Real.sin t) • u⟫_ℝ = 0 := by
        rw [real_inner_smul_left, real_inner_smul_right, hσu, mul_zero, mul_zero]
      have hsq : ‖γ t‖ ^ 2 = k₀ ^ 2 := by
        rw [norm_add_sq_ortho hortho, norm_smul, norm_smul, hσ_norm, hu_norm, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, mul_pow]
        calc Real.cos t ^ 2 * k₀ ^ 2 + k₀ ^ 2 * Real.sin t ^ 2 =
              k₀ ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
          _ = k₀ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      exact (sq_eq_sq₀ (norm_nonneg _) hk₀.le).1 hsq
    have hγ_inj : Set.InjOn γ (Set.Ioo 0 (Real.pi / 2)) := by
      intro t₁ ht₁ t₂ ht₂ hEq
      have hinner : ⟪γ t₁, u⟫_ℝ = ⟪γ t₂, u⟫_ℝ := by rw [hEq]
      have hu_val (t : ℝ) : ⟪γ t, u⟫_ℝ = k₀ * Real.sin t := by
        simp [γ, inner_add_left, real_inner_smul_left, hσu, hu_norm]
      rw [hu_val t₁, hu_val t₂] at hinner
      exact Real.strictMonoOn_sin.injOn
        ⟨by linarith [ht₁.1, Real.pi_pos], by linarith [ht₁.2]⟩
        ⟨by linarith [ht₂.1, Real.pi_pos], by linarith [ht₂.2]⟩
        (mul_left_cancel₀ hk₀.ne' hinner)
    have hcont_γ : Continuous γ :=
      ((Real.continuous_cos).smul continuous_const).add
        ((continuous_const.mul Real.continuous_sin).smul continuous_const)
    have hγ0 : γ 0 = σ := by simp [γ]
    rw [Metric.mem_closure_iff]
    intro ε hε
    have h_nhds : ∀ᶠ t in 𝓝 (0 : ℝ),
        ‖γ t - σ‖ < ε ∧ 0 < ⟪γ t, ω⟫_ℝ ∧ 0 < ⟪γ t, householderReflect ν ω⟫_ℝ :=
      ((hcont_γ.continuousAt.sub continuousAt_const).norm.eventually
        (isOpen_Iio.mem_nhds (by simpa [hγ0] using hε))).and
        (((hcont_γ.continuousAt.inner continuousAt_const).eventually
          ((isOpen_lt continuous_const continuous_id).mem_nhds (by simpa [hγ0] using hσω))).and
        ((hcont_γ.continuousAt.inner continuousAt_const).eventually
          ((isOpen_lt continuous_const continuous_id).mem_nhds (by simpa [hγ0] using hσHω))))
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.nhds_basis_ball.eventually_iff.1 h_nhds
    let m := min δ (Real.pi / 2)
    have hm_pos : 0 < m := lt_min hδ_pos (by positivity)
    have hm_le_pi : m ≤ Real.pi / 2 := min_le_right δ (Real.pi / 2)
    have hm_le_δ : m ≤ δ := min_le_left δ (Real.pi / 2)
    have ht_mem {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : c * m ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨mul_pos hc0 hm_pos, by nlinarith⟩
    have ht1 := ht_mem (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    have ht2 := ht_mem (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have ht3 := ht_mem (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
    have h12 : γ (1 / 4 * m) ≠ γ (1 / 2 * m) := fun h ↦ by have := hγ_inj ht1 ht2 h; linarith
    have h13 : γ (1 / 4 * m) ≠ γ (3 / 4 * m) := fun h ↦ by have := hγ_inj ht1 ht3 h; linarith
    have h23 : γ (1 / 2 * m) ≠ γ (3 / 4 * m) := fun h ↦ by have := hγ_inj ht2 ht3 h; linarith
    have hball_of {t : ℝ} (ht0 : 0 < t) (htle : t < m) : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]; linarith
    obtain ⟨t, ht_ball, ht_ne1, ht_ne2⟩ :
        ∃ t, t ∈ Metric.ball (0 : ℝ) δ ∧ γ t ≠ η ∧ γ t ≠ -η := by
      by_cases h1a : γ (1 / 4 * m) ≠ η ∧ γ (1 / 4 * m) ≠ -η
      · exact ⟨_, hball_of ht1.1 (by linarith), h1a.1, h1a.2⟩
      · by_cases h2a : γ (1 / 2 * m) ≠ η ∧ γ (1 / 2 * m) ≠ -η
        · exact ⟨_, hball_of ht2.1 (by linarith), h2a.1, h2a.2⟩
        · refine ⟨_, hball_of ht3.1 (by linarith), ?_, ?_⟩ <;> intro h3 <;>
            rw [not_and_or, not_ne_iff, not_ne_iff] at h1a h2a
          · rcases h1a with h1η | h1neg
            · exact h13 (h1η.trans h3.symm)
            · exact h2a.elim (fun h2η ↦ h23 (h2η.trans h3.symm))
                (fun h2neg ↦ h12 (h1neg.trans h2neg.symm))
          · rcases h1a with h1η | h1neg
            · exact h2a.elim (fun h2η ↦ h12 (h1η.trans h2η.symm))
                (fun h2neg ↦ h23 (h2neg.trans h3.symm))
            · exact h13 (h1neg.trans h3.symm)
    obtain ⟨hdist_σ, hω_t, hHω_t⟩ := hδ_sub ht_ball
    have hγ_sigmaTwo : γ t ∈ sigmaTwo k₀ ω ν := by
      rw [sigmaTwo_eq_inter_openHalfSpace hν]
      exact ⟨⟨by rw [Metric.mem_sphere, dist_zero_right]; exact hγ_norm t, hω_t⟩, hHω_t⟩
    have hpar := parallelogram_law_with_norm ℝ η (γ t)
    have hη_plus_ne : η + γ t ≠ 0 := fun h0 ↦ ht_ne2 (eq_neg_of_add_eq_zero_right h0)
    have hnorm_lt : ‖η - γ t‖ < 2 * k₀ := by
      have hpos : 0 < ‖η + γ t‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hη_plus_ne)
      rw [norm_eq_of_mem_hemisphere hη, hγ_norm t] at hpar
      exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).1 (by linarith)
    exact ⟨η - γ t, ⟨⟨mem_regionYTwo.2 ⟨η, hη, γ t, hγ_sigmaTwo, rfl⟩,
      by simpa [Metric.mem_ball, dist_zero_right] using hnorm_lt⟩,
      by simpa [Set.mem_singleton_iff, sub_eq_zero] using Ne.symm ht_ne1⟩,
      by simpa [dist_eq_norm, sub_sub_sub_cancel_left] using hdist_σ⟩

/-- For `d ≥ 2`, `(𝒴₂ ∩ ℬ^d_{2k₀}) \ ℝν` is dense in `𝒴₂`. -/
theorem dense_regionYTwo_inter_ball_sdiff_span {d : ℕ} (hd : 2 ≤ d) {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν : Euc d} (hν : ‖ν‖ = 1) :
    regionYTwo k₀ ω ν ⊆
      closure ((regionYTwo k₀ ω ν ∩ Metric.ball 0 (2 * k₀)) \ (ℝ ∙ ν : Set (Euc d))) := by
  let A : Set (Euc d) := (regionYTwo k₀ ω ν ∩ Metric.ball 0 (2 * k₀)) \ {0}
  have hS_ne_top : (ℝ ∙ ν : Submodule ℝ (Euc d)) ≠ ⊤ := by
    have hlt : Module.finrank ℝ (ℝ ∙ ν) < Module.finrank ℝ (Euc d) := by
      calc Module.finrank ℝ (ℝ ∙ ν) ≤ ({ν} : Set (Euc d)).toFinset.card :=
            finrank_span_le_card ({ν} : Set (Euc d))
        _ = 1 := by simp
        _ < d := by omega
        _ = Module.finrank ℝ (Euc d) := finrank_euclideanSpace_fin.symm
    intro htop; rw [htop, finrank_top] at hlt; exact lt_irrefl _ hlt
  have hint_empty := interior_proper_submodule_eq_empty (ℝ ∙ ν) hS_ne_top
  have hA_open : IsOpen A := isOpen_regionYTwo_inter_ball_sdiff_zero hk₀ hν
  have hA_sub : A ⊆ closure (A \ (ℝ ∙ ν : Set (Euc d))) := by
    intro x hx; rw [mem_closure_iff]; intro U hU hxU
    by_contra h_empty; rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hsub : U ∩ A ⊆ (ℝ ∙ ν : Set (Euc d)) := fun z ⟨hzU, hzA⟩ ↦ by
      by_contra hzS; have : z ∈ U ∩ (A \ (ℝ ∙ ν : Set (Euc d))) := ⟨hzU, hzA, hzS⟩
      rw [h_empty] at this; exact this
    have h_int := interior_maximal hsub (hU.inter hA_open)
    rw [hint_empty] at h_int; exact h_int ⟨hxU, hx⟩
  have hB_eq : (regionYTwo k₀ ω ν ∩ Metric.ball 0 (2 * k₀)) \ (ℝ ∙ ν : Set (Euc d)) =
      A \ (ℝ ∙ ν : Set (Euc d)) := by
    ext x; simp only [A, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, hS⟩ ↦ ⟨⟨hx, fun h0 ↦ hS (h0 ▸ Submodule.zero_mem _)⟩, hS⟩,
      fun ⟨⟨hx, _⟩, hS⟩ ↦ ⟨hx, hS⟩⟩
  rw [hB_eq]
  exact (dense_regionYTwo_sdiff_zero hd hk₀ hν).trans (closure_minimal hA_sub isClosed_closure)

end Papers.arxiv_2602_17344

end
