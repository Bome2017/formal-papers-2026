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

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Papers.arxiv_2602_17344.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2602_17344.CouplingSets
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Calculus.TangentCone.LevelSet
import TauCeti.Geometry.Manifold.LinearSlice
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph

/-!
# Higher-Dimensional Uniqueness for the Fourier Diffraction Relation

Uniqueness and manifold-structure results for the homogeneous Fourier diffraction system in
dimensions `d > 3`: the non-constancy criterion on level coupling sets `C_{y, λ}`, the local
`(d - 3)`-manifold structure and tangent-cone formula for `C_{y', λ'}` around points of
`(𝒴₂ ∩ ℬ^d_{2k₀}) \ ℝν`, existence of non-constant level-coupling pairs in every nonempty
relatively open subset of `𝒴₂` under the complex-gradient density condition, and the resulting
global vanishing theorem on `𝒴₁ ∪ 𝒴₂` for continuous homogeneous solutions.

## Main declarations

* `eq_zero_of_exists_levelCoupling_ne`, `eq_zero_of_not_constOn_levelCoupling`: vanishing of `g(y)`
  whenever `b` is non-constant on `C_{y, λ}` (`\label{prop:uniquel3}`, valid in every dimension
  `d`).
* `exists_curve_in_levelCoupling_with_deriv`: existence of differentiable curves inside
  `C_{y', λ'}` tangent to any vector in `(span {y', σ', ν})ᗮ` at a regular point `σ'`.
* `exists_nhds_levelCoupling_isManifold`: local `(d - 3)`-manifold structure, smooth inclusion into
  `ℝ^d`, linear independence of `{y', σ', ν}`, and tangent-cone identity for `C_{y', λ'}` near any
  `y ∈ (𝒴₂ ∩ ℬ^d_{2k₀}) \ ℝν` (`\label{th:C}`, `\label{eq:TC}`).
* `exists_not_constOn_levelCoupling_of_dense_complexGrad`,
  `exists_not_constOn_levelCoupling_of_isOpen`: existence of a point `y'` in any nonempty
  relatively open subset of `𝒴₂` (or open subset of `ℝ^d` meeting `𝒴₂`) and a level `λ'` such that
  `b` is non-constant on `C_{y', λ'}` (`\label{lem:gradb}`).
* `eq_zero_on_union_higher`: vanishing on `𝒴₁ ∪ 𝒴₂` of every continuous homogeneous solution in
  dimension `d > 3` (`\label{thm:uq2}`).

## Source correspondence

`uniqueness.tex` (Section 4):
* `\label{prop:uniquel3}` (`uniqueness.tex:10-31`):
  `eq_zero_of_exists_levelCoupling_ne`, `eq_zero_of_not_constOn_levelCoupling` (holds in all
  dimensions `d` and without assuming `‖ν‖ = 1`; non-constancy on `C_{y, λ}` already implies
  `y ∈ 𝒴₂`).
* `\label{th:C}`, `\label{eq:TC}` (`uniqueness.tex:35-57`):
  `exists_nhds_levelCoupling_isManifold`, `exists_curve_in_levelCoupling_with_deriv`.
* `\label{lem:gradb}` (`uniqueness.tex:72-91`):
  `exists_not_constOn_levelCoupling_of_dense_complexGrad`,
  `exists_not_constOn_levelCoupling_of_isOpen`.
* `\label{thm:uq2}` (`uniqueness.tex:94-110`):
  `eq_zero_on_union_higher` (omits the unused `NonvanishingOnSigmaTwoNbhd` assumption since
  `eq_zero_of_not_constOn_levelCoupling` uses `b σ₁ ≠ b σ₂` directly without dividing).

-/

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace Topology Manifold
open Filter Set

namespace Papers.arxiv_2602_17344

/-! ### Non-constancy uniqueness on a level coupling set (`\label{prop:uniquel3}`) -/

/-- If `g` solves the homogeneous Fourier diffraction system and `b` takes two distinct values on
`levelCoupling k₀ ω ν y lam`, then `g y = 0` (`\label{prop:uniquel3}`, explicit two-point form,
valid in every dimension `d`). -/
theorem eq_zero_of_exists_levelCoupling_ne {d : ℕ} {k₀ : ℝ} {ω ν y : Euc d}
    {b g : Euc d → ℂ} {lam : ℝ} (hg : IsHomSolution k₀ ω ν b g)
    (hdiff : ∃ σ₁ ∈ levelCoupling k₀ ω ν y lam,
      ∃ σ₂ ∈ levelCoupling k₀ ω ν y lam, b σ₁ ≠ b σ₂) :
    g y = 0 := by
  obtain ⟨σ₁, hσ₁, σ₂, hσ₂, hb_ne⟩ := hdiff
  rw [mem_levelCoupling] at hσ₁ hσ₂
  have heq (σ : Euc d) (hσ : σ ∈ sigmaTwo k₀ ω ν)
      (hη : σ + y ∈ hemisphere k₀ (stdLastBasis d)) (hlam : ⟪σ, ν⟫_ℝ = lam) :
      b σ * g y + g (y + (2 * lam) • ν) = 0 := by
    have hsub1 : (σ + y) - σ = y := by abel
    have hsub2 : (σ + y) - householderReflect ν σ = y + (2 * lam) • ν := by
      rw [householderReflect_def, hlam]
      abel
    simpa [hsub1, hsub2] using hg.2 (σ + y) hη σ hσ
  have h1 := heq σ₁ hσ₁.1 hσ₁.2.1 hσ₁.2.2
  have h2 := heq σ₂ hσ₂.1 hσ₂.2.1 hσ₂.2.2
  have hmul : (b σ₁ - b σ₂) * g y = 0 := by linear_combination h1 - h2
  exact (mul_eq_zero.1 hmul).resolve_left (sub_ne_zero.2 hb_ne)

/-- If `g` solves the homogeneous Fourier diffraction system and `b` is non-constant on
`levelCoupling k₀ ω ν y lam`, then `g y = 0` (`\label{prop:uniquel3}`, valid in every
dimension `d`; non-constancy already implies `y ∈ regionYTwo k₀ ω ν`). -/
theorem eq_zero_of_not_constOn_levelCoupling {d : ℕ} {k₀ : ℝ} {ω ν y : Euc d}
    {b g : Euc d → ℂ} {lam : ℝ} (hg : IsHomSolution k₀ ω ν b g)
    (hnc : ¬ ∃ c : ℂ, ∀ σ ∈ levelCoupling k₀ ω ν y lam, b σ = c) :
    g y = 0 := by
  refine eq_zero_of_exists_levelCoupling_ne (lam := lam) hg ?_
  by_contra h
  push Not at h
  rcases Set.eq_empty_or_nonempty (levelCoupling k₀ ω ν y lam) with h_empty | ⟨σ₁, hσ₁⟩
  · exact hnc ⟨0, fun σ hσ ↦ by simp [h_empty] at hσ⟩
  · exact hnc ⟨b σ₁, fun σ hσ ↦ h σ hσ σ₁ hσ₁⟩

/-! ### Geometric, linear-algebraic, and calculus helpers for `\label{th:C}` -/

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
      show |-(1 / 2 : ℝ)| ^ 2 = (1 / 4 : ℝ) by norm_num, hw_sq]
    ring
  have h2 : ‖-(1 / 2 : ℝ) • y + w + y‖ ^ 2 = k₀ ^ 2 := by
    rw [show -(1 / 2 : ℝ) • y + w + y = (1 / 2 : ℝ) • y + w by module, norm_add_sq_real,
      norm_smul, Real.norm_of_nonneg (by norm_num), real_inner_smul_left, hwy, mul_pow, hw_sq]
    ring
  exact ⟨(sq_eq_sq₀ (norm_nonneg _) hk₀).1 h1, (sq_eq_sq₀ (norm_nonneg _) hk₀).1 h2⟩

private lemma inner_eq_mid_plus_proj {d : ℕ} {k₀ : ℝ} {ν y σ' : Euc d}
    (hσ'1 : ‖σ'‖ = k₀) (hσ'2 : ‖σ' + y‖ = k₀) :
    ⟪σ', ν⟫_ℝ + (1 / 2 : ℝ) * ⟪y, ν⟫_ℝ =
      ⟪σ' + (1 / 2 : ℝ) • y, ν - (⟪ν, y⟫_ℝ / ‖y‖ ^ 2) • y⟫_ℝ := by
  have hmid := mid_inner_eq_zero_and_norm_sq hσ'1 hσ'2
  calc
    ⟪σ', ν⟫_ℝ + (1 / 2 : ℝ) * ⟪y, ν⟫_ℝ
        = ⟪σ' + (1 / 2 : ℝ) • y, ν⟫_ℝ := by
            rw [inner_add_left, real_inner_smul_left]
    _ = ⟪σ' + (1 / 2 : ℝ) • y, ν - (⟪ν, y⟫_ℝ / ‖y‖ ^ 2) • y⟫_ℝ := by
        rw [inner_sub_right, real_inner_smul_right, hmid.1, mul_zero, sub_zero]

private lemma linearIndependent_three_of_notMem_span {d : ℕ} {ν y σ : Euc d}
    (hν : ‖ν‖ = 1) (hy : y ∉ (ℝ ∙ ν : Set (Euc d)))
    (hσ : σ ∉ Submodule.span ℝ ({y, ν} : Set (Euc d))) :
    LinearIndependent ℝ ![y, σ, ν] := by
  have hν_ne : ν ≠ 0 := by intro h0; rw [h0, norm_zero] at hν; norm_num at hν
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  change c 0 • y + c 1 • σ + c 2 • ν = 0 at hc
  have hc1 : c 1 = 0 := by
    by_contra hne
    apply hσ
    have hσ_eq : σ = (-(c 0 / c 1)) • y + (-(c 2 / c 1)) • ν := by
      have hc' : c 1 • σ = (-c 0) • y + (-c 2) • ν := by
        apply eq_of_sub_eq_zero
        calc
          c 1 • σ - ((-c 0) • y + (-c 2) • ν) = c 0 • y + c 1 • σ + c 2 • ν := by module
          _ = 0 := hc
      calc
        σ = (c 1)⁻¹ • (c 1 • σ) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = (c 1)⁻¹ • ((-c 0) • y + (-c 2) • ν) := by rw [hc']
        _ = (-(c 0 / c 1)) • y + (-(c 2 / c 1)) • ν := by
            simp only [smul_add, smul_smul]; congr 2 <;> ring
    rw [hσ_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert y {ν})))
      (Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem y (Set.mem_singleton ν))))
  have hc0 : c 0 = 0 := by
    by_contra hne
    apply hy
    rw [hc1, zero_smul, add_zero] at hc
    have hy_eq : y = (-(c 2 / c 0)) • ν := by
      have hc' : c 0 • y = (-c 2) • ν := by
        apply eq_of_sub_eq_zero
        calc
          c 0 • y - (-c 2) • ν = c 0 • y + c 2 • ν := by module
          _ = 0 := hc
      calc
        y = (c 0)⁻¹ • (c 0 • y) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = (c 0)⁻¹ • ((-c 2) • ν) := by rw [hc']
        _ = (-(c 2 / c 0)) • ν := by rw [smul_smul]; ring_nf
    exact Submodule.mem_span_singleton.2 ⟨-(c 2 / c 0), hy_eq.symm⟩
  have hc2 : c 2 = 0 := by
    rw [hc0, hc1, zero_smul, zero_smul, zero_add, zero_add] at hc
    exact (smul_eq_zero.1 hc).resolve_right hν_ne
  intro i
  fin_cases i <;> assumption

private lemma linearIndependent_shift_three {d : ℕ} {y' σ' ν : Euc d}
    (hlin : LinearIndependent ℝ ![y', σ', ν]) :
    LinearIndependent ℝ ![σ', σ' + y', ν] := by
  rw [Fintype.linearIndependent_iff] at hlin ⊢
  intro c hc
  rw [Fin.sum_univ_three] at hc
  change c 0 • σ' + c 1 • (σ' + y') + c 2 • ν = 0 at hc
  have hsum : ∑ i : Fin 3, ![c 1, c 0 + c 1, c 2] i • ![y', σ', ν] i = 0 := by
    rw [Fin.sum_univ_three]
    change c 1 • y' + (c 0 + c 1) • σ' + c 2 • ν = 0
    calc
      c 1 • y' + (c 0 + c 1) • σ' + c 2 • ν = c 0 • σ' + c 1 • (σ' + y') + c 2 • ν := by module
      _ = 0 := hc
  have hzero := hlin ![c 1, c 0 + c 1, c 2] hsum
  have h01 : c 1 = 0 := hzero 0
  have h00 : c 0 + c 1 = 0 := hzero 1
  have h02 : c 2 = 0 := hzero 2
  intro i
  fin_cases i
  · change c 0 = 0
    linarith [h01, h00]
  · exact h01
  · exact h02

private lemma span_shift_three_eq {d : ℕ} (y' σ' ν : Euc d) :
    Submodule.span ℝ ({σ', σ' + y', ν} : Set (Euc d)) =
      Submodule.span ℝ ({y', σ', ν} : Set (Euc d)) := by
  apply le_antisymm <;> rw [Submodule.span_le]
  · intro x hx
    rcases hx with rfl | rfl | rfl
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact Submodule.add_mem _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · intro x hx
    rcases hx with hxy | hxσ | hxν
    · rw [hxy]
      have hsub : (σ' + y') - σ' ∈ Submodule.span ℝ ({σ', σ' + y', ν} : Set (Euc d)) :=
        Submodule.sub_mem _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
          (Submodule.subset_span (Set.mem_insert _ _))
      simpa using hsub
    · rw [hxσ]
      exact Submodule.subset_span (Set.mem_insert _ _)
    · rw [hxν]
      exact Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

private lemma span_triple_eq_range {d : ℕ} (a b c : Euc d) :
    Submodule.span ℝ ({a, b, c} : Set (Euc d)) = Submodule.span ℝ (Set.range ![a, b, c]) := by
  apply le_antisymm <;> rw [Submodule.span_le]
  · intro x hx
    rcases hx with rfl | rfl | rfl
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
  · rintro x ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

private lemma span_triple_ne_top {d : ℕ} (hd : 3 < d) (a b c : Euc d) :
    Submodule.span ℝ ({a, b, c} : Set (Euc d)) ≠ ⊤ := by
  have hlt : Module.finrank ℝ (Submodule.span ℝ ({a, b, c} : Set (Euc d))) <
      Module.finrank ℝ (Euc d) := by
    have hcard : ({a, b, c} : Set (Euc d)).toFinset.card ≤ 3 := by
      have : ({a, b, c} : Set (Euc d)).toFinset ⊆ {a, b, c} := by intro z hz; simpa using hz
      exact (Finset.card_le_card this).trans Finset.card_le_three
    calc
      Module.finrank ℝ (Submodule.span ℝ ({a, b, c} : Set (Euc d)))
          ≤ ({a, b, c} : Set (Euc d)).toFinset.card := finrank_span_le_card _
      _ ≤ 3 := hcard
      _ < d := hd
      _ = Module.finrank ℝ (Euc d) := finrank_euclideanSpace_fin.symm
  intro htop
  rw [htop, finrank_top] at hlt
  exact lt_irrefl _ hlt

private lemma exists_mem_level_notMem_span {d : ℕ} (hd : 3 < d) {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν y : Euc d} (hν : ‖ν‖ = 1) (hy : y ∈ regionYTwo k₀ ω ν) (hy_ball : ‖y‖ < 2 * k₀) :
    ∃ σ : Euc d, σ ∈ sigmaTwo k₀ ω ν ∧ σ + y ∈ hemisphere k₀ (stdLastBasis d) ∧
      σ ∉ Submodule.span ℝ ({y, ν} : Set (Euc d)) := by
  obtain ⟨η, hη, σ₀, hσ₀, hy_eq⟩ := mem_regionYTwo.1 hy
  have hsum : σ₀ + y = η := by rw [hy_eq]; abel
  have hη' : σ₀ + y ∈ hemisphere k₀ (stdLastBasis d) := hsum ▸ hη
  have hσ₀_norm : ‖σ₀‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ₀)
  have hη'_norm : ‖σ₀ + y‖ = k₀ := norm_eq_of_mem_hemisphere hη'
  have hmid := mid_inner_eq_zero_and_norm_sq hσ₀_norm hη'_norm
  set w₀ := σ₀ + (1 / 2 : ℝ) • y
  have hw₀_pos : 0 < ‖w₀‖ := by
    have hsq : ‖y‖ ^ 2 < (2 * k₀) ^ 2 := (sq_lt_sq₀ (norm_nonneg y) (by positivity)).2 hy_ball
    have hsq0 : 0 < ‖w₀‖ ^ 2 := by rw [hmid.2]; linarith
    exact norm_pos_iff.2 (fun h0 ↦ by rw [h0, norm_zero] at hsq0; norm_num at hsq0)
  let T : Submodule ℝ (Euc d) := Submodule.span ℝ ({y, w₀, ν} : Set (Euc d))
  have hT_orth_ne : Tᗮ ≠ ⊥ := by
    intro hbot
    exact span_triple_ne_top hd y w₀ ν (Submodule.orthogonal_eq_bot_iff.1 hbot)
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT_orth_ne
  let u : Euc d := (1 / ‖u₀‖) • u₀
  have hu_mem : u ∈ Tᗮ := Tᗮ.smul_mem _ hu₀_mem
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 (norm_nonneg u₀)),
      one_div_mul_cancel (norm_ne_zero_iff.2 hu₀_ne)]
  have hu_y : ⟪y, u⟫_ℝ = 0 := hu_mem y (Submodule.subset_span (Set.mem_insert y _))
  have hu_w : ⟪w₀, u⟫_ℝ = 0 :=
    hu_mem w₀ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert w₀ _)))
  have hu_ν : ⟪ν, u⟫_ℝ = 0 :=
    hu_mem ν (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_singleton ν))))
  let γ : ℝ → Euc d := fun t ↦ -(1 / 2 : ℝ) • y + (Real.cos t) • w₀ + (‖w₀‖ * Real.sin t) • u
  have hγ_norm (t : ℝ) : ‖γ t‖ = k₀ ∧ ‖γ t + y‖ = k₀ := by
    let w := (Real.cos t) • w₀ + (‖w₀‖ * Real.sin t) • u
    have hw_ortho : ⟪w, y⟫_ℝ = 0 := by
      dsimp only [w]
      have huy : ⟪u, y⟫_ℝ = 0 := by rw [real_inner_comm]; exact hu_y
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hmid.1, huy,
        mul_zero, mul_zero, add_zero]
    have hwu : ⟪(Real.cos t) • w₀, (‖w₀‖ * Real.sin t) • u⟫_ℝ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, hu_w, mul_zero, mul_zero]
    have hw_sq : ‖w‖ ^ 2 = k₀ ^ 2 - ‖y‖ ^ 2 / 4 := by
      rw [norm_add_sq_real, hwu, mul_zero, add_zero, norm_smul, norm_smul, hu_norm, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, mul_pow]
      calc
        Real.cos t ^ 2 * ‖w₀‖ ^ 2 + ‖w₀‖ ^ 2 * Real.sin t ^ 2
            = ‖w₀‖ ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
        _ = ‖w₀‖ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        _ = k₀ ^ 2 - ‖y‖ ^ 2 / 4 := hmid.2
    simpa [γ, w, add_assoc] using norm_eq_of_ortho_mid hk₀.le hw_ortho hw_sq
  have hγ0 : γ 0 = σ₀ := by
    simp only [γ, Real.cos_zero, one_smul, Real.sin_zero, mul_zero, zero_smul, add_zero]
    dsimp only [w₀]; module
  have hcont_γ : Continuous γ :=
    (continuous_const.add ((Real.continuous_cos).smul continuous_const)).add
      ((continuous_const.mul Real.continuous_sin).smul continuous_const)
  have hσω : 0 < ⟪σ₀, ω⟫_ℝ := (mem_hemisphere.1 hσ₀.1).2
  have hσHω : 0 < ⟪σ₀, householderReflect ν ω⟫_ℝ :=
    (mem_hemisphere_householderReflect_iff hν).1 hσ₀.2 |>.2
  have hηe : 0 < ⟪σ₀ + y, stdLastBasis d⟫_ℝ := (mem_hemisphere.1 hη').2
  have h_nhds : ∀ᶠ t in 𝓝 (0 : ℝ),
      0 < ⟪γ t, ω⟫_ℝ ∧ 0 < ⟪γ t, householderReflect ν ω⟫_ℝ ∧
        0 < ⟪γ t + y, stdLastBasis d⟫_ℝ :=
    ((hcont_γ.continuousAt.inner continuousAt_const).eventually
      ((isOpen_lt continuous_const continuous_id).mem_nhds (by simpa [hγ0] using hσω))).and
      (((hcont_γ.continuousAt.inner continuousAt_const).eventually
        ((isOpen_lt continuous_const continuous_id).mem_nhds (by simpa [hγ0] using hσHω))).and
      (((hcont_γ.continuousAt.add continuousAt_const).inner continuousAt_const).eventually
        ((isOpen_lt continuous_const continuous_id).mem_nhds (by simpa [hγ0] using hηe))))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.1 h_nhds
  let t : ℝ := min (δ / 2) (Real.pi / 4)
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by positivity)
  have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have ht_lt_pi : t < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  obtain ⟨hω, hHω, hed⟩ := hδ_sub (Metric.mem_ball.2
    (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt_δ))
  refine ⟨γ t, ?_, mem_hemisphere.2 ⟨(hγ_norm t).2, hed⟩, ?_⟩
  · rw [sigmaTwo_eq_inter_openHalfSpace hν]
    exact ⟨⟨by rw [Metric.mem_sphere, dist_zero_right]; exact (hγ_norm t).1, hω⟩, hHω⟩
  · intro hmem
    have hinner0 : ⟪γ t, u⟫_ℝ = 0 := by
      have hspan_ortho : ∀ x ∈ Submodule.span ℝ ({y, ν} : Set (Euc d)), ⟪x, u⟫_ℝ = 0 := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem z hz =>
            rcases hz with rfl | rfl
            · exact hu_y
            · exact hu_ν
        | zero => simp
        | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
        | smul r a _ ha => rw [real_inner_smul_left, ha, mul_zero]
      exact hspan_ortho (γ t) hmem
    have hval : ⟪γ t, u⟫_ℝ = ‖w₀‖ * Real.sin t := by
      simp [γ, inner_add_left, real_inner_smul_left, hu_y, hu_w, hu_norm]
    rw [hval] at hinner0
    have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt_pi
    linarith [mul_pos hw₀_pos hsin_pos]

private noncomputable def νProj {d : ℕ} (ν y' : Euc d) : Euc d :=
  ν - (⟪ν, y'⟫_ℝ / ‖y'‖ ^ 2) • y'

private lemma νProj_ne_zero {d : ℕ} {ν y' : Euc d} (hν : ‖ν‖ = 1)
    (hy' : y' ∉ (ℝ ∙ ν : Set (Euc d))) : νProj ν y' ≠ 0 := by
  intro h0
  have hν_eq : ν = (⟪ν, y'⟫_ℝ / ‖y'‖ ^ 2) • y' := sub_eq_zero.1 h0
  have hc_ne : ⟪ν, y'⟫_ℝ / ‖y'‖ ^ 2 ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hν_eq
    rw [hν_eq, norm_zero] at hν
    norm_num at hν
  apply hy'
  refine Submodule.mem_span_singleton.2 ⟨(⟪ν, y'⟫_ℝ / ‖y'‖ ^ 2)⁻¹, ?_⟩
  conv_lhs => rhs; rw [hν_eq]
  rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]

private lemma strict_cs_of_notMem_span {d : ℕ} {k₀ : ℝ} {ν y σ : Euc d}
    (hν : ‖ν‖ = 1) (hy : y ∉ (ℝ ∙ ν : Set (Euc d)))
    (hσ1 : ‖σ‖ = k₀) (hσ2 : ‖σ + y‖ = k₀)
    (hnot : σ ∉ Submodule.span ℝ ({y, ν} : Set (Euc d))) :
    (⟪σ, ν⟫_ℝ + (1 / 2 : ℝ) * ⟪y, ν⟫_ℝ) ^ 2 <
      (k₀ ^ 2 - ‖y‖ ^ 2 / 4) * ‖νProj ν y‖ ^ 2 := by
  set w := σ + (1 / 2 : ℝ) • y
  have hmid := mid_inner_eq_zero_and_norm_sq hσ1 hσ2
  have hνp_ne : νProj ν y ≠ 0 := νProj_ne_zero hν hy
  have hνp_pos : 0 < ‖νProj ν y‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hνp_ne)
  have hw_not_span : w ∉ (ℝ ∙ νProj ν y : Set (Euc d)) := by
    intro hw
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hw
    apply hnot
    have hσ_eq : σ = (-(1 / 2 : ℝ) - c * (⟪ν, y⟫_ℝ / ‖y‖ ^ 2)) • y + c • ν := by
      have : σ = -(1 / 2 : ℝ) • y + w := by dsimp only [w]; module
      rw [this, ← hc, νProj]
      module
    rw [hσ_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert y {ν})))
      (Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem y (Set.mem_singleton ν))))
  let r := w - (⟪w, νProj ν y⟫_ℝ / ‖νProj ν y‖ ^ 2) • νProj ν y
  have hr_ne : r ≠ 0 := by
    intro hr0
    apply hw_not_span
    exact Submodule.mem_span_singleton.2 ⟨⟪w, νProj ν y⟫_ℝ / ‖νProj ν y‖ ^ 2,
      (sub_eq_zero.1 hr0).symm⟩
  have hr_sq_pos : 0 < ‖r‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hr_ne)
  have hr_sq : ‖r‖ ^ 2 = ‖w‖ ^ 2 - ⟪w, νProj ν y⟫_ℝ ^ 2 / ‖νProj ν y‖ ^ 2 := by
    dsimp only [r]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right, mul_pow, sq_abs]
    have hne : ‖νProj ν y‖ ^ 2 ≠ 0 := hνp_pos.ne'
    field_simp [hne]
    ring
  rw [hr_sq] at hr_sq_pos
  have hlt : ⟪w, νProj ν y⟫_ℝ ^ 2 < ‖w‖ ^ 2 * ‖νProj ν y‖ ^ 2 := by
    have := mul_lt_mul_of_pos_right hr_sq_pos hνp_pos
    have hne : ‖νProj ν y‖ ^ 2 ≠ 0 := hνp_pos.ne'
    field_simp [hne] at this
    linarith
  dsimp only [w] at hlt
  rw [hmid.2] at hlt
  rw [inner_eq_mid_plus_proj hσ1 hσ2]
  exact hlt

private lemma notMem_span_of_strict_cs {d : ℕ} {k₀ : ℝ} {ν y' σ' : Euc d}
    (hy' : y' ≠ 0) (hσ'1 : ‖σ'‖ = k₀) (hσ'2 : ‖σ' + y'‖ = k₀)
    (hstrict : (⟪σ', ν⟫_ℝ + (1 / 2 : ℝ) * ⟪y', ν⟫_ℝ) ^ 2 <
      (k₀ ^ 2 - ‖y'‖ ^ 2 / 4) * ‖νProj ν y'‖ ^ 2) :
    σ' ∉ Submodule.span ℝ ({y', ν} : Set (Euc d)) := by
  intro hmem
  set w' := σ' + (1 / 2 : ℝ) • y'
  have hmid := mid_inner_eq_zero_and_norm_sq hσ'1 hσ'2
  have hw'_mem : w' ∈ Submodule.span ℝ ({y', ν} : Set (Euc d)) :=
    Submodule.add_mem _ hmem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert y' _)))
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hw'_mem
  have hν_decomp : ν = νProj ν y' + (⟪ν, y'⟫_ℝ / ‖y'‖ ^ 2) • y' := by dsimp only [νProj]; abel
  have hνp_y' : ⟪νProj ν y', y'⟫_ℝ = 0 := by
    dsimp only [νProj]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hy')), sub_self]
  have hw'_eq : w' = (a + b * (⟪ν, y'⟫_ℝ / ‖y'‖ ^ 2)) • y' + b • νProj ν y' := by
    calc
      w' = a • y' + b • ν := hab.symm
      _ = a • y' + b • (νProj ν y' + (⟪ν, y'⟫_ℝ / ‖y'‖ ^ 2) • y') := by
          conv_lhs => rhs; rhs; rw [hν_decomp]
      _ = (a + b * (⟪ν, y'⟫_ℝ / ‖y'‖ ^ 2)) • y' + b • νProj ν y' := by module
  have hcoeff_y : a + b * (⟪ν, y'⟫_ℝ / ‖y'‖ ^ 2) = 0 := by
    have h0 : ⟪w', y'⟫_ℝ = 0 := hmid.1
    rw [hw'_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, hνp_y', mul_zero,
      add_zero, real_inner_self_eq_norm_sq] at h0
    exact (mul_eq_zero.1 h0).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 hy'))
  have hw'_col : w' = b • νProj ν y' := by rw [hw'_eq, hcoeff_y, zero_smul, zero_add]
  have heq : (⟪σ', ν⟫_ℝ + (1 / 2 : ℝ) * ⟪y', ν⟫_ℝ) ^ 2 =
      (k₀ ^ 2 - ‖y'‖ ^ 2 / 4) * ‖νProj ν y'‖ ^ 2 := by
    rw [inner_eq_mid_plus_proj hσ'1 hσ'2, ← hmid.2]
    change ⟪w', νProj ν y'⟫_ℝ ^ 2 = ‖w'‖ ^ 2 * ‖νProj ν y'‖ ^ 2
    rw [hw'_col, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs]
    ring
  linarith

private noncomputable def levelOpenDom {d : ℕ} (ω ν y' : Euc d) : Set (Euc d) :=
  openHalfSpace ω ∩ openHalfSpace (householderReflect ν ω) ∩
    ((fun s ↦ s - y') '' openHalfSpace (stdLastBasis d))

private lemma isOpen_levelOpenDom {d : ℕ} (ω ν y' : Euc d) : IsOpen (levelOpenDom ω ν y') := by
  have himg : (fun s : Euc d ↦ s - y') '' openHalfSpace (stdLastBasis d) =
      (fun s : Euc d ↦ s + y') ⁻¹' openHalfSpace (stdLastBasis d) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, sub_eq_iff_eq_add]
    exact ⟨fun ⟨s, hs, h⟩ ↦ by rwa [← h], fun h ↦ ⟨x + y', h, rfl⟩⟩
  rw [levelOpenDom, himg]
  exact ((isOpen_openHalfSpace ω).inter (isOpen_openHalfSpace _)).inter
    ((isOpen_openHalfSpace _).preimage (continuous_id.add continuous_const))

private noncomputable def levelMap {d : ℕ} (k₀ : ℝ) (ν y' : Euc d) (lam' : ℝ)
    (σ : Euc d) : ℝ × ℝ × ℝ :=
  (‖σ‖ ^ 2 - k₀ ^ 2, ‖σ + y'‖ ^ 2 - k₀ ^ 2, ⟪σ, ν⟫_ℝ - lam')

private noncomputable def levelMapDeriv {d : ℕ} (ν y' σ : Euc d) : Euc d →L[ℝ] ℝ × ℝ × ℝ :=
  (2 • innerSL ℝ σ).prod ((2 • innerSL ℝ (σ + y')).prod (innerSL ℝ ν))

private lemma levelCoupling_eq_levelOpenDom_inter_preimage {d : ℕ} {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν y' : Euc d} (hν : ‖ν‖ = 1) (lam' : ℝ) :
    levelCoupling k₀ ω ν y' lam' =
      levelOpenDom ω ν y' ∩ (levelMap k₀ ν y' lam' ⁻¹' {0}) := by
  ext σ
  rw [mem_levelCoupling, sigmaTwo_eq_inter_openHalfSpace hν, mem_hemisphere]
  simp only [levelOpenDom, levelMap, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
    Prod.mk_eq_zero, sub_eq_zero, Set.mem_image, Metric.mem_sphere, dist_zero_right,
    mem_openHalfSpace]
  have hsq (x : Euc d) : ‖x‖ ^ 2 = k₀ ^ 2 ↔ ‖x‖ = k₀ :=
    ⟨fun h ↦ (sq_eq_sq₀ (norm_nonneg x) hk₀.le).1 h, fun h ↦ by rw [h]⟩
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩, h6⟩
    refine ⟨⟨⟨h2, h3⟩, ⟨σ + y', h5, by abel⟩⟩, ⟨(hsq σ).2 h1, (hsq (σ + y')).2 h4, h6⟩⟩
  · rintro ⟨⟨⟨h2, h3⟩, ⟨η, h5, hsub⟩⟩, ⟨h1, h4, h6⟩⟩
    have hη : σ + y' = η := by rw [← hsub]; abel
    exact ⟨⟨⟨(hsq σ).1 h1, h2⟩, h3⟩, ⟨(hsq (σ + y')).1 h4, by rwa [hη]⟩, h6⟩

private lemma contDiff_levelMap {d : ℕ} (k₀ : ℝ) (ν y' : Euc d) (lam' : ℝ) :
    ContDiff ℝ ⊤ (levelMap k₀ ν y' lam') :=
  (((contDiff_norm_sq ℝ).sub contDiff_const).prodMk
    ((((contDiff_id.add contDiff_const).norm_sq ℝ).sub contDiff_const).prodMk
      ((contDiff_id.inner ℝ contDiff_const).sub contDiff_const)))

private lemma hasStrictFDerivAt_levelMap {d : ℕ} (k₀ : ℝ) (ν y' : Euc d) (lam' : ℝ)
    (σ : Euc d) :
    HasStrictFDerivAt (levelMap k₀ ν y' lam') (levelMapDeriv ν y' σ) σ := by
  have h1 : HasStrictFDerivAt (fun s : Euc d ↦ ‖s‖ ^ 2 - k₀ ^ 2) (2 • innerSL ℝ σ) σ :=
    (hasStrictFDerivAt_norm_sq σ).sub_const (k₀ ^ 2)
  have h2 : HasStrictFDerivAt (fun s : Euc d ↦ ‖s + y'‖ ^ 2 - k₀ ^ 2)
      (2 • innerSL ℝ (σ + y')) σ := by
    have hcomp := ((hasStrictFDerivAt_norm_sq (σ + y')).comp σ
      ((hasStrictFDerivAt_id σ).add_const y')).sub_const (k₀ ^ 2)
    simpa [ContinuousLinearMap.comp_id] using hcomp
  have h3 : HasStrictFDerivAt (fun s : Euc d ↦ ⟪s, ν⟫_ℝ - lam') (innerSL ℝ ν) σ := by
    have hinner : HasStrictFDerivAt (fun s : Euc d ↦ ⟪s, ν⟫_ℝ) (innerSL ℝ ν) σ :=
      (innerSL ℝ ν).hasStrictFDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by rw [innerSL_apply_apply, real_inner_comm])
    exact hinner.sub_const lam'
  exact h1.prodMk (h2.prodMk h3)

private lemma ker_levelMapDeriv {d : ℕ} (ν y' σ : Euc d) :
    (levelMapDeriv ν y' σ).ker = (Submodule.span ℝ ({y', σ, ν} : Set (Euc d)))ᗮ := by
  rw [← span_shift_three_eq y' σ ν]
  ext v
  rw [LinearMap.mem_ker]
  change (2 • ⟪σ, v⟫_ℝ, 2 • ⟪σ + y', v⟫_ℝ, ⟪ν, v⟫_ℝ) = (0, 0, 0) ↔
    v ∈ (Submodule.span ℝ ({σ, σ + y', ν} : Set (Euc d)))ᗮ
  simp only [Prod.mk.injEq, nsmul_eq_mul, Nat.cast_ofNat, mul_eq_zero, OfNat.ofNat_ne_zero,
    false_or, Submodule.mem_orthogonal]
  constructor
  · rintro ⟨h1, h2, h3⟩ u hu
    induction hu using Submodule.span_induction with
    | mem z hz =>
        rcases hz with rfl | rfl | rfl
        · exact h1
        · exact h2
        · exact h3
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul r a _ ha => rw [real_inner_smul_left, ha, mul_zero]
  · intro h
    refine ⟨h σ (Submodule.subset_span (Set.mem_insert σ _)),
      h (σ + y') (Submodule.subset_span (Set.mem_insert_of_mem σ (Set.mem_insert _ _))),
      h ν (Submodule.subset_span (Set.mem_insert_of_mem σ
        (Set.mem_insert_of_mem _ (Set.mem_singleton ν))))⟩

private lemma finrank_ker_and_range_levelMapDeriv {d : ℕ} (hd : 3 ≤ d) {ν y' σ : Euc d}
    (hlin : LinearIndependent ℝ ![y', σ, ν]) :
    Module.finrank ℝ (levelMapDeriv ν y' σ).ker = d - 3 ∧
      (levelMapDeriv ν y' σ).range = ⊤ := by
  have hlin' := linearIndependent_shift_three hlin
  set S := Submodule.span ℝ ({y', σ, ν} : Set (Euc d))
  have hS_eq : S = Submodule.span ℝ (Set.range ![σ, σ + y', ν]) := by
    change Submodule.span ℝ ({y', σ, ν} : Set (Euc d)) = _
    rw [← span_shift_three_eq y' σ ν, span_triple_eq_range]
  have hfin_S : Module.finrank ℝ S = 3 := by
    rw [hS_eq, finrank_span_eq_card hlin', Fintype.card_fin]
  have hfin_orth : Module.finrank ℝ Sᗮ = d - 3 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    rw [hfin_S, finrank_euclideanSpace_fin] at hsum
    omega
  have hfin_ker : Module.finrank ℝ (levelMapDeriv ν y' σ).ker = d - 3 := by
    rw [ker_levelMapDeriv, hfin_orth]
  refine ⟨hfin_ker, ?_⟩
  have hrank_null := LinearMap.finrank_range_add_finrank_ker (levelMapDeriv ν y' σ).toLinearMap
  change Module.finrank ℝ (levelMapDeriv ν y' σ).range +
      Module.finrank ℝ (levelMapDeriv ν y' σ).ker = Module.finrank ℝ (Euc d) at hrank_null
  rw [hfin_ker, finrank_euclideanSpace_fin] at hrank_null
  have hfin_range : Module.finrank ℝ (levelMapDeriv ν y' σ).range =
      Module.finrank ℝ (ℝ × ℝ × ℝ) := by
    simp only [Module.finrank_prod, Module.finrank_self]
    omega
  exact Submodule.eq_top_of_finrank_eq hfin_range

private lemma exists_nhds_nonempty_levelCoupling {d : ℕ} (hd : 3 ≤ d) {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν y σ_y : Euc d} (hν : ‖ν‖ = 1) (hσ : σ_y ∈ sigmaTwo k₀ ω ν)
    (hη : σ_y + y ∈ hemisphere k₀ (stdLastBasis d)) (hlin : LinearIndependent ℝ ![y, σ_y, ν]) :
    ∃ V₁ : Set (Euc d), ∃ δ₁ > 0, IsOpen V₁ ∧ y ∈ V₁ ∧
      ∀ y' ∈ V₁, ∀ lam' ∈ Set.Ioo (⟪σ_y, ν⟫_ℝ - δ₁) (⟪σ_y, ν⟫_ℝ + δ₁),
        (levelCoupling k₀ ω ν y' lam').Nonempty := by
  let G : Euc d × Euc d → Euc d × (ℝ × ℝ × ℝ) :=
    fun p ↦ (p.2, ‖p.1‖ ^ 2 - k₀ ^ 2, ‖p.1 + p.2‖ ^ 2 - k₀ ^ 2, ⟪p.1, ν⟫_ℝ)
  let fstCLM := ContinuousLinearMap.fst ℝ (Euc d) (Euc d)
  let sndCLM := ContinuousLinearMap.snd ℝ (Euc d) (Euc d)
  let G' : Euc d × Euc d →L[ℝ] Euc d × (ℝ × ℝ × ℝ) :=
    sndCLM.prod (((2 • innerSL ℝ σ_y).comp fstCLM).prod
      (((2 • innerSL ℝ (σ_y + y)).comp (fstCLM + sndCLM)).prod ((innerSL ℝ ν).comp fstCLM)))
  have hG : HasStrictFDerivAt G G' (σ_y, y) := by
    have h1 : HasStrictFDerivAt (fun p : Euc d × Euc d ↦ p.2) sndCLM (σ_y, y) :=
      sndCLM.hasStrictFDerivAt
    have h2 : HasStrictFDerivAt (fun p : Euc d × Euc d ↦ ‖p.1‖ ^ 2 - k₀ ^ 2)
        ((2 • innerSL ℝ σ_y).comp fstCLM) (σ_y, y) :=
      ((hasStrictFDerivAt_norm_sq σ_y).comp (σ_y, y) fstCLM.hasStrictFDerivAt).sub_const _
    have h3 : HasStrictFDerivAt (fun p : Euc d × Euc d ↦ ‖p.1 + p.2‖ ^ 2 - k₀ ^ 2)
        ((2 • innerSL ℝ (σ_y + y)).comp (fstCLM + sndCLM)) (σ_y, y) :=
      ((hasStrictFDerivAt_norm_sq (σ_y + y)).comp (σ_y, y)
        (fstCLM.hasStrictFDerivAt.add sndCLM.hasStrictFDerivAt)).sub_const _
    have h4 : HasStrictFDerivAt (fun p : Euc d × Euc d ↦ ⟪p.1, ν⟫_ℝ)
        ((innerSL ℝ ν).comp fstCLM) (σ_y, y) := by
      have hinner : HasStrictFDerivAt (fun s : Euc d ↦ ⟪s, ν⟫_ℝ) (innerSL ℝ ν) σ_y :=
        (innerSL ℝ ν).hasStrictFDerivAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ by rw [innerSL_apply_apply, real_inner_comm])
      exact hinner.comp (σ_y, y) fstCLM.hasStrictFDerivAt
    exact h1.prodMk (h2.prodMk (h3.prodMk h4))
  have hF'_range : (levelMapDeriv ν y σ_y).range = ⊤ :=
    (finrank_ker_and_range_levelMapDeriv hd hlin).2
  have hG'_range : G'.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨v, a, b, c⟩
    have hmem : (a, b - 2 * ⟪σ_y + y, v⟫_ℝ, c) ∈ (levelMapDeriv ν y σ_y).range := by
      rw [hF'_range]; trivial
    obtain ⟨u, hu⟩ := hmem
    refine ⟨(u, v), ?_⟩
    have hu1 : (2 : ℝ) * ⟪σ_y, u⟫_ℝ = a := by
      have h := congrArg Prod.fst hu
      change 2 • ⟪σ_y, u⟫_ℝ = a at h
      rwa [nsmul_eq_mul, Nat.cast_ofNat] at h
    have hu2 : (2 : ℝ) * ⟪σ_y + y, u⟫_ℝ = b - 2 * ⟪σ_y + y, v⟫_ℝ := by
      have h := congrArg (fun p ↦ p.2.1) hu
      change 2 • ⟪σ_y + y, u⟫_ℝ = b - 2 * ⟪σ_y + y, v⟫_ℝ at h
      rwa [nsmul_eq_mul, Nat.cast_ofNat] at h
    have hu3 : ⟪ν, u⟫_ℝ = c := congrArg (fun p ↦ p.2.2) hu
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change 2 • ⟪σ_y, u⟫_ℝ = a
        rw [nsmul_eq_mul, Nat.cast_ofNat]
        exact hu1
      · apply Prod.ext
        · change 2 • ⟪σ_y + y, u + v⟫_ℝ = b
          rw [nsmul_eq_mul, Nat.cast_ofNat, inner_add_right, mul_add, hu2]
          ring
        · exact hu3
  let φ := hG.implicitFunction G G' hG'_range
  have hσ_norm : ‖σ_y‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
  have hη_norm : ‖σ_y + y‖ = k₀ := norm_eq_of_mem_hemisphere hη
  have hG_at : G (σ_y, y) = (y, 0, 0, ⟪σ_y, ν⟫_ℝ) := by
    simp [G, hσ_norm, hη_norm]
  let sol : Euc d × ℝ → Euc d := fun p ↦ (φ (p.1, 0, 0, p.2) 0).1
  have hcont_arg : ContinuousAt (fun p : Euc d × ℝ ↦ (p.1, (0 : ℝ), (0 : ℝ), p.2))
      (y, ⟪σ_y, ν⟫_ℝ) :=
    continuousAt_fst.prodMk (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_snd))
  have h_tendsto : Tendsto (fun p : Euc d × ℝ ↦ φ (p.1, 0, 0, p.2) 0)
      (𝓝 (y, ⟪σ_y, ν⟫_ℝ)) (𝓝 (σ_y, y)) := by
    refine hG.tendsto_implicitFunction hG'_range ?_ tendsto_const_nhds
    rw [hG_at]
    exact hcont_arg.tendsto
  have h_eq : ∀ᶠ p : Euc d × ℝ in 𝓝 (y, ⟪σ_y, ν⟫_ℝ),
      G (φ (p.1, 0, 0, p.2) 0) = (p.1, 0, 0, p.2) := by
    have hmap := hG.map_implicitFunction_eq hG'_range
    have hprod_t : Tendsto (fun p : Euc d × ℝ ↦ ((p.1, 0, 0, p.2), (0 : G'.ker)))
        (𝓝 (y, ⟪σ_y, ν⟫_ℝ)) (𝓝 (G (σ_y, y), (0 : G'.ker))) := by
      rw [hG_at]
      exact hcont_arg.tendsto.prodMk_nhds tendsto_const_nhds
    exact hprod_t.eventually hmap
  have hσω : 0 < ⟪σ_y, ω⟫_ℝ := (mem_hemisphere.1 hσ.1).2
  have hσHω : 0 < ⟪σ_y, householderReflect ν ω⟫_ℝ :=
    (mem_hemisphere_householderReflect_iff hν).1 hσ.2 |>.2
  have hηe : 0 < ⟪σ_y + y, stdLastBasis d⟫_ℝ := (mem_hemisphere.1 hη).2
  have h_sol_tendsto : Tendsto sol (𝓝 (y, ⟪σ_y, ν⟫_ℝ)) (𝓝 σ_y) :=
    continuousAt_fst.tendsto.comp h_tendsto
  have h_open_cond : ∀ᶠ p : Euc d × ℝ in 𝓝 (y, ⟪σ_y, ν⟫_ℝ),
      0 < ⟪sol p, ω⟫_ℝ ∧ 0 < ⟪sol p, householderReflect ν ω⟫_ℝ ∧
        0 < ⟪sol p + p.1, stdLastBasis d⟫_ℝ := by
    have h1 : ∀ᶠ p : Euc d × ℝ in 𝓝 (y, ⟪σ_y, ν⟫_ℝ), 0 < ⟪sol p, ω⟫_ℝ :=
      (h_sol_tendsto.inner tendsto_const_nhds).eventually (isOpen_Ioi.mem_nhds hσω)
    have h2 : ∀ᶠ p : Euc d × ℝ in 𝓝 (y, ⟪σ_y, ν⟫_ℝ), 0 < ⟪sol p, householderReflect ν ω⟫_ℝ :=
      (h_sol_tendsto.inner tendsto_const_nhds).eventually (isOpen_Ioi.mem_nhds hσHω)
    have h3 : ∀ᶠ p : Euc d × ℝ in 𝓝 (y, ⟪σ_y, ν⟫_ℝ), 0 < ⟪sol p + p.1, stdLastBasis d⟫_ℝ :=
      (((h_sol_tendsto.add continuousAt_fst.tendsto).inner tendsto_const_nhds).eventually
        (isOpen_Ioi.mem_nhds hηe))
    exact h1.and (h2.and h3)
  have h_all := h_eq.and h_open_cond
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at h_all
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := h_all
  obtain ⟨V₁, hV₁_sub, hV₁_open, hyV₁⟩ := mem_nhds_iff.1 hP
  obtain ⟨δ₁, hδ₁_pos, hQ_sub⟩ := Metric.mem_nhds_iff.1 hQ
  refine ⟨V₁, δ₁, hδ₁_pos, hV₁_open, hyV₁, fun y' hy' lam' hlam' ↦ ?_⟩
  have hlam'_ball : lam' ∈ Metric.ball ⟪σ_y, ν⟫_ℝ δ₁ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hlam'.1], by linarith [hlam'.2]⟩
  obtain ⟨hGp, hωp, hHωp, hedp⟩ := hPQ (hV₁_sub hy') (hQ_sub hlam'_ball)
  have hp2 : (φ (y', 0, 0, lam') 0).2 = y' := by simpa [G] using congrArg Prod.fst hGp
  have hnorm1 : ‖sol (y', lam')‖ = k₀ := by
    have hsq : ‖sol (y', lam')‖ ^ 2 - k₀ ^ 2 = 0 := by
      simpa [G, sol] using congrArg (fun q ↦ q.2.1) hGp
    exact (sq_eq_sq₀ (norm_nonneg _) hk₀.le).1 (sub_eq_zero.1 hsq)
  have hnorm2 : ‖sol (y', lam') + y'‖ = k₀ := by
    have hsq : ‖sol (y', lam') + (φ (y', 0, 0, lam') 0).2‖ ^ 2 - k₀ ^ 2 = 0 := by
      simpa [G, sol] using congrArg (fun q ↦ q.2.2.1) hGp
    rw [hp2] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) hk₀.le).1 (sub_eq_zero.1 hsq)
  have hinner : ⟪sol (y', lam'), ν⟫_ℝ = lam' := by
    simpa [G, sol] using congrArg (fun q ↦ q.2.2.2) hGp
  refine ⟨sol (y', lam'), mem_levelCoupling.2 ⟨?_, mem_hemisphere.2 ⟨hnorm2, hedp⟩, hinner⟩⟩
  rw [sigmaTwo_eq_inter_openHalfSpace hν]
  exact ⟨⟨by rw [Metric.mem_sphere, dist_zero_right]; exact hnorm1, hωp⟩, hHωp⟩

private lemma exists_submodule_finrank_eq {d : ℕ} (hd : 3 < d) :
    ∃ L : Submodule ℝ (Euc d), Module.finrank ℝ L = d - 3 := by
  let f : Fin (d - 3) → Fin d := Fin.castLE (by omega)
  have hf : Function.Injective f := Fin.castLE_injective (by omega)
  let v : Fin (d - 3) → Euc d := (EuclideanSpace.basisFun (Fin d) ℝ) ∘ f
  have hv : LinearIndependent ℝ v :=
    (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.linearIndependent.comp f hf
  refine ⟨Submodule.span ℝ (Set.range v), ?_⟩
  rw [finrank_span_eq_card hv, Fintype.card_fin]

private lemma isManifold_levelCoupling_of_forall_linearIndependent {d : ℕ} (hd : 3 < d)
    {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν y' : Euc d} (hν : ‖ν‖ = 1) {lam' : ℝ}
    (hlin : ∀ σ' ∈ levelCoupling k₀ ω ν y' lam', LinearIndependent ℝ ![y', σ', ν]) :
    (∃ C : ChartedSpace (Euc (d - 3)) (levelCoupling k₀ ω ν y' lam'), let := C
      IsManifold 𝓘(ℝ, Euc (d - 3)) ⊤ (levelCoupling k₀ ω ν y' lam') ∧
        ContMDiff 𝓘(ℝ, Euc (d - 3)) 𝓘(ℝ, Euc d) ⊤
          (Subtype.val : levelCoupling k₀ ω ν y' lam' → Euc d)) ∧
      ∀ σ' ∈ levelCoupling k₀ ω ν y' lam',
        tangentConeAt ℝ (levelCoupling k₀ ω ν y' lam') σ' =
          ((Submodule.span ℝ ({y', σ', ν} : Set (Euc d)))ᗮ : Set (Euc d)) := by
  let s := levelCoupling k₀ ω ν y' lam'
  let U := levelOpenDom ω ν y'
  let F := levelMap k₀ ν y' lam'
  have hU_open : IsOpen U := isOpen_levelOpenDom ω ν y'
  have hs_eq : s = U ∩ (F ⁻¹' {0}) := levelCoupling_eq_levelOpenDom_inter_preimage hk₀ hν lam'
  obtain ⟨L, hL_fin⟩ := exists_submodule_finrank_eq hd
  have hcharts : ∀ σ' ∈ s,
      ∃ (q : OpenPartialHomeomorph (Euc d) (Euc d)) (V : Submodule ℝ (Euc d)),
        σ' ∈ q.source ∧ (∀ z ∈ q.source, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ⊤ q z) ∧
        (∀ z ∈ q.target, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ⊤ q.symm z) ∧
        (∀ z ∈ q.source, z ∈ s ↔ q z ∈ V) ∧ Module.finrank ℝ V = Module.finrank ℝ L := by
    intro σ' hσ'
    have hσ'U : σ' ∈ U := (hs_eq ▸ hσ').1
    have hF_at : HasStrictFDerivAt F (levelMapDeriv ν y' σ') σ' :=
      hasStrictFDerivAt_levelMap k₀ ν y' lam' σ'
    obtain ⟨hker_fin, hrange_top⟩ := finrank_ker_and_range_levelMapDeriv (by omega) (hlin σ' hσ')
    have hker_comp : (levelMapDeriv ν y' σ').ker.ClosedComplemented :=
      (levelMapDeriv ν y' σ').ker_closedComplemented_of_finiteDimensional_range
    obtain ⟨q, hq_src, hq_sub, hq_smooth, hq_inv, hslice⟩ :=
      hF_at.exists_isSliceChart_preimage_zero hrange_top hker_comp hU_open hσ'U
        (fun z _ ↦ (contDiff_levelMap k₀ ν y' lam').contDiffAt)
    refine ⟨q, (levelMapDeriv ν y' σ').ker, hq_src,
      fun z hz ↦ contMDiffAt_iff_contDiffAt.2 (hq_smooth z hz),
      fun z hz ↦ contMDiffAt_iff_contDiffAt.2 (hq_inv z hz),
      fun z hz ↦ ?_, by rw [hker_fin, hL_fin]⟩
    have hzU : z ∈ U := hq_sub hz
    change z ∈ s ↔ q z ∈ ((levelMapDeriv ν y' σ').ker : Set (Euc d))
    rw [← hslice.mem_iff hz, hs_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hzU, h⟩⟩
  obtain ⟨C_L, hM_L, hSub_L⟩ :=
    TauCeti.exists_isManifold_of_finrankSubspaceCharts (s := s) (L := L) hcharts
  have hfin_eq : Module.finrank ℝ L = Module.finrank ℝ (Euc (d - 3)) := by
    rw [hL_fin, finrank_euclideanSpace_fin]
  let Φ : L ≃L[ℝ] Euc (d - 3) := ContinuousLinearEquiv.ofFinrankEq hfin_eq
  let Φd : L ≃ₘ^⊤⟮𝓘(ℝ, L), 𝓘(ℝ, Euc (d - 3))⟯ Euc (d - 3) :=
    { toEquiv := Φ.toEquiv
      contMDiff_toFun := Φ.contDiff.contMDiff
      contMDiff_invFun := Φ.symm.contDiff.contMDiff }
  let C_E : ChartedSpace (Euc (d - 3)) L :=
    Φd.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  let C_comp : ChartedSpace (Euc (d - 3)) s := @ChartedSpace.comp (Euc (d - 3)) _ L _ s _ C_E C_L
  have hx_L (x : s) : ContDiffWithinAt ℝ ⊤
      (Subtype.val ∘ (C_L.chartAt x).symm) (Set.univ : Set L) (C_L.chartAt x x) := by
    let _ := C_L
    have hx_at := hSub_L x
    rw [contMDiffAt_iff] at hx_at
    simpa using hx_at.2
  let _ := C_L
  let _ := C_E
  let _ := C_comp
  refine ⟨⟨C_comp, Diffeomorph.isManifold_chartedSpaceComp Φd s, fun x ↦ ?_⟩, fun σ' hσ' ↦ ?_⟩
  · rw [contMDiffAt_iff]
    refine ⟨continuous_subtype_val.continuousAt, ?_⟩
    have h_ext_eq : (extChartAt 𝓘(ℝ, Euc (d - 3)) x).symm =
        (C_L.chartAt x).symm ∘ Φ.symm := by
      ext v
      simp
      rfl
    have h_pt_eq : extChartAt 𝓘(ℝ, Euc (d - 3)) x x = Φ (C_L.chartAt x x) := by
      simp
      rfl
    have h_comp_fn : extChartAt 𝓘(ℝ, Euc d) (x : Euc d) ∘ Subtype.val ∘
        (extChartAt 𝓘(ℝ, Euc (d - 3)) x).symm =
        (Subtype.val ∘ (C_L.chartAt x).symm) ∘ Φ.symm := by
      rw [h_ext_eq]
      rfl
    rw [h_comp_fn, h_pt_eq]
    have hΦ_symm : ContDiffWithinAt ℝ ⊤ (Φ.symm : Euc (d - 3) → L)
        (Set.range 𝓘(ℝ, Euc (d - 3))) (Φ (C_L.chartAt x x)) :=
      Φ.symm.contDiff.contDiffWithinAt
    have hx_L' : ContDiffWithinAt ℝ ⊤ (Subtype.val ∘ (C_L.chartAt x).symm)
        Set.univ (Φ.symm (Φ (C_L.chartAt x x))) := by
      simpa using hx_L x
    exact hx_L'.comp (Φ (C_L.chartAt x x)) hΦ_symm (fun _ _ ↦ trivial)
  have hF_at : HasStrictFDerivAt F (levelMapDeriv ν y' σ') σ' :=
    hasStrictFDerivAt_levelMap k₀ ν y' lam' σ'
  obtain ⟨_, hrange_top⟩ := finrank_ker_and_range_levelMapDeriv (by omega) (hlin σ' hσ')
  have hker_comp : (levelMapDeriv ν y' σ').ker.ClosedComplemented :=
    (levelMapDeriv ν y' σ').ker_closedComplemented_of_finiteDimensional_range
  change σ' ∈ s at hσ'
  have hF0 : F σ' = 0 := (hs_eq ▸ hσ').2
  have hU_nhds : U ∈ 𝓝 σ' := hU_open.mem_nhds (hs_eq ▸ hσ').1
  have hs_inter : s = (F ⁻¹' {0}) ∩ U := by rw [hs_eq, Set.inter_comm]
  change tangentConeAt ℝ s σ' = ((Submodule.span ℝ ({y', σ', ν} : Set (Euc d)))ᗮ : Set (Euc d))
  rw [hs_inter, tangentConeAt_inter_nhds hU_nhds]
  have htc := hF_at.tangentConeAt_preimage_singleton hrange_top hker_comp
  rw [hF0, ker_levelMapDeriv] at htc
  exact htc

/-! ### Manifold structure and tangent curves on `C_{y', λ'}` (`\label{th:C}`) -/

/-- Given a regular point `σ' ∈ C_{y', λ'}` where `y', σ', ν` are linearly independent, every
vector `v ∈ (span {y', σ', ν})ᗮ` is the initial velocity at `0` of a curve `γ : ℝ → ℝ^d`
staying in `C_{y', λ'}` near `0`. -/
theorem exists_curve_in_levelCoupling_with_deriv {d : ℕ} {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν y' σ' : Euc d} (hν : ‖ν‖ = 1) {lam' : ℝ}
    (hσ' : σ' ∈ levelCoupling k₀ ω ν y' lam')
    (hlin : LinearIndependent ℝ ![y', σ', ν])
    {v : Euc d} (hv : v ∈ (Submodule.span ℝ ({y', σ', ν} : Set (Euc d)))ᗮ) :
    ∃ γ : ℝ → Euc d, DifferentiableAt ℝ γ 0 ∧ γ 0 = σ' ∧ deriv γ 0 = v ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ levelCoupling k₀ ω ν y' lam' := by
  have hd3 : 3 ≤ d := by
    have hle := hlin.fintype_card_le_finrank
    rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hle
    exact hle
  let F := levelMap k₀ ν y' lam'
  let F' := levelMapDeriv ν y' σ'
  have hF_at : HasStrictFDerivAt F F' σ' := hasStrictFDerivAt_levelMap k₀ ν y' lam' σ'
  have hrange_top : F'.range = ⊤ := (finrank_ker_and_range_levelMapDeriv hd3 hlin).2
  have hker_comp : F'.ker.ClosedComplemented :=
    F'.ker_closedComplemented_of_finiteDimensional_range
  have hv_ker : v ∈ F'.ker := by rw [ker_levelMapDeriv]; exact hv
  let vk : F'.ker := ⟨v, hv_ker⟩
  let φ : F'.ker → Euc d := hF_at.implicitFunctionOfComplemented F F' hrange_top hker_comp (F σ')
  let γ : ℝ → Euc d := fun t ↦ φ (t • vk)
  have hφ_deriv : HasFDerivAt φ F'.ker.subtypeL 0 :=
    (hF_at.to_implicitFunctionOfComplemented hrange_top hker_comp).hasFDerivAt
  have hφ_deriv' : HasFDerivAt φ F'.ker.subtypeL ((0 : ℝ) • vk) := by simpa using hφ_deriv
  have hsmul_deriv : HasDerivAt (fun t : ℝ ↦ t • vk) vk 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const vk
  have hγ_deriv : HasDerivAt γ v 0 := by
    change HasDerivAt (φ ∘ fun t : ℝ ↦ t • vk) v 0
    simpa [vk] using hφ_deriv'.comp_hasDerivAt 0 hsmul_deriv
  have hs_eq := levelCoupling_eq_levelOpenDom_inter_preimage hk₀ hν (ω := ω) (y' := y') lam'
  have hσ'_mem : σ' ∈ levelOpenDom ω ν y' ∩ (F ⁻¹' {0}) := hs_eq ▸ hσ'
  have hF0 : F σ' = 0 := hσ'_mem.2
  have hγ0 : γ 0 = σ' := by
    simp [γ, φ, hF_at.implicitFunctionOfComplemented_apply_image hrange_top hker_comp]
  have h_open : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ levelOpenDom ω ν y' :=
    (hγ_deriv.continuousAt.tendsto).eventually
      ((isOpen_levelOpenDom ω ν y').mem_nhds (hγ0 ▸ hσ'_mem.1))
  have h_level : ∀ᶠ t in 𝓝 (0 : ℝ), F (γ t) = 0 := by
    have hmap := hF_at.map_implicitFunctionOfComplemented_eq hrange_top hker_comp
    have hsmul_t : Tendsto (fun t : ℝ ↦ t • vk) (𝓝 (0 : ℝ)) (𝓝 (0 : F'.ker)) := by
      simpa using hsmul_deriv.continuousAt.tendsto
    have htend : Tendsto (fun t : ℝ ↦ (F σ', t • vk)) (𝓝 (0 : ℝ)) (𝓝 (F σ', (0 : F'.ker))) :=
      tendsto_const_nhds.prodMk_nhds hsmul_t
    filter_upwards [htend.eventually hmap] with t ht
    simpa [γ, φ, hF0] using ht
  refine ⟨γ, hγ_deriv.differentiableAt, hγ0, hγ_deriv.deriv, ?_⟩
  filter_upwards [h_open, h_level] with t ht_open ht_zero
  rw [hs_eq]
  exact ⟨ht_open, ht_zero⟩

/-- Around any `y ∈ (𝒴₂ ∩ ℬ^d_{2k₀}) \ ℝν` in dimension `d > 3`, there exist an open
neighborhood `V` of `y` and a nonempty open interval `I` such that for every `y' ∈ V` and
`λ' ∈ I`, the level coupling set `C_{y', λ'}` is nonempty and carries a smooth
`(d - 3)`-manifold structure with smooth inclusion into `ℝ^d`, `y'`, `σ'`, and `ν` are
linearly independent at every `σ' ∈ C_{y', λ'}`, and the tangent cone at `σ'` equals
`(span {y', σ', ν})ᗮ` (`\label{th:C}`, `\label{eq:TC}`). -/
theorem exists_nhds_levelCoupling_isManifold {d : ℕ} (hd : 3 < d) {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν y : Euc d} (hν : ‖ν‖ = 1)
    (hy : y ∈ (regionYTwo k₀ ω ν ∩ Metric.ball 0 (2 * k₀)) \ (ℝ ∙ ν : Set (Euc d))) :
    ∃ V : Set (Euc d), ∃ I : Set ℝ, IsOpen V ∧ y ∈ V ∧ IsOpen I ∧ I.Nonempty ∧
      (∃ a b : ℝ, a < b ∧ I = Set.Ioo a b) ∧
      ∀ y' ∈ V, ∀ lam' ∈ I,
        (levelCoupling k₀ ω ν y' lam').Nonempty ∧
          (∃ C : ChartedSpace (Euc (d - 3)) (levelCoupling k₀ ω ν y' lam'), let := C
            IsManifold 𝓘(ℝ, Euc (d - 3)) ⊤ (levelCoupling k₀ ω ν y' lam') ∧
              ContMDiff 𝓘(ℝ, Euc (d - 3)) 𝓘(ℝ, Euc d) ⊤
                (Subtype.val : levelCoupling k₀ ω ν y' lam' → Euc d)) ∧
          ∀ σ' ∈ levelCoupling k₀ ω ν y' lam',
            LinearIndependent ℝ ![y', σ', ν] ∧
              tangentConeAt ℝ (levelCoupling k₀ ω ν y' lam') σ' =
                ((Submodule.span ℝ ({y', σ', ν} : Set (Euc d)))ᗮ : Set (Euc d)) := by
  have hy_Y2 : y ∈ regionYTwo k₀ ω ν := hy.1.1
  have hy_ball : ‖y‖ < 2 * k₀ := by simpa [Metric.mem_ball, dist_zero_right] using hy.1.2
  have hy_not_span : y ∉ (ℝ ∙ ν : Set (Euc d)) := hy.2
  obtain ⟨σ_y, hσ_y, hη_y, hσ_not_span⟩ :=
    exists_mem_level_notMem_span hd hk₀ hν hy_Y2 hy_ball
  have hlin_y : LinearIndependent ℝ ![y, σ_y, ν] :=
    linearIndependent_three_of_notMem_span hν hy_not_span hσ_not_span
  have hσ_norm : ‖σ_y‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ_y)
  have hη_norm : ‖σ_y + y‖ = k₀ := norm_eq_of_mem_hemisphere hη_y
  have hstrict_y : (⟪σ_y, ν⟫_ℝ + (1 / 2 : ℝ) * ⟪y, ν⟫_ℝ) ^ 2 <
      (k₀ ^ 2 - ‖y‖ ^ 2 / 4) * ‖νProj ν y‖ ^ 2 :=
    strict_cs_of_notMem_span hν hy_not_span hσ_norm hη_norm hσ_not_span
  let gap : Euc d × ℝ → ℝ := fun p ↦
    (p.2 + (1 / 2 : ℝ) * ⟪p.1, ν⟫_ℝ) ^ 2 - (k₀ ^ 2 - ‖p.1‖ ^ 2 / 4) * ‖νProj ν p.1‖ ^ 2
  have hy_ne : y ≠ 0 := fun h0 ↦ hy_not_span (h0 ▸ Submodule.zero_mem _)
  have hcont_νProj : ContinuousAt (νProj ν) y := by
    have hnorm_ne : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hy_ne)
    change ContinuousAt (fun p : Euc d ↦ ν - (⟪ν, p⟫_ℝ / ‖p‖ ^ 2) • p) y
    fun_prop (disch := exact hnorm_ne)
  have hcont_gap : ContinuousAt gap (y, ⟪σ_y, ν⟫_ℝ) := by
    have h1 : ContinuousAt (fun p : Euc d × ℝ ↦ (p.2 + (1 / 2 : ℝ) * ⟪p.1, ν⟫_ℝ) ^ 2)
        (y, ⟪σ_y, ν⟫_ℝ) := by
      fun_prop
    have h2 : ContinuousAt (fun p : Euc d × ℝ ↦ ‖νProj ν p.1‖ ^ 2) (y, ⟪σ_y, ν⟫_ℝ) :=
      (hcont_νProj.comp (continuousAt_fst : ContinuousAt Prod.fst (y, ⟪σ_y, ν⟫_ℝ))).norm.pow 2
    have h3 : ContinuousAt (fun p : Euc d × ℝ ↦ (k₀ ^ 2 - ‖p.1‖ ^ 2 / 4)) (y, ⟪σ_y, ν⟫_ℝ) :=
      continuousAt_const.sub (((continuous_norm.continuousAt.comp continuousAt_fst).pow 2).div_const
        4)
    exact h1.sub (h3.mul h2)
  have h_gap_nhds : ∀ᶠ p : Euc d × ℝ in 𝓝 (y, ⟪σ_y, ν⟫_ℝ), gap p < 0 :=
    hcont_gap.eventually (isOpen_Iio.mem_nhds (sub_neg.2 hstrict_y))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at h_gap_nhds
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := h_gap_nhds
  obtain ⟨V₂, hV₂_sub, hV₂_open, hyV₂⟩ := mem_nhds_iff.1 hP
  obtain ⟨δ₂, hδ₂_pos, hQ_sub⟩ := Metric.mem_nhds_iff.1 hQ
  obtain ⟨V₁, δ₁, hδ₁_pos, hV₁_open, hyV₁, h_nonempty⟩ :=
    exists_nhds_nonempty_levelCoupling (by omega) hk₀ hν hσ_y hη_y hlin_y
  let V : Set (Euc d) :=
    V₁ ∩ V₂ ∩ (Metric.ball 0 (2 * k₀) \ (ℝ ∙ ν : Set (Euc d)))
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  let I : Set ℝ := Set.Ioo (⟪σ_y, ν⟫_ℝ - δ) (⟪σ_y, ν⟫_ℝ + δ)
  have hV_open : IsOpen V :=
    (hV₁_open.inter hV₂_open).inter
      (Metric.isOpen_ball.sdiff
        (Submodule.isClosed_of_finiteDimensional (ℝ ∙ ν : Submodule ℝ (Euc d))))
  have hyV : y ∈ V := ⟨⟨hyV₁, hyV₂⟩, hy.1.2, hy_not_span⟩
  refine ⟨V, I, hV_open, hyV, isOpen_Ioo, Set.nonempty_Ioo.2 (by linarith),
    ⟨⟪σ_y, ν⟫_ℝ - δ, ⟪σ_y, ν⟫_ℝ + δ, by linarith, rfl⟩, fun y' hy' lam' hlam' ↦ ?_⟩
  have hlam'1 : lam' ∈ Set.Ioo (⟪σ_y, ν⟫_ℝ - δ₁) (⟪σ_y, ν⟫_ℝ + δ₁) :=
    ⟨by linarith [hlam'.1, min_le_left δ₁ δ₂], by linarith [hlam'.2, min_le_left δ₁ δ₂]⟩
  have hlam'_ball : lam' ∈ Metric.ball ⟪σ_y, ν⟫_ℝ δ₂ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hlam'.1, min_le_right δ₁ δ₂], by linarith [hlam'.2, min_le_right δ₁ δ₂]⟩
  have hne_y'lam' := h_nonempty y' hy'.1.1 lam' hlam'1
  have hgap_lt : gap (y', lam') < 0 := hPQ (hV₂_sub hy'.1.2) (hQ_sub hlam'_ball)
  have hy'_not_span : y' ∉ (ℝ ∙ ν : Set (Euc d)) := hy'.2.2
  have hy'_ne : y' ≠ 0 := fun h0 ↦ hy'_not_span (h0 ▸ Submodule.zero_mem _)
  have hlin_all : ∀ σ' ∈ levelCoupling k₀ ω ν y' lam', LinearIndependent ℝ ![y', σ', ν] := by
    intro σ' hσ'
    rw [mem_levelCoupling] at hσ'
    have hσ'1 : ‖σ'‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ'.1)
    have hσ'2 : ‖σ' + y'‖ = k₀ := norm_eq_of_mem_hemisphere hσ'.2.1
    have hstrict' : (⟪σ', ν⟫_ℝ + (1 / 2 : ℝ) * ⟪y', ν⟫_ℝ) ^ 2 <
        (k₀ ^ 2 - ‖y'‖ ^ 2 / 4) * ‖νProj ν y'‖ ^ 2 := by
      rw [hσ'.2.2]
      exact sub_neg.1 hgap_lt
    exact linearIndependent_three_of_notMem_span hν hy'_not_span
      (notMem_span_of_strict_cs hy'_ne hσ'1 hσ'2 hstrict')
  obtain ⟨hM, htc⟩ := isManifold_levelCoupling_of_forall_linearIndependent hd hk₀ hν hlin_all
  exact ⟨hne_y'lam', hM, fun σ' hσ' ↦ ⟨hlin_all σ' hσ', htc σ' hσ'⟩⟩

/-! ### Non-constancy on `C_{y', λ'}` from dense complex gradient (`\label{lem:gradb}`) -/

private lemma piProj_ne_zero_of_mem_sigmaTwo {d : ℕ} {k₀ : ℝ}
    {ω ν σ : Euc d} (hν : ‖ν‖ = 1) (hσ : σ ∈ sigmaTwo k₀ ω ν) :
    piProj σ ν ≠ 0 := by
  have hσω : 0 < ⟪σ, ω⟫_ℝ := (mem_hemisphere.1 hσ.1).2
  have hσHω : 0 < ⟪householderReflect ν σ, ω⟫_ℝ := (mem_hemisphere.1 hσ.2).2
  intro h0
  rw [piProj_def, sub_eq_zero] at h0
  have hc_ne : ⟪ν, σ⟫_ℝ / ‖σ‖ ^ 2 ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at h0
    rw [h0, norm_zero] at hν
    norm_num at hν
  have hσ_col : σ = (⟪ν, σ⟫_ℝ / ‖σ‖ ^ 2)⁻¹ • ν := by
    nth_rw 2 [h0]
    rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  have hH_neg : householderReflect ν σ = -σ := by
    nth_rw 1 [hσ_col]
    rw [householderReflect_smul, householderReflect_def, real_inner_self_eq_norm_sq, hν,
      one_pow, mul_one]
    have h_neg_ν : ν - (2 : ℝ) • ν = -ν := by module
    rw [h_neg_ν, smul_neg, ← hσ_col]
  rw [hH_neg, inner_neg_left] at hσHω
  linarith

private lemma linearIndependent_grad_sigma_nu {d : ℕ} {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν σ g : Euc d} (hν : ‖ν‖ = 1) (hσ : σ ∈ sigmaTwo k₀ ω ν)
    (hg_ortho : ⟪g, σ⟫_ℝ = 0) (hg_not : g ∉ (ℝ ∙ piProj σ ν : Set (Euc d))) :
    LinearIndependent ℝ ![g, σ, ν] := by
  have hσ_norm : ‖σ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
  have hpi_ne : piProj σ ν ≠ 0 := piProj_ne_zero_of_mem_sigmaTwo hν hσ
  have hpi_ortho : ⟪piProj σ ν, σ⟫_ℝ = 0 := inner_piProj_self σ ν
  have hν_eq : ν = piProj σ ν + (⟪ν, σ⟫_ℝ / ‖σ‖ ^ 2) • σ := by rw [piProj_def]; abel
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  change c 0 • g + c 1 • σ + c 2 • ν = 0 at hc
  have hc' : c 0 • g + c 2 • piProj σ ν + (c 1 + c 2 * (⟪ν, σ⟫_ℝ / ‖σ‖ ^ 2)) • σ = 0 := by
    calc
      c 0 • g + c 2 • piProj σ ν + (c 1 + c 2 * (⟪ν, σ⟫_ℝ / ‖σ‖ ^ 2)) • σ
          = c 0 • g + c 1 • σ + c 2 • (piProj σ ν + (⟪ν, σ⟫_ℝ / ‖σ‖ ^ 2) • σ) := by module
      _ = c 0 • g + c 1 • σ + c 2 • ν := by rw [← hν_eq]
      _ = 0 := hc
  have hdot := congrArg (fun x : Euc d ↦ ⟪x, σ⟫_ℝ) hc'
  simp only [inner_add_left, real_inner_smul_left, hg_ortho, hpi_ortho, mul_zero, add_zero,
    zero_add, real_inner_self_eq_norm_sq, hσ_norm, inner_zero_left] at hdot
  have hmid_zero : c 1 + c 2 * (⟪ν, σ⟫_ℝ / k₀ ^ 2) = 0 :=
    (mul_eq_zero.1 hdot).resolve_right (pow_ne_zero 2 hk₀.ne')
  rw [hσ_norm, hmid_zero, zero_smul, add_zero] at hc'
  have hc0 : c 0 = 0 := by
    by_contra hne
    apply hg_not
    have hg_eq : g = (-(c 2 / c 0)) • piProj σ ν := by
      have h1 : c 0 • g = (-c 2) • piProj σ ν := by
        apply eq_of_sub_eq_zero
        calc
          c 0 • g - (-c 2) • piProj σ ν = c 0 • g + c 2 • piProj σ ν := by module
          _ = 0 := hc'
      calc
        g = (c 0)⁻¹ • (c 0 • g) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = (c 0)⁻¹ • ((-c 2) • piProj σ ν) := by rw [h1]
        _ = (-(c 2 / c 0)) • piProj σ ν := by rw [smul_smul]; ring_nf
    exact Submodule.mem_span_singleton.2 ⟨-(c 2 / c 0), hg_eq.symm⟩
  have hc2 : c 2 = 0 := by
    rw [hc0, zero_smul, zero_add] at hc'
    exact (smul_eq_zero.1 hc').resolve_right hpi_ne
  have hc1 : c 1 = 0 := by rw [hc2, zero_mul, add_zero] at hmid_zero; exact hmid_zero
  intro i
  fin_cases i <;> assumption

private lemma exists_mem_hemisphere_near_notMem_submodule {d : ℕ} {k₀ : ℝ} (hk₀ : 0 < k₀)
    {M : Submodule ℝ (Euc d)} (hM : M ≠ ⊤) {η : Euc d}
    (hη : η ∈ hemisphere k₀ (stdLastBasis d)) {O : Set (Euc d)} (hO_open : IsOpen O)
    (hηO : η ∈ O) :
    ∃ η' ∈ hemisphere k₀ (stdLastBasis d), η' ∈ O ∧ η' ∉ M := by
  by_cases hηM : η ∉ M
  · exact ⟨η, hη, hηO, hηM⟩
  · push Not at hηM
    obtain ⟨z, hz⟩ : ∃ z : Euc d, z ∉ M := by
      by_contra h; push Not at h; exact hM (eq_top_iff.2 fun w _ ↦ h w)
    have hη_norm : ‖η‖ = k₀ := norm_eq_of_mem_hemisphere hη
    have hηe : 0 < ⟪η, stdLastBasis d⟫_ℝ := (mem_hemisphere.1 hη).2
    let uRaw : Euc d := z - (⟪z, η⟫_ℝ / k₀ ^ 2) • η
    have huRaw_not : uRaw ∉ M := by
      intro hmem
      apply hz
      have : z = uRaw + (⟪z, η⟫_ℝ / k₀ ^ 2) • η := by dsimp only [uRaw]; abel
      rw [this]
      exact M.add_mem hmem (M.smul_mem _ hηM)
    have huRaw_ne : uRaw ≠ 0 := fun h0 ↦ huRaw_not (h0 ▸ M.zero_mem)
    have huRaw_ortho : ⟪uRaw, η⟫_ℝ = 0 := by
      dsimp only [uRaw]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hη_norm,
        div_mul_cancel₀ _ (pow_ne_zero 2 hk₀.ne'), sub_self]
    let u : Euc d := (1 / ‖uRaw‖) • uRaw
    have hu_not : u ∉ M := by
      intro hmem
      apply huRaw_not
      have : uRaw = ‖uRaw‖ • u := by
        dsimp only [u]
        rw [smul_smul, mul_one_div, div_self (norm_ne_zero_iff.2 huRaw_ne), one_smul]
      rw [this]
      exact M.smul_mem _ hmem
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 (norm_nonneg uRaw)),
        one_div_mul_cancel (norm_ne_zero_iff.2 huRaw_ne)]
    have hu_ortho : ⟪u, η⟫_ℝ = 0 := by
      dsimp only [u]
      rw [real_inner_smul_left, huRaw_ortho, mul_zero]
    let δ : ℝ → Euc d := fun t ↦ (Real.cos t) • η + (k₀ * Real.sin t) • u
    have hcont_δ : Continuous δ :=
      ((Real.continuous_cos).smul continuous_const).add
        ((continuous_const.mul Real.continuous_sin).smul continuous_const)
    have hδ0 : δ 0 = η := by simp [δ]
    have h_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), δ t ∈ O ∧ 0 < ⟪δ t, stdLastBasis d⟫_ℝ :=
      (hcont_δ.continuousAt.eventually (hO_open.mem_nhds (by simpa [hδ0] using hηO))).and
        ((hcont_δ.continuousAt.inner continuousAt_const).eventually
          ((isOpen_lt continuous_const continuous_id).mem_nhds (by simpa [hδ0] using hηe)))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 h_nhds
    let t : ℝ := min (r / 2) (Real.pi / 4)
    have ht_pos : 0 < t := lt_min (half_pos hr_pos) (by positivity)
    have ht_lt_r : t < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
    have ht_lt_pi : t < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
    obtain ⟨hδO, hδe⟩ := hr_sub (Metric.mem_ball.2
      (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt_r))
    have hδ_norm : ‖δ t‖ = k₀ := by
      have hortho : ⟪(Real.cos t) • η, (k₀ * Real.sin t) • u⟫_ℝ = 0 := by
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, hu_ortho, mul_zero,
          mul_zero]
      have hsq : ‖δ t‖ ^ 2 = k₀ ^ 2 := by
        rw [norm_add_sq_real, hortho, mul_zero, add_zero, norm_smul, norm_smul, hη_norm, hu_norm,
          mul_one, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, mul_pow]
        calc
          Real.cos t ^ 2 * k₀ ^ 2 + k₀ ^ 2 * Real.sin t ^ 2
              = k₀ ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
          _ = k₀ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      exact (sq_eq_sq₀ (norm_nonneg _) hk₀.le).1 hsq
    refine ⟨δ t, mem_hemisphere.2 ⟨hδ_norm, hδe⟩, hδO, ?_⟩
    intro hmem
    have hsin_ne : k₀ * Real.sin t ≠ 0 :=
      (mul_pos hk₀ (Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt_pi)).ne'
    apply hu_not
    have hsub_mem : (k₀ * Real.sin t) • u ∈ M := by
      have : (k₀ * Real.sin t) • u = δ t - (Real.cos t) • η := by dsimp only [δ]; abel
      rw [this]
      exact M.sub_mem hmem (M.smul_mem _ hηM)
    have : u = (k₀ * Real.sin t)⁻¹ • ((k₀ * Real.sin t) • u) := by
      rw [smul_smul, inv_mul_cancel₀ hsin_ne, one_smul]
    rw [this]
    exact M.smul_mem _ hsub_mem

private lemma exists_not_constOn_of_grad_not_mem_span {d : ℕ} {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν y' σ' : Euc d} (hν : ‖ν‖ = 1) {lam' : ℝ} {b : Euc d → ℂ}
    (hσ'_level : σ' ∈ levelCoupling k₀ ω ν y' lam')
    (hlin_y' : LinearIndependent ℝ ![y', σ', ν])
    (hlin_grad : ∃ bPart : Euc d → ℝ,
      (bPart = (fun x ↦ (b x).re) ∨ bPart = (fun x ↦ (b x).im)) ∧
        DifferentiableAt ℝ bPart σ' ∧ LinearIndependent ℝ ![gradient bPart σ', σ', ν] ∧
        y' ∉ Submodule.span ℝ ({gradient bPart σ', σ', ν} : Set (Euc d))) :
    ∃ σ₁ ∈ levelCoupling k₀ ω ν y' lam',
      ∃ σ₂ ∈ levelCoupling k₀ ω ν y' lam', b σ₁ ≠ b σ₂ := by
  obtain ⟨bPart, hbPart_eq, hbPart_diff, hlin_g, hy'_not_M⟩ := hlin_grad
  let M : Submodule ℝ (Euc d) := Submodule.span ℝ ({gradient bPart σ', σ', ν} : Set (Euc d))
  have hgrad_not_span : gradient bPart σ' ∉ Submodule.span ℝ ({y', σ', ν} : Set (Euc d)) := by
    intro hmem
    rw [span_triple_eq_range, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    rw [Fin.sum_univ_three] at hc
    change c 0 • y' + c 1 • σ' + c 2 • ν = gradient bPart σ' at hc
    have hc0 : c 0 ≠ 0 := by
      intro h0
      rw [h0, zero_smul, zero_add] at hc
      have hdep : ∑ i : Fin 3, ![-1, c 1, c 2] i • ![gradient bPart σ', σ', ν] i = 0 := by
        rw [Fin.sum_univ_three]
        change (-1 : ℝ) • gradient bPart σ' + c 1 • σ' + c 2 • ν = 0
        rw [← hc]
        module
      have hzero : ![-1, c 1, c 2] 0 = 0 :=
        (Fintype.linearIndependent_iff.1 hlin_g) ![-1, c 1, c 2] hdep 0
      norm_num at hzero
    apply hy'_not_M
    have hy'_eq :
        y' = (c 0)⁻¹ • gradient bPart σ' + (-(c 1 / c 0)) • σ' + (-(c 2 / c 0)) • ν := by
      have h1 : c 0 • y' = gradient bPart σ' + (-c 1) • σ' + (-c 2) • ν := by
        apply eq_of_sub_eq_zero
        calc
          c 0 • y' - (gradient bPart σ' + (-c 1) • σ' + (-c 2) • ν)
              = (c 0 • y' + c 1 • σ' + c 2 • ν) - gradient bPart σ' := by module
          _ = 0 := sub_eq_zero.2 hc
      calc
        y' = (c 0)⁻¹ • (c 0 • y') := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
        _ = (c 0)⁻¹ • (gradient bPart σ' + (-c 1) • σ' + (-c 2) • ν) := by rw [h1]
        _ = (c 0)⁻¹ • gradient bPart σ' + (-(c 1 / c 0)) • σ' + (-(c 2 / c 0)) • ν := by
            rw [div_eq_inv_mul, div_eq_inv_mul]; module
    rw [hy'_eq]
    exact M.add_mem
      (M.add_mem (M.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _)))
        (M.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
      (M.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
  let S : Submodule ℝ (Euc d) := Submodule.span ℝ ({y', σ', ν} : Set (Euc d))
  let v : Euc d := gradient bPart σ' - S.starProjection (gradient bPart σ')
  have hv_mem : v ∈ Sᗮ := S.sub_starProjection_mem_orthogonal (gradient bPart σ')
  have hv_ne : v ≠ 0 := by
    intro h0
    apply hgrad_not_span
    rw [sub_eq_zero.1 h0]
    exact Submodule.coe_mem _
  have hv_inner : ⟪gradient bPart σ', v⟫_ℝ ≠ 0 := by
    have hproj_ortho : ⟪S.starProjection (gradient bPart σ'), v⟫_ℝ = 0 :=
      hv_mem _ (Submodule.coe_mem _)
    have hdecomp : gradient bPart σ' = v + S.starProjection (gradient bPart σ') := by
      dsimp only [v]; abel
    have hval : ⟪gradient bPart σ', v⟫_ℝ = ‖v‖ ^ 2 := by
      conv_lhs => lhs; rw [hdecomp]
      rw [inner_add_left, hproj_ortho, add_zero, real_inner_self_eq_norm_sq]
    rw [hval]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hv_ne)
  obtain ⟨γ, hγ_diff, hγ0, hγ_deriv, hγ_mem⟩ :=
    exists_curve_in_levelCoupling_with_deriv hk₀ hν hσ'_level hlin_y' hv_mem
  have hcomp_deriv : HasDerivAt (bPart ∘ γ) ⟪gradient bPart σ', v⟫_ℝ 0 := by
    have hcomp := (hγ0 ▸ hbPart_diff.hasFDerivAt).comp_hasDerivAt 0 hγ_diff.hasDerivAt
    simpa [hγ0, hγ_deriv, inner_gradient_left] using hcomp
  have h_not_const : ¬ ∀ σ ∈ levelCoupling k₀ ω ν y' lam', b σ = b σ' := by
    intro hconst
    have hev : (bPart ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ bPart σ' := by
      filter_upwards [hγ_mem] with t ht
      rcases hbPart_eq with rfl | rfl
      · exact congrArg Complex.re (hconst (γ t) ht)
      · exact congrArg Complex.im (hconst (γ t) ht)
    have hderiv0 : deriv (bPart ∘ γ) 0 = 0 := by
      rw [hev.deriv_eq, deriv_const]
    exact hv_inner (hcomp_deriv.deriv.symm.trans hderiv0)
  push Not at h_not_const
  obtain ⟨σ₁, hσ₁, hb_ne⟩ := h_not_const
  exact ⟨σ₁, hσ₁, σ', hσ'_level, hb_ne⟩

/-- In dimension `d > 3`, if `b` is radially constant on `Σ₂`, `C¹` on `Σ_{2,χ}`, and satisfies
the density condition `Σ₂ ⊆ closure {σ ∈ Σ₂ | ∇b(σ) ∉ ℂ π_σ ν}`, then every nonempty relatively
open subset `U ⊆ 𝒴₂` contains a point `y'` at which `b` is non-constant on some level coupling set
`C_{y', λ'}` (`\label{lem:gradb}`). -/
theorem exists_not_constOn_levelCoupling_of_dense_complexGrad {d : ℕ} (hd : 3 < d)
    {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν : Euc d} (hν : ‖ν‖ = 1) {χ : ℝ} (hχ₀ : 0 < χ)
    (hχ₁ : χ < 1) {b : Euc d → ℂ} (hb_rad : IsRadialOnSigmaTwo k₀ ω ν χ b)
    (hb_diff : ContDiffOn ℝ 1 b (sigmaTwoNbhd k₀ ω ν χ))
    (hb_dense : sigmaTwo k₀ ω ν ⊆
      closure {σ ∈ sigmaTwo k₀ ω ν |
        complexGrad b σ ∉
          (Submodule.span ℂ {complexOfRealVec d (piProj σ ν)} :
            Set (EuclideanSpace ℂ (Fin d)))})
    {U : Set (Euc d)} (hU_sub : U ⊆ regionYTwo k₀ ω ν)
    (hU_open : IsOpen ((Subtype.val : regionYTwo k₀ ω ν → Euc d) ⁻¹' U))
    (hU_ne : U.Nonempty) :
    ∃ y' ∈ U, ∃ lam' : ℝ,
      ∃ σ₁ ∈ levelCoupling k₀ ω ν y' lam',
        ∃ σ₂ ∈ levelCoupling k₀ ω ν y' lam', b σ₁ ≠ b σ₂ := by
  rw [isOpen_induced_iff] at hU_open
  obtain ⟨W, hW_open, hW_eq⟩ := hU_open
  have hWU : W ∩ regionYTwo k₀ ω ν = U := by
    ext x
    constructor
    · rintro ⟨hxW, hxY⟩
      have hx_pre : (⟨x, hxY⟩ : regionYTwo k₀ ω ν) ∈
          (Subtype.val : regionYTwo k₀ ω ν → Euc d) ⁻¹' W := hxW
      rwa [hW_eq] at hx_pre
    · intro hxU
      have hxY : x ∈ regionYTwo k₀ ω ν := hU_sub hxU
      have hx_pre : (⟨x, hxY⟩ : regionYTwo k₀ ω ν) ∈
          (Subtype.val : regionYTwo k₀ ω ν → Euc d) ⁻¹' U := hxU
      rw [← hW_eq] at hx_pre
      exact ⟨hx_pre, hxY⟩
  obtain ⟨y₀, hy₀⟩ := hU_ne
  have hy₀W : y₀ ∈ W := (hWU ▸ hy₀).1
  have hy₀_clos :
      y₀ ∈ closure ((regionYTwo k₀ ω ν ∩ Metric.ball 0 (2 * k₀)) \ (ℝ ∙ ν : Set (Euc d))) :=
    dense_regionYTwo_inter_ball_sdiff_span (by omega : 2 ≤ d) hk₀ hν (hU_sub hy₀)
  obtain ⟨y, hyW, hy_good⟩ := mem_closure_iff.1 hy₀_clos W hW_open hy₀W
  obtain ⟨V₀, I, hV₀_open, hyV₀, hI_open, hI_ne, _, hthC⟩ :=
    exists_nhds_levelCoupling_isManifold hd hk₀ hν hy_good
  let V : Set (Euc d) := V₀ ∩ W
  have hV_open : IsOpen V := hV₀_open.inter hW_open
  have hyV : y ∈ V := ⟨hyV₀, hyW⟩
  obtain ⟨lam₀, hlam₀⟩ := hI_ne
  obtain ⟨σ_y, hσ_y⟩ := (hthC y hyV₀ lam₀ hlam₀).1
  rw [mem_levelCoupling] at hσ_y
  let η : Euc d := σ_y + y
  have hη : η ∈ hemisphere k₀ (stdLastBasis d) := hσ_y.2.1
  let W_σ : Set (Euc d) := {s | η - s ∈ V ∧ ⟪s, ν⟫_ℝ ∈ I}
  have hW_σ_open : IsOpen W_σ :=
    (hV_open.preimage (continuous_const.sub continuous_id)).inter
      (hI_open.preimage (continuous_id.inner continuous_const))
  have hσ_y_W : σ_y ∈ W_σ := ⟨by simpa [η] using hyV, by simpa only [hσ_y.2.2] using hlam₀⟩
  obtain ⟨σ', ⟨hησ'_V, hlam'_I⟩, hσ'_sig, hσ'_grad⟩ :=
    mem_closure_iff.1 (hb_dense hσ_y.1) W_σ hW_σ_open hσ_y_W
  let lam' : ℝ := ⟪σ', ν⟫_ℝ
  have hb_at : DifferentiableAt ℝ b σ' :=
    (hb_diff.contDiffAt ((isOpen_sigmaTwoNbhd hk₀ hν hχ₁).mem_nhds
      (subset_sigmaTwoNbhd hχ₀ hσ'_sig))).differentiableAt one_ne_zero
  have hfd_self : fderiv ℝ b σ' σ' = 0 :=
    fderiv_apply_self_eq_zero_of_isRadialOnSigmaTwo hb_rad hχ₀ hσ'_sig hb_at
  obtain ⟨hgrad_re_ortho, hgrad_im_ortho⟩ :=
    gradient_re_im_inner_eq_zero_of_fderiv hb_at hfd_self
  have hgrad_not : gradient (fun x ↦ (b x).re) σ' ∉ (ℝ ∙ piProj σ' ν : Set (Euc d)) ∨
      gradient (fun x ↦ (b x).im) σ' ∉ (ℝ ∙ piProj σ' ν : Set (Euc d)) := by
    simp only [SetLike.mem_coe, complexGrad_mem_span_iff, not_and_or] at hσ'_grad
    exact hσ'_grad
  obtain ⟨bPart, hbPart_eq, hbPart_diff, hbPart_ortho, hbPart_not⟩ :
      ∃ bPart : Euc d → ℝ,
        (bPart = (fun x ↦ (b x).re) ∨ bPart = (fun x ↦ (b x).im)) ∧
          DifferentiableAt ℝ bPart σ' ∧ ⟪gradient bPart σ', σ'⟫_ℝ = 0 ∧
          gradient bPart σ' ∉ (ℝ ∙ piProj σ' ν : Set (Euc d)) := by
    rcases hgrad_not with hre | him
    · exact ⟨fun x ↦ (b x).re, Or.inl rfl, (differentiableAt_re_and_im_of_complex hb_at).1,
        hgrad_re_ortho, hre⟩
    · exact ⟨fun x ↦ (b x).im, Or.inr rfl, (differentiableAt_re_and_im_of_complex hb_at).2,
        hgrad_im_ortho, him⟩
  have hlin_grad : LinearIndependent ℝ ![gradient bPart σ', σ', ν] :=
    linearIndependent_grad_sigma_nu hk₀ hν hσ'_sig hbPart_ortho hbPart_not
  let M : Submodule ℝ (Euc d) := Submodule.span ℝ ({gradient bPart σ', σ', ν} : Set (Euc d))
  have hM_ne_top : M ≠ ⊤ := span_triple_ne_top hd (gradient bPart σ') σ' ν
  let O : Set (Euc d) := {z | z - σ' ∈ V}
  have hO_open : IsOpen O := hV_open.preimage (continuous_id.sub continuous_const)
  obtain ⟨η', hη', hη'O, hη'M⟩ :=
    exists_mem_hemisphere_near_notMem_submodule hk₀ hM_ne_top hη hO_open hησ'_V
  let y' : Euc d := η' - σ'
  have hy'_V : y' ∈ V := hη'O
  have hσ'_level : σ' ∈ levelCoupling k₀ ω ν y' lam' :=
    mem_levelCoupling.2 ⟨hσ'_sig, by simpa [y'] using hη', rfl⟩
  have hy'_Y2 : y' ∈ regionYTwo k₀ ω ν := mem_regionYTwo.2 ⟨η', hη', σ', hσ'_sig, rfl⟩
  have hy'_U : y' ∈ U := hWU ▸ ⟨hy'_V.2, hy'_Y2⟩
  have hy'_not_M : y' ∉ M := by
    intro hmem
    apply hη'M
    have : η' = y' + σ' := by dsimp only [y']; abel
    rw [this]
    exact M.add_mem hmem (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hlin_y' : LinearIndependent ℝ ![y', σ', ν] :=
    ((hthC y' hy'_V.1 lam' hlam'_I).2.2 σ' hσ'_level).1
  obtain ⟨σ₁, hσ₁, σ₂, hσ₂, hb_ne⟩ :=
    exists_not_constOn_of_grad_not_mem_span hk₀ hν hσ'_level hlin_y'
      ⟨bPart, hbPart_eq, hbPart_diff, hlin_grad, hy'_not_M⟩
  exact ⟨y', hy'_U, lam', σ₁, hσ₁, σ₂, hσ₂, hb_ne⟩

/-- Ambient-open form of `exists_not_constOn_levelCoupling_of_dense_complexGrad`: if `W ⊆ ℝ^d` is
open and meets `𝒴₂`, there exist `y' ∈ W ∩ 𝒴₂` and `λ' ∈ ℝ` such that `b` is non-constant on
`C_{y', λ'}` (`\label{lem:gradb}`). -/
theorem exists_not_constOn_levelCoupling_of_isOpen {d : ℕ} (hd : 3 < d)
    {k₀ : ℝ} (hk₀ : 0 < k₀) {ω ν : Euc d} (hν : ‖ν‖ = 1) {χ : ℝ} (hχ₀ : 0 < χ)
    (hχ₁ : χ < 1) {b : Euc d → ℂ} (hb_rad : IsRadialOnSigmaTwo k₀ ω ν χ b)
    (hb_diff : ContDiffOn ℝ 1 b (sigmaTwoNbhd k₀ ω ν χ))
    (hb_dense : sigmaTwo k₀ ω ν ⊆
      closure {σ ∈ sigmaTwo k₀ ω ν |
        complexGrad b σ ∉
          (Submodule.span ℂ {complexOfRealVec d (piProj σ ν)} :
            Set (EuclideanSpace ℂ (Fin d)))})
    {W : Set (Euc d)} (hW_open : IsOpen W) (hW_ne : (W ∩ regionYTwo k₀ ω ν).Nonempty) :
    ∃ y' ∈ W ∩ regionYTwo k₀ ω ν, ∃ lam' : ℝ,
      ∃ σ₁ ∈ levelCoupling k₀ ω ν y' lam',
        ∃ σ₂ ∈ levelCoupling k₀ ω ν y' lam', b σ₁ ≠ b σ₂ := by
  have hpre : (Subtype.val : regionYTwo k₀ ω ν → Euc d) ⁻¹' (W ∩ regionYTwo k₀ ω ν) =
      (Subtype.val : regionYTwo k₀ ω ν → Euc d) ⁻¹' W := by
    ext x
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, x.2⟩⟩
  exact exists_not_constOn_levelCoupling_of_dense_complexGrad hd hk₀ hν hχ₀ hχ₁ hb_rad hb_diff
    hb_dense Set.inter_subset_right (hpre ▸ hW_open.preimage continuous_subtype_val) hW_ne

/-! ### Higher-dimensional uniqueness theorem (`\label{thm:uq2}`) -/

/-- Uniqueness in dimension `d > 3` (`\label{thm:uq2}`): if `b` is radially constant on `Σ₂`, `C¹`
on `Σ_{2,χ}`, and satisfies `Σ₂ ⊆ closure {σ ∈ Σ₂ | ∇b(σ) ∉ ℂ π_σ ν}`, then every continuous
solution `g` of the homogeneous Fourier diffraction system vanishes identically on `𝒴₁ ∪ 𝒴₂`.
Notice that `NonvanishingOnSigmaTwoNbhd` is omitted because `eq_zero_of_not_constOn_levelCoupling`
uses `b σ₁ ≠ b σ₂` directly without dividing. -/
theorem eq_zero_on_union_higher {d : ℕ} (hd : 3 < d) {k₀ : ℝ} (hk₀ : 0 < k₀)
    {ω ν : Euc d} (hν : ‖ν‖ = 1) {χ : ℝ} (hχ₀ : 0 < χ) (hχ₁ : χ < 1)
    {b g : Euc d → ℂ} (hb_rad : IsRadialOnSigmaTwo k₀ ω ν χ b)
    (hb_diff : ContDiffOn ℝ 1 b (sigmaTwoNbhd k₀ ω ν χ))
    (hb_dense : sigmaTwo k₀ ω ν ⊆
      closure {σ ∈ sigmaTwo k₀ ω ν |
        complexGrad b σ ∉
          (Submodule.span ℂ {complexOfRealVec d (piProj σ ν)} :
            Set (EuclideanSpace ℂ (Fin d)))})
    (hg_cont : Continuous g) (hg_sol : IsHomSolution k₀ ω ν b g) :
    ∀ y ∈ regionYOne k₀ ω ν ∪ regionYTwo k₀ ω ν, g y = 0 := by
  intro y hy
  rcases hy with hy1 | hy2
  · exact eq_zero_on_regionYOne_of_isHomSolution hg_sol y hy1
  · by_contra hne
    let W : Set (Euc d) := {z | g z ≠ 0}
    have hW_open : IsOpen W := isOpen_compl_singleton.preimage hg_cont
    have hW_ne : (W ∩ regionYTwo k₀ ω ν).Nonempty := ⟨y, hne, hy2⟩
    obtain ⟨y', hy', lam', σ₁, hσ₁, σ₂, hσ₂, hb_ne⟩ :=
      exists_not_constOn_levelCoupling_of_isOpen hd hk₀ hν hχ₀ hχ₁ hb_rad hb_diff hb_dense
        hW_open hW_ne
    exact hy'.1 (eq_zero_of_exists_levelCoupling_ne hg_sol ⟨σ₁, hσ₁, σ₂, hσ₂, hb_ne⟩)

end Papers.arxiv_2602_17344

end
