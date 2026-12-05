module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Normalized Orbit Frames and
   Essential Spectrum, II", arXiv:2610.19545, https://arxiv.org/abs/2610.19545. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19545.NormalizedOrbit

import Papers.arxiv_2610_19545.MonotoneSufficiency
import Mathlib.Analysis.PSeries

/-!
# Main Characterization of Normalized Orbit Frames (`arXiv:2610.19545v1`, Section 4)

Formalization of the uniform-`Q(ε)` normalized orbit frame theorem for arbitrary prescribed radii
`0 < r_j < 1` tending to `1`, the complete iff characterization, and an
intended-domain harmonic-defect witness from James Tian, *Normalized Orbit Frames and Essential
Spectrum, II* (`arXiv:2610.19545v1`, `orbit2.tex`), proved under
standard Lean axioms together with the Bownik–Londner Riesz selector megatheorem
`InnerProductSpace.bownikLondner_selector`.

## Main declarations

* `Papers.arxiv_2610_19545.thm_4_3_uniform`: uniform-`Q(ε)` normalized orbit frame construction
  for arbitrary sequences `0 < r_j < 1` tending to `1` with `∑ (1 - r_j²) = ∞`.
* `Papers.arxiv_2610_19545.thm_4_3`: main equivalence `(1) ↔ (2)` and quantitative
  `(Q(1 - ε), Q(1 + ε))` frame-bound theorem.
* `Papers.arxiv_2610_19545.exists_normalizedOrbit_frame_harmonic`: intended-domain witness
  `r_j = 1 - 1 / (j + 2)` realizing all hypotheses and conclusions of `thm_4_3` at `ε = 1 / 2`.

## Source correspondence

* `orbit2.tex`, lines 811–834 and 944–947: undoing the
  monotone coordinate permutation (`thm_4_3_uniform`) and combining sufficiency with
  `thm_4_3_diverges_of_isHilbertFrame` (`thm_4_3`).

## Formalization Notes

None.
-/

public section

open Filter Topology InnerProductSpace
open scoped InnerProductSpace ENNReal lp

namespace Papers.arxiv_2610_19545

section MainTheorem

private lemma diagonalCLM_apply_single_one (d : lp (fun _ : ℕ ↦ ℂ) ⊤) (j : ℕ) :
    lp.diagonalCLM (p := 2) d (lp.single 2 j 1) = d j • lp.single 2 j 1 := by
  ext i
  rw [lp.diagonalCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- For every `ε ∈ (0, 1)`, there exists a positive integer `Q` depending only on `ε` such that
for every sequence `r : ℕ → ℝ` in `(0, 1)` converging to `1` with divergent defect series
`¬ Summable (fun j ↦ 1 - r j ^ 2)`, there exist a normal operator `T` on `ℓ²(ℕ, ℂ)`, eigenvalues
`lam : ℕ → ℂ` with `‖lam j‖ = r j` and `T (lp.single 2 j 1) = lam j • lp.single 2 j 1`, and a
unit vector `g` with non-vanishing iterates `(T ^ n) g ≠ 0` such that `normalizedOrbit T g` is a
Hilbert frame with bounds `Q * (1 - ε)` and `Q * (1 + ε)`. -/
theorem thm_4_3_uniform {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ Q : ℕ, 0 < Q ∧
      ∀ {r : ℕ → ℝ}, (∀ j, 0 < r j) → (∀ j, r j < 1) → Tendsto r atTop (𝓝 1) →
        ¬ Summable (fun j ↦ 1 - r j ^ 2) →
        ∃ (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
          (lam : ℕ → ℂ) (g : lp (fun _ : ℕ ↦ ℂ) 2),
          (∀ j, ‖lam j‖ = r j) ∧ IsStarNormal T ∧
          (∀ j : ℕ, T (lp.single 2 j 1) = lam j • lp.single 2 j 1) ∧
          ‖g‖ = 1 ∧ (∀ n : ℕ, (T ^ n) g ≠ 0) ∧
          IsHilbertFrame ℂ (normalizedOrbit T g)
            ((Q : ℝ) * (1 - ε)) ((Q : ℝ) * (1 + ε)) := by
  obtain ⟨Q, hQ, hmono⟩ := exists_normalizedOrbit_frame_of_monotone hε₀ hε₁
  refine ⟨Q, hQ, fun {r} hr_pos hr_lt hr_lim hr_div ↦ ?_⟩
  obtain ⟨σ, hσ_mono⟩ := monotone_reindex_equiv hr_lt hr_lim
  have hσ_atTop : Tendsto σ atTop atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact σ.injective.tendsto_cofinite
  have hr'_pos : ∀ j : ℕ, 0 < (r ∘ σ) j := fun j ↦ hr_pos (σ j)
  have hr'_lt : ∀ j : ℕ, (r ∘ σ) j < 1 := fun j ↦ hr_lt (σ j)
  have hr'_lim : Tendsto (r ∘ σ) atTop (𝓝 1) := hr_lim.comp hσ_atTop
  have hr'_div : ¬ Summable (fun j ↦ 1 - (r ∘ σ) j ^ 2) := fun hs ↦
    hr_div (σ.summable_iff.mp hs)
  obtain ⟨T', lam', g', hlam'_norm, _hT'_norm, hT'_single, hg'_norm, hiter'_ne, hframe'⟩ :=
    hmono hr'_pos hr'_lt hσ_mono hr'_lim hr'_div
  let d' : lp (fun _ : ℕ ↦ ℂ) ⊤ := ⟨lam', memℓp_infty ⟨1, by
    rintro y ⟨j, rfl⟩
    change ‖lam' j‖ ≤ 1
    rw [hlam'_norm j]
    exact (hr'_lt j).le⟩⟩
  have hT'_eq : T' = lp.diagonalCLM (p := 2) d' :=
    eq_diagonalCLM_of_apply_single (d := d') hT'_single
  let lam : ℕ → ℂ := fun j ↦ lam' (σ.symm j)
  have hlam_norm : ∀ j : ℕ, ‖lam j‖ = r j := fun j ↦ by
    dsimp [lam]
    rw [hlam'_norm (σ.symm j), Function.comp_apply, σ.apply_symm_apply]
  let d : lp (fun _ : ℕ ↦ ℂ) ⊤ := ⟨lam, memℓp_infty ⟨1, by
    rintro y ⟨j, rfl⟩
    change ‖lam j‖ ≤ 1
    rw [hlam_norm j]
    exact (hr_lt j).le⟩⟩
  let T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := lp.diagonalCLM (p := 2) d
  have hT_single : ∀ j : ℕ, T (lp.single 2 j 1) = lam j • lp.single 2 j 1 :=
    diagonalCLM_apply_single_one d
  let U : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := lpPermLinearIsometryEquiv σ
  have hconj : ∀ y : lp (fun _ : ℕ ↦ ℂ) 2, T (U y) = U (T' y) := by
    intro y
    ext j
    rw [hT'_eq]
    simp [T, U, lp.diagonalCLM_apply, d, d', lam]
  let g : lp (fun _ : ℕ ↦ ℂ) 2 := U g'
  have hg_norm : ‖g‖ = 1 := by
    dsimp [g]
    rw [U.norm_map, hg'_norm]
  have hpow : ∀ n : ℕ, (T ^ n) g = U ((T' ^ n) g') := by
    intro n
    induction n with
    | zero => simp [g]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih, hconj]
  have hiter_ne : ∀ n : ℕ, (T ^ n) g ≠ 0 := fun n hzero ↦ by
    rw [hpow n] at hzero
    exact hiter'_ne n (U.injective (hzero.trans (map_zero U).symm))
  have horbit_eq : normalizedOrbit T g = fun n ↦ U (normalizedOrbit T' g' n) :=
    funext (normalizedOrbit_map_linearIsometryEquiv hconj g')
  have hframe : IsHilbertFrame ℂ (normalizedOrbit T g)
      ((Q : ℝ) * (1 - ε)) ((Q : ℝ) * (1 + ε)) := by
    rw [horbit_eq]
    exact (isHilbertFrame_map_linearIsometryEquiv_iff U).mpr hframe'
  exact ⟨T, lam, g, hlam_norm, isStarNormal_diagonalCLM d, hT_single, hg_norm, hiter_ne, hframe⟩

/-- For any sequence `r : ℕ → ℝ` in `(0, 1)` converging to `1`, the existence of eigenvalues
`lam : ℕ → ℂ` with `‖lam j‖ = r j`, a normal operator `T` on `ℓ²(ℕ, ℂ)` acting diagonally on the
standard coordinate vectors via `T (lp.single 2 j 1) = lam j • lp.single 2 j 1`, and a vector
`g ∈ ℓ²(ℕ, ℂ)` whose normalized orbit `normalizedOrbit T g` forms a Hilbert frame for `ℓ²(ℕ, ℂ)`
is equivalent to divergence of the defect series `∑ (1 - r j ^ 2)`; moreover, whenever
`¬ Summable (fun j ↦ 1 - r j ^ 2)`, for every `ε ∈ (0, 1)` there exist `Q > 0`, `T`, `lam`, and a
unit vector `g` with non-vanishing iterates `(T ^ n) g ≠ 0` such that `normalizedOrbit T g` has
frame bounds `Q * (1 - ε)` and `Q * (1 + ε)`. -/
theorem thm_4_3 {r : ℕ → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_lt : ∀ j, r j < 1) (hr_lim : Tendsto r atTop (𝓝 1)) :
    ((∃ (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
        (lam : ℕ → ℂ) (g : lp (fun _ : ℕ ↦ ℂ) 2),
        (∀ j, ‖lam j‖ = r j) ∧ IsStarNormal T ∧
        (∀ j : ℕ, T (lp.single 2 j 1) = lam j • lp.single 2 j 1) ∧
        ∃ A B : ℝ, IsHilbertFrame ℂ (normalizedOrbit T g) A B) ↔
      ¬ Summable (fun j ↦ 1 - r j ^ 2)) ∧
    (¬ Summable (fun j ↦ 1 - r j ^ 2) →
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ Q : ℕ, 0 < Q ∧
          ∃ (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
            (lam : ℕ → ℂ) (g : lp (fun _ : ℕ ↦ ℂ) 2),
            (∀ j, ‖lam j‖ = r j) ∧ IsStarNormal T ∧
            (∀ j : ℕ, T (lp.single 2 j 1) = lam j • lp.single 2 j 1) ∧
            ‖g‖ = 1 ∧ (∀ n : ℕ, (T ^ n) g ≠ 0) ∧
            IsHilbertFrame ℂ (normalizedOrbit T g)
              ((Q : ℝ) * (1 - ε)) ((Q : ℝ) * (1 + ε))) := by
  refine ⟨⟨?_, ?_⟩, fun hr_div {ε} hε₀ hε₁ ↦ ?_⟩
  · rintro ⟨T, lam, g, hlam, _hnorm, hsingle, A, B, hframe⟩
    exact thm_4_3_diverges_of_isHilbertFrame hr_pos hr_lt hlam hsingle hframe
  · intro hr_div
    obtain ⟨Q, _hQ, huni⟩ :=
      thm_4_3_uniform (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨T, lam, g, hlam, hnorm, hsingle, _hg, _hiter, hframe⟩ :=
      huni hr_pos hr_lt hr_lim hr_div
    exact ⟨T, lam, g, hlam, hnorm, hsingle,
      (Q : ℝ) * (1 - 1 / 2), (Q : ℝ) * (1 + 1 / 2), hframe⟩
  · obtain ⟨Q, hQ, huni⟩ := thm_4_3_uniform hε₀ hε₁
    exact ⟨Q, hQ, huni hr_pos hr_lt hr_lim hr_div⟩

/-- Intended-domain witness on `ℓ²(ℕ, ℂ)`: for the harmonic-defect radii
`r j = 1 - 1 / ((j : ℝ) + 2)`, one has `0 < r j < 1`, `Tendsto r atTop (𝓝 1)`, and
`¬ Summable (fun j ↦ 1 - r j ^ 2)`, yielding `Q > 0`, a normal diagonal operator `T`, eigenvalues
`lam` with `‖lam j‖ = r j`, and a unit vector `g` with non-vanishing iterates whose normalized
orbit forms a `(Q / 2, 3 Q / 2)`-frame for `ℓ²(ℕ, ℂ)`. -/
theorem exists_normalizedOrbit_frame_harmonic :
    let r : ℕ → ℝ := fun j ↦ 1 - 1 / ((j : ℝ) + 2)
    (∀ j, 0 < r j) ∧ (∀ j, r j < 1) ∧ Tendsto r atTop (𝓝 1) ∧
      ¬ Summable (fun j ↦ 1 - r j ^ 2) ∧
      ∃ Q : ℕ, 0 < Q ∧
        ∃ (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
          (lam : ℕ → ℂ) (g : lp (fun _ : ℕ ↦ ℂ) 2),
          (∀ j, ‖lam j‖ = r j) ∧ IsStarNormal T ∧
          (∀ j : ℕ, T (lp.single 2 j 1) = lam j • lp.single 2 j 1) ∧
          ‖g‖ = 1 ∧ (∀ n : ℕ, (T ^ n) g ≠ 0) ∧
          IsHilbertFrame ℂ (normalizedOrbit T g)
            ((Q : ℝ) * (1 - 1 / 2)) ((Q : ℝ) * (1 + 1 / 2)) := by
  let r : ℕ → ℝ := fun j ↦ 1 - 1 / ((j : ℝ) + 2)
  have hj2_pos : ∀ j : ℕ, 0 < (j : ℝ) + 2 := fun j ↦ by positivity
  have hr_pos : ∀ j : ℕ, 0 < r j := fun j ↦ by
    have hgt : 1 < (j : ℝ) + 2 := by
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    have hdiv_lt : 1 / ((j : ℝ) + 2) < 1 := (div_lt_one (hj2_pos j)).mpr hgt
    dsimp [r]
    linarith
  have hr_lt : ∀ j : ℕ, r j < 1 := fun j ↦ by
    have hdiv_pos : 0 < 1 / ((j : ℝ) + 2) := div_pos zero_lt_one (hj2_pos j)
    dsimp [r]
    linarith
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hinv : Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 2)) atTop (𝓝 0) := by
      refine (h0.comp (tendsto_add_atTop_nat 1)).congr fun j ↦ ?_
      dsimp only [Function.comp_apply]
      push_cast
      ring
    simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hr_div : ¬ Summable (fun j ↦ 1 - r j ^ 2) := by
    intro hsum
    have hcomp : Summable (fun j : ℕ ↦ (((j + 2 : ℕ) : ℝ))⁻¹) := by
      refine hsum.of_nonneg_of_le (fun j ↦ by positivity) fun j ↦ ?_
      have hcast : (((j + 2 : ℕ) : ℝ))⁻¹ = 1 / ((j : ℝ) + 2) := by
        push_cast
        rw [one_div]
      rw [hcast]
      have hident : 1 - r j ^ 2 = (1 / ((j : ℝ) + 2)) * (1 + r j) := by
        dsimp [r]
        ring
      rw [hident]
      have h1r : 1 ≤ 1 + r j := by linarith [hr_pos j]
      exact le_mul_of_one_le_right (by positivity) h1r
    have hharm : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) :=
      (summable_nat_add_iff 2).mp hcomp
    exact Real.not_summable_natCast_inv hharm
  refine ⟨hr_pos, hr_lt, hr_lim, hr_div, ?_⟩
  exact (thm_4_3 hr_pos hr_lt hr_lim).2 hr_div
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)

end MainTheorem

end Papers.arxiv_2610_19545
