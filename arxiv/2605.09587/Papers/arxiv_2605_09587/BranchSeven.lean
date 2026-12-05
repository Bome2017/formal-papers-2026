module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Maeta, "Biharmonic rotational surfaces
   in the four-dimensional Euclidean space are minimal", arXiv:2605.09587 (v1),
   https://arxiv.org/abs/2605.09587v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_09587/README.md.
-/

public import Papers.arxiv_2605_09587.BranchesOneToFive
public import Papers.arxiv_2605_09587.BranchSix
public import Papers.arxiv_2605_09587.BranchSevenElimPoly

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Exclusion of Non-Minimal Case (VII) and Main Theorem

This module completes the formalization of Shun Maeta,
*Biharmonic rotational surfaces in the four-dimensional Euclidean space are minimal*
(`arXiv:2605.09587v1`):

1. **Exclusion of Case (VII) (`not_caseVII`)**:
   when $c \not\equiv 0$ and $\det(P, Q) \ne 0$, rotating $(x, y)$ and translating $\tau$
   normalizes $q(\tau) = (\alpha\tau, \beta)$ with $\alpha > 0$ and $\beta \ne 0$, yielding
   $E_0 = E_2 = E_3 = E_4 = E_5 = E_6 = 0$ with $A = \alpha^2 r_0^2 > 0$ and
   $B = \beta^2 r_0^2 > 0$. Exhaustive elimination over $t = 0$, $p = 0$ (subcases $u = 0$ and
   $3t + 2 = 0$), and $p \ne 0, t \ne 0$ (`caseVII_F_system`, `caseVII_R_system`,
   `caseVII_t_poly`, `caseVII_Q2_contra`) yields a contradiction.
2. **Main theorem (`biharmonic_simpleRotationalSurface_isMinimal`)**:
   every biharmonic simple rotational surface in $\mathbb{E}^4$ is minimal
   ($\mathbf{H} \equiv 0$, equivalently `TauCeti.IsMinimalAt` everywhere).

## Main declarations

- `Papers.arxiv_2605_09587.not_caseVII`
- `Papers.arxiv_2605_09587.biharmonic_simpleRotationalSurface_isMinimal`
- `Papers.arxiv_2605_09587.biharmonic_simpleRotationalSurface_isMinimalAt`

## Source correspondence

- Section 3.7 (`\label{secB4}`, lines 756–1133): Proposition 3.7 (`\label{prop-caseB4}`,
  `not_caseVII`).
- Section 1 (`\label{intro}`, lines 141–143): Theorem 1.1 (`\label{main}`,
  `biharmonic_simpleRotationalSurface_isMinimal`).

## Formalization Notes

- **Global profile domain**: `biharmonic_simpleRotationalSurface_isMinimal` and
  `biharmonic_simpleRotationalSurface_isMinimalAt` assume `IsUnitSpeedProfile`, which requires
  globally defined $C^4$ profile curves on all of $\mathbb{R}$ with $r(s) > 0$ (making the
  induced metric complete, though not necessarily proper, and ensuring $\tau(\mathbb{R}) =
  \mathbb{R}$). In particular, `not_caseVII` translates $\tau$ via `BiharmonicTauSystem.shift`
  to normalize $a(\tau) = \alpha\tau$, which relies on $\tau$ ranging over all of $\mathbb{R}$,
  in contrast to the local framing in Section 1 of the paper.
- **Self-contained elimination**: The non-zero branch $p \ne 0, t \ne 0$ of `not_caseVII`
  replaces the paper's external CAS Gröbner basis cofactors with a kernel-checked resultant and
  Bézout elimination (`caseVII_F_system`, `caseVII_R_system`, `caseVII_t_poly`,
  `caseVII_Q2_contra`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_09587

/-! ### 1. Planar rotation normalization helper -/

private lemma exists_angle_unit (u v : ℝ) (huv : u ≠ 0 ∨ v ≠ 0) :
    ∃ θ : ℝ, Real.cos θ * u + Real.sin θ * v > 0 ∧
      -Real.sin θ * u + Real.cos θ * v = 0 := by
  have hnorm_sq : 0 < u ^ 2 + v ^ 2 := by
    rcases huv with hu | hv
    · nlinarith [sq_pos_of_ne_zero hu, sq_nonneg v]
    · nlinarith [sq_nonneg u, sq_pos_of_ne_zero hv]
  let R := Real.sqrt (u ^ 2 + v ^ 2)
  have hR : 0 < R := Real.sqrt_pos.mpr hnorm_sq
  have hR2 : R ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt hnorm_sq.le
  have hunit : (u / R) ^ 2 + (v / R) ^ 2 = 1 := by
    field_simp [hR.ne']; exact hR2.symm
  by_cases hv0 : 0 ≤ v
  · refine ⟨Real.arccos (u / R), ?_, ?_⟩
    · have hcos : Real.cos (Real.arccos (u / R)) = u / R := by
        apply Real.cos_arccos <;> nlinarith [sq_nonneg (v / R)]
      have hsin : Real.sin (Real.arccos (u / R)) = v / R := by
        rw [Real.sin_arccos]
        have hsq : 1 - (u / R) ^ 2 = (v / R) ^ 2 := by linarith
        rw [hsq, Real.sqrt_sq (div_nonneg hv0 hR.le)]
      rw [hcos, hsin]
      have : (u / R) * u + (v / R) * v = R := by
        field_simp [hR.ne']; exact hR2.symm
      linarith
    · have hcos : Real.cos (Real.arccos (u / R)) = u / R := by
        apply Real.cos_arccos <;> nlinarith [sq_nonneg (v / R)]
      have hsin : Real.sin (Real.arccos (u / R)) = v / R := by
        rw [Real.sin_arccos]
        have hsq : 1 - (u / R) ^ 2 = (v / R) ^ 2 := by linarith
        rw [hsq, Real.sqrt_sq (div_nonneg hv0 hR.le)]
      rw [hcos, hsin]; ring
  · push Not at hv0
    refine ⟨-Real.arccos (u / R), ?_, ?_⟩
    · have hcos : Real.cos (-Real.arccos (u / R)) = u / R := by
        rw [Real.cos_neg]; apply Real.cos_arccos <;> nlinarith [sq_nonneg (v / R)]
      have hsin : Real.sin (-Real.arccos (u / R)) = v / R := by
        rw [Real.sin_neg, Real.sin_arccos]
        have hsq : 1 - (u / R) ^ 2 = (-(v / R)) ^ 2 := by linear_combination -hunit
        have hneg : 0 ≤ -(v / R) := by
          have : v / R < 0 := div_neg_of_neg_of_pos hv0 hR
          linarith
        rw [hsq, Real.sqrt_sq hneg]; ring
      rw [hcos, hsin]
      have : (u / R) * u + (v / R) * v = R := by
        field_simp [hR.ne']; exact hR2.symm
      linarith
    · have hcos : Real.cos (-Real.arccos (u / R)) = u / R := by
        rw [Real.cos_neg]; apply Real.cos_arccos <;> nlinarith [sq_nonneg (v / R)]
      have hsin : Real.sin (-Real.arccos (u / R)) = v / R := by
        rw [Real.sin_neg, Real.sin_arccos]
        have hsq : 1 - (u / R) ^ 2 = (-(v / R)) ^ 2 := by linear_combination -hunit
        have hneg : 0 ≤ -(v / R) := by
          have : v / R < 0 := div_neg_of_neg_of_pos hv0 hR
          linarith
        rw [hsq, Real.sqrt_sq hneg]; ring
      rw [hcos, hsin]; ring

/-! ### 2. Polynomial contradiction for Case (VII) -/

private lemma caseVII_poly_contra {A B u p t : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hE0 : polyE0 A B u p t = 0) (hE2 : polyE2 A B u p t = 0)
    (hE3 : polyE3 A B u p t = 0) (hE4 : polyE4 A B u p t = 0)
    (hE5 : polyE5 A B u p t = 0) (hE6 : polyE6 A B u p t = 0) : False := by
  by_cases ht0 : t = 0
  · rw [ht0] at hE2 hE3 hE4
    rw [polyE2_apply] at hE2
    have hu_eq : u = -B * p := by linarith
    rw [hu_eq] at hE3 hE4
    by_cases hp0 : p = 0
    · rw [hp0, polyE3_apply] at hE3
      linarith
    · rw [polyE4_apply] at hE4
      have hfac4 : p * (8 * A - B ^ 2 * (1 - 8 * p ^ 2)) = 0 := by linear_combination hE4
      have hA_eq : 8 * A = B ^ 2 * (1 - 8 * p ^ 2) := by
        linarith [(mul_eq_zero.mp hfac4).resolve_left hp0]
      have hB2_pos : 0 < B ^ 2 := sq_pos_of_ne_zero hB.ne'
      have h1_8p2 : 0 < 1 - 8 * p ^ 2 := by nlinarith
      have h1_p2 : 0 < 1 - p ^ 2 := by nlinarith [sq_nonneg p]
      rw [polyE3_apply] at hE3
      have hcomb3 : 3 * B ^ 2 + 16 * B * (1 - p ^ 2) = 0 := by
        linear_combination 8 * hE3 - 3 * hA_eq
      nlinarith
  · by_cases hp0 : p = 0
    · rw [hp0] at hE0 hE2 hE3 hE4 hE5
      rw [polyE2_apply] at hE2
      have hfac2 : u * (3 * t + 2) = 0 := by linear_combination hE2
      rcases mul_eq_zero.mp hfac2 with hu0 | ht23
      · rw [hu0] at hE0 hE3 hE5
        rw [polyE0_apply] at hE0
        have hfac0 : B * ((B + t + t ^ 2) ^ 2 - A) = 0 := by linear_combination hE0
        have hA_sq : A = (B + t + t ^ 2) ^ 2 := by
          linarith [(mul_eq_zero.mp hfac0).resolve_left hB.ne']
        rw [polyE3_apply] at hE3
        rw [polyE5_apply] at hE5
        have hB_rel : (5 * t ^ 2 + 10 * t + 6) * B =
            -t * (5 * t ^ 3 + 18 * t ^ 2 + 20 * t + 12) := by
          linear_combination 5 * (t + 1) * hE3 - hE5
        have hBtt : (5 * t ^ 2 + 10 * t + 6) * (B + t + t ^ 2) =
            -t * (3 * t ^ 2 + 4 * t + 6) := by
          linear_combination hB_rel
        have hA_rel : 3 * (5 * t ^ 2 + 10 * t + 6) * A =
            -t ^ 2 * (9 * t ^ 2 + 26 * t + 18) := by
          linear_combination (5 * t ^ 2 + 10 * t + 6) * hE3 - 2 * (t + 1) * hB_rel
        have hquartic_zero :
            4 * t ^ 2 * (18 * t ^ 4 + 73 * t ^ 3 + 140 * t ^ 2 + 120 * t + 54) = 0 := by
          have hsq_zero : 3 * ((5 * t ^ 2 + 10 * t + 6) * (B + t + t ^ 2)) ^ 2 -
              (5 * t ^ 2 + 10 * t + 6) * (3 * (5 * t ^ 2 + 10 * t + 6) * A) = 0 := by
            rw [hA_sq]; ring
          rw [hBtt, hA_rel] at hsq_zero
          linear_combination hsq_zero
        have hquartic_pos :
            0 < 18 * t ^ 4 + 73 * t ^ 3 + 140 * t ^ 2 + 120 * t + 54 := by
          have hid : 18 * t ^ 4 + 73 * t ^ 3 + 140 * t ^ 2 + 120 * t + 54 =
              18 * (t ^ 2 + (73 / 36 : ℝ) * t + 1) ^ 2 +
                (2159 / 72 : ℝ) * (t + 1692 / 2159) ^ 2 + 37962 / 2159 := by ring
          rw [hid]
          nlinarith [sq_nonneg (t ^ 2 + (73 / 36 : ℝ) * t + 1),
            sq_nonneg (t + (1692 / 2159 : ℝ))]
        have ht2_pos : 0 < 4 * t ^ 2 := by nlinarith [sq_pos_of_ne_zero ht0]
        nlinarith
      · have hu_ne : u ≠ 0 := by
          intro hu0
          rw [hu0] at hE0 hE3 hE5
          have ht_val : t = -(2 / 3 : ℝ) := by linarith
          rw [ht_val] at hE0 hE3 hE5
          rw [polyE0_apply] at hE0
          rw [polyE3_apply] at hE3
          rw [polyE5_apply] at hE5
          have hfac0 : B * ((B - 2 / 9) ^ 2 - A) = 0 := by linear_combination hE0
          have hA_val : A = (B - 2 / 9) ^ 2 := by
            linarith [(mul_eq_zero.mp hfac0).resolve_left hB.ne']
          rw [hA_val] at hE3 hE5
          nlinarith [sq_nonneg (B - 1 / 3)]
        have ht_val : t = -(2 / 3 : ℝ) := by linarith
        rw [ht_val] at hE0 hE3 hE4
        rw [polyE4_apply] at hE4
        have hB_val : B = 34 / 9 := by
          have hfac : u * (B - 34 / 9) = 0 := by linear_combination hE4
          linarith [(mul_eq_zero.mp hfac).resolve_left hu_ne]
        rw [hB_val] at hE0 hE3
        rw [polyE0_apply] at hE0
        have hA_val : A = (32 / 9 : ℝ) ^ 2 := by linarith
        rw [hA_val] at hE3
        rw [polyE3_apply] at hE3
        nlinarith [sq_nonneg u]
    · obtain ⟨hF4, hF5, hF6, hF0⟩ := caseVII_F_system hp0 hE0 hE2 hE3 hE4 hE5 hE6
      obtain ⟨hR46, hR45, hR40⟩ := caseVII_R_system hF4 hF5 hF6 hF0
      have hQ2 := caseVII_t_poly ht0 hR46 hR45 hR40
      exact caseVII_Q2_contra hF5 hF6 hR46 hR45 hQ2

/-! ### 3. Exclusion of Case (VII) -/

/-- **Exclusion of Case (VII)**:
$c \not\equiv 0$ and $\det(P, Q) \ne 0$ cannot occur. -/
theorem not_caseVII (S : BiharmonicTauSystem)
    (_hc : ∃ τ, S.c τ ≠ 0)
    (hdet : deriv S.a 0 * S.b 0 - deriv S.b 0 * S.a 0 ≠ 0) : False := by
  set p₁ := deriv S.a 0
  set p₂ := deriv S.b 0
  have hp_ne : p₁ ≠ 0 ∨ p₂ ≠ 0 := by
    by_contra h
    push Not at h
    apply hdet
    dsimp [p₁, p₂] at h
    dsimp [p₁, p₂]
    rw [h.1, h.2]; ring
  obtain ⟨θ, hα_pos, horth⟩ := exists_angle_unit p₁ p₂ hp_ne
  let S₁ := S.rotate (-θ)
  set α := Real.cos θ * p₁ + Real.sin θ * p₂
  set α₀ := Real.cos θ * S.a 0 + Real.sin θ * S.b 0
  set β := -Real.sin θ * S.a 0 + Real.cos θ * S.b 0
  have ha₁ : ∀ τ, S₁.a τ = α * τ + α₀ := by
    intro τ
    simp only [S₁, BiharmonicTauSystem.rotate_a, Real.cos_neg, Real.sin_neg,
      neg_mul, sub_neg_eq_add]
    rw [S.a_eq_affine τ, S.b_eq_affine τ]
    dsimp [α, α₀, p₁, p₂]; ring
  have hb₁ : ∀ τ, S₁.b τ = β := by
    intro τ
    simp only [S₁, BiharmonicTauSystem.rotate_b, Real.cos_neg, Real.sin_neg]
    rw [S.a_eq_affine τ, S.b_eq_affine τ]
    dsimp [β, p₁, p₂] at horth ⊢
    linear_combination τ * horth
  have hβ_ne : β ≠ 0 := by
    intro hβ0
    apply hdet
    have hcos_det : Real.cos θ * (p₁ * S.b 0 - p₂ * S.a 0) = 0 := by
      dsimp [β, p₁, p₂] at hβ0 horth ⊢
      linear_combination deriv S.a 0 * hβ0 - S.a 0 * horth
    have hsin_det : Real.sin θ * (p₁ * S.b 0 - p₂ * S.a 0) = 0 := by
      dsimp [β, p₁, p₂] at hβ0 horth ⊢
      linear_combination deriv S.b 0 * hβ0 - S.b 0 * horth
    have hid : (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (p₁ * S.b 0 - p₂ * S.a 0) = 0 := by
      linear_combination Real.cos θ * hcos_det + Real.sin θ * hsin_det
    rw [Real.cos_sq_add_sin_sq, one_mul] at hid
    exact hid
  let τ₀ := -(α₀ / α)
  let S₂ := S₁.shift τ₀
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have ha₂ : ∀ τ, S₂.a τ = α * τ := by
    intro τ
    change S₁.a (τ + τ₀) = α * τ
    rw [ha₁]
    dsimp [τ₀]; field_simp [hα_ne]; ring
  have hb₂ : ∀ τ, S₂.b τ = β := fun τ ↦ hb₁ (τ + τ₀)
  obtain ⟨hE0, hE2, hE3, hE4, hE5, hE6⟩ := caseVII_poly_system S₂ ha₂ hb₂
  have hr₀_ne : S₂.r 0 ≠ 0 := S₂.ne_zero_r 0
  have hA_pos : 0 < α ^ 2 * S₂.r 0 ^ 2 :=
    mul_pos (sq_pos_of_ne_zero hα_ne) (sq_pos_of_ne_zero hr₀_ne)
  have hB_pos : 0 < β ^ 2 * S₂.r 0 ^ 2 :=
    mul_pos (sq_pos_of_ne_zero hβ_ne) (sq_pos_of_ne_zero hr₀_ne)
  exact caseVII_poly_contra hA_pos hB_pos hE0 hE2 hE3 hE4 hE5 hE6

/-! ### 4. Main Theorem -/

/-- **Main Theorem**:
Every biharmonic simple rotational surface in $\mathbb{E}^4$ is minimal
($\mathbf{H}(s, \theta) = 0$ everywhere). -/
theorem biharmonic_simpleRotationalSurface_isMinimal {x y r : ℝ → ℝ}
    (h : IsBiharmonicSimpleRotationalSurface x y r) :
    ∀ s θ : ℝ, meanCurvatureVec x y r s θ = 0 := by
  obtain ⟨S, hmin_iff⟩ := h.exists_tauSystem
  rw [← hmin_iff]
  by_cases hmin : S.IsMinimal
  · exact hmin
  · exfalso
    rcases (branch_classification S).resolve_left hmin with
      ⟨hc, ha1, hb1, ha0, hb0⟩ |
      ⟨hc, hdet, hne⟩ |
      ⟨hc, hdet⟩ |
      ⟨hc, ha1, hb1, ha0, hb0⟩ |
      ⟨hc, ha1, hb1, hq⟩ |
      ⟨hc, hdet, hne⟩ |
      ⟨hc, hdet⟩
    · exact not_caseI S hmin hc ha1 hb1 ha0 hb0
    · exact not_caseII S hc hdet hne
    · exact not_caseIII S hc hdet
    · exact not_caseIV S hc ha1 hb1 ha0 hb0
    · exact not_caseV S hc ha1 hb1 hq
    · exact not_caseVI S hc hdet hne
    · exact not_caseVII S hc hdet

/-- **Main Theorem (extrinsic minimality form)**:
Every biharmonic simple rotational surface parametrization in $\mathbb{E}^4$ is minimal
(`TauCeti.IsMinimalAt`) at every point $(s, \theta)$. -/
theorem biharmonic_simpleRotationalSurface_isMinimalAt {x y r : ℝ → ℝ}
    (h : IsBiharmonicSimpleRotationalSurface x y r) (p : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.IsMinimalAt (simpleRotationalSurfaceParam x y r) p := by
  rw [isMinimalAt_simpleRotationalSurfaceParam_iff h.1 p]
  exact biharmonic_simpleRotationalSurface_isMinimal h (p 0) (p 1)

end Papers.arxiv_2605_09587
