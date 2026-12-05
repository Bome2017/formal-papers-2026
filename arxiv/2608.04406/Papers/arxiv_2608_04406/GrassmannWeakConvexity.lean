module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolu Wang, Jiang Hu, Hoi-To Wai,
   "Incremental Aggregation on the Grassmannian for Asynchronous Eigenspace Computation",
   arXiv:2608.04406, https://arxiv.org/abs/2608.04406. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04406.EigenspaceGeometry

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Strict Decrease of `θ / tan θ` and Weak Quasi-Convexity on `Gr(d, k)`

Formalization of the strict monotonicity of `θ / tan θ` on `(0, π / 2)` and the weak
quasi-convexity inequality for `F(W) = -tr(Wᵀ A W)` on `Gr(d, k)` (Alimisis–Vandereycken 2024,
Proposition 3, used in `\label{prop:max-angle}`)
from `grassia-arxiv.tex` (`arXiv:2608.04406`).

## Main declarations

* `strictAntiOn_div_tan`, `antitoneOn_div_tan`, `div_tan_pos`, `div_tan_le_one`,
  `div_tan_le_div_tan_of_le`, `div_tan_mul_sin_sq_le_mul_sin_mul_cos`.
* `totalObj_weak_quasi_convex_of_isMinOn`, `totalObj_weak_quasi_convex`,
  `totalObj_uniform_weak_quasi_convex`.

## Source correspondence

Corresponds to `grassia-arxiv.tex` (`\label{prop:max-angle}`,
Appendix C).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2608_04406

/-! ### Private Matrix, Frobenius, and Derivative Helpers -/

section PrivateHelpers

private lemma frobenius_inner_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

end PrivateHelpers

/-! ### 1. Strict Decrease of `θ / tan θ` on `(0, π / 2)` -/

section TrigonometricMonotonicity

/-- On `(0, π / 2)`, the function `θ ↦ θ / Real.tan θ` is strictly decreasing. -/
theorem strictAntiOn_div_tan :
    StrictAntiOn (fun θ : ℝ ↦ θ / Real.tan θ) (Set.Ioo 0 (Real.pi / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (Real.pi / 2)) ?_ ?_
  · intro θ hθ
    have hcos_ne : Real.cos θ ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).ne'
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
    have htan_ne : Real.tan θ ≠ 0 := by
      rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero hsin_pos.ne' hcos_ne
    exact (continuousAt_id.div
      ((Real.hasDerivAt_tan hcos_ne).continuousAt) htan_ne).continuousWithinAt
  · rw [interior_Ioo]
    intro θ hθ
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
    have hd : HasDerivAt (fun x : ℝ ↦ x / Real.tan x)
        ((1 * Real.tan θ - θ * (1 / Real.cos θ ^ 2)) / Real.tan θ ^ 2) θ :=
      (hasDerivAt_id θ).div (Real.hasDerivAt_tan hcos_pos.ne') htan_pos.ne'
    rw [hd.deriv]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos htan_pos)
    have hsin2_lt : Real.sin (2 * θ) < 2 * θ := Real.sin_lt (by linarith [hθ.1])
    have hsin2_eq : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    have hnum : 1 * Real.tan θ - θ * (1 / Real.cos θ ^ 2) =
        (Real.sin (2 * θ) - 2 * θ) / (2 * Real.cos θ ^ 2) := by
      rw [Real.tan_eq_sin_div_cos, hsin2_eq]
      field_simp [hcos_pos.ne']
    rw [hnum]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hsin2_lt) (by positivity)

/-- On `(0, π / 2)`, the function `θ ↦ θ / Real.tan θ` is antitone. -/
theorem antitoneOn_div_tan :
    AntitoneOn (fun θ : ℝ ↦ θ / Real.tan θ) (Set.Ioo 0 (Real.pi / 2)) :=
  strictAntiOn_div_tan.antitoneOn

/-- Positivity of `θ / Real.tan θ` for `0 < θ < π / 2`. -/
theorem div_tan_pos {θ : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 2) :
    0 < θ / Real.tan θ :=
  div_pos hθ_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt)

/-- Upper bound `θ / Real.tan θ ≤ 1` for `0 ≤ θ < π / 2`. -/
theorem div_tan_le_one {θ : ℝ} (hθ_nn : 0 ≤ θ) (hθ_lt : θ < Real.pi / 2) :
    θ / Real.tan θ ≤ 1 := by
  rcases eq_or_lt_of_le hθ_nn with rfl | hθ_pos
  · simp
  · exact (div_le_one (Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt)).mpr
      (Real.le_tan hθ_nn hθ_lt)

/-- Monotonicity comparison `θ₂ / Real.tan θ₂ ≤ θ₁ / Real.tan θ₁` for `0 < θ₁ ≤ θ₂ < π / 2`. -/
theorem div_tan_le_div_tan_of_le {θ₁ θ₂ : ℝ} (hθ₁_pos : 0 < θ₁) (h12 : θ₁ ≤ θ₂)
    (hθ₂_lt : θ₂ < Real.pi / 2) :
    θ₂ / Real.tan θ₂ ≤ θ₁ / Real.tan θ₁ :=
  antitoneOn_div_tan ⟨hθ₁_pos, lt_of_le_of_lt h12 hθ₂_lt⟩
    ⟨lt_of_lt_of_le hθ₁_pos h12, hθ₂_lt⟩ h12

/-- Key pointwise trigonometric inequality `(θ₂ / tan θ₂) sin^2 θ₁ ≤ θ₁ sin θ₁ cos θ₁` for
`0 ≤ θ₁ ≤ θ₂ < π / 2`. -/
theorem div_tan_mul_sin_sq_le_mul_sin_mul_cos {θ₁ θ₂ : ℝ} (hθ₁_nn : 0 ≤ θ₁) (h12 : θ₁ ≤ θ₂)
    (hθ₂_lt : θ₂ < Real.pi / 2) :
    (θ₂ / Real.tan θ₂) * Real.sin θ₁ ^ 2 ≤ θ₁ * Real.sin θ₁ * Real.cos θ₁ := by
  rcases eq_or_lt_of_le hθ₁_nn with rfl | hθ₁_pos
  · simp
  · have hθ₁_lt : θ₁ < Real.pi / 2 := lt_of_le_of_lt h12 hθ₂_lt
    have hcos_pos : 0 < Real.cos θ₁ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₁_pos, Real.pi_pos], hθ₁_lt⟩
    have hsin_pos : 0 < Real.sin θ₁ :=
      Real.sin_pos_of_mem_Ioo ⟨hθ₁_pos, by linarith [hθ₁_lt, Real.pi_pos]⟩
    have htan_pos : 0 < Real.tan θ₁ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ₁_pos hθ₁_lt
    have hmono := div_tan_le_div_tan_of_le hθ₁_pos h12 hθ₂_lt
    have hid : (θ₁ / Real.tan θ₁) * Real.sin θ₁ ^ 2 = θ₁ * Real.sin θ₁ * Real.cos θ₁ := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hsin_pos.ne', hcos_pos.ne']
    calc
      (θ₂ / Real.tan θ₂) * Real.sin θ₁ ^ 2
          ≤ (θ₁ / Real.tan θ₁) * Real.sin θ₁ ^ 2 :=
            mul_le_mul_of_nonneg_right hmono (sq_nonneg _)
      _ = θ₁ * Real.sin θ₁ * Real.cos θ₁ := hid

end TrigonometricMonotonicity

/-! ### 2. Weak Quasi-Convexity of the Trace Objective on `Gr(d, k)` -/

section WeakQuasiConvexity

/-- **Weak quasi-convexity of `totalObj` on `Gr(d, k)`** (Alimisis–Vandereycken 2024, Prop. 3,
used in `\label{prop:max-angle}`): for any global minimizer `W_star ∈ St(d, k)` of `totalObj` and
any `W ∈ St(d, k)` with all principal angles strictly below `π / 2`,
`⟪grad F(W), Log_W(W*)⟫ ≤ -(2 θ_k / tan θ_k) (F(W) - F(W*))`. -/
theorem totalObj_weak_quasi_convex_of_isMinOn {d k n : ℕ}
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : (avgMatrix A_comp).IsHermitian)
    {W_star W : Matrix (Fin d) (Fin k) ℝ}
    (hW_star : W_star ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hmin : IsMinOn (totalObj A_comp) (Matrix.stiefelMatrixSet (Fin d) (Fin k)) W_star)
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hlt : ∀ i : Fin k, Matrix.principalAngle W W_star i < Real.pi / 2) :
    let θ_max := Matrix.principalAngle W W_star (k - 1)
    ⟪totalRiemGrad A_comp W, grassmannLog W W_star⟫_ℝ ≤
      -(2 * θ_max / Real.tan θ_max) * (totalObj A_comp W - totalObj A_comp W_star) := by
  intro θ_max
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hobj0 : totalObj A_comp W = 0 := by
      rw [totalObj_def, Matrix.trace]; simp
    have hobj_star0 : totalObj A_comp W_star = 0 := by
      rw [totalObj_def, Matrix.trace]; simp
    rw [hobj0, hobj_star0, sub_self, mul_zero]
    rw [frobenius_inner_eq_trace_transpose_mul, Matrix.trace]; simp
  · obtain ⟨Q₁, R, U, hQ₁t, hQ₁, hRt, hR, hWU, hUtU, hframe⟩ :=
      Matrix.exists_grassmann_geodesic_frame hW hW_star
    let θ : Fin k → ℝ := fun j ↦ Matrix.principalAngle W W_star j
    have hlog : grassmannLog W W_star = U * Matrix.diagonal θ * Q₁ᵀ :=
      grassmannLog_eq_of_geodesic_frame hW hQ₁t hQ₁ hRt hR hWU hUtU hframe hlt
    let A := avgMatrix A_comp
    have hAt : Aᵀ = A := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
    let W_til := W * Q₁
    let W_star_til := W_star * R
    let C := Matrix.diagonal fun j : Fin k ↦ Real.cos (θ j)
    let S := Matrix.diagonal fun j : Fin k ↦ Real.sin (θ j)
    let V := -W_til * S + U * C
    have hW_til_orth : W_tilᵀ * W_til = 1 := by
      calc
        W_tilᵀ * W_til = Q₁ᵀ * (Wᵀ * W) * Q₁ := by
          simp only [W_til, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.isOrthonormalCols_iff.mp hW, Matrix.mul_one, hQ₁t]
    have hW_star_til_mem : W_star_til ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) := by
      rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
      calc
        W_star_tilᵀ * W_star_til = Rᵀ * (W_starᵀ * W_star) * R := by
          simp only [W_star_til, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.isOrthonormalCols_iff.mp hW_star, Matrix.mul_one, hRt]
    have hW_til_U : W_tilᵀ * U = 0 := by
      simp only [W_til, Matrix.transpose_mul, Matrix.mul_assoc, hWU, Matrix.mul_zero]
    have hU_W_til : Uᵀ * W_til = 0 := by
      have h := congrArg Matrix.transpose hW_til_U
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using h
    have hCt : Cᵀ = C := Matrix.diagonal_transpose _
    have hSt : Sᵀ = S := Matrix.diagonal_transpose _
    have hW_star_til_eq : W_star_til = W_til * C + U * S := hframe
    have hW_til_decomp : W_til = W_star_til * C - V * S := by
      have h1 : W_star_til * C - V * S =
          W_til * (C * C + S * S) + U * (S * C - C * S) := by
        simp only [hW_star_til_eq, V, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
          Matrix.neg_mul, Matrix.mul_assoc]
        abel_nf
      have hCS_id : C * C + S * S = 1 := by
        ext i j; by_cases hij : i = j
        · subst hij; simpa [C, S, Matrix.mul_apply, sq] using Real.cos_sq_add_sin_sq (θ i)
        · simp [C, S, hij]
      have hCS_comm : S * C - C * S = 0 := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [C, S, mul_comm]
        · simp [C, S, hij]
      rw [h1, hCS_id, hCS_comm, Matrix.mul_one, Matrix.mul_zero, add_zero]
    have hU_decomp : U = W_star_til * S + V * C := by
      have h1 : W_star_til * S + V * C =
          W_til * (C * S - S * C) + U * (S * S + C * C) := by
        simp only [hW_star_til_eq, V, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
          Matrix.neg_mul, Matrix.mul_assoc]
        abel_nf
      have hSC_id : S * S + C * C = 1 := by
        ext i j; by_cases hij : i = j
        · subst hij; simpa [C, S, Matrix.mul_apply, sq] using Real.sin_sq_add_cos_sq (θ i)
        · simp [C, S, hij]
      have hSC_comm : C * S - S * C = 0 := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [C, S, mul_comm]
        · simp [C, S, hij]
      rw [h1, hSC_comm, hSC_id, Matrix.mul_zero, Matrix.mul_one, zero_add]
    have hUtU_S : Uᵀ * U * S = S := by
      ext i j
      simp only [S, Matrix.mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        by_cases hpos : 0 < θ i
        · have hpos' : 0 < Matrix.principalAngle W W_star i := hpos
          simp [hUtU, hpos']
        · have hpos' : ¬ 0 < Matrix.principalAngle W W_star i := hpos
          have hθ0 : θ i = 0 :=
            le_antisymm (not_lt.mp hpos) (Matrix.principalAngle_nonneg W W_star i)
          simp [hUtU, hpos', hθ0]
      · simp [hij, hUtU]
    have hUtU_C : Uᵀ * U * C = Matrix.diagonal fun j : Fin k ↦
        if 0 < θ j then Real.cos (θ j) else 0 := by
      ext i j
      simp only [C, Matrix.mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        by_cases hpos : 0 < θ i
        · have hpos' : 0 < Matrix.principalAngle W W_star i := hpos
          simp [hUtU, hpos', hpos]
        · have hpos' : ¬ 0 < Matrix.principalAngle W W_star i := hpos
          simp [hUtU, hpos', hpos]
      · simp [hij, hUtU]
    have hW_star_V : W_star_tilᵀ * V = 0 := by
      rw [hW_star_til_eq]
      simp only [V, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul,
        hCt, hSt]
      have hneg : ∀ (X : Matrix (Fin k) (Fin d) ℝ) (Y : Matrix (Fin d) (Fin k) ℝ)
          (Z : Matrix (Fin k) (Fin k) ℝ), X * (-Y * Z) = -(X * Y * Z) := fun X Y Z ↦ by
        ext i j; simp [Matrix.mul_apply, Matrix.mul_assoc]
      have h1 : C * (W_tilᵀ * (W_til * S)) = C * S := by
        rw [← Matrix.mul_assoc W_tilᵀ, hW_til_orth, Matrix.one_mul]
      have h2 : S * (Uᵀ * (W_til * S)) = 0 := by
        rw [← Matrix.mul_assoc Uᵀ, hU_W_til, Matrix.zero_mul, Matrix.mul_zero]
      have h3 : C * (W_tilᵀ * (U * C)) = 0 := by
        rw [← Matrix.mul_assoc W_tilᵀ, hW_til_U, Matrix.zero_mul, Matrix.mul_zero]
      have h4 : S * (Uᵀ * (U * C)) = S * (Uᵀ * U * C) := by
        rw [← Matrix.mul_assoc Uᵀ]
      rw [hneg, hneg]
      simp only [Matrix.mul_assoc]
      rw [h1, h2, h3, h4, hUtU_C]
      simp only [neg_zero, add_zero, zero_add]
      ext i j; by_cases hij : i = j
      · subst hij
        by_cases hpos : 0 < θ i
        · simp [C, S, hpos, mul_comm]
        · have hθ0 : θ i = 0 :=
            le_antisymm (not_lt.mp hpos) (Matrix.principalAngle_nonneg W W_star i)
          simp [C, S, hθ0]
      · simp [C, S, hij]
    have hVtV : ∀ i j : Fin k, (Vᵀ * V) i j = if i = j ∧ 0 < θ i then 1 else 0 := by
      have hprod : Vᵀ * V = S * S + C * (Uᵀ * U * C) := by
        simp only [V, Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_mul, hSt, hCt,
          Matrix.add_mul, Matrix.neg_mul, Matrix.mul_add, Matrix.mul_neg]
        rw [Matrix.mul_assoc S, ← Matrix.mul_assoc W_tilᵀ, hW_til_orth, Matrix.one_mul,
          Matrix.mul_assoc S, ← Matrix.mul_assoc W_tilᵀ, hW_til_U, Matrix.zero_mul,
          Matrix.mul_assoc C, ← Matrix.mul_assoc Uᵀ, hU_W_til, Matrix.zero_mul,
          Matrix.mul_assoc C, ← Matrix.mul_assoc Uᵀ]
        simp only [Matrix.mul_zero, neg_neg, neg_zero, add_zero, zero_add]
      rw [hprod, hUtU_C]
      intro i j; by_cases hij : i = j
      · subst hij
        by_cases hpos : 0 < θ i
        · simpa [C, S, hpos, sq] using Real.sin_sq_add_cos_sq (θ i)
        · have hθ0 : θ i = 0 :=
            le_antisymm (not_lt.mp hpos) (Matrix.principalAngle_nonneg W W_star i)
          simp [C, S, hθ0]
      · simp [C, S, hij]
    have hAW_star_orth : (1 - W_star_til * W_star_tilᵀ) * A * W_star_til = 0 := by
      have hmax : Matrix.IsRayleighStiefelMax A W_star_til := by
        refine ⟨hW_star_til_mem, fun X hX ↦ ?_⟩
        have hle : totalObj A_comp W_star ≤ totalObj A_comp X := hmin hX
        have heq : totalObj A_comp W_star_til = totalObj A_comp W_star :=
          totalObj_mul_orthogonal A_comp W_star hR
        rw [← heq, totalObj_def, totalObj_def] at hle
        change -(W_star_tilᵀ * A * W_star_til).trace ≤ -(Xᵀ * A * X).trace at hle
        change (Xᵀ * A * X).trace ≤ (W_star_tilᵀ * A * W_star_til).trace
        linarith
      exact Matrix.orthonormalComplProjMat_mul_mul_eq_zero_of_isRayleighStiefelMax hA hmax
    have hVtAW : Vᵀ * A * W_star_til = 0 := by
      let P := 1 - W_star_til * W_star_tilᵀ
      have hV_proj : P * V = V := by
        simp only [P, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hW_star_V, Matrix.mul_zero,
          sub_zero]
      have hsym : Pᵀ = P := by
        dsimp only [P]
        rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
          Matrix.transpose_transpose]
      have h1 : Vᵀ * (P * A * W_star_til) = Vᵀ * A * W_star_til := by
        calc
          Vᵀ * (P * A * W_star_til) = (Vᵀ * Pᵀ) * A * W_star_til := by
            rw [hsym]; simp only [Matrix.mul_assoc]
          _ = (P * V)ᵀ * A * W_star_til := by rw [Matrix.transpose_mul]
          _ = Vᵀ * A * W_star_til := by rw [hV_proj]
      change Vᵀ * (P * A * W_star_til) = Vᵀ * A * W_star_til at h1
      rw [← h1]
      change Vᵀ * ((1 - W_star_til * W_star_tilᵀ) * A * W_star_til) = 0
      rw [hAW_star_orth, Matrix.mul_zero]
    have hWtAV : W_star_tilᵀ * A * V = 0 := by
      have h := congrArg Matrix.transpose hVtAW
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero, hAt,
        Matrix.mul_assoc] using h
    let d_gap : Fin k → ℝ := fun j ↦
      (W_star_tilᵀ * A * W_star_til) j j - (Vᵀ * A * V) j j
    have hd_gap_nn : ∀ j : Fin k, 0 < θ j → 0 ≤ d_gap j := by
      intro j hpos
      let v : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun l _ ↦ V l j
      let X_comp : Matrix (Fin d) (Fin k) ℝ := Matrix.of fun l i ↦
        if i = j then v l 0 else W_star_til l i
      have hv_norm : ∑ l : Fin d, v l 0 ^ 2 = 1 := by
        have h := hVtV j j
        simpa [v, hpos, Matrix.mul_apply, Matrix.transpose_apply, sq] using h
      have hv_orth : ∀ i : Fin k, ∑ l : Fin d, W_star_til l i * v l 0 = 0 := fun i ↦ by
        have h := congrFun (congrFun hW_star_V i) j
        simpa [v, Matrix.mul_apply, Matrix.transpose_apply] using h
      have hX_mem : X_comp ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) := by
        rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
        ext i₁ i₂
        rw [Matrix.mul_apply, Matrix.one_apply]
        by_cases h1 : i₁ = j <;> by_cases h2 : i₂ = j
        · rw [h1, h2]; simpa [X_comp, sq] using hv_norm
        · rw [h1]
          simp only [X_comp, Matrix.of_apply, Matrix.transpose_apply, ↓reduceIte,
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
            ite_eq_right_iff.mpr (fun h : j = i₂ ↦ absurd h.symm h2)]
          simpa only [mul_comm] using hv_orth i₂
        · rw [h2]
          simp only [X_comp, Matrix.of_apply, Matrix.transpose_apply, ↓reduceIte,
            ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
          exact hv_orth i₁
        · have h := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hW_star_til_mem) i₁) i₂
          simpa [X_comp, h1, h2, Matrix.mul_apply, Matrix.one_apply] using h
      have hmin_X : totalObj A_comp W_star_til ≤ totalObj A_comp X_comp :=
        (totalObj_mul_orthogonal A_comp W_star hR).symm ▸ hmin hX_mem
      rw [totalObj_def, totalObj_def] at hmin_X
      change -(W_star_tilᵀ * A * W_star_til).trace ≤ -(X_compᵀ * A * X_comp).trace at hmin_X
      have htr_diff : (W_star_tilᵀ * A * W_star_til).trace - (X_compᵀ * A * X_comp).trace =
          d_gap j := by
        rw [Matrix.trace, Matrix.trace, ← Finset.sum_sub_distrib,
          Finset.sum_eq_single j
            (fun i _ hne ↦ by
              have hcol : ∀ l : Fin d, X_comp l i = W_star_til l i := fun l ↦ by
                simp [X_comp, hne]
              simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, hcol,
                sub_self])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [d_gap, v, X_comp, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, ↓reduceIte]
      linarith
    have hobj_gap : totalObj A_comp W - totalObj A_comp W_star =
        ∑ j : Fin k, d_gap j * Real.sin (θ j) ^ 2 := by
      have hW_eq : totalObj A_comp W = totalObj A_comp W_til :=
        (totalObj_mul_orthogonal A_comp W hQ₁).symm
      have hWs_eq : totalObj A_comp W_star = totalObj A_comp W_star_til :=
        (totalObj_mul_orthogonal A_comp W_star hR).symm
      rw [hW_eq, hWs_eq, totalObj_def, totalObj_def]
      change -(W_tilᵀ * A * W_til).trace - -(W_star_tilᵀ * A * W_star_til).trace = _
      have hexp : W_tilᵀ * A * W_til =
          C * (W_star_tilᵀ * A * W_star_til) * C - C * (W_star_tilᵀ * A * V) * S -
            S * (Vᵀ * A * W_star_til) * C + S * (Vᵀ * A * V) * S := by
        rw [hW_til_decomp]
        simp only [Matrix.transpose_sub, Matrix.transpose_mul, hCt, hSt, Matrix.sub_mul,
          Matrix.mul_sub, Matrix.mul_assoc]
        abel
      have hexp' : W_tilᵀ * A * W_til =
          C * (W_star_tilᵀ * A * W_star_til) * C + S * (Vᵀ * A * V) * S := by
        rw [hexp, hWtAV, hVtAW]
        simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero]
      rw [hexp']
      have htr1 : (C * (W_star_tilᵀ * A * W_star_til) * C).trace =
          ((W_star_tilᵀ * A * W_star_til) * (C * C)).trace := by
        rw [Matrix.trace_mul_comm _ C, ← Matrix.mul_assoc C, Matrix.trace_mul_comm (C * C)]
      have htr2 : (S * (Vᵀ * A * V) * S).trace = ((Vᵀ * A * V) * (S * S)).trace := by
        rw [Matrix.trace_mul_comm _ S, ← Matrix.mul_assoc S, Matrix.trace_mul_comm (S * S)]
      rw [Matrix.trace_add, htr1, htr2]
      have hWs_split : (W_star_tilᵀ * A * W_star_til).trace =
          ((W_star_tilᵀ * A * W_star_til) * (C * C)).trace +
            ((W_star_tilᵀ * A * W_star_til) * (S * S)).trace := by
        have hCS_id : C * C + S * S = 1 := by
          ext i j; by_cases hij : i = j
          · subst hij; simpa [C, S, Matrix.mul_apply, sq] using Real.cos_sq_add_sin_sq (θ i)
          · simp [C, S, hij]
        calc
          (W_star_tilᵀ * A * W_star_til).trace
              = ((W_star_tilᵀ * A * W_star_til) * (C * C + S * S)).trace := by
                rw [hCS_id, Matrix.mul_one]
          _ = _ := by rw [Matrix.mul_add, Matrix.trace_add]
      rw [hWs_split]
      have hsub_tr : ((W_star_tilᵀ * A * W_star_til) * (S * S)).trace -
          ((Vᵀ * A * V) * (S * S)).trace = ∑ j : Fin k, d_gap j * Real.sin (θ j) ^ 2 := by
        rw [← Matrix.trace_sub, ← Matrix.sub_mul, Matrix.trace]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change ((W_star_tilᵀ * A * W_star_til - Vᵀ * A * V) * (S * S)) j j =
          d_gap j * Real.sin (θ j) ^ 2
        rw [Matrix.mul_apply, Finset.sum_eq_single j
          (fun l _ hne ↦ by simp [S, hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [Matrix.sub_apply, S, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
          ↓reduceIte, d_gap, sq]
      linarith
    have hinner_eq : ⟪totalRiemGrad A_comp W, grassmannLog W W_star⟫_ℝ =
        -2 * ∑ j : Fin k, d_gap j * (θ j * Real.sin (θ j) * Real.cos (θ j)) := by
      have hgrad_eq : totalRiemGrad A_comp W =
          -((2 : ℝ) • grassmannTangentProj W (A * W)) := by
        rw [totalRiemGrad_def, neg_smul]; rfl
      have horth_log : Wᵀ * grassmannLog W W_star = 0 := by
        rw [hlog, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hWU, Matrix.zero_mul, Matrix.zero_mul]
      have hdrop_proj :
          ⟪grassmannTangentProj W (A * W), grassmannLog W W_star⟫_ℝ =
            ⟪A * W, grassmannLog W W_star⟫_ℝ := by
        rw [frobenius_inner_eq_trace_transpose_mul, frobenius_inner_eq_trace_transpose_mul,
          grassmannTangentProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.transpose_sub,
          Matrix.sub_mul]
        congr 2
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, horth_log,
          Matrix.mul_zero, sub_zero]
      rw [hgrad_eq, inner_neg_left, two_smul ℝ, inner_add_left, ← two_mul, hdrop_proj,
        frobenius_inner_eq_trace_transpose_mul, hlog]
      have hassoc : (A * W)ᵀ * (U * Matrix.diagonal θ * Q₁ᵀ) =
          (Wᵀ * A * U * Matrix.diagonal θ) * Q₁ᵀ := by
        simp only [Matrix.transpose_mul, hAt, Matrix.mul_assoc]
      have hQ₁W : Q₁ᵀ * Wᵀ = W_tilᵀ := by simp [W_til, Matrix.transpose_mul]
      rw [hassoc, Matrix.trace_mul_comm (Wᵀ * A * U * Matrix.diagonal θ) Q₁ᵀ,
        ← Matrix.mul_assoc Q₁ᵀ (Wᵀ * A * U), ← Matrix.mul_assoc Q₁ᵀ, ← Matrix.mul_assoc Q₁ᵀ, hQ₁W]
      have hWAU : W_tilᵀ * A * U =
          C * (W_star_tilᵀ * A * W_star_til) * S + C * (W_star_tilᵀ * A * V) * C -
            S * (Vᵀ * A * W_star_til) * S - S * (Vᵀ * A * V) * C := by
        rw [hW_til_decomp, hU_decomp]
        simp only [Matrix.transpose_sub, Matrix.transpose_mul, hCt, hSt, Matrix.sub_mul,
          Matrix.mul_add, Matrix.mul_assoc]
        abel
      rw [hWAU, hWtAV, hVtAW]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, sub_zero]
      have htr : ((C * (W_star_tilᵀ * A * W_star_til) * S - S * (Vᵀ * A * V) * C) *
          Matrix.diagonal θ).trace =
          ∑ j : Fin k, d_gap j * (θ j * Real.sin (θ j) * Real.cos (θ j)) := by
        rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.trace, Matrix.trace, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (C * (W_star_tilᵀ * A * W_star_til) * S * Matrix.diagonal θ) j j -
            (S * (Vᵀ * A * V) * C * Matrix.diagonal θ) j j =
          d_gap j * (θ j * Real.sin (θ j) * Real.cos (θ j))
        simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, C, S, d_gap]
        ring
      rw [htr]
      ring
    have hfactor : -(2 * θ_max / Real.tan θ_max) * ∑ j : Fin k, d_gap j * Real.sin (θ j) ^ 2 =
        -2 * ∑ j : Fin k, d_gap j * ((θ_max / Real.tan θ_max) * Real.sin (θ j) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hinner_eq, hobj_gap, hfactor]
    refine mul_le_mul_of_nonpos_left (Finset.sum_le_sum fun j _ ↦ ?_) (by norm_num)
    by_cases hpos : 0 < θ j
    · have h12 : θ j ≤ θ_max := Matrix.principalAngle_monotone W W_star (by omega)
      have hlt_max : θ_max < Real.pi / 2 := hlt ⟨k - 1, by omega⟩
      exact mul_le_mul_of_nonneg_left
        (div_tan_mul_sin_sq_le_mul_sin_mul_cos hpos.le h12 hlt_max) (hd_gap_nn j hpos)
    · have hθ0 : θ j = 0 :=
        le_antisymm (not_lt.mp hpos) (Matrix.principalAngle_nonneg W W_star j)
      simp [hθ0]

/-- **Weak quasi-convexity of `totalObj` at an optimal value `F*`** (Alimisis–Vandereycken 2024,
Prop. 3): for `1 ≤ k < d` and `W* ∈ St(d, k)` with `F(W*) = F*`,
`⟪grad F(W), Log_W(W*)⟫ ≤ -(2 θ_k / tan θ_k) (F(W) - F*)` whenever `θ_i(W, W*) < π / 2`. -/
theorem totalObj_weak_quasi_convex {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : (avgMatrix A_comp).IsHermitian)
    {W_star W : Matrix (Fin d) (Fin k) ℝ}
    (hW_star : W_star ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hmin : totalObj A_comp W_star = optObjValue k (le_of_lt hkd) hA)
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hlt : ∀ i : Fin k, Matrix.principalAngle W W_star i < Real.pi / 2) :
    let θ_max := Matrix.principalAngle W W_star (k - 1)
    ⟪totalRiemGrad A_comp W, grassmannLog W W_star⟫_ℝ ≤
      -(2 * θ_max / Real.tan θ_max) * (totalObj A_comp W - optObjValue k (le_of_lt hkd) hA) := by
  have hisMin : IsMinOn (totalObj A_comp) (Matrix.stiefelMatrixSet (Fin d) (Fin k)) W_star :=
    fun X hX ↦ sub_nonneg.mp (hmin ▸ totalObj_sub_optObjValue_nonneg hk1 hkd hA hX)
  simpa only [hmin] using totalObj_weak_quasi_convex_of_isMinOn hA hW_star hisMin hW hlt

/-- **Uniform weak quasi-convexity on angular neighborhoods `𝒱_α`**: for `α ∈ [0, π / 2)` and
`θ_k(W, W*) ≤ α`, `⟪grad F(W), Log_W(W*)⟫ ≤ -(2 α / tan α) (F(W) - F*)`. -/
theorem totalObj_uniform_weak_quasi_convex {d k n : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : (avgMatrix A_comp).IsHermitian)
    {W_star W : Matrix (Fin d) (Fin k) ℝ}
    (hW_star : W_star ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hmin : totalObj A_comp W_star = optObjValue k (le_of_lt hkd) hA)
    {α : ℝ} (hα_nn : 0 ≤ α) (hα_lt : α < Real.pi / 2)
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (hangle : Matrix.principalAngle W W_star (k - 1) ≤ α) :
    ⟪totalRiemGrad A_comp W, grassmannLog W W_star⟫_ℝ ≤
      -(2 * α / Real.tan α) * (totalObj A_comp W - optObjValue k (le_of_lt hkd) hA) := by
  have hlt : ∀ i : Fin k, Matrix.principalAngle W W_star i < Real.pi / 2 := fun i ↦
    lt_of_le_of_lt ((Matrix.principalAngle_monotone W W_star (by omega)).trans hangle) hα_lt
  have hwqc := totalObj_weak_quasi_convex hk1 hkd hA hW_star hmin hW hlt
  dsimp only at hwqc
  let θ_max := Matrix.principalAngle W W_star (k - 1)
  have hgap_nn : 0 ≤ totalObj A_comp W - optObjValue k (le_of_lt hkd) hA :=
    totalObj_sub_optObjValue_nonneg hk1 hkd hA hW
  rcases eq_or_lt_of_le (Matrix.principalAngle_nonneg W W_star (k - 1)) with hθ0 | hθ_pos
  · rw [← hθ0, mul_zero, zero_div, neg_zero, zero_mul] at hwqc
    have hcoeff_nn : 0 ≤ 2 * α / Real.tan α := by
      rcases eq_or_lt_of_le hα_nn with rfl | hα_pos
      · simp
      · exact div_nonneg (by positivity) (Real.tan_pos_of_pos_of_lt_pi_div_two hα_pos hα_lt).le
    have hrhs_le :
        -(2 * α / Real.tan α) * (totalObj A_comp W - optObjValue k (le_of_lt hkd) hA) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcoeff_nn) hgap_nn
    have hgap0 : totalObj A_comp W - optObjValue k (le_of_lt hkd) hA = 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [totalObj_def, optObjValue_def, Matrix.trace]; simp
      · obtain ⟨Q₁, R, U, hQ₁t, hQ₁, hRt, hR, hWU, hUtU, hframe⟩ :=
          Matrix.exists_grassmann_geodesic_frame hW hW_star
        have hall0 : ∀ j : Fin k, Matrix.principalAngle W W_star j = 0 := fun j ↦
          le_antisymm ((Matrix.principalAngle_monotone W W_star (by omega)).trans hθ0.symm.le)
            (Matrix.principalAngle_nonneg W W_star j)
        have hU0 : U = 0 := by
          ext l j
          have h := hUtU j j
          simp only [hall0 j, lt_self_iff_false, and_false, ↓reduceIte, Matrix.mul_apply,
            Matrix.transpose_apply, ← sq] at h
          exact sq_eq_zero_iff.mp
            ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg _).mp h l (Finset.mem_univ l))
        have hdiag1 : Matrix.diagonal
            (fun j : Fin k ↦ Real.cos (Matrix.principalAngle W W_star j)) = 1 := by
          ext i j; by_cases hij : i = j
          · subst hij; simp [hall0 i]
          · simp [hij]
        rw [hU0, Matrix.zero_mul, add_zero, hdiag1, Matrix.mul_one] at hframe
        have hW'_eq : W_star = W * (Q₁ * Rᵀ) := by
          calc
            W_star = (W_star * R) * Rᵀ := by rw [Matrix.mul_assoc, hR, Matrix.mul_one]
            _ = W * (Q₁ * Rᵀ) := by rw [hframe, Matrix.mul_assoc]
        have hQR_orth : (Q₁ * Rᵀ) * (Q₁ * Rᵀ)ᵀ = 1 := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Rᵀ R, hRt, Matrix.one_mul, hQ₁]
        rw [← hmin, hW'_eq, totalObj_mul_orthogonal A_comp W hQR_orth, sub_self]
    rw [hgap0, mul_zero]; exact hwqc
  · have hmono := div_tan_le_div_tan_of_le hθ_pos hangle hα_lt
    have hcoeff_le : -(2 * θ_max / Real.tan θ_max) ≤ -(2 * α / Real.tan α) := by
      have h2 : 2 * α / Real.tan α ≤ 2 * θ_max / Real.tan θ_max := by
        simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hmono (zero_le_two : (0 : ℝ) ≤ 2)
      linarith
    exact hwqc.trans (mul_le_mul_of_nonneg_right hcoeff_le hgap_nn)

end WeakQuasiConvexity


end Papers.arxiv_2608_04406
