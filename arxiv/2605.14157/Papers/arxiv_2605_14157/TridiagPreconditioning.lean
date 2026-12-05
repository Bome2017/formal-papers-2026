module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif,
   "Classification of Double Saddle-Point Systems", arXiv:2605.14157 (v2),
   https://arxiv.org/abs/2605.14157. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Minpoly.Field
public import Papers.arxiv_2605_14157.TridiagDiagMultiplicities

/-!
# General Preconditioner Bounds, Block-Triangular Minimal Polynomials, and Shift-Splitting

Formalization of Sections 5.2.1 (Theorem 13), 5.2.2 (Proposition 3), and 5.3
(shift-splitting) of Susanne Bradley and Chen Greif (`arXiv:2605.14157v2`), verified under standard
Lean axioms:

1. **General block-diagonal preconditioner bounds (Theorem 13, `\label{thm:bounds_triSC_prec}`)**:
   energy-estimate enclosure of every real eigenpair and complex spectrum point of
   $(\mathcal{P}_D^t)^{-1}\mathcal{T}$ inside
   $[-(1+\sqrt{5})/2, (1-\sqrt{5})/2] \cup [2\cos(3\pi/7), 2\cos(\pi/7)]$ whenever $A_1 \succ 0$,
   $A_2, A_3 \succeq 0$, and $S_{t,1}, S_{t,2} \succ 0$ (`eigenpair_normTridiag_mem_Icc_union`,
   `eigenpair_tridiagDiagPrecond_mem_of_posDef`, `eigenpair_tridiagDiagPrecond_mem`,
   `spectrum_complex_tridiagDiagPrecond_inv_mul`,
   `spectrum_complex_tridiagDiagPrecond_inv_mul_of_hasFullRowRank`, and non-vacuous witness
   `thm13_positive_reg_witness`).
2. **Block-triangular preconditioner $\mathcal{P}_T^t$ (Proposition 3)**: block formula
   (`tridiagTriPrecond_eq_fromBlocks₃`), invertibility (`isUnit_tridiagTriPrecond`),
   right-preconditioned identity $\mathcal{T}(\mathcal{P}_T^t)^{-1} = \mathcal{L}_t$
   (`tridiagMatrix_mul_tridiagTriPrecond_inv`), cubic nilpotency
   (`tridiagMatrix_mul_tridiagTriPrecond_inv_sub_one_cube`), divisibility
   (`minpoly_tridiagMatrix_mul_tridiagTriPrecond_inv_dvd`), general $(\lambda - 1)^3$ minimal
   polynomial characterization (`minpoly_tridiagMatrix_mul_tridiagTriPrecond_inv_eq_iff`, holding
   iff `B₂ * (tridiagSchur₁ A₁ A₂ B₁)⁻¹ * (B₁ * A₁⁻¹) ≠ 0`), sufficient criterion
   (`tridiagMatrix_mul_tridiagTriPrecond_inv_minpoly_eq_cube`), and standing full-row-rank
   Proposition 3 (`tridiagMatrix_mul_tridiagTriPrecond_inv_minpoly_eq_cube_of_hasFullRowRank`).
3. **Shift-splitting & block-row-(2,3) negation (Section 5.3)**:
   `tridiagMatrix_shiftSplitting`, `blockDiag₃_neg₂₃_mul_tridiagMatrix`, and
   `neg₂₃_tridiagMatrix_shiftSplitting`.

## References

- `bg_arxiv_R.tex` (`arXiv:2605.14157v2`): Section 5.2.1
  (Theorem 13 `\label{thm:bounds_triSC_prec}`, lines 1938–1950), Section 5.2.2 (Proposition 3,
  lines 1952–1983), and Section 5.3 (`\label{sec:prec_other}`, lines 1989–2013).
-/

public section

namespace Papers.arxiv_2605_14157

open Matrix Polynomial
open scoped MatrixOrder

/-! ### 1. General Eigenvalue Bounds for $(\mathcal{P}_D^t)^{-1}\mathcal{T}$ (Theorem 13) -/

section Theorem13

private lemma heptagon_eval_pos_of_lt {x : ℝ} (hx₀ : 0 < x)
    (hx₁ : x < 2 * Real.cos (3 * Real.pi / 7)) :
    0 < x ^ 3 - x ^ 2 - 2 * x + 1 := by
  have hord := heptagonCubic_roots_strict_order
  have hev : x ^ 3 - x ^ 2 - 2 * x + 1 =
      (x - 2 * Real.cos (5 * Real.pi / 7)) * (x - 2 * Real.cos (3 * Real.pi / 7)) *
        (x - 2 * Real.cos (Real.pi / 7)) := by
    rw [← eval_heptagonCubic, heptagonCubic_eq_prod]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
  rw [hev]
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)

private lemma heptagon_eval_pos_of_gt {x : ℝ} (hx : 2 * Real.cos (Real.pi / 7) < x) :
    0 < x ^ 3 - x ^ 2 - 2 * x + 1 := by
  have hord := heptagonCubic_roots_strict_order
  have hev : x ^ 3 - x ^ 2 - 2 * x + 1 =
      (x - 2 * Real.cos (5 * Real.pi / 7)) * (x - 2 * Real.cos (3 * Real.pi / 7)) *
        (x - 2 * Real.cos (Real.pi / 7)) := by
    rw [← eval_heptagonCubic, heptagonCubic_eq_prod]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
  rw [hev]
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

private lemma normTridiag_eigenpair_bounds_aux {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype n₃] [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    {B₁t : Matrix n₂ n₁ ℝ} {B₂t : Matrix n₃ n₂ ℝ} {A₂t : Matrix n₂ n₂ ℝ} {A₃t : Matrix n₃ n₃ ℝ}
    (hA₂t : A₂t.PosSemidef) (hA₃t : A₃t.PosSemidef)
    (hS₁_id : A₂t + B₁t * B₁tᵀ = 1) (hS₂_id : A₃t + B₂t * B₂tᵀ = 1)
    {μ : ℝ} {v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ} (hv : v ≠ 0)
    (heig : Matrix.fromBlocks3 1 B₁tᵀ 0 B₁t (-A₂t) B₂tᵀ 0 B₂t A₃t *ᵥ v = μ • v) :
    μ ∈ Set.Icc (-(1 + Real.sqrt 5) / 2) ((1 - Real.sqrt 5) / 2) ∪
      Set.Icc (2 * Real.cos (3 * Real.pi / 7)) (2 * Real.cos (Real.pi / 7)) := by
  set x₁ : n₁ → ℝ := v ∘ Sum.inl ∘ Sum.inl
  set x₂ : n₂ → ℝ := v ∘ Sum.inl ∘ Sum.inr
  set x₃ : n₃ → ℝ := v ∘ Sum.inr
  rw [eq_vec3 v] at hv heig
  rw [Matrix.fromBlocks3_mulVec_vec3, Matrix.vec3_smul, Matrix.vec3_ext_iff] at heig
  simp only [one_mulVec, zero_mulVec, add_zero, zero_add, neg_mulVec] at heig
  rcases heig with ⟨eq₁, eq₂, eq₃⟩
  set a : ℝ := x₂ ⬝ᵥ x₂
  set b : ℝ := x₃ ⬝ᵥ x₃
  set α : ℝ := x₂ ⬝ᵥ (A₂t *ᵥ x₂)
  set β : ℝ := x₃ ⬝ᵥ (A₃t *ᵥ x₃)
  have ha_nn : 0 ≤ a := dotProduct_self_nonneg_real x₂
  have hb_nn : 0 ≤ b := dotProduct_self_nonneg_real x₃
  have hα_nn : 0 ≤ α := by simpa [α, star_trivial] using hA₂t.dotProduct_mulVec_nonneg x₂
  have hβ_nn : 0 ≤ β := by simpa [β, star_trivial] using hA₃t.dotProduct_mulVec_nonneg x₃
  have hB₁_norm : α + (B₁tᵀ *ᵥ x₂) ⬝ᵥ (B₁tᵀ *ᵥ x₂) = a := by
    have h1 : (B₁tᵀ *ᵥ x₂) ⬝ᵥ (B₁tᵀ *ᵥ x₂) = x₂ ⬝ᵥ ((B₁t * B₁tᵀ) *ᵥ x₂) := by
      rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec_comm B₁t]
    rw [h1, ← dotProduct_add, ← add_mulVec, hS₁_id, one_mulVec]
  have hB₂_norm : β + (B₂tᵀ *ᵥ x₃) ⬝ᵥ (B₂tᵀ *ᵥ x₃) = b := by
    have h1 : (B₂tᵀ *ᵥ x₃) ⬝ᵥ (B₂tᵀ *ᵥ x₃) = x₃ ⬝ᵥ ((B₂t * B₂tᵀ) *ᵥ x₃) := by
      rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec_comm B₂t]
    rw [h1, ← dotProduct_add, ← add_mulVec, hS₂_id, one_mulVec]
  have hα_le : α ≤ a := by linarith [dotProduct_self_nonneg_real (B₁tᵀ *ᵥ x₂)]
  have hβ_le : β ≤ b := by linarith [dotProduct_self_nonneg_real (B₂tᵀ *ᵥ x₃)]
  have hx₂B₂ : x₂ ⬝ᵥ (B₂tᵀ *ᵥ x₃) = μ * b - β := by
    have h3 : x₃ ⬝ᵥ (B₂t *ᵥ x₂) + x₃ ⬝ᵥ (A₃t *ᵥ x₃) = μ * (x₃ ⬝ᵥ x₃) := by
      simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul] using congr_arg (x₃ ⬝ᵥ ·) eq₃
    rw [← dotProduct_transpose_mulVec_comm B₂t x₂ x₃] at h3
    change x₂ ⬝ᵥ (B₂tᵀ *ᵥ x₃) + β = μ * b at h3
    linarith only [h3]
  have hcs : (μ * b - β) ^ 2 ≤ a * (b - β) := by
    have hcs0 : (x₂ ⬝ᵥ (B₂tᵀ *ᵥ x₃)) ^ 2 ≤
        (x₂ ⬝ᵥ x₂) * ((B₂tᵀ *ᵥ x₃) ⬝ᵥ (B₂tᵀ *ᵥ x₃)) := by
      simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x₂ (B₂tᵀ *ᵥ x₃)
    change (x₂ ⬝ᵥ (B₂tᵀ *ᵥ x₃)) ^ 2 ≤ a * ((B₂tᵀ *ᵥ x₃) ⬝ᵥ (B₂tᵀ *ᵥ x₃)) at hcs0
    rw [hx₂B₂, show (B₂tᵀ *ᵥ x₃) ⬝ᵥ (B₂tᵀ *ᵥ x₃) = b - β by linarith only [hB₂_norm]] at hcs0
    exact hcs0
  have heq₂_vec :
      ((1 + μ - μ ^ 2) • x₂ - μ • (A₂t *ᵥ x₂)) = (1 - μ) • (B₂tᵀ *ᵥ x₃) := by
    have eq₁' : x₁ + B₁tᵀ *ᵥ x₂ = μ • x₁ := eq₁
    have eq₂' : B₁t *ᵥ x₁ + -(A₂t *ᵥ x₂) + B₂tᵀ *ᵥ x₃ = μ • x₂ := eq₂
    have h1s : (1 - μ) • x₁ = -(B₁tᵀ *ᵥ x₂) := by
      ext i; have hi := congr_fun eq₁' i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi ⊢; linarith
    have hB₁x₁ : (1 - μ) • (B₁t *ᵥ x₁) = A₂t *ᵥ x₂ - x₂ := by
      rw [← mulVec_smul, h1s, mulVec_neg, mulVec_mulVec,
        show B₁t * B₁tᵀ = 1 - A₂t from eq_sub_of_add_eq' hS₁_id, sub_mulVec, one_mulVec]
      ext j; simp only [Pi.neg_apply, Pi.sub_apply]; ring
    ext j
    have hj := congr_arg ((1 - μ) * ·) (congr_fun eq₂' j)
    have hjb := congr_fun hB₁x₁ j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hj hjb ⊢
    linear_combination -hj + hjb
  have hstar : (1 - μ) * (μ * b - β) = (1 + μ - μ ^ 2) * a - μ * α := by
    have h := congr_arg (x₂ ⬝ᵥ ·) heq₂_vec
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hx₂B₂] at h
    exact h.symm
  have htriv : μ ≠ 1 → a = 0 → b = 0 → False := fun hne ha0 hb0 ↦ hv <| by
    have eq₁' : x₁ + B₁tᵀ *ᵥ x₂ = μ • x₁ := eq₁
    have hx₂0 : x₂ = 0 := dotProduct_self_eq_zero.mp ha0
    have hx₃0 : x₃ = 0 := dotProduct_self_eq_zero.mp hb0
    have hx₁0 : x₁ = 0 := by
      ext i; have hi := congr_fun eq₁' i
      simp only [hx₂0, mulVec_zero, Pi.add_apply, Pi.zero_apply, add_zero, Pi.smul_apply,
        smul_eq_mul] at hi
      exact (mul_eq_zero.mp (by linarith only [hi] : (1 - μ) * x₁ i = 0)).resolve_left
        (sub_ne_zero.mpr hne.symm)
    change Matrix.vec3 x₁ x₂ x₃ = 0
    rw [hx₁0, hx₂0, hx₃0, Matrix.vec3_zero]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_pos : 0 < Real.sqrt 5 := by positivity
  have hord := heptagonCubic_roots_strict_order
  by_contra hnot
  rw [Set.mem_union, Set.mem_Icc, Set.mem_Icc, not_or, not_and_or, not_and_or] at hnot
  rcases hnot with ⟨hL | hL, hR | hR⟩
  · push Not at hL hR
    set c : ℝ := -μ
    have hc_gt : (1 + Real.sqrt 5) / 2 < c := by dsimp [c]; linarith only [hL]
    have hc_gt1 : 1 < c := by linarith only [hc_gt, hord]
    have hc_quad : 0 < c ^ 2 - c - 1 := by nlinarith only [hc_gt, hsq5, hsqrt5_pos]
    have hlin : (c - 1) * a ≤ c * b + β := by
      have hmul : (1 + c) * ((c - 1) * a) ≤ (1 + c) * (c * b + β) := by
        have h1 : (1 + c) * (c * b + β) = (c ^ 2 + c - 1) * a - c * α := by
          dsimp [c] at *; linear_combination -hstar
        nlinarith only [h1, hα_le, hc_gt1]
      exact le_of_mul_le_mul_left hmul (by linarith only [hc_gt1])
    by_cases hb0 : b = 0
    · have hβ0 : β = 0 := le_antisymm (hb0 ▸ hβ_le) hβ_nn
      have hlin' : (c - 1) * a ≤ 0 := by rwa [hb0, hβ0, mul_zero, add_zero] at hlin
      have ha0 : a = 0 := le_antisymm (by nlinarith only [hlin', hc_gt1]) ha_nn
      exact htriv (by dsimp [c] at hc_gt1; linarith only [hc_gt1]) ha0 hb0
    · have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
      have hcb_pos : 0 < c * b + β := by nlinarith only [hc_gt1, hb_pos, hβ_nn]
      have hcs' : (c * b + β) ^ 2 ≤ a * (b - β) := by
        have heq : (c * b + β) ^ 2 = (μ * b - β) ^ 2 := by dsimp [c]; ring
        rw [heq]; exact hcs
      have hprod : (c - 1) * (c * b + β) ^ 2 ≤ (c * b + β) * (b - β) := by
        have h1 := mul_le_mul_of_nonneg_right hlin (sub_nonneg.mpr hβ_le)
        have h2 := mul_le_mul_of_nonneg_left hcs' (sub_pos.mpr hc_gt1).le
        linarith only [h1, h2]
      have hred : (c - 1) * (c * b + β) ≤ b - β :=
        le_of_mul_le_mul_right (by linarith only [hprod]) hcb_pos
      have hbad : (c ^ 2 - c - 1) * b + c * β ≤ 0 := by linarith only [hred]
      have h3 := mul_pos hc_quad hb_pos
      have h4 : 0 ≤ c * β := mul_nonneg (by linarith only [hc_gt1]) hβ_nn
      linarith only [hbad, h3, h4]
  · push Not at hL hR; linarith only [hL, hR, hord]
  · push Not at hL hR
    have h1m : 0 < 1 - μ := by linarith only [hR, hord]
    have hquad : 0 < 1 + μ - μ ^ 2 := by nlinarith only [hL, hR, hord, hsq5]
    by_cases hμ0 : μ ≤ 0
    · have hLHS : (1 - μ) * (μ * b - β) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h1m.le (by nlinarith only [hμ0, hb_nn, hβ_nn])
      have hRHS : 0 ≤ (1 + μ - μ ^ 2) * a - μ * α := by
        nlinarith only [hquad, ha_nn, hμ0, hα_nn]
      have hqa : (1 + μ - μ ^ 2) * a ≤ 0 := by nlinarith only [hstar, hLHS, hμ0, hα_nn]
      have ha0 : a = 0 := le_antisymm (by nlinarith only [hqa, hquad]) ha_nn
      have h0eq : (1 - μ) * (μ * b - β) = 0 := by linarith only [hstar, ha0, hLHS, hRHS]
      have hmb : μ * b - β = 0 := (mul_eq_zero.mp h0eq).resolve_left h1m.ne'
      have hx₂0 : x₂ = 0 := dotProduct_self_eq_zero.mp ha0
      have eq₂' : B₁t *ᵥ x₁ + -(A₂t *ᵥ x₂) + B₂tᵀ *ᵥ x₃ = μ • x₂ := eq₂
      have hB₂t_x₃ : B₂tᵀ *ᵥ x₃ = 0 := by
        have hx₁0 : x₁ = 0 := by
          have eq₁' : x₁ + B₁tᵀ *ᵥ x₂ = μ • x₁ := eq₁
          ext i; have hi := congr_fun eq₁' i
          simp only [hx₂0, mulVec_zero, Pi.add_apply, Pi.zero_apply, add_zero, Pi.smul_apply,
            smul_eq_mul] at hi
          exact (mul_eq_zero.mp (by linarith only [hi] : (1 - μ) * x₁ i = 0)).resolve_left h1m.ne'
        ext j; have hj := congr_fun eq₂' j
        simp only [hx₁0, hx₂0, mulVec_zero, zero_add, neg_zero, add_zero, smul_zero,
          Pi.add_apply, Pi.zero_apply] at hj
        exact hj
      have hβ_eq : β = b := by
        have hz : (B₂tᵀ *ᵥ x₃) ⬝ᵥ (B₂tᵀ *ᵥ x₃) = 0 := by rw [hB₂t_x₃, dotProduct_zero]
        linarith only [hB₂_norm, hz]
      have hb0 : b = 0 := by
        by_contra hbne
        have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hbne)
        nlinarith only [hmb, hβ_eq, hμ0, hb_pos]
      exact htriv (by linarith only [h1m]) ha0 hb0
    · push Not at hμ0
      have hμ_lt1 : μ < 1 := by linarith only [hR, hord]
      let H : Matrix n₂ n₂ ℝ := (1 + μ - μ ^ 2) • 1 - μ • A₂t
      have hH_symm : H.IsSymm :=
        ((isSymm_one (α := ℝ)).smul _).sub (hA₂t.isHermitian.isSymm.smul _)
      have hH_lo : ∀ u : n₂ → ℝ, 0 ≤ u ⬝ᵥ (H *ᵥ u) := fun u ↦ by
        simp only [H, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul]
        have huA : 0 ≤ u ⬝ᵥ (A₂t *ᵥ u) := by
          simpa [star_trivial] using hA₂t.dotProduct_mulVec_nonneg u
        have huB : u ⬝ᵥ (A₂t *ᵥ u) ≤ u ⬝ᵥ u := by
          have hsub : 0 ≤ u ⬝ᵥ ((1 - A₂t) *ᵥ u) := by
            rw [← eq_sub_of_add_eq' hS₁_id]
            simpa [star_trivial] using
              (posSemidef_self_mul_conjTranspose B₁t).dotProduct_mulVec_nonneg u
          simp only [sub_mulVec, one_mulVec, dotProduct_sub] at hsub; linarith only [hsub]
        have h1 : (1 - μ ^ 2) * (u ⬝ᵥ u) ≤
            (1 + μ - μ ^ 2) * (u ⬝ᵥ u) - μ * (u ⬝ᵥ (A₂t *ᵥ u)) := by
          nlinarith only [hμ0, huB]
        have h2 : 0 ≤ (1 - μ ^ 2) * (u ⬝ᵥ u) :=
          mul_nonneg (by nlinarith only [hμ0, hμ_lt1]) (dotProduct_self_nonneg_real u)
        linarith only [h1, h2]
      have hH_hi : ∀ u : n₂ → ℝ, u ⬝ᵥ (H *ᵥ u) ≤ (1 + μ - μ ^ 2) * (u ⬝ᵥ u) := fun u ↦ by
        simp only [H, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul]
        have huA : 0 ≤ u ⬝ᵥ (A₂t *ᵥ u) := by
          simpa [star_trivial] using hA₂t.dotProduct_mulVec_nonneg u
        nlinarith only [hμ0, huA]
      have hHx₂ : H *ᵥ x₂ = (1 - μ) • (B₂tᵀ *ᵥ x₃) := by
        simpa [H, sub_mulVec, smul_mulVec, one_mulVec] using heq₂_vec
      have hineq := hH_symm.dotProduct_mulVec_self_le_of_nonneg hH_lo hquad.le hH_hi x₂
      have hHx₂_dot : (H *ᵥ x₂) ⬝ᵥ (H *ᵥ x₂) = (1 - μ) ^ 2 * (b - β) := by
        rw [hHx₂, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        nlinarith only [hB₂_norm]
      have hx₂Hx₂ : x₂ ⬝ᵥ (H *ᵥ x₂) = (1 - μ) * (μ * b - β) := by
        rw [hHx₂, dotProduct_smul, smul_eq_mul, hx₂B₂]
      rw [hHx₂_dot, hx₂Hx₂] at hineq
      have hred : (1 - μ) * (b - β) ≤ (1 + μ - μ ^ 2) * (μ * b - β) :=
        le_of_mul_le_mul_left (by nlinarith only [hineq]) (sub_pos.mpr hμ_lt1)
      have hbad : (μ ^ 3 - μ ^ 2 - 2 * μ + 1) * b + μ * (2 - μ) * β ≤ 0 := by linarith only [hred]
      have hcub := heptagon_eval_pos_of_lt hμ0 hR
      by_cases hb0 : b = 0
      · have hβ0 : β = 0 := le_antisymm (hb0 ▸ hβ_le) hβ_nn
        have hH0 : x₂ ⬝ᵥ (H *ᵥ x₂) = 0 := by rw [hx₂Hx₂, hb0, hβ0]; ring
        have hHval : x₂ ⬝ᵥ (H *ᵥ x₂) = (1 + μ - μ ^ 2) * a - μ * α := by
          simp only [H, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
            smul_eq_mul]; rfl
        have ha_prod : (1 - μ ^ 2) * a ≤ 0 := by
          have h1 : (1 - μ ^ 2) * a ≤ (1 + μ - μ ^ 2) * a - μ * α := by
            nlinarith only [hμ0, hμ_lt1, hα_le]
          linarith only [h1, hHval, hH0]
        have h1m2 : 0 < 1 - μ ^ 2 := by nlinarith only [hμ0, hμ_lt1]
        have ha0 : a = 0 := le_antisymm (by nlinarith only [ha_prod, h1m2]) ha_nn
        exact htriv hμ_lt1.ne ha0 hb0
      · have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
        have hβ_term : 0 ≤ μ * (2 - μ) * β := mul_nonneg (by nlinarith only [hμ0, hμ_lt1]) hβ_nn
        have hcub_term := mul_pos hcub hb_pos
        linarith only [hbad, hβ_term, hcub_term]
  · push Not at hL hR
    have hμ_gt : (1 + Real.sqrt 5) / 2 < μ := by linarith only [hR, hord]
    have hμ_gt1 : 1 < μ := by linarith only [hμ_gt, hord]
    have hquad : 0 < μ ^ 2 - μ - 1 := by nlinarith only [hμ_gt, hsq5, hsqrt5_pos]
    have hlin : (μ ^ 2 - μ - 1) * a ≤ (μ - 1) * (μ * b - β) := by
      nlinarith only [hstar, hμ_gt1, hα_nn]
    by_cases hb0 : b = 0
    · have hβ0 : β = 0 := le_antisymm (hb0 ▸ hβ_le) hβ_nn
      have hlin' : (μ ^ 2 - μ - 1) * a ≤ 0 := by
        rwa [hb0, hβ0, mul_zero, sub_zero, mul_zero] at hlin
      have ha0 : a = 0 := le_antisymm (by nlinarith only [hlin', hquad]) ha_nn
      exact htriv hμ_gt1.ne' ha0 hb0
    · have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
      have hmb_pos : 0 < μ * b - β := by nlinarith only [hμ_gt1, hb_pos, hβ_le]
      have hprod : (μ ^ 2 - μ - 1) * (μ * b - β) ^ 2 ≤ (μ - 1) * (μ * b - β) * (b - β) := by
        have h1 := mul_le_mul_of_nonneg_right hlin (sub_nonneg.mpr hβ_le)
        have h2 := mul_le_mul_of_nonneg_left hcs hquad.le
        linarith only [h1, h2]
      have hred : (μ ^ 2 - μ - 1) * (μ * b - β) ≤ (μ - 1) * (b - β) :=
        le_of_mul_le_mul_right (by linarith only [hprod]) hmb_pos
      have hcub_le : (μ ^ 3 - μ ^ 2 - 2 * μ + 1) * b ≤ μ * (μ - 2) * β := by linarith only [hred]
      have hcub := heptagon_eval_pos_of_gt hR
      by_cases hμ2 : μ ≤ 2
      · have hrhs : μ * (μ - 2) * β ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by linarith only [hμ_gt1]) (by linarith only [hμ2]))
            hβ_nn
        nlinarith only [hcub_le, hcub, hb_pos, hrhs]
      · push Not at hμ2
        have hrhs : μ * (μ - 2) * β ≤ μ * (μ - 2) * b :=
          mul_le_mul_of_nonneg_left hβ_le (by positivity)
        have hbad : (μ - 1) * (μ ^ 2 - μ - 1) * b ≤ 0 := by linarith only [hcub_le, hrhs]
        nlinarith only [hbad, mul_pos (mul_pos (sub_pos.mpr hμ_gt1) hquad) hb_pos]

variable {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
  [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
  {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
  {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₂ ℝ}

/-- Every real eigenpair of the normalized symmetric operator `normTridiag A₁ A₂ A₃ B₁ B₂` has
eigenvalue in $[-(1+\sqrt{5})/2, (1-\sqrt{5})/2] \cup [2\cos(3\pi/7), 2\cos(\pi/7)]$. -/
theorem eigenpair_normTridiag_mem_Icc_union
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hS₁ : (tridiagSchur₁ A₁ A₂ B₁).PosDef)
    (hS₂ : (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂).PosDef)
    {μ : ℝ} {v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ} (hv : v ≠ 0)
    (heig : normTridiag A₁ A₂ A₃ B₁ B₂ *ᵥ v = μ • v) :
    μ ∈ Set.Icc (-(1 + Real.sqrt 5) / 2) ((1 - Real.sqrt 5) / 2) ∪
      Set.Icc (2 * Real.cos (3 * Real.pi / 7)) (2 * Real.cos (Real.pi / 7)) := by
  have hS₁_id : normA₂ A₁ A₂ B₁ + normB₁ A₁ A₂ B₁ * (normB₁ A₁ A₂ B₁)ᵀ = 1 := by
    have h1 : (A₂ + B₁ * A₁⁻¹ * B₁ᵀ).PosDef := by simpa only [tridiagSchur₁_def] using hS₁
    simpa only [normA₂_def, normB₁_def, tridiagSchur₁_def] using
      inv_cfcSqrt_schur_identity hA₁ h1
  have hS₂_id : normA₃ A₁ A₂ A₃ B₁ B₂ +
      normB₂ A₁ A₂ A₃ B₁ B₂ * (normB₂ A₁ A₂ A₃ B₁ B₂)ᵀ = 1 := by
    have h2 : (A₃ + B₂ * (tridiagSchur₁ A₁ A₂ B₁)⁻¹ * B₂ᵀ).PosDef := by
      simpa only [tridiagSchur₂_def] using hS₂
    simpa only [normA₃_def, normB₂_def, tridiagSchur₂_def] using
      inv_cfcSqrt_schur_identity hS₁ h2
  have hA₂t : (normA₂ A₁ A₂ B₁).PosSemidef := by
    rw [normA₂_def]; exact posSemidef_inv_cfcSqrt_conj hA₂
  have hA₃t : (normA₃ A₁ A₂ A₃ B₁ B₂).PosSemidef := by
    rw [normA₃_def]; exact posSemidef_inv_cfcSqrt_conj hA₃
  rw [normTridiag_def] at heig
  exact normTridiag_eigenpair_bounds_aux hA₂t hA₃t hS₁_id hS₂_id hv heig

/-- **Theorem 13 (`\label{thm:bounds_triSC_prec}`, general SPD Schur form)**: under $A_1 \succ 0$,
$A_2, A_3 \succeq 0$, and $S_{t,1}, S_{t,2} \succ 0$, every real eigenpair of
$(\mathcal{P}_D^t)^{-1}\mathcal{T}$ lies in
$[-(1+\sqrt{5})/2, (1-\sqrt{5})/2] \cup [2\cos(3\pi/7), 2\cos(\pi/7)]$. -/
theorem eigenpair_tridiagDiagPrecond_mem_of_posDef
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hS₁ : (tridiagSchur₁ A₁ A₂ B₁).PosDef)
    (hS₂ : (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂).PosDef)
    {μ : ℝ} {v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ} (hv : v ≠ 0)
    (heig : ((tridiagDiagPrecond A₁ A₂ A₃ B₁ B₂)⁻¹ *
      tridiagMatrix A₁ A₂ A₃ B₁ B₂) *ᵥ v = μ • v) :
    μ ∈ Set.Icc (-(1 + Real.sqrt 5) / 2) ((1 - Real.sqrt 5) / 2) ∪
      Set.Icc (2 * Real.cos (3 * Real.pi / 7)) (2 * Real.cos (Real.pi / 7)) := by
  let S := diagSqrtPrecond A₁ A₂ A₃ B₁ B₂
  have hS := isUnit_diagSqrtPrecond hA₁ hS₁ hS₂
  have hconj := diagSqrtPrecond_mul_inv_diagPrecond_mul_tridiag hA₁ hS₁ hS₂
  have hSv : S *ᵥ v ≠ 0 := fun h0 ↦
    hv (mulVec_injective_of_isUnit hS (h0.trans (mulVec_zero S).symm))
  have hMeig : normTridiag A₁ A₂ A₃ B₁ B₂ *ᵥ (S *ᵥ v) = μ • (S *ᵥ v) := by
    calc normTridiag A₁ A₂ A₃ B₁ B₂ *ᵥ (S *ᵥ v)
        = (normTridiag A₁ A₂ A₃ B₁ B₂ * S) *ᵥ v := mulVec_mulVec _ _ _
      _ = (S * ((tridiagDiagPrecond A₁ A₂ A₃ B₁ B₂)⁻¹ *
            tridiagMatrix A₁ A₂ A₃ B₁ B₂)) *ᵥ v := by rw [← hconj]
      _ = S *ᵥ (((tridiagDiagPrecond A₁ A₂ A₃ B₁ B₂)⁻¹ *
            tridiagMatrix A₁ A₂ A₃ B₁ B₂) *ᵥ v) := (mulVec_mulVec _ _ _).symm
      _ = μ • (S *ᵥ v) := by rw [heig, mulVec_smul]
  exact eigenpair_normTridiag_mem_Icc_union hA₁ hA₂ hA₃ hS₁ hS₂ hSv hMeig

/-- **Theorem 13 (`\label{thm:bounds_triSC_prec}`, real eigenpairs)**: when $A_1 \succ 0$,
$A_2, A_3 \succeq 0$, $B_1$ has full row rank, and $\mathcal{T}$ is invertible, every real
eigenvalue of $(\mathcal{P}_D^t)^{-1}\mathcal{T}$ lies in
$[-(1+\sqrt{5})/2, (1-\sqrt{5})/2] \cup [2\cos(3\pi/7), 2\cos(\pi/7)]$. -/
theorem eigenpair_tridiagDiagPrecond_mem
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) (hT : IsUnit (tridiagMatrix A₁ A₂ A₃ B₁ B₂))
    {μ : ℝ} {v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ} (hv : v ≠ 0)
    (heig : ((tridiagDiagPrecond A₁ A₂ A₃ B₁ B₂)⁻¹ *
      tridiagMatrix A₁ A₂ A₃ B₁ B₂) *ᵥ v = μ • v) :
    μ ∈ Set.Icc (-(1 + Real.sqrt 5) / 2) ((1 - Real.sqrt 5) / 2) ∪
      Set.Icc (2 * Real.cos (3 * Real.pi / 7)) (2 * Real.cos (Real.pi / 7)) :=
  eigenpair_tridiagDiagPrecond_mem_of_posDef hA₁ hA₂ hA₃ (posDef_tridiagSchur₁ hA₁ hA₂ hB₁)
    ((posDef_tridiagSchur₂_iff_isUnit_tridiagMatrix hA₁ hA₂ hA₃ hB₁).mpr hT) hv heig

/-- **Theorem 13 (`\label{thm:bounds_triSC_prec}`, complex spectrum)**: under $A_1 \succ 0$,
$A_2, A_3 \succeq 0$, $B_1$ full row rank, and invertible $\mathcal{T}$, every complex eigenvalue
of $(\mathcal{P}_D^t)^{-1}\mathcal{T}$ is real and belongs to
$[-(1+\sqrt{5})/2, (1-\sqrt{5})/2] \cup [2\cos(3\pi/7), 2\cos(\pi/7)]$. -/
theorem spectrum_complex_tridiagDiagPrecond_inv_mul
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) (hT : IsUnit (tridiagMatrix A₁ A₂ A₃ B₁ B₂))
    {z : ℂ} (hz : z ∈ spectrum ℂ
      (((tridiagDiagPrecond A₁ A₂ A₃ B₁ B₂)⁻¹ * tridiagMatrix A₁ A₂ A₃ B₁ B₂).map
        Complex.ofReal)) :
    ∃ μ : ℝ, z = (μ : ℂ) ∧
      μ ∈ Set.Icc (-(1 + Real.sqrt 5) / 2) ((1 - Real.sqrt 5) / 2) ∪
        Set.Icc (2 * Real.cos (3 * Real.pi / 7)) (2 * Real.cos (Real.pi / 7)) := by
  have hP := posDef_tridiagDiagPrecond hA₁ hA₂ hA₃ hB₁ hT
  have hTsym := isSymm_tridiagMatrix hA₁.1.isSymm hA₂.1.isSymm hA₃.1.isSymm B₁ B₂
  obtain ⟨hS, hMsym, hconj⟩ := posDef_conj_hermitian hP hTsym
  obtain ⟨μ, rfl, _, hv, heig⟩ := mem_spectrum_real_of_conj_hermitian hS hMsym hconj hz
  exact ⟨μ, rfl, eigenpair_tridiagDiagPrecond_mem hA₁ hA₂ hA₃ hB₁ hT hv heig⟩

/-- **Theorem 13 under standing full-row-rank assumptions**: when $A_1 \succ 0$,
$A_2, A_3 \succeq 0$, and $B_1, B_2$ both have full row rank, every complex eigenvalue of
$(\mathcal{P}_D^t)^{-1}\mathcal{T}$ is real and lies in
$[-(1+\sqrt{5})/2, (1-\sqrt{5})/2] \cup [2\cos(3\pi/7), 2\cos(\pi/7)]$. -/
theorem spectrum_complex_tridiagDiagPrecond_inv_mul_of_hasFullRowRank
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    {z : ℂ} (hz : z ∈ spectrum ℂ
      (((tridiagDiagPrecond A₁ A₂ A₃ B₁ B₂)⁻¹ * tridiagMatrix A₁ A₂ A₃ B₁ B₂).map
        Complex.ofReal)) :
    ∃ μ : ℝ, z = (μ : ℂ) ∧
      μ ∈ Set.Icc (-(1 + Real.sqrt 5) / 2) ((1 - Real.sqrt 5) / 2) ∪
        Set.Icc (2 * Real.cos (3 * Real.pi / 7)) (2 * Real.cos (Real.pi / 7)) :=
  spectrum_complex_tridiagDiagPrecond_inv_mul hA₁ hA₂ hA₃ hB₁
    (isUnit_tridiagMatrix_of_hasFullRowRank hA₁ hA₂ hA₃ hB₁ hB₂) hz

/-- **Non-vacuous Theorem 13 witness with strictly positive $A_2, A_3$**: on `Fin 2 × Fin 2 × Fin 1`
with $A_1 = \mathrm{diag}(2, 3)$, $A_2 = \mathrm{diag}(1, 2) \succ 0$, $A_3 = [1] \succ 0$,
$B_1 = I_2$, $B_2 = [1, 1]$, all standing $\mathcal{S}^3$ and preconditioning hypotheses hold and
every eigenvalue lies in $[-(1+\sqrt{5})/2, (1-\sqrt{5})/2] \cup [2\cos(3\pi/7), 2\cos(\pi/7)]$. -/
theorem thm13_positive_reg_witness :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let A₃ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1]
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let K := (tridiagDiagPrecond A₁ A₂ A₃ B₁ B₂)⁻¹ * tridiagMatrix A₁ A₂ A₃ B₁ B₂
    IsS3Tridiag A₁ A₂ A₃ B₁ B₂ ∧ A₂.PosDef ∧ A₃.PosDef ∧
      B₁.HasFullRowRank ∧ B₂.HasFullRowRank ∧
      (tridiagDiagPrecond A₁ A₂ A₃ B₁ B₂).PosDef ∧
      (∀ z ∈ spectrum ℂ (K.map Complex.ofReal), ∃ μ : ℝ, z = (μ : ℂ) ∧
        μ ∈ Set.Icc (-(1 + Real.sqrt 5) / 2) ((1 - Real.sqrt 5) / 2) ∪
          Set.Icc (2 * Real.cos (3 * Real.pi / 7)) (2 * Real.cos (Real.pi / 7))) := by
  intro A₁ A₂ A₃ B₁ B₂ K
  have hA₁ : A₁.PosDef := Matrix.PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have hA₂ : A₂.PosDef := Matrix.PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have hA₃ : A₃.PosDef := Matrix.PosDef.diagonal (fun i ↦ by fin_cases i; norm_num)
  have hB₁ : B₁.HasFullRowRank :=
    hasFullRowRank_iff_transpose_mulVec_zero.mpr fun y hy ↦ by simpa [B₁] using hy
  have hB₂ : B₂.HasFullRowRank := hasFullRowRank_iff_transpose_mulVec_zero.mpr fun y hy ↦ by
    have h0 : B₂ 0 0 * y 0 = 0 := by simpa [B₂, mulVec, dotProduct] using congr_fun hy 0
    ext i; fin_cases i; exact (mul_eq_zero.mp h0).resolve_left (by norm_num [B₂])
  refine ⟨isS3Tridiag_of_hasFullRowRank hA₁ hA₂.posSemidef hA₃.posSemidef hB₁ hB₂,
    hA₂, hA₃, hB₁, hB₂,
    posDef_tridiagDiagPrecond_of_hasFullRowRank hA₁ hA₂.posSemidef hA₃.posSemidef hB₁ hB₂,
    fun z hz ↦ spectrum_complex_tridiagDiagPrecond_inv_mul_of_hasFullRowRank
      hA₁ hA₂.posSemidef hA₃.posSemidef hB₁ hB₂ hz⟩

end Theorem13

/-! ### 2. Block-Triangular Preconditioner $\mathcal{P}_T^t$ (Proposition 3) -/

section Proposition3

variable {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
  [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
  {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
  {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₂ ℝ}

/-- Explicit $3 \times 3$ block form of $\mathcal{P}_T^t := \mathcal{D}_t \mathcal{L}_t^T$ when
$A_1$ and $S_{t,1}$ are invertible (Section 5.2.2, lines 1955–1961). -/
theorem tridiagTriPrecond_eq_fromBlocks₃ (hA₁s : A₁.IsSymm) (hS₁s : (tridiagSchur₁ A₁ A₂ B₁).IsSymm)
    (hA₁ : IsUnit A₁) (hS₁ : IsUnit (tridiagSchur₁ A₁ A₂ B₁)) :
    tridiagTriPrecond A₁ A₂ A₃ B₁ B₂ =
      Matrix.fromBlocks3 A₁ B₁ᵀ 0 0 (-tridiagSchur₁ A₁ A₂ B₁) B₂ᵀ 0 0
        (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂) := by
  let _ : Invertible A₁ := hA₁.invertible
  let _ : Invertible (tridiagSchur₁ A₁ A₂ B₁) := hS₁.invertible
  have hA1inv : (A₁⁻¹)ᵀ = A₁⁻¹ := by rw [transpose_nonsing_inv, hA₁s.eq]
  have hS1inv : ((tridiagSchur₁ A₁ A₂ B₁)⁻¹)ᵀ = (tridiagSchur₁ A₁ A₂ B₁)⁻¹ := by
    rw [transpose_nonsing_inv, hS₁s.eq]
  rw [tridiagTriPrecond_def, tridiagD_def, tridiagL_def, blockDiag₃_def]
  simp only [Matrix.fromBlocks3_transpose, Matrix.fromBlocks3_mul, Matrix.fromBlocks3_ext_iff,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add, transpose_one,
    transpose_zero, transpose_neg, transpose_mul, hA1inv, hS1inv, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, neg_zero]
  refine ⟨trivial, by rw [← Matrix.mul_assoc, mul_inv_of_invertible, Matrix.one_mul], trivial,
    trivial, trivial, ?_, trivial, trivial, trivial⟩
  rw [← Matrix.mul_assoc, mul_inv_of_invertible, Matrix.one_mul]

/-- Invertibility of $\mathcal{P}_T^t = \mathcal{D}_t \mathcal{L}_t^T$ whenever $A_1$,
$S_{t,1}$, and $S_{t,2}$ are invertible. -/
theorem isUnit_tridiagTriPrecond (hA₁ : IsUnit A₁) (hS₁ : IsUnit (tridiagSchur₁ A₁ A₂ B₁))
    (hS₂ : IsUnit (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂)) :
    IsUnit (tridiagTriPrecond A₁ A₂ A₃ B₁ B₂) := by
  rw [tridiagTriPrecond_def, IsUnit.mul_iff]
  refine ⟨?_, ?_⟩
  · rw [tridiagD_def, isUnit_blockDiag₃_iff, IsUnit.neg_iff]
    exact ⟨hA₁, hS₁, hS₂⟩
  · rw [isUnit_iff_isUnit_det, det_transpose, det_tridiagL]; exact isUnit_one

/-- Exact right-preconditioned identity $\mathcal{T} (\mathcal{P}_T^t)^{-1} = \mathcal{L}_t$
(Proposition 3 proof). -/
theorem tridiagMatrix_mul_tridiagTriPrecond_inv (hA₁s : A₁.IsSymm) (hA₂s : A₂.IsSymm)
    (hA₁ : IsUnit A₁) (hS₁ : IsUnit (tridiagSchur₁ A₁ A₂ B₁))
    (hS₂ : IsUnit (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂)) :
    tridiagMatrix A₁ A₂ A₃ B₁ B₂ * (tridiagTriPrecond A₁ A₂ A₃ B₁ B₂)⁻¹ =
      tridiagL A₁ A₂ B₁ B₂ := by
  let _ : Invertible (tridiagTriPrecond A₁ A₂ A₃ B₁ B₂) :=
    (isUnit_tridiagTriPrecond hA₁ hS₁ hS₂).invertible
  calc tridiagMatrix A₁ A₂ A₃ B₁ B₂ * (tridiagTriPrecond A₁ A₂ A₃ B₁ B₂)⁻¹
      = tridiagL A₁ A₂ B₁ B₂ * ((tridiagD A₁ A₂ A₃ B₁ B₂ * (tridiagL A₁ A₂ B₁ B₂)ᵀ) *
          (tridiagTriPrecond A₁ A₂ A₃ B₁ B₂)⁻¹) := by
        rw [tridiagMatrix_eq_tridiagL_mul_tridiagD_mul_transpose hA₁s hA₂s hA₁ hS₁,
          Matrix.mul_assoc (tridiagL _ _ _ _), Matrix.mul_assoc (tridiagL _ _ _ _)]
    _ = tridiagL A₁ A₂ B₁ B₂ := by
        rw [← tridiagTriPrecond_def, mul_inv_of_invertible, Matrix.mul_one]

/-- Cubic nilpotency $(\mathcal{T}(\mathcal{P}_T^t)^{-1} - I)^3 = 0$ (Proposition 3). -/
theorem tridiagMatrix_mul_tridiagTriPrecond_inv_sub_one_cube (hA₁s : A₁.IsSymm) (hA₂s : A₂.IsSymm)
    (hA₁ : IsUnit A₁) (hS₁ : IsUnit (tridiagSchur₁ A₁ A₂ B₁))
    (hS₂ : IsUnit (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂)) :
    (tridiagMatrix A₁ A₂ A₃ B₁ B₂ * (tridiagTriPrecond A₁ A₂ A₃ B₁ B₂)⁻¹ - 1) ^ 3 = 0 := by
  rw [tridiagMatrix_mul_tridiagTriPrecond_inv hA₁s hA₂s hA₁ hS₁ hS₂, tridiagL_def,
    ← Matrix.fromBlocks3_one]
  simp only [Matrix.fromBlocks3_sub, sub_self, sub_zero, pow_succ, pow_zero, Matrix.one_mul,
    Matrix.fromBlocks3_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.fromBlocks3_zero]

/-- Divisibility of the minimal polynomial of $\mathcal{T}(\mathcal{P}_T^t)^{-1}$ by
$(\lambda - 1)^3$ (Proposition 3). -/
theorem minpoly_tridiagMatrix_mul_tridiagTriPrecond_inv_dvd (hA₁s : A₁.IsSymm) (hA₂s : A₂.IsSymm)
    (hA₁ : IsUnit A₁) (hS₁ : IsUnit (tridiagSchur₁ A₁ A₂ B₁))
    (hS₂ : IsUnit (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂)) :
    minpoly ℝ (tridiagMatrix A₁ A₂ A₃ B₁ B₂ * (tridiagTriPrecond A₁ A₂ A₃ B₁ B₂)⁻¹) ∣
      (Polynomial.X - 1) ^ 3 := by
  refine minpoly.dvd ℝ _ ?_
  simpa only [map_pow, map_sub, aeval_X, map_one] using
    tridiagMatrix_mul_tridiagTriPrecond_inv_sub_one_cube hA₁s hA₂s hA₁ hS₁ hS₂

/-- Exact characterization of when the minimal polynomial of $\mathcal{T}(\mathcal{P}_T^t)^{-1}$
equals $(\lambda - 1)^3$ (Proposition 3): this holds if and only if
$B_2 S_{t,1}^{-1} B_1 A_1^{-1} \ne 0$. -/
theorem minpoly_tridiagMatrix_mul_tridiagTriPrecond_inv_eq_iff (hA₁s : A₁.IsSymm) (hA₂s : A₂.IsSymm)
    (hA₁ : IsUnit A₁) (hS₁ : IsUnit (tridiagSchur₁ A₁ A₂ B₁))
    (hS₂ : IsUnit (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂)) :
    minpoly ℝ (tridiagMatrix A₁ A₂ A₃ B₁ B₂ * (tridiagTriPrecond A₁ A₂ A₃ B₁ B₂)⁻¹) =
        (Polynomial.X - 1) ^ 3 ↔
      B₂ * (tridiagSchur₁ A₁ A₂ B₁)⁻¹ * (B₁ * A₁⁻¹) ≠ 0 := by
  set T := tridiagMatrix A₁ A₂ A₃ B₁ B₂ * (tridiagTriPrecond A₁ A₂ A₃ B₁ B₂)⁻¹
  have hT_sq : (T - 1) ^ 2 =
      Matrix.fromBlocks3 0 0 0 0 0 0 (-(B₂ * (tridiagSchur₁ A₁ A₂ B₁)⁻¹ * (B₁ * A₁⁻¹))) 0 0 := by
    rw [show T = tridiagL A₁ A₂ B₁ B₂ from
        tridiagMatrix_mul_tridiagTriPrecond_inv hA₁s hA₂s hA₁ hS₁ hS₂,
      tridiagL_def, ← Matrix.fromBlocks3_one]
    simp only [Matrix.fromBlocks3_sub, sub_self, sub_zero, sq, Matrix.fromBlocks3_mul,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul]
  have hsq_eq : (T - 1) ^ 2 = 0 ↔ B₂ * (tridiagSchur₁ A₁ A₂ B₁)⁻¹ * (B₁ * A₁⁻¹) = 0 := by
    rw [hT_sq, ← Matrix.fromBlocks3_zero, Matrix.fromBlocks3_ext_iff]; simp
  constructor
  · intro hmin hprod0
    have hdvd2 : minpoly ℝ T ∣ (Polynomial.X - 1) ^ 2 := by
      refine minpoly.dvd ℝ T ?_
      simpa only [map_pow, map_sub, aeval_X, map_one] using hsq_eq.mpr hprod0
    rw [hmin] at hdvd2
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd2 (by
      intro h0
      have h1 : ((Polynomial.X - 1 : ℝ[X]) ^ 2).eval 2 = 0 := by rw [h0, Polynomial.eval_zero]
      norm_num at h1)
    have hXsub1 : (Polynomial.X - 1 : ℝ[X]) = Polynomial.X - Polynomial.C 1 := by simp
    have hlc : (Polynomial.X - Polynomial.C (1 : ℝ)).leadingCoeff = 1 :=
      (Polynomial.monic_X_sub_C (1 : ℝ)).leadingCoeff
    have hdeg3 : ((Polynomial.X - 1 : ℝ[X]) ^ 3).natDegree = 3 := by
      rw [hXsub1, Polynomial.natDegree_pow' (by rw [hlc]; norm_num),
        Polynomial.natDegree_X_sub_C, mul_one]
    have hdeg2 : ((Polynomial.X - 1 : ℝ[X]) ^ 2).natDegree = 2 := by
      rw [hXsub1, Polynomial.natDegree_pow' (by rw [hlc]; norm_num),
        Polynomial.natDegree_X_sub_C, mul_one]
    omega
  · intro hprod_ne
    have hT_sq_ne : (T - 1) ^ 2 ≠ 0 := mt hsq_eq.mp hprod_ne
    have hNontriv : Nontrivial (Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) ℝ) :=
      ⟨⟨(T - 1) ^ 2, 0, hT_sq_ne⟩⟩
    have hdvd3 := minpoly_tridiagMatrix_mul_tridiagTriPrecond_inv_dvd hA₁s hA₂s hA₁ hS₁ hS₂
    have hmon : (minpoly ℝ T).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral T)
    have hprime : Prime (Polynomial.X - 1 : ℝ[X]) := (Polynomial.irreducible_X_sub_C 1).prime
    obtain ⟨k, hk_le, hassoc⟩ := (dvd_prime_pow hprime 3).mp hdvd3
    have heq_p : minpoly ℝ T = (Polynomial.X - 1) ^ k :=
      Polynomial.eq_of_monic_of_associated hmon ((Polynomial.monic_X_sub_C 1).pow k) hassoc
    have hk_eq : k = 3 := by
      by_contra hk_ne
      have hk_le2 : k ≤ 2 := by omega
      have hdvd2 : minpoly ℝ T ∣ (Polynomial.X - 1) ^ 2 := by
        rw [heq_p]; exact pow_dvd_pow (Polynomial.X - 1) hk_le2
      rcases hdvd2 with ⟨q, hq⟩
      have hae : Polynomial.aeval T ((Polynomial.X - 1 : ℝ[X]) ^ 2) = 0 := by
        rw [hq, map_mul, minpoly.aeval, zero_mul]
      exact hT_sq_ne (by simpa only [map_pow, map_sub, aeval_X, map_one] using hae)
    rw [heq_p, hk_eq]

/-- Sufficient condition for Proposition 3: whenever $B_1$ has full row rank and $B_2 \ne 0$, the
minimal polynomial of $\mathcal{T}(\mathcal{P}_T^t)^{-1}$ equals $(\lambda - 1)^3$. -/
theorem tridiagMatrix_mul_tridiagTriPrecond_inv_minpoly_eq_cube (hA₁s : A₁.IsSymm)
    (hA₂s : A₂.IsSymm) (hA₁ : IsUnit A₁) (hB₁ : B₁.HasFullRowRank)
    (hS₁ : IsUnit (tridiagSchur₁ A₁ A₂ B₁)) (hS₂ : IsUnit (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂))
    (hB₂ : B₂ ≠ 0) :
    minpoly ℝ (tridiagMatrix A₁ A₂ A₃ B₁ B₂ * (tridiagTriPrecond A₁ A₂ A₃ B₁ B₂)⁻¹) =
      (Polynomial.X - 1) ^ 3 := by
  rw [minpoly_tridiagMatrix_mul_tridiagTriPrecond_inv_eq_iff hA₁s hA₂s hA₁ hS₁ hS₂]
  intro h0
  let _ : Invertible A₁ := hA₁.invertible
  let _ : Invertible (tridiagSchur₁ A₁ A₂ B₁) := hS₁.invertible
  let X : Matrix n₃ n₂ ℝ := B₂ * (tridiagSchur₁ A₁ A₂ B₁)⁻¹
  have h1 : X * B₁ = 0 := by
    calc X * B₁ = (X * (B₁ * A₁⁻¹)) * A₁ := by
          simp only [Matrix.mul_assoc, inv_mul_of_invertible, Matrix.mul_one]
      _ = 0 := by rw [show X * (B₁ * A₁⁻¹) = 0 from h0, Matrix.zero_mul]
  have h2 : X = 0 := by
    have htr : B₁ᵀ * Xᵀ = 0 := by rw [← transpose_mul, h1, transpose_zero]
    have htr0 : Xᵀ = 0 := by
      ext j i
      have hcol : B₁ᵀ *ᵥ (fun k ↦ Xᵀ k i) = 0 := by
        ext r; simpa [mulVec, dotProduct, Matrix.mul_apply] using congr_fun (congr_fun htr r) i
      exact congr_fun (hB₁.transpose_mulVec_eq_zero_iff.mp hcol) j
    calc X = Xᵀᵀ := (transpose_transpose X).symm
      _ = 0 := by rw [htr0, transpose_zero]
  apply hB₂
  calc B₂ = X * tridiagSchur₁ A₁ A₂ B₁ := by
        simp only [X, Matrix.mul_assoc B₂, inv_mul_of_invertible, Matrix.mul_one]
    _ = 0 := by rw [h2, Matrix.zero_mul]

/-- Standing full-row-rank form of Proposition 3 when `[Nonempty n₃]`, $A_1 \succ 0$,
$A_2, A_3 \succeq 0$, and $B_1, B_2$ have full row rank. -/
theorem tridiagMatrix_mul_tridiagTriPrecond_inv_minpoly_eq_cube_of_hasFullRowRank
    [Nonempty n₃] (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank) :
    minpoly ℝ (tridiagMatrix A₁ A₂ A₃ B₁ B₂ * (tridiagTriPrecond A₁ A₂ A₃ B₁ B₂)⁻¹) =
      (Polynomial.X - 1) ^ 3 := by
  have hS₁ : (tridiagSchur₁ A₁ A₂ B₁).PosDef := posDef_tridiagSchur₁ hA₁ hA₂ hB₁
  have hT := isUnit_tridiagMatrix_of_hasFullRowRank hA₁ hA₂ hA₃ hB₁ hB₂
  have hS₂ : (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂).PosDef :=
    (posDef_tridiagSchur₂_iff_isUnit_tridiagMatrix hA₁ hA₂ hA₃ hB₁).mpr hT
  have hB₂_ne : B₂ ≠ 0 := fun h0 ↦ by
    let j : n₃ := Classical.arbitrary n₃
    have hsing : B₂ᵀ *ᵥ Pi.single j 1 = 0 := by rw [h0, transpose_zero, zero_mulVec]
    have hzero := hB₂.transpose_mulVec_eq_zero_iff.mp hsing
    have h1 := congr_fun hzero j; simp at h1
  exact tridiagMatrix_mul_tridiagTriPrecond_inv_minpoly_eq_cube hA₁.1.isSymm hA₂.1.isSymm
    hA₁.isUnit hB₁ hS₁.isUnit hS₂.isUnit hB₂_ne

end Proposition3

/-! ### 3. Shift-Splitting and Block-Row Negation (Section 5.3) -/

section ShiftSplitting

variable {n₁ n₂ n₃ : Type*} [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]

/-- Shift-splitting decomposition $\mathcal{T} = \tfrac{1}{2}(\alpha I + \mathcal{T}) -
\tfrac{1}{2}(\alpha I - \mathcal{T})$ (Section 5.3, lines 2001–2005). -/
theorem tridiagMatrix_shiftSplitting (α : ℝ)
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) :
    tridiagMatrix A₁ A₂ A₃ B₁ B₂ =
      (1 / 2 : ℝ) • (α • (1 : Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) ℝ) +
          tridiagMatrix A₁ A₂ A₃ B₁ B₂) -
        (1 / 2 : ℝ) • (α • (1 : Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) ℝ) -
          tridiagMatrix A₁ A₂ A₃ B₁ B₂) := by
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

section
variable [Fintype n₁] [Fintype n₂] [Fintype n₃]

/-- Block-row-(2,3) negation $\mathrm{diag}(I, -I, -I)\,\mathcal{T}$ (Section 5.3, line 2007). -/
theorem blockDiag₃_neg₂₃_mul_tridiagMatrix
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) :
    blockDiag₃ (1 : Matrix n₁ n₁ ℝ) (-1 : Matrix n₂ n₂ ℝ) (-1 : Matrix n₃ n₃ ℝ) *
        tridiagMatrix A₁ A₂ A₃ B₁ B₂ =
      Matrix.fromBlocks3 A₁ B₁ᵀ 0 (-B₁) A₂ (-B₂ᵀ) 0 (-B₂) (-A₃) := by
  rw [blockDiag₃_def, tridiagMatrix_def]
  simp only [Matrix.fromBlocks3_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
    Matrix.neg_mul, neg_neg, add_zero, zero_add]

/-- Shift-splitting $\mathcal{T}' = \tfrac{1}{2}(\alpha I + \mathcal{T}') -
\tfrac{1}{2}(\alpha I - \mathcal{T}')$ applied to the row-negated system $\mathcal{T}' =
\mathrm{diag}(I, -I, -I)\,\mathcal{T}$ (Section 5.3, lines 2001–2007). -/
theorem neg₂₃_tridiagMatrix_shiftSplitting (α : ℝ)
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) :
    let T' := blockDiag₃ (1 : Matrix n₁ n₁ ℝ) (-1 : Matrix n₂ n₂ ℝ) (-1 : Matrix n₃ n₃ ℝ) *
      tridiagMatrix A₁ A₂ A₃ B₁ B₂
    T' = (1 / 2 : ℝ) • (α • 1 + T') - (1 / 2 : ℝ) • (α • 1 - T') := by
  intro T'
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

end

end ShiftSplitting

end Papers.arxiv_2605_14157
