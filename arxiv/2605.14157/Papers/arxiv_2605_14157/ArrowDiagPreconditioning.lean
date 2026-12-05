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

public import Papers.arxiv_2605_14157.ArrowDiagRayleigh

import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Spectral Theory of Block-Arrow Block-Diagonal Preconditioners

Formalization of Section 5.1.1 (Theorems 7 and 8) of Susanne Bradley and Chen Greif
(`arXiv:2605.14157v2`), built on `Papers.«arxiv-2605.14157».ArrowDiagRayleigh` under standard Lean
axioms:

1. **Beik–Benzi decoupled block-diagonal preconditioner $\mathcal{P}_{D,1}^a$** (Theorem 7 / Beik
   & Benzi 2018 Theorem 4.1, repaired): sharp spectral enclosure in
   $(-1, (1 - \sqrt{1 + 4\gamma^*})/2] \cup \{1\} \cup [(1 + \sqrt{1 + 4\gamma^*})/2, 2)$ over
   both $\mathbb{R}$ and $\mathbb{C}$ when `[Nonempty (n₂ ⊕ n₃)]`, degenerate eigenvalue `1`
   when `[IsEmpty (n₂ ⊕ n₃)]`, and a concrete endpoint-attainment witness on `Fin 2`.
2. **Exact Schur block-diagonal preconditioner $\mathcal{P}_{D,2}^a$** (Theorem 8, parts 1–2):
   exact multiplicity $n_1 - (n_2 + n_3)$ of $\lambda = 1$ (geometric and algebraic) and lower
   bound $n_2 - n_3$ on the multiplicity of the golden-ratio eigenvalues $(1 \pm \sqrt{5})/2$
   (Theorem 8, part 3, the lower bound $1$ on positive eigenvalues, is proved in
   `ArrowPrecondExtensions.lean`).

## Main results

- `eigenvalue_arrowDiagPrecond₁_inv_mul_unregArrowMatrix_mem`,
  `eigenvalue_arrowDiagPrecond₁_inv_mul_unregArrowMatrix_eq_one_of_isEmpty`,
  `spectrum_complex_arrowDiagPrecond₁_inv_mul_unregArrowMatrix`,
  `exists_arrowDiagPrecond₁_endpoint_attained_fin_two`.
- `posDef_arrowDiagPrecond₂`, `finrank_eigenspace_arrowDiagPrecond₂_one`,
  `card_le_finrank_eigenspace_arrowDiagPrecond₂_golden`,
  `hasEigenvalue_arrowDiagPrecond₂_golden`.

## References

- Susanne Bradley and Chen Greif, *Classification of Double Saddle-Point Systems*,
  `bg_arxiv_R.tex` (`arXiv:2605.14157v2`), Section 5.1.1:
  Theorem 7 (`\label{thm:beik_benzi_prec_bounds}`, lines 1548–1560) and Theorem 8
  (`\label{thm:pd2a0}`, lines 1572–1575).
- Formalization notes for Theorem 7 (requiring `range B₁ᵀ ⊓ range B₂ᵀ = ⊥`, restricting the
  minimum defining $\gamma^*$ to `range (A₁⁻¹ * B₁ᵀ) ⊔ range (A₁⁻¹ * B₂ᵀ)`, and closing the
  inner endpoints $(1 \pm \sqrt{1 + 4\gamma^*})/2$): see
  `Papers/arxiv-2605.14157/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2605_14157

open Matrix Polynomial
open scoped MatrixOrder

/-! ### 1. Section 5.1.1 Theorem 7: Spectral Bounds for
$(\mathcal{P}_{D,1}^a)^{-1} \mathcal{A}_0$ -/

section ArrowDiagPrecond1

variable {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
  [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
  {A₁ : Matrix n₁ n₁ ℝ} {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}

/-- **Sharp spectral enclosure for $(\mathcal{P}_{D,1}^a)^{-1} \mathcal{A}_0$ (Theorem 7,
repaired)**: under $n_2 + n_3 > 0$, $A_1 \succ 0$, full row rank of $B_1, B_2$, and
$\mathrm{range}(B_1^T) \cap \mathrm{range}(B_2^T) = \{0\}$, every real eigenvalue $\mu$ lies in
$(-1, (1 - \sqrt{1 + 4\gamma^*})/2] \cup \{1\} \cup [(1 + \sqrt{1 + 4\gamma^*})/2, 2)$. -/
theorem eigenvalue_arrowDiagPrecond₁_inv_mul_unregArrowMatrix_mem [Nonempty (n₂ ⊕ n₃)]
    (hA₁ : A₁.PosDef) (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥)
    {μ : ℝ} {v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ} (hv : v ≠ 0)
    (heig : ((arrowDiagPrecond₁ A₁ B₁ B₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂) *ᵥ v = μ • v) :
    μ ∈ Set.Ioc (-1) ((1 - Real.sqrt (1 + 4 * arrowDiagPrecond₁GammaStar A₁ B₁ B₂)) / 2) ∪
      {(1 : ℝ)} ∪
      Set.Ico ((1 + Real.sqrt (1 + 4 * arrowDiagPrecond₁GammaStar A₁ B₁ B₂)) / 2) 2 := by
  let P₁ := arrowDiagPrecond₁ A₁ B₁ B₂
  let A₀ := unregArrowMatrix A₁ B₁ B₂
  have hP₁ : IsUnit P₁ := (posDef_arrowDiagPrecond₁ hA₁ hB₁ hB₂).isUnit
  have hA₀ : IsUnit A₀ := by
    rw [show A₀ = arrowMatrix A₁ 0 0 B₁ B₂ from unregArrowMatrix_def A₁ B₁ B₂]
    exact isUnit_arrowMatrix_of_posDef₃_or_disjoint_range hA₁ PosSemidef.zero PosSemidef.zero
      hB₁ hB₂ (Or.inr hdisj)
  let _ : Invertible P₁ := hP₁.invertible
  let _ : Invertible A₁ := hA₁.isUnit.invertible
  let G₁ := B₁ * A₁⁻¹ * B₁ᵀ
  let G₂ := B₂ * A₁⁻¹ * B₂ᵀ
  let _ : Invertible G₁ := (hB₁.posDef_mul_inv_mul_transpose hA₁).isUnit.invertible
  let _ : Invertible G₂ := (hB₂.posDef_mul_inv_mul_transpose hA₁).isUnit.invertible
  have hμ0 : μ ≠ 0 := fun h0 ↦ hv <| mulVec_injective_of_isUnit hA₀ <| by
    calc A₀ *ᵥ v = (P₁ * (P₁⁻¹ * A₀)) *ᵥ v := by
          rw [← Matrix.mul_assoc, mul_inv_of_invertible, Matrix.one_mul]
      _ = P₁ *ᵥ ((P₁⁻¹ * A₀) *ᵥ v) := by rw [mulVec_mulVec]
      _ = 0 := by rw [heig, h0, zero_smul, mulVec_zero]
      _ = A₀ *ᵥ 0 := (mulVec_zero _).symm
  have hAv : A₀ *ᵥ v = μ • (P₁ *ᵥ v) := by
    calc A₀ *ᵥ v = (P₁ * (P₁⁻¹ * A₀)) *ᵥ v := by
          rw [← Matrix.mul_assoc, mul_inv_of_invertible, Matrix.one_mul]
      _ = P₁ *ᵥ ((P₁⁻¹ * A₀) *ᵥ v) := by rw [mulVec_mulVec]
      _ = μ • (P₁ *ᵥ v) := by rw [heig, mulVec_smul]
  set x : n₁ → ℝ := v ∘ Sum.inl ∘ Sum.inl
  set y : n₂ → ℝ := v ∘ Sum.inl ∘ Sum.inr
  set z : n₃ → ℝ := v ∘ Sum.inr
  rw [eq_vec3 v] at hAv
  simp only [A₀, P₁, unregArrowMatrix_def, arrowMatrix_def, arrowDiagPrecond₁_def, blockDiag₃_def,
    Matrix.fromBlocks3_mulVec_vec3, neg_zero, zero_mulVec, add_zero, zero_add, Matrix.vec3_smul,
    Matrix.vec3_ext_iff] at hAv
  rcases hAv with ⟨h1, h2, h3⟩
  have hy_eq : y = μ⁻¹ • (G₁⁻¹ *ᵥ (B₁ *ᵥ x)) := by
    calc y = G₁⁻¹ *ᵥ (μ⁻¹ • (μ • (G₁ *ᵥ y))) := by
          rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul, mulVec_mulVec, inv_mul_of_invertible,
            one_mulVec]
      _ = μ⁻¹ • (G₁⁻¹ *ᵥ (B₁ *ᵥ x)) := by rw [← h2, mulVec_smul]
  have hz_eq : z = μ⁻¹ • (G₂⁻¹ *ᵥ (B₂ *ᵥ x)) := by
    calc z = G₂⁻¹ *ᵥ (μ⁻¹ • (μ • (G₂ *ᵥ z))) := by
          rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul, mulVec_mulVec, inv_mul_of_invertible,
            one_mulVec]
      _ = μ⁻¹ • (G₂⁻¹ *ᵥ (B₂ *ᵥ x)) := by rw [← h3, mulVec_smul]
  have hx : x ≠ 0 := fun hx0 ↦ hv <| by
    have hy0 : y = 0 := by rw [hy_eq, hx0, mulVec_zero, mulVec_zero, smul_zero]
    have hz0 : z = 0 := by rw [hz_eq, hx0, mulVec_zero, mulVec_zero, smul_zero]
    rw [eq_vec3 v]
    change Matrix.vec3 x y z = 0
    rw [hx0, hy0, hz0, Matrix.vec3_zero]
  by_cases hμ1 : μ = 1
  · exact Or.inl (Or.inr hμ1)
  have hγ_ne : μ ^ 2 - μ ≠ 0 := fun h0 ↦ by
    rcases mul_eq_zero.mp (by linear_combination h0 : μ * (μ - 1) = 0) with h0 | h1'
    · exact hμ0 h0
    · exact hμ1 (sub_eq_zero.mp h1')
  have hHx : (B₁ᵀ * G₁⁻¹ * B₁ + B₂ᵀ * G₂⁻¹ * B₂) *ᵥ x = (μ ^ 2 - μ) • (A₁ *ᵥ x) := by
    have hmul : μ • (A₁ *ᵥ x + B₁ᵀ *ᵥ y + B₂ᵀ *ᵥ z) = μ • (μ • (A₁ *ᵥ x)) := by rw [h1]
    rw [smul_add, smul_add, hy_eq, hz_eq, mulVec_smul, mulVec_smul, smul_smul, smul_smul,
      mul_inv_cancel₀ hμ0, one_smul, one_smul, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      mulVec_mulVec] at hmul
    have hsum : (B₁ᵀ * G₁⁻¹ * B₁ + B₂ᵀ * G₂⁻¹ * B₂) *ᵥ x =
        (μ * μ) • (A₁ *ᵥ x) - μ • (A₁ *ᵥ x) := by
      rw [add_mulVec]
      exact eq_sub_of_add_eq' (by rw [← add_assoc, ← smul_smul]; exact hmul)
    rw [hsum, ← sub_smul, sq]
  set γ : ℝ := μ ^ 2 - μ
  have hx_mem : x ∈ LinearMap.range (A₁⁻¹ * B₁ᵀ).mulVecLin ⊔
      LinearMap.range (A₁⁻¹ * B₂ᵀ).mulVecLin := by
    have hx_eq : x = (A₁⁻¹ * B₁ᵀ) *ᵥ (γ⁻¹ • (G₁⁻¹ *ᵥ (B₁ *ᵥ x))) +
        (A₁⁻¹ * B₂ᵀ) *ᵥ (γ⁻¹ • (G₂⁻¹ *ᵥ (B₂ *ᵥ x))) := by
      calc x = A₁⁻¹ *ᵥ (γ⁻¹ • (γ • (A₁ *ᵥ x))) := by
            rw [smul_smul, inv_mul_cancel₀ hγ_ne, one_smul, mulVec_mulVec, inv_mul_of_invertible,
              one_mulVec]
        _ = γ⁻¹ • (A₁⁻¹ *ᵥ ((B₁ᵀ * G₁⁻¹ * B₁ + B₂ᵀ * G₂⁻¹ * B₂) *ᵥ x)) := by
            rw [← hHx, mulVec_smul]
        _ = (A₁⁻¹ * B₁ᵀ) *ᵥ (γ⁻¹ • (G₁⁻¹ *ᵥ (B₁ *ᵥ x))) +
              (A₁⁻¹ * B₂ᵀ) *ᵥ (γ⁻¹ • (G₂⁻¹ *ᵥ (B₂ *ᵥ x))) := by
            simp only [add_mulVec, mulVec_add, smul_add, mulVec_smul, mulVec_mulVec,
              Matrix.mul_assoc]
    rw [hx_eq]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
  have hRay : arrowDiagPrecond₁Rayleigh A₁ B₁ B₂ x = γ := by
    have hpos : x ⬝ᵥ (A₁ *ᵥ x) ≠ 0 := by
      have := hA₁.dotProduct_mulVec_pos hx; simp only [star_trivial] at this; exact this.ne'
    rw [arrowDiagPrecond₁Rayleigh_def, hHx, dotProduct_smul, smul_eq_mul,
      mul_div_cancel_right₀ γ hpos]
  have hγ_ge : arrowDiagPrecond₁GammaStar A₁ B₁ B₂ ≤ γ := by
    rw [arrowDiagPrecond₁GammaStar_def]
    exact csInf_le (arrowDiagPrecond₁Rayleigh_bddBelow hA₁ hB₁ hB₂) ⟨x, hx, hx_mem, hRay.symm⟩
  let u := CFC.sqrt A₁ *ᵥ x
  have hu_ne : u ≠ 0 := fun h0 ↦ hx <| by
    calc x = (hA₁.invSqrt * CFC.sqrt A₁) *ᵥ x := by rw [hA₁.invSqrt_mul_sqrt, one_mulVec]
      _ = hA₁.invSqrt *ᵥ u := (mulVec_mulVec x hA₁.invSqrt (CFC.sqrt A₁)).symm
      _ = 0 := by rw [h0, mulVec_zero]
  have hu_pos : 0 < u ⬝ᵥ u := dotProduct_self_pos hu_ne
  have hproj := arrowDiagPrecond₁Rayleigh_eq_proj hA₁ B₁ B₂ x
  have hγ_nn : 0 ≤ γ := by
    have hpsd := ((posSemidef_arrowP hA₁ hB₁).add (posSemidef_arrowP hA₁ hB₂))
      |>.dotProduct_mulVec_nonneg u
    simp only [star_trivial] at hpsd
    rw [← hRay, hproj.2.2]; exact div_nonneg hpsd hu_pos.le
  have hγ_pos : 0 < γ := lt_of_le_of_ne hγ_nn hγ_ne.symm
  have hγ_lt : γ < 2 := by
    have hle1 := arrowP_dotProduct_le hA₁ hB₁ u
    have hle2 := arrowP_dotProduct_le hA₁ hB₂ u
    have hsum_eq : γ * (u ⬝ᵥ u) = u ⬝ᵥ (arrowP A₁ B₁ *ᵥ u) + u ⬝ᵥ (arrowP A₁ B₂ *ᵥ u) := by
      rw [← hRay, hproj.2.2, div_mul_cancel₀ _ hu_pos.ne', add_mulVec, dotProduct_add]
    refine lt_of_le_of_ne (by nlinarith) fun hEq ↦ ?_
    have hbot : u ∈ LinearMap.range (arrowP A₁ B₁).mulVecLin ⊓
        LinearMap.range (arrowP A₁ B₂).mulVecLin :=
      ⟨⟨u, arrowP_fix_of_dotProduct_ge hA₁ hB₁ (by nlinarith)⟩,
        ⟨u, arrowP_fix_of_dotProduct_ge hA₁ hB₂ (by nlinarith)⟩⟩
    have hdisjP := disjoint_range_arrowP hA₁ hB₁ hB₂ hdisj
    rw [Submodule.eq_bot_iff] at hdisjP
    exact hu_ne (hdisjP u hbot)
  have hgs_nn : 0 ≤ arrowDiagPrecond₁GammaStar A₁ B₁ B₂ :=
    (arrowDiagPrecond₁GammaStar_pos hA₁ hB₁ hB₂).le
  have hsq_eq : (2 * μ - 1) ^ 2 = 1 + 4 * γ := by linear_combination 4 * (rfl : γ = μ ^ 2 - μ)
  have hle_abs : Real.sqrt (1 + 4 * arrowDiagPrecond₁GammaStar A₁ B₁ B₂) ≤ |2 * μ - 1| := by
    rw [← Real.sqrt_sq_eq_abs, hsq_eq]; exact Real.sqrt_le_sqrt (by linarith)
  have habs_lt : |2 * μ - 1| < 3 := by
    rw [← Real.sqrt_sq_eq_abs, hsq_eq,
      show (3 : ℝ) = Real.sqrt (3 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hsign : μ < 0 ∨ 1 < μ := by
    have hprod : 0 < μ * (μ - 1) := by linear_combination hγ_pos
    rcases lt_or_gt_of_ne hμ0 with hlt | hgt
    · exact Or.inl hlt
    · exact Or.inr (by linarith [pos_of_mul_pos_right hprod hgt.le])
  rcases hsign with hneg | hgt1
  · left; left; rw [abs_of_neg (by linarith)] at hle_abs habs_lt; exact ⟨by linarith, by linarith⟩
  · right; rw [abs_of_pos (by linarith)] at hle_abs habs_lt; exact ⟨by linarith, by linarith⟩

/-- In the degenerate case `IsEmpty (n₂ ⊕ n₃)`, every eigenvalue of
$(\mathcal{P}_{D,1}^a)^{-1} \mathcal{A}_0$ equals `1`. -/
theorem eigenvalue_arrowDiagPrecond₁_inv_mul_unregArrowMatrix_eq_one_of_isEmpty [IsEmpty (n₂ ⊕ n₃)]
    (hA₁ : A₁.PosDef) {μ : ℝ} {v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ} (hv : v ≠ 0)
    (heig : ((arrowDiagPrecond₁ A₁ B₁ B₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂) *ᵥ v = μ • v) :
    μ = 1 := by
  have : IsEmpty n₂ := ⟨fun i ↦ IsEmpty.false (Sum.inl i : n₂ ⊕ n₃)⟩
  have : IsEmpty n₃ := ⟨fun j ↦ IsEmpty.false (Sum.inr j : n₂ ⊕ n₃)⟩
  let P₁ := arrowDiagPrecond₁ A₁ B₁ B₂
  have hP₁ : P₁.PosDef := posDef_arrowDiagPrecond₁ hA₁
    (hasFullRowRank_iff_transpose_mulVec_zero.mpr fun y _ ↦ Subsingleton.elim y 0)
    (hasFullRowRank_iff_transpose_mulVec_zero.mpr fun y _ ↦ Subsingleton.elim y 0)
  let _ : Invertible P₁ := hP₁.isUnit.invertible
  have hv1 : v ∘ Sum.inl ∘ Sum.inl ≠ 0 := fun h0 ↦ hv <| by
    ext ((i | j) | k); exacts [congr_fun h0 i, isEmptyElim j, isEmptyElim k]
  have hAv : unregArrowMatrix A₁ B₁ B₂ *ᵥ v = μ • (P₁ *ᵥ v) := by
    calc unregArrowMatrix A₁ B₁ B₂ *ᵥ v = (P₁ * (P₁⁻¹ * unregArrowMatrix A₁ B₁ B₂)) *ᵥ v := by
          rw [← Matrix.mul_assoc, mul_inv_of_invertible, Matrix.one_mul]
      _ = P₁ *ᵥ ((P₁⁻¹ * unregArrowMatrix A₁ B₁ B₂) *ᵥ v) := by rw [mulVec_mulVec]
      _ = μ • (P₁ *ᵥ v) := by rw [heig, mulVec_smul]
  have h1 : A₁ *ᵥ (v ∘ Sum.inl ∘ Sum.inl) = μ • (A₁ *ᵥ (v ∘ Sum.inl ∘ Sum.inl)) := by
    ext i
    have hi := congr_fun hAv (Sum.inl (Sum.inl i))
    have hv0 : v = Matrix.vec3 (v ∘ Sum.inl ∘ Sum.inl) 0 0 := by
      ext ((a | b) | c)
      · exact (Matrix.vec3_inl_inl (v ∘ Sum.inl ∘ Sum.inl) 0 0 a).symm
      · exact isEmptyElim b
      · exact isEmptyElim c
    rw [hv0] at hi
    simp only [P₁, unregArrowMatrix_def, arrowMatrix_def, arrowDiagPrecond₁_def, blockDiag₃_def,
      Matrix.fromBlocks3_mulVec_vec3, Matrix.vec3_smul, Matrix.vec3_inl_inl, mulVec_zero,
      add_zero] at hi
    exact hi
  have hdiff : (1 - μ) • (A₁ *ᵥ (v ∘ Sum.inl ∘ Sum.inl)) = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact h1
  exact (smul_eq_zero.mp hdiff).elim (fun h ↦ (sub_eq_zero.mp h).symm) fun h0 ↦
    absurd (mulVec_injective_of_isUnit hA₁.isUnit (h0.trans (mulVec_zero _).symm)) hv1

/-- **Complex spectrum enclosure for $(\mathcal{P}_{D,1}^a)^{-1} \mathcal{A}_0$**: every complex
eigenvalue of $(\mathcal{P}_{D,1}^a)^{-1} \mathcal{A}_0$ is real and lies in the same sharp
Beik–Benzi spectral union. -/
theorem spectrum_complex_arrowDiagPrecond₁_inv_mul_unregArrowMatrix [Nonempty (n₂ ⊕ n₃)]
    (hA₁ : A₁.PosDef) (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥)
    {z : ℂ} (hz : z ∈ spectrum ℂ
      (((arrowDiagPrecond₁ A₁ B₁ B₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂).map Complex.ofReal)) :
    ∃ μ : ℝ, z = (μ : ℂ) ∧
      μ ∈ Set.Ioc (-1) ((1 - Real.sqrt (1 + 4 * arrowDiagPrecond₁GammaStar A₁ B₁ B₂)) / 2) ∪
        {(1 : ℝ)} ∪
        Set.Ico ((1 + Real.sqrt (1 + 4 * arrowDiagPrecond₁GammaStar A₁ B₁ B₂)) / 2) 2 := by
  have hP₁ := posDef_arrowDiagPrecond₁ hA₁ hB₁ hB₂
  have hA₀s : (unregArrowMatrix A₁ B₁ B₂).IsSymm := by
    rw [unregArrowMatrix_def]
    exact isSymm_arrowMatrix hA₁.1.isSymm isSymm_zero isSymm_zero B₁ B₂
  obtain ⟨hS, hMsym, hconj⟩ := posDef_conj_hermitian hP₁ hA₀s
  obtain ⟨μ, rfl, _, hv, heig⟩ := mem_spectrum_real_of_conj_hermitian hS hMsym hconj hz
  exact ⟨μ, rfl,
    eigenvalue_arrowDiagPrecond₁_inv_mul_unregArrowMatrix_mem hA₁ hB₁ hB₂ hdisj hv heig⟩

/-- **Sharpness witness on `Fin 2`** for the repaired endpoints in Theorem 7: when $A_1 = I_2$,
$B_1 = [1, 0]$, and $B_2 = [0, 1]$, we have $\gamma^* = 1$ and both endpoints
$(1 \pm \sqrt{1 + 4\gamma^*})/2 = (1 \pm \sqrt{5})/2$ are attained as eigenvalues. -/
theorem exists_arrowDiagPrecond₁_endpoint_attained_fin_two :
    ∃ (A₁ : Matrix (Fin 2) (Fin 2) ℝ) (B₁ : Matrix (Fin 1) (Fin 2) ℝ)
      (B₂ : Matrix (Fin 1) (Fin 2) ℝ),
      A₁.PosDef ∧ B₁.HasFullRowRank ∧ B₂.HasFullRowRank ∧
      LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥ ∧
      arrowDiagPrecond₁GammaStar A₁ B₁ B₂ = 1 ∧
      ∃ v₁ v₂ : (Fin 2 ⊕ Fin 1) ⊕ Fin 1 → ℝ, v₁ ≠ 0 ∧ v₂ ≠ 0 ∧
        ((arrowDiagPrecond₁ A₁ B₁ B₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂) *ᵥ v₁ =
          ((1 - Real.sqrt 5) / 2) • v₁ ∧
        ((arrowDiagPrecond₁ A₁ B₁ B₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂) *ᵥ v₂ =
          ((1 + Real.sqrt 5) / 2) • v₂ := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
  let B₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1]]
  have hB₁ : B₁.HasFullRowRank := hasFullRowRank_iff_transpose_mulVec_zero.mpr fun y hy ↦ by
    ext i; fin_cases i; simpa [B₁, mulVec, dotProduct] using congr_fun hy 0
  have hB₂ : B₂.HasFullRowRank := hasFullRowRank_iff_transpose_mulVec_zero.mpr fun y hy ↦ by
    ext i; fin_cases i; simpa [B₂, mulVec, dotProduct] using congr_fun hy 1
  have hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro w ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
    change B₁ᵀ *ᵥ y₁ = w at hy₁; change B₂ᵀ *ᵥ y₂ = w at hy₂
    have h0 := congr_fun (hy₁.trans hy₂.symm) 0
    have h1 := congr_fun (hy₁.trans hy₂.symm) 1
    simp only [B₁, B₂, mulVec, dotProduct, transpose_apply, Matrix.of_apply, Fin.sum_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul] at h0 h1
    ext i; fin_cases i
    · simpa [B₁, mulVec, dotProduct, h0] using congr_fun hy₁.symm 0
    · simpa [B₂, mulVec, dotProduct, h1] using congr_fun hy₂.symm 1
  have hBB1 : B₁ * A₁⁻¹ * B₁ᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [A₁, B₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hBB2 : B₂ * A₁⁻¹ * B₂ᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [A₁, B₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hH : B₁ᵀ * (B₁ * A₁⁻¹ * B₁ᵀ)⁻¹ * B₁ + B₂ᵀ * (B₂ * A₁⁻¹ * B₂ᵀ)⁻¹ * B₂ = 1 := by
    rw [hBB1, hBB2, inv_one, Matrix.mul_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B₁, B₂, Matrix.mul_apply]
  have hRay : ∀ x : Fin 2 → ℝ, x ≠ 0 → arrowDiagPrecond₁Rayleigh A₁ B₁ B₂ x = 1 := fun x hx ↦ by
    rw [arrowDiagPrecond₁Rayleigh_def, hH, one_mulVec]
    exact div_self (dotProduct_self_pos hx).ne'
  have hγ : arrowDiagPrecond₁GammaStar A₁ B₁ B₂ = 1 := by
    rw [arrowDiagPrecond₁GammaStar_def]
    have hset : { γ : ℝ | ∃ x : Fin 2 → ℝ, x ≠ 0 ∧
        x ∈ LinearMap.range (A₁⁻¹ * B₁ᵀ).mulVecLin ⊔ LinearMap.range (A₁⁻¹ * B₂ᵀ).mulVecLin ∧
        γ = arrowDiagPrecond₁Rayleigh A₁ B₁ B₂ x } = {1} := by
      ext γ; constructor
      · rintro ⟨x, hx, _, rfl⟩; exact hRay x hx
      · rintro rfl
        let x : Fin 2 → ℝ := ![1, 0]
        have hx : x ≠ 0 := fun h0 ↦ by simpa [x] using congr_fun h0 0
        have hx_mem : x ∈ LinearMap.range (A₁⁻¹ * B₁ᵀ).mulVecLin := ⟨![1], by
          ext i; fin_cases i <;> simp [A₁, B₁, x]⟩
        exact ⟨x, hx, Submodule.mem_sup_left hx_mem, (hRay x hx).symm⟩
    rw [hset, csInf_singleton]
  have hP₁ : arrowDiagPrecond₁ A₁ B₁ B₂ = 1 := by
    rw [arrowDiagPrecond₁_def, hBB1, hBB2, show A₁ = 1 from rfl, blockDiag₃_one]
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have heig_gold : ∀ μ : ℝ, μ ^ 2 = μ + 1 →
      ∃ v : (Fin 2 ⊕ Fin 1) ⊕ Fin 1 → ℝ, v ≠ 0 ∧
        ((arrowDiagPrecond₁ A₁ B₁ B₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂) *ᵥ v = μ • v := fun μ hμ ↦ by
    let v := Matrix.vec3 ![μ, (0 : ℝ)] ![1] ![0]
    refine ⟨v, fun h0 ↦ by have := congr_fun h0 (Sum.inl (Sum.inr 0)); norm_num [v] at this, ?_⟩
    rw [hP₁, inv_one, Matrix.one_mul]
    ext ((i | j) | k)
    · fin_cases i
      · simp [v, unregArrowMatrix_def, arrowMatrix_def, A₁, B₁, B₂, mulVec, dotProduct]; linarith
      · simp [v, unregArrowMatrix_def, arrowMatrix_def, A₁, B₁, B₂, mulVec, dotProduct]
    · fin_cases j
      simp [v, unregArrowMatrix_def, arrowMatrix_def, A₁, B₁, B₂, mulVec, dotProduct,
        Fin.sum_univ_two]
    · fin_cases k
      simp [v, unregArrowMatrix_def, arrowMatrix_def, A₁, B₁, B₂, mulVec, dotProduct,
        Fin.sum_univ_two]
  obtain ⟨v₁, hv₁, he₁⟩ := heig_gold ((1 - Real.sqrt 5) / 2) (by linear_combination hsq5 / 4)
  obtain ⟨v₂, hv₂, he₂⟩ := heig_gold ((1 + Real.sqrt 5) / 2) (by linear_combination hsq5 / 4)
  exact ⟨A₁, B₁, B₂, PosDef.one, hB₁, hB₂, hdisj, hγ, v₁, v₂, hv₁, hv₂, he₁, he₂⟩

end ArrowDiagPrecond1

/-! ### 2. Section 5.1.1 Theorem 8: Eigenvalues of $(\mathcal{P}_{D,2}^a)^{-1} \mathcal{A}_0$ -/

section ArrowDiagPrecond2

/-- Positive definiteness of the exact Schur block-diagonal preconditioner $\mathcal{P}_{D,2}^a$. -/
theorem posDef_arrowDiagPrecond₂ {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] {A₁ : Matrix n₁ n₁ ℝ} {B₁ : Matrix n₂ n₁ ℝ}
    {B₂ : Matrix n₃ n₁ ℝ} (hA₁ : A₁.PosDef) (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥) :
    (arrowDiagPrecond₂ A₁ B₁ B₂).PosDef := by
  classical
  have hA₀ := isUnit_arrowMatrix_of_posDef₃_or_disjoint_range hA₁ PosSemidef.zero PosSemidef.zero
    hB₁ hB₂ (Or.inr hdisj)
  have hS₂ := (posDef_arrowSchur₂_iff_isUnit_arrowMatrix hA₁ PosSemidef.zero PosSemidef.zero hB₁)
    |>.mpr hA₀
  rw [arrowDiagPrecond₂_def]
  exact posDef_blockDiag₃ hA₁ (posDef_arrowSchur₁ hA₁ PosSemidef.zero hB₁) hS₂

section Diag2Theory

variable {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
  [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
  {A₁ : Matrix n₁ n₁ ℝ} {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}

private lemma arrowDiagPrecond₂_eig_one_components (hA₁ : A₁.PosDef) (hB₁ : B₁.HasFullRowRank)
    (hB₂ : B₂.HasFullRowRank)
    (hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥)
    {v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ}
    (hv : ((arrowDiagPrecond₂ A₁ B₁ B₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂) *ᵥ v = v) :
    v ∘ Sum.inl ∘ Sum.inr = 0 ∧ v ∘ Sum.inr = 0 ∧
      Matrix.fromRows B₁ B₂ *ᵥ (v ∘ Sum.inl ∘ Sum.inl) = 0 := by
  let P := arrowDiagPrecond₂ A₁ B₁ B₂
  let _ : Invertible P := (posDef_arrowDiagPrecond₂ hA₁ hB₁ hB₂ hdisj).isUnit.invertible
  have hAv : unregArrowMatrix A₁ B₁ B₂ *ᵥ v = P *ᵥ v := by
    calc unregArrowMatrix A₁ B₁ B₂ *ᵥ v = (P * (P⁻¹ * unregArrowMatrix A₁ B₁ B₂)) *ᵥ v := by
          rw [← Matrix.mul_assoc, mul_inv_of_invertible, Matrix.one_mul]
      _ = P *ᵥ (((arrowDiagPrecond₂ A₁ B₁ B₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂) *ᵥ v) := by
          rw [mulVec_mulVec]
      _ = P *ᵥ v := by rw [hv]
  rw [eq_vec3 v] at hAv
  simp only [P, unregArrowMatrix_def, arrowMatrix_def, arrowDiagPrecond₂_def, blockDiag₃_def,
    Matrix.fromBlocks3_mulVec_vec3, neg_zero, zero_mulVec, add_zero, zero_add,
    Matrix.vec3_ext_iff] at hAv
  rcases hAv with ⟨h1, h2, h3⟩
  have hB12 : B₁ᵀ *ᵥ (v ∘ Sum.inl ∘ Sum.inr) = -(B₂ᵀ *ᵥ (v ∘ Sum.inr)) := by
    have hadd : B₁ᵀ *ᵥ (v ∘ Sum.inl ∘ Sum.inr) + B₂ᵀ *ᵥ (v ∘ Sum.inr) = 0 := by
      have := congr_arg (fun w ↦ w - A₁ *ᵥ (v ∘ Sum.inl ∘ Sum.inl)) h1
      simpa only [add_sub_cancel_left, sub_self, add_assoc] using this
    exact eq_neg_of_add_eq_zero_left hadd
  have hmem : B₁ᵀ *ᵥ (v ∘ Sum.inl ∘ Sum.inr) ∈
      LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin :=
    ⟨LinearMap.mem_range_self _ _, -(v ∘ Sum.inr), by
      change B₂ᵀ *ᵥ (-(v ∘ Sum.inr)) = _; rw [mulVec_neg, ← hB12]⟩
  rw [hdisj, Submodule.mem_bot] at hmem
  have hy0 := hB₁.transpose_mulVec_eq_zero_iff.mp hmem
  have hz0 := hB₂.transpose_mulVec_eq_zero_iff.mp (by simpa [hmem] using hB12.symm)
  rw [hy0, mulVec_zero] at h2
  rw [hz0, mulVec_zero] at h3
  refine ⟨hy0, hz0, ?_⟩
  ext (i | j)
  · simpa using congr_fun h2 i
  · simpa using congr_fun h3 j

/-- **Exact multiplicity of $\lambda = 1$ for $(\mathcal{P}_{D,2}^a)^{-1} \mathcal{A}_0$
(Theorem 8, part 1)**: both the geometric multiplicity and the algebraic multiplicity equal
$n_1 - (n_2 + n_3)$. -/
theorem finrank_eigenspace_arrowDiagPrecond₂_one (hA₁ : A₁.PosDef) (hB₁ : B₁.HasFullRowRank)
    (hB₂ : B₂.HasFullRowRank)
    (hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥) :
    let K := (arrowDiagPrecond₂ A₁ B₁ B₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂
    Module.finrank ℝ (Module.End.eigenspace K.mulVecLin 1) =
        Fintype.card n₁ - (Fintype.card n₂ + Fintype.card n₃) ∧
      K.charpoly.rootMultiplicity 1 =
        Fintype.card n₁ - (Fintype.card n₂ + Fintype.card n₃) := by
  dsimp only
  set P := arrowDiagPrecond₂ A₁ B₁ B₂
  set K := P⁻¹ * unregArrowMatrix A₁ B₁ B₂
  have hP := posDef_arrowDiagPrecond₂ hA₁ hB₁ hB₂ hdisj
  have hA₀s : (unregArrowMatrix A₁ B₁ B₂).IsSymm := by
    rw [unregArrowMatrix_def]
    exact isSymm_arrowMatrix hA₁.1.isSymm isSymm_zero isSymm_zero B₁ B₂
  obtain ⟨hS, hMsym, hconj⟩ := posDef_conj_hermitian hP hA₀s
  have hmult := rootMultiplicity_charpoly_eq_finrank_of_conj_hermitian hS hMsym hconj 1
  let B : Matrix (n₂ ⊕ n₃) n₁ ℝ := Matrix.fromRows B₁ B₂
  let _ : Invertible P := hP.isUnit.invertible
  let e : LinearMap.ker B.mulVecLin ≃ₗ[ℝ] Module.End.eigenspace K.mulVecLin 1 :=
    { toFun := fun x ↦ ⟨Matrix.vec3 x.1 0 0, by
        rw [Module.End.mem_eigenspace_iff, one_smul]
        have hBx : B *ᵥ x.1 = 0 := x.2
        have hB₁x : B₁ *ᵥ x.1 = 0 := by ext i; simpa [B] using congr_fun hBx (Sum.inl i)
        have hB₂x : B₂ *ᵥ x.1 = 0 := by ext j; simpa [B] using congr_fun hBx (Sum.inr j)
        have hAv : unregArrowMatrix A₁ B₁ B₂ *ᵥ Matrix.vec3 x.1 0 0 =
            P *ᵥ Matrix.vec3 x.1 0 0 := by
          simp only [P, unregArrowMatrix_def, arrowMatrix_def, arrowDiagPrecond₂_def,
            blockDiag₃_def, Matrix.fromBlocks3_mulVec_vec3, hB₁x, hB₂x, neg_zero, zero_mulVec,
            mulVec_zero, add_zero]
        change K *ᵥ Matrix.vec3 x.1 0 0 = Matrix.vec3 x.1 0 0
        rw [← mulVec_mulVec, hAv, mulVec_mulVec, inv_mul_of_invertible, one_mulVec]⟩
      map_add' := fun _ _ ↦ by ext idx; simp [Matrix.vec3_add_vec3]
      map_smul' := fun _ _ ↦ by ext idx; simp [Matrix.vec3_smul]
      invFun := fun v ↦ ⟨v.1 ∘ Sum.inl ∘ Sum.inl, by
        have hv2 : K *ᵥ v.1 = v.1 := by
          have h := Module.End.mem_eigenspace_iff.mp v.2
          rw [one_smul] at h
          exact h
        exact (arrowDiagPrecond₂_eig_one_components hA₁ hB₁ hB₂ hdisj hv2).2.2⟩
      left_inv := fun x ↦ by ext i; exact Matrix.vec3_inl_inl x.1 0 0 i
      right_inv := fun v ↦ by
        have hv2 : K *ᵥ v.1 = v.1 := by
          have h := Module.End.mem_eigenspace_iff.mp v.2
          rw [one_smul] at h
          exact h
        obtain ⟨hy0, hz0, _⟩ := arrowDiagPrecond₂_eig_one_components hA₁ hB₁ hB₂ hdisj hv2
        ext ((i | j) | k)
        exacts [Matrix.vec3_inl_inl (v.1 ∘ Sum.inl ∘ Sum.inl) 0 0 i,
          (Matrix.vec3_inl_inr (v.1 ∘ Sum.inl ∘ Sum.inl) 0 0 j).trans (congr_fun hy0 j).symm,
          (Matrix.vec3_inr (v.1 ∘ Sum.inl ∘ Sum.inl) 0 0 k).trans (congr_fun hz0 k).symm] }
  have hker_dim : Module.finrank ℝ (LinearMap.ker B.mulVecLin) =
      Fintype.card n₁ - (Fintype.card n₂ + Fintype.card n₃) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    have hrange_B : Module.finrank ℝ (LinearMap.range B.mulVecLin) = B.rank := by
      rw [Matrix.rank_eq_finrank_range_toLin B (Pi.basisFun ℝ (n₂ ⊕ n₃)) (Pi.basisFun ℝ n₁),
        Matrix.toLin_eq_toLin']
      rfl
    have hrange_Bt : Module.finrank ℝ (LinearMap.range Bᵀ.mulVecLin) = Bᵀ.rank := by
      rw [Matrix.rank_eq_finrank_range_toLin Bᵀ (Pi.basisFun ℝ n₁) (Pi.basisFun ℝ (n₂ ⊕ n₃)),
        Matrix.toLin_eq_toLin']
      rfl
    have hBt_inj : Function.Injective Bᵀ.mulVecLin :=
      (hasFullRowRank_of_disjoint_range hB₁ hB₂ hdisj).transpose_mulVec_injective
    have hrank_eq : B.rank = Fintype.card n₂ + Fintype.card n₃ := by
      rw [← Matrix.rank_transpose B, ← hrange_Bt, LinearMap.finrank_range_of_inj hBt_inj,
        Module.finrank_pi, Fintype.card_sum]
    rw [hrange_B, hrank_eq, Module.finrank_pi] at hrn
    omega
  have hfin : Module.finrank ℝ (Module.End.eigenspace K.mulVecLin 1) =
      Fintype.card n₁ - (Fintype.card n₂ + Fintype.card n₃) := by rw [← e.finrank_eq, hker_dim]
  exact ⟨hfin, hmult.trans hfin⟩

private lemma card_le_finrank_eigenspace_arrowDiagPrecond₂_of_sq_eq (hA₁ : A₁.PosDef)
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥)
    (hcard : Fintype.card n₃ ≤ Fintype.card n₂) {μ : ℝ} (hμ : μ ^ 2 = μ + 1) :
    let K := (arrowDiagPrecond₂ A₁ B₁ B₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂
    Fintype.card n₂ - Fintype.card n₃ ≤ Module.finrank ℝ (Module.End.eigenspace K.mulVecLin μ) ∧
      Fintype.card n₂ - Fintype.card n₃ ≤ K.charpoly.rootMultiplicity μ := by
  dsimp only
  set P := arrowDiagPrecond₂ A₁ B₁ B₂
  set K := P⁻¹ * unregArrowMatrix A₁ B₁ B₂
  let _ : Invertible P := (posDef_arrowDiagPrecond₂ hA₁ hB₁ hB₂ hdisj).isUnit.invertible
  let _ : Invertible A₁ := hA₁.isUnit.invertible
  have hμ0 : μ ≠ 0 := fun h0 ↦ by rw [h0] at hμ; norm_num at hμ
  let C : Matrix n₃ n₂ ℝ := B₂ * A₁⁻¹ * B₁ᵀ
  let φ : (n₂ → ℝ) →ₗ[ℝ] ((n₁ ⊕ n₂) ⊕ n₃ → ℝ) :=
    { toFun := fun y ↦ Matrix.vec3 ((A₁⁻¹ * B₁ᵀ) *ᵥ y) (μ⁻¹ • y) 0
      map_add' := fun y₁ y₂ ↦ by simp [mulVec_add]
      map_smul' := fun c y ↦ by simp [mulVec_smul, smul_comm c μ⁻¹] }
  have hφ_inj : Function.Injective φ := fun y₁ y₂ hEq ↦ by
    have h2 : μ⁻¹ • y₁ = μ⁻¹ • y₂ := by
      ext j; simpa [φ] using congr_fun hEq (Sum.inl (Sum.inr j))
    calc y₁ = μ • (μ⁻¹ • y₁) := by rw [smul_smul, mul_inv_cancel₀ hμ0, one_smul]
      _ = μ • (μ⁻¹ • y₂) := by rw [h2]
      _ = y₂ := by rw [smul_smul, mul_inv_cancel₀ hμ0, one_smul]
  have hmap_le : (LinearMap.ker C.mulVecLin).map φ ≤ Module.End.eigenspace K.mulVecLin μ := by
    rintro _ ⟨y, hy, rfl⟩
    rw [Module.End.mem_eigenspace_iff]
    change C *ᵥ y = 0 at hy
    have h1m : 1 + μ⁻¹ = μ := by
      calc 1 + μ⁻¹ = (μ + 1) * μ⁻¹ := by rw [add_mul, mul_inv_cancel₀ hμ0, one_mul, add_comm]
        _ = μ := by rw [← hμ, sq, mul_assoc, mul_inv_cancel₀ hμ0, mul_one]
    have hAv : unregArrowMatrix A₁ B₁ B₂ *ᵥ φ y = μ • (P *ᵥ φ y) := by
      change unregArrowMatrix A₁ B₁ B₂ *ᵥ Matrix.vec3 ((A₁⁻¹ * B₁ᵀ) *ᵥ y) (μ⁻¹ • y) 0 =
        μ • (P *ᵥ Matrix.vec3 ((A₁⁻¹ * B₁ᵀ) *ᵥ y) (μ⁻¹ • y) 0)
      simp only [P, unregArrowMatrix_def, arrowMatrix_def, arrowDiagPrecond₂_def, blockDiag₃_def,
        Matrix.fromBlocks3_mulVec_vec3, neg_zero, zero_mulVec, add_zero, zero_add,
        Matrix.vec3_smul, Matrix.vec3_ext_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [mulVec_zero, add_zero, mulVec_mulVec, ← Matrix.mul_assoc, mul_inv_of_invertible,
          Matrix.one_mul, mulVec_smul]
        calc B₁ᵀ *ᵥ y + μ⁻¹ • (B₁ᵀ *ᵥ y) = (1 + μ⁻¹) • (B₁ᵀ *ᵥ y) := by rw [add_smul, one_smul]
          _ = μ • (B₁ᵀ *ᵥ y) := by rw [h1m]
      · rw [mulVec_mulVec, ← Matrix.mul_assoc, arrowSchur₁_def, zero_add, mulVec_smul, smul_smul,
          mul_inv_cancel₀ hμ0, one_smul]
      · rw [mulVec_zero, smul_zero, mulVec_mulVec, ← Matrix.mul_assoc B₂ A₁⁻¹ B₁ᵀ]; exact hy
    change K *ᵥ φ y = μ • φ y
    calc (P⁻¹ * unregArrowMatrix A₁ B₁ B₂) *ᵥ φ y =
          P⁻¹ *ᵥ (unregArrowMatrix A₁ B₁ B₂ *ᵥ φ y) := by rw [← mulVec_mulVec]
      _ = μ • ((P⁻¹ * P) *ᵥ φ y) := by rw [hAv, mulVec_smul, mulVec_mulVec]
      _ = μ • φ y := by rw [inv_mul_of_invertible, one_mulVec]
  have hker_lb : Fintype.card n₂ - Fintype.card n₃ ≤
      Module.finrank ℝ (LinearMap.ker C.mulVecLin) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
    have hrange_le : Module.finrank ℝ (LinearMap.range C.mulVecLin) ≤ Fintype.card n₃ := by
      simpa only [Module.finrank_pi] using Submodule.finrank_le (LinearMap.range C.mulVecLin)
    have hadd : Fintype.card n₂ - Fintype.card n₃ + Fintype.card n₃ = Fintype.card n₂ :=
      Nat.sub_add_cancel hcard
    rw [Module.finrank_pi] at hrn
    exact Nat.le_of_add_le_add_right
      (by linarith : Fintype.card n₂ - Fintype.card n₃ + Fintype.card n₃ ≤
        Module.finrank ℝ (LinearMap.ker C.mulVecLin) + Fintype.card n₃)
  have hfin_le : Fintype.card n₂ - Fintype.card n₃ ≤
      Module.finrank ℝ (Module.End.eigenspace K.mulVecLin μ) := by
    refine hker_lb.trans ?_
    rw [(Submodule.equivMapOfInjective φ hφ_inj (LinearMap.ker C.mulVecLin)).finrank_eq]
    exact Submodule.finrank_mono hmap_le
  have hmult_le : Module.finrank ℝ (Module.End.eigenspace K.mulVecLin μ) ≤
      K.charpoly.rootMultiplicity μ := by
    rw [← Matrix.charpoly_toLin' K]; exact LinearMap.finrank_eigenspace_le K.mulVecLin μ
  exact ⟨hfin_le, hfin_le.trans hmult_le⟩

/-- **Golden-ratio multiplicity bounds for $(\mathcal{P}_{D,2}^a)^{-1} \mathcal{A}_0$ (Theorem 8,
part 2)**: both $\frac{1 - \sqrt{5}}{2}$ and $\frac{1 + \sqrt{5}}{2}$ have geometric and algebraic
multiplicity at least $n_2 - n_3$. -/
theorem card_le_finrank_eigenspace_arrowDiagPrecond₂_golden (hA₁ : A₁.PosDef)
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥)
    (hcard : Fintype.card n₃ ≤ Fintype.card n₂) :
    let K := (arrowDiagPrecond₂ A₁ B₁ B₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂
    (Fintype.card n₂ - Fintype.card n₃ ≤
        Module.finrank ℝ (Module.End.eigenspace K.mulVecLin ((1 - Real.sqrt 5) / 2)) ∧
      Fintype.card n₂ - Fintype.card n₃ ≤
        K.charpoly.rootMultiplicity ((1 - Real.sqrt 5) / 2)) ∧
    (Fintype.card n₂ - Fintype.card n₃ ≤
        Module.finrank ℝ (Module.End.eigenspace K.mulVecLin ((1 + Real.sqrt 5) / 2)) ∧
      Fintype.card n₂ - Fintype.card n₃ ≤
        K.charpoly.rootMultiplicity ((1 + Real.sqrt 5) / 2)) := by
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  exact ⟨card_le_finrank_eigenspace_arrowDiagPrecond₂_of_sq_eq hA₁ hB₁ hB₂ hdisj hcard
      (by linear_combination hsq5 / 4),
    card_le_finrank_eigenspace_arrowDiagPrecond₂_of_sq_eq hA₁ hB₁ hB₂ hdisj hcard
      (by linear_combination hsq5 / 4)⟩

/-- When $n_3 < n_2$, both golden-ratio values $(1 \pm \sqrt{5})/2$ are eigenvalues of
$(\mathcal{P}_{D,2}^a)^{-1} \mathcal{A}_0$. -/
theorem hasEigenvalue_arrowDiagPrecond₂_golden (hA₁ : A₁.PosDef) (hB₁ : B₁.HasFullRowRank)
    (hB₂ : B₂.HasFullRowRank)
    (hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥)
    (hcard : Fintype.card n₃ < Fintype.card n₂) :
    let K := (arrowDiagPrecond₂ A₁ B₁ B₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂
    Module.End.HasEigenvalue K.mulVecLin ((1 - Real.sqrt 5) / 2) ∧
      Module.End.HasEigenvalue K.mulVecLin ((1 + Real.sqrt 5) / 2) := by
  have hpos : 0 < Fintype.card n₂ - Fintype.card n₃ := Nat.sub_pos_of_lt hcard
  obtain ⟨⟨hm, _⟩, ⟨hp, _⟩⟩ :=
    card_le_finrank_eigenspace_arrowDiagPrecond₂_golden hA₁ hB₁ hB₂ hdisj hcard.le
  have hof : ∀ μ : ℝ, 0 < Module.finrank ℝ
      (Module.End.eigenspace
        (((arrowDiagPrecond₂ A₁ B₁ B₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂).mulVecLin) μ) →
      Module.End.HasEigenvalue
        (((arrowDiagPrecond₂ A₁ B₁ B₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂).mulVecLin) μ :=
    fun μ hμ ↦ Module.End.hasEigenvalue_iff.mpr fun hbot ↦ by
      rw [hbot, finrank_bot] at hμ; exact hμ.ne' rfl
  exact ⟨hof _ (hpos.trans_le hm), hof _ (hpos.trans_le hp)⟩

end Diag2Theory

end ArrowDiagPrecond2

end Papers.arxiv_2605_14157
