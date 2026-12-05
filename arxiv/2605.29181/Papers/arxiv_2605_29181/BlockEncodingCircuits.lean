module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya, Caglar Oskay, "A
   Variational Quantum Algorithm for Nonlinear Finite Element Analysis of Hyperelastic
   Materials", arXiv:2605.29181 (v2), https://arxiv.org/abs/2605.29181, DOI:
   https://doi.org/10.13140/RG.2.2.21331.75040. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29181.QuantumPrimitives

import Papers.arxiv_2605_29181.ApproximationAndFEM

/-!
# Block-Encoding Energy Circuits (`BE1` and `BE2`)

Odd-index masking vectors and sparse circulant band actions for second-order (`P²`, `BE2`) and
first-order (`P¹`, `BE1`) block-encoding energy decompositions, element-0 nodal extraction,
assembled `p2TaylorEnergy 3` and `p1TaylorEnergy 3` block-encoding cost identities, the
Section 4.3.2 counterexample (`p2Bulk_block_encode_double_norm_counterexample`), and Section 7
uniform-mesh masking superposition reductions (`normalizeReg_m7Vec_uniform`,
`normalizeReg_p1MaskInvLenVec_uniform`) under standard Lean axioms.

## Source correspondence

- `arXiv:2605.29181v2`, `main.tex`: Sections `\ref{sec:quantum_rep}`,
  `\ref{sec:block_encoding_2nd_order_formulas}` (`main.tex:1023–1095`, Equations
  `\eqref{eq:SF2_BE_formula}`–`1092`), `\ref{sec:examples}` (`BE1` and `BE2` formulations), and
  `\ref{sec:challenges}` (`main.tex:1454`, uniform-mesh auxiliary superposition reductions).

## Formalization notes

- In `main.tex:1062–1068` (`arXiv:2605.29181v2`), the `BE2` bulk formula includes the adjoint
  `U_{\boldsymbol{\beta}^{(II,g)}}^\dagger` and explicit norm factor `\|\boldsymbol{m}^{(7)}\|`,
  but writes unnormalized `D_{\boldsymbol{m}^{(7)}}` rather than normalized
  `D_{\hat{m}^{(7)}}`, double-counting `\|\boldsymbol{m}^{(7)}\|` whenever
  `\|\boldsymbol{m}^{(7)}\| ≠ 1` (`p2Bulk_block_encode_double_norm_counterexample`);
  repaired by `p2HigherEnergy_bulk_eq_blockEncoding_normalized_transpose` using
  `diagOp (normalizeReg (m7Vec k h))`.
-/

public section

namespace Papers.arxiv_2605_29181

open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Odd-Index Masking Vectors and Circulant Band Actions -/

/-- Odd-index inverse element-length power masking vector `m^(7)` in `RealReg (2 * Nel)` for
second-order (`P²`) block-encoding energy terms (`i = 1, 3, ..., 2 * Nel - 3`). -/
noncomputable def m7Vec {Nel : ℕ} (k : ℕ) (h : Fin Nel → ℝ) : RealReg (2 * Nel) :=
  WithLp.toLp 2 fun i ↦
    if hodd : i.val % 2 = 1 ∧ i.val < 2 * Nel - 1 then
      (2 / h ⟨(i.val + 1) / 2, by omega⟩) ^ (k - 1)
    else 0

theorem m7Vec_def {Nel : ℕ} (k : ℕ) (h : Fin Nel → ℝ) :
    m7Vec k h = WithLp.toLp 2 fun i ↦
      if hodd : i.val % 2 = 1 ∧ i.val < 2 * Nel - 1 then
        (2 / h ⟨(i.val + 1) / 2, by omega⟩) ^ (k - 1)
      else 0 := by rfl

@[simp, grind =] theorem m7Vec_apply {Nel : ℕ} (k : ℕ) (h : Fin Nel → ℝ) (i : Fin (2 * Nel)) :
    (m7Vec k h).ofLp i =
      if hodd : i.val % 2 = 1 ∧ i.val < 2 * Nel - 1 then
        (2 / h ⟨(i.val + 1) / 2, by omega⟩) ^ (k - 1)
      else 0 := by rfl

theorem m7Vec_odd_apply {Nel : ℕ} (k : ℕ) (h : Fin Nel → ℝ) (e : Fin Nel) (he1 : 1 ≤ e.val) :
    (m7Vec k h).ofLp ⟨2 * e.val - 1, by omega⟩ = (2 / h e) ^ (k - 1) := by
  have hodd : (2 * e.val - 1) % 2 = 1 ∧ 2 * e.val - 1 < 2 * Nel - 1 := by omega
  have hhalf : ((2 * e.val - 1) + 1) / 2 = e.val := by omega
  have heidx : (⟨((2 * e.val - 1) + 1) / 2, by omega⟩ : Fin Nel) = e := Fin.ext hhalf
  rw [m7Vec_apply]
  split_ifs with h'
  · rw [heidx]
  · exact absurd hodd h'

theorem m7Vec_ne_zero {Nel : ℕ} (k : ℕ) (hNel : 2 ≤ Nel) {h : Fin Nel → ℝ}
    (hh : ∀ e : Fin Nel, 0 < h e) : m7Vec k h ≠ 0 := by
  intro h0
  have h1 : (m7Vec k h).ofLp ⟨1, by omega⟩ = (0 : RealReg (2 * Nel)).ofLp ⟨1, by omega⟩ := by
    rw [h0]
  have hm := m7Vec_odd_apply k h ⟨1, by omega⟩ (by dsimp; omega)
  have hidx : (⟨2 * (⟨1, by omega⟩ : Fin Nel).val - 1, by omega⟩ : Fin (2 * Nel)) =
      ⟨1, by omega⟩ := rfl
  rw [hidx] at hm
  rw [hm, WithLp.ofLp_zero, Pi.zero_apply] at h1
  exact (pow_pos (div_pos (by norm_num) (hh ⟨1, by omega⟩)) (k - 1)).ne' h1

/-- Odd-index Gauss-quadrature body-force masking vector `m^(8,g)` in `RealReg (2 * Nel)` using
element index `(i + 1) / 2`. -/
noncomputable def m8Vec {Nel : ℕ} (X : Fin (Nel + 1) → ℝ) (B : ℝ → ℝ) (g : Fin 2) :
    RealReg (2 * Nel) :=
  WithLp.toLp 2 fun i ↦
    if hodd : i.val % 2 = 1 ∧ i.val < 2 * Nel - 1 then
      (meshStep X ⟨(i.val + 1) / 2, by omega⟩ / 2) *
        B (elemGaussCoord X ⟨(i.val + 1) / 2, by omega⟩ g)
    else 0

theorem m8Vec_def {Nel : ℕ} (X : Fin (Nel + 1) → ℝ) (B : ℝ → ℝ) (g : Fin 2) :
    m8Vec X B g = WithLp.toLp 2 fun i ↦
      if hodd : i.val % 2 = 1 ∧ i.val < 2 * Nel - 1 then
        (meshStep X ⟨(i.val + 1) / 2, by omega⟩ / 2) *
          B (elemGaussCoord X ⟨(i.val + 1) / 2, by omega⟩ g)
      else 0 := by rfl

@[simp, grind =] theorem m8Vec_apply {Nel : ℕ} (X : Fin (Nel + 1) → ℝ) (B : ℝ → ℝ) (g : Fin 2)
    (i : Fin (2 * Nel)) :
    (m8Vec X B g).ofLp i =
      if hodd : i.val % 2 = 1 ∧ i.val < 2 * Nel - 1 then
        (meshStep X ⟨(i.val + 1) / 2, by omega⟩ / 2) *
          B (elemGaussCoord X ⟨(i.val + 1) / 2, by omega⟩ g)
      else 0 := by rfl

theorem m8Vec_odd_apply {Nel : ℕ} (X : Fin (Nel + 1) → ℝ) (B : ℝ → ℝ) (g : Fin 2)
    (e : Fin Nel) (he1 : 1 ≤ e.val) :
    (m8Vec X B g).ofLp ⟨2 * e.val - 1, by omega⟩ =
      (meshStep X e / 2) * B (elemGaussCoord X e g) := by
  have hodd : (2 * e.val - 1) % 2 = 1 ∧ 2 * e.val - 1 < 2 * Nel - 1 := by omega
  have hhalf : ((2 * e.val - 1) + 1) / 2 = e.val := by omega
  have heidx : (⟨((2 * e.val - 1) + 1) / 2, by omega⟩ : Fin Nel) = e := Fin.ext hhalf
  rw [m8Vec_apply]
  split_ifs with h'
  · rw [heidx]
  · exact absurd hodd h'

private theorem toEuclideanLin_ofLp_eq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (v : RealReg N) (i : Fin N) :
    (M.toEuclideanLin v).ofLp i = ∑ j : Fin N, M i j * v.ofLp j := rfl

private theorem cyclicShiftMat_sq_mulVec_apply {N : ℕ} (v : RealReg N) (i : Fin N)
    (h1 : i.val + 1 < N) (h2 : i.val + 2 < N) :
    ((cyclicShiftMat N ^ 2).toEuclideanLin v).ofLp i = v.ofLp ⟨i.val + 2, h2⟩ := by
  have hcs1 : cyclicShiftIndex i = ⟨i.val + 1, h1⟩ := by
    ext; rw [cyclicShiftIndex_val, Nat.mod_eq_of_lt h1]
  have hcs2 : cyclicShiftIndex ⟨i.val + 1, h1⟩ = ⟨i.val + 2, h2⟩ := by
    ext; rw [cyclicShiftIndex_val, Nat.mod_eq_of_lt h2]
  rw [toEuclideanLin_ofLp_eq]
  have hrow : ∀ j : Fin N, (cyclicShiftMat N ^ 2) i j =
      if j = ⟨i.val + 2, h2⟩ then 1 else 0 := fun j ↦ by
    rw [sq, Matrix.mul_apply, Fintype.sum_eq_single (cyclicShiftIndex i) fun k hk ↦ by
      simp [cyclicShiftMat_apply, hk]]
    simp [cyclicShiftMat_apply, hcs1, hcs2]
  simp_rw [hrow]; rw [Fintype.sum_eq_single ⟨i.val + 2, h2⟩ fun j hj ↦ by simp [hj]]; simp

/-- Action of `circulantBand3 (2 * Nel) b0 b1 b2` at interior odd indices `2 * e - 1`
(`1 ≤ e < Nel`). -/
theorem circulantBand3_toEuclideanLin_odd_apply {Nel : ℕ}
    {e : ℕ} (he1 : 1 ≤ e) (he : e < Nel) (b0 b1 b2 : ℝ) (v : RealReg (2 * Nel)) :
    ((circulantBand3 (2 * Nel) b0 b1 b2).toEuclideanLin v).ofLp ⟨2 * e - 1, by omega⟩ =
      b0 * v.ofLp ⟨2 * e - 1, by omega⟩ + b1 * v.ofLp ⟨2 * e, by omega⟩ +
        b2 * v.ofLp ⟨2 * e + 1, by omega⟩ := by
  let i : Fin (2 * Nel) := ⟨2 * e - 1, by omega⟩
  have h1 : i.val + 1 < 2 * Nel := by dsimp [i]; omega
  have h2 : i.val + 2 < 2 * Nel := by dsimp [i]; omega
  have hcs : cyclicShiftIndex i = ⟨2 * e, by omega⟩ := by
    ext; rw [cyclicShiftIndex_val]; dsimp [i]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hi2 : (⟨i.val + 2, h2⟩ : Fin (2 * Nel)) = ⟨2 * e + 1, by omega⟩ := by
    ext; dsimp [i]; omega
  rw [circulantBand3_def, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  have h1Op : ((1 : Matrix (Fin (2 * Nel)) (Fin (2 * Nel)) ℝ).toEuclideanLin v).ofLp i =
      v.ofLp i := by simp [Matrix.toLpLin_one]
  have hcsOp : ((cyclicShiftMat (2 * Nel)).toEuclideanLin v).ofLp i =
      v.ofLp ⟨2 * e, by omega⟩ := by
    rw [← cyclicShiftOp_def, cyclicShiftOp_apply, hcs]
  have hsqOp : ((cyclicShiftMat (2 * Nel) ^ 2).toEuclideanLin v).ofLp i =
      v.ofLp ⟨2 * e + 1, by omega⟩ := by
    rw [cyclicShiftMat_sq_mulVec_apply v i h1 h2, hi2]
  rw [h1Op, hcsOp, hsqOp]

/-- On interior elements `1 ≤ e < Nel`, `circulantBand3` for `betaI` evaluates `p2` Gauss-point
interpolations of `extendLeftDirichlet uBar v`. -/
theorem circulantBand3_betaI_toEuclideanLin_odd_apply {Nel : ℕ}
    {e : ℕ} (he1 : 1 ≤ e) (he : e < Nel) (g : Fin 2) (uBar : ℝ) (v : RealReg (2 * Nel)) :
    ((circulantBand3 (2 * Nel) (betaI 0 g) (betaI 1 g) (betaI 2 g)).toEuclideanLin v).ofLp
        ⟨2 * e - 1, by omega⟩ =
      ∑ j : Fin 3, extendLeftDirichlet uBar v (p2LocalNode Nel ⟨e, he⟩ j) * betaI j g := by
  rw [circulantBand3_toEuclideanLin_odd_apply he1 he, Fin.sum_univ_three]
  have hn0 : p2LocalNode Nel ⟨e, he⟩ 0 = (⟨2 * e - 1, by omega⟩ : Fin (2 * Nel)).succ := by
    ext; simp [p2LocalNode_val]; omega
  have hn1 : p2LocalNode Nel ⟨e, he⟩ 1 = (⟨2 * e, by omega⟩ : Fin (2 * Nel)).succ := by
    ext; simp [p2LocalNode_val]
  have hn2 : p2LocalNode Nel ⟨e, he⟩ 2 = (⟨2 * e + 1, by omega⟩ : Fin (2 * Nel)).succ := by
    ext; simp [p2LocalNode_val]
  rw [hn0, hn1, hn2, extendLeftDirichlet_succ, extendLeftDirichlet_succ, extendLeftDirichlet_succ]
  ring

/-- On interior elements `1 ≤ e < Nel`, `circulantBand3` for `betaII` evaluates `p2` Gauss-point
reference derivatives of `extendLeftDirichlet uBar v`. -/
theorem circulantBand3_betaII_toEuclideanLin_odd_apply {Nel : ℕ}
    {e : ℕ} (he1 : 1 ≤ e) (he : e < Nel) (g : Fin 2) (uBar : ℝ) (v : RealReg (2 * Nel)) :
    ((circulantBand3 (2 * Nel) (betaII 0 g) (betaII 1 g) (betaII 2 g)).toEuclideanLin v).ofLp
        ⟨2 * e - 1, by omega⟩ =
      ∑ j : Fin 3, extendLeftDirichlet uBar v (p2LocalNode Nel ⟨e, he⟩ j) * betaII j g := by
  rw [circulantBand3_toEuclideanLin_odd_apply he1 he, Fin.sum_univ_three]
  have hn0 : p2LocalNode Nel ⟨e, he⟩ 0 = (⟨2 * e - 1, by omega⟩ : Fin (2 * Nel)).succ := by
    ext; simp [p2LocalNode_val]; omega
  have hn1 : p2LocalNode Nel ⟨e, he⟩ 1 = (⟨2 * e, by omega⟩ : Fin (2 * Nel)).succ := by
    ext; simp [p2LocalNode_val]
  have hn2 : p2LocalNode Nel ⟨e, he⟩ 2 = (⟨2 * e + 1, by omega⟩ : Fin (2 * Nel)).succ := by
    ext; simp [p2LocalNode_val]
  rw [hn0, hn1, hn2, extendLeftDirichlet_succ, extendLeftDirichlet_succ, extendLeftDirichlet_succ]
  ring

/-- Action of `circulantBand2 N a0 a1` at interior indices `e - 1` (`1 ≤ e < N`). -/
theorem circulantBand2_toEuclideanLin_apply {N : ℕ}
    {e : ℕ} (he1 : 1 ≤ e) (he : e < N) (a0 a1 : ℝ) (v : RealReg N) :
    ((circulantBand2 N a0 a1).toEuclideanLin v).ofLp ⟨e - 1, by omega⟩ =
      a0 * v.ofLp ⟨e - 1, by omega⟩ + a1 * v.ofLp ⟨e, by omega⟩ := by
  let i : Fin N := ⟨e - 1, by omega⟩
  have hcs : cyclicShiftIndex i = ⟨e, by omega⟩ := by
    ext; rw [cyclicShiftIndex_val]; dsimp [i]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [circulantBand2_def, map_add, map_smul, map_smul]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  have h1Op : ((1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin v).ofLp i = v.ofLp i := by
    simp [Matrix.toLpLin_one]
  have hcsOp : ((cyclicShiftMat N).toEuclideanLin v).ofLp i = v.ofLp ⟨e, by omega⟩ := by
    rw [← cyclicShiftOp_def, cyclicShiftOp_apply, hcs]
  rw [h1Op, hcsOp]

/-- On interior `P¹` elements `1 ≤ e < N`, `circulantBand2` for `alphaI` evaluates linear Gauss
interpolations of `extendLeftDirichlet uBar v`. -/
theorem circulantBand2_alphaI_toEuclideanLin_apply {N : ℕ}
    {e : ℕ} (he1 : 1 ≤ e) (he : e < N) (g : Fin 2) (uBar : ℝ) (v : RealReg N) :
    ((circulantBand2 N (alphaI 0 g) (alphaI 1 g)).toEuclideanLin v).ofLp ⟨e - 1, by omega⟩ =
      extendLeftDirichlet uBar v (⟨e, by omega⟩ : Fin N).castSucc * alphaI 0 g +
        extendLeftDirichlet uBar v (⟨e, by omega⟩ : Fin N).succ * alphaI 1 g := by
  rw [circulantBand2_toEuclideanLin_apply he1 he]
  have hc0 : (⟨e, by omega⟩ : Fin N).castSucc = (⟨e - 1, by omega⟩ : Fin N).succ := by
    ext; simp; omega
  have hc1 : (⟨e, by omega⟩ : Fin N).succ = (⟨e, by omega⟩ : Fin N).succ := rfl
  rw [hc0, hc1, extendLeftDirichlet_succ, extendLeftDirichlet_succ]
  ring

/-- On interior `P¹` elements `1 ≤ e < N`, `circulantBand2` for `alphaII` evaluates
`(u_{e+1} - u_e) / 2` for `extendLeftDirichlet uBar v`. -/
theorem circulantBand2_alphaII_toEuclideanLin_apply {N : ℕ}
    {e : ℕ} (he1 : 1 ≤ e) (he : e < N) (uBar : ℝ) (v : RealReg N) :
    ((circulantBand2 N (alphaII 0) (alphaII 1)).toEuclideanLin v).ofLp ⟨e - 1, by omega⟩ =
      (extendLeftDirichlet uBar v (⟨e, by omega⟩ : Fin N).succ -
        extendLeftDirichlet uBar v (⟨e, by omega⟩ : Fin N).castSucc) / 2 := by
  rw [circulantBand2_toEuclideanLin_apply he1 he, alphaII_zero, alphaII_one]
  have hc0 : (⟨e, by omega⟩ : Fin N).castSucc = (⟨e - 1, by omega⟩ : Fin N).succ := by
    ext; simp; omega
  rw [hc0, extendLeftDirichlet_succ, extendLeftDirichlet_succ]; ring

/-- Interior masking vector for `P¹` (`BE1`) degree-`k` strain energy (`i = 0, ..., N - 2`). -/
noncomputable def p1MaskInvLenVec {N : ℕ} (k : ℕ) (h : Fin N → ℝ) : RealReg N :=
  WithLp.toLp 2 fun i ↦
    if hi : i.val < N - 1 then 2 * (2 / h ⟨i.val + 1, by omega⟩) ^ (k - 1) else 0

theorem p1MaskInvLenVec_def {N : ℕ} (k : ℕ) (h : Fin N → ℝ) :
    p1MaskInvLenVec k h = WithLp.toLp 2 fun i ↦
      if hi : i.val < N - 1 then 2 * (2 / h ⟨i.val + 1, by omega⟩) ^ (k - 1) else 0 := by rfl

@[simp, grind =] theorem p1MaskInvLenVec_apply {N : ℕ} (k : ℕ) (h : Fin N → ℝ) (i : Fin N) :
    (p1MaskInvLenVec k h).ofLp i =
      if hi : i.val < N - 1 then 2 * (2 / h ⟨i.val + 1, by omega⟩) ^ (k - 1) else 0 := by rfl

theorem p1MaskInvLenVec_ne_zero {N : ℕ} (k : ℕ) (hN : 2 ≤ N) {h : Fin N → ℝ}
    (hh : ∀ e : Fin N, 0 < h e) : p1MaskInvLenVec k h ≠ 0 := by
  intro h0
  have h1 : (p1MaskInvLenVec k h).ofLp ⟨0, by omega⟩ =
      (0 : RealReg N).ofLp ⟨0, by omega⟩ := by rw [h0]
  rw [p1MaskInvLenVec_apply, dite_eq_left (by dsimp; omega), WithLp.ofLp_zero,
    Pi.zero_apply] at h1
  exact (mul_pos (by norm_num)
    (pow_pos (div_pos (by norm_num) (hh ⟨1, by omega⟩)) (k - 1))).ne' h1

/-- Interior Gauss-quadrature body-force masking vector for `P¹` (`BE1`) (`i = 0, ..., N - 2`). -/
noncomputable def p1MaskBodyVec {N : ℕ} (X : Fin (N + 1) → ℝ) (B : ℝ → ℝ) (g : Fin 2) :
    RealReg N :=
  WithLp.toLp 2 fun i ↦
    if hi : i.val < N - 1 then
      (meshStep X ⟨i.val + 1, by omega⟩ / 2) * B (elemGaussCoord X ⟨i.val + 1, by omega⟩ g)
    else 0

theorem p1MaskBodyVec_def {N : ℕ} (X : Fin (N + 1) → ℝ) (B : ℝ → ℝ) (g : Fin 2) :
    p1MaskBodyVec X B g = WithLp.toLp 2 fun i ↦
      if hi : i.val < N - 1 then
        (meshStep X ⟨i.val + 1, by omega⟩ / 2) * B (elemGaussCoord X ⟨i.val + 1, by omega⟩ g)
      else 0 := by rfl

@[simp, grind =] theorem p1MaskBodyVec_apply {N : ℕ} (X : Fin (N + 1) → ℝ) (B : ℝ → ℝ)
    (g : Fin 2) (i : Fin N) :
    (p1MaskBodyVec X B g).ofLp i =
      if hi : i.val < N - 1 then
        (meshStep X ⟨i.val + 1, by omega⟩ / 2) * B (elemGaussCoord X ⟨i.val + 1, by omega⟩ g)
      else 0 := by rfl

/-! ### 2. `P²` and `P¹` Block-Encoding Energy Decompositions (`BE2` & `BE1`) -/

/-- Iterated diagonal operator `D_q^m` acting on `RealReg N`. -/
noncomputable def powDiagOp {N : ℕ} (q : RealReg N) : ℕ → (RealReg N →ₗ[ℝ] RealReg N)
  | 0 => LinearMap.id
  | m + 1 => diagOp q ∘ₗ powDiagOp q m

theorem powDiagOp_zero {N : ℕ} (q : RealReg N) : powDiagOp q 0 = LinearMap.id := by rfl

theorem powDiagOp_succ {N : ℕ} (q : RealReg N) (m : ℕ) :
    powDiagOp q (m + 1) = diagOp q ∘ₗ powDiagOp q m := by rfl

@[simp, grind =] theorem powDiagOp_apply {N : ℕ} (q : RealReg N) (m : ℕ) (p : RealReg N)
    (i : Fin N) : (powDiagOp q m p).ofLp i = q.ofLp i ^ m * p.ofLp i := by
  induction m with
  | zero => simp [powDiagOp_zero]
  | succ m ih =>
    rw [powDiagOp_succ, LinearMap.comp_apply, diagOp_apply, ih, pow_succ']; ring

/-- Left-boundary Dirichlet node extraction `(extendLeftDirichlet uBar (lam0 • vHat)) 0 = uBar`. -/
theorem extendLeftDirichlet_zero_eq {N : ℕ} (uBar lam0 : ℝ) (vHat : RealReg N) :
    extendLeftDirichlet uBar (lam0 • vHat) 0 = uBar :=
  extendLeftDirichlet_zero uBar (lam0 • vHat)

/-- First interior nodal extraction `u_1 = lam0 * ⟪vHat, ketBasis N 0⟫_ℝ`. -/
theorem extendLeftDirichlet_succ_zero_eq_inner {N : ℕ} [NeZero N] (uBar lam0 : ℝ)
    (vHat : RealReg N) :
    extendLeftDirichlet uBar (lam0 • vHat) (0 : Fin N).succ = lam0 * ⟪vHat, ketBasis N 0⟫_ℝ := by
  rw [extendLeftDirichlet_succ, ketBasis_def, real_inner_comm, EuclideanSpace.inner_single_left]
  simp

/-- Second interior nodal extraction `u_2 = lam0 * ⟪vHat, ketBasis N ⟨1, _⟩⟫_ℝ` for `2 ≤ N`. -/
theorem extendLeftDirichlet_succ_one_eq_inner {N : ℕ} (hN : 2 ≤ N) (uBar lam0 : ℝ)
    (vHat : RealReg N) :
    extendLeftDirichlet uBar (lam0 • vHat) (⟨1, by omega⟩ : Fin N).succ =
      lam0 * ⟪vHat, ketBasis N ⟨1, by omega⟩⟫_ℝ := by
  rw [extendLeftDirichlet_succ, ketBasis_def, real_inner_comm, EuclideanSpace.inner_single_left]
  simp

private theorem inner_toEuclideanLin_left_real {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (x y : RealReg N) : ⟪B.toEuclideanLin x, y⟫_ℝ = ⟪x, Bᵀ.toEuclideanLin y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_ofLp_eq]
  simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [Matrix.transpose_apply]; ring

private theorem diagOp_norm_smul_normalizeReg {N : ℕ} (m w : RealReg N) :
    diagOp m w = ‖m‖ • diagOp (normalizeReg m) w := by
  ext i
  have hm : (‖m‖ • normalizeReg m).ofLp i = m.ofLp i :=
    congrArg (fun x : RealReg N ↦ x.ofLp i) (norm_smul_normalizeReg m)
  simp only [diagOp_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← hm]; ring

private theorem powDiagOp_one_eq_diagOp {N : ℕ} (w m : RealReg N) :
    powDiagOp w 1 m = diagOp m w := by
  ext i; simp only [powDiagOp_apply, pow_one, diagOp_apply, mul_comm]

private theorem sum_fin_split_zero {N : ℕ} (hN : 1 ≤ N) (f : Fin N → ℝ) :
    (∑ e : Fin N, f e) =
      f ⟨0, by omega⟩ + ∑ e ∈ Finset.univ.filter (fun e : Fin N ↦ 1 ≤ e.val), f e := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : Fin N ↦ 1 ≤ e.val)]
  rw [show Finset.univ.filter (fun e : Fin N ↦ ¬ 1 ≤ e.val) = ({⟨0, by omega⟩} : Finset (Fin N))
    from by ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]; omega, Finset.sum_singleton, add_comm]

private theorem sum_bulk_elem_eq_sum_odd {Nel : ℕ} (F : Fin Nel → ℝ) (G : Fin (2 * Nel) → ℝ)
    (hFG : ∀ (e : Fin Nel) (he1 : 1 ≤ e.val), F e = G ⟨2 * e.val - 1, by omega⟩)
    (hG0 : ∀ i : Fin (2 * Nel), ¬ (i.val % 2 = 1 ∧ i.val < 2 * Nel - 1) → G i = 0) :
    (∑ e ∈ Finset.univ.filter (fun e : Fin Nel ↦ 1 ≤ e.val), F e) = ∑ i : Fin (2 * Nel), G i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (2 * Nel) ↦ i.val % 2 = 1 ∧ i.val < 2 * Nel - 1)]
  rw [Finset.sum_eq_zero (fun i hi ↦ hG0 i (Finset.mem_filter.mp hi).2), add_zero]
  refine Finset.sum_bij (fun e he ↦ ⟨2 * e.val - 1, by have := (Finset.mem_filter.mp he).2; omega⟩)
    (fun e he ↦ by have := (Finset.mem_filter.mp he).2
                   simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (fun e1 he1 e2 he2 h ↦ by
      have := (Finset.mem_filter.mp he1).2; have := (Finset.mem_filter.mp he2).2
      have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
    (fun i hi ↦ by
      obtain ⟨_, _, _⟩ := Finset.mem_filter.mp hi
      refine ⟨⟨(i.val + 1) / 2, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (fun e he ↦ hFG e (Finset.mem_filter.mp he).2)

private theorem sum_bulk_elem_eq_sum_pred {N : ℕ} (F : Fin N → ℝ) (G : Fin N → ℝ)
    (hFG : ∀ (e : Fin N) (he1 : 1 ≤ e.val), F e = G ⟨e.val - 1, by omega⟩)
    (hG0 : ∀ i : Fin N, ¬ (i.val < N - 1) → G i = 0) :
    (∑ e ∈ Finset.univ.filter (fun e : Fin N ↦ 1 ≤ e.val), F e) = ∑ i : Fin N, G i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ i.val < N - 1)]
  rw [Finset.sum_eq_zero (fun i hi ↦ hG0 i (Finset.mem_filter.mp hi).2), add_zero]
  refine Finset.sum_bij (fun e he ↦ ⟨e.val - 1, by have := (Finset.mem_filter.mp he).2; omega⟩)
    (fun e he ↦ by have := (Finset.mem_filter.mp he).2
                   simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (fun e1 he1 e2 he2 h ↦ by
      have := (Finset.mem_filter.mp he1).2; have := (Finset.mem_filter.mp he2).2
      have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
    (fun i hi ↦ by
      obtain ⟨_, _⟩ := Finset.mem_filter.mp hi
      refine ⟨⟨i.val + 1, by omega⟩, ?_, Fin.ext (by dsimp)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (fun e he ↦ hFG e (Finset.mem_filter.mp he).2)

/-- Splitting `p2QuadEnergy` (`1 ≤ Nel`) into element `0` and bulk elements `1 ≤ e < Nel`. -/
theorem p2QuadEnergy_split_elem0 {Nel : ℕ} (hNel : 1 ≤ Nel) (μ : ℝ) (h : Fin Nel → ℝ)
    (u : Fin (2 * Nel + 1) → ℝ) : p2QuadEnergy μ h u = μ * ((∑ g : Fin 2, (2 / h ⟨0, by omega⟩) *
      (∑ j : Fin 3, u (p2LocalNode Nel ⟨0, by omega⟩ j) * betaII j g) ^ 2) +
      ∑ e ∈ Finset.univ.filter (fun e : Fin Nel ↦ 1 ≤ e.val),
        ∑ g : Fin 2, (2 / h e) * (∑ j : Fin 3, u (p2LocalNode Nel e j) * betaII j g) ^ 2) := by
  rw [p2QuadEnergy_apply, sum_fin_split_zero hNel]

/-- Splitting `p2HigherEnergy k` (`1 ≤ Nel`) into element `0` and bulk elements `1 ≤ e < Nel`. -/
theorem p2HigherEnergy_split_elem0 (k : ℕ) {Nel : ℕ} (hNel : 1 ≤ Nel) (μ : ℝ) (h : Fin Nel → ℝ)
    (u : Fin (2 * Nel + 1) → ℝ) : p2HigherEnergy k μ h u = μ * ((-1 : ℝ) ^ k / (k : ℝ)) *
      ((∑ g : Fin 2, (2 / h ⟨0, by omega⟩) ^ (k - 1) *
          (∑ j : Fin 3, u (p2LocalNode Nel ⟨0, by omega⟩ j) * betaII j g) ^ k) +
        ∑ e ∈ Finset.univ.filter (fun e : Fin Nel ↦ 1 ≤ e.val), ∑ g : Fin 2,
          (2 / h e) ^ (k - 1) * (∑ j : Fin 3, u (p2LocalNode Nel e j) * betaII j g) ^ k) := by
  rw [p2HigherEnergy_apply, sum_fin_split_zero hNel]

/-- Splitting `p2BodyEnergy` (`1 ≤ Nel`) into element `0` and bulk elements `1 ≤ e < Nel`. -/
theorem p2BodyEnergy_split_elem0 {Nel : ℕ} (hNel : 1 ≤ Nel) (X : Fin (Nel + 1) → ℝ) (B : ℝ → ℝ)
    (u : Fin (2 * Nel + 1) → ℝ) : p2BodyEnergy X B u = -(∑ g : Fin 2,
      (meshStep X ⟨0, by omega⟩ / 2) * (∑ j : Fin 3, u (p2LocalNode Nel ⟨0, by omega⟩ j) *
        betaI j g) * B (elemGaussCoord X ⟨0, by omega⟩ g)) -
      ∑ e ∈ Finset.univ.filter (fun e : Fin Nel ↦ 1 ≤ e.val), ∑ g : Fin 2,
        (meshStep X e / 2) * (∑ j : Fin 3, u (p2LocalNode Nel e j) * betaI j g) *
          B (elemGaussCoord X e g) := by
  rw [p2BodyEnergy_apply, sum_fin_split_zero hNel]; ring

/-- Splitting `p2TaylorEnergy 3` (`1 ≤ Nel`) into element-`0`, bulk (`1 ≤ e < Nel`), and traction
terms. -/
theorem p2TaylorEnergy_three_split_elem0 {Nel : ℕ} (hNel : 1 ≤ Nel) (μ pBar : ℝ)
    (X : Fin (Nel + 1) → ℝ) (B : ℝ → ℝ) (u : Fin (2 * Nel + 1) → ℝ) :
    p2TaylorEnergy 3 μ pBar X B u = -(∑ g : Fin 2, (meshStep X ⟨0, by omega⟩ / 2) *
        (∑ j : Fin 3, u (p2LocalNode Nel ⟨0, by omega⟩ j) * betaI j g) *
        B (elemGaussCoord X ⟨0, by omega⟩ g)) -
      (∑ e ∈ Finset.univ.filter (fun e : Fin Nel ↦ 1 ≤ e.val), ∑ g : Fin 2, (meshStep X e / 2) *
        (∑ j : Fin 3, u (p2LocalNode Nel e j) * betaI j g) * B (elemGaussCoord X e g)) +
      μ * ((∑ g : Fin 2, (2 / meshStep X ⟨0, by omega⟩) *
          (∑ j : Fin 3, u (p2LocalNode Nel ⟨0, by omega⟩ j) * betaII j g) ^ 2) +
        ∑ e ∈ Finset.univ.filter (fun e : Fin Nel ↦ 1 ≤ e.val), ∑ g : Fin 2,
          (2 / meshStep X e) * (∑ j : Fin 3, u (p2LocalNode Nel e j) * betaII j g) ^ 2) -
      (μ / 3) * ((∑ g : Fin 2, (2 / meshStep X ⟨0, by omega⟩) ^ 2 *
          (∑ j : Fin 3, u (p2LocalNode Nel ⟨0, by omega⟩ j) * betaII j g) ^ 3) +
        ∑ e ∈ Finset.univ.filter (fun e : Fin Nel ↦ 1 ≤ e.val), ∑ g : Fin 2,
          (2 / meshStep X e) ^ 2 * (∑ j : Fin 3, u (p2LocalNode Nel e j) * betaII j g) ^ 3) -
      pBar * u (Fin.last (2 * Nel)) := by
  have hneg : (-1 : ℝ) ^ 3 / ((3 : ℕ) : ℝ) = -(1 / 3) := by norm_num
  rw [p2TaylorEnergy_apply, show Finset.Icc (3 : ℕ) 3 = {3} by decide, Finset.sum_singleton,
    p2BodyEnergy_split_elem0 hNel, p2QuadEnergy_split_elem0 hNel,
    p2HigherEnergy_split_elem0 3 hNel, hneg]; ring

private lemma p2BulkElem_factor {Nel k : ℕ} (hk : 2 ≤ k) (h : Fin Nel → ℝ) (g : Fin 2)
    (uBar lam0 : ℝ) (vHat : RealReg (2 * Nel)) (e : Fin Nel) (he1 : 1 ≤ e.val) :
    let B_II_g := circulantBand3 (2 * Nel) (betaII 0 g) (betaII 1 g) (betaII 2 g)
    let ell_v := B_II_g.toEuclideanLin vHat
    (2 / h e) ^ (k - 1) *
        (∑ j : Fin 3, extendLeftDirichlet uBar (lam0 • vHat) (p2LocalNode Nel e j) *
          betaII j g) ^ k =
      lam0 ^ k * ⟪ell_v.ofLp ⟨2 * e.val - 1, by omega⟩,
        (powDiagOp ell_v (k - 2) (diagOp (m7Vec k h) ell_v)).ofLp ⟨2 * e.val - 1, by omega⟩⟫_ℝ := by
  dsimp only
  let B_II_g := circulantBand3 (2 * Nel) (betaII 0 g) (betaII 1 g) (betaII 2 g)
  let ell_v := B_II_g.toEuclideanLin vHat
  have hlin : (B_II_g.toEuclideanLin (lam0 • vHat)).ofLp ⟨2 * e.val - 1, by omega⟩ =
      lam0 * ell_v.ofLp ⟨2 * e.val - 1, by omega⟩ := by rw [map_smul]; rfl
  have hband := circulantBand3_betaII_toEuclideanLin_odd_apply he1 e.isLt g uBar (lam0 • vHat)
  rw [Fin.eta] at hband
  rw [← hband, hlin, RCLike.inner_apply, conj_trivial, powDiagOp_apply, diagOp_apply,
    m7Vec_odd_apply k h e he1]
  have h1 : (lam0 * ell_v.ofLp ⟨2 * e.val - 1, by omega⟩) ^ k =
      lam0 ^ k * (ell_v.ofLp ⟨2 * e.val - 1, by omega⟩ *
        (ell_v.ofLp ⟨2 * e.val - 1, by omega⟩ ^ (k - 2) *
          ell_v.ofLp ⟨2 * e.val - 1, by omega⟩)) := by
    have hk_split : k = 1 + ((k - 2) + 1) := by omega
    rw [mul_pow]; congr 1
    conv_lhs => rw [hk_split, pow_add, pow_add, pow_one]
  rw [h1]; ring

/-- Unnormalized `BE2` block-encoding realization of the bulk degree-`k` (`2 ≤ k`) `P²`
strain-energy sum at Gauss point `g`. -/
theorem p2HigherEnergy_bulk_eq_blockEncoding_unnormalized {Nel k : ℕ}
    (hk : 2 ≤ k) (h : Fin Nel → ℝ) (g : Fin 2) (uBar lam0 : ℝ) (vHat : RealReg (2 * Nel)) :
    (∑ e ∈ Finset.univ.filter (fun e : Fin Nel ↦ 1 ≤ e.val),
      (2 / h e) ^ (k - 1) *
        (∑ j : Fin 3, extendLeftDirichlet uBar (lam0 • vHat) (p2LocalNode Nel e j) *
          betaII j g) ^ k) =
      lam0 ^ k *
        ⟪(circulantBand3 (2 * Nel) (betaII 0 g) (betaII 1 g) (betaII 2 g)).toEuclideanLin vHat,
          powDiagOp
            ((circulantBand3 (2 * Nel) (betaII 0 g) (betaII 1 g) (betaII 2 g)).toEuclideanLin vHat)
            (k - 2)
            (diagOp (m7Vec k h)
              ((circulantBand3 (2 * Nel) (betaII 0 g) (betaII 1 g)
                (betaII 2 g)).toEuclideanLin vHat))⟫_ℝ := by
  have hm := p2BulkElem_factor (Nel := Nel) hk h g uBar lam0 vHat
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine sum_bulk_elem_eq_sum_odd _ _ hm fun i hi ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, powDiagOp_apply, diagOp_apply,
    m7Vec_apply, dite_eq_right hi]; ring

/-- Transpose-form unnormalized `BE2` block-encoding realization of the bulk degree-`k` (`2 ≤ k`)
`P²` strain-energy sum at Gauss point `g`. -/
theorem p2HigherEnergy_bulk_eq_blockEncoding_transpose {Nel k : ℕ}
    (hk : 2 ≤ k) (h : Fin Nel → ℝ) (g : Fin 2) (uBar lam0 : ℝ) (vHat : RealReg (2 * Nel)) :
    (∑ e ∈ Finset.univ.filter (fun e : Fin Nel ↦ 1 ≤ e.val),
      (2 / h e) ^ (k - 1) *
        (∑ j : Fin 3, extendLeftDirichlet uBar (lam0 • vHat) (p2LocalNode Nel e j) *
          betaII j g) ^ k) =
      lam0 ^ k *
        ⟪vHat, (circulantBand3 (2 * Nel) (betaII 0 g) (betaII 1 g) (betaII 2 g))ᵀ.toEuclideanLin
          (powDiagOp
            ((circulantBand3 (2 * Nel) (betaII 0 g) (betaII 1 g) (betaII 2 g)).toEuclideanLin vHat)
            (k - 2)
            (diagOp (m7Vec k h)
              ((circulantBand3 (2 * Nel) (betaII 0 g) (betaII 1 g)
                (betaII 2 g)).toEuclideanLin vHat)))⟫_ℝ := by
  rw [p2HigherEnergy_bulk_eq_blockEncoding_unnormalized hk, inner_toEuclideanLin_left_real]

/-- Normalized `BE2` QNPU block-encoding realization of the bulk degree-`k` (`2 ≤ k`) `P²`
strain-energy sum at Gauss point `g`. -/
theorem p2HigherEnergy_bulk_eq_blockEncoding {Nel k : ℕ} (hk : 2 ≤ k)
    (h : Fin Nel → ℝ) (g : Fin 2) (uBar lam0 : ℝ) (vHat : RealReg (2 * Nel)) :
    (∑ e ∈ Finset.univ.filter (fun e : Fin Nel ↦ 1 ≤ e.val),
      (2 / h e) ^ (k - 1) *
        (∑ j : Fin 3, extendLeftDirichlet uBar (lam0 • vHat) (p2LocalNode Nel e j) *
          betaII j g) ^ k) =
      lam0 ^ k * ‖m7Vec k h‖ *
        ⟪(circulantBand3 (2 * Nel) (betaII 0 g) (betaII 1 g) (betaII 2 g)).toEuclideanLin vHat,
          powDiagOp
            ((circulantBand3 (2 * Nel) (betaII 0 g) (betaII 1 g) (betaII 2 g)).toEuclideanLin vHat)
            (k - 2)
            (diagOp (normalizeReg (m7Vec k h))
              ((circulantBand3 (2 * Nel) (betaII 0 g) (betaII 1 g)
                (betaII 2 g)).toEuclideanLin vHat))⟫_ℝ := by
  rw [p2HigherEnergy_bulk_eq_blockEncoding_unnormalized hk,
    diagOp_norm_smul_normalizeReg (m7Vec k h), map_smul, inner_smul_right]; ring

/-- Transpose-form normalized `BE2` QNPU block-encoding realization of the bulk degree-`k` (`2 ≤ k`)
`P²` strain-energy sum at Gauss point `g`. -/
theorem p2HigherEnergy_bulk_eq_blockEncoding_normalized_transpose {Nel k : ℕ}
    (hk : 2 ≤ k) (h : Fin Nel → ℝ) (g : Fin 2) (uBar lam0 : ℝ)
    (vHat : RealReg (2 * Nel)) :
    (∑ e ∈ Finset.univ.filter (fun e : Fin Nel ↦ 1 ≤ e.val),
      (2 / h e) ^ (k - 1) *
        (∑ j : Fin 3, extendLeftDirichlet uBar (lam0 • vHat) (p2LocalNode Nel e j) *
          betaII j g) ^ k) =
      lam0 ^ k * ‖m7Vec k h‖ *
        ⟪vHat, (circulantBand3 (2 * Nel) (betaII 0 g) (betaII 1 g) (betaII 2 g))ᵀ.toEuclideanLin
          (powDiagOp
            ((circulantBand3 (2 * Nel) (betaII 0 g) (betaII 1 g) (betaII 2 g)).toEuclideanLin vHat)
            (k - 2)
            (diagOp (normalizeReg (m7Vec k h))
              ((circulantBand3 (2 * Nel) (betaII 0 g) (betaII 1 g)
                (betaII 2 g)).toEuclideanLin vHat)))⟫_ℝ := by
  rw [p2HigherEnergy_bulk_eq_blockEncoding hk, inner_toEuclideanLin_left_real]

/-- Unnormalized `BE2` block-encoding realization of the bulk quadratic `P²` sum. -/
theorem p2QuadEnergy_bulk_eq_blockEncoding_unnormalized {Nel : ℕ}
    (h : Fin Nel → ℝ) (g : Fin 2) (uBar lam0 : ℝ) (vHat : RealReg (2 * Nel)) :
    let B_II_g := circulantBand3 (2 * Nel) (betaII 0 g) (betaII 1 g) (betaII 2 g)
    (∑ e ∈ Finset.univ.filter (fun e : Fin Nel ↦ 1 ≤ e.val), (2 / h e) *
      (∑ j : Fin 3, extendLeftDirichlet uBar (lam0 • vHat) (p2LocalNode Nel e j) *
        betaII j g) ^ 2) =
      lam0 ^ 2 * ⟪B_II_g.toEuclideanLin vHat,
        diagOp (m7Vec 2 h) (B_II_g.toEuclideanLin vHat)⟫_ℝ := by
  simpa [powDiagOp_zero] using
    p2HigherEnergy_bulk_eq_blockEncoding_unnormalized (by decide : 2 ≤ 2) h g uBar lam0 vHat

/-- Transpose-form unnormalized `BE2` block-encoding realization of the bulk quadratic `P²` sum. -/
theorem p2QuadEnergy_bulk_eq_blockEncoding_transpose {Nel : ℕ}
    (h : Fin Nel → ℝ) (g : Fin 2) (uBar lam0 : ℝ) (vHat : RealReg (2 * Nel)) :
    let B_II_g := circulantBand3 (2 * Nel) (betaII 0 g) (betaII 1 g) (betaII 2 g)
    (∑ e ∈ Finset.univ.filter (fun e : Fin Nel ↦ 1 ≤ e.val), (2 / h e) *
      (∑ j : Fin 3, extendLeftDirichlet uBar (lam0 • vHat) (p2LocalNode Nel e j) *
        betaII j g) ^ 2) =
      lam0 ^ 2 * ⟪vHat, B_II_gᵀ.toEuclideanLin
        (diagOp (m7Vec 2 h) (B_II_g.toEuclideanLin vHat))⟫_ℝ := by
  simpa [powDiagOp_zero] using
    p2HigherEnergy_bulk_eq_blockEncoding_transpose (by decide : 2 ≤ 2) h g uBar lam0 vHat

/-- Normalized `BE2` QNPU block-encoding realization of the bulk quadratic `P²` sum. -/
theorem p2QuadEnergy_bulk_eq_blockEncoding {Nel : ℕ}
    (h : Fin Nel → ℝ) (g : Fin 2) (uBar lam0 : ℝ) (vHat : RealReg (2 * Nel)) :
    let B_II_g := circulantBand3 (2 * Nel) (betaII 0 g) (betaII 1 g) (betaII 2 g)
    (∑ e ∈ Finset.univ.filter (fun e : Fin Nel ↦ 1 ≤ e.val), (2 / h e) *
      (∑ j : Fin 3, extendLeftDirichlet uBar (lam0 • vHat) (p2LocalNode Nel e j) *
        betaII j g) ^ 2) =
      lam0 ^ 2 * ‖m7Vec 2 h‖ * ⟪B_II_g.toEuclideanLin vHat,
        diagOp (normalizeReg (m7Vec 2 h)) (B_II_g.toEuclideanLin vHat)⟫_ℝ := by
  simpa [powDiagOp_zero] using
    p2HigherEnergy_bulk_eq_blockEncoding (by decide : 2 ≤ 2) h g uBar lam0 vHat

/-- Transpose-form normalized `BE2` QNPU block-encoding realization of the bulk quadratic `P²`
sum. -/
theorem p2QuadEnergy_bulk_eq_blockEncoding_normalized_transpose {Nel : ℕ}
    (h : Fin Nel → ℝ) (g : Fin 2) (uBar lam0 : ℝ)
    (vHat : RealReg (2 * Nel)) :
    let B_II_g := circulantBand3 (2 * Nel) (betaII 0 g) (betaII 1 g) (betaII 2 g)
    (∑ e ∈ Finset.univ.filter (fun e : Fin Nel ↦ 1 ≤ e.val), (2 / h e) *
      (∑ j : Fin 3, extendLeftDirichlet uBar (lam0 • vHat) (p2LocalNode Nel e j) *
        betaII j g) ^ 2) =
      lam0 ^ 2 * ‖m7Vec 2 h‖ * ⟪vHat, B_II_gᵀ.toEuclideanLin
        (diagOp (normalizeReg (m7Vec 2 h)) (B_II_g.toEuclideanLin vHat))⟫_ℝ := by
  simpa [powDiagOp_zero] using
    p2HigherEnergy_bulk_eq_blockEncoding_normalized_transpose (by decide : 2 ≤ 2) h g uBar
      lam0 vHat

/-- Unnormalized `BE2` block-encoding realization of the bulk `P²` body-force sum. -/
theorem p2BodyEnergy_bulk_eq_blockEncoding_unnormalized {Nel : ℕ}
    (X : Fin (Nel + 1) → ℝ) (B : ℝ → ℝ) (g : Fin 2) (uBar lam0 : ℝ)
    (vHat : RealReg (2 * Nel)) :
    let B_I_g := circulantBand3 (2 * Nel) (betaI 0 g) (betaI 1 g) (betaI 2 g)
    (∑ e ∈ Finset.univ.filter (fun e : Fin Nel ↦ 1 ≤ e.val), (meshStep X e / 2) *
      (∑ j : Fin 3, extendLeftDirichlet uBar (lam0 • vHat) (p2LocalNode Nel e j) * betaI j g) *
      B (elemGaussCoord X e g)) = lam0 * ⟪m8Vec X B g, B_I_g.toEuclideanLin vHat⟫_ℝ := by
  dsimp only
  let B_I_g := circulantBand3 (2 * Nel) (betaI 0 g) (betaI 1 g) (betaI 2 g)
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine sum_bulk_elem_eq_sum_odd _ _ (fun e he1 ↦ ?_) (fun i hi ↦ ?_)
  · have hlin : (B_I_g.toEuclideanLin (lam0 • vHat)).ofLp ⟨2 * e.val - 1, by omega⟩ =
        lam0 * (B_I_g.toEuclideanLin vHat).ofLp ⟨2 * e.val - 1, by omega⟩ := by
      rw [map_smul]; rfl
    have hband := circulantBand3_betaI_toEuclideanLin_odd_apply he1 e.isLt g uBar (lam0 • vHat)
    rw [Fin.eta] at hband
    rw [← hband, hlin, RCLike.inner_apply, conj_trivial, m8Vec_odd_apply X B g e he1]; ring
  · simp only [RCLike.inner_apply, conj_trivial, m8Vec_apply, dite_eq_right hi]; ring

/-- Normalized `BE2` QNPU block-encoding realization of the bulk `P²` body-force sum. -/
theorem p2BodyEnergy_bulk_eq_blockEncoding {Nel : ℕ}
    (X : Fin (Nel + 1) → ℝ) (B : ℝ → ℝ) (g : Fin 2) (uBar lam0 : ℝ)
    (vHat : RealReg (2 * Nel)) :
    let B_I_g := circulantBand3 (2 * Nel) (betaI 0 g) (betaI 1 g) (betaI 2 g)
    (∑ e ∈ Finset.univ.filter (fun e : Fin Nel ↦ 1 ≤ e.val), (meshStep X e / 2) *
      (∑ j : Fin 3, extendLeftDirichlet uBar (lam0 • vHat) (p2LocalNode Nel e j) * betaI j g) *
      B (elemGaussCoord X e g)) =
      lam0 * ‖m8Vec X B g‖ * ⟪normalizeReg (m8Vec X B g), B_I_g.toEuclideanLin vHat⟫_ℝ := by
  dsimp only
  conv_rhs => rw [mul_assoc, ← real_inner_smul_left, norm_smul_normalizeReg]
  exact p2BodyEnergy_bulk_eq_blockEncoding_unnormalized X B g uBar lam0 vHat

/-- QNPU inner-product realization of the right-endpoint boundary traction for `P²` (`1 ≤ Nel`). -/
theorem p2BoundaryTraction_eq_qnpu {Nel : ℕ} (hNel : 1 ≤ Nel) (pBar uBar lam0 : ℝ)
    (vHat : RealReg (2 * Nel)) :
    pBar * (extendLeftDirichlet uBar (lam0 • vHat)) (Fin.last (2 * Nel)) =
      pBar * lam0 * ⟪vHat, ketBasis (2 * Nel) ⟨2 * Nel - 1, by omega⟩⟫_ℝ := by
  have hlast : (Fin.last (2 * Nel) : Fin (2 * Nel + 1)) =
      (⟨2 * Nel - 1, by omega⟩ : Fin (2 * Nel)).succ := Fin.ext (by simp; omega)
  rw [hlast, extendLeftDirichlet_succ, ketBasis_def, real_inner_comm,
    EuclideanSpace.inner_single_left]
  simp [mul_assoc]

/-- Complete assembled `BE2` block-encoding cost decomposition of `p2TaylorEnergy 3` (`2 ≤ Nel`). -/
theorem p2TaylorEnergy_three_eq_blockEncoding {Nel : ℕ} (hNel : 2 ≤ Nel) (μ pBar uBar : ℝ)
    (X : Fin (Nel + 1) → ℝ) (B : ℝ → ℝ)
    (lam0 : ℝ) (vHat : RealReg (2 * Nel)) :
    let h := meshStep X
    let u1 := lam0 * ⟪vHat, ketBasis (2 * Nel) ⟨0, by omega⟩⟫_ℝ
    let u2 := lam0 * ⟪vHat, ketBasis (2 * Nel) ⟨1, by omega⟩⟫_ℝ
    let B_I := fun g : Fin 2 ↦ circulantBand3 (2 * Nel) (betaI 0 g) (betaI 1 g) (betaI 2 g)
    let B_II := fun g : Fin 2 ↦ circulantBand3 (2 * Nel) (betaII 0 g) (betaII 1 g) (betaII 2 g)
    p2TaylorEnergy 3 μ pBar X B (extendLeftDirichlet uBar (lam0 • vHat)) =
      -(∑ g : Fin 2, (h ⟨0, by omega⟩ / 2) *
          (uBar * betaI 0 g + u1 * betaI 1 g + u2 * betaI 2 g) *
          B (elemGaussCoord X ⟨0, by omega⟩ g)) -
        (∑ g : Fin 2, lam0 * ‖m8Vec X B g‖ *
          ⟪normalizeReg (m8Vec X B g), (B_I g).toEuclideanLin vHat⟫_ℝ) +
        μ * ((∑ g : Fin 2, (2 / h ⟨0, by omega⟩) *
            (uBar * betaII 0 g + u1 * betaII 1 g + u2 * betaII 2 g) ^ 2) +
          ∑ g : Fin 2, lam0 ^ 2 * ‖m7Vec 2 h‖ *
            ⟪(B_II g).toEuclideanLin vHat,
              diagOp (normalizeReg (m7Vec 2 h)) ((B_II g).toEuclideanLin vHat)⟫_ℝ) -
        (μ / 3) * ((∑ g : Fin 2, (2 / h ⟨0, by omega⟩) ^ 2 *
            (uBar * betaII 0 g + u1 * betaII 1 g + u2 * betaII 2 g) ^ 3) +
          ∑ g : Fin 2, lam0 ^ 3 * ‖m7Vec 3 h‖ *
            ⟪(B_II g).toEuclideanLin vHat,
              powDiagOp ((B_II g).toEuclideanLin vHat) 1
                (diagOp (normalizeReg (m7Vec 3 h)) ((B_II g).toEuclideanLin vHat))⟫_ℝ) -
        pBar * lam0 * ⟪vHat, ketBasis (2 * Nel) ⟨2 * Nel - 1, by omega⟩⟫_ℝ := by
  dsimp only; have : NeZero Nel := ⟨by omega⟩
  have he0 : ∀ c : Fin 3 → ℝ, (∑ j : Fin 3, extendLeftDirichlet uBar (lam0 • vHat)
      (p2LocalNode Nel ⟨0, by omega⟩ j) * c j) = uBar * c 0 +
      (lam0 * ⟪vHat, ketBasis (2 * Nel) ⟨0, by omega⟩⟫_ℝ) * c 1 +
      (lam0 * ⟪vHat, ketBasis (2 * Nel) ⟨1, by omega⟩⟫_ℝ) * c 2 := fun c ↦ by
    rw [Fin.sum_univ_three]
    have hn0 : p2LocalNode Nel ⟨0, by omega⟩ 0 = 0 := Fin.ext (by simp [p2LocalNode_val])
    have hn1 : p2LocalNode Nel ⟨0, by omega⟩ 1 = (0 : Fin (2 * Nel)).succ :=
      Fin.ext (by simp [p2LocalNode_val, Nat.mod_eq_of_lt (by omega : 1 < 2 * Nel + 1)])
    have hn2 : p2LocalNode Nel ⟨0, by omega⟩ 2 = (⟨1, by omega⟩ : Fin (2 * Nel)).succ :=
      Fin.ext (by simp [p2LocalNode_val])
    have hk0 : ketBasis (2 * Nel) 0 = ketBasis (2 * Nel) ⟨0, by omega⟩ := rfl
    rw [hn0, hn1, hn2, extendLeftDirichlet_zero_eq, extendLeftDirichlet_succ_zero_eq_inner,
      extendLeftDirichlet_succ_one_eq_inner (by omega), hk0]
  rw [p2TaylorEnergy_three_split_elem0 (by omega),
    Finset.sum_comm (s := Finset.univ.filter (fun e : Fin Nel ↦ 1 ≤ e.val)),
    Finset.sum_comm (s := Finset.univ.filter (fun e : Fin Nel ↦ 1 ≤ e.val)),
    Finset.sum_comm (s := Finset.univ.filter (fun e : Fin Nel ↦ 1 ≤ e.val)),
    p2BoundaryTraction_eq_qnpu (by omega)]
  simp_rw [he0, p2BodyEnergy_bulk_eq_blockEncoding X B _ uBar lam0 vHat,
    p2QuadEnergy_bulk_eq_blockEncoding (meshStep X) _ uBar lam0 vHat,
    p2HigherEnergy_bulk_eq_blockEncoding (by decide : 2 ≤ 3) (meshStep X) _ uBar lam0 vHat]

private lemma p1BulkElem_factor {N k : ℕ} (hk : 1 ≤ k) {h : Fin N → ℝ} (hh : ∀ e : Fin N, 0 < h e)
    (uBar lam0 : ℝ) (vHat : RealReg N) (e : Fin N) (he1 : 1 ≤ e.val) :
    let B1_II := circulantBand2 N (alphaII 0) (alphaII 1)
    let w := B1_II.toEuclideanLin vHat
    h e * (p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e) ^ k =
      lam0 ^ k * ⟪w.ofLp ⟨e.val - 1, by omega⟩,
        (powDiagOp w (k - 1) (p1MaskInvLenVec k h)).ofLp ⟨e.val - 1, by omega⟩⟫_ℝ := by
  dsimp only
  let B1_II := circulantBand2 N (alphaII 0) (alphaII 1); let w := B1_II.toEuclideanLin vHat
  have hlin : (B1_II.toEuclideanLin (lam0 • vHat)).ofLp ⟨e.val - 1, by omega⟩ =
      lam0 * w.ofLp ⟨e.val - 1, by omega⟩ := by rw [map_smul]; rfl
  have hband := circulantBand2_alphaII_toEuclideanLin_apply he1 e.isLt uBar (lam0 • vHat)
  rw [Fin.eta, hlin] at hband
  have hderiv : p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e =
      (2 / h e) * (lam0 * w.ofLp ⟨e.val - 1, by omega⟩) := by
    rw [p1ElemDeriv_apply, hband]; ring
  have heidx : (⟨(e.val - 1) + 1, by omega⟩ : Fin N) = e := Fin.ext (by dsimp; omega)
  have hm : (p1MaskInvLenVec k h).ofLp ⟨e.val - 1, by omega⟩ = 2 * (2 / h e) ^ (k - 1) := by
    rw [p1MaskInvLenVec_apply, dite_eq_left (by dsimp; omega), heidx]
  rw [RCLike.inner_apply, conj_trivial, powDiagOp_apply, hm, hderiv]
  have hk_split : k = 1 + (k - 1) := by omega
  have hpow2 : h e * (2 / h e) ^ k = 2 * (2 / h e) ^ (k - 1) := by
    conv_lhs => rw [hk_split, pow_add, pow_one]; field_simp [(hh e).ne']
  have hpoww : w.ofLp ⟨e.val - 1, by omega⟩ ^ k =
      w.ofLp ⟨e.val - 1, by omega⟩ * w.ofLp ⟨e.val - 1, by omega⟩ ^ (k - 1) := by
    conv_lhs => rw [hk_split, pow_add, pow_one]
  rw [mul_pow, mul_pow, ← mul_assoc, hpow2, hpoww]; ring

/-- Unnormalized `BE1` block-encoding realization of the bulk degree-`k` (`1 ≤ k`) `P¹`
strain-energy sum. -/
theorem p1HigherEnergy_bulk_eq_blockEncoding_unnormalized {N k : ℕ} (hk : 1 ≤ k)
    {h : Fin N → ℝ} (hh : ∀ e : Fin N, 0 < h e) (uBar lam0 : ℝ) (vHat : RealReg N) :
    (∑ e ∈ Finset.univ.filter (fun e : Fin N ↦ 1 ≤ e.val),
      h e * (p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e) ^ k) =
      lam0 ^ k * ⟪(circulantBand2 N (alphaII 0) (alphaII 1)).toEuclideanLin vHat,
        powDiagOp ((circulantBand2 N (alphaII 0) (alphaII 1)).toEuclideanLin vHat) (k - 1)
          (p1MaskInvLenVec k h)⟫_ℝ := by
  have hm := p1BulkElem_factor (N := N) hk hh uBar lam0 vHat
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine sum_bulk_elem_eq_sum_pred _ _ hm fun i hi ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, powDiagOp_apply,
    p1MaskInvLenVec_apply, dite_eq_right hi]; ring

/-- Transpose-form unnormalized `BE1` block-encoding realization of the bulk degree-`k` `P¹` sum. -/
theorem p1HigherEnergy_bulk_eq_blockEncoding_transpose {N k : ℕ} (hk : 1 ≤ k)
    {h : Fin N → ℝ} (hh : ∀ e : Fin N, 0 < h e) (uBar lam0 : ℝ) (vHat : RealReg N) :
    (∑ e ∈ Finset.univ.filter (fun e : Fin N ↦ 1 ≤ e.val),
      h e * (p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e) ^ k) =
      lam0 ^ k * ⟪vHat, (circulantBand2 N (alphaII 0) (alphaII 1))ᵀ.toEuclideanLin
        (powDiagOp ((circulantBand2 N (alphaII 0) (alphaII 1)).toEuclideanLin vHat) (k - 1)
          (p1MaskInvLenVec k h))⟫_ℝ := by
  rw [p1HigherEnergy_bulk_eq_blockEncoding_unnormalized hk hh, inner_toEuclideanLin_left_real]

/-- Normalized `BE1` QNPU block-encoding realization of the bulk degree-`k` (`1 ≤ k`) `P¹`
strain-energy sum. -/
theorem p1HigherEnergy_bulk_eq_blockEncoding {N k : ℕ} (hk : 1 ≤ k)
    {h : Fin N → ℝ} (hh : ∀ e : Fin N, 0 < h e) (uBar lam0 : ℝ) (vHat : RealReg N) :
    (∑ e ∈ Finset.univ.filter (fun e : Fin N ↦ 1 ≤ e.val),
      h e * (p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e) ^ k) =
      lam0 ^ k * ‖p1MaskInvLenVec k h‖ *
        ⟪(circulantBand2 N (alphaII 0) (alphaII 1)).toEuclideanLin vHat,
          powDiagOp ((circulantBand2 N (alphaII 0) (alphaII 1)).toEuclideanLin vHat) (k - 1)
            (normalizeReg (p1MaskInvLenVec k h))⟫_ℝ := by
  have hsmul : powDiagOp ((circulantBand2 N (alphaII 0) (alphaII 1)).toEuclideanLin vHat)
      (k - 1) (p1MaskInvLenVec k h) = ‖p1MaskInvLenVec k h‖ •
      powDiagOp ((circulantBand2 N (alphaII 0) (alphaII 1)).toEuclideanLin vHat) (k - 1)
        (normalizeReg (p1MaskInvLenVec k h)) := by
    rw [← map_smul, norm_smul_normalizeReg]
  rw [p1HigherEnergy_bulk_eq_blockEncoding_unnormalized hk hh, hsmul,
    inner_smul_right]; ring

/-- Transpose-form normalized `BE1` QNPU block-encoding realization of the bulk degree-`k` `P¹`
sum. -/
theorem p1HigherEnergy_bulk_eq_blockEncoding_normalized_transpose {N k : ℕ}
    (hk : 1 ≤ k) {h : Fin N → ℝ} (hh : ∀ e : Fin N, 0 < h e) (uBar lam0 : ℝ)
    (vHat : RealReg N) :
    (∑ e ∈ Finset.univ.filter (fun e : Fin N ↦ 1 ≤ e.val),
      h e * (p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e) ^ k) =
      lam0 ^ k * ‖p1MaskInvLenVec k h‖ *
        ⟪vHat, (circulantBand2 N (alphaII 0) (alphaII 1))ᵀ.toEuclideanLin (powDiagOp
          ((circulantBand2 N (alphaII 0) (alphaII 1)).toEuclideanLin vHat) (k - 1)
          (normalizeReg (p1MaskInvLenVec k h)))⟫_ℝ := by
  rw [p1HigherEnergy_bulk_eq_blockEncoding hk hh, inner_toEuclideanLin_left_real]

/-- Unnormalized `BE1` block-encoding realization of the bulk quadratic `P¹` sum. -/
theorem p1QuadEnergy_bulk_eq_blockEncoding_unnormalized {N : ℕ} {h : Fin N → ℝ}
    (hh : ∀ e : Fin N, 0 < h e) (uBar lam0 : ℝ) (vHat : RealReg N) :
    let B1_II := circulantBand2 N (alphaII 0) (alphaII 1)
    (∑ e ∈ Finset.univ.filter (fun e : Fin N ↦ 1 ≤ e.val),
      h e * (p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e) ^ 2) =
      lam0 ^ 2 * ⟪B1_II.toEuclideanLin vHat,
        diagOp (p1MaskInvLenVec 2 h) (B1_II.toEuclideanLin vHat)⟫_ℝ := by
  simpa [powDiagOp_one_eq_diagOp] using
    p1HigherEnergy_bulk_eq_blockEncoding_unnormalized (by decide : 1 ≤ 2) hh uBar lam0 vHat

/-- Transpose-form unnormalized `BE1` block-encoding realization of the bulk quadratic `P¹` sum. -/
theorem p1QuadEnergy_bulk_eq_blockEncoding_transpose {N : ℕ} {h : Fin N → ℝ}
    (hh : ∀ e : Fin N, 0 < h e) (uBar lam0 : ℝ) (vHat : RealReg N) :
    let B1_II := circulantBand2 N (alphaII 0) (alphaII 1)
    (∑ e ∈ Finset.univ.filter (fun e : Fin N ↦ 1 ≤ e.val),
      h e * (p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e) ^ 2) =
      lam0 ^ 2 * ⟪vHat, B1_IIᵀ.toEuclideanLin
        (diagOp (p1MaskInvLenVec 2 h) (B1_II.toEuclideanLin vHat))⟫_ℝ := by
  simpa [powDiagOp_one_eq_diagOp] using
    p1HigherEnergy_bulk_eq_blockEncoding_transpose (by decide : 1 ≤ 2) hh uBar lam0 vHat

/-- Normalized `BE1` QNPU block-encoding realization of the bulk quadratic `P¹` sum. -/
theorem p1QuadEnergy_bulk_eq_blockEncoding {N : ℕ} {h : Fin N → ℝ}
    (hh : ∀ e : Fin N, 0 < h e) (uBar lam0 : ℝ) (vHat : RealReg N) :
    let B1_II := circulantBand2 N (alphaII 0) (alphaII 1)
    (∑ e ∈ Finset.univ.filter (fun e : Fin N ↦ 1 ≤ e.val),
      h e * (p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e) ^ 2) =
      lam0 ^ 2 * ‖p1MaskInvLenVec 2 h‖ * ⟪B1_II.toEuclideanLin vHat,
        diagOp (normalizeReg (p1MaskInvLenVec 2 h)) (B1_II.toEuclideanLin vHat)⟫_ℝ := by
  simpa [powDiagOp_one_eq_diagOp] using
    p1HigherEnergy_bulk_eq_blockEncoding (by decide : 1 ≤ 2) hh uBar lam0 vHat

/-- Transpose-form normalized `BE1` QNPU block-encoding realization of the bulk quadratic `P¹`
sum. -/
theorem p1QuadEnergy_bulk_eq_blockEncoding_normalized_transpose {N : ℕ}
    {h : Fin N → ℝ} (hh : ∀ e : Fin N, 0 < h e) (uBar lam0 : ℝ) (vHat : RealReg N) :
    let B1_II := circulantBand2 N (alphaII 0) (alphaII 1)
    (∑ e ∈ Finset.univ.filter (fun e : Fin N ↦ 1 ≤ e.val),
      h e * (p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e) ^ 2) =
      lam0 ^ 2 * ‖p1MaskInvLenVec 2 h‖ * ⟪vHat, B1_IIᵀ.toEuclideanLin
        (diagOp (normalizeReg (p1MaskInvLenVec 2 h)) (B1_II.toEuclideanLin vHat))⟫_ℝ := by
  simpa [powDiagOp_one_eq_diagOp] using
    p1HigherEnergy_bulk_eq_blockEncoding_normalized_transpose (by decide : 1 ≤ 2) hh uBar lam0
      vHat

/-- Unnormalized `BE1` block-encoding realization of the bulk `P¹` body-force sum at point `g`. -/
theorem p1BodyForceQuadrature_bulk_eq_blockEncoding_unnormalized {N : ℕ} (X : Fin (N + 1) → ℝ)
    (B : ℝ → ℝ) (g : Fin 2) (uBar lam0 : ℝ) (vHat : RealReg N) :
    let B1_I_g := circulantBand2 N (alphaI 0 g) (alphaI 1 g)
    let u := extendLeftDirichlet uBar (lam0 • vHat)
    (∑ e ∈ Finset.univ.filter (fun e : Fin N ↦ 1 ≤ e.val), (meshStep X e / 2) *
      B (elemGaussCoord X e g) * (u e.castSucc * alphaI 0 g + u e.succ * alphaI 1 g)) =
      lam0 * ⟪p1MaskBodyVec X B g, B1_I_g.toEuclideanLin vHat⟫_ℝ := by
  dsimp only; let B1_I_g := circulantBand2 N (alphaI 0 g) (alphaI 1 g)
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine sum_bulk_elem_eq_sum_pred _ _ (fun e he1 ↦ ?_) (fun i hi ↦ ?_)
  · have hlin : (B1_I_g.toEuclideanLin (lam0 • vHat)).ofLp ⟨e.val - 1, by omega⟩ =
        lam0 * (B1_I_g.toEuclideanLin vHat).ofLp ⟨e.val - 1, by omega⟩ := by
      rw [map_smul]; rfl
    have hband := circulantBand2_alphaI_toEuclideanLin_apply he1 e.isLt g uBar (lam0 • vHat)
    rw [Fin.eta] at hband
    have heidx : (⟨(e.val - 1) + 1, by omega⟩ : Fin N) = e := Fin.ext (by dsimp; omega)
    rw [RCLike.inner_apply, conj_trivial, p1MaskBodyVec_apply, dite_eq_left (by dsimp; omega),
      heidx, ← hband, hlin]; ring
  · simp only [RCLike.inner_apply, conj_trivial, p1MaskBodyVec_apply, dite_eq_right hi]; ring

/-- Normalized `BE1` QNPU block-encoding realization of the bulk `P¹` body-force sum at `g`. -/
theorem p1BodyForceQuadrature_bulk_eq_blockEncoding {N : ℕ} (X : Fin (N + 1) → ℝ)
    (B : ℝ → ℝ) (g : Fin 2) (uBar lam0 : ℝ) (vHat : RealReg N) :
    let B1_I_g := circulantBand2 N (alphaI 0 g) (alphaI 1 g)
    let u := extendLeftDirichlet uBar (lam0 • vHat)
    (∑ e ∈ Finset.univ.filter (fun e : Fin N ↦ 1 ≤ e.val), (meshStep X e / 2) *
      B (elemGaussCoord X e g) * (u e.castSucc * alphaI 0 g + u e.succ * alphaI 1 g)) =
      lam0 * ‖p1MaskBodyVec X B g‖ *
        ⟪normalizeReg (p1MaskBodyVec X B g), B1_I_g.toEuclideanLin vHat⟫_ℝ := by
  dsimp only
  conv_rhs => rw [mul_assoc, ← real_inner_smul_left, norm_smul_normalizeReg]
  exact p1BodyForceQuadrature_bulk_eq_blockEncoding_unnormalized X B g uBar lam0 vHat

/-- Complete assembled `BE1` block-encoding cost decomposition of `p1TaylorEnergy 3` (`2 ≤ N`). -/
theorem p1TaylorEnergy_three_eq_blockEncoding {N : ℕ} (hN : 2 ≤ N) (μ pBar uBar : ℝ)
    (X : Fin (N + 1) → ℝ) (hh : ∀ e : Fin N, 0 < meshStep X e) (B : ℝ → ℝ)
    (lam0 : ℝ) (vHat : RealReg N) :
    let h := meshStep X; let u1 := lam0 * ⟪vHat, ketBasis N ⟨0, by omega⟩⟫_ℝ
    let B1_I := fun g : Fin 2 ↦ circulantBand2 N (alphaI 0 g) (alphaI 1 g)
    let B1_II := circulantBand2 N (alphaII 0) (alphaII 1)
    p1TaylorEnergy 3 μ pBar X B (extendLeftDirichlet uBar (lam0 • vHat)) =
      -(∑ g : Fin 2, (h ⟨0, by omega⟩ / 2) * B (elemGaussCoord X ⟨0, by omega⟩ g) *
          (uBar * alphaI 0 g + u1 * alphaI 1 g)) -
        (∑ g : Fin 2, lam0 * ‖p1MaskBodyVec X B g‖ *
          ⟪normalizeReg (p1MaskBodyVec X B g), (B1_I g).toEuclideanLin vHat⟫_ℝ) +
        μ * ((u1 - uBar) ^ 2 / h ⟨0, by omega⟩ + lam0 ^ 2 * ‖p1MaskInvLenVec 2 h‖ *
          ⟪B1_II.toEuclideanLin vHat,
            diagOp (normalizeReg (p1MaskInvLenVec 2 h)) (B1_II.toEuclideanLin vHat)⟫_ℝ) -
        (μ / 3) * ((u1 - uBar) ^ 3 / h ⟨0, by omega⟩ ^ 2 + lam0 ^ 3 * ‖p1MaskInvLenVec 3 h‖ *
          ⟪B1_II.toEuclideanLin vHat, powDiagOp (B1_II.toEuclideanLin vHat) 2
            (normalizeReg (p1MaskInvLenVec 3 h))⟫_ℝ) -
        pBar * lam0 * ⟪vHat, ketBasis N ⟨N - 1, by omega⟩⟫_ℝ := by
  dsimp only; have : NeZero N := ⟨by omega⟩
  let u := extendLeftDirichlet uBar (lam0 • vHat)
  have hu0 : u (⟨0, by omega⟩ : Fin N).castSucc = uBar := by
    rw [show (⟨0, by omega⟩ : Fin N).castSucc = (0 : Fin (N + 1)) from Fin.ext rfl]
    exact extendLeftDirichlet_zero_eq uBar lam0 vHat
  have hu1 : u (⟨0, by omega⟩ : Fin N).succ = lam0 * ⟪vHat, ketBasis N ⟨0, by omega⟩⟫_ℝ :=
    extendLeftDirichlet_succ_zero_eq_inner uBar lam0 vHat
  have hne0 : meshStep X ⟨0, by omega⟩ ≠ 0 := (hh ⟨0, by omega⟩).ne'
  have hd0 : p1ElemDeriv (meshStep X) u ⟨0, by omega⟩ =
      (lam0 * ⟪vHat, ketBasis N ⟨0, by omega⟩⟫_ℝ - uBar) / meshStep X ⟨0, by omega⟩ := by
    rw [p1ElemDeriv_apply, hu1, hu0]
  have hlast : pBar * u (Fin.last N) = pBar * lam0 * ⟪vHat, ketBasis N ⟨N - 1, by omega⟩⟫_ℝ := by
    rw [show (Fin.last N : Fin (N + 1)) = (⟨N - 1, by omega⟩ : Fin N).succ from
      Fin.ext (by simp; omega)]
    dsimp only [u]; rw [extendLeftDirichlet_succ, ketBasis_def, real_inner_comm,
      EuclideanSpace.inner_single_left]
    simp [mul_assoc]
  have hbody : p1BodyEnergy X B u = -(∑ g : Fin 2, (meshStep X ⟨0, by omega⟩ / 2) *
      B (elemGaussCoord X ⟨0, by omega⟩ g) *
      (uBar * alphaI 0 g + (lam0 * ⟪vHat, ketBasis N ⟨0, by omega⟩⟫_ℝ) * alphaI 1 g)) -
      (∑ g : Fin 2, lam0 * ‖p1MaskBodyVec X B g‖ * ⟪normalizeReg (p1MaskBodyVec X B g),
        (circulantBand2 N (alphaI 0 g) (alphaI 1 g)).toEuclideanLin vHat⟫_ℝ) := by
    rw [p1BodyEnergy_apply, p1BodyForceQuadrature_apply, sum_fin_split_zero (by omega),
      Finset.sum_comm (s := Finset.univ.filter (fun e : Fin N ↦ 1 ≤ e.val))]
    simp_rw [hu0, hu1]
    dsimp only [u]
    simp_rw [p1BodyForceQuadrature_bulk_eq_blockEncoding X B _ uBar lam0 vHat]; ring
  have hquad : p1QuadEnergy μ (meshStep X) u = μ * ((lam0 * ⟪vHat, ketBasis N ⟨0, by omega⟩⟫_ℝ -
      uBar) ^ 2 / meshStep X ⟨0, by omega⟩ + lam0 ^ 2 * ‖p1MaskInvLenVec 2 (meshStep X)‖ *
      ⟪(circulantBand2 N (alphaII 0) (alphaII 1)).toEuclideanLin vHat,
        diagOp (normalizeReg (p1MaskInvLenVec 2 (meshStep X)))
          ((circulantBand2 N (alphaII 0) (alphaII 1)).toEuclideanLin vHat)⟫_ℝ) := by
    rw [p1QuadEnergy_apply, sum_fin_split_zero (by omega),
      p1QuadEnergy_bulk_eq_blockEncoding hh uBar lam0 vHat, hd0]
    congr 1; field_simp [hne0]
  have hneg : (-1 : ℝ) ^ 3 / ((3 : ℕ) : ℝ) = -(1 / 3) := by norm_num
  have hcub : p1HigherEnergy 3 μ (meshStep X) u = -(μ / 3) *
      ((lam0 * ⟪vHat, ketBasis N ⟨0, by omega⟩⟫_ℝ - uBar) ^ 3 / meshStep X ⟨0, by omega⟩ ^ 2 +
        lam0 ^ 3 * ‖p1MaskInvLenVec 3 (meshStep X)‖ *
          ⟪(circulantBand2 N (alphaII 0) (alphaII 1)).toEuclideanLin vHat,
            powDiagOp ((circulantBand2 N (alphaII 0) (alphaII 1)).toEuclideanLin vHat) 2
              (normalizeReg (p1MaskInvLenVec 3 (meshStep X)))⟫_ℝ) := by
    rw [p1HigherEnergy_apply, sum_fin_split_zero (by omega),
      p1HigherEnergy_bulk_eq_blockEncoding (by decide : 1 ≤ 3) hh uBar lam0 vHat, hd0, hneg]
    have hpow : meshStep X ⟨0, by omega⟩ *
        ((lam0 * ⟪vHat, ketBasis N ⟨0, by omega⟩⟫_ℝ - uBar) / meshStep X ⟨0, by omega⟩) ^ 3 =
        (lam0 * ⟪vHat, ketBasis N ⟨0, by omega⟩⟫_ℝ - uBar) ^ 3 /
          meshStep X ⟨0, by omega⟩ ^ 2 := by field_simp [hne0]
    rw [hpow]; ring
  rw [p1TaylorEnergy_apply, show Finset.Icc (3 : ℕ) 3 = {3} by decide, Finset.sum_singleton,
    hbody, hquad, hcub, hlast]; ring

/-! ### 3. Section 4.3.2 Counterexample -/

/-- Concrete `Nel = 2`, `h = ![1, 1]`, `g = 0`, `k = 3` counterexample on `vHat = ketBasis 4 2`
disproving `v2`'s `BE2` cubic bulk formula (`main.tex:1062–1068`), which adds `‖m7Vec 3 h‖ = 4`
while retaining unnormalized `diagOp (m7Vec 3 h)` instead of `diagOp (normalizeReg (m7Vec 3 h))`.
-/
theorem p2Bulk_block_encode_double_norm_counterexample :
    let h : Fin 2 → ℝ := ![1, 1]; let vHat : RealReg 4 := ketBasis 4 2
    let B_II := circulantBand3 4 (betaII 0 0) (betaII 1 0) (betaII 2 0)
    let ell := B_II.toEuclideanLin vHat
    (∀ e : Fin 2, 0 < h e) ∧ ‖vHat‖ = 1 ∧ ‖m7Vec 3 h‖ = 4 ∧
      (∑ e ∈ Finset.univ.filter (fun e : Fin 2 ↦ 1 ≤ e.val), (2 / h e) ^ (3 - 1) *
        (∑ j : Fin 3, extendLeftDirichlet 0 ((1 : ℝ) • vHat) (p2LocalNode 2 e j) *
          betaII j 0) ^ 3) ≠
      (1 : ℝ) ^ 3 * ‖m7Vec 3 h‖ *
        ⟪vHat, B_IIᵀ.toEuclideanLin (powDiagOp ell (3 - 2) (diagOp (m7Vec 3 h) ell))⟫_ℝ := by
  dsimp only; let h : Fin 2 → ℝ := ![1, 1]; let vHat : RealReg 4 := ketBasis 4 2
  let B_II := circulantBand3 4 (betaII 0 0) (betaII 1 0) (betaII 2 0)
  let ell := B_II.toEuclideanLin vHat
  have hm7norm : ‖m7Vec 3 h‖ = 4 := by
    have hm0 : (m7Vec 3 h).ofLp 0 = 0 := by simp [m7Vec_apply]
    have hm1 : (m7Vec 3 h).ofLp 1 = 4 := by
      have hm := m7Vec_odd_apply 3 h (1 : Fin 2) (by decide)
      have hidx : (⟨2 * (1 : Fin 2).val - 1, by omega⟩ : Fin 4) = (1 : Fin 4) := rfl
      rw [hidx] at hm
      rw [hm]
      norm_num [h]
    have hm2 : (m7Vec 3 h).ofLp 2 = 0 := by simp [m7Vec_apply]
    have hm3 : (m7Vec 3 h).ofLp 3 = 0 := by simp [m7Vec_apply]
    have hsq : ‖m7Vec 3 h‖ ^ 2 = 4 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
      norm_num
    nlinarith [norm_nonneg (m7Vec 3 h)]
  refine ⟨fun e ↦ by fin_cases e <;> norm_num [h], norm_ketBasis 4 2, hm7norm, ?_⟩
  have hfilt : Finset.univ.filter (fun e : Fin 2 ↦ 1 ≤ e.val) = ({1} : Finset (Fin 2)) := by
    decide
  have hlhs : (∑ e ∈ Finset.univ.filter (fun e : Fin 2 ↦ 1 ≤ e.val), (2 / h e) ^ (3 - 1) *
      (∑ j : Fin 3, extendLeftDirichlet 0 ((1 : ℝ) • vHat) (p2LocalNode 2 e j) *
        betaII j 0) ^ 3) = 4 * (betaII 1 0) ^ 3 := by
    rw [hfilt, Finset.sum_singleton, Fin.sum_univ_three,
      show p2LocalNode 2 1 0 = (1 : Fin 4).succ from Fin.ext (by simp),
      show p2LocalNode 2 1 1 = (2 : Fin 4).succ from Fin.ext (by simp),
      show p2LocalNode 2 1 2 = (3 : Fin 4).succ from Fin.ext (by simp),
      extendLeftDirichlet_succ, extendLeftDirichlet_succ, extendLeftDirichlet_succ]
    simp [h, vHat]; norm_num
  have htr1 : ⟪vHat, B_IIᵀ.toEuclideanLin
      (powDiagOp ell (3 - 2) (diagOp (m7Vec 3 h) ell))⟫_ℝ = 4 * (betaII 1 0) ^ 3 := by
    have htr := p2HigherEnergy_bulk_eq_blockEncoding_transpose (Nel := 2) (k := 3) (by decide)
      h 0 0 1 vHat
    change (∑ e ∈ Finset.univ.filter (fun e : Fin 2 ↦ 1 ≤ e.val), (2 / h e) ^ (3 - 1) *
        (∑ j : Fin 3, extendLeftDirichlet 0 ((1 : ℝ) • vHat) (p2LocalNode 2 e j) *
          betaII j 0) ^ 3) =
      (1 : ℝ) ^ 3 * ⟪vHat, B_IIᵀ.toEuclideanLin
        (powDiagOp ell (3 - 2) (diagOp (m7Vec 3 h) ell))⟫_ℝ at htr
    rw [hlhs, one_pow, one_mul] at htr
    exact htr.symm
  have hrhs : (1 : ℝ) ^ 3 * ‖m7Vec 3 h‖ * ⟪vHat, B_IIᵀ.toEuclideanLin
      (powDiagOp ell (3 - 2) (diagOp (m7Vec 3 h) ell))⟫_ℝ = 16 * (betaII 1 0) ^ 3 := by
    rw [hm7norm, htr1]
    ring
  rw [hlhs, hrhs]
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hb1 : betaII 1 0 = 2 / Real.sqrt 3 := by
    simp only [betaII_apply, refQuadShapeDeriv_apply, refGaussPoint_zero,
      FiniteElement.quadLagrangeShapeDeriv_one]; ring
  intro heq
  have h0 : (betaII 1 0) ^ 3 = 0 := by linarith
  rw [hb1] at h0
  exact pow_ne_zero 3 (div_ne_zero (by norm_num) hs3.ne') h0

/-! ### 4. Section 7 Uniform-Mesh Masking Superposition Reductions -/

private lemma normalizeReg_const_indicator {N M : ℕ} (hM : 1 ≤ M) (S : Finset (Fin N))
    (hcard : S.card = M) {c : ℝ} (hc : 0 < c) (v : RealReg N)
    (hv : ∀ i : Fin N, v.ofLp i = if i ∈ S then c else 0) :
    normalizeReg v = (1 / Real.sqrt (M : ℝ)) • ∑ i ∈ S, ketBasis N i := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsq : ‖v‖ ^ 2 = (Real.sqrt (M : ℝ) * c) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ i ∈ S), ‖v.ofLp i‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hv i, ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_filter.mp hi).2),
          norm_zero, sq, mul_zero]
    have hpos : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i ∈ S), ‖v.ofLp i‖ ^ 2 =
        (M : ℝ) * c ^ 2 := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      calc (∑ i ∈ S, ‖v.ofLp i‖ ^ 2)
          = ∑ _ ∈ S, c ^ 2 := Finset.sum_congr rfl fun i hi ↦ by
              rw [hv i, ite_eq_left_iff.mpr (fun h ↦ absurd hi h), Real.norm_eq_abs, sq_abs]
        _ = (S.card : ℝ) * c ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (M : ℝ) * c ^ 2 := by rw [hcard]
    rw [hzero, add_zero, hpos, mul_pow, Real.sq_sqrt hMpos.le]
  have hnorm : ‖v‖ = Real.sqrt (M : ℝ) * c := by
    have hrhs : 0 ≤ Real.sqrt (M : ℝ) * c := mul_nonneg (Real.sqrt_nonneg _) hc.le
    nlinarith [norm_nonneg v]
  ext j
  have hsum_ofLp : (∑ i ∈ S, ketBasis N i).ofLp j = if j ∈ S then (1 : ℝ) else 0 := by
    have ho : ∀ s : Finset (Fin N),
        (∑ i ∈ s, ketBasis N i).ofLp j = ∑ i ∈ s, (ketBasis N i).ofLp j := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, WithLp.ofLp_add, Pi.add_apply, ih]
    rw [ho S]
    by_cases hj : j ∈ S
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
        Finset.sum_eq_single j (fun i _ hij ↦ by simp [ketBasis_apply, hij.symm])
          (fun hns ↦ absurd hj hns),
        ketBasis_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [ketBasis_apply]
        split_ifs with hji
        · exact absurd (hji ▸ hi) hj
        · rfl
  rw [normalizeReg_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hv j, hnorm, hsum_ofLp]
  split_ifs
  · rw [mul_one, mul_inv_rev, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul, one_div]
  · simp

/-- On a uniform mesh (`∀ e, h e = h₀` with `0 < h₀`), `normalizeReg (m7Vec k h)` reduces to the
uniform superposition `(1 / √(Nel - 1)) • ∑ i ∈ S, |i⟩` over the odd-index interior support
`S = {i : Fin (2 * Nel) | i.val % 2 = 1 ∧ i.val < 2 * Nel - 1}` of cardinality `|S| = Nel - 1`
(`main.tex:1454`). -/
theorem normalizeReg_m7Vec_uniform {Nel : ℕ} (k : ℕ) (hNel : 2 ≤ Nel) {h : Fin Nel → ℝ}
    {h₀ : ℝ} (hh0 : 0 < h₀) (hh : ∀ e : Fin Nel, h e = h₀) :
    let S : Finset (Fin (2 * Nel)) :=
      Finset.univ.filter fun i : Fin (2 * Nel) ↦ i.val % 2 = 1 ∧ i.val < 2 * Nel - 1
    normalizeReg (m7Vec k h) =
        (1 / Real.sqrt (Nel - 1 : ℝ)) • ∑ i ∈ S, ketBasis (2 * Nel) i ∧
      S.card = Nel - 1 := by
  dsimp only
  let S : Finset (Fin (2 * Nel)) :=
    Finset.univ.filter fun i : Fin (2 * Nel) ↦ i.val % 2 = 1 ∧ i.val < 2 * Nel - 1
  have hcard : S.card = Nel - 1 := by
    rw [← Finset.card_range (Nel - 1)]
    refine (Finset.card_bij
      (fun j hj ↦ (⟨2 * j + 1, by rw [Finset.mem_range] at hj; omega⟩ : Fin (2 * Nel)))
      (fun j hj ↦ ?_) (fun j1 _ j2 _ heq ↦ ?_) (fun i hi ↦ ?_)).symm
    · rw [Finset.mem_range] at hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · have hv := congrArg Fin.val heq
      dsimp at hv
      omega
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨i.val / 2, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
  have hnorm := normalizeReg_const_indicator (M := Nel - 1) (by omega) S hcard
    (c := (2 / h₀) ^ (k - 1)) (pow_pos (div_pos (by norm_num) hh0) (k - 1)) (m7Vec k h) fun i ↦ by
      rw [m7Vec_apply]
      split_ifs with h1 h2 h3
      · rw [hh _]
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩) h2
      · exact absurd (Finset.mem_filter.mp h3).2 h1
      · rfl
  have hcast : ((Nel - 1 : ℕ) : ℝ) = (Nel - 1 : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  exact ⟨hcast ▸ hnorm, hcard⟩

/-- On a uniform mesh (`∀ e, h e = h₀` with `0 < h₀`), `normalizeReg (p1MaskInvLenVec k h)` reduces
to the uniform superposition `(1 / √(N - 1)) • ∑ i ∈ S, |i⟩` over the interior index set
`S = {i : Fin N | i.val < N - 1}` of cardinality `|S| = N - 1` (`main.tex:1454`). -/
theorem normalizeReg_p1MaskInvLenVec_uniform {N : ℕ} (k : ℕ) (hN : 2 ≤ N) {h : Fin N → ℝ}
    {h₀ : ℝ} (hh0 : 0 < h₀) (hh : ∀ e : Fin N, h e = h₀) :
    let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.val < N - 1
    normalizeReg (p1MaskInvLenVec k h) =
        (1 / Real.sqrt (N - 1 : ℝ)) • ∑ i ∈ S, ketBasis N i ∧
      S.card = N - 1 := by
  dsimp only
  let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.val < N - 1
  have hcard : S.card = N - 1 := by
    rw [← Finset.card_range (N - 1)]
    refine (Finset.card_bij
      (fun j hj ↦ (⟨j, by rw [Finset.mem_range] at hj; omega⟩ : Fin N))
      (fun j hj ↦ ?_) (fun j1 _ j2 _ heq ↦ ?_) (fun i hi ↦ ?_)).symm
    · rw [Finset.mem_range] at hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj
    · have hv := congrArg Fin.val heq
      dsimp at hv
      exact hv
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨i.val, Finset.mem_range.mpr hi, Fin.ext rfl⟩
  have hnorm := normalizeReg_const_indicator (M := N - 1) (by omega) S hcard
    (c := 2 * (2 / h₀) ^ (k - 1))
    (mul_pos (by norm_num) (pow_pos (div_pos (by norm_num) hh0) (k - 1))) (p1MaskInvLenVec k h)
    fun i ↦ by
      rw [p1MaskInvLenVec_apply]
      split_ifs with h1 h2 h3
      · rw [hh _]
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩) h2
      · exact absurd (Finset.mem_filter.mp h3).2 h1
      · rfl
  have hcast : ((N - 1 : ℕ) : ℝ) = (N - 1 : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  exact ⟨hcast ▸ hnorm, hcard⟩

end Papers.arxiv_2605_29181
