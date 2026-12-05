module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qinyu Xie, Bin Zhou,
"Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by Bounded Linear
Time-Varying Feedback", arXiv:2609.07281 (v1), https://arxiv.org/abs/2609.07281.
Original paper copyright (c) 2026 Qinyu Xie, Bin Zhou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.07281/README.md.
-/

public import Papers.arxiv_2609_07281.JordanBasis
public import Papers.arxiv_2609_07281.NestedPLE

import Mathlib.Topology.Instances.Matrix

/-!
# Complex Jordan-Coordinate Nested PLE Solutions

This module transfers the nested parametric Lyapunov equations (`nestedX`, `nestedY`, `nestedP`)
into the complex Hurwitz–imaginary Jordan coordinates constructed in
`Papers.«arxiv-2609.07281».JordanBasis`, supporting the small-gain analysis in Appendix B of
Xie–Zhou (`arXiv:2609.07281v1`):

1. **Complex matrix, block-diagonal, and Sylvester limit utilities**: algebraic and topological
   helpers for `Matrix.fromBlocks`, `Matrix.blockDiagonal'`, `Matrix.PosDef`, and complex
   Sylvester equations on `JordanTotalIdx`.
2. **Jordan-coordinate nested PLE solutions**: `jordanNestedX`, `jordanNestedY`, and
   `jordanNestedP` with Hermiticity, positive definiteness, inverse formulas, the first Jordan PLE,
   inverse Lyapunov equations for $X_J^{-1}$ and $Y_J^{-1}$, similarity reflection, and the
   coupled Riccati equation for $P_J$.

## Source correspondence

Anchored to compiled `tac0906article.tex` (`arXiv:2609.07281v1`):
- Appendix B, Lemma 5 setup (lines 1060–1130): `jordanNestedX`, `jordanNestedY`, `jordanNestedP`,
  `jordanNestedX_ple`, `inv_jordanNestedX_lyapunov`, `jordan_add_mul_jordanNestedX_eq`,
  `inv_jordanNestedY_lyapunov`, `jordanNestedP_riccati`.
-/

public section

open Filter Polynomial Set
open scoped ComplexOrder Matrix Topology

namespace Papers.arxiv_2609_07281

/-! ### 1. Matrix, Spectral, and Blockwise Sylvester Utilities -/
section Helpers

/-- Conjugate transpose of a real matrix lifted to `ℂ` equals the lifted transpose. -/
theorem map_ofReal_conjTranspose {α β : Type*} (M : Matrix α β ℝ) :
    (M.map (algebraMap ℝ ℂ))ᴴ = Mᵀ.map (algebraMap ℝ ℂ) := by ext i j; simp

/-- Entrywise real-to-complex coercion preserves matrix addition. -/
theorem map_ofReal_add {α β : Type*} (M N : Matrix α β ℝ) :
    (M + N).map (algebraMap ℝ ℂ) = M.map (algebraMap ℝ ℂ) + N.map (algebraMap ℝ ℂ) := by
  ext i j; simp

/-- Entrywise real-to-complex coercion preserves matrix subtraction. -/
theorem map_ofReal_sub {α β : Type*} (M N : Matrix α β ℝ) :
    (M - N).map (algebraMap ℝ ℂ) = M.map (algebraMap ℝ ℂ) - N.map (algebraMap ℝ ℂ) := by
  ext i j; simp

/-- Entrywise real-to-complex coercion preserves matrix negation. -/
theorem map_ofReal_neg {α β : Type*} (M : Matrix α β ℝ) :
    (-M).map (algebraMap ℝ ℂ) = -(M.map (algebraMap ℝ ℂ)) := by ext i j; simp

/-- Entrywise real-to-complex coercion preserves scalar multiplication. -/
theorem map_ofReal_smul {α β : Type*} (c : ℝ) (M : Matrix α β ℝ) :
    (c • M).map (algebraMap ℝ ℂ) = (c : ℂ) • M.map (algebraMap ℝ ℂ) := by ext i j; simp

/-- Entrywise real-to-complex coercion preserves the identity matrix. -/
theorem map_ofReal_one {α : Type*} [DecidableEq α] :
    (1 : Matrix α α ℝ).map (algebraMap ℝ ℂ) = (1 : Matrix α α ℂ) := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- Lifting a real positive-definite matrix to `ℂ` preserves positive definiteness. -/
theorem posDef_map_ofReal {α : Type*} [Finite α] {M : Matrix α α ℝ} (hM : M.PosDef) :
    (M.map (algebraMap ℝ ℂ)).PosDef := by
  let _ := Fintype.ofFinite α
  have hH : (M.map (algebraMap ℝ ℂ)).IsHermitian :=
    (map_ofReal_conjTranspose M).trans
      (congrArg (fun X ↦ X.map (algebraMap ℝ ℂ)) hM.isHermitian.eq)
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hH, fun v hv ↦ ?_⟩
  let u : α → ℝ := fun i ↦ (v i).re; let w : α → ℝ := fun i ↦ (v i).im
  have hre : (star v ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ v)).re =
      u ⬝ᵥ (M *ᵥ u) + w ⬝ᵥ (M *ᵥ w) := by
    have hmul : ∀ i, (M.map (algebraMap ℝ ℂ) *ᵥ v) i =
        ((M *ᵥ u) i : ℂ) + ((M *ᵥ w) i : ℂ) * Complex.I := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by apply Complex.ext <;> simp [u, w]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, hmul, Complex.star_def,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [u, w]
  have him : 0 = (star v ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ v)).im := by
    have hst : star (star v ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ v)) =
        star v ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ v) := by
      rw [← Matrix.star_dotProduct, Matrix.star_mulVec, hH.eq, Matrix.dotProduct_mulVec]
    have h := congrArg Complex.im hst
    simp only [Complex.star_def, Complex.conj_im] at h; linarith
  have hpos : 0 < u ⬝ᵥ (M *ᵥ u) + w ⬝ᵥ (M *ᵥ w) := by
    by_cases hu : u = 0
    · have hw : w ≠ 0 :=
        fun hw ↦ hv (funext fun i ↦ Complex.ext (congrFun hu i) (congrFun hw i))
      rw [hu, Matrix.mulVec_zero, dotProduct_zero, zero_add]
      exact hM.dotProduct_mulVec_pos hw
    · exact add_pos_of_pos_of_nonneg (hM.dotProduct_mulVec_pos hu)
        (hM.posSemidef.dotProduct_mulVec_nonneg w)
  exact Complex.pos_iff.mpr ⟨hre.symm ▸ hpos, him⟩

/-- Right-inverse identity `M * M⁻¹ = 1` for a complex positive-definite matrix. -/
theorem posDef_mul_inv {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α ℂ}
    (hM : M.PosDef) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

/-- Left-inverse identity `M⁻¹ * M = 1` for a complex positive-definite matrix. -/
theorem posDef_inv_mul {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α ℂ}
    (hM : M.PosDef) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

/-- Congruence `Tᴴ * M * T` preserves positive definiteness when `T` has a left inverse. -/
theorem posDef_conjTranspose_mul_mul {α β : Type*} [Fintype α] [Finite β] [DecidableEq β]
    {M : Matrix α α ℂ} {T : Matrix α β ℂ} {Tinv : Matrix β α ℂ}
    (hM : M.PosDef) (hinv : Tinv * T = 1) : (Tᴴ * M * T).PosDef := by
  let _ := Fintype.ofFinite β
  have hinj : Function.Injective T.mulVec := fun v₁ v₂ hv ↦ by
    simpa [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] using congrArg Tinv.mulVec hv
  simpa [Matrix.mul_assoc] using hM.conjTranspose_mul_mul_same hinj

/-- Scaling a complex positive-definite matrix by a positive real number preserves `PosDef`. -/
theorem posDef_real_smul_complex {α : Type*} {M : Matrix α α ℂ} {c : ℝ}
    (hM : M.PosDef) (hc : 0 < c) : ((c : ℂ) • M).PosDef := by
  rw [show (c : ℂ) • M = c • M by ext a b; simp [Complex.real_smul]]; exact hM.smul hc

/-- Simplifies a sum over a sigma index against a `Matrix.blockDiagonal'` row. -/
theorem sum_sigma_blockDiagonal'_mul {s : ℕ} {q : Fin s → ℕ} {p : ∀ i, Fin (q i) → ℕ}
    (D : ∀ i, Matrix (ImagBlockIdx q p i) (ImagBlockIdx q p i) ℂ)
    (f : (Σ i, ImagBlockIdx q p i) → ℂ) (i : Fin s) (a : ImagBlockIdx q p i) :
    ∑ x : Σ k, ImagBlockIdx q p k, Matrix.blockDiagonal' D ⟨i, a⟩ x * f x =
      ∑ c, D i a c * f ⟨i, c⟩ := by
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun c _ ↦ by simp
  · intro k _ hki
    exact Finset.sum_eq_zero fun c _ ↦ by simp [Matrix.blockDiagonal'_apply, Ne.symm hki]
  · exact fun hc ↦ (hc (Finset.mem_univ i)).elim

/-- Simplifies a sum over a sigma index against a `Matrix.blockDiagonal'` column. -/
theorem sum_sigma_mul_blockDiagonal' {s : ℕ} {q : Fin s → ℕ} {p : ∀ i, Fin (q i) → ℕ}
    (D : ∀ i, Matrix (ImagBlockIdx q p i) (ImagBlockIdx q p i) ℂ)
    (f : (Σ i, ImagBlockIdx q p i) → ℂ) (j : Fin s) (b : ImagBlockIdx q p j) :
    ∑ x : Σ k, ImagBlockIdx q p k, f x * Matrix.blockDiagonal' D x ⟨j, b⟩ =
      ∑ c, f ⟨j, c⟩ * D j c b := by
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single j]
  · exact Finset.sum_congr rfl fun c _ ↦ by simp
  · intro k _ hkj; exact Finset.sum_eq_zero fun c _ ↦ by simp [Matrix.blockDiagonal'_apply, hkj]
  · exact fun hc ↦ (hc (Finset.mem_univ j)).elim

/-- Block-diagonal matrix `fromBlocks A₀ 0 0 (blockDiagonal' A)` is `PosDef` if each block is. -/
theorem posDef_fromBlocks_blockDiagonal' {p₀ s : ℕ} {q : Fin s → ℕ}
    {p : ∀ i : Fin s, Fin (q i) → ℕ} {A₀ : Matrix (Fin p₀) (Fin p₀) ℂ}
    {A : ∀ i : Fin s, Matrix (ImagBlockIdx q p i) (ImagBlockIdx q p i) ℂ}
    (hA₀ : A₀.PosDef) (hA : ∀ i, (A i).PosDef) :
    (Matrix.fromBlocks A₀ 0 0 (Matrix.blockDiagonal' A)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨?_, fun v hv ↦ ?_⟩
  · simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.blockDiagonal'_conjTranspose, hA₀.isHermitian.eq]
    congr 1; exact congrArg Matrix.blockDiagonal' (funext fun i ↦ (hA i).isHermitian.eq)
  · let v₀ : Fin p₀ → ℂ := fun a ↦ v (Sum.inl a)
    let v_i : ∀ i : Fin s, ImagBlockIdx q p i → ℂ := fun i a ↦ v (Sum.inr ⟨i, a⟩)
    have hquad : star v ⬝ᵥ (Matrix.fromBlocks A₀ 0 0 (Matrix.blockDiagonal' A) *ᵥ v) =
        star v₀ ⬝ᵥ (A₀ *ᵥ v₀) + ∑ i : Fin s, star (v_i i) ⬝ᵥ (A i *ᵥ v_i i) := by
      simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, Matrix.mulVec,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        zero_add]
      congr 1; rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.univ_sigma_univ, sum_sigma_blockDiagonal'_mul A (fun x ↦ v (Sum.inr x)) i a]
    rw [hquad]
    have h0_nn := hA₀.posSemidef.dotProduct_mulVec_nonneg v₀
    have hi_nn : ∀ i, 0 ≤ star (v_i i) ⬝ᵥ (A i *ᵥ v_i i) :=
      fun i ↦ (hA i).posSemidef.dotProduct_mulVec_nonneg (v_i i)
    by_cases hv₀ : v₀ = 0
    · obtain ⟨i₀, hi₀⟩ : ∃ i : Fin s, v_i i ≠ 0 := by
        by_contra hall; push Not at hall; apply hv
        ext (a | ⟨i, a⟩); exacts [congrFun hv₀ a, congrFun (hall i) a]
      exact add_pos_of_nonneg_of_pos h0_nn (Finset.sum_pos' (fun i _ ↦ hi_nn i)
        ⟨i₀, Finset.mem_univ i₀, (hA i₀).dotProduct_mulVec_pos hi₀⟩)
    · exact add_pos_of_pos_of_nonneg (hA₀.dotProduct_mulVec_pos hv₀)
        (Finset.sum_nonneg fun i _ ↦ hi_nn i)

/-- Continuity of matrix multiplication along a filter. -/
theorem tendsto_matrix_mul {α β γ : Type*} [Fintype β] {l : Filter ℝ}
    {M : ℝ → Matrix α β ℂ} {N : ℝ → Matrix β γ ℂ} {M₀ : Matrix α β ℂ} {N₀ : Matrix β γ ℂ}
    (hM : Tendsto M l (𝓝 M₀)) (hN : Tendsto N l (𝓝 N₀)) :
    Tendsto (fun t ↦ M t * N t) l (𝓝 (M₀ * N₀)) :=
  ((continuous_fst.matrix_mul continuous_snd).tendsto _).comp (hM.prodMk_nhds hN)

/-- Continuity of conjugate transpose along a filter. -/
theorem tendsto_matrix_conjTranspose {α β : Type*} {l : Filter ℝ}
    {M : ℝ → Matrix α β ℂ} {M₀ : Matrix α β ℂ} (hM : Tendsto M l (𝓝 M₀)) :
    Tendsto (fun t ↦ (M t)ᴴ) l (𝓝 M₀ᴴ) := (continuous_id.matrix_conjTranspose.tendsto M₀).comp hM

/-- Continuity of submatrix extraction along a filter. -/
theorem tendsto_submatrix {α β γ δ : Type*} {l : Filter ℝ}
    {M : ℝ → Matrix α β ℂ} {L : Matrix α β ℂ} (hM : Tendsto M l (𝓝 L)) (f : γ → α) (g : δ → β) :
    Tendsto (fun t ↦ (M t).submatrix f g) l (𝓝 (L.submatrix f g)) :=
  tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM (f a))) (g b)

/-- Taking the conjugate transpose preserves open left-half-plane spectrum. -/
theorem re_lt_zero_of_mem_spectrum_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : ∀ z ∈ spectrum ℂ M, z.re < 0) {z : ℂ}
    (hz : z ∈ spectrum ℂ Mᴴ) : z.re < 0 := by
  have hmem : star z ∈ spectrum ℂ M := by
    simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz ⊢
    have heq : (algebraMap ℂ (Matrix α α ℂ) z - Mᴴ)ᴴ =
        algebraMap ℂ (Matrix α α ℂ) (star z) - M := by
      simp [Algebra.algebraMap_eq_smul_one]
    rwa [← star_eq_zero, ← Matrix.det_conjTranspose, heq] at hz
  simpa using hM (star z) hmem

/-- Every element of `spectrum ℂ (c • 1)` equals `c`. -/
theorem eq_of_mem_spectrum_smul_one {α : Type*} [Fintype α] [DecidableEq α]
    (c : ℂ) {z : ℂ} (hz : z ∈ spectrum ℂ (c • (1 : Matrix α α ℂ))) : z = c := by
  by_contra hne; rw [spectrum.mem_iff] at hz; apply hz
  rw [Algebra.algebraMap_eq_smul_one, ← sub_smul]
  simpa [Algebra.algebraMap_eq_smul_one] using
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map (algebraMap ℂ (Matrix α α ℂ))

/-- Convergence of Sylvester equations with disjoint limiting spectra gives convergence to `X₀`. -/
theorem tendsto_of_tendsto_complexSylvester_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {l : Filter ℝ}
    {M : ℝ → Matrix α α ℂ} {N : ℝ → Matrix β β ℂ} {X : ℝ → Matrix α β ℂ}
    {M₀ : Matrix α α ℂ} {N₀ : Matrix β β ℂ} {X₀ C₀ : Matrix α β ℂ}
    (hdisj : Disjoint (spectrum ℂ M₀) (spectrum ℂ (-N₀)))
    (hM : Tendsto M l (𝓝 M₀)) (hN : Tendsto N l (𝓝 N₀))
    (hC : Tendsto (fun γ ↦ M γ * X γ + X γ * N γ) l (𝓝 C₀))
    (hX₀ : M₀ * X₀ + X₀ * N₀ = C₀) : Tendsto X l (𝓝 X₀) := by
  have ht := tendsto_of_tendsto_complexSylvester hdisj hM hN hC
  have heq : (complexSylvesterCLEOfDisjointSpectrum hdisj).symm C₀ = X₀ := by
    apply (bijective_complexSylvesterCLM_of_disjoint_spectrum hdisj).1
    have h1 := (complexSylvesterCLEOfDisjointSpectrum hdisj).apply_symm_apply C₀
    rw [complexSylvesterCLEOfDisjointSpectrum_apply] at h1
    rw [complexSylvesterCLM_apply, complexSylvesterCLM_apply, h1, hX₀]
  rwa [heq] at ht

/-- Matrix inversion is continuous at any positive-definite limit matrix. -/
theorem tendsto_inv_of_posDef {α : Type*} [Fintype α] [DecidableEq α] {l : Filter ℝ}
    {M : ℝ → Matrix α α ℂ} {M₀ : Matrix α α ℂ} (hM : Tendsto M l (𝓝 M₀)) (hpd : M₀.PosDef) :
    Tendsto (fun γ ↦ (M γ)⁻¹) l (𝓝 M₀⁻¹) := by
  have hdet : M₀.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M₀).mp hpd.isUnit)
  exact ((continuousAt_matrix_inv M₀
    (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)).tendsto).comp hM

/-- Cauchy–Schwarz bound on off-diagonal entries of a complex positive-definite matrix. -/
theorem norm_sq_le_of_posDef {α : Type*} [Finite α]
    {P : Matrix α α ℂ} (hP : P.PosDef) (u v : α) : ‖P u v‖ ^ 2 ≤ (P u u).re * (P v v).re := by
  let _ := Fintype.ofFinite α
  have hdet := (Complex.nonneg_iff.mp (hP.posSemidef.submatrix ![u, v]).det_nonneg).1
  have hdiag (x : α) : P x x = ((P x x).re : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp hP.posSemidef.diag_nonneg).2.symm
  have hvu : P v u = star (P u v) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hP.isHermitian.eq v) u).symm
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    hvu, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow] at hdet
  rw [hdiag u, hdiag v, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re] at hdet
  linarith

/-- `(Sum.inl, Sum.inl)` block of `fromBlocks * M + M * fromBlocks`. -/
theorem submatrix_fromBlocks_mul_add_mul_fromBlocks_inl_inl {p₀ s : ℕ} {q : Fin s → ℕ}
    {p : ∀ i : Fin s, Fin (q i) → ℕ} (D₀ E₀ : Matrix (Fin p₀) (Fin p₀) ℂ)
    (D E : ∀ i : Fin s, Matrix (ImagBlockIdx q p i) (ImagBlockIdx q p i) ℂ)
    (M : Matrix (JordanTotalIdx p₀ q p) (JordanTotalIdx p₀ q p) ℂ) :
    (Matrix.fromBlocks D₀ 0 0 (Matrix.blockDiagonal' D) * M +
      M * Matrix.fromBlocks E₀ 0 0 (Matrix.blockDiagonal' E)).submatrix Sum.inl Sum.inl =
      D₀ * M.submatrix Sum.inl Sum.inl + M.submatrix Sum.inl Sum.inl * E₀ := by
  ext a b; simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- `(Sum.inl, Sum.inr j)` block of `fromBlocks * M + M * fromBlocks`. -/
theorem submatrix_fromBlocks_mul_add_mul_fromBlocks_inl_inr {p₀ s : ℕ} {q : Fin s → ℕ}
    {p : ∀ i : Fin s, Fin (q i) → ℕ} (D₀ E₀ : Matrix (Fin p₀) (Fin p₀) ℂ)
    (D E : ∀ i : Fin s, Matrix (ImagBlockIdx q p i) (ImagBlockIdx q p i) ℂ)
    (M : Matrix (JordanTotalIdx p₀ q p) (JordanTotalIdx p₀ q p) ℂ) (j : Fin s) :
    (Matrix.fromBlocks D₀ 0 0 (Matrix.blockDiagonal' D) * M +
      M * Matrix.fromBlocks E₀ 0 0 (Matrix.blockDiagonal' E)).submatrix Sum.inl
        (fun b ↦ Sum.inr ⟨j, b⟩) =
      D₀ * M.submatrix Sum.inl (fun b ↦ Sum.inr ⟨j, b⟩) +
        M.submatrix Sum.inl (fun b ↦ Sum.inr ⟨j, b⟩) * E j := by
  ext a b; simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.mul_apply,
    Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add]
  congr 1; exact sum_sigma_mul_blockDiagonal' E (fun x ↦ M (Sum.inl a) (Sum.inr x)) j b

/-- `(Sum.inr i, Sum.inr j)` block of `fromBlocks * M + M * fromBlocks`. -/
theorem submatrix_fromBlocks_mul_add_mul_fromBlocks_inr_inr {p₀ s : ℕ} {q : Fin s → ℕ}
    {p : ∀ i : Fin s, Fin (q i) → ℕ} (D₀ E₀ : Matrix (Fin p₀) (Fin p₀) ℂ)
    (D E : ∀ i : Fin s, Matrix (ImagBlockIdx q p i) (ImagBlockIdx q p i) ℂ)
    (M : Matrix (JordanTotalIdx p₀ q p) (JordanTotalIdx p₀ q p) ℂ) (i j : Fin s) :
    (Matrix.fromBlocks D₀ 0 0 (Matrix.blockDiagonal' D) * M +
      M * Matrix.fromBlocks E₀ 0 0 (Matrix.blockDiagonal' E)).submatrix (fun a ↦ Sum.inr ⟨i, a⟩)
        (fun b ↦ Sum.inr ⟨j, b⟩) =
      D i * M.submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨j, b⟩) +
        M.submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨j, b⟩) * E j := by
  ext a b; simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.mul_apply,
    Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero,
    zero_add]
  congr 1
  · exact sum_sigma_blockDiagonal'_mul D (fun x ↦ M (Sum.inr x) (Sum.inr ⟨j, b⟩)) i a
  · exact sum_sigma_mul_blockDiagonal' E (fun x ↦ M (Sum.inr ⟨i, a⟩) (Sum.inr x)) j b

/-- Convergence of a `JordanTotalIdx`-indexed matrix follows from convergence of all blocks. -/
theorem tendsto_jordanTotalIdx_of_blocks {p₀ s : ℕ} {q : Fin s → ℕ}
    {p : ∀ i : Fin s, Fin (q i) → ℕ} {l : Filter ℝ}
    {M : ℝ → Matrix (JordanTotalIdx p₀ q p) (JordanTotalIdx p₀ q p) ℂ}
    {L : Matrix (JordanTotalIdx p₀ q p) (JordanTotalIdx p₀ q p) ℂ}
    (h00 : Tendsto (fun γ ↦ (M γ).submatrix Sum.inl Sum.inl) l (𝓝 (L.submatrix Sum.inl Sum.inl)))
    (h0j : ∀ j, Tendsto (fun γ ↦ (M γ).submatrix Sum.inl (fun b ↦ Sum.inr ⟨j, b⟩)) l
      (𝓝 (L.submatrix Sum.inl (fun b ↦ Sum.inr ⟨j, b⟩))))
    (hi0 : ∀ i, Tendsto (fun γ ↦ (M γ).submatrix (fun a ↦ Sum.inr ⟨i, a⟩) Sum.inl) l
      (𝓝 (L.submatrix (fun a ↦ Sum.inr ⟨i, a⟩) Sum.inl)))
    (hij : ∀ i j, Tendsto (fun γ ↦ (M γ).submatrix (fun a ↦ Sum.inr ⟨i, a⟩)
      (fun b ↦ Sum.inr ⟨j, b⟩)) l (𝓝 (L.submatrix (fun a ↦ Sum.inr ⟨i, a⟩)
        (fun b ↦ Sum.inr ⟨j, b⟩)))) : Tendsto M l (𝓝 L) := by
  refine tendsto_pi_nhds.mpr fun u ↦ tendsto_pi_nhds.mpr fun v ↦ ?_
  rcases u with a | ⟨i, a⟩ <;> rcases v with b | ⟨j, b⟩
  · exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h00 a)) b
  · exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (h0j j) a)) b
  · exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hi0 i) a)) b
  · exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hij i j) a)) b

/-- By Hermiticity, `(inr i, inl)` block vanishes if `(inl, inr i)` vanishes. -/
theorem tendsto_submatrix_inr_inl_of_isHermitian {p₀ s : ℕ} {q : Fin s → ℕ}
    {p : ∀ i : Fin s, Fin (q i) → ℕ} {l : Filter ℝ}
    {M : ℝ → Matrix (JordanTotalIdx p₀ q p) (JordanTotalIdx p₀ q p) ℂ}
    (hHerm : ∀ᶠ γ in l, (M γ).IsHermitian) (i : Fin s)
    (h0i : Tendsto (fun γ ↦ (M γ).submatrix Sum.inl (fun b ↦ Sum.inr ⟨i, b⟩)) l (𝓝 0)) :
    Tendsto (fun γ ↦ (M γ).submatrix (fun a ↦ Sum.inr ⟨i, a⟩) Sum.inl) l (𝓝 0) := by
  have hev : (fun γ ↦ ((M γ).submatrix Sum.inl (fun b ↦ Sum.inr ⟨i, b⟩))ᴴ) =ᶠ[l]
      fun γ ↦ (M γ).submatrix (fun a ↦ Sum.inr ⟨i, a⟩) Sum.inl := by
    filter_upwards [hHerm] with γ hγ
    ext a b; simpa using congrFun (congrFun hγ.eq (Sum.inr ⟨i, a⟩)) (Sum.inl b)
  simpa only [Matrix.conjTranspose_zero] using (tendsto_matrix_conjTranspose h0i).congr' hev

/-- Inverse of a positive-definite block-diagonal matrix `fromBlocks A₀ 0 0 (blockDiagonal' A)`. -/
theorem inv_fromBlocks_blockDiagonal' {p₀ s : ℕ} {q : Fin s → ℕ}
    {p : ∀ i : Fin s, Fin (q i) → ℕ} {A₀ : Matrix (Fin p₀) (Fin p₀) ℂ}
    {A : ∀ i : Fin s, Matrix (ImagBlockIdx q p i) (ImagBlockIdx q p i) ℂ}
    (hA₀ : A₀.PosDef) (hA : ∀ i, (A i).PosDef) :
    (Matrix.fromBlocks A₀ 0 0 (Matrix.blockDiagonal' A))⁻¹ =
      Matrix.fromBlocks A₀⁻¹ 0 0 (Matrix.blockDiagonal' fun i ↦ (A i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have h1 : Matrix.blockDiagonal' A * Matrix.blockDiagonal' (fun i ↦ (A i)⁻¹) = 1 := by
    rw [← Matrix.blockDiagonal'_mul,
      show (fun i ↦ A i * (A i)⁻¹) = 1 from funext fun i ↦ posDef_mul_inv (hA i),
      Matrix.blockDiagonal'_one]
  rw [posDef_mul_inv hA₀, h1, Matrix.fromBlocks_one]

/-- Left congruence identity `(L F L⁻¹)ᴴ (L⁻¹ M L⁻¹) + (L⁻¹ M L⁻¹) (L F L⁻¹) = L⁻¹ (Fᴴ M + M F) L⁻¹`
when `L` is Hermitian and invertible. -/
theorem jordan_sylvester_conj_left {α : Type*} [Fintype α] [DecidableEq α]
    {L F M : Matrix α α ℂ} (hL_ct : Lᴴ = L) (hL_inv : L⁻¹ * L = 1) (hL_mul : L * L⁻¹ = 1) :
    (L * F * L⁻¹)ᴴ * (L⁻¹ * M * L⁻¹) + (L⁻¹ * M * L⁻¹) * (L * F * L⁻¹) =
      L⁻¹ * (Fᴴ * M + M * F) * L⁻¹ := by
  have h1 : (L * F * L⁻¹)ᴴ * (L⁻¹ * M * L⁻¹) = L⁻¹ * (Fᴴ * M) * L⁻¹ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hL_ct, Matrix.conjTranspose_nonsing_inv,
      hL_ct]
    calc _ = L⁻¹ * Fᴴ * (L * L⁻¹) * M * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hL_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h2 : (L⁻¹ * M * L⁻¹) * (L * F * L⁻¹) = L⁻¹ * (M * F) * L⁻¹ := by
    calc _ = L⁻¹ * M * (L⁻¹ * L) * F * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hL_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h1, h2, Matrix.mul_add, Matrix.add_mul]

/-- Off-diagonal Sylvester convergence to zero on `JordanTotalIdx` blocks. -/
theorem tendsto_sylvester_zero_of_fromBlocks_eq {p₀ s : ℕ} {q : Fin s → ℕ}
    {p : ∀ i : Fin s, Fin (q i) → ℕ} {l : Filter ℝ}
    {M : ℝ → Matrix (JordanTotalIdx p₀ q p) (JordanTotalIdx p₀ q p) ℂ}
    {D₀ E₀ : ℝ → Matrix (Fin p₀) (Fin p₀) ℂ} {D₀' E₀' : Matrix (Fin p₀) (Fin p₀) ℂ}
    {D E : ∀ i : Fin s, ℝ → Matrix (ImagBlockIdx q p i) (ImagBlockIdx q p i) ℂ}
    {D' E' : ∀ i : Fin s, Matrix (ImagBlockIdx q p i) (ImagBlockIdx q p i) ℂ}
    {Rhs : ℝ → Matrix (JordanTotalIdx p₀ q p) (JordanTotalIdx p₀ q p) ℂ}
    (heq : ∀ᶠ γ in l, Matrix.fromBlocks (D₀ γ) 0 0 (Matrix.blockDiagonal' fun i ↦ D i γ) * M γ +
        M γ * Matrix.fromBlocks (E₀ γ) 0 0 (Matrix.blockDiagonal' fun i ↦ E i γ) = Rhs γ)
    (hD₀ : Tendsto D₀ l (𝓝 D₀')) (hE₀ : Tendsto E₀ l (𝓝 E₀'))
    (hD : ∀ i, Tendsto (D i) l (𝓝 (D' i))) (hE : ∀ i, Tendsto (E i) l (𝓝 (E' i))) :
    (Disjoint (spectrum ℂ D₀') (spectrum ℂ (-E₀')) →
      Tendsto (fun γ ↦ (Rhs γ).submatrix Sum.inl Sum.inl) l (𝓝 0) →
      Tendsto (fun γ ↦ (M γ).submatrix Sum.inl Sum.inl) l (𝓝 0)) ∧
    (∀ j, Disjoint (spectrum ℂ D₀') (spectrum ℂ (-(E' j))) →
      Tendsto (fun γ ↦ (Rhs γ).submatrix Sum.inl (fun b ↦ Sum.inr ⟨j, b⟩)) l (𝓝 0) →
      Tendsto (fun γ ↦ (M γ).submatrix Sum.inl (fun b ↦ Sum.inr ⟨j, b⟩)) l (𝓝 0)) ∧
    (∀ i j, Disjoint (spectrum ℂ (D' i)) (spectrum ℂ (-(E' j))) →
      Tendsto (fun γ ↦ (Rhs γ).submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨j, b⟩))
        l (𝓝 0) →
      Tendsto (fun γ ↦ (M γ).submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨j, b⟩))
        l (𝓝 0)) := by
  refine ⟨fun hdisj hrhs ↦ ?_, fun j hdisj hrhs ↦ ?_, fun i j hdisj hrhs ↦ ?_⟩
  · refine tendsto_of_tendsto_complexSylvester_eq (C₀ := 0) hdisj hD₀ hE₀ (hrhs.congr' ?_)
      (by simp)
    filter_upwards [heq] with γ hγ
    have h := congrArg (fun X ↦ X.submatrix Sum.inl Sum.inl) hγ
    rw [submatrix_fromBlocks_mul_add_mul_fromBlocks_inl_inl] at h; exact h.symm
  · refine tendsto_of_tendsto_complexSylvester_eq (C₀ := 0) hdisj hD₀ (hE j) (hrhs.congr' ?_)
      (by simp)
    filter_upwards [heq] with γ hγ
    have h := congrArg (fun X ↦ X.submatrix Sum.inl (fun b ↦ Sum.inr ⟨j, b⟩)) hγ
    rw [submatrix_fromBlocks_mul_add_mul_fromBlocks_inl_inr] at h; exact h.symm
  · refine tendsto_of_tendsto_complexSylvester_eq (C₀ := 0) hdisj (hD i) (hE j) (hrhs.congr' ?_)
      (by simp)
    filter_upwards [heq] with γ hγ
    have h := congrArg
      (fun X ↦ X.submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨j, b⟩)) hγ
    rw [submatrix_fromBlocks_mul_add_mul_fromBlocks_inr_inr] at h; exact h.symm

end Helpers

/-! ### 2. Complex Jordan-Transformed Nested PLE Solutions -/
section JordanNestedSolutions

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  {A : Matrix n n ℝ} {B : Matrix n m ℝ}

/-- First nested PLE solution `nestedX A B γ` in complex Jordan coordinates:
$X_J(\gamma) = T^{\mathrm H} X(\gamma) T$. -/
noncomputable def jordanNestedX (R : ClosedLHPJordanReduction A B) (γ : ℝ) :
    Matrix (JordanTotalIdx R.p₀ R.q R.p) (JordanTotalIdx R.p₀ R.q R.p) ℂ :=
  R.Tfwdᴴ * (nestedX A B γ).map (algebraMap ℝ ℂ) * R.Tfwd

/-- Definitional expansion of `jordanNestedX`. -/
theorem jordanNestedX_def (R : ClosedLHPJordanReduction A B) (γ : ℝ) :
    jordanNestedX R γ = R.Tfwdᴴ * (nestedX A B γ).map (algebraMap ℝ ℂ) * R.Tfwd := by rfl

/-- Second nested PLE solution `nestedY A B γ` in complex Jordan coordinates:
$Y_J(\gamma) = T^{\mathrm H} Y(\gamma) T$. -/
noncomputable def jordanNestedY (R : ClosedLHPJordanReduction A B) (γ : ℝ) :
    Matrix (JordanTotalIdx R.p₀ R.q R.p) (JordanTotalIdx R.p₀ R.q R.p) ℂ :=
  R.Tfwdᴴ * (nestedY A B γ).map (algebraMap ℝ ℂ) * R.Tfwd

/-- Definitional expansion of `jordanNestedY`. -/
theorem jordanNestedY_def (R : ClosedLHPJordanReduction A B) (γ : ℝ) :
    jordanNestedY R γ = R.Tfwdᴴ * (nestedY A B γ).map (algebraMap ℝ ℂ) * R.Tfwd := by rfl

/-- Difference Riccati solution `nestedP A B γ` in complex Jordan coordinates:
$P_J(\gamma) = T^{\mathrm H} P(\gamma) T$. -/
noncomputable def jordanNestedP (R : ClosedLHPJordanReduction A B) (γ : ℝ) :
    Matrix (JordanTotalIdx R.p₀ R.q R.p) (JordanTotalIdx R.p₀ R.q R.p) ℂ :=
  R.Tfwdᴴ * (nestedP A B γ).map (algebraMap ℝ ℂ) * R.Tfwd

/-- Definitional expansion of `jordanNestedP`. -/
theorem jordanNestedP_def (R : ClosedLHPJordanReduction A B) (γ : ℝ) :
    jordanNestedP R γ = R.Tfwdᴴ * (nestedP A B γ).map (algebraMap ℝ ℂ) * R.Tfwd := by rfl

private lemma isHermitian_jordan_conj (R : ClosedLHPJordanReduction A B) {M : Matrix n n ℝ}
    (hM : M.IsSymm) : (R.Tfwdᴴ * M.map (algebraMap ℝ ℂ) * R.Tfwd).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, map_ofReal_conjTranspose, hM.eq, Matrix.mul_assoc]

/-- Hermiticity of `jordanNestedX R γ`. -/
theorem isHermitian_jordanNestedX (R : ClosedLHPJordanReduction A B) (γ : ℝ) :
    (jordanNestedX R γ).IsHermitian := isHermitian_jordan_conj R (isSymm_nestedX A B γ)

/-- Hermiticity of `jordanNestedY R γ`. -/
theorem isHermitian_jordanNestedY (R : ClosedLHPJordanReduction A B) (γ : ℝ) :
    (jordanNestedY R γ).IsHermitian := isHermitian_jordan_conj R (isSymm_nestedY A B γ)

/-- Hermiticity of `jordanNestedP R γ`. -/
theorem isHermitian_jordanNestedP (R : ClosedLHPJordanReduction A B) (γ : ℝ) :
    (jordanNestedP R γ).IsHermitian := isHermitian_jordan_conj R (isSymm_nestedP A B γ)

/-- Difference relation `jordanNestedP R γ = jordanNestedY R γ - jordanNestedX R γ`. -/
theorem jordanNestedP_eq_sub (R : ClosedLHPJordanReduction A B) (γ : ℝ) :
    jordanNestedP R γ = jordanNestedY R γ - jordanNestedX R γ := by
  rw [jordanNestedP_def, jordanNestedY_def, jordanNestedX_def, nestedP_def, map_ofReal_sub,
    Matrix.mul_sub, Matrix.sub_mul]

/-- Conjugate-transpose inverse identity `(T⁻¹)ᴴ * Tᴴ = 1`. -/
theorem jordan_Tinv_ct_mul_Tfwd_ct (R : ClosedLHPJordanReduction A B) :
    R.Tinvᴴ * R.Tfwdᴴ = 1 := by
  rw [← Matrix.conjTranspose_mul, R.Tfwd_mul_Tinv, Matrix.conjTranspose_one]

private lemma jordan_Tfwd_ct_mul_Tinv_ct (R : ClosedLHPJordanReduction A B) :
    R.Tfwdᴴ * R.Tinvᴴ = 1 := by
  rw [← Matrix.conjTranspose_mul, R.Tinv_mul_Tfwd, Matrix.conjTranspose_one]

private lemma jordan_conj_aux (R : ClosedLHPJordanReduction A B) :
    (closedLHPJordanMatrix R.J₀ R.lam R.q R.p)ᴴ =
      R.Tfwdᴴ * (Aᵀ).map (algebraMap ℝ ℂ) * R.Tinvᴴ := by
  rw [← R.conj_A, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, map_ofReal_conjTranspose,
    Matrix.mul_assoc]

private lemma jordan_BBH_eq (R : ClosedLHPJordanReduction A B) :
    (R.Tinv * B.map (algebraMap ℝ ℂ)) * (R.Tinv * B.map (algebraMap ℝ ℂ))ᴴ =
      R.Tinv * (B * Bᵀ).map (algebraMap ℝ ℂ) * R.Tinvᴴ := by
  rw [Matrix.conjTranspose_mul, map_ofReal_conjTranspose, Matrix.map_mul]
  simp only [Matrix.mul_assoc]

private lemma jordan_mul_pair_fwd {α β : Type*} (R : ClosedLHPJordanReduction A B)
    (L : Matrix α n ℂ) (M N : Matrix n n ℝ) (U : Matrix n β ℂ) :
    (L * M.map (algebraMap ℝ ℂ) * R.Tfwd) * (R.Tinv * N.map (algebraMap ℝ ℂ) * U) =
      L * (M * N).map (algebraMap ℝ ℂ) * U := by
  rw [Matrix.map_mul]
  calc _ = L * M.map (algebraMap ℝ ℂ) * (R.Tfwd * R.Tinv) * N.map (algebraMap ℝ ℂ) * U := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [R.Tfwd_mul_Tinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma jordan_mul_pair_ct {α β : Type*} (R : ClosedLHPJordanReduction A B)
    (L : Matrix α n ℂ) (M N : Matrix n n ℝ) (U : Matrix n β ℂ) :
    (L * M.map (algebraMap ℝ ℂ) * R.Tinvᴴ) * (R.Tfwdᴴ * N.map (algebraMap ℝ ℂ) * U) =
      L * (M * N).map (algebraMap ℝ ℂ) * U := by
  rw [Matrix.map_mul]
  calc _ = L * M.map (algebraMap ℝ ℂ) * (R.Tinvᴴ * R.Tfwdᴴ) * N.map (algebraMap ℝ ℂ) * U := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [jordan_Tinv_ct_mul_Tfwd_ct, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma inv_jordan_conj (R : ClosedLHPJordanReduction A B) {M M' : Matrix n n ℝ}
    (h : M * M' = 1) :
    (R.Tfwdᴴ * M.map (algebraMap ℝ ℂ) * R.Tfwd)⁻¹ =
      R.Tinv * M'.map (algebraMap ℝ ℂ) * R.Tinvᴴ :=
  Matrix.inv_eq_right_inv <| by
    rw [jordan_mul_pair_fwd, h, map_ofReal_one, Matrix.mul_one, jordan_Tfwd_ct_mul_Tinv_ct]

section NonemptyJordanNested
variable [Nonempty n]

/-- Positive definiteness of `jordanNestedX R γ` for `γ > 0`. -/
theorem posDef_jordanNestedX (R : ClosedLHPJordanReduction A B) (hAB : IsControllableClosedLHP A B)
    {γ : ℝ} (hγ : 0 < γ) : (jordanNestedX R γ).PosDef :=
  posDef_conjTranspose_mul_mul (posDef_map_ofReal (posDef_nestedX hAB hγ)) R.Tinv_mul_Tfwd

/-- Positive definiteness of `jordanNestedY R γ` for `γ > 0`. -/
theorem posDef_jordanNestedY (R : ClosedLHPJordanReduction A B) (hAB : IsControllableClosedLHP A B)
    {γ : ℝ} (hγ : 0 < γ) : (jordanNestedY R γ).PosDef :=
  posDef_conjTranspose_mul_mul (posDef_map_ofReal (posDef_nestedY hAB hγ)) R.Tinv_mul_Tfwd

/-- Positive definiteness of `jordanNestedP R γ` for `γ > 0`. -/
theorem posDef_jordanNestedP (R : ClosedLHPJordanReduction A B) (hAB : IsControllableClosedLHP A B)
    {γ : ℝ} (hγ : 0 < γ) : (jordanNestedP R γ).PosDef :=
  posDef_conjTranspose_mul_mul (posDef_map_ofReal (posDef_nestedP hAB hγ)) R.Tinv_mul_Tfwd

/-- Inverse formula for `jordanNestedX R γ` for `γ > 0`. -/
theorem inv_jordanNestedX (R : ClosedLHPJordanReduction A B) (hAB : IsControllableClosedLHP A B)
    {γ : ℝ} (hγ : 0 < γ) :
    (jordanNestedX R γ)⁻¹ = R.Tinv * (nestedXInv A B γ).map (algebraMap ℝ ℂ) * R.Tinvᴴ :=
  inv_jordan_conj R (nestedX_mul_nestedXInv hAB hγ)

/-- Inverse formula for `jordanNestedY R γ` for `γ > 0`. -/
theorem inv_jordanNestedY (R : ClosedLHPJordanReduction A B) (hAB : IsControllableClosedLHP A B)
    {γ : ℝ} (hγ : 0 < γ) :
    (jordanNestedY R γ)⁻¹ = R.Tinv * (nestedYInv A B γ).map (algebraMap ℝ ℂ) * R.Tinvᴴ :=
  inv_jordan_conj R (nestedY_mul_nestedYInv hAB hγ)

/-- First nested PLE in complex Jordan coordinates for `γ > 0`. -/
theorem jordanNestedX_ple (R : ClosedLHPJordanReduction A B) (hAB : IsControllableClosedLHP A B)
    {γ : ℝ} (hγ : 0 < γ) :
    let J := closedLHPJordanMatrix R.J₀ R.lam R.q R.p
    let B_J := R.Tinv * B.map (algebraMap ℝ ℂ)
    Jᴴ * jordanNestedX R γ + jordanNestedX R γ * J +
        jordanNestedX R γ * B_J * B_Jᴴ * jordanNestedX R γ =
      (γ : ℂ) • jordanNestedX R γ := by
  dsimp only
  have hC := congrArg (fun M ↦ R.Tfwdᴴ * M.map (algebraMap ℝ ℂ) * R.Tfwd)
    (isFirstNestedPLESolution_iff.mp (isFirstNestedPLESolution_nestedX hAB hγ)).2
  rw [jordan_conj_aux, ← R.conj_A, jordanNestedX_def,
    Matrix.mul_assoc (R.Tfwdᴴ * (nestedX A B γ).map (algebraMap ℝ ℂ) * R.Tfwd), jordan_BBH_eq,
    jordan_mul_pair_ct, jordan_mul_pair_fwd, jordan_mul_pair_fwd, jordan_mul_pair_ct]
  simp only [map_ofReal_add, map_ofReal_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul] at hC
  simpa only [Matrix.mul_assoc] using hC

/-- Inverse Lyapunov equation for `(jordanNestedX R γ)⁻¹` in complex Jordan coordinates. -/
theorem inv_jordanNestedX_lyapunov (R : ClosedLHPJordanReduction A B)
    (hAB : IsControllableClosedLHP A B) {γ : ℝ} (hγ : 0 < γ) :
    let J := closedLHPJordanMatrix R.J₀ R.lam R.q R.p
    let B_J := R.Tinv * B.map (algebraMap ℝ ℂ)
    (-J) * (jordanNestedX R γ)⁻¹ - (jordanNestedX R γ)⁻¹ * Jᴴ +
        (γ : ℂ) • (jordanNestedX R γ)⁻¹ = B_J * B_Jᴴ := by
  dsimp only
  have hrearr : -(A * nestedXInv A B γ) - nestedXInv A B γ * Aᵀ + γ • nestedXInv A B γ =
      B * Bᵀ := by
    have hreal := nestedXInv_lyapunov hAB hγ
    have hexp : nestedXInv A B γ * (A - (γ / 2) • (1 : Matrix n n ℝ))ᵀ +
        (A - (γ / 2) • (1 : Matrix n n ℝ)) * nestedXInv A B γ =
        A * nestedXInv A B γ + nestedXInv A B γ * Aᵀ - γ • nestedXInv A B γ := by
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        sub_add_sub_comm, ← add_smul, add_halves, add_comm (nestedXInv A B γ * Aᵀ)]
    rw [hexp] at hreal
    have hneg := congrArg Neg.neg hreal; simp only [neg_neg] at hneg; rw [← hneg]; abel
  have hC := congrArg (fun M ↦ R.Tinv * M.map (algebraMap ℝ ℂ) * R.Tinvᴴ) hrearr
  rw [inv_jordanNestedX R hAB hγ, jordan_conj_aux, ← R.conj_A, jordan_BBH_eq, Matrix.neg_mul,
    jordan_mul_pair_fwd, jordan_mul_pair_ct]
  simpa only [map_ofReal_add, map_ofReal_sub, map_ofReal_neg, map_ofReal_smul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_smul, Matrix.smul_mul] using hC

/-- Similarity reflection identity in complex Jordan coordinates for `γ > 0`. -/
theorem jordan_add_mul_jordanNestedX_eq (R : ClosedLHPJordanReduction A B)
    (hAB : IsControllableClosedLHP A B) {γ : ℝ} (hγ : 0 < γ) :
    let J := closedLHPJordanMatrix R.J₀ R.lam R.q R.p
    let B_J := R.Tinv * B.map (algebraMap ℝ ℂ)
    J + B_J * B_Jᴴ * jordanNestedX R γ =
      (γ : ℂ) • 1 - (jordanNestedX R γ)⁻¹ * Jᴴ * jordanNestedX R γ := by
  dsimp only
  have hreal := add_mul_nestedX_eq hAB hγ; rw [inv_nestedX_eq_nestedXInv hAB hγ] at hreal
  have hC := congrArg (fun M ↦ R.Tinv * M.map (algebraMap ℝ ℂ) * R.Tfwd) hreal
  rw [inv_jordanNestedX R hAB hγ, jordan_conj_aux, ← R.conj_A, jordanNestedX_def, jordan_BBH_eq,
    jordan_mul_pair_ct, jordan_mul_pair_ct, jordan_mul_pair_ct]
  simp only [map_ofReal_add, map_ofReal_sub, map_ofReal_smul, map_ofReal_one, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, R.Tinv_mul_Tfwd] at hC
  simpa only [Matrix.mul_assoc] using hC

/-- Inverse Lyapunov equation for `(jordanNestedY R γ)⁻¹` in complex Jordan coordinates. -/
theorem inv_jordanNestedY_lyapunov (R : ClosedLHPJordanReduction A B)
    (hAB : IsControllableClosedLHP A B) {γ : ℝ} (hγ : 0 < γ) :
    let J := closedLHPJordanMatrix R.J₀ R.lam R.q R.p
    let B_J := R.Tinv * B.map (algebraMap ℝ ℂ)
    (J + B_J * B_Jᴴ * jordanNestedX R γ + ((γ / 2 : ℝ) : ℂ) • 1) * (jordanNestedY R γ)⁻¹ +
      (jordanNestedY R γ)⁻¹ *
        (J + B_J * B_Jᴴ * jordanNestedX R γ + ((γ / 2 : ℝ) : ℂ) • 1)ᴴ =
      B_J * B_Jᴴ := by
  dsimp only
  set F : Matrix n n ℝ := A + B * Bᵀ * nestedX A B γ + (γ / 2) • (1 : Matrix n n ℝ)
  have hC := congrArg (fun M ↦ R.Tinv * M.map (algebraMap ℝ ℂ) * R.Tinvᴴ)
    (by rw [add_comm]; exact nestedYInv_lyapunov hAB hγ :
      F * nestedYInv A B γ + nestedYInv A B γ * Fᵀ = B * Bᵀ)
  have hF_J : closedLHPJordanMatrix R.J₀ R.lam R.q R.p +
      (R.Tinv * B.map (algebraMap ℝ ℂ)) * (R.Tinv * B.map (algebraMap ℝ ℂ))ᴴ * jordanNestedX R γ +
      ((γ / 2 : ℝ) : ℂ) • 1 = R.Tinv * F.map (algebraMap ℝ ℂ) * R.Tfwd := by
    rw [← R.conj_A, jordan_BBH_eq, jordanNestedX_def, jordan_mul_pair_ct]
    simp only [F, map_ofReal_add, map_ofReal_smul, map_ofReal_one, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, R.Tinv_mul_Tfwd]
  have hF_J_ct : (R.Tinv * F.map (algebraMap ℝ ℂ) * R.Tfwd)ᴴ =
      R.Tfwdᴴ * (Fᵀ).map (algebraMap ℝ ℂ) * R.Tinvᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, map_ofReal_conjTranspose,
      Matrix.mul_assoc]
  rw [hF_J, hF_J_ct, inv_jordanNestedY R hAB hγ, jordan_BBH_eq, jordan_mul_pair_fwd,
    jordan_mul_pair_ct]
  simpa only [map_ofReal_add, Matrix.mul_add, Matrix.add_mul] using hC

/-- Coupled algebraic Riccati equation for `jordanNestedP R γ` in complex Jordan coordinates. -/
theorem jordanNestedP_riccati (R : ClosedLHPJordanReduction A B)
    (hAB : IsControllableClosedLHP A B) {γ : ℝ} (hγ : 0 < γ) :
    let J := closedLHPJordanMatrix R.J₀ R.lam R.q R.p
    let B_J := R.Tinv * B.map (algebraMap ℝ ℂ)
    Jᴴ * jordanNestedP R γ + jordanNestedP R γ * J -
        jordanNestedP R γ * B_J * B_Jᴴ * jordanNestedP R γ =
      -((γ : ℂ) • (jordanNestedX R γ + jordanNestedY R γ)) := by
  dsimp only
  have hC := congrArg (fun M ↦ R.Tfwdᴴ * M.map (algebraMap ℝ ℂ) * R.Tfwd)
    (nestedP_riccati hAB hγ)
  rw [jordan_conj_aux, ← R.conj_A, jordanNestedP_def, jordanNestedX_def, jordanNestedY_def,
    Matrix.mul_assoc (R.Tfwdᴴ * (nestedP A B γ).map (algebraMap ℝ ℂ) * R.Tfwd), jordan_BBH_eq,
    jordan_mul_pair_ct, jordan_mul_pair_fwd, jordan_mul_pair_fwd, jordan_mul_pair_ct]
  simp only [map_ofReal_add, map_ofReal_sub, map_ofReal_neg, map_ofReal_smul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_smul, Matrix.smul_mul] at hC
  simpa only [Matrix.mul_assoc] using hC

end NonemptyJordanNested
end JordanNestedSolutions
end Papers.arxiv_2609_07281
