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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import Papers.arxiv_2605_14157.SpectralHelpers

/-!
# Left/Right Preconditioning Equivalence and Beik–Benzi Rayleigh Parameter $\gamma^*$

Formalization of Section 5.0 and the Beik–Benzi Rayleigh-quotient setup for Theorem 7 (Section
5.1.1) of Susanne Bradley and Chen Greif (`arXiv:2605.14157v2`), verified under standard Lean
axioms:

1. **Left/right preconditioning equivalence** (Section 5.0, line 1520):
   `eigenpair_leftPrecond_iff_rightPrecond` (via `Matrix.leftPrecond_mulVec_eq_iff` and
   `Matrix.rightPrecond_mulVec_mul_eq_iff`) and
   `charpoly_and_spectrum_leftPrecond_eq_rightPrecond` (via
   `Matrix.charpoly_leftPrecond_eq_rightPrecond` and `Matrix.spectrum_leftPrecond_eq_rightPrecond`).
2. **Beik–Benzi preconditioner $\mathcal{P}_{D,1}^a$ and restricted parameter $\gamma^*$**
   (Section 5.1.1, repaired): Rayleigh quotient `arrowDiagPrecond₁Rayleigh`, restricted infimum
   `arrowDiagPrecond₁GammaStar` over $\mathrm{range}(A_1^{-1} B_1^T) + \mathrm{range}(A_1^{-1}
   B_2^T)$, positive definiteness `posDef_arrowDiagPrecond₁`, $A_1$-projector / Rayleigh subspace
   lemmas (`posSemidef_arrowP`, `arrowP_dotProduct_le`, `arrowP_fix_of_dotProduct_ge`,
   `disjoint_range_arrowP`, `arrowDiagPrecond₁Rayleigh_eq_proj`,
   `arrowDiagPrecond₁Rayleigh_bddBelow`), and strict bounds $0 < \gamma^* < 2$
   (`arrowDiagPrecond₁GammaStar_pos`, `arrowDiagPrecond₁GammaStar_lt_two`).

## Main declarations

- `eigenpair_leftPrecond_iff_rightPrecond`, `charpoly_and_spectrum_leftPrecond_eq_rightPrecond`.
- `arrowDiagPrecond₁Rayleigh` (`arrowDiagPrecond₁Rayleigh_def`),
  `arrowDiagPrecond₁GammaStar` (`arrowDiagPrecond₁GammaStar_def`), `posDef_arrowDiagPrecond₁`,
  `posSemidef_arrowP`, `arrowP_dotProduct_le`, `arrowP_fix_of_dotProduct_ge`,
  `disjoint_range_arrowP`, `arrowDiagPrecond₁Rayleigh_eq_proj`,
  `arrowDiagPrecond₁Rayleigh_bddBelow`, `arrowDiagPrecond₁GammaStar_pos`,
  `arrowDiagPrecond₁GammaStar_lt_two`.

## References

- `bg_arxiv_R.tex` (`arXiv:2605.14157v2`): Section 5.0 (line 1520)
  and Section 5.1.1 (Theorem 7 `\label{thm:beik_benzi_prec_bounds}`, lines 1548–1560).
- Repaired erratum: `arrowDiagPrecond₁GammaStar` restricts the Rayleigh-quotient infimum to
  nonzero vectors in
  `LinearMap.range (A₁⁻¹ * B₁ᵀ).mulVecLin ⊔ LinearMap.range (A₁⁻¹ * B₂ᵀ).mulVecLin` (the
  $A_1$-orthogonal complement of $\ker B_1 \cap \ker B_2$), and `arrowDiagPrecond₁GammaStar_lt_two`
  requires `LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥`. See
  `Papers/arxiv-2605.14157/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2605_14157

open Matrix
open scoped InnerProductSpace MatrixOrder

/-! ### 1. Section 5.0: Left and Right Preconditioning Equivalence -/

section LeftRightPrecond

/-- **Left/right preconditioning eigenpair equivalence** (Section 5.0, line 1520): for an
invertible preconditioner $P$, $(P^{-1} M, v)$ is an eigenpair with eigenvalue $\mu$ if and only
if $(M P^{-1}, P v)$ is an eigenpair with eigenvalue $\mu$. -/
theorem eigenpair_leftPrecond_iff_rightPrecond {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {P M : Matrix n n R} (hP : IsUnit P) (μ : R) (v : n → R) :
    ((P⁻¹ * M) *ᵥ v = μ • v ∧ v ≠ 0) ↔
      ((M * P⁻¹) *ᵥ (P *ᵥ v) = μ • (P *ᵥ v) ∧ P *ᵥ v ≠ 0) := by
  have hinv : P⁻¹ *ᵥ (μ • (P *ᵥ v)) = μ • v := by
    rw [mulVec_smul, mulVec_mulVec, nonsing_inv_mul P (P.isUnit_iff_isUnit_det.mp hP), one_mulVec]
  have heq : (P⁻¹ * M) *ᵥ v = μ • v ↔ (M * P⁻¹) *ᵥ (P *ᵥ v) = μ • (P *ᵥ v) := by
    conv_lhs => rw [← hinv]
    rw [Matrix.leftPrecond_mulVec_eq_iff hP (μ • (P *ᵥ v)) v,
      Matrix.rightPrecond_mulVec_mul_eq_iff hP (μ • (P *ᵥ v)) v]
  have hne : v ≠ 0 ↔ P *ᵥ v ≠ 0 :=
    not_congr ⟨fun h0 ↦ by rw [h0, mulVec_zero],
      fun h0 ↦ mulVec_injective_of_isUnit hP (h0.trans (mulVec_zero P).symm)⟩
  exact and_congr heq hne

/-- **Characteristic polynomial and spectral invariance** (Section 5.0, line 1520): for an
invertible preconditioner $P$, $P^{-1} M$ and $M P^{-1}$ have the same characteristic polynomial
and spectrum. -/
theorem charpoly_and_spectrum_leftPrecond_eq_rightPrecond {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {P M : Matrix n n R} (hP : IsUnit P) :
    (P⁻¹ * M).charpoly = (M * P⁻¹).charpoly ∧ spectrum R (P⁻¹ * M) = spectrum R (M * P⁻¹) :=
  ⟨Matrix.charpoly_leftPrecond_eq_rightPrecond M P, Matrix.spectrum_leftPrecond_eq_rightPrecond hP⟩

end LeftRightPrecond

/-! ### 2. Section 5.1.1: Beik–Benzi Preconditioner $\mathcal{P}_{D,1}^a$ and $\gamma^*$ -/

section ArrowDiagRayleighDefs

/-- Rayleigh quotient for the parameter $\gamma^*$ in Beik–Benzi Theorem 4.1 / Theorem 7:
$(x^T (B_1^T (B_1 A_1^{-1} B_1^T)^{-1} B_1 + B_2^T (B_2 A_1^{-1} B_2^T)^{-1} B_2) x) /
(x^T A_1 x)$. -/
noncomputable def arrowDiagPrecond₁Rayleigh {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype n₃] [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    (A₁ : Matrix n₁ n₁ ℝ) (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) (x : n₁ → ℝ) : ℝ :=
  (x ⬝ᵥ ((B₁ᵀ * (B₁ * A₁⁻¹ * B₁ᵀ)⁻¹ * B₁ + B₂ᵀ * (B₂ * A₁⁻¹ * B₂ᵀ)⁻¹ * B₂) *ᵥ x)) /
    (x ⬝ᵥ (A₁ *ᵥ x))

theorem arrowDiagPrecond₁Rayleigh_def {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    (A₁ : Matrix n₁ n₁ ℝ) (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) (x : n₁ → ℝ) :
    arrowDiagPrecond₁Rayleigh A₁ B₁ B₂ x =
      (x ⬝ᵥ ((B₁ᵀ * (B₁ * A₁⁻¹ * B₁ᵀ)⁻¹ * B₁ + B₂ᵀ * (B₂ * A₁⁻¹ * B₂ᵀ)⁻¹ * B₂) *ᵥ x)) /
        (x ⬝ᵥ (A₁ *ᵥ x)) := by
  rfl

/-- Restricted minimum Rayleigh quotient $\gamma^*$ over nonzero vectors in
$\mathrm{range}(A_1^{-1} B_1^T) + \mathrm{range}(A_1^{-1} B_2^T)$ (the $A_1$-orthogonal complement
of $\ker B_1 \cap \ker B_2$). -/
noncomputable def arrowDiagPrecond₁GammaStar {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype n₃] [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    (A₁ : Matrix n₁ n₁ ℝ) (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) : ℝ :=
  sInf { γ : ℝ | ∃ x : n₁ → ℝ, x ≠ 0 ∧
    x ∈ LinearMap.range (A₁⁻¹ * B₁ᵀ).mulVecLin ⊔ LinearMap.range (A₁⁻¹ * B₂ᵀ).mulVecLin ∧
    γ = arrowDiagPrecond₁Rayleigh A₁ B₁ B₂ x }

theorem arrowDiagPrecond₁GammaStar_def {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    (A₁ : Matrix n₁ n₁ ℝ) (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    arrowDiagPrecond₁GammaStar A₁ B₁ B₂ =
      sInf { γ : ℝ | ∃ x : n₁ → ℝ, x ≠ 0 ∧
        x ∈ LinearMap.range (A₁⁻¹ * B₁ᵀ).mulVecLin ⊔ LinearMap.range (A₁⁻¹ * B₂ᵀ).mulVecLin ∧
        γ = arrowDiagPrecond₁Rayleigh A₁ B₁ B₂ x } := by
  rfl

/-- Positive definiteness of the Beik–Benzi decoupled preconditioner $\mathcal{P}_{D,1}^a$. -/
theorem posDef_arrowDiagPrecond₁ {n₁ n₂ n₃ : Type*} [Fintype n₁] [Finite n₂] [Finite n₃]
    [DecidableEq n₁] {A₁ : Matrix n₁ n₁ ℝ} {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}
    (hA₁ : A₁.PosDef) (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank) :
    (arrowDiagPrecond₁ A₁ B₁ B₂).PosDef := by
  rw [arrowDiagPrecond₁_def]
  exact posDef_blockDiag₃ hA₁ (hB₁.posDef_mul_inv_mul_transpose hA₁)
    (hB₂.posDef_mul_inv_mul_transpose hA₁)

end ArrowDiagRayleighDefs

/-! ### 3. $A_1$-Projector and Rayleigh Subspace Lemmas -/

section ProjectorSubspaceLemmas

private lemma cfcSqrt_mul_arrowP_mul_cfcSqrt {n₁ m : Type*} [Fintype n₁] [Fintype m]
    [DecidableEq n₁] [DecidableEq m] {A₁ : Matrix n₁ n₁ ℝ} (hA₁ : A₁.PosDef)
    (B : Matrix m n₁ ℝ) :
    CFC.sqrt A₁ * arrowP A₁ B * CFC.sqrt A₁ = Bᵀ * (B * A₁⁻¹ * Bᵀ)⁻¹ * B := by
  rw [arrowP_def, ← hA₁.invSqrt_def]
  calc CFC.sqrt A₁ * (hA₁.invSqrt * Bᵀ * (B * A₁⁻¹ * Bᵀ)⁻¹ * B * hA₁.invSqrt) * CFC.sqrt A₁
      = (CFC.sqrt A₁ * hA₁.invSqrt) * (Bᵀ * (B * A₁⁻¹ * Bᵀ)⁻¹ * B) *
          (hA₁.invSqrt * CFC.sqrt A₁) := by simp only [Matrix.mul_assoc]
    _ = Bᵀ * (B * A₁⁻¹ * Bᵀ)⁻¹ * B := by
        rw [hA₁.sqrt_mul_invSqrt, hA₁.invSqrt_mul_sqrt, Matrix.one_mul, Matrix.mul_one]

private lemma cfcSqrt_mul_inv_mul_transpose {n₁ m : Type*} [Fintype n₁]
    [DecidableEq n₁] {A₁ : Matrix n₁ n₁ ℝ} (hA₁ : A₁.PosDef) (B : Matrix m n₁ ℝ) :
    CFC.sqrt A₁ * (A₁⁻¹ * Bᵀ) = hA₁.invSqrt * Bᵀ := by
  rw [← hA₁.invSqrt_mul_invSqrt, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hA₁.sqrt_mul_invSqrt, Matrix.one_mul]

private lemma range_arrowP_eq {n₁ m : Type*} [Fintype n₁] [Fintype m] [DecidableEq n₁]
    [DecidableEq m] {A₁ : Matrix n₁ n₁ ℝ} (hA₁ : A₁.PosDef) {B : Matrix m n₁ ℝ}
    (hB : B.HasFullRowRank) :
    LinearMap.range (arrowP A₁ B).mulVecLin = LinearMap.range (hA₁.invSqrt * Bᵀ).mulVecLin := by
  let _ : Invertible (B * A₁⁻¹ * Bᵀ) := (hB.posDef_mul_inv_mul_transpose hA₁).isUnit.invertible
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    refine ⟨(B * A₁⁻¹ * Bᵀ)⁻¹ *ᵥ (B *ᵥ (hA₁.invSqrt *ᵥ u)), ?_⟩
    change (hA₁.invSqrt * Bᵀ) *ᵥ _ = arrowP A₁ B *ᵥ u
    rw [arrowP_def, ← hA₁.invSqrt_def]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  · rintro _ ⟨y, rfl⟩
    refine ⟨(hA₁.invSqrt * Bᵀ) *ᵥ y, ?_⟩
    change arrowP A₁ B *ᵥ ((hA₁.invSqrt * Bᵀ) *ᵥ y) = (hA₁.invSqrt * Bᵀ) *ᵥ y
    rw [arrowP_def, ← hA₁.invSqrt_def, mulVec_mulVec]
    calc (hA₁.invSqrt * Bᵀ * (B * A₁⁻¹ * Bᵀ)⁻¹ * B * hA₁.invSqrt * (hA₁.invSqrt * Bᵀ)) *ᵥ y
        = (hA₁.invSqrt * Bᵀ * ((B * A₁⁻¹ * Bᵀ)⁻¹ *
            (B * (hA₁.invSqrt * hA₁.invSqrt) * Bᵀ))) *ᵥ y := by simp only [Matrix.mul_assoc]
      _ = (hA₁.invSqrt * Bᵀ) *ᵥ y := by
          rw [hA₁.invSqrt_mul_invSqrt, inv_mul_of_invertible, Matrix.mul_one]

/-- Positive semidefiniteness of the orthogonal projector `arrowP A₁ B`. -/
theorem posSemidef_arrowP {n₁ m : Type*} [Fintype n₁] [Fintype m] [DecidableEq n₁]
    [DecidableEq m] {A₁ : Matrix n₁ n₁ ℝ} (hA₁ : A₁.PosDef) {B : Matrix m n₁ ℝ}
    (hB : B.HasFullRowRank) : (arrowP A₁ B).PosSemidef := by
  have hidem : (arrowP A₁ B)ᴴ * arrowP A₁ B = arrowP A₁ B := by
    change (arrowP A₁ B)ᵀ * arrowP A₁ B = arrowP A₁ B
    rw [(isSymm_arrowP hA₁ B).eq, arrowP_mul_self hA₁ hB]
  exact hidem ▸ posSemidef_conjTranspose_mul_self (arrowP A₁ B)

/-- Upper contraction bound `u ⬝ᵥ (arrowP A₁ B *ᵥ u) ≤ u ⬝ᵥ u`. -/
theorem arrowP_dotProduct_le {n₁ m : Type*} [Fintype n₁] [Fintype m] [DecidableEq n₁]
    [DecidableEq m] {A₁ : Matrix n₁ n₁ ℝ} (hA₁ : A₁.PosDef) {B : Matrix m n₁ ℝ}
    (hB : B.HasFullRowRank) (u : n₁ → ℝ) : u ⬝ᵥ (arrowP A₁ B *ᵥ u) ≤ u ⬝ᵥ u := by
  have hle := (Matrix.le_iff.mp (arrowP_le_one hA₁ hB)).dotProduct_mulVec_nonneg u
  simp only [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] at hle
  linarith

/-- Any vector saturating the projector upper bound `u ⬝ᵥ u ≤ u ⬝ᵥ (arrowP A₁ B *ᵥ u)` is fixed
by `arrowP A₁ B`. -/
theorem arrowP_fix_of_dotProduct_ge {n₁ m : Type*} [Fintype n₁] [Fintype m] [DecidableEq n₁]
    [DecidableEq m] {A₁ : Matrix n₁ n₁ ℝ} (hA₁ : A₁.PosDef) {B : Matrix m n₁ ℝ}
    (hB : B.HasFullRowRank) {u : n₁ → ℝ} (hge : u ⬝ᵥ u ≤ u ⬝ᵥ (arrowP A₁ B *ᵥ u)) :
    arrowP A₁ B *ᵥ u = u := by
  have heq : u ⬝ᵥ ((1 - arrowP A₁ B) *ᵥ u) = 0 := by
    have hle := arrowP_dotProduct_le hA₁ hB u
    rw [sub_mulVec, one_mulVec, dotProduct_sub]; linarith
  have hsym : (1 - arrowP A₁ B).IsSymm := by
    change (1 - arrowP A₁ B)ᵀ = _
    rw [transpose_sub, transpose_one, (isSymm_arrowP hA₁ B).eq]
  have hidem : (1 - arrowP A₁ B) * (1 - arrowP A₁ B) = 1 - arrowP A₁ B := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      arrowP_mul_self hA₁ hB, sub_self, sub_zero]
  have hsq : ((1 - arrowP A₁ B) *ᵥ u) ⬝ᵥ ((1 - arrowP A₁ B) *ᵥ u) = 0 := by
    rw [← dotProduct_mulVec_symm hsym, mulVec_mulVec, hidem, heq]
  have h0 := dotProduct_self_eq_zero.mp hsq
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at h0
  exact h0.symm

private lemma arrowP_mulVec_eq_zero_of_dotProduct_eq_zero {n₁ m : Type*} [Fintype n₁]
    [Fintype m] [DecidableEq n₁] [DecidableEq m] {A₁ : Matrix n₁ n₁ ℝ} (hA₁ : A₁.PosDef)
    {B : Matrix m n₁ ℝ} (hB : B.HasFullRowRank) {w : n₁ → ℝ}
    (h0 : w ⬝ᵥ (arrowP A₁ B *ᵥ w) = 0) : arrowP A₁ B *ᵥ w = 0 :=
  dotProduct_self_eq_zero.mp <| by
    rw [← dotProduct_mulVec_symm (isSymm_arrowP hA₁ B), mulVec_mulVec,
      arrowP_mul_self hA₁ hB, h0]

private lemma range_add_arrowP_eq {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] {A₁ : Matrix n₁ n₁ ℝ} (hA₁ : A₁.PosDef)
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ} (hB₁ : B₁.HasFullRowRank)
    (hB₂ : B₂.HasFullRowRank) :
    LinearMap.range (arrowP A₁ B₁ + arrowP A₁ B₂).mulVecLin =
      LinearMap.range (arrowP A₁ B₁).mulVecLin ⊔ LinearMap.range (arrowP A₁ B₂).mulVecLin := by
  let P₁ := arrowP A₁ B₁
  let P₂ := arrowP A₁ B₂
  have hle : LinearMap.range (P₁ + P₂).mulVecLin ≤
      LinearMap.range P₁.mulVecLin ⊔ LinearMap.range P₂.mulVecLin := by
    rintro _ ⟨u, rfl⟩
    change (P₁ + P₂) *ᵥ u ∈ LinearMap.range P₁.mulVecLin ⊔ LinearMap.range P₂.mulVecLin
    rw [add_mulVec]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ u) (LinearMap.mem_range_self _ u)
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  have hdisj : Disjoint (LinearMap.range P₁.mulVecLin ⊔ LinearMap.range P₂.mulVecLin)
      (LinearMap.ker (P₁ + P₂).mulVecLin) := by
    rw [Submodule.disjoint_def]
    rintro w hw hker
    change (P₁ + P₂) *ᵥ w = 0 at hker
    have hdot : w ⬝ᵥ (P₁ *ᵥ w) + w ⬝ᵥ (P₂ *ᵥ w) = 0 := by
      rw [← dotProduct_add, ← add_mulVec, hker, dotProduct_zero]
    have h1 := (posSemidef_arrowP hA₁ hB₁).dotProduct_mulVec_nonneg w
    have h2 := (posSemidef_arrowP hA₁ hB₂).dotProduct_mulVec_nonneg w
    simp only [star_trivial] at h1 h2
    have h1_0 : w ⬝ᵥ (arrowP A₁ B₁ *ᵥ w) = 0 := by change w ⬝ᵥ (P₁ *ᵥ w) = 0 at *; linarith
    have h2_0 : w ⬝ᵥ (arrowP A₁ B₂ *ᵥ w) = 0 := by change w ⬝ᵥ (P₂ *ᵥ w) = 0 at *; linarith
    have hPw1 := arrowP_mulVec_eq_zero_of_dotProduct_eq_zero hA₁ hB₁ h1_0
    have hPw2 := arrowP_mulVec_eq_zero_of_dotProduct_eq_zero hA₁ hB₂ h2_0
    rcases Submodule.mem_sup.mp hw with ⟨_, ⟨u₁, rfl⟩, _, ⟨u₂, rfl⟩, rfl⟩
    change P₁ *ᵥ (P₁ *ᵥ u₁ + P₂ *ᵥ u₂) = 0 at hPw1
    change P₂ *ᵥ (P₁ *ᵥ u₁ + P₂ *ᵥ u₂) = 0 at hPw2
    refine dotProduct_self_eq_zero.mp ?_
    calc (P₁ *ᵥ u₁ + P₂ *ᵥ u₂) ⬝ᵥ (P₁ *ᵥ u₁ + P₂ *ᵥ u₂)
        = u₁ ⬝ᵥ (P₁ *ᵥ (P₁ *ᵥ u₁ + P₂ *ᵥ u₂)) + u₂ ⬝ᵥ (P₂ *ᵥ (P₁ *ᵥ u₁ + P₂ *ᵥ u₂)) := by
          rw [add_dotProduct, ← dotProduct_mulVec_symm (isSymm_arrowP hA₁ B₁),
            ← dotProduct_mulVec_symm (isSymm_arrowP hA₁ B₂)]
      _ = 0 := by rw [hPw1, hPw2, dotProduct_zero, dotProduct_zero, add_zero]
  have hsum := LinearMap.finrank_range_add_finrank_ker (P₁ + P₂).mulVecLin
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range P₁.mulVecLin ⊔ LinearMap.range P₂.mulVecLin)
    (LinearMap.ker (P₁ + P₂).mulVecLin)
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hsup
  have hle_tot := Submodule.finrank_le
    (LinearMap.range P₁.mulVecLin ⊔ LinearMap.range P₂.mulVecLin ⊔
      LinearMap.ker (P₁ + P₂).mulVecLin)
  dsimp only [P₁, P₂] at hsum hsup hle_tot
  omega

private lemma mem_range_inv_mul_sup_iff_cfcSqrt {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype n₃] [DecidableEq n₁] {A₁ : Matrix n₁ n₁ ℝ} (hA₁ : A₁.PosDef)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) (x : n₁ → ℝ) :
    x ∈ LinearMap.range (A₁⁻¹ * B₁ᵀ).mulVecLin ⊔ LinearMap.range (A₁⁻¹ * B₂ᵀ).mulVecLin ↔
      CFC.sqrt A₁ *ᵥ x ∈ LinearMap.range (hA₁.invSqrt * B₁ᵀ).mulVecLin ⊔
        LinearMap.range (hA₁.invSqrt * B₂ᵀ).mulVecLin := by
  constructor
  · intro hx
    rcases Submodule.mem_sup.mp hx with ⟨_, ⟨y₁, rfl⟩, _, ⟨y₂, rfl⟩, rfl⟩
    change CFC.sqrt A₁ *ᵥ ((A₁⁻¹ * B₁ᵀ) *ᵥ y₁ + (A₁⁻¹ * B₂ᵀ) *ᵥ y₂) ∈
      LinearMap.range (hA₁.invSqrt * B₁ᵀ).mulVecLin ⊔
        LinearMap.range (hA₁.invSqrt * B₂ᵀ).mulVecLin
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, cfcSqrt_mul_inv_mul_transpose hA₁ B₁,
      cfcSqrt_mul_inv_mul_transpose hA₁ B₂]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ y₁) (LinearMap.mem_range_self _ y₂)
  · intro hu
    rcases Submodule.mem_sup.mp hu with ⟨_, ⟨y₁, rfl⟩, _, ⟨y₂, rfl⟩, hEq⟩
    change (hA₁.invSqrt * B₁ᵀ) *ᵥ y₁ + (hA₁.invSqrt * B₂ᵀ) *ᵥ y₂ = CFC.sqrt A₁ *ᵥ x at hEq
    have hx : x = (A₁⁻¹ * B₁ᵀ) *ᵥ y₁ + (A₁⁻¹ * B₂ᵀ) *ᵥ y₂ := by
      calc x = (hA₁.invSqrt * CFC.sqrt A₁) *ᵥ x := by rw [hA₁.invSqrt_mul_sqrt, one_mulVec]
        _ = hA₁.invSqrt *ᵥ (CFC.sqrt A₁ *ᵥ x) := by rw [mulVec_mulVec]
        _ = hA₁.invSqrt *ᵥ ((hA₁.invSqrt * B₁ᵀ) *ᵥ y₁ + (hA₁.invSqrt * B₂ᵀ) *ᵥ y₂) := by
              rw [← hEq]
        _ = (A₁⁻¹ * B₁ᵀ) *ᵥ y₁ + (A₁⁻¹ * B₂ᵀ) *ᵥ y₂ := by
            rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
              hA₁.invSqrt_mul_invSqrt]
    rw [hx]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ y₁) (LinearMap.mem_range_self _ y₂)

/-- Change-of-variables formula expressing `arrowDiagPrecond₁Rayleigh A₁ B₁ B₂ x` in terms of
$u = A_1^{1/2} x$ and the sum of orthogonal projectors `arrowP A₁ B₁ + arrowP A₁ B₂`. -/
theorem arrowDiagPrecond₁Rayleigh_eq_proj {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype n₃] [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    {A₁ : Matrix n₁ n₁ ℝ} (hA₁ : A₁.PosDef) (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ)
    (x : n₁ → ℝ) :
    let u := CFC.sqrt A₁ *ᵥ x
    x ⬝ᵥ (A₁ *ᵥ x) = u ⬝ᵥ u ∧
      x ⬝ᵥ ((B₁ᵀ * (B₁ * A₁⁻¹ * B₁ᵀ)⁻¹ * B₁ + B₂ᵀ * (B₂ * A₁⁻¹ * B₂ᵀ)⁻¹ * B₂) *ᵥ x) =
        u ⬝ᵥ ((arrowP A₁ B₁ + arrowP A₁ B₂) *ᵥ u) ∧
      arrowDiagPrecond₁Rayleigh A₁ B₁ B₂ x =
        (u ⬝ᵥ ((arrowP A₁ B₁ + arrowP A₁ B₂) *ᵥ u)) / (u ⬝ᵥ u) := by
  intro u
  have hsqrt_symm : (CFC.sqrt A₁).IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A₁)).1
  have h1 : x ⬝ᵥ (A₁ *ᵥ x) = u ⬝ᵥ u := by
    calc x ⬝ᵥ (A₁ *ᵥ x) = x ⬝ᵥ ((CFC.sqrt A₁ * CFC.sqrt A₁) *ᵥ x) := by
          rw [CFC.sqrt_mul_sqrt_self A₁ hA₁.posSemidef.nonneg]
      _ = u ⬝ᵥ u := by rw [← mulVec_mulVec, ← dotProduct_mulVec_symm hsqrt_symm]
  have h2 : x ⬝ᵥ ((B₁ᵀ * (B₁ * A₁⁻¹ * B₁ᵀ)⁻¹ * B₁ + B₂ᵀ * (B₂ * A₁⁻¹ * B₂ᵀ)⁻¹ * B₂) *ᵥ x) =
      u ⬝ᵥ ((arrowP A₁ B₁ + arrowP A₁ B₂) *ᵥ u) := by
    rw [← cfcSqrt_mul_arrowP_mul_cfcSqrt hA₁ B₁, ← cfcSqrt_mul_arrowP_mul_cfcSqrt hA₁ B₂,
      add_mulVec, add_mulVec, dotProduct_add, dotProduct_add]
    simp only [← mulVec_mulVec, ← dotProduct_mulVec_symm hsqrt_symm, u]
  refine ⟨h1, h2, ?_⟩
  rw [arrowDiagPrecond₁Rayleigh_def, h1, h2]

/-- The Rayleigh-quotient set defining `arrowDiagPrecond₁GammaStar` is bounded below by `0`. -/
theorem arrowDiagPrecond₁Rayleigh_bddBelow {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype n₃] [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] {A₁ : Matrix n₁ n₁ ℝ}
    (hA₁ : A₁.PosDef) {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ} (hB₁ : B₁.HasFullRowRank)
    (hB₂ : B₂.HasFullRowRank) :
    BddBelow { γ : ℝ | ∃ x : n₁ → ℝ, x ≠ 0 ∧
      x ∈ LinearMap.range (A₁⁻¹ * B₁ᵀ).mulVecLin ⊔ LinearMap.range (A₁⁻¹ * B₂ᵀ).mulVecLin ∧
      γ = arrowDiagPrecond₁Rayleigh A₁ B₁ B₂ x } := by
  refine ⟨0, ?_⟩
  rintro γ ⟨x, hx, _, rfl⟩
  have hproj := arrowDiagPrecond₁Rayleigh_eq_proj hA₁ B₁ B₂ x
  have hu_pos : 0 < (CFC.sqrt A₁ *ᵥ x) ⬝ᵥ (CFC.sqrt A₁ *ᵥ x) := by
    have := hA₁.dotProduct_mulVec_pos hx; simp only [star_trivial] at this; linarith [hproj.1]
  have hpsd :=
    ((posSemidef_arrowP hA₁ hB₁).add (posSemidef_arrowP hA₁ hB₂)).dotProduct_mulVec_nonneg
      (CFC.sqrt A₁ *ᵥ x)
  simp only [star_trivial] at hpsd
  rw [hproj.2.2]
  exact div_nonneg hpsd hu_pos.le

/-- Disjoint ranges of $B_1^T, B_2^T$ lift via $A_1^{-1/2}$ to disjoint projector ranges. -/
theorem disjoint_range_arrowP {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] {A₁ : Matrix n₁ n₁ ℝ} (hA₁ : A₁.PosDef)
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ} (hB₁ : B₁.HasFullRowRank)
    (hB₂ : B₂.HasFullRowRank)
    (hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥) :
    LinearMap.range (arrowP A₁ B₁).mulVecLin ⊓ LinearMap.range (arrowP A₁ B₂).mulVecLin = ⊥ := by
  rw [range_arrowP_eq hA₁ hB₁, range_arrowP_eq hA₁ hB₂, Submodule.eq_bot_iff]
  rintro u ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
  change (hA₁.invSqrt * B₁ᵀ) *ᵥ y₁ = u at hy₁
  change (hA₁.invSqrt * B₂ᵀ) *ᵥ y₂ = u at hy₂
  have hEq : B₁ᵀ *ᵥ y₁ = B₂ᵀ *ᵥ y₂ := by
    calc B₁ᵀ *ᵥ y₁ = (CFC.sqrt A₁ * hA₁.invSqrt) *ᵥ (B₁ᵀ *ᵥ y₁) := by
          rw [hA₁.sqrt_mul_invSqrt, one_mulVec]
      _ = CFC.sqrt A₁ *ᵥ ((hA₁.invSqrt * B₁ᵀ) *ᵥ y₁) := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = CFC.sqrt A₁ *ᵥ ((hA₁.invSqrt * B₂ᵀ) *ᵥ y₂) := by rw [hy₁, hy₂]
      _ = B₂ᵀ *ᵥ y₂ := by
          rw [mulVec_mulVec, ← Matrix.mul_assoc, hA₁.sqrt_mul_invSqrt, Matrix.one_mul]
  have hmem : B₁ᵀ *ᵥ y₁ ∈ LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin :=
    ⟨LinearMap.mem_range_self _ y₁, y₂, hEq.symm⟩
  rw [hdisj, Submodule.mem_bot] at hmem
  rw [← hy₁, ← mulVec_mulVec, hmem, mulVec_zero]

private lemma witness_from_single {n₁ m : Type*} [Fintype n₁] [Fintype m] [DecidableEq n₁]
    [DecidableEq m] {A₁ : Matrix n₁ n₁ ℝ} (hA₁ : A₁.PosDef) {B : Matrix m n₁ ℝ}
    (hB : B.HasFullRowRank) (i : m) :
    let y : m → ℝ := Pi.single i 1
    let x : n₁ → ℝ := (A₁⁻¹ * Bᵀ) *ᵥ y
    x ≠ 0 ∧ x ∈ LinearMap.range (A₁⁻¹ * Bᵀ).mulVecLin ∧
      CFC.sqrt A₁ *ᵥ x ∈ LinearMap.range (arrowP A₁ B).mulVecLin ∧
      CFC.sqrt A₁ *ᵥ x ≠ 0 := by
  let y : m → ℝ := Pi.single i 1
  have hy : y ≠ 0 := fun h0 ↦ by simpa [y] using congr_fun h0 i
  have hx := inv_mul_transpose_ne_zero hA₁.inv.isUnit hB hy
  have hu_ne : CFC.sqrt A₁ *ᵥ ((A₁⁻¹ * Bᵀ) *ᵥ y) ≠ 0 := by
    rw [mulVec_mulVec, cfcSqrt_mul_inv_mul_transpose hA₁ B]
    exact inv_mul_transpose_ne_zero hA₁.isUnit_invSqrt hB hy
  have hu_mem : CFC.sqrt A₁ *ᵥ ((A₁⁻¹ * Bᵀ) *ᵥ y) ∈ LinearMap.range (arrowP A₁ B).mulVecLin := by
    rw [range_arrowP_eq hA₁ hB, mulVec_mulVec, cfcSqrt_mul_inv_mul_transpose hA₁ B]
    exact LinearMap.mem_range_self _ y
  exact ⟨hx, LinearMap.mem_range_self _ y, hu_mem, hu_ne⟩

private lemma exists_pos_lower_bound_rayleigh_add_arrowP {n₁ n₂ n₃ : Type*} [Fintype n₁]
    [Fintype n₂] [Fintype n₃] [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    [Nonempty (n₂ ⊕ n₃)] {A₁ : Matrix n₁ n₁ ℝ} (hA₁ : A₁.PosDef) {B₁ : Matrix n₂ n₁ ℝ}
    {B₂ : Matrix n₃ n₁ ℝ} (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : n₁ → ℝ,
      u ∈ LinearMap.range (arrowP A₁ B₁ + arrowP A₁ B₂).mulVecLin →
      c * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((arrowP A₁ B₁ + arrowP A₁ B₂) *ᵥ u) := by
  let M : Matrix n₁ n₁ ℝ := arrowP A₁ B₁ + arrowP A₁ B₂
  have hM_psd : M.PosSemidef := (posSemidef_arrowP hA₁ hB₁).add (posSemidef_arrowP hA₁ hB₂)
  have hM : M.IsHermitian := hM_psd.isHermitian
  have hne_M : M ≠ 0 := fun hM0 ↦ by
    have hmem_bot : ∀ {u : n₁ → ℝ},
        u ∈ LinearMap.range M.mulVecLin → u = 0 := fun ⟨u₀, hu₀⟩ ↦ by
      rw [← hu₀]; change M *ᵥ u₀ = 0; rw [hM0, zero_mulVec]
    rcases ‹Nonempty (n₂ ⊕ n₃)› with ⟨i₂ | i₃⟩
    · obtain ⟨_, _, hu_mem, hu_ne⟩ := witness_from_single hA₁ hB₁ i₂
      exact hu_ne <| hmem_bot <| (range_add_arrowP_eq hA₁ hB₁ hB₂).symm ▸
        Submodule.mem_sup_left hu_mem
    · obtain ⟨_, _, hu_mem, hu_ne⟩ := witness_from_single hA₁ hB₂ i₃
      exact hu_ne <| hmem_bot <| (range_add_arrowP_eq hA₁ hB₁ hB₂).symm ▸
        Submodule.mem_sup_right hu_mem
  let Spos : Finset n₁ := Finset.univ.filter (fun k : n₁ ↦ 0 < hM.eigenvalues k)
  have hSpos : Spos.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have hall0 : hM.eigenvalues = 0 := by
      ext k
      have hk_n : ¬ 0 < hM.eigenvalues k := fun hk ↦
        (Finset.notMem_empty k) (hEmp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
      exact le_antisymm (not_lt.mp hk_n) (hM_psd.eigenvalues_nonneg k)
    exact hne_M (hM.eigenvalues_eq_zero_iff.mp hall0)
  let c : ℝ := Spos.inf' hSpos hM.eigenvalues
  refine ⟨c, (Finset.lt_inf'_iff hSpos).mpr fun k hk ↦ (Finset.mem_filter.mp hk).2, ?_⟩
  rintro u ⟨u₀, hu₀⟩
  change M *ᵥ u₀ = u at hu₀
  let b := hM.eigenvectorBasis
  let w : EuclideanSpace ℝ n₁ := WithLp.toLp 2 u
  let w₀ : EuclideanSpace ℝ n₁ := WithLp.toLp 2 u₀
  have hw : w = M.toEuclideanLin w₀ := WithLp.ofLp_injective 2 (by simpa [w, w₀] using hu₀.symm)
  have hbk_eq : ∀ k : n₁, M.toEuclideanLin (b k) = hM.eigenvalues k • b k := fun k ↦
    WithLp.ofLp_injective 2 (by simpa [b] using hM.mulVec_eigenvectorBasis k)
  have hzero : ∀ k : n₁, hM.eigenvalues k = 0 → ⟪b k, w⟫_ℝ = 0 := fun k hk ↦ by
    rw [hw, ← (isSymmetric_toEuclideanLin_iff.mpr hM) (b k) w₀, hbk_eq k,
      hk, zero_smul, inner_zero_left]
  have hparseval : u ⬝ᵥ u = ∑ k : n₁, ⟪b k, w⟫_ℝ ^ 2 := by
    have hsq : u ⬝ᵥ u = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simpa only [Real.norm_eq_abs, sq_abs] using hsq.trans (b.sum_sq_norm_inner_right w).symm
  have hdiag : u ⬝ᵥ (M *ᵥ u) = ∑ k : n₁, hM.eigenvalues k * ⟪b k, w⟫_ℝ ^ 2 := by
    have hinner : u ⬝ᵥ (M *ᵥ u) = ⟪w, M.toEuclideanLin w⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    have hdecomp : w = ∑ k : n₁, ⟪b k, w⟫_ℝ • b k := (b.sum_repr' w).symm
    have hMw : M.toEuclideanLin w = ∑ k : n₁, (hM.eigenvalues k * ⟪b k, w⟫_ℝ) • b k := by
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, hbk_eq k, smul_smul, mul_comm]
    have hleft : ⟪w, M.toEuclideanLin w⟫_ℝ =
        ⟪∑ i : n₁, ⟪b i, w⟫_ℝ • b i, ∑ k : n₁, (hM.eigenvalues k * ⟪b k, w⟫_ℝ) • b k⟫_ℝ := by
      conv_rhs => rw [← hdecomp, ← hMw]
    rw [hinner, hleft, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, inner_sum]
    simp only [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero,
      RCLike.conj_to_real]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  rw [hparseval, hdiag, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hk : 0 < hM.eigenvalues k
  · exact mul_le_mul_of_nonneg_right
      (Finset.inf'_le hM.eigenvalues (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)) (sq_nonneg _)
  · have hk0 := le_antisymm (not_lt.mp hk) (hM_psd.eigenvalues_nonneg k)
    rw [hk0, hzero k hk0]; simp

end ProjectorSubspaceLemmas

/-! ### 4. Strict Bounds $0 < \gamma^* < 2$ -/

section GammaStarBounds

variable {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
  [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
  {A₁ : Matrix n₁ n₁ ℝ} {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}

/-- Strict positivity $0 < \gamma^*$ when $n_2 + n_3 > 0$, $A_1 \succ 0$, and $B_1, B_2$ have full
row rank (Beik–Benzi Theorem 4.1 / Theorem 7). -/
theorem arrowDiagPrecond₁GammaStar_pos [Nonempty (n₂ ⊕ n₃)] (hA₁ : A₁.PosDef)
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank) :
    0 < arrowDiagPrecond₁GammaStar A₁ B₁ B₂ := by
  obtain ⟨c, hc_pos, hbound⟩ := exists_pos_lower_bound_rayleigh_add_arrowP hA₁ hB₁ hB₂
  have hne : { γ : ℝ | ∃ x : n₁ → ℝ, x ≠ 0 ∧
      x ∈ LinearMap.range (A₁⁻¹ * B₁ᵀ).mulVecLin ⊔ LinearMap.range (A₁⁻¹ * B₂ᵀ).mulVecLin ∧
      γ = arrowDiagPrecond₁Rayleigh A₁ B₁ B₂ x }.Nonempty := by
    rcases ‹Nonempty (n₂ ⊕ n₃)› with ⟨i₂ | i₃⟩
    · obtain ⟨hx, hmem, _⟩ := witness_from_single hA₁ hB₁ i₂
      exact ⟨_, _, hx, Submodule.mem_sup_left hmem, rfl⟩
    · obtain ⟨hx, hmem, _⟩ := witness_from_single hA₁ hB₂ i₃
      exact ⟨_, _, hx, Submodule.mem_sup_right hmem, rfl⟩
  refine hc_pos.trans_le <| le_csInf hne ?_
  rintro γ ⟨x, hx, hx_mem, rfl⟩
  have hu_mem : CFC.sqrt A₁ *ᵥ x ∈ LinearMap.range (arrowP A₁ B₁ + arrowP A₁ B₂).mulVecLin := by
    rw [range_add_arrowP_eq hA₁ hB₁ hB₂, range_arrowP_eq hA₁ hB₁, range_arrowP_eq hA₁ hB₂]
    exact (mem_range_inv_mul_sup_iff_cfcSqrt hA₁ B₁ B₂ x).mp hx_mem
  have hproj := arrowDiagPrecond₁Rayleigh_eq_proj hA₁ B₁ B₂ x
  have hu_pos : 0 < (CFC.sqrt A₁ *ᵥ x) ⬝ᵥ (CFC.sqrt A₁ *ᵥ x) := by
    have := hA₁.dotProduct_mulVec_pos hx; simp only [star_trivial] at this; linarith [hproj.1]
  rw [hproj.2.2, le_div_iff₀ hu_pos]
  exact hbound _ hu_mem

/-- Strict upper bound $\gamma^* < 2$ under $n_2 + n_3 > 0$, $A_1 \succ 0$, full row rank of
$B_1, B_2$, and $\mathrm{range}(B_1^T) \cap \mathrm{range}(B_2^T) = \{0\}$. -/
theorem arrowDiagPrecond₁GammaStar_lt_two [Nonempty (n₂ ⊕ n₃)] (hA₁ : A₁.PosDef)
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥) :
    arrowDiagPrecond₁GammaStar A₁ B₁ B₂ < 2 := by
  have hdisjP := disjoint_range_arrowP hA₁ hB₁ hB₂ hdisj
  obtain ⟨x, hx, hmem_x, hu_mem, hu_ne⟩ : ∃ x : n₁ → ℝ, x ≠ 0 ∧
      x ∈ LinearMap.range (A₁⁻¹ * B₁ᵀ).mulVecLin ⊔ LinearMap.range (A₁⁻¹ * B₂ᵀ).mulVecLin ∧
      (CFC.sqrt A₁ *ᵥ x ∈ LinearMap.range (arrowP A₁ B₁).mulVecLin ∨
        CFC.sqrt A₁ *ᵥ x ∈ LinearMap.range (arrowP A₁ B₂).mulVecLin) ∧
      CFC.sqrt A₁ *ᵥ x ≠ 0 := by
    rcases ‹Nonempty (n₂ ⊕ n₃)› with ⟨i₂ | i₃⟩
    · obtain ⟨hx, hmem, hu, hune⟩ := witness_from_single hA₁ hB₁ i₂
      exact ⟨_, hx, Submodule.mem_sup_left hmem, Or.inl hu, hune⟩
    · obtain ⟨hx, hmem, hu, hune⟩ := witness_from_single hA₁ hB₂ i₃
      exact ⟨_, hx, Submodule.mem_sup_right hmem, Or.inr hu, hune⟩
  let u := CFC.sqrt A₁ *ᵥ x
  have hu_pos : 0 < u ⬝ᵥ u := dotProduct_self_pos hu_ne
  have hle1 := arrowP_dotProduct_le hA₁ hB₁ u
  have hle2 := arrowP_dotProduct_le hA₁ hB₂ u
  have hsum_lt : u ⬝ᵥ (arrowP A₁ B₁ *ᵥ u) + u ⬝ᵥ (arrowP A₁ B₂ *ᵥ u) < 2 * (u ⬝ᵥ u) := by
    by_contra! hge
    have hbot : u ∈ LinearMap.range (arrowP A₁ B₁).mulVecLin ⊓
        LinearMap.range (arrowP A₁ B₂).mulVecLin :=
      ⟨⟨u, arrowP_fix_of_dotProduct_ge hA₁ hB₁ (by linarith)⟩,
        ⟨u, arrowP_fix_of_dotProduct_ge hA₁ hB₂ (by linarith)⟩⟩
    rw [Submodule.eq_bot_iff] at hdisjP
    exact hu_ne (hdisjP u hbot)
  have hlt : arrowDiagPrecond₁Rayleigh A₁ B₁ B₂ x < 2 := by
    rw [(arrowDiagPrecond₁Rayleigh_eq_proj hA₁ B₁ B₂ x).2.2, add_mulVec, dotProduct_add,
      div_lt_iff₀ hu_pos]
    exact hsum_lt
  exact (csInf_le (arrowDiagPrecond₁Rayleigh_bddBelow hA₁ hB₁ hB₂) ⟨x, hx, hmem_x, rfl⟩).trans_lt
    hlt

end GammaStarBounds

end Papers.arxiv_2605_14157
