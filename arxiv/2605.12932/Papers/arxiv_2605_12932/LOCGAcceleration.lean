module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren-Cang Li, Li Wang, Mei Yang, "An NPDo
   Approach for Tensor Block-Diagonalization", arXiv:2605.12932,
   https://arxiv.org/abs/2605.12932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12932.Defs

import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# LOCG Subspace Reduction, Basis Construction, Contraction Reuse, and Reduced Gradient Algebra

Formalization of the locally optimal conjugate gradient (LOCG) subspace parametrization, reduced
tensor objective, contraction reuse identities, and reduced gradient invariance for *An NPDo
Approach for Tensor Block-Diagonalization* (`arXiv:2605.12932`), proved under standard Lean axioms
inside `namespace Papers.arxiv_2605_12932`:

1. **LOCG subspace basis and parametrization (`locgInitFactor`, `IsLOCGBasis`, `exists_isLOCGBasis`,
   `locg_subspace_param_iff`)**: initial reduced Stiefel factor `Y₀ = I_{n̂, k}`, orthonormal basis
   specification on `range P_ℓ ⊔ range R_ℓ ⊔ range W_prev` with first `k` columns equal to `P_ℓ`,
   constructive Gram–Schmidt existence, and Stiefel subspace parametrization `X_ℓ = S_ℓ Y_ℓ`.
2. **Reduced tensor objective and contraction reuse (`locgReducedTensor`,
   `ptbdObj_locgReducedTensor`, `isMaxOn_locgReducedTensor_iff`,
   `modeProd_conjTranspose_locg_reuse`, `seqModeProd_locg_prefix_reuse`)**: compressed core tensor
   `B̃ = B ×₁ S₁ᴴ ⋯ ×ₘ Sₘᴴ`, exact identity `f̃(Y) = f(S₁ Y₁, …, Sₘ Yₘ)` with complex 3-mode
   `2 × 2 × 2` counterexample to `\eqref{eq:obj-eq:LOCGsub}`, and single-mode and sequential prefix
   contraction reuse identities.
3. **Reduced unfolding and gradient invariance (`complModeUnfold_locgReducedTensor`,
   `modeGram_locgReducedTensor`, `ptbdScaledGrad_locgReducedTensor`,
   `schattenNorm_one_ptbdScaledGrad_locgInit`, `re_trace_ptbdScaledGrad_locgInit`)**: exact
   conjugate-transpose formulas `ℋ̃_ℓ^{(0)} = S_ℓᴴ ℋ_ℓ(P)` together with nuclear-norm and
   real-trace invariance at `Y₀`.

## Main declarations

* `Papers.arxiv_2605_12932.locgInitFactor`,
  `Papers.arxiv_2605_12932.isUnitaryCols_locgInitFactor`,
  `Papers.arxiv_2605_12932.IsLOCGBasis`, `Papers.arxiv_2605_12932.exists_isLOCGBasis`,
  `Papers.arxiv_2605_12932.locg_subspace_param_iff`.
* `Papers.arxiv_2605_12932.locgReducedTensor`,
  `Papers.arxiv_2605_12932.coreTensor_locgReducedTensor`,
  `Papers.arxiv_2605_12932.ptbdObj_locgReducedTensor`,
  `Papers.arxiv_2605_12932.isMaxOn_locgReducedTensor_iff`,
  `Papers.arxiv_2605_12932.locg_reduced_obj_sum_N_errata_counterexample`.
* `Papers.arxiv_2605_12932.modeProd_conjTranspose_locg_reuse`,
  `Papers.arxiv_2605_12932.locgPrefixConjFactor`,
  `Papers.arxiv_2605_12932.locgPrefixSecondFactor`,
  `Papers.arxiv_2605_12932.multilinearContract_locg_prefix_reuse`,
  `Papers.arxiv_2605_12932.seqModeProd_locg_prefix_reuse`.
* `Papers.arxiv_2605_12932.complModeUnfold_locgReducedTensor`,
  `Papers.arxiv_2605_12932.modeGram_locgReducedTensor`,
  `Papers.arxiv_2605_12932.ptbdScaledGrad_locgReducedTensor`,
  `Papers.arxiv_2605_12932.locg_mul_initFactor_eq`,
  `Papers.arxiv_2605_12932.ptbdScaledGrad_locgReducedTensor_init`,
  `Papers.arxiv_2605_12932.range_ptbdScaledGrad_le_of_isLOCGBasis`,
  `Papers.arxiv_2605_12932.mul_conjTranspose_mul_ptbdScaledGrad_of_isLOCGBasis`,
  `Papers.arxiv_2605_12932.schattenNorm_one_ptbdScaledGrad_locgInit`,
  `Papers.arxiv_2605_12932.conjTranspose_mul_ptbdScaledGrad_locgInit`,
  `Papers.arxiv_2605_12932.re_trace_ptbdScaledGrad_locgInit`.

## Source correspondence

- `NPDo4TensorV2.tex` (`arXiv:2605.12932`), Section 3.2
  (`\label{ssec:accNPDo}`, `\eqref{eq:BTSVD-LOCG}`--`\eqref{eq:obj-eq:LOCGsub}`, Remark
  `\label{rk:SCF4npd+LOCG}` items (ii)--(iii)) and Section 4.2 (lines 1615--1626).

## Formalization Notes

- In `\eqref{eq:obj-eq:LOCGsub}` (lines 931--933), an extraneous summation `\sum_{\ell=1}^N`
  multiplies `f̃(Y₁, …, Yₘ)` by `N`; `ptbdObj_locgReducedTensor` proves the exact identity and
  `locg_reduced_obj_sum_N_errata_counterexample` refutes the literal sum for `N = 8`.
- In Section 4.2 (lines 1618--1625), real transposes `S_{ℓ|j}^{\mathrm{T}}` and
  `[Y_ℓ^{(0)}]^{\mathrm{T}}` appear in the complex statement;
  `ptbdScaledGrad_locgReducedTensor_init` and `re_trace_ptbdScaledGrad_locgInit` formalize the
  exact conjugate-transpose and real-trace identities over `[RCLike 𝕜]`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_12932

open Filter Matrix Topology
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. LOCG Subspace Reduction, Basis Construction, and Contraction Reuse -/

section LOCGReduction

/-- Initial reduced Stiefel factor selecting the first `k` columns of `I_{n_hat}` (`k ≤ n_hat`). -/
def locgInitFactor (𝕜 : Type*) [Semiring 𝕜] {n_hat k : ℕ} (hkn : k ≤ n_hat) :
    Matrix (Fin n_hat) (Fin k) 𝕜 :=
  Matrix.colSelection (Fin.castLE hkn)

/-- Definitional expansion of `locgInitFactor`. -/
theorem locgInitFactor_def (𝕜 : Type*) [Semiring 𝕜] {n_hat k : ℕ} (hkn : k ≤ n_hat) :
    locgInitFactor 𝕜 hkn = Matrix.colSelection (Fin.castLE hkn) := Eq.refl _

@[simp, grind =]
theorem locgInitFactor_apply (𝕜 : Type*) [Semiring 𝕜] {n_hat k : ℕ} (hkn : k ≤ n_hat)
    (a : Fin n_hat) (b : Fin k) :
    locgInitFactor 𝕜 hkn a b = if a = Fin.castLE hkn b then 1 else 0 := by
  rw [locgInitFactor_def, Matrix.colSelection_apply]

@[simp, grind =]
theorem mul_locgInitFactor_apply {𝕜 : Type*} [Semiring 𝕜] {n n_hat k : ℕ} (hkn : k ≤ n_hat)
    (S : Matrix (Fin n) (Fin n_hat) 𝕜) (i : Fin n) (j : Fin k) :
    (S * locgInitFactor 𝕜 hkn) i j = S i (Fin.castLE hkn j) :=
  Matrix.mul_colSelection_apply S (Fin.castLE hkn) i j

/-- `locgInitFactor 𝕜 hkn` has unitary columns (`Y₀ᴴ Y₀ = I_k`). -/
theorem isUnitaryCols_locgInitFactor (𝕜 : Type*) [Semiring 𝕜] [StarRing 𝕜] {n_hat k : ℕ}
    (hkn : k ≤ n_hat) : (locgInitFactor 𝕜 hkn).IsUnitaryCols :=
  Matrix.isUnitaryCols_colSelection_of_injective (Fin.castLE_injective hkn)

/-- Specification that `S_ℓ : Matrix (Fin n) (Fin n_hat) 𝕜` is an orthonormal LOCG subspace
basis for `[P_ℓ, R_ℓ, W_prev]` whose first `k` columns equal `P_ℓ`
(`r_prev = 0` models `P_ℓ^{(-1)} = []`). -/
def IsLOCGBasis {𝕜 : Type*} [RCLike 𝕜] {n k r_prev n_hat : ℕ}
    (P_ℓ R_ℓ : Matrix (Fin n) (Fin k) 𝕜) (W_prev : Matrix (Fin n) (Fin r_prev) 𝕜)
    (hkn : k ≤ n_hat) (S_ℓ : Matrix (Fin n) (Fin n_hat) 𝕜) : Prop :=
  S_ℓ.IsUnitaryCols ∧ S_ℓ * locgInitFactor 𝕜 hkn = P_ℓ ∧
    LinearMap.range S_ℓ.toEuclideanLin =
      LinearMap.range P_ℓ.toEuclideanLin ⊔ LinearMap.range R_ℓ.toEuclideanLin ⊔
        LinearMap.range W_prev.toEuclideanLin

@[simp, grind =]
theorem isLOCGBasis_iff {𝕜 : Type*} [RCLike 𝕜] {n k r_prev n_hat : ℕ}
    {P_ℓ R_ℓ : Matrix (Fin n) (Fin k) 𝕜} {W_prev : Matrix (Fin n) (Fin r_prev) 𝕜}
    {hkn : k ≤ n_hat} {S_ℓ : Matrix (Fin n) (Fin n_hat) 𝕜} :
    IsLOCGBasis P_ℓ R_ℓ W_prev hkn S_ℓ ↔
      S_ℓ.IsUnitaryCols ∧ S_ℓ * locgInitFactor 𝕜 hkn = P_ℓ ∧
        LinearMap.range S_ℓ.toEuclideanLin =
          LinearMap.range P_ℓ.toEuclideanLin ⊔ LinearMap.range R_ℓ.toEuclideanLin ⊔
            LinearMap.range W_prev.toEuclideanLin := Iff.rfl

theorem IsLOCGBasis.isUnitaryCols {𝕜 : Type*} [RCLike 𝕜] {n k r_prev n_hat : ℕ}
    {P_ℓ R_ℓ : Matrix (Fin n) (Fin k) 𝕜} {W_prev : Matrix (Fin n) (Fin r_prev) 𝕜}
    {hkn : k ≤ n_hat} {S_ℓ : Matrix (Fin n) (Fin n_hat) 𝕜}
    (h : IsLOCGBasis P_ℓ R_ℓ W_prev hkn S_ℓ) : S_ℓ.IsUnitaryCols := h.1

theorem IsLOCGBasis.mul_locgInitFactor {𝕜 : Type*} [RCLike 𝕜] {n k r_prev n_hat : ℕ}
    {P_ℓ R_ℓ : Matrix (Fin n) (Fin k) 𝕜} {W_prev : Matrix (Fin n) (Fin r_prev) 𝕜}
    {hkn : k ≤ n_hat} {S_ℓ : Matrix (Fin n) (Fin n_hat) 𝕜}
    (h : IsLOCGBasis P_ℓ R_ℓ W_prev hkn S_ℓ) : S_ℓ * locgInitFactor 𝕜 hkn = P_ℓ := h.2.1

theorem IsLOCGBasis.range_eq {𝕜 : Type*} [RCLike 𝕜] {n k r_prev n_hat : ℕ}
    {P_ℓ R_ℓ : Matrix (Fin n) (Fin k) 𝕜} {W_prev : Matrix (Fin n) (Fin r_prev) 𝕜}
    {hkn : k ≤ n_hat} {S_ℓ : Matrix (Fin n) (Fin n_hat) 𝕜}
    (h : IsLOCGBasis P_ℓ R_ℓ W_prev hkn S_ℓ) :
    LinearMap.range S_ℓ.toEuclideanLin =
      LinearMap.range P_ℓ.toEuclideanLin ⊔ LinearMap.range R_ℓ.toEuclideanLin ⊔
        LinearMap.range W_prev.toEuclideanLin := h.2.2

/-- When `r_prev = 0` (`W_prev` has `0` columns), `IsLOCGBasis` spans `range P_ℓ ⊔ range R_ℓ`. -/
theorem isLOCGBasis_iff_of_fin_zero {𝕜 : Type*} [RCLike 𝕜] {n k n_hat : ℕ}
    (P_ℓ R_ℓ : Matrix (Fin n) (Fin k) 𝕜) (W_prev : Matrix (Fin n) (Fin 0) 𝕜)
    (hkn : k ≤ n_hat) (S_ℓ : Matrix (Fin n) (Fin n_hat) 𝕜) :
    IsLOCGBasis P_ℓ R_ℓ W_prev hkn S_ℓ ↔
      S_ℓ.IsUnitaryCols ∧ S_ℓ * locgInitFactor 𝕜 hkn = P_ℓ ∧
        LinearMap.range S_ℓ.toEuclideanLin =
          LinearMap.range P_ℓ.toEuclideanLin ⊔ LinearMap.range R_ℓ.toEuclideanLin := by
  have hbot : LinearMap.range W_prev.toEuclideanLin = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro _ ⟨x, rfl⟩
    rw [show x = 0 by ext j; exact Fin.elim0 j, map_zero]
  simp [IsLOCGBasis, hbot]

private lemma col_toLp_eq_toEuclideanLin_single {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) 𝕜) (j : Fin m) :
    WithLp.toLp 2 (fun i : Fin n ↦ A i j) = A.toEuclideanLin (EuclideanSpace.single j 1) :=
  WithLp.ofLp_injective 2 <| by
    ext i; simp [Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single]

private lemma conjTranspose_mul_apply_eq_inner {𝕜 : Type*} [RCLike 𝕜] {n m₁ m₂ : ℕ}
    (A : Matrix (Fin n) (Fin m₁) 𝕜) (B : Matrix (Fin n) (Fin m₂) 𝕜)
    (j₁ : Fin m₁) (j₂ : Fin m₂) :
    (Aᴴ * B) j₁ j₂ =
      ⟪WithLp.toLp 2 (fun i ↦ A i j₁), WithLp.toLp 2 (fun i ↦ B i j₂)⟫_𝕜 := by
  rw [PiLp.inner_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, RCLike.star_def, mul_comm]

/-- Constructive existence of an orthonormal LOCG subspace basis `S_ℓ` extending `P_ℓ` by an
orthonormal basis of `(range P_ℓ ⊔ range R_ℓ ⊔ range W_prev) ⊓ (range P_ℓ)ᗮ`. -/
theorem exists_isLOCGBasis {𝕜 : Type*} [RCLike 𝕜] {n k r_prev : ℕ}
    {P_ℓ : Matrix (Fin n) (Fin k) 𝕜} (hP : P_ℓ.IsUnitaryCols)
    (R_ℓ : Matrix (Fin n) (Fin k) 𝕜) (W_prev : Matrix (Fin n) (Fin r_prev) 𝕜) :
    ∃ (n_hat : ℕ) (hkn : k ≤ n_hat) (S_ℓ : Matrix (Fin n) (Fin n_hat) 𝕜),
      n_hat ≤ k + k + r_prev ∧ n_hat ≤ n ∧ IsLOCGBasis P_ℓ R_ℓ W_prev hkn S_ℓ := by
  let E := EuclideanSpace 𝕜 (Fin n)
  let U₀ : Submodule 𝕜 E := LinearMap.range P_ℓ.toEuclideanLin
  let U₁ : Submodule 𝕜 E := U₀ ⊔ LinearMap.range R_ℓ.toEuclideanLin
  let U : Submodule 𝕜 E := U₁ ⊔ LinearMap.range W_prev.toEuclideanLin
  let V : Submodule 𝕜 E := U ⊓ U₀ᗮ
  let d : ℕ := Module.finrank 𝕜 V
  let bV : OrthonormalBasis (Fin d) 𝕜 V := stdOrthonormalBasis 𝕜 V
  let hkn : k ≤ k + d := Nat.le_add_right k d
  let S_ℓ : Matrix (Fin n) (Fin (k + d)) 𝕜 := Matrix.of fun i j ↦
    if hj : j.1 < k then P_ℓ i ⟨j.1, hj⟩ else ((bV ⟨j.1 - k, by omega⟩ : V) : E).ofLp i
  have hcol_lt (j : Fin (k + d)) (hj : j.1 < k) :
      WithLp.toLp 2 (fun i ↦ S_ℓ i j) = WithLp.toLp 2 (fun i ↦ P_ℓ i ⟨j.1, hj⟩) :=
    WithLp.ofLp_injective 2 (funext fun i ↦ by simp [S_ℓ, hj])
  have hcol_ge (j : Fin (k + d)) (hj : ¬ j.1 < k) :
      WithLp.toLp 2 (fun i ↦ S_ℓ i j) = (bV ⟨j.1 - k, by omega⟩ : V) :=
    WithLp.ofLp_injective 2 (funext fun i ↦ by simp [S_ℓ, hj])
  have hS_unit : S_ℓ.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext j₁ j₂
    rw [conjTranspose_mul_apply_eq_inner, Matrix.one_apply]
    by_cases h₁ : j₁.1 < k <;> by_cases h₂ : j₂.1 < k
    · rw [hcol_lt j₁ h₁, hcol_lt j₂ h₂, ← conjTranspose_mul_apply_eq_inner,
        Matrix.isUnitaryCols_iff.mp hP, Matrix.one_apply]
      simp [Fin.ext_iff]
    · have hne : j₁ ≠ j₂ := fun heq ↦ h₂ (heq ▸ h₁)
      rw [hcol_lt j₁ h₁, hcol_ge j₂ h₂, col_toLp_eq_toEuclideanLin_single,
        ite_eq_right_iff.mpr fun hc ↦ (hne hc).elim]
      exact Submodule.inner_right_of_mem_orthogonal
        (⟨EuclideanSpace.single ⟨j₁.1, h₁⟩ 1, rfl⟩ : _ ∈ U₀) (bV ⟨j₂.1 - k, by omega⟩).2.2
    · have hne : j₁ ≠ j₂ := fun heq ↦ h₁ (heq ▸ h₂)
      rw [hcol_ge j₁ h₁, hcol_lt j₂ h₂, col_toLp_eq_toEuclideanLin_single,
        ite_eq_right_iff.mpr fun hc ↦ (hne hc).elim]
      exact Submodule.inner_left_of_mem_orthogonal
        (⟨EuclideanSpace.single ⟨j₂.1, h₂⟩ 1, rfl⟩ : _ ∈ U₀) (bV ⟨j₁.1 - k, by omega⟩).2.2
    · rw [hcol_ge j₁ h₁, hcol_ge j₂ h₂]
      have horth := (orthonormal_iff_ite.mp bV.orthonormal) ⟨j₁.1 - k, by omega⟩
        ⟨j₂.1 - k, by omega⟩
      rw [Submodule.coe_inner] at horth
      have heq_iff : (⟨j₁.1 - k, by omega⟩ : Fin d) = ⟨j₂.1 - k, by omega⟩ ↔ j₁ = j₂ := by
        simp only [Fin.ext_iff]; omega
      by_cases h12 : j₁ = j₂
      · simpa [h12] using horth
      · simpa [h12, heq_iff.not.mpr h12] using horth
  have hS_init : S_ℓ * locgInitFactor 𝕜 hkn = P_ℓ := by
    ext i j; rw [mul_locgInitFactor_apply]; simp [S_ℓ, Fin.castLE, j.2]
  have hS_range : LinearMap.range S_ℓ.toEuclideanLin = U := by
    have hU₀_le_U : U₀ ≤ U := le_sup_of_le_left le_sup_left
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      rw [show y = ∑ j : Fin (k + d), y.ofLp j • EuclideanSpace.single j (1 : 𝕜) by
        ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum]
      refine Submodule.sum_mem U fun j _ ↦ ?_
      rw [map_smul, ← col_toLp_eq_toEuclideanLin_single]
      refine Submodule.smul_mem U _ ?_
      by_cases hj : j.1 < k
      · rw [hcol_lt j hj, col_toLp_eq_toEuclideanLin_single]
        exact hU₀_le_U ⟨EuclideanSpace.single ⟨j.1, hj⟩ 1, rfl⟩
      · rw [hcol_ge j hj]; exact (bV ⟨j.1 - k, by omega⟩).2.1
    · have hU₀_sub : U₀ ≤ LinearMap.range S_ℓ.toEuclideanLin := by
        rintro _ ⟨z, rfl⟩; rw [← hS_init]
        exact ⟨(locgInitFactor 𝕜 hkn).toEuclideanLin z,
          by simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]⟩
      have hV_sub : V ≤ LinearMap.range S_ℓ.toEuclideanLin := by
        intro v hv
        have hrepr : ∑ x, V.subtype (⟪bV x, ⟨v, hv⟩⟫_𝕜 • bV x) = v :=
          (map_sum _ _ _).symm.trans (congrArg V.subtype (bV.sum_repr' ⟨v, hv⟩))
        rw [← hrepr]
        refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
        let j : Fin (k + d) := ⟨k + r.1, by omega⟩
        have hj : ¬ j.1 < k := by simp [j]
        have hcol : V.subtype (bV r) = WithLp.toLp 2 (fun i ↦ S_ℓ i j) := by
          rw [hcol_ge j hj]
          exact congrArg (fun idx ↦ (bV idx : E)) (by ext; simp [j])
        change V.subtype (bV r) ∈ LinearMap.range S_ℓ.toEuclideanLin
        rw [hcol, col_toLp_eq_toEuclideanLin_single]
        exact ⟨EuclideanSpace.single j 1, rfl⟩
      intro x hx
      rw [← U₀.starProjection_add_starProjection_orthogonal x]
      refine Submodule.add_mem _ (hU₀_sub (U₀.starProjection_apply_mem x))
        (hV_sub ⟨?_, U₀ᗮ.starProjection_apply_mem x⟩)
      rw [Submodule.starProjection_orthogonal_val]
      exact Submodule.sub_mem U hx (hU₀_le_U (U₀.starProjection_apply_mem x))
  have hinj : Function.Injective S_ℓ.toEuclideanLin := fun x y hxy ↦ by
    have h0 : ‖S_ℓ.toEuclideanLin (x - y)‖ = 0 := by rw [map_sub, hxy, sub_self, norm_zero]
    rw [hS_unit.norm_toEuclideanLin] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hfin_eq : k + d = Module.finrank 𝕜 U := by
    rw [← hS_range, LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace, Fintype.card_fin]
  have hU₀_le_U : U₀ ≤ U := le_sup_of_le_left le_sup_left
  have hfin_V : d + Module.finrank 𝕜 U₀ = Module.finrank 𝕜 U := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U₀ (U ⊓ U₀ᗮ)
    have hsup : U₀ ⊔ (U ⊓ U₀ᗮ) = U := by
      refine le_antisymm (sup_le hU₀_le_U inf_le_left) fun x hx ↦ ?_
      rw [← U₀.starProjection_add_starProjection_orthogonal x]
      have hx_orth : U₀ᗮ.starProjection x ∈ U := by
        rw [Submodule.starProjection_orthogonal_val]
        exact Submodule.sub_mem U hx (hU₀_le_U (U₀.starProjection_apply_mem x))
      exact Submodule.add_mem_sup (U₀.starProjection_apply_mem x)
        ⟨hx_orth, U₀ᗮ.starProjection_apply_mem x⟩
    have hinf : U₀ ⊓ (U ⊓ U₀ᗮ) = ⊥ :=
      le_bot_iff.mp (le_inf inf_le_left (inf_le_right.trans inf_le_right) |>.trans
        (le_of_eq (Submodule.inf_orthogonal_eq_bot U₀)))
    rw [hsup, hinf, finrank_bot, add_zero] at h1
    rw [add_comm]; exact h1.symm
  have hU_le : Module.finrank 𝕜 U ≤
      Module.finrank 𝕜 U₀ + Module.finrank 𝕜 (LinearMap.range R_ℓ.toEuclideanLin) +
        Module.finrank 𝕜 (LinearMap.range W_prev.toEuclideanLin) := by
    have hs1 : Module.finrank 𝕜 U₁ ≤
        Module.finrank 𝕜 U₀ + Module.finrank 𝕜 (LinearMap.range R_ℓ.toEuclideanLin) :=
      le_trans (Nat.le_add_right _ _)
        (Submodule.finrank_sup_add_finrank_inf_eq U₀ (LinearMap.range R_ℓ.toEuclideanLin)).le
    have hs2 : Module.finrank 𝕜 U ≤
        Module.finrank 𝕜 U₁ + Module.finrank 𝕜 (LinearMap.range W_prev.toEuclideanLin) :=
      le_trans (Nat.le_add_right _ _)
        (Submodule.finrank_sup_add_finrank_inf_eq U₁ (LinearMap.range W_prev.toEuclideanLin)).le
    exact hs2.trans (Nat.add_le_add_right hs1 _)
  have h1 : Module.finrank 𝕜 U₀ ≤ k := by
    simpa [U₀, finrank_euclideanSpace] using LinearMap.finrank_range_le P_ℓ.toEuclideanLin
  have h2 : Module.finrank 𝕜 (LinearMap.range R_ℓ.toEuclideanLin) ≤ k := by
    simpa [finrank_euclideanSpace] using LinearMap.finrank_range_le R_ℓ.toEuclideanLin
  have h3 : Module.finrank 𝕜 (LinearMap.range W_prev.toEuclideanLin) ≤ r_prev := by
    simpa [finrank_euclideanSpace] using LinearMap.finrank_range_le W_prev.toEuclideanLin
  have h4 : k ≤ Module.finrank 𝕜 U₀ := by
    have hinj0 : Function.Injective P_ℓ.toEuclideanLin := fun x y hxy ↦ by
      have h0 : ‖P_ℓ.toEuclideanLin (x - y)‖ = 0 := by rw [map_sub, hxy, sub_self, norm_zero]
      rw [hP.norm_toEuclideanLin] at h0; exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    rw [show U₀ = LinearMap.range P_ℓ.toEuclideanLin from rfl,
      LinearMap.finrank_range_of_inj hinj0, finrank_euclideanSpace, Fintype.card_fin]
  exact ⟨k + d, hkn, S_ℓ, by omega, by simpa using hS_unit.card_le, hS_unit, hS_init, hS_range⟩

private lemma mul_conjTranspose_mul_eq_of_range_le {𝕜 : Type*} [RCLike 𝕜] {n n_hat k : ℕ}
    {S : Matrix (Fin n) (Fin n_hat) 𝕜} (hS : S.IsUnitaryCols) {M : Matrix (Fin n) (Fin k) 𝕜}
    (hrange : LinearMap.range M.toEuclideanLin ≤ LinearMap.range S.toEuclideanLin) :
    S * (Sᴴ * M) = M := by
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun z ↦ ?_)
  obtain ⟨w, hw⟩ := hrange ⟨z, rfl⟩
  have h1 : (S * (Sᴴ * M)).toEuclideanLin z =
      S.toEuclideanLin (Sᴴ.toEuclideanLin (M.toEuclideanLin z)) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have h2 : Sᴴ.toEuclideanLin (S.toEuclideanLin w) = (Sᴴ * S).toEuclideanLin w := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [h1, ← hw, h2, Matrix.isUnitaryCols_iff.mp hS, Matrix.toEuclideanLin,
    Matrix.toLpLin_one, LinearMap.id_apply]

/-- Single-mode LOCG Stiefel subspace parametrization: for `S_ℓ` with unitary columns,
`X_ℓ.IsUnitaryCols ∧ range X_ℓ ≤ range S_ℓ` iff `X_ℓ = S_ℓ * Y_ℓ` with `Y_ℓ.IsUnitaryCols`. -/
theorem locg_subspace_param_iff {𝕜 : Type*} [RCLike 𝕜] {n_ℓ n_hat_ℓ k_ℓ : ℕ}
    {S_ℓ : Matrix (Fin n_ℓ) (Fin n_hat_ℓ) 𝕜} (hS : S_ℓ.IsUnitaryCols)
    (X_ℓ : Matrix (Fin n_ℓ) (Fin k_ℓ) 𝕜) :
    (X_ℓ.IsUnitaryCols ∧
      LinearMap.range X_ℓ.toEuclideanLin ≤ LinearMap.range S_ℓ.toEuclideanLin) ↔
      ∃ Y_ℓ : Matrix (Fin n_hat_ℓ) (Fin k_ℓ) 𝕜, Y_ℓ.IsUnitaryCols ∧ X_ℓ = S_ℓ * Y_ℓ := by
  refine ⟨fun ⟨hX, hrange⟩ ↦ ?_, fun ⟨Y_ℓ, hY, hXY⟩ ↦ ⟨hXY ▸ hS.mul hY, ?_⟩⟩
  · have hSY := mul_conjTranspose_mul_eq_of_range_le hS hrange
    refine ⟨S_ℓᴴ * X_ℓ, Matrix.isUnitaryCols_iff.mpr ?_, hSY.symm⟩
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hSY,
      Matrix.isUnitaryCols_iff.mp hX]
  · subst hXY; rintro _ ⟨z, rfl⟩
    exact ⟨Y_ℓ.toEuclideanLin z, by simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]⟩

/-- Compressed LOCG tensor `B̃ = B ×₁ S₁ᴴ ⋯ ×ₘ Sₘᴴ ∈ 𝕜^{n̂₁×⋯×n̂ₘ}` on `S`. -/
def locgReducedTensor {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m : ℕ}
    {n n_hat : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜)
    (S : FactorTuple 𝕜 n n_hat) : ((ℓ : Fin m) → Fin (n_hat ℓ)) → 𝕜 :=
  coreTensor B S

/-- Definitional expansion of `locgReducedTensor`. -/
theorem locgReducedTensor_def {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m : ℕ}
    {n n_hat : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜)
    (S : FactorTuple 𝕜 n n_hat) : locgReducedTensor B S = coreTensor B S := Eq.refl _

@[simp, grind =]
theorem locgReducedTensor_apply {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m : ℕ}
    {n n_hat : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜)
    (S : FactorTuple 𝕜 n n_hat) (idx : (ℓ : Fin m) → Fin (n_hat ℓ)) :
    locgReducedTensor B S idx =
      ∑ θ : (ℓ : Fin m) → Fin (n ℓ), (∏ ℓ : Fin m, (S ℓ)ᴴ (idx ℓ) (θ ℓ)) * B θ :=
  coreTensor_apply B S idx

/-- Contracting `locgReducedTensor B S` along `Y` equals contracting `B` along `fun ℓ ↦ S ℓ * Y ℓ`.
-/
theorem coreTensor_locgReducedTensor {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m : ℕ}
    {n n_hat k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜)
    (S : FactorTuple 𝕜 n n_hat) (Y : FactorTuple 𝕜 n_hat k) :
    coreTensor (locgReducedTensor B S) Y = coreTensor B (fun ℓ ↦ S ℓ * Y ℓ) := by
  rw [locgReducedTensor_def, coreTensor_def, coreTensor_def,
    Matrix.multilinearContract_multilinearContract, coreTensor_def]
  exact congrArg (Matrix.multilinearContract · B) (funext fun ℓ ↦ (conjTranspose_mul _ _).symm)

/-- Exact reduced LOCG objective identity `f̃(Y) = f(S₁ Y₁, …, Sₘ Yₘ)` without any `∑_{\ell=1}^N`
factor. -/
theorem ptbdObj_locgReducedTensor {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ}
    {n n_hat k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜)
    (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (S : FactorTuple 𝕜 n n_hat) (Y : FactorTuple 𝕜 n_hat k) :
    ptbdObj (locgReducedTensor B S) b hk Y = ptbdObj B b hk (fun ℓ ↦ S ℓ * Y ℓ) := by
  rw [ptbdObj_def, ptbdObj_def, coreTensor_locgReducedTensor]

/-- Equivalence between `Y_opt` maximizing `ptbdObj (locgReducedTensor B S) b hk` over
`stiefelTupleSet 𝕜 n_hat k` and `fun ℓ ↦ S ℓ * Y_opt ℓ` maximizing `ptbdObj B b hk` over
Stiefel tuples with `range (X ℓ) ≤ range (S ℓ)`. -/
theorem isMaxOn_locgReducedTensor_iff {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ}
    {n n_hat k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜)
    (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    {S : FactorTuple 𝕜 n n_hat} (hS : S ∈ stiefelTupleSet 𝕜 n n_hat)
    (Y_opt : FactorTuple 𝕜 n_hat k) :
    (Y_opt ∈ stiefelTupleSet 𝕜 n_hat k ∧
      IsMaxOn (ptbdObj (locgReducedTensor B S) b hk) (stiefelTupleSet 𝕜 n_hat k) Y_opt) ↔
      ((fun ℓ ↦ S ℓ * Y_opt ℓ) ∈
          {X ∈ stiefelTupleSet 𝕜 n k |
            ∀ ℓ : Fin m,
              LinearMap.range (X ℓ).toEuclideanLin ≤ LinearMap.range (S ℓ).toEuclideanLin} ∧
        IsMaxOn (ptbdObj B b hk)
          {X ∈ stiefelTupleSet 𝕜 n k |
            ∀ ℓ : Fin m,
              LinearMap.range (X ℓ).toEuclideanLin ≤ LinearMap.range (S ℓ).toEuclideanLin}
          (fun ℓ ↦ S ℓ * Y_opt ℓ)) := by
  constructor
  · rintro ⟨hY_opt, hmax⟩
    refine ⟨⟨mem_stiefelTupleSet_iff.mpr fun ℓ ↦
        (mem_stiefelTupleSet_iff.mp hS ℓ).mul (mem_stiefelTupleSet_iff.mp hY_opt ℓ),
      fun ℓ ↦ ((locg_subspace_param_iff (mem_stiefelTupleSet_iff.mp hS ℓ)
        (S ℓ * Y_opt ℓ)).mpr ⟨Y_opt ℓ, mem_stiefelTupleSet_iff.mp hY_opt ℓ, rfl⟩).2⟩, ?_⟩
    intro X ⟨hX, hrange⟩
    have hex : ∀ ℓ : Fin m,
        ∃ Y_ℓ : Matrix (Fin (n_hat ℓ)) (Fin (k ℓ)) 𝕜, Y_ℓ.IsUnitaryCols ∧ X ℓ = S ℓ * Y_ℓ :=
      fun ℓ ↦ (locg_subspace_param_iff (mem_stiefelTupleSet_iff.mp hS ℓ) (X ℓ)).mp
        ⟨mem_stiefelTupleSet_iff.mp hX ℓ, hrange ℓ⟩
    choose Y hY hXY using hex
    change ptbdObj B b hk X ≤ ptbdObj B b hk (fun ℓ ↦ S ℓ * Y_opt ℓ)
    rw [funext hXY, ← ptbdObj_locgReducedTensor, ← ptbdObj_locgReducedTensor]
    exact hmax (mem_stiefelTupleSet_iff.mpr hY)
  · rintro ⟨⟨hSY_mem, _⟩, hmax⟩
    have hY_opt : Y_opt ∈ stiefelTupleSet 𝕜 n_hat k := mem_stiefelTupleSet_iff.mpr fun ℓ ↦ by
      have hSYℓ : (S ℓ * Y_opt ℓ).IsUnitaryCols := mem_stiefelTupleSet_iff.mp hSY_mem ℓ
      rw [Matrix.isUnitaryCols_iff, conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (S ℓ)ᴴ,
        Matrix.isUnitaryCols_iff.mp (mem_stiefelTupleSet_iff.mp hS ℓ), Matrix.one_mul] at hSYℓ
      exact Matrix.isUnitaryCols_iff.mpr hSYℓ
    refine ⟨hY_opt, fun Y hY ↦ ?_⟩
    change ptbdObj (locgReducedTensor B S) b hk Y ≤ ptbdObj (locgReducedTensor B S) b hk Y_opt
    rw [ptbdObj_locgReducedTensor, ptbdObj_locgReducedTensor]
    refine hmax ⟨mem_stiefelTupleSet_iff.mpr fun ℓ ↦
      (mem_stiefelTupleSet_iff.mp hS ℓ).mul (mem_stiefelTupleSet_iff.mp hY ℓ), fun ℓ ↦ ?_⟩
    exact ((locg_subspace_param_iff (mem_stiefelTupleSet_iff.mp hS ℓ) (S ℓ * Y ℓ)).mpr
      ⟨Y ℓ, mem_stiefelTupleSet_iff.mp hY ℓ, rfl⟩).2

/-- Concrete 3-mode complex `2 × 2 × 2` Stiefel counterexample (`N = ∏ ℓ, n ℓ = 8`) showing
`ptbdObj B b hk (fun ℓ ↦ S ℓ * Y ℓ) = 1` whereas summing `ptbdObj (locgReducedTensor B S) b hk Y`
over `Fin (∏ ℓ, n ℓ)` equals `8 ≠ 1`. -/
theorem locg_reduced_obj_sum_N_errata_counterexample :
    let n : Fin 3 → ℕ := fun _ ↦ 2
    let n_hat : Fin 3 → ℕ := fun _ ↦ 1
    let k : Fin 3 → ℕ := fun _ ↦ 1
    let b : Fin 3 → Fin 1 → ℕ := fun _ _ ↦ 1
    let hk : ∀ ℓ : Fin 3, ∑ s : Fin 1, b ℓ s = k ℓ := fun _ ↦ rfl
    let B : ((ℓ : Fin 3) → Fin (n ℓ)) → ℂ :=
      fun idx ↦ if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 then 1 else 0
    let S : FactorTuple ℂ n n_hat := fun ℓ ↦
      locgInitFactor ℂ (show n_hat ℓ ≤ n ℓ by decide)
    let Y : FactorTuple ℂ n_hat k := fun _ ↦ 1
    S ∈ stiefelTupleSet ℂ n n_hat ∧ Y ∈ stiefelTupleSet ℂ n_hat k ∧
      ptbdObj B b hk (fun ℓ ↦ S ℓ * Y ℓ) = 1 ∧
      (∑ _ : Fin (∏ ℓ : Fin 3, n ℓ), ptbdObj (locgReducedTensor B S) b hk Y) = 8 ∧
      (∑ _ : Fin (∏ ℓ : Fin 3, n ℓ), ptbdObj (locgReducedTensor B S) b hk Y) ≠
        ptbdObj B b hk (fun ℓ ↦ S ℓ * Y ℓ) := by
  dsimp only
  let n : Fin 3 → ℕ := fun _ ↦ 2
  let n_hat : Fin 3 → ℕ := fun _ ↦ 1
  let k : Fin 3 → ℕ := fun _ ↦ 1
  let b : Fin 3 → Fin 1 → ℕ := fun _ _ ↦ 1
  let hk : ∀ ℓ : Fin 3, ∑ s : Fin 1, b ℓ s = k ℓ := fun _ ↦ rfl
  let B : ((ℓ : Fin 3) → Fin (n ℓ)) → ℂ :=
    fun idx ↦ if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 then 1 else 0
  let S : FactorTuple ℂ n n_hat := fun ℓ ↦
    locgInitFactor ℂ (show n_hat ℓ ≤ n ℓ by decide)
  let Y : FactorTuple ℂ n_hat k := fun _ ↦ 1
  have hS : S ∈ stiefelTupleSet ℂ n n_hat :=
    mem_stiefelTupleSet_iff.mpr fun ℓ ↦ isUnitaryCols_locgInitFactor ℂ _
  have hY : Y ∈ stiefelTupleSet ℂ n_hat k :=
    mem_stiefelTupleSet_iff.mpr fun _ ↦ by dsimp [Y, n_hat, k]; exact Matrix.isUnitaryCols_one
  have hcore : ∀ idx : (ℓ : Fin 3) → Fin (k ℓ), coreTensor B (fun ℓ ↦ S ℓ * Y ℓ) idx = 1 := by
    intro idx; rw [coreTensor_apply]
    let θ₀ : (ℓ : Fin 3) → Fin (n ℓ) := fun _ ↦ 0
    rw [Finset.sum_eq_single θ₀]
    · have h0x : ∀ x : Fin 3, idx x = 0 := fun x ↦ Fin.fin_one_eq_zero (idx x)
      simp [S, Y, B, θ₀, locgInitFactor_apply, h0x]
    · intro θ _ hne
      have hnot : ¬ (θ 0 = 0 ∧ θ 1 = 0 ∧ θ 2 = 0) := fun ⟨h0, h1, h2⟩ ↦
        hne (funext fun ℓ ↦ by fin_cases ℓ <;> assumption)
      have hB0 : B θ = 0 := by simp [B, hnot]
      rw [hB0, mul_zero]
    · intro h; exact (h (Finset.mem_univ θ₀)).elim
  have hbdiag : ∀ idx : (ℓ : Fin 3) → Fin (k ℓ),
      blockDiag b hk (coreTensor B (fun ℓ ↦ S ℓ * Y ℓ)) idx = 1 := fun idx ↦ by
    have hmem : IsInDiagBlock b hk 0 idx :=
      (isInDiagBlock_iff b hk 0 idx).mpr fun ℓ ↦ ⟨0, Subsingleton.elim _ _⟩
    rw [blockDiag_apply_of_mem b hk _ ⟨0, hmem⟩, hcore idx]
  have hobj : ptbdObj B b hk (fun ℓ ↦ S ℓ * Y ℓ) = 1 := by
    rw [ptbdObj_def, tensorFrobNorm_sq]
    have : Unique ((ℓ : Fin 3) → Fin (k ℓ)) :=
      { default := fun _ ↦ 0, uniq := fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _ }
    rw [Fintype.sum_unique, hbdiag]; norm_num
  have hsum : (∑ _ : Fin (∏ ℓ : Fin 3, n ℓ), ptbdObj (locgReducedTensor B S) b hk Y) = 8 := by
    rw [ptbdObj_locgReducedTensor, hobj, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hprod : (∏ ℓ : Fin 3, n ℓ) = 8 := by decide
    rw [hprod]; norm_num
  exact ⟨hS, hY, hobj, hsum, by rw [hsum, hobj]; norm_num⟩

/-- Single-mode LOCG contraction reuse identity `(B ×_ℓ S_ℓᴴ) ×_ℓ Y_ℓᴴ = B ×_ℓ (S_ℓ Y_ℓ)ᴴ`. -/
theorem modeProd_conjTranspose_locg_reuse {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜]
    {m : ℕ} {n n_hat k : Fin m → ℕ} (ℓ : Fin m)
    (S : FactorTuple 𝕜 n n_hat) (Y : FactorTuple 𝕜 n_hat k)
    (B : ((d : Fin m) → Fin (n d)) → 𝕜) :
    Matrix.castDimTensor (Function.update_idem (n_hat ℓ) (k ℓ) n)
      (Matrix.modeProd ℓ
        ((Y ℓ)ᴴ.submatrix id (Fin.cast (Function.update_self ℓ (n_hat ℓ) n)))
        (Matrix.modeProd ℓ (S ℓ)ᴴ B)) =
      Matrix.modeProd ℓ (S ℓ * Y ℓ)ᴴ B := by
  rw [Matrix.modeProd_modeProd_same, conjTranspose_mul]

/-- Mode-matrix family applying `U_ℓᴴ` on prefix modes `ℓ < r` and `1` on modes `ℓ ≥ r`. -/
def locgPrefixConjFactor {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] {m : ℕ} {n k : Fin m → ℕ}
    (r : ℕ) (U : FactorTuple 𝕜 n k) (ℓ : Fin m) :
    Matrix (Fin (Matrix.seqModeProdDim n k r ℓ)) (Fin (n ℓ)) 𝕜 :=
  if h : ℓ.1 < r then
    (U ℓ)ᴴ.submatrix (Fin.cast (Matrix.seqModeProdDim_apply_lt n k h)) id
  else
    (1 : Matrix (Fin (n ℓ)) (Fin (n ℓ)) 𝕜).submatrix
      (Fin.cast (Matrix.seqModeProdDim_apply_ge n k h)) id

/-- Second-stage prefix mode-matrix family applying `Y_ℓᴴ` on modes `ℓ < r`. -/
def locgPrefixSecondFactor {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] {m : ℕ}
    (n : Fin m → ℕ) {n_hat k : Fin m → ℕ} (r : ℕ) (Y : FactorTuple 𝕜 n_hat k) (ℓ : Fin m) :
    Matrix (Fin (Matrix.seqModeProdDim n k r ℓ))
      (Fin (Matrix.seqModeProdDim n n_hat r ℓ)) 𝕜 :=
  if h : ℓ.1 < r then
    (Y ℓ)ᴴ.submatrix (Fin.cast (Matrix.seqModeProdDim_apply_lt n k h))
      (Fin.cast (Matrix.seqModeProdDim_apply_lt n n_hat h))
  else
    (1 : Matrix (Fin (n ℓ)) (Fin (n ℓ)) 𝕜).submatrix
      (Fin.cast (Matrix.seqModeProdDim_apply_ge n k h))
      (Fin.cast (Matrix.seqModeProdDim_apply_ge n n_hat h))

/-- Multi-mode prefix contraction reuse via `Matrix.multilinearContract`. -/
theorem multilinearContract_locg_prefix_reuse {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜]
    {m : ℕ} {n n_hat k : Fin m → ℕ} (r : ℕ)
    (S : FactorTuple 𝕜 n n_hat) (Y : FactorTuple 𝕜 n_hat k)
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) :
    Matrix.multilinearContract (locgPrefixSecondFactor n r Y)
      (Matrix.multilinearContract (locgPrefixConjFactor r S) B) =
      Matrix.multilinearContract (locgPrefixConjFactor r (fun ℓ ↦ S ℓ * Y ℓ)) B := by
  rw [Matrix.multilinearContract_multilinearContract]; congr 1; funext ℓ
  by_cases h : ℓ.1 < r
  · simp only [locgPrefixSecondFactor, locgPrefixConjFactor, h, ↓reduceDIte]
    change (Y ℓ)ᴴ.submatrix _ (finCongr (Matrix.seqModeProdDim_apply_lt n n_hat h)) *
        (S ℓ)ᴴ.submatrix (finCongr (Matrix.seqModeProdDim_apply_lt n n_hat h)) id = _
    rw [Matrix.submatrix_mul_equiv, conjTranspose_mul]
  · simp only [locgPrefixSecondFactor, locgPrefixConjFactor, h, ↓reduceDIte]
    change (1 : Matrix _ _ 𝕜).submatrix _ (finCongr (Matrix.seqModeProdDim_apply_ge n n_hat h)) *
        (1 : Matrix _ _ 𝕜).submatrix (finCongr (Matrix.seqModeProdDim_apply_ge n n_hat h)) id = _
    rw [Matrix.submatrix_mul_equiv, Matrix.one_mul]

/-- Sequential `×₁ ⋯ ×_r` form of the LOCG prefix contraction reuse identity via
`Matrix.seqModeProd`. -/
theorem seqModeProd_locg_prefix_reuse {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜]
    {m : ℕ} {n n_hat k : Fin m → ℕ} (r : ℕ) (hr : r ≤ m)
    (S : FactorTuple 𝕜 n n_hat) (Y : FactorTuple 𝕜 n_hat k)
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) :
    Matrix.seqModeProd (fun ℓ ↦ (S ℓ * Y ℓ)ᴴ) B r hr =
      Matrix.multilinearContract (locgPrefixSecondFactor n r Y)
        (Matrix.seqModeProd (fun ℓ ↦ (S ℓ)ᴴ) B r hr) := by
  have hseq : ∀ {q : Fin m → ℕ} (U : FactorTuple 𝕜 n q) (s : ℕ) (hs : s ≤ m),
      Matrix.seqModeProd (fun ℓ ↦ (U ℓ)ᴴ) B s hs =
        Matrix.multilinearContract (locgPrefixConjFactor s U) B := by
    intro q U s hs; induction s with
    | zero =>
      ext idx; rw [Matrix.seqModeProd_zero, Matrix.castDimTensor_apply]
      conv_lhs => rw [← Matrix.multilinearContract_one (R := 𝕜) B]
      rw [Matrix.multilinearContract_apply, Matrix.multilinearContract_apply]
      refine Finset.sum_congr rfl fun θ _ ↦ congrArg (· * B θ) (Finset.prod_congr rfl fun ℓ _ ↦ ?_)
      simp [locgPrefixConjFactor, Matrix.one_apply, Fin.ext_iff]
    | succ s ih =>
      rw [Matrix.seqModeProd_succ, ih (Nat.le_of_succ_le hs)]; ext idx
      rw [Matrix.castDimTensor_apply, Matrix.modeProd_def,
        Matrix.multilinearContract_multilinearContract, Matrix.multilinearContract_apply,
        Matrix.multilinearContract_apply]
      refine Finset.sum_congr rfl fun θ _ ↦ congrArg (· * B θ) (Finset.prod_congr rfl fun ℓ _ ↦ ?_)
      rw [Matrix.mul_apply]
      by_cases hℓs : ℓ = ⟨s, hs⟩
      · subst hℓs
        have hge : ¬ (⟨s, hs⟩ : Fin m).1 < s := Nat.lt_irrefl s
        have hlt : (⟨s, hs⟩ : Fin m).1 < s + 1 := Nat.lt_succ_self s
        simp only [Matrix.singleModeMatrix_def, Matrix.of_apply, ↓reduceDIte, submatrix_apply,
          id_eq, locgPrefixConjFactor, hge, hlt, Matrix.one_apply]
        let x₀ := Fin.cast (Matrix.seqModeProdDim_apply_ge n q hge).symm (θ ⟨s, hs⟩)
        rw [Finset.sum_eq_single x₀ (fun x _ hx ↦ ?_) (fun h ↦ (h (Finset.mem_univ x₀)).elim)]
        · simp [x₀]
        · have hne : Fin.cast (Matrix.seqModeProdDim_apply_ge n q hge) x ≠ θ ⟨s, hs⟩ :=
            fun heq ↦ hx (Fin.ext (by simpa [x₀] using congrArg Fin.val heq))
          simp [hne]
      · have hval : ℓ.1 ≠ s := fun hv ↦ hℓs (Fin.ext hv)
        simp only [Matrix.singleModeMatrix_def, Matrix.of_apply, hℓs, ↓reduceDIte]
        have hstep := congrFun (Matrix.seqModeProdDim_succ n q hs).symm ℓ
        have hupd := Function.update_of_ne hℓs (q ⟨s, hs⟩) (Matrix.seqModeProdDim n q s)
        let x₀ : Fin (Matrix.seqModeProdDim n q s ℓ) := Fin.cast (hstep.trans hupd) (idx ℓ)
        rw [Finset.sum_eq_single x₀ (fun x _ hx ↦ ?_) (fun h ↦ (h (Finset.mem_univ x₀)).elim)]
        · have hx₀ : (Fin.cast hstep (idx ℓ)).1 = x₀.1 := rfl
          simp only [hx₀, ↓reduceIte, one_mul]
          by_cases hlt : ℓ.1 < s
          · have hlt' : ℓ.1 < s + 1 := Nat.lt_succ_of_lt hlt
            simp [locgPrefixConjFactor, hlt, hlt', x₀]
          · have hlt' : ¬ ℓ.1 < s + 1 :=
              fun h ↦ hlt (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hval)
            simp [locgPrefixConjFactor, hlt, hlt', Matrix.one_apply, Fin.ext_iff, x₀]
        · have hne_val : (idx ℓ).1 ≠ x.1 := fun heq ↦ hx (Fin.ext heq.symm)
          simp only [Fin.val_cast]
          simp [hne_val]
  rw [hseq (fun ℓ ↦ S ℓ * Y ℓ) r hr, hseq S r hr, multilinearContract_locg_prefix_reuse]

end LOCGReduction

/-! ### 2. Reduced Gradient Algebra and Initial Nuclear-Norm / Real-Trace Invariance -/

section LOCGGradientAlgebra

private def splitModeEquiv {m : ℕ} (n : Fin m → ℕ) (ℓ : Fin m) :
    (Fin (n ℓ) × ((j : {j : Fin m // j ≠ ℓ}) → Fin (n j.1))) ≃ ((d : Fin m) → Fin (n d)) where
  toFun p d := if h : d = ℓ then h ▸ p.1 else p.2 ⟨d, h⟩
  invFun idx := (idx ℓ, fun j ↦ idx j.1)
  left_inv p := by
    ext
    · simp
    · rename_i j; simp [j.2]
  right_inv idx := by
    ext d; by_cases h : d = ℓ
    · subst h; simp
    · simp [h]

variable {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m t : ℕ} {n n_hat k : Fin m → ℕ}

/-- Complementary-mode unfolding on `locgReducedTensor B S` equals `(S ℓ)ᴴ` times the
complementary-mode unfolding on `B` at `(S₁ Y₁, …, Sₘ Yₘ)`. -/
theorem complModeUnfold_locgReducedTensor (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜)
    (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (S : FactorTuple 𝕜 n n_hat) (Y : FactorTuple 𝕜 n_hat k) (ℓ : Fin m) (s : Fin t) :
    complModeUnfold (locgReducedTensor B S) b hk Y ℓ s =
      (S ℓ)ᴴ * complModeUnfold B b hk (fun d ↦ S d * Y d) ℓ s := by
  ext a rest; rw [complModeUnfold_apply, Matrix.mul_apply]
  simp only [locgReducedTensor_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  let e := splitModeEquiv n ℓ
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [complModeUnfold_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  have hB : e (i, θ) = fun d ↦ if h : d = ℓ then h ▸ i else θ ⟨d, h⟩ := by
    ext d; simp [e, splitModeEquiv]
  simp_rw [hB, ← mul_assoc]; rw [← Finset.sum_mul]
  refine congrArg (· * B (fun d ↦ if h : d = ℓ then h ▸ i else θ ⟨d, h⟩)) ?_
  have hsplit : ∀ φ : (j : {j : Fin m // j ≠ ℓ}) → Fin (n_hat j.1),
      (∏ j : {j : Fin m // j ≠ ℓ}, star (colBlock (b j.1) (hk j.1) (Y j.1) s (φ j) (rest j))) *
        (∏ d : Fin m, (S d)ᴴ (if h : d = ℓ then h ▸ a else φ ⟨d, h⟩)
          (if h : d = ℓ then h ▸ i else θ ⟨d, h⟩)) =
      (S ℓ)ᴴ a i * ∏ j : {j : Fin m // j ≠ ℓ},
        (star (S j.1 (θ j) (φ j)) *
          star (colBlock (b j.1) (hk j.1) (Y j.1) s (φ j) (rest j))) := fun φ ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ)]
    simp only [↓reduceDIte]
    rw [Finset.prod_subtype (Finset.univ.erase ℓ)
      (fun j ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ j)))]
    · have hprod_pt : ∀ j : {j : Fin m // j ≠ ℓ},
        (fun d : Fin m ↦ (S d)ᴴ (if h : d = ℓ then h ▸ a else φ ⟨d, h⟩)
          (if h : d = ℓ then h ▸ i else θ ⟨d, h⟩)) j.1 =
        star (S j.1 (θ j) (φ j)) := fun ⟨j, hj⟩ ↦ by simp [hj]
      rw [Finset.prod_congr rfl fun j _ ↦ hprod_pt j, ← mul_assoc, mul_comm _ ((S ℓ)ᴴ a i),
        mul_assoc, ← Finset.prod_mul_distrib]
      exact congrArg ((S ℓ)ᴴ a i * ·) (Finset.prod_congr rfl fun _ _ ↦ mul_comm _ _)
  simp_rw [hsplit, ← Finset.mul_sum]; refine congrArg ((S ℓ)ᴴ a i * ·) ?_
  rw [← Fintype.prod_sum (fun (j : {j : Fin m // j ≠ ℓ}) (x : Fin (n_hat j.1)) ↦
    star (S j.1 (θ j) x) * star (colBlock (b j.1) (hk j.1) (Y j.1) s x (rest j)))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [colBlock_apply, Matrix.mul_apply]
  rw [star_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul, mul_comm]

/-- Mode Gram matrix on `locgReducedTensor B S` equals `(S ℓ)ᴴ H_{ℓ s}(S Y) S ℓ`. -/
theorem modeGram_locgReducedTensor (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜)
    (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (S : FactorTuple 𝕜 n n_hat) (Y : FactorTuple 𝕜 n_hat k) (ℓ : Fin m) (s : Fin t) :
    modeGram (locgReducedTensor B S) b hk Y ℓ s =
      (S ℓ)ᴴ * modeGram B b hk (fun d ↦ S d * Y d) ℓ s * S ℓ := by
  rw [modeGram_def, complModeUnfold_locgReducedTensor, conjTranspose_mul,
    conjTranspose_conjTranspose, modeGram_def]
  simp only [Matrix.mul_assoc]

/-- Mode-`ℓ` scaled partial gradient on `locgReducedTensor B S` at `Y` equals
`(S ℓ)ᴴ * ptbdScaledGrad B b hk (fun d ↦ S d * Y d) ℓ`. -/
theorem ptbdScaledGrad_locgReducedTensor (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜)
    (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (S : FactorTuple 𝕜 n n_hat) (Y : FactorTuple 𝕜 n_hat k) (ℓ : Fin m) :
    ptbdScaledGrad (locgReducedTensor B S) b hk Y ℓ =
      (S ℓ)ᴴ * ptbdScaledGrad B b hk (fun d ↦ S d * Y d) ℓ := by
  rw [ptbdScaledGrad_def, ptbdScaledGrad_def, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [modeGram_locgReducedTensor]; simp only [colBlock_def, Matrix.mul_assoc]

end LOCGGradientAlgebra

section LOCGInitInvariance

variable {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ} {n k : Fin m → ℕ}

/-- Multiplying each LOCG basis `S ℓ` on the right by `locgInitFactor 𝕜 (hkn ℓ)` recovers `P`. -/
theorem locg_mul_initFactor_eq {n_hat r_prev : Fin m → ℕ} {P R : FactorTuple 𝕜 n k}
    {W_prev : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (r_prev ℓ)) 𝕜}
    {hkn : ∀ ℓ, k ℓ ≤ n_hat ℓ} {S : FactorTuple 𝕜 n n_hat}
    (hS : ∀ ℓ, IsLOCGBasis (P ℓ) (R ℓ) (W_prev ℓ) (hkn ℓ) (S ℓ)) :
    (fun ℓ ↦ S ℓ * locgInitFactor 𝕜 (hkn ℓ)) = P :=
  funext fun ℓ ↦ (hS ℓ).mul_locgInitFactor

/-- At `Y₀ = fun d ↦ locgInitFactor 𝕜 (hkn d)`, the reduced gradient equals
`(S ℓ)ᴴ * ptbdScaledGrad B b hk P ℓ`. -/
theorem ptbdScaledGrad_locgReducedTensor_init {n_hat r_prev : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    {P R : FactorTuple 𝕜 n k}
    {W_prev : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (r_prev ℓ)) 𝕜}
    {hkn : ∀ ℓ, k ℓ ≤ n_hat ℓ} {S : FactorTuple 𝕜 n n_hat}
    (hS : ∀ ℓ, IsLOCGBasis (P ℓ) (R ℓ) (W_prev ℓ) (hkn ℓ) (S ℓ)) (ℓ : Fin m) :
    ptbdScaledGrad (locgReducedTensor B S) b hk (fun d ↦ locgInitFactor 𝕜 (hkn d)) ℓ =
      (S ℓ)ᴴ * ptbdScaledGrad B b hk P ℓ := by
  rw [ptbdScaledGrad_locgReducedTensor, locg_mul_initFactor_eq hS]

/-- When `S_ℓ` is an LOCG basis for `[P ℓ, ptbdResidual B b hk P ℓ, W_prev]`, the full gradient
`ptbdScaledGrad B b hk P ℓ` has column space contained in `range S_ℓ`. -/
theorem range_ptbdScaledGrad_le_of_isLOCGBasis {r_prev n_hat : ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (P : FactorTuple 𝕜 n k) (ℓ : Fin m)
    {W_prev : Matrix (Fin (n ℓ)) (Fin r_prev) 𝕜} {hkn : k ℓ ≤ n_hat}
    {S_ℓ : Matrix (Fin (n ℓ)) (Fin n_hat) 𝕜}
    (hS : IsLOCGBasis (P ℓ) (ptbdResidual B b hk P ℓ) W_prev hkn S_ℓ) :
    LinearMap.range (ptbdScaledGrad B b hk P ℓ).toEuclideanLin ≤
      LinearMap.range S_ℓ.toEuclideanLin := by
  rw [hS.range_eq]; rintro _ ⟨z, rfl⟩
  have hdecomp : ptbdScaledGrad B b hk P ℓ =
      P ℓ * symMatrix ((P ℓ)ᴴ * ptbdScaledGrad B b hk P ℓ) + ptbdResidual B b hk P ℓ := by
    rw [ptbdResidual_def, add_sub_cancel]
  have happly : (ptbdScaledGrad B b hk P ℓ).toEuclideanLin z =
      (P ℓ).toEuclideanLin ((symMatrix ((P ℓ)ᴴ * ptbdScaledGrad B b hk P ℓ)).toEuclideanLin z) +
        (ptbdResidual B b hk P ℓ).toEuclideanLin z := by
    conv_lhs => rw [hdecomp]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [happly]
  exact Submodule.mem_sup_left (Submodule.add_mem_sup
    (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _))

/-- Exact reconstruction `S_ℓ * (S_ℓᴴ * ptbdScaledGrad B b hk P ℓ) = ptbdScaledGrad B b hk P ℓ`. -/
theorem mul_conjTranspose_mul_ptbdScaledGrad_of_isLOCGBasis {r_prev n_hat : ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (P : FactorTuple 𝕜 n k) (ℓ : Fin m)
    {W_prev : Matrix (Fin (n ℓ)) (Fin r_prev) 𝕜} {hkn : k ℓ ≤ n_hat}
    {S_ℓ : Matrix (Fin (n ℓ)) (Fin n_hat) 𝕜}
    (hS : IsLOCGBasis (P ℓ) (ptbdResidual B b hk P ℓ) W_prev hkn S_ℓ) :
    S_ℓ * (S_ℓᴴ * ptbdScaledGrad B b hk P ℓ) = ptbdScaledGrad B b hk P ℓ :=
  mul_conjTranspose_mul_eq_of_range_le hS.isUnitaryCols
    (range_ptbdScaledGrad_le_of_isLOCGBasis B b hk P ℓ hS)

/-- Nuclear-norm invariance at the initial LOCG factor: `‖ℋ̃_ℓ^{(0)}‖_1 = ‖ℋ_ℓ(P)‖_1`. -/
theorem schattenNorm_one_ptbdScaledGrad_locgInit {n_hat r_prev : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (P : FactorTuple 𝕜 n k)
    {W_prev : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (r_prev ℓ)) 𝕜}
    {hkn : ∀ ℓ, k ℓ ≤ n_hat ℓ} {S : FactorTuple 𝕜 n n_hat}
    (hS : ∀ ℓ, IsLOCGBasis (P ℓ) (ptbdResidual B b hk P ℓ) (W_prev ℓ) (hkn ℓ) (S ℓ))
    (ℓ : Fin m) :
    Matrix.schattenNorm 1
        (ptbdScaledGrad (locgReducedTensor B S) b hk (fun d ↦ locgInitFactor 𝕜 (hkn d)) ℓ) =
      Matrix.schattenNorm 1 (ptbdScaledGrad B b hk P ℓ) := by
  rw [ptbdScaledGrad_locgReducedTensor_init B b hk hS ℓ]
  have hrec := mul_conjTranspose_mul_ptbdScaledGrad_of_isLOCGBasis B b hk P ℓ (hS ℓ)
  have hsv := (hS ℓ).isUnitaryCols.singularValues_mul ((S ℓ)ᴴ * ptbdScaledGrad B b hk P ℓ)
  rw [hrec] at hsv; rw [Matrix.schattenNorm_one, Matrix.schattenNorm_one, hsv]

/-- Exact `k_ℓ × k_ℓ` Gram product invariance `(Y₀ ℓ)ᴴ * ℋ̃_ℓ(Y₀) = (P ℓ)ᴴ * ℋ_ℓ(P)`. -/
theorem conjTranspose_mul_ptbdScaledGrad_locgInit {n_hat r_prev : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (P : FactorTuple 𝕜 n k)
    {W_prev : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (r_prev ℓ)) 𝕜}
    {hkn : ∀ ℓ, k ℓ ≤ n_hat ℓ} {S : FactorTuple 𝕜 n n_hat}
    (hS : ∀ ℓ, IsLOCGBasis (P ℓ) (ptbdResidual B b hk P ℓ) (W_prev ℓ) (hkn ℓ) (S ℓ))
    (ℓ : Fin m) :
    (locgInitFactor 𝕜 (hkn ℓ))ᴴ *
        ptbdScaledGrad (locgReducedTensor B S) b hk (fun d ↦ locgInitFactor 𝕜 (hkn d)) ℓ =
      (P ℓ)ᴴ * ptbdScaledGrad B b hk P ℓ := by
  rw [ptbdScaledGrad_locgReducedTensor_init B b hk hS ℓ, ← Matrix.mul_assoc,
    ← conjTranspose_mul, (hS ℓ).mul_locgInitFactor]

/-- Real-trace invariance at `Y₀`: `re tr((Y₀ ℓ)ᴴ ℋ̃_ℓ(Y₀)) = re tr((P ℓ)ᴴ ℋ_ℓ(P))`. -/
theorem re_trace_ptbdScaledGrad_locgInit {n_hat r_prev : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (P : FactorTuple 𝕜 n k)
    {W_prev : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (r_prev ℓ)) 𝕜}
    {hkn : ∀ ℓ, k ℓ ≤ n_hat ℓ} {S : FactorTuple 𝕜 n n_hat}
    (hS : ∀ ℓ, IsLOCGBasis (P ℓ) (ptbdResidual B b hk P ℓ) (W_prev ℓ) (hkn ℓ) (S ℓ))
    (ℓ : Fin m) :
    RCLike.re ((locgInitFactor 𝕜 (hkn ℓ))ᴴ *
        ptbdScaledGrad (locgReducedTensor B S) b hk
          (fun d ↦ locgInitFactor 𝕜 (hkn d)) ℓ).trace =
      RCLike.re ((P ℓ)ᴴ * ptbdScaledGrad B b hk P ℓ).trace := by
  rw [conjTranspose_mul_ptbdScaledGrad_locgInit B b hk P hS ℓ]

end LOCGInitInvariance

end Papers.arxiv_2605_12932
