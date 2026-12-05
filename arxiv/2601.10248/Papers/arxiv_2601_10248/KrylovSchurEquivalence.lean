module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grigori, Daniel Kressner, Nian Shao,
   Igor Simunec, "Restoring Similarity in Randomized Krylov Methods with Applications to
   Eigenvalue Problems and Matrix Functions", arXiv:2601.10248,
   https://arxiv.org/abs/2601.10248, DOI: https://doi.org/10.1137/26m1841641. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10248.KrylovExpansion
public import Papers.arxiv_2601_10248.OrderedSchurCompression

/-!
# Exact-Arithmetic Equivalence of Randomized and Standard Krylov–Schur (`arXiv:2601.10248`)

This module formalizes Subsection 3.2.1 (`eigenvalue.tex`,
lines 157–266) of *Restoring Similarity in Randomized Krylov Methods with Applications to
Eigenvalue Problems and Matrix Functions* (`arXiv:2601.10248`), including Lemma 3.1, Figure
`\label{fig:aKD}`, `\eqref{eq:krylovequivalence}`, footnote 2, and
the multi-cycle restart induction:

1. **Equivalence of Krylov decompositions (`AreEquivalentKrylovDecomps`)**: defines
   `\eqref{eq:krylovequivalence}` (`range Q₁ = range Q₂ ∧ span {q₁} = span {q₂}`), proves it is
   an equivalence relation implying Stewart's weaker subspace equivalence (footnote 2), extracts a
   unimodular proportionality scalar `‖α‖ = 1` when both trailing vectors have unit norm, and
   proves unitary similarity and identical Ritz values between equivalent orthonormal Krylov
   decompositions.
2. **Upper-triangular Sylvester uniqueness and invariant-subspace identification**: proves that
   `A * X = X * B` implies `X = 0` whenever upper-triangular `A, B` have disjoint diagonal
   entries (`eq_zero_of_mul_eq_mul_of_isUpperTriangular`), characterizes the roots of an
   upper-triangular characteristic polynomial (`isRoot_charpoly_iff_exists_diag_eq`), and proves
   the compressed-subspace identity `Q_std * V_tilde_ℓ = (U * V_ℓ) * T` with `IsUnit T`
   (`exists_unit_compressed_basis_eq`).
3. **Lemma 3.1 — one-cycle and generalized-cycle equivalence**: proves that
   one cycle of standard Krylov–Schur applied to the associated orthonormal Krylov decomposition
   `\eqref{eq:aKDold}` (or to any orthonormal Krylov decomposition equivalent to it, as noted at
   `eigenvalue.tex:262-265`) and one cycle of Algorithm 2 produce equivalent Krylov
   decompositions `\eqref{eq:krylovequivalence}`, equal Krylov subspaces, unimodularly
   proportional unit residual vectors, similar projected matrices, identical characteristic
   polynomials, and identical Ritz values (`one_cycle_krylovSchur_equivalence_of_equivalent`,
   `lemma_aKD`).
4. **Initial-cycle and multi-cycle equivalence**: proves that starting from the same initial
   vector `v₀`, both methods begin with equivalent Krylov decompositions
   (`initial_cycle_equivalence_of_same_start`) and remain equivalent with identical Krylov
   subspaces and Ritz values after every cycle `t : ℕ` (`multi_cycle_krylovSchur_equivalence`).
5. **Concrete joint non-vacuity witness**: a `Fin 3` (`m = 2`, `ℓ = 1`) realization over `ℂ` with
   non-orthonormal `U_old` and `U_new`, disjoint wanted/unwanted Ritz values (`1 ≠ 2`), and a
   nontrivial similarity correction (`H_hat_new ≠ H_new`, `H_new.charpoly ≠ G_tilde_m.charpoly`,
   `H_hat_new.charpoly = G_tilde_m.charpoly`) satisfying all hypotheses of `lemma_aKD`.

## Main declarations

- `Papers.arxiv_2601_10248.AreEquivalentKrylovDecomps`,
  `Papers.arxiv_2601_10248.AreEquivalentKrylovDecomps.sup_span_eq`,
  `Papers.arxiv_2601_10248.AreEquivalentKrylovDecomps.exists_unit_scalar_mul`,
  `Papers.arxiv_2601_10248.AreEquivalentKrylovDecomps.similarity_of_isOrthonormalKrylovDecomp`.
- `Papers.arxiv_2601_10248.eq_zero_of_mul_eq_mul_of_isUpperTriangular`,
  `Papers.arxiv_2601_10248.isRoot_charpoly_iff_exists_diag_eq`,
  `Papers.arxiv_2601_10248.exists_unit_compressed_basis_eq`.
- `Papers.arxiv_2601_10248.one_cycle_krylovSchur_equivalence_of_equivalent`,
  `Papers.arxiv_2601_10248.lemma_aKD`,
  `Papers.arxiv_2601_10248.initial_cycle_equivalence_of_same_start`,
  `Papers.arxiv_2601_10248.IsKrylovSchurCycleStep`,
  `Papers.arxiv_2601_10248.multi_cycle_krylovSchur_equivalence`,
  `Papers.arxiv_2601_10248.lemma_aKD_nonvacuity_witness_fin_three`.

## Source correspondence

- `eigenvalue.tex`, Section `\label{sec:eigenvalue}`,
  Subsection 3.2.1 (lines 157–266):
  - `\eqref{eq:krylovequivalence}` and footnote 2: `AreEquivalentKrylovDecomps`,
    `AreEquivalentKrylovDecomps.sup_span_eq`,
    `AreEquivalentKrylovDecomps.exists_unit_scalar_mul`.
  - Lemma `\label{thm:aKD}` and Figure `\label{fig:aKD}` (`\eqref{eq:aKDold}`,
    `\eqref{eq:aKDnew}`, `\eqref{eq:KDnew}`): `exists_unit_compressed_basis_eq`,
    `one_cycle_krylovSchur_equivalence_of_equivalent`, `lemma_aKD`.
  - Multi-cycle equivalence discussion (lines 262–265):
    `initial_cycle_equivalence_of_same_start`, `IsKrylovSchurCycleStep`,
    `multi_cycle_krylovSchur_equivalence`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder
open Polynomial

namespace Papers.arxiv_2601_10248

/-! ### 1. Equivalence of Krylov decompositions (`\eqref{eq:krylovequivalence}`) -/

section Equivalence

variable {𝕜 n : Type*} [RCLike 𝕜]

/-- **Equivalence of Krylov decompositions**: two order-`m` Krylov decompositions with bases
`Q₁, Q₂ : Matrix n (Fin m) 𝕜` and trailing vectors `q₁, q₂ : EuclideanSpace 𝕜 n` are equivalent if
`range(Q₁) = range(Q₂)` and `span {q₁} = span {q₂}`. -/
def AreEquivalentKrylovDecomps {m : ℕ} (Q₁ : Matrix n (Fin m) 𝕜) (q₁ : EuclideanSpace 𝕜 n)
    (Q₂ : Matrix n (Fin m) 𝕜) (q₂ : EuclideanSpace 𝕜 n) : Prop :=
  LinearMap.range Q₁.toEuclideanLin = LinearMap.range Q₂.toEuclideanLin ∧
    Submodule.span 𝕜 {q₁} = Submodule.span 𝕜 {q₂}

/-- Definitional expansion of `AreEquivalentKrylovDecomps`. -/
theorem areEquivalentKrylovDecomps_def {m : ℕ} (Q₁ : Matrix n (Fin m) 𝕜)
    (q₁ : EuclideanSpace 𝕜 n) (Q₂ : Matrix n (Fin m) 𝕜) (q₂ : EuclideanSpace 𝕜 n) :
    AreEquivalentKrylovDecomps Q₁ q₁ Q₂ q₂ ↔
      LinearMap.range Q₁.toEuclideanLin = LinearMap.range Q₂.toEuclideanLin ∧
        Submodule.span 𝕜 {q₁} = Submodule.span 𝕜 {q₂} := Iff.rfl

/-- Simplification characterization of `AreEquivalentKrylovDecomps`. -/
@[simp, grind =]
theorem areEquivalentKrylovDecomps_iff {m : ℕ} {Q₁ : Matrix n (Fin m) 𝕜}
    {q₁ : EuclideanSpace 𝕜 n} {Q₂ : Matrix n (Fin m) 𝕜} {q₂ : EuclideanSpace 𝕜 n} :
    AreEquivalentKrylovDecomps Q₁ q₁ Q₂ q₂ ↔
      LinearMap.range Q₁.toEuclideanLin = LinearMap.range Q₂.toEuclideanLin ∧
        Submodule.span 𝕜 {q₁} = Submodule.span 𝕜 {q₂} := Iff.rfl

/-- Reflexivity of `AreEquivalentKrylovDecomps`. -/
theorem AreEquivalentKrylovDecomps.refl {m : ℕ} (Q : Matrix n (Fin m) 𝕜)
    (q : EuclideanSpace 𝕜 n) : AreEquivalentKrylovDecomps Q q Q q :=
  ⟨rfl, rfl⟩

/-- Symmetry of `AreEquivalentKrylovDecomps`. -/
theorem AreEquivalentKrylovDecomps.symm {m : ℕ} {Q₁ Q₂ : Matrix n (Fin m) 𝕜}
    {q₁ q₂ : EuclideanSpace 𝕜 n} (h : AreEquivalentKrylovDecomps Q₁ q₁ Q₂ q₂) :
    AreEquivalentKrylovDecomps Q₂ q₂ Q₁ q₁ :=
  ⟨h.1.symm, h.2.symm⟩

/-- Transitivity of `AreEquivalentKrylovDecomps`. -/
theorem AreEquivalentKrylovDecomps.trans {m : ℕ} {Q₁ Q₂ Q₃ : Matrix n (Fin m) 𝕜}
    {q₁ q₂ q₃ : EuclideanSpace 𝕜 n} (h₁₂ : AreEquivalentKrylovDecomps Q₁ q₁ Q₂ q₂)
    (h₂₃ : AreEquivalentKrylovDecomps Q₂ q₂ Q₃ q₃) :
    AreEquivalentKrylovDecomps Q₁ q₁ Q₃ q₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩

/-- Implication to Stewart's weaker subspace equivalence: `AreEquivalentKrylovDecomps Q₁ q₁ Q₂ q₂`
implies `range(Q₁) ⊔ span {q₁} = range(Q₂) ⊔ span {q₂}`. -/
theorem AreEquivalentKrylovDecomps.sup_span_eq {m : ℕ} {Q₁ Q₂ : Matrix n (Fin m) 𝕜}
    {q₁ q₂ : EuclideanSpace 𝕜 n} (h : AreEquivalentKrylovDecomps Q₁ q₁ Q₂ q₂) :
    LinearMap.range Q₁.toEuclideanLin ⊔ Submodule.span 𝕜 {q₁} =
      LinearMap.range Q₂.toEuclideanLin ⊔ Submodule.span 𝕜 {q₂} := by
  rw [h.1, h.2]

/-- If `span {q₁} = span {q₂}` and both vectors have unit norm, then `q₁ = α • q₂` for some
unimodular scalar `α : 𝕜` (`‖α‖ = 1`). -/
theorem AreEquivalentKrylovDecomps.exists_unit_scalar_mul [Fintype n] {m : ℕ}
    {Q₁ Q₂ : Matrix n (Fin m) 𝕜} {q₁ q₂ : EuclideanSpace 𝕜 n}
    (h : AreEquivalentKrylovDecomps Q₁ q₁ Q₂ q₂) (hq₁ : ‖q₁‖ = 1) (hq₂ : ‖q₂‖ = 1) :
    ∃ α : 𝕜, ‖α‖ = 1 ∧ q₁ = α • q₂ := by
  have hmem : q₁ ∈ Submodule.span 𝕜 {q₂} := h.2 ▸ Submodule.mem_span_singleton_self q₁
  rcases Submodule.mem_span_singleton.mp hmem with ⟨α, hα⟩
  refine ⟨α, ?_, hα.symm⟩
  have hnorm := congrArg norm hα
  rw [norm_smul, hq₁, hq₂, mul_one] at hnorm
  exact hnorm

private lemma hasEigenvalue_conj_toEuclideanLin_iff {k : ℕ} {R H : Matrix (Fin k) (Fin k) 𝕜}
    (hR : IsUnit R) (μ : 𝕜) :
    Module.End.HasEigenvalue (R * H * R⁻¹).toEuclideanLin μ ↔
      Module.End.HasEigenvalue H.toEuclideanLin μ := by
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  constructor <;> intro hμ <;> obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector <;>
    rw [Module.End.mem_eigenspace_iff] at hv_eig
  · refine Module.End.hasEigenvalue_of_hasEigenvector (x := R⁻¹.toEuclideanLin v)
      ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun hw0 ↦ hv_ne ?_⟩
    · apply WithLp.ofLp_injective 2
      have hv' : (R * H * R⁻¹) *ᵥ v.ofLp = μ • v.ofLp := congrArg WithLp.ofLp hv_eig
      change H *ᵥ (R⁻¹ *ᵥ v.ofLp) = μ • (R⁻¹ *ᵥ v.ofLp)
      calc H *ᵥ (R⁻¹ *ᵥ v.ofLp) = (1 * (H * R⁻¹)) *ᵥ v.ofLp := by
            rw [Matrix.one_mul, Matrix.mulVec_mulVec]
        _ = (R⁻¹ * R * (H * R⁻¹)) *ᵥ v.ofLp := by rw [Matrix.nonsing_inv_mul R hdet]
        _ = (R⁻¹ * (R * H * R⁻¹)) *ᵥ v.ofLp := by simp only [Matrix.mul_assoc]
        _ = R⁻¹ *ᵥ ((R * H * R⁻¹) *ᵥ v.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = R⁻¹ *ᵥ (μ • v.ofLp) := by rw [hv']
        _ = μ • (R⁻¹ *ᵥ v.ofLp) := Matrix.mulVec_smul _ _ _
    · apply WithLp.ofLp_injective 2
      have hw' : R⁻¹ *ᵥ v.ofLp = 0 := congrArg WithLp.ofLp hw0
      change v.ofLp = 0
      calc v.ofLp = R *ᵥ (R⁻¹ *ᵥ v.ofLp) := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hdet, Matrix.one_mulVec]
        _ = 0 := by rw [hw', Matrix.mulVec_zero]
  · refine Module.End.hasEigenvalue_of_hasEigenvector (x := R.toEuclideanLin v)
      ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun hw0 ↦ hv_ne ?_⟩
    · apply WithLp.ofLp_injective 2
      have hv' : H *ᵥ v.ofLp = μ • v.ofLp := congrArg WithLp.ofLp hv_eig
      change (R * H * R⁻¹) *ᵥ (R *ᵥ v.ofLp) = μ • (R *ᵥ v.ofLp)
      calc (R * H * R⁻¹) *ᵥ (R *ᵥ v.ofLp) = ((R * H * R⁻¹) * R) *ᵥ v.ofLp :=
            Matrix.mulVec_mulVec _ _ _
        _ = (R * H) *ᵥ v.ofLp := by
            rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul R hdet, Matrix.mul_one]
        _ = R *ᵥ (H *ᵥ v.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = R *ᵥ (μ • v.ofLp) := by rw [hv']
        _ = μ • (R *ᵥ v.ofLp) := Matrix.mulVec_smul _ _ _
    · apply WithLp.ofLp_injective 2
      have hw' : R *ᵥ v.ofLp = 0 := congrArg WithLp.ofLp hw0
      change v.ofLp = 0
      calc v.ofLp = R⁻¹ *ᵥ (R *ᵥ v.ofLp) := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hdet, Matrix.one_mulVec]
        _ = 0 := by rw [hw', Matrix.mulVec_zero]

/-- Equivalent orthonormal Krylov decompositions have unitarily similar projected matrices,
equal characteristic polynomials, and identical Ritz values. -/
theorem AreEquivalentKrylovDecomps.similarity_of_isOrthonormalKrylovDecomp [Fintype n] {m : ℕ}
    {A : Matrix n n 𝕜} {Q₁ Q₂ : Matrix n (Fin m) 𝕜} {G₁ G₂ : Matrix (Fin m) (Fin m) 𝕜}
    {q₁ q₂ : EuclideanSpace 𝕜 n} {c₁ c₂ : Fin m → 𝕜}
    (hQ₁ : IsOrthonormalKrylovDecomp A Q₁ G₁ q₁ c₁)
    (hQ₂ : IsOrthonormalKrylovDecomp A Q₂ G₂ q₂ c₂)
    (heq : AreEquivalentKrylovDecomps Q₁ q₁ Q₂ q₂) :
    let W : Matrix (Fin m) (Fin m) 𝕜 := Q₁ᴴ * Q₂
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ G₁ = W * G₂ * Wᴴ ∧ G₁.charpoly = G₂.charpoly ∧
      (∀ μ : 𝕜, Module.End.HasEigenvalue G₁.toEuclideanLin μ ↔
        Module.End.HasEigenvalue G₂.toEuclideanLin μ) := by
  intro W
  have hQ₁_orth := (isOrthonormalKrylovDecomp_iff).mp hQ₁ |>.1
  have hQ₂_orth := (isOrthonormalKrylovDecomp_iff).mp hQ₂ |>.1
  have hQ₂_eq : Q₂ = Q₁ * W := eq_mul_conjTranspose_mul_of_range_eq hQ₁_orth heq.1
  have hWW : Wᴴ * W = 1 := by
    calc Wᴴ * W = Wᴴ * (Q₁ᴴ * Q₁) * W := by rw [hQ₁_orth, Matrix.mul_one]
      _ = (Q₁ * W)ᴴ * (Q₁ * W) := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [← hQ₂_eq, hQ₂_orth]
  have hWWh : W * Wᴴ = 1 := mul_eq_one_comm.mp hWW
  have hW_inv : W⁻¹ = Wᴴ := Matrix.inv_eq_right_inv hWWh
  have hW_unit : IsUnit W := isUnit_iff_exists_inv.mpr ⟨Wᴴ, hWWh⟩
  have hsim_inv : G₁ = W * G₂ * W⁻¹ :=
    (hQ₁.eq_conj_of_isOrthKrylovDecomp_of_range_eq hQ₂.isOrthKrylovDecomp heq.1).2
  have hsim : G₁ = W * G₂ * Wᴴ := by rwa [hW_inv] at hsim_inv
  have hchar : G₁.charpoly = G₂.charpoly := by
    rw [hsim_inv, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul W ((Matrix.isUnit_iff_isUnit_det W).mp hW_unit), Matrix.one_mul]
  refine ⟨hWW, hWWh, hsim, hchar, fun μ ↦ ?_⟩
  rw [hsim_inv]
  exact hasEigenvalue_conj_toEuclideanLin_iff hW_unit μ

end Equivalence

/-! ### 2. Upper-triangular Sylvester uniqueness and invariant-subspace identification -/

section InvariantSubspace

/-- **Upper-triangular homogeneous Sylvester uniqueness**: if `A : Matrix (Fin p) (Fin p) 𝕜`
and `B : Matrix (Fin q) (Fin q) 𝕜` are upper triangular with disjoint diagonal entries
(`∀ i j, A i i ≠ B j j`), then `A * X = X * B` forces `X = 0`. -/
theorem eq_zero_of_mul_eq_mul_of_isUpperTriangular {𝕜 : Type*} [Field 𝕜] {p q : ℕ}
    {A : Matrix (Fin p) (Fin p) 𝕜} {B : Matrix (Fin q) (Fin q) 𝕜} {X : Matrix (Fin p) (Fin q) 𝕜}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular)
    (hdisj : ∀ (i : Fin p) (j : Fin q), A i i ≠ B j j)
    (hX : A * X = X * B) : X = 0 := by
  have hentry : ∀ (jval : ℕ) (j : Fin q), j.val ≤ jval →
      ∀ (k : ℕ) (i : Fin p), p - 1 - i.val ≤ k → X i j = 0 := by
    intro jval
    induction jval with
    | zero =>
      intro j hj0 k
      induction k with
      | zero =>
        intro i hi
        have h_entry := congr_fun (congr_fun hX i) j
        rw [Matrix.mul_apply, Matrix.mul_apply] at h_entry
        have hlhs : ∑ r : Fin p, A i r * X r j = A i i * X i j := by
          refine Finset.sum_eq_single i (fun r _ hri ↦ ?_)
            (fun hnot ↦ absurd (Finset.mem_univ i) hnot)
          have hr_lt : r < i := by
            rcases lt_or_gt_of_ne hri with hlt | hgt
            · exact hlt
            · exfalso; have := r.isLt; have := i.isLt; have : i.val < r.val := hgt; omega
          rw [hA hr_lt, zero_mul]
        have hrhs : ∑ s : Fin q, X i s * B s j = X i j * B j j := by
          refine Finset.sum_eq_single j (fun s _ hsj ↦ ?_)
            (fun hnot ↦ absurd (Finset.mem_univ j) hnot)
          have hs_gt : j < s := by
            rcases lt_or_gt_of_ne hsj with hlt | hgt
            · exfalso; have : s.val < j.val := hlt; omega
            · exact hgt
          rw [hB hs_gt, mul_zero]
        rw [hlhs, hrhs] at h_entry
        have hsub : (A i i - B j j) * X i j = 0 := by linear_combination h_entry
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hdisj i j))
      | succ k ihk =>
        intro i hi
        have h_entry := congr_fun (congr_fun hX i) j
        rw [Matrix.mul_apply, Matrix.mul_apply] at h_entry
        have hlhs : ∑ r : Fin p, A i r * X r j = A i i * X i j := by
          refine Finset.sum_eq_single i (fun r _ hri ↦ ?_)
            (fun hnot ↦ absurd (Finset.mem_univ i) hnot)
          rcases lt_or_gt_of_ne hri with hlt | hgt
          · rw [hA hlt, zero_mul]
          · have : i.val < r.val := hgt
            have := r.isLt
            rw [ihk r (by omega), mul_zero]
        have hrhs : ∑ s : Fin q, X i s * B s j = X i j * B j j := by
          refine Finset.sum_eq_single j (fun s _ hsj ↦ ?_)
            (fun hnot ↦ absurd (Finset.mem_univ j) hnot)
          have hs_gt : j < s := by
            rcases lt_or_gt_of_ne hsj with hlt | hgt
            · exfalso; have : s.val < j.val := hlt; omega
            · exact hgt
          rw [hB hs_gt, mul_zero]
        rw [hlhs, hrhs] at h_entry
        have hsub : (A i i - B j j) * X i j = 0 := by linear_combination h_entry
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hdisj i j))
    | succ jval ihj =>
      intro j hj k
      induction k with
      | zero =>
        intro i hi
        have h_entry := congr_fun (congr_fun hX i) j
        rw [Matrix.mul_apply, Matrix.mul_apply] at h_entry
        have hlhs : ∑ r : Fin p, A i r * X r j = A i i * X i j := by
          refine Finset.sum_eq_single i (fun r _ hri ↦ ?_)
            (fun hnot ↦ absurd (Finset.mem_univ i) hnot)
          have hr_lt : r < i := by
            rcases lt_or_gt_of_ne hri with hlt | hgt
            · exact hlt
            · exfalso; have := r.isLt; have := i.isLt; have : i.val < r.val := hgt; omega
          rw [hA hr_lt, zero_mul]
        have hrhs : ∑ s : Fin q, X i s * B s j = X i j * B j j := by
          refine Finset.sum_eq_single j (fun s _ hsj ↦ ?_)
            (fun hnot ↦ absurd (Finset.mem_univ j) hnot)
          rcases lt_or_gt_of_ne hsj with hlt | hgt
          · have : s.val < j.val := hlt
            rw [ihj s (by omega) 0 i hi, zero_mul]
          · rw [hB hgt, mul_zero]
        rw [hlhs, hrhs] at h_entry
        have hsub : (A i i - B j j) * X i j = 0 := by linear_combination h_entry
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hdisj i j))
      | succ k ihk =>
        intro i hi
        have h_entry := congr_fun (congr_fun hX i) j
        rw [Matrix.mul_apply, Matrix.mul_apply] at h_entry
        have hlhs : ∑ r : Fin p, A i r * X r j = A i i * X i j := by
          refine Finset.sum_eq_single i (fun r _ hri ↦ ?_)
            (fun hnot ↦ absurd (Finset.mem_univ i) hnot)
          rcases lt_or_gt_of_ne hri with hlt | hgt
          · rw [hA hlt, zero_mul]
          · have : i.val < r.val := hgt
            have := r.isLt
            rw [ihk r (by omega), mul_zero]
        have hrhs : ∑ s : Fin q, X i s * B s j = X i j * B j j := by
          refine Finset.sum_eq_single j (fun s _ hsj ↦ ?_)
            (fun hnot ↦ absurd (Finset.mem_univ j) hnot)
          rcases lt_or_gt_of_ne hsj with hlt | hgt
          · have : s.val < j.val := hlt
            rw [ihj s (by omega) (k + 1) i hi, zero_mul]
          · rw [hB hgt, mul_zero]
        rw [hlhs, hrhs] at h_entry
        have hsub : (A i i - B j j) * X i j = 0 := by linear_combination h_entry
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hdisj i j))
  ext i j
  exact hentry j.val j le_rfl (p - 1 - i.val) i le_rfl

/-- Characteristic polynomial of an upper-triangular matrix over a commutative ring equals
`∏ i, (X - C (S i i))`. -/
theorem charpoly_of_isUpperTriangular {R : Type*} [CommRing R] {k : ℕ}
    {S : Matrix (Fin k) (Fin k) R} (hS : S.IsUpperTriangular) :
    S.charpoly = ∏ i : Fin k, (Polynomial.X - Polynomial.C (S i i)) := by
  have hcharmat : (Matrix.charmatrix S).IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    simp [Matrix.charmatrix, Matrix.diagonal_apply_ne _ hne, hS hij]
  rw [Matrix.charpoly, Matrix.det_of_isUpperTriangular hcharmat]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [Matrix.charmatrix]

/-- Over a field, `μ` is a root of the characteristic polynomial of an upper-triangular matrix
`S` if and only if `μ` equals some diagonal entry `S i i`. -/
theorem isRoot_charpoly_iff_exists_diag_eq {𝕜 : Type*} [Field 𝕜] {k : ℕ}
    {S : Matrix (Fin k) (Fin k) 𝕜} (hS : S.IsUpperTriangular) (μ : 𝕜) :
    S.charpoly.IsRoot μ ↔ ∃ i : Fin k, S i i = μ := by
  rw [Polynomial.IsRoot.def, charpoly_of_isUpperTriangular hS, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

/-- **Compressed invariant-subspace uniqueness**: given an order-`m` orthogonal-residual Krylov
decomposition `IsOrthKrylovDecomp A U_old H_hat_old u_hat_old c_old`, an ordered Schur partition of
`H_hat_old` whose wanted and unwanted blocks `S_ℓ` and `S_⊥` have disjoint eigenvalues, an
orthonormal Krylov decomposition
`IsOrthonormalKrylovDecomp A Q_std_old G_std_old q_std_old c_std_old` with
`range Q_std_old = range U_old`, and a partial Schur decomposition `G_std_old * V_tilde_ℓ =
V_tilde_ℓ * S_tilde_ℓ` (`V_tilde_ℓ` full column rank, `S_tilde_ℓ` upper triangular, every
eigenvalue of `S_tilde_ℓ` an eigenvalue of `S_ℓ`), there exists an invertible matrix `T` such that
`(Q_std_oldᴴ * U_old)⁻¹ * V_tilde_ℓ = V_ℓ * T`, `Q_std_old * V_tilde_ℓ = (U_old * V_ℓ) * T`, and
`range(Q_std_old * V_tilde_ℓ) = range(U_old * V_ℓ)`. -/
theorem exists_unit_compressed_basis_eq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] {m ℓ : ℕ}
    {A : Matrix n n 𝕜} {U_old Q_std_old : Matrix n (Fin m) 𝕜}
    {H_hat_old G_std_old : Matrix (Fin m) (Fin m) 𝕜}
    {u_hat_old q_std_old : EuclideanSpace 𝕜 n} {c_old c_std_old : Fin m → 𝕜}
    (hOld : IsOrthKrylovDecomp A U_old H_hat_old u_hat_old c_old)
    (hStdOld : IsOrthonormalKrylovDecomp A Q_std_old G_std_old q_std_old c_std_old)
    (hrange_old : LinearMap.range Q_std_old.toEuclideanLin = LinearMap.range U_old.toEuclideanLin)
    {V_ℓ : Matrix (Fin m) (Fin ℓ) 𝕜} {V_perp : Matrix (Fin m) (Fin (m - ℓ)) 𝕜}
    {S_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜} {S_ℓperp : Matrix (Fin ℓ) (Fin (m - ℓ)) 𝕜}
    {S_perp : Matrix (Fin (m - ℓ)) (Fin (m - ℓ)) 𝕜}
    (hschur : IsOrderedSchurPartition H_hat_old V_ℓ V_perp S_ℓ S_ℓperp S_perp)
    (hdisj : ∀ μ : 𝕜, S_ℓ.charpoly.IsRoot μ → ¬ S_perp.charpoly.IsRoot μ)
    {V_tilde_ℓ : Matrix (Fin m) (Fin ℓ) 𝕜} {S_tilde_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜}
    (hV_tilde_inj : Function.Injective V_tilde_ℓ.mulVec)
    (hS_tilde_tri : S_tilde_ℓ.IsUpperTriangular)
    (hGV_tilde : G_std_old * V_tilde_ℓ = V_tilde_ℓ * S_tilde_ℓ)
    (heig_sub : ∀ μ : 𝕜, S_tilde_ℓ.charpoly.IsRoot μ → S_ℓ.charpoly.IsRoot μ) :
    ∃ T : Matrix (Fin ℓ) (Fin ℓ) 𝕜,
      IsUnit T ∧
        (Q_std_oldᴴ * U_old)⁻¹ * V_tilde_ℓ = V_ℓ * T ∧
        Q_std_old * V_tilde_ℓ = (U_old * V_ℓ) * T ∧
        LinearMap.range (Q_std_old * V_tilde_ℓ).toEuclideanLin =
          LinearMap.range (U_old * V_ℓ).toEuclideanLin := by
  let R : Matrix (Fin m) (Fin m) 𝕜 := Q_std_oldᴴ * U_old
  have hQ_orth : Q_std_oldᴴ * Q_std_old = 1 := (isOrthonormalKrylovDecomp_iff).mp hStdOld |>.1
  have hR_unit : IsUnit R := hOld.isUnit_conjTranspose_mul hQ_orth hrange_old
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  have hU_eq : U_old = Q_std_old * R := eq_mul_conjTranspose_mul_of_range_eq hQ_orth hrange_old
  have hG_eq : G_std_old = R * H_hat_old * R⁻¹ :=
    (hStdOld.eq_conj_of_isOrthKrylovDecomp_of_range_eq hOld hrange_old).2
  have hHR_inv : H_hat_old * R⁻¹ = R⁻¹ * G_std_old := by
    rw [hG_eq]
    calc H_hat_old * R⁻¹ = 1 * (H_hat_old * R⁻¹) := (Matrix.one_mul _).symm
      _ = (R⁻¹ * R) * (H_hat_old * R⁻¹) := by rw [Matrix.nonsing_inv_mul R hR_det]
      _ = R⁻¹ * (R * H_hat_old * R⁻¹) := by simp only [Matrix.mul_assoc]
  have hX_sylv : S_perp * (V_perpᴴ * (R⁻¹ * V_tilde_ℓ)) =
      (V_perpᴴ * (R⁻¹ * V_tilde_ℓ)) * S_tilde_ℓ := by
    calc S_perp * (V_perpᴴ * (R⁻¹ * V_tilde_ℓ))
        = (S_perp * V_perpᴴ) * (R⁻¹ * V_tilde_ℓ) := (Matrix.mul_assoc _ _ _).symm
      _ = (V_perpᴴ * H_hat_old) * (R⁻¹ * V_tilde_ℓ) := by rw [hschur.conjTranspose_mul_eq]
      _ = V_perpᴴ * (H_hat_old * R⁻¹) * V_tilde_ℓ := by simp only [Matrix.mul_assoc]
      _ = V_perpᴴ * (R⁻¹ * G_std_old) * V_tilde_ℓ := by rw [hHR_inv]
      _ = V_perpᴴ * R⁻¹ * (G_std_old * V_tilde_ℓ) := by simp only [Matrix.mul_assoc]
      _ = V_perpᴴ * R⁻¹ * (V_tilde_ℓ * S_tilde_ℓ) := by rw [hGV_tilde]
      _ = (V_perpᴴ * (R⁻¹ * V_tilde_ℓ)) * S_tilde_ℓ := by simp only [Matrix.mul_assoc]
  have hdiag_disj : ∀ (i : Fin (m - ℓ)) (j : Fin ℓ), S_perp i i ≠ S_tilde_ℓ j j := by
    intro i j hij
    have hroot_tilde : S_tilde_ℓ.charpoly.IsRoot (S_tilde_ℓ j j) :=
      (isRoot_charpoly_iff_exists_diag_eq hS_tilde_tri _).mpr ⟨j, rfl⟩
    have hroot_perp : S_perp.charpoly.IsRoot (S_tilde_ℓ j j) :=
      (isRoot_charpoly_iff_exists_diag_eq hschur.2.2.2.2.2.1 _).mpr ⟨i, hij⟩
    exact hdisj _ (heig_sub _ hroot_tilde) hroot_perp
  have hX_zero : V_perpᴴ * (R⁻¹ * V_tilde_ℓ) = 0 :=
    eq_zero_of_mul_eq_mul_of_isUpperTriangular hschur.2.2.2.2.2.1 hS_tilde_tri hdiag_disj hX_sylv
  let T : Matrix (Fin ℓ) (Fin ℓ) 𝕜 := V_ℓᴴ * (R⁻¹ * V_tilde_ℓ)
  have hRV : R⁻¹ * V_tilde_ℓ = V_ℓ * T := by
    calc R⁻¹ * V_tilde_ℓ = 1 * (R⁻¹ * V_tilde_ℓ) := (Matrix.one_mul _).symm
      _ = (V_ℓ * V_ℓᴴ + V_perp * V_perpᴴ) * (R⁻¹ * V_tilde_ℓ) := by
          rw [hschur.mul_conjTranspose_add_eq_one]
      _ = V_ℓ * (V_ℓᴴ * (R⁻¹ * V_tilde_ℓ)) + V_perp * (V_perpᴴ * (R⁻¹ * V_tilde_ℓ)) := by
          rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = V_ℓ * T := by rw [hX_zero, Matrix.mul_zero, add_zero]
  have hT_unit : IsUnit T := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    have hVxy : V_tilde_ℓ *ᵥ x = V_tilde_ℓ *ᵥ y := by
      have h1 : (R⁻¹ * V_tilde_ℓ) *ᵥ x = (R⁻¹ * V_tilde_ℓ) *ᵥ y := by
        calc (R⁻¹ * V_tilde_ℓ) *ᵥ x = (V_ℓ * T) *ᵥ x := by rw [hRV]
          _ = V_ℓ *ᵥ (T *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = V_ℓ *ᵥ (T *ᵥ y) := by rw [hxy]
          _ = (V_ℓ * T) *ᵥ y := Matrix.mulVec_mulVec _ _ _
          _ = (R⁻¹ * V_tilde_ℓ) *ᵥ y := by rw [← hRV]
      have h2 := congrArg R.mulVec h1
      simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv R hR_det,
        Matrix.one_mul] using h2
    exact hV_tilde_inj hVxy
  have hT_det : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT_unit
  have hQV_eq : Q_std_old * V_tilde_ℓ = (U_old * V_ℓ) * T := by
    calc Q_std_old * V_tilde_ℓ = Q_std_old * ((1 : Matrix (Fin m) (Fin m) 𝕜) * V_tilde_ℓ) := by
          rw [Matrix.one_mul]
      _ = Q_std_old * ((R * R⁻¹) * V_tilde_ℓ) := by rw [Matrix.mul_nonsing_inv R hR_det]
      _ = (Q_std_old * R) * (R⁻¹ * V_tilde_ℓ) := by simp only [Matrix.mul_assoc]
      _ = U_old * (V_ℓ * T) := by rw [← hU_eq, hRV]
      _ = (U_old * V_ℓ) * T := (Matrix.mul_assoc _ _ _).symm
  have hrange_comp : LinearMap.range (Q_std_old * V_tilde_ℓ).toEuclideanLin =
      LinearMap.range (U_old * V_ℓ).toEuclideanLin := by
    have hcomp : (Q_std_old * V_tilde_ℓ).toEuclideanLin =
        (U_old * V_ℓ).toEuclideanLin ∘ₗ T.toEuclideanLin := by
      rw [hQV_eq]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have hT_surj : Function.Surjective T.toEuclideanLin := fun y ↦ by
      refine ⟨T⁻¹.toEuclideanLin y, ?_⟩
      simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        Matrix.mul_nonsing_inv T hT_det, Matrix.toLpLin_one, LinearMap.id_apply]
    rw [hcomp, LinearMap.range_comp, LinearMap.range_eq_top.mpr hT_surj, Submodule.map_top]
  exact ⟨T, hT_unit, hRV, hQV_eq, hrange_comp⟩

end InvariantSubspace

/-! ### 3. Lemma 3.1 and generalized one-cycle equivalence -/

section OneCycleEquivalence

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

omit [Fintype n] in
private lemma krylovSubspace_eq_of_span_singleton_eq {T : Module.End 𝕜 (EuclideanSpace 𝕜 n)}
    {v₁ v₂ : EuclideanSpace 𝕜 n} (hspan : Submodule.span 𝕜 {v₁} = Submodule.span 𝕜 {v₂})
    (r : ℕ) :
    T.krylovSubspace v₁ r = T.krylovSubspace v₂ r := by
  have hmem₁ : v₁ ∈ Submodule.span 𝕜 {v₂} := hspan ▸ Submodule.mem_span_singleton_self v₁
  have hmem₂ : v₂ ∈ Submodule.span 𝕜 {v₁} := hspan.symm ▸ Submodule.mem_span_singleton_self v₂
  rcases Submodule.mem_span_singleton.mp hmem₁ with ⟨α, hα⟩
  rcases Submodule.mem_span_singleton.mp hmem₂ with ⟨β, hβ⟩
  refine le_antisymm ?_ ?_
  · rw [Module.End.krylovSubspace_def, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    dsimp only
    rw [← hα, map_smul]
    exact Submodule.smul_mem _ α (T.pow_apply_mem_krylovSubspace v₂ hj)
  · rw [Module.End.krylovSubspace_def, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    dsimp only
    rw [← hβ, map_smul]
    exact Submodule.smul_mem _ β (T.pow_apply_mem_krylovSubspace v₁ hj)

omit [Fintype n] in
private lemma span_singleton_map_eq {L : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n}
    {v₁ v₂ : EuclideanSpace 𝕜 n} (hspan : Submodule.span 𝕜 {v₁} = Submodule.span 𝕜 {v₂}) :
    Submodule.span 𝕜 {L v₁} = Submodule.span 𝕜 {L v₂} := by
  calc Submodule.span 𝕜 {L v₁} = (Submodule.span 𝕜 {v₁}).map L := by
        rw [Submodule.map_span, Set.image_singleton]
    _ = (Submodule.span 𝕜 {v₂}).map L := by rw [hspan]
    _ = Submodule.span 𝕜 {L v₂} := by rw [Submodule.map_span, Set.image_singleton]

private lemma correctedNextVec_eq_proj [DecidableEq n] {m : ℕ}
    (U : Matrix n (Fin m) 𝕜) (u_raw : EuclideanSpace 𝕜 n) :
    correctedNextVec U u_raw = (1 - U * U.pinv).toEuclideanLin u_raw := by
  rw [correctedNextVec_def, similarityCorrectionVec_def]
  apply WithLp.ofLp_injective 2
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma one_sub_mul_conjTranspose_apply_of_orth [DecidableEq n] {m : ℕ}
    {Q : Matrix n (Fin m) 𝕜} {q : EuclideanSpace 𝕜 n} (hq : Qᴴ *ᵥ q.ofLp = 0) :
    (1 - Q * Qᴴ).toEuclideanLin q = q := by
  apply WithLp.ofLp_injective 2
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.sub_mulVec,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hq, Matrix.mulVec_zero, sub_zero]

/-- **Generalized one-cycle equivalence**: starting from an order-`m` orthogonal-residual Krylov
decomposition `IsOrthKrylovDecomp A U_old H_hat_old u_hat_old c_old` and any equivalent orthonormal
Krylov decomposition `(Q_std_old, G_std_old, q_std_old, c_std_old)`, performing one cycle of
similarity-restoring randomized Krylov–Schur and one cycle of standard Krylov–Schur with matching
wanted Ritz values (disjoint from the unwanted Ritz values) produces equivalent Krylov
decompositions:
- `AreEquivalentKrylovDecomps Q_tilde_m q_tilde_next U_new u_hat_new`,
- `IsUnit (Q_tilde_mᴴ * U_new)` and similarity
  `G_tilde_m = (Q_tilde_mᴴ * U_new) * H_hat_new * (Q_tilde_mᴴ * U_new)⁻¹`,
- identical characteristic polynomials `G_tilde_m.charpoly = H_hat_new.charpoly`, and
- identical Ritz values. -/
theorem one_cycle_krylovSchur_equivalence_of_equivalent [DecidableEq n] {m ℓ : ℕ} (hℓm : ℓ < m)
    {A : Matrix n n 𝕜}
    {U_old Q_std_old : Matrix n (Fin m) 𝕜}
    {H_hat_old G_std_old : Matrix (Fin m) (Fin m) 𝕜}
    {u_hat_old q_std_old : EuclideanSpace 𝕜 n} {c_old c_std_old : Fin m → 𝕜}
    (hOld : IsOrthKrylovDecomp A U_old H_hat_old u_hat_old c_old)
    (hStdOld : IsOrthonormalKrylovDecomp A Q_std_old G_std_old q_std_old c_std_old)
    (heq_old : AreEquivalentKrylovDecomps Q_std_old q_std_old U_old u_hat_old)
    {V_ℓ : Matrix (Fin m) (Fin ℓ) 𝕜} {V_perp : Matrix (Fin m) (Fin (m - ℓ)) 𝕜}
    {S_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜} {S_ℓperp : Matrix (Fin ℓ) (Fin (m - ℓ)) 𝕜}
    {S_perp : Matrix (Fin (m - ℓ)) (Fin (m - ℓ)) 𝕜}
    (hschur : IsOrderedSchurPartition H_hat_old V_ℓ V_perp S_ℓ S_ℓperp S_perp)
    (hdisj : ∀ μ : 𝕜, S_ℓ.charpoly.IsRoot μ → ¬ S_perp.charpoly.IsRoot μ)
    {V_tilde_ℓ : Matrix (Fin m) (Fin ℓ) 𝕜} {S_tilde_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜}
    (hV_tilde_inj : Function.Injective V_tilde_ℓ.mulVec)
    (hS_tilde_tri : S_tilde_ℓ.IsUpperTriangular)
    (hGV_tilde : G_std_old * V_tilde_ℓ = V_tilde_ℓ * S_tilde_ℓ)
    (heig_sub : ∀ μ : 𝕜, S_tilde_ℓ.charpoly.IsRoot μ → S_ℓ.charpoly.IsRoot μ)
    {U_new Q_tilde_m : Matrix n (Fin m) 𝕜}
    {H_new H_hat_new G_tilde_m : Matrix (Fin m) (Fin m) 𝕜}
    {u_new_raw u_hat_new q_tilde_next : EuclideanSpace 𝕜 n}
    {c_new c_hat_new c_tilde_m : Fin m → 𝕜}
    (hExpRand : IsKrylovExpansion A hℓm (U_old * V_ℓ) S_ℓ u_hat_old (V_ℓᴴ *ᵥ c_old)
      U_new H_new u_new_raw c_new)
    (hNewRand : IsOrthKrylovDecomp A U_new H_hat_new u_hat_new c_hat_new)
    (hu_span : Submodule.span 𝕜 {u_hat_new} =
      Submodule.span 𝕜 {correctedNextVec U_new u_new_raw})
    (hExpStd : IsKrylovExpansion A hℓm (Q_std_old * V_tilde_ℓ) S_tilde_ℓ q_std_old
      (V_tilde_ℓᴴ *ᵥ c_std_old) Q_tilde_m G_tilde_m q_tilde_next c_tilde_m)
    (hNewStd : IsOrthonormalKrylovDecomp A Q_tilde_m G_tilde_m q_tilde_next c_tilde_m) :
    AreEquivalentKrylovDecomps Q_tilde_m q_tilde_next U_new u_hat_new ∧
      IsUnit (Q_tilde_mᴴ * U_new) ∧
      G_tilde_m = (Q_tilde_mᴴ * U_new) * H_hat_new * (Q_tilde_mᴴ * U_new)⁻¹ ∧
      G_tilde_m.charpoly = H_hat_new.charpoly ∧
      (∀ μ : 𝕜, Module.End.HasEigenvalue G_tilde_m.toEuclideanLin μ ↔
        Module.End.HasEigenvalue H_hat_new.toEuclideanLin μ) := by
  obtain ⟨-, -, -, -, hrange_comp⟩ := exists_unit_compressed_basis_eq hOld hStdOld heq_old.1
    hschur hdisj hV_tilde_inj hS_tilde_tri hGV_tilde heig_sub
  have hrange_new : LinearMap.range Q_tilde_m.toEuclideanLin =
      LinearMap.range U_new.toEuclideanLin := by
    rw [hExpStd.range_eq_sup_krylovSubspace, hExpRand.range_eq_sup_krylovSubspace, hrange_comp,
      krylovSubspace_eq_of_span_singleton_eq heq_old.2 (m - ℓ)]
  have hQ_orth : Q_tilde_mᴴ * Q_tilde_m = 1 := (isOrthonormalKrylovDecomp_iff).mp hNewStd |>.1
  have hQq_orth : Q_tilde_mᴴ *ᵥ q_tilde_next.ofLp = 0 :=
    (isOrthonormalKrylovDecomp_iff).mp hNewStd |>.2.2
  have hproj_eq : (1 - Q_tilde_m * Q_tilde_m.pinv).toEuclideanLin =
      (1 - U_new * U_new.pinv).toEuclideanLin := by
    ext x
    rw [← one_sub_orthonormal_mul_conjTranspose_eq hQ_orth rfl x,
      one_sub_orthonormal_mul_conjTranspose_eq hQ_orth hrange_new x]
  have hq_fixed : (1 - Q_tilde_m * Q_tilde_m.pinv).toEuclideanLin q_tilde_next = q_tilde_next := by
    rw [← one_sub_orthonormal_mul_conjTranspose_eq hQ_orth rfl q_tilde_next,
      one_sub_mul_conjTranspose_apply_of_orth hQq_orth]
  have hspan_new : Submodule.span 𝕜 {q_tilde_next} = Submodule.span 𝕜 {u_hat_new} := by
    calc (𝕜 ∙ q_tilde_next)
        = (𝕜 ∙ (1 - Q_tilde_m * Q_tilde_m.pinv).toEuclideanLin q_tilde_next) := by
          rw [hq_fixed]
      _ = (𝕜 ∙ (1 - Q_tilde_m * Q_tilde_m.pinv).toEuclideanLin
            (((Matrix.toEuclideanLin A) ^ (m - ℓ)) q_std_old)) :=
          hExpStd.span_proj_nextVec_eq_pow
      _ = (𝕜 ∙ (1 - U_new * U_new.pinv).toEuclideanLin
            (((Matrix.toEuclideanLin A) ^ (m - ℓ)) q_std_old)) := by
          rw [hproj_eq]
      _ = (𝕜 ∙ (1 - U_new * U_new.pinv).toEuclideanLin
            (((Matrix.toEuclideanLin A) ^ (m - ℓ)) u_hat_old)) :=
          span_singleton_map_eq
            (L := (1 - U_new * U_new.pinv).toEuclideanLin ∘ₗ ((Matrix.toEuclideanLin A) ^ (m - ℓ)))
            heq_old.2
      _ = (𝕜 ∙ (1 - U_new * U_new.pinv).toEuclideanLin u_new_raw) :=
          hExpRand.span_proj_nextVec_eq_pow.symm
      _ = (𝕜 ∙ correctedNextVec U_new u_new_raw) := by
          rw [correctedNextVec_eq_proj]
      _ = (𝕜 ∙ u_hat_new) := hu_span.symm
  have hR_unit : IsUnit (Q_tilde_mᴴ * U_new) :=
    hNewRand.isUnit_conjTranspose_mul hQ_orth hrange_new
  have hR_det : IsUnit (Q_tilde_mᴴ * U_new).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hR_unit
  have hsim : G_tilde_m = (Q_tilde_mᴴ * U_new) * H_hat_new * (Q_tilde_mᴴ * U_new)⁻¹ :=
    (hNewStd.eq_conj_of_isOrthKrylovDecomp_of_range_eq hNewRand hrange_new).2
  have hchar : G_tilde_m.charpoly = H_hat_new.charpoly := by
    rw [hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR_det,
      Matrix.one_mul]
  refine ⟨⟨hrange_new, hspan_new⟩, hR_unit, hsim, hchar, fun μ ↦ ?_⟩
  rw [hsim]
  exact hasEigenvalue_conj_toEuclideanLin_iff hR_unit μ

/-- **One-cycle Krylov–Schur equivalence**: applying one cycle of standard Krylov–Schur to the
associated orthonormal Krylov decomposition of `IsOrthKrylovDecomp A U_old H_hat_old u_hat_old
c_old` with a partial Schur decomposition `(Q_hat_oldᴴ * A * Q_hat_old) * V_tilde_ℓ =
V_tilde_ℓ * S_tilde_ℓ` matching the wanted eigenvalues of `S_ℓ` (disjoint from `S_⊥`) produces a
Krylov decomposition `(Q_tilde_m, G_tilde_m, q_tilde_next)` equivalent to the associated
orthonormal Krylov decomposition `(Q_hat_new, G_hat_new, u_hat_new)`, with equal Krylov subspaces,
identical characteristic polynomials and Ritz values, and (when both trailing vectors have unit
norm) `∃ α : 𝕜, ‖α‖ = 1 ∧ q_tilde_next = α • u_hat_new`. -/
theorem lemma_aKD [DecidableEq n] {m ℓ : ℕ} (hℓm : ℓ < m)
    {A : Matrix n n 𝕜}
    {U_old Q_hat_old : Matrix n (Fin m) 𝕜}
    {H_hat_old : Matrix (Fin m) (Fin m) 𝕜}
    {u_hat_old : EuclideanSpace 𝕜 n} {c_old : Fin m → 𝕜}
    (hOld : IsOrthKrylovDecomp A U_old H_hat_old u_hat_old c_old)
    (hQ_old_orth : Q_hat_oldᴴ * Q_hat_old = 1)
    (hQ_old_range : LinearMap.range Q_hat_old.toEuclideanLin = LinearMap.range U_old.toEuclideanLin)
    {V_ℓ : Matrix (Fin m) (Fin ℓ) 𝕜} {V_perp : Matrix (Fin m) (Fin (m - ℓ)) 𝕜}
    {S_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜} {S_ℓperp : Matrix (Fin ℓ) (Fin (m - ℓ)) 𝕜}
    {S_perp : Matrix (Fin (m - ℓ)) (Fin (m - ℓ)) 𝕜}
    (hschur : IsOrderedSchurPartition H_hat_old V_ℓ V_perp S_ℓ S_ℓperp S_perp)
    (hdisj : ∀ μ : 𝕜, S_ℓ.charpoly.IsRoot μ → ¬ S_perp.charpoly.IsRoot μ)
    {V_tilde_ℓ : Matrix (Fin m) (Fin ℓ) 𝕜} {S_tilde_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜}
    (hV_tilde_orth : V_tilde_ℓᴴ * V_tilde_ℓ = 1)
    (hS_tilde_tri : S_tilde_ℓ.IsUpperTriangular)
    (hGV_tilde : (Q_hat_oldᴴ * A * Q_hat_old) * V_tilde_ℓ = V_tilde_ℓ * S_tilde_ℓ)
    (heig_same : ∀ μ : 𝕜, S_tilde_ℓ.charpoly.IsRoot μ ↔ S_ℓ.charpoly.IsRoot μ)
    {U_new Q_hat_new Q_tilde_m : Matrix n (Fin m) 𝕜}
    {H_new H_hat_new G_tilde_m : Matrix (Fin m) (Fin m) 𝕜}
    {u_new_raw u_hat_new q_tilde_next : EuclideanSpace 𝕜 n}
    {c_new c_hat_new c_tilde_m : Fin m → 𝕜}
    (hExpRand : IsKrylovExpansion A hℓm (U_old * V_ℓ) S_ℓ u_hat_old (V_ℓᴴ *ᵥ c_old)
      U_new H_new u_new_raw c_new)
    (hNewRand : IsOrthKrylovDecomp A U_new H_hat_new u_hat_new c_hat_new)
    (hu_span : Submodule.span 𝕜 {u_hat_new} =
      Submodule.span 𝕜 {correctedNextVec U_new u_new_raw})
    (hQ_new_orth : Q_hat_newᴴ * Q_hat_new = 1)
    (hQ_new_range : LinearMap.range Q_hat_new.toEuclideanLin = LinearMap.range U_new.toEuclideanLin)
    (hExpStd : IsKrylovExpansion A hℓm (Q_hat_old * V_tilde_ℓ) S_tilde_ℓ u_hat_old
      (V_tilde_ℓᴴ *ᵥ (((Q_hat_oldᴴ * U_old)⁻¹)ᴴ *ᵥ c_old))
      Q_tilde_m G_tilde_m q_tilde_next c_tilde_m)
    (hNewStd : IsOrthonormalKrylovDecomp A Q_tilde_m G_tilde_m q_tilde_next c_tilde_m) :
    AreEquivalentKrylovDecomps Q_tilde_m q_tilde_next Q_hat_new u_hat_new ∧
      G_tilde_m.charpoly = H_hat_new.charpoly ∧
      G_tilde_m.charpoly = (Q_hat_newᴴ * A * Q_hat_new).charpoly ∧
      (∀ μ : 𝕜, Module.End.HasEigenvalue G_tilde_m.toEuclideanLin μ ↔
        Module.End.HasEigenvalue H_hat_new.toEuclideanLin μ) ∧
      (‖q_tilde_next‖ = 1 → ‖u_hat_new‖ = 1 → ∃ α : 𝕜, ‖α‖ = 1 ∧ q_tilde_next = α • u_hat_new) := by
  have hStdOld := hOld.isOrthonormalKrylovDecomp_of_orthonormal_basis hQ_old_orth hQ_old_range
  have hV_tilde_inj : Function.Injective V_tilde_ℓ.mulVec := fun x y hxy ↦ by
    simpa only [Matrix.mulVec_mulVec, hV_tilde_orth, Matrix.one_mulVec] using
      congrArg V_tilde_ℓᴴ.mulVec hxy
  obtain ⟨heq_U, -, -, hchar_H, heig_H⟩ := one_cycle_krylovSchur_equivalence_of_equivalent hℓm
    hOld hStdOld ⟨hQ_old_range, rfl⟩ hschur hdisj hV_tilde_inj hS_tilde_tri hGV_tilde
    (fun μ hμ ↦ (heig_same μ).mp hμ) hExpRand hNewRand hu_span hExpStd hNewStd
  have heq_Q : AreEquivalentKrylovDecomps Q_tilde_m q_tilde_next Q_hat_new u_hat_new :=
    ⟨heq_U.1.trans hQ_new_range.symm, heq_U.2⟩
  have hchar_G : (Q_hat_newᴴ * A * Q_hat_new).charpoly = H_hat_new.charpoly :=
    (hNewRand.charpoly_eq_orthonormal_basis hQ_new_orth hQ_new_range).symm
  exact ⟨heq_Q, hchar_H, hchar_H.trans hchar_G.symm, heig_H,
    fun hq hu ↦ heq_Q.exists_unit_scalar_mul hq hu⟩

end OneCycleEquivalence

/-! ### 4. Initial-cycle and multi-cycle equivalence (`eigenvalue.tex:262-265`) -/

section MultiCycleEquivalence

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- **Initial-cycle equivalence from the same starting vector**: if both standard Arnoldi and
similarity-restoring randomized Arnoldi perform `m ≥ 1` non-breakdown steps starting from the
same vector `v₀` (represented as an `IsKrylovExpansion` from `ℓ = 0`), then they produce
equivalent Krylov decompositions with identical Krylov subspace `K_m(A, v₀)` and identical Ritz
values. -/
theorem initial_cycle_equivalence_of_same_start [DecidableEq n] {m : ℕ} (hm : 0 < m)
    {A : Matrix n n 𝕜} {v₀ : EuclideanSpace 𝕜 n}
    {U₀ Q₀ : Matrix n (Fin m) 𝕜}
    {H₀_raw H₀_hat G₀ : Matrix (Fin m) (Fin m) 𝕜}
    {u₀_raw u₀_hat q₀ : EuclideanSpace 𝕜 n}
    {c₀_raw c₀_hat c₀_std : Fin m → 𝕜}
    (hExpRand : IsKrylovExpansion A hm (Matrix.of fun _ (j : Fin 0) ↦ j.elim0) 0 v₀ Fin.elim0
      U₀ H₀_raw u₀_raw c₀_raw)
    (hRand : IsOrthKrylovDecomp A U₀ H₀_hat u₀_hat c₀_hat)
    (hu_span : Submodule.span 𝕜 {u₀_hat} = Submodule.span 𝕜 {correctedNextVec U₀ u₀_raw})
    (hExpStd : IsKrylovExpansion A hm (Matrix.of fun _ (j : Fin 0) ↦ j.elim0) 0 v₀ Fin.elim0
      Q₀ G₀ q₀ c₀_std)
    (hStd : IsOrthonormalKrylovDecomp A Q₀ G₀ q₀ c₀_std) :
    AreEquivalentKrylovDecomps Q₀ q₀ U₀ u₀_hat ∧
      LinearMap.range U₀.toEuclideanLin =
        Module.End.krylovSubspace (Matrix.toEuclideanLin A) v₀ m ∧
      G₀.charpoly = H₀_hat.charpoly ∧
      (∀ μ : 𝕜, Module.End.HasEigenvalue G₀.toEuclideanLin μ ↔
        Module.End.HasEigenvalue H₀_hat.toEuclideanLin μ) := by
  have hrange_empty :
      LinearMap.range (Matrix.of fun (_ : n) (j : Fin 0) ↦ (j.elim0 : 𝕜)).toEuclideanLin = ⊥ := by
    refine le_antisymm ?_ bot_le
    rintro _ ⟨x, rfl⟩
    have hx : x = 0 := by apply WithLp.ofLp_injective 2; ext j; exact j.elim0
    simp [hx]
  have hrange_U : LinearMap.range U₀.toEuclideanLin =
      Module.End.krylovSubspace (Matrix.toEuclideanLin A) v₀ m := by
    rw [hExpRand.range_eq_sup_krylovSubspace, hrange_empty, bot_sup_eq, Nat.sub_zero]
  have hrange_Q : LinearMap.range Q₀.toEuclideanLin =
      Module.End.krylovSubspace (Matrix.toEuclideanLin A) v₀ m := by
    rw [hExpStd.range_eq_sup_krylovSubspace, hrange_empty, bot_sup_eq, Nat.sub_zero]
  have hrange_eq : LinearMap.range Q₀.toEuclideanLin = LinearMap.range U₀.toEuclideanLin :=
    hrange_Q.trans hrange_U.symm
  have hQ_orth : Q₀ᴴ * Q₀ = 1 := (isOrthonormalKrylovDecomp_iff).mp hStd |>.1
  have hQq_orth : Q₀ᴴ *ᵥ q₀.ofLp = 0 := (isOrthonormalKrylovDecomp_iff).mp hStd |>.2.2
  have hproj_eq : (1 - Q₀ * Q₀.pinv).toEuclideanLin = (1 - U₀ * U₀.pinv).toEuclideanLin := by
    ext x
    rw [← one_sub_orthonormal_mul_conjTranspose_eq hQ_orth rfl x,
      one_sub_orthonormal_mul_conjTranspose_eq hQ_orth hrange_eq x]
  have hq_fixed : (1 - Q₀ * Q₀.pinv).toEuclideanLin q₀ = q₀ := by
    rw [← one_sub_orthonormal_mul_conjTranspose_eq hQ_orth rfl q₀,
      one_sub_mul_conjTranspose_apply_of_orth hQq_orth]
  have hspan_eq : Submodule.span 𝕜 {q₀} = Submodule.span 𝕜 {u₀_hat} := by
    calc (𝕜 ∙ q₀)
        = (𝕜 ∙ (1 - Q₀ * Q₀.pinv).toEuclideanLin q₀) := by rw [hq_fixed]
      _ = (𝕜 ∙ (1 - Q₀ * Q₀.pinv).toEuclideanLin
            (((Matrix.toEuclideanLin A) ^ (m - 0)) v₀)) := hExpStd.span_proj_nextVec_eq_pow
      _ = (𝕜 ∙ (1 - U₀ * U₀.pinv).toEuclideanLin
            (((Matrix.toEuclideanLin A) ^ (m - 0)) v₀)) := by rw [hproj_eq]
      _ = (𝕜 ∙ (1 - U₀ * U₀.pinv).toEuclideanLin u₀_raw) :=
          hExpRand.span_proj_nextVec_eq_pow.symm
      _ = (𝕜 ∙ correctedNextVec U₀ u₀_raw) := by rw [correctedNextVec_eq_proj]
      _ = (𝕜 ∙ u₀_hat) := hu_span.symm
  have hR_unit : IsUnit (Q₀ᴴ * U₀) := hRand.isUnit_conjTranspose_mul hQ_orth hrange_eq
  have hR_det : IsUnit (Q₀ᴴ * U₀).det := (Matrix.isUnit_iff_isUnit_det _).mp hR_unit
  have hsim : G₀ = (Q₀ᴴ * U₀) * H₀_hat * (Q₀ᴴ * U₀)⁻¹ :=
    (hStd.eq_conj_of_isOrthKrylovDecomp_of_range_eq hRand hrange_eq).2
  have hchar : G₀.charpoly = H₀_hat.charpoly := by
    rw [hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR_det,
      Matrix.one_mul]
  refine ⟨⟨hrange_eq, hspan_eq⟩, hrange_U, hchar, fun μ ↦ ?_⟩
  rw [hsim]
  exact hasEigenvalue_conj_toEuclideanLin_iff hR_unit μ

/-- One coupled restart cycle transitioning from `(U_old, H_hat_old, u_hat_old, c_old)` and
`(Q_old, G_old, q_old, c_std_old)` to `(U_new, H_hat_new, u_hat_new, c_new)` and
`(Q_new, G_new, q_new, c_std_new)` with unambiguous wanted Ritz-value selection (`S_ℓ` disjoint
from `S_⊥`, and `S_tilde_ℓ` matching the eigenvalues of `S_ℓ`). -/
def IsKrylovSchurCycleStep [DecidableEq n] {m ℓ : ℕ} (A : Matrix n n 𝕜) (hℓm : ℓ < m)
    (U_old : Matrix n (Fin m) 𝕜) (H_hat_old : Matrix (Fin m) (Fin m) 𝕜)
    (u_hat_old : EuclideanSpace 𝕜 n) (c_old : Fin m → 𝕜)
    (Q_old : Matrix n (Fin m) 𝕜) (G_old : Matrix (Fin m) (Fin m) 𝕜)
    (q_old : EuclideanSpace 𝕜 n) (c_std_old : Fin m → 𝕜)
    (U_new : Matrix n (Fin m) 𝕜) (H_hat_new : Matrix (Fin m) (Fin m) 𝕜)
    (u_hat_new : EuclideanSpace 𝕜 n) (c_hat_new : Fin m → 𝕜)
    (Q_new : Matrix n (Fin m) 𝕜) (G_new : Matrix (Fin m) (Fin m) 𝕜)
    (q_new : EuclideanSpace 𝕜 n) (c_std_new : Fin m → 𝕜) : Prop :=
  ∃ (V_ℓ : Matrix (Fin m) (Fin ℓ) 𝕜) (V_perp : Matrix (Fin m) (Fin (m - ℓ)) 𝕜)
    (S_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜) (S_ℓperp : Matrix (Fin ℓ) (Fin (m - ℓ)) 𝕜)
    (S_perp : Matrix (Fin (m - ℓ)) (Fin (m - ℓ)) 𝕜)
    (V_tilde_ℓ : Matrix (Fin m) (Fin ℓ) 𝕜) (S_tilde_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜)
    (H_raw : Matrix (Fin m) (Fin m) 𝕜) (u_raw : EuclideanSpace 𝕜 n) (c_raw : Fin m → 𝕜),
    IsOrderedSchurPartition H_hat_old V_ℓ V_perp S_ℓ S_ℓperp S_perp ∧
      (∀ μ : 𝕜, S_ℓ.charpoly.IsRoot μ → ¬ S_perp.charpoly.IsRoot μ) ∧
      Function.Injective V_tilde_ℓ.mulVec ∧
      S_tilde_ℓ.IsUpperTriangular ∧
      G_old * V_tilde_ℓ = V_tilde_ℓ * S_tilde_ℓ ∧
      (∀ μ : 𝕜, S_tilde_ℓ.charpoly.IsRoot μ → S_ℓ.charpoly.IsRoot μ) ∧
      IsKrylovExpansion A hℓm (U_old * V_ℓ) S_ℓ u_hat_old (V_ℓᴴ *ᵥ c_old)
        U_new H_raw u_raw c_raw ∧
      IsOrthKrylovDecomp A U_new H_hat_new u_hat_new c_hat_new ∧
      Submodule.span 𝕜 {u_hat_new} = Submodule.span 𝕜 {correctedNextVec U_new u_raw} ∧
      IsKrylovExpansion A hℓm (Q_old * V_tilde_ℓ) S_tilde_ℓ q_old (V_tilde_ℓᴴ *ᵥ c_std_old)
        Q_new G_new q_new c_std_new ∧
      IsOrthonormalKrylovDecomp A Q_new G_new q_new c_std_new

/-- Definitional expansion of `IsKrylovSchurCycleStep`. -/
theorem isKrylovSchurCycleStep_def [DecidableEq n] {m ℓ : ℕ} (A : Matrix n n 𝕜) (hℓm : ℓ < m)
    (U_old : Matrix n (Fin m) 𝕜) (H_hat_old : Matrix (Fin m) (Fin m) 𝕜)
    (u_hat_old : EuclideanSpace 𝕜 n) (c_old : Fin m → 𝕜)
    (Q_old : Matrix n (Fin m) 𝕜) (G_old : Matrix (Fin m) (Fin m) 𝕜)
    (q_old : EuclideanSpace 𝕜 n) (c_std_old : Fin m → 𝕜)
    (U_new : Matrix n (Fin m) 𝕜) (H_hat_new : Matrix (Fin m) (Fin m) 𝕜)
    (u_hat_new : EuclideanSpace 𝕜 n) (c_hat_new : Fin m → 𝕜)
    (Q_new : Matrix n (Fin m) 𝕜) (G_new : Matrix (Fin m) (Fin m) 𝕜)
    (q_new : EuclideanSpace 𝕜 n) (c_std_new : Fin m → 𝕜) :
    IsKrylovSchurCycleStep A hℓm U_old H_hat_old u_hat_old c_old Q_old G_old q_old c_std_old
      U_new H_hat_new u_hat_new c_hat_new Q_new G_new q_new c_std_new ↔
      ∃ (V_ℓ : Matrix (Fin m) (Fin ℓ) 𝕜) (V_perp : Matrix (Fin m) (Fin (m - ℓ)) 𝕜)
        (S_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜) (S_ℓperp : Matrix (Fin ℓ) (Fin (m - ℓ)) 𝕜)
        (S_perp : Matrix (Fin (m - ℓ)) (Fin (m - ℓ)) 𝕜)
        (V_tilde_ℓ : Matrix (Fin m) (Fin ℓ) 𝕜) (S_tilde_ℓ : Matrix (Fin ℓ) (Fin ℓ) 𝕜)
        (H_raw : Matrix (Fin m) (Fin m) 𝕜) (u_raw : EuclideanSpace 𝕜 n) (c_raw : Fin m → 𝕜),
        IsOrderedSchurPartition H_hat_old V_ℓ V_perp S_ℓ S_ℓperp S_perp ∧
          (∀ μ : 𝕜, S_ℓ.charpoly.IsRoot μ → ¬ S_perp.charpoly.IsRoot μ) ∧
          Function.Injective V_tilde_ℓ.mulVec ∧
          S_tilde_ℓ.IsUpperTriangular ∧
          G_old * V_tilde_ℓ = V_tilde_ℓ * S_tilde_ℓ ∧
          (∀ μ : 𝕜, S_tilde_ℓ.charpoly.IsRoot μ → S_ℓ.charpoly.IsRoot μ) ∧
          IsKrylovExpansion A hℓm (U_old * V_ℓ) S_ℓ u_hat_old (V_ℓᴴ *ᵥ c_old)
            U_new H_raw u_raw c_raw ∧
          IsOrthKrylovDecomp A U_new H_hat_new u_hat_new c_hat_new ∧
          Submodule.span 𝕜 {u_hat_new} = Submodule.span 𝕜 {correctedNextVec U_new u_raw} ∧
          IsKrylovExpansion A hℓm (Q_old * V_tilde_ℓ) S_tilde_ℓ q_old (V_tilde_ℓᴴ *ᵥ c_std_old)
            Q_new G_new q_new c_std_new ∧
          IsOrthonormalKrylovDecomp A Q_new G_new q_new c_std_new := Iff.rfl

/-- **Multi-cycle equivalence of randomized and standard Krylov–Schur**: if cycle `0` starts with
equivalent decompositions and every transition `t → t + 1` executes a coupled restart cycle with
unambiguous wanted Ritz-value selection (`IsKrylovSchurCycleStep`), then for every `t : ℕ`, both
methods produce equivalent Krylov decompositions, equal Krylov subspaces, similar projected
matrices, equal characteristic polynomials, and identical Ritz values. -/
theorem multi_cycle_krylovSchur_equivalence [DecidableEq n] {m ℓ : ℕ} (hℓm : ℓ < m)
    {A : Matrix n n 𝕜}
    (U Q : ℕ → Matrix n (Fin m) 𝕜)
    (H_hat G : ℕ → Matrix (Fin m) (Fin m) 𝕜)
    (u_hat q : ℕ → EuclideanSpace 𝕜 n)
    (c_hat c_std : ℕ → Fin m → 𝕜)
    (hRand0 : IsOrthKrylovDecomp A (U 0) (H_hat 0) (u_hat 0) (c_hat 0))
    (hStd0 : IsOrthonormalKrylovDecomp A (Q 0) (G 0) (q 0) (c_std 0))
    (heq0 : AreEquivalentKrylovDecomps (Q 0) (q 0) (U 0) (u_hat 0))
    (hstep : ∀ t : ℕ, IsKrylovSchurCycleStep A hℓm
      (U t) (H_hat t) (u_hat t) (c_hat t) (Q t) (G t) (q t) (c_std t)
      (U (t + 1)) (H_hat (t + 1)) (u_hat (t + 1)) (c_hat (t + 1))
      (Q (t + 1)) (G (t + 1)) (q (t + 1)) (c_std (t + 1))) :
    ∀ t : ℕ,
      AreEquivalentKrylovDecomps (Q t) (q t) (U t) (u_hat t) ∧
        IsUnit ((Q t)ᴴ * U t) ∧
        G t = ((Q t)ᴴ * U t) * H_hat t * ((Q t)ᴴ * U t)⁻¹ ∧
        (G t).charpoly = (H_hat t).charpoly ∧
        (∀ μ : 𝕜, Module.End.HasEigenvalue (G t).toEuclideanLin μ ↔
          Module.End.HasEigenvalue (H_hat t).toEuclideanLin μ) := by
  have hinv : ∀ t : ℕ,
      IsOrthKrylovDecomp A (U t) (H_hat t) (u_hat t) (c_hat t) ∧
        IsOrthonormalKrylovDecomp A (Q t) (G t) (q t) (c_std t) ∧
        AreEquivalentKrylovDecomps (Q t) (q t) (U t) (u_hat t) := by
    intro t
    induction t with
    | zero => exact ⟨hRand0, hStd0, heq0⟩
    | succ t ih =>
      rcases ih with ⟨hRand_t, hStd_t, heq_t⟩
      rcases hstep t with ⟨V_ℓ, V_perp, S_ℓ, S_ℓperp, S_perp, V_tilde_ℓ, S_tilde_ℓ,
        H_raw, u_raw, c_raw, hschur, hdisj, hV_inj, hS_tri, hGV, heig_sub,
        hExpR, hRand_next, hu_span, hExpS, hStd_next⟩
      obtain ⟨heq_next, -, -, -, -⟩ := one_cycle_krylovSchur_equivalence_of_equivalent hℓm
        hRand_t hStd_t heq_t hschur hdisj hV_inj hS_tri hGV heig_sub
        hExpR hRand_next hu_span hExpS hStd_next
      exact ⟨hRand_next, hStd_next, heq_next⟩
  intro t
  rcases hinv t with ⟨hRand_t, hStd_t, heq_t⟩
  have hQ_orth : (Q t)ᴴ * Q t = 1 := (isOrthonormalKrylovDecomp_iff).mp hStd_t |>.1
  have hR_unit : IsUnit ((Q t)ᴴ * U t) := hRand_t.isUnit_conjTranspose_mul hQ_orth heq_t.1
  have hR_det : IsUnit ((Q t)ᴴ * U t).det := (Matrix.isUnit_iff_isUnit_det _).mp hR_unit
  have hsim : G t = ((Q t)ᴴ * U t) * H_hat t * ((Q t)ᴴ * U t)⁻¹ :=
    (hStd_t.eq_conj_of_isOrthKrylovDecomp_of_range_eq hRand_t heq_t.1).2
  have hchar : (G t).charpoly = (H_hat t).charpoly := by
    rw [hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR_det,
      Matrix.one_mul]
  refine ⟨heq_t, hR_unit, hsim, hchar, fun μ ↦ ?_⟩
  rw [hsim]
  exact hasEigenvalue_conj_toEuclideanLin_iff hR_unit μ

end MultiCycleEquivalence

/-! ### 5. Joint intended-domain non-vacuity witness on `Fin 3` (`m = 2`, `ℓ = 1`) -/

section Witness

private lemma range_eq_of_eq_mul_unit {m : ℕ} {M N : Matrix (Fin 3) (Fin m) ℂ}
    {R R_inv : Matrix (Fin m) (Fin m) ℂ} (hMR : M = N * R) (hRR : R * R_inv = 1) :
    LinearMap.range N.toEuclideanLin = LinearMap.range M.toEuclideanLin := by
  have hcomp : M.toEuclideanLin = N.toEuclideanLin ∘ₗ R.toEuclideanLin := by
    rw [hMR]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have hsurj : Function.Surjective R.toEuclideanLin := fun y ↦ by
    refine ⟨R_inv.toEuclideanLin y, ?_⟩
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      hRR, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hcomp, LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]

/-- **Joint intended-domain non-vacuity witness for `lemma_aKD`**: explicit `Fin 3` (`m = 2`,
`ℓ = 1`) realization over `ℂ` with non-orthonormal Krylov bases `U_old` and `U_new`, disjoint
wanted/unwanted Ritz values (`1 ≠ 2`), and a nontrivial similarity correction (`H_hat_new ≠ H_new`,
`H_new.charpoly ≠ G_tilde_m.charpoly`) satisfying every hypothesis of `lemma_aKD` simultaneously
and verifying `AreEquivalentKrylovDecomps Q_tilde_m q_tilde_next Q_tilde_m u_hat_new` and
`G_tilde_m.charpoly = H_hat_new.charpoly`. -/
theorem lemma_aKD_nonvacuity_witness_fin_three :
    let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 1, 0], ![0, 2, 1], ![1, -1, 3]]
    let U_old : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 1], ![0, 0]]
    let Q_hat_old : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    let H_hat_old : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 2]]
    let u_hat_old : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
    let c_old : Fin 2 → ℂ := ![1, 0]
    let V_ℓ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
    let V_perp : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![0], ![1]]
    let S_ℓ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![1]]
    let S_ℓperp : Matrix (Fin 1) (Fin 1) ℂ := 0
    let S_perp : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![2]]
    let U_new : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 0], ![0, 1]]
    let H_new : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, -4], ![1, 4]]
    let u_new_raw : EuclideanSpace ℂ (Fin 3) :=
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    let c_new : Fin 2 → ℂ := ![0, 1]
    let Q_tilde_m : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 0], ![0, 1]]
    let G_tilde_m : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![1, 3]]
    let q_tilde_next : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
    let c_tilde_m : Fin 2 → ℂ := ![0, 1]
    U_oldᴴ * U_old ≠ 1 ∧
      U_newᴴ * U_new ≠ 1 ∧
      correctedKrylovMatrix U_new H_new u_new_raw c_new ≠ H_new ∧
      H_new.charpoly ≠ G_tilde_m.charpoly ∧
      IsOrthKrylovDecomp A U_old H_hat_old u_hat_old c_old ∧
      Q_hat_oldᴴ * Q_hat_old = 1 ∧
      LinearMap.range Q_hat_old.toEuclideanLin = LinearMap.range U_old.toEuclideanLin ∧
      IsOrderedSchurPartition H_hat_old V_ℓ V_perp S_ℓ S_ℓperp S_perp ∧
      (∀ μ : ℂ, S_ℓ.charpoly.IsRoot μ → ¬ S_perp.charpoly.IsRoot μ) ∧
      V_ℓᴴ * V_ℓ = 1 ∧
      S_ℓ.IsUpperTriangular ∧
      (Q_hat_oldᴴ * A * Q_hat_old) * V_ℓ = V_ℓ * S_ℓ ∧
      IsKrylovExpansion A (by decide : 1 < 2) (U_old * V_ℓ) S_ℓ u_hat_old (V_ℓᴴ *ᵥ c_old)
        U_new H_new u_new_raw c_new ∧
      IsOrthKrylovDecomp A U_new (correctedKrylovMatrix U_new H_new u_new_raw c_new)
        (correctedNextVec U_new u_new_raw) c_new ∧
      Q_tilde_mᴴ * Q_tilde_m = 1 ∧
      LinearMap.range Q_tilde_m.toEuclideanLin = LinearMap.range U_new.toEuclideanLin ∧
      IsKrylovExpansion A (by decide : 1 < 2) (Q_hat_old * V_ℓ) S_ℓ u_hat_old
        (V_ℓᴴ *ᵥ (((Q_hat_oldᴴ * U_old)⁻¹)ᴴ *ᵥ c_old))
        Q_tilde_m G_tilde_m q_tilde_next c_tilde_m ∧
      IsOrthonormalKrylovDecomp A Q_tilde_m G_tilde_m q_tilde_next c_tilde_m ∧
      AreEquivalentKrylovDecomps Q_tilde_m q_tilde_next Q_tilde_m
        (correctedNextVec U_new u_new_raw) ∧
      G_tilde_m.charpoly = (correctedKrylovMatrix U_new H_new u_new_raw c_new).charpoly := by
  intro A U_old Q_hat_old H_hat_old u_hat_old c_old V_ℓ V_perp S_ℓ S_ℓperp S_perp
    U_new H_new u_new_raw c_new Q_tilde_m G_tilde_m q_tilde_next c_tilde_m
  let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 1]]
  let R_inv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, -1], ![0, 1]]
  have hRR : R * R_inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, R_inv, Matrix.mul_apply]
  have hR_invR : R_inv * R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, R_inv, Matrix.mul_apply]
  have hU_old_eq : U_old = Q_hat_old * R := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U_old, Q_hat_old, R, Matrix.mul_apply]
  have hU_new_eq : U_new = Q_tilde_m * R := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U_new, Q_tilde_m, R, Matrix.mul_apply]
  have hQ_old_orth : Q_hat_oldᴴ * Q_hat_old = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q_hat_old, Matrix.mul_apply, Fin.sum_univ_three]
  have hQ_tilde_orth : Q_tilde_mᴴ * Q_tilde_m = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q_tilde_m, Matrix.mul_apply, Fin.sum_univ_three]
  have hU_old_not_orth : U_oldᴴ * U_old ≠ 1 := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    simp [U_old, Matrix.mul_apply, Fin.sum_univ_three] at h01
  have hU_new_not_orth : U_newᴴ * U_new ≠ 1 := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    simp [U_new, Matrix.mul_apply, Fin.sum_univ_three] at h01
  have hU_old_inj : Function.Injective U_old.mulVec := fun x y hxy ↦ by
    have h1 := congrArg (R_inv * Q_hat_oldᴴ).mulVec hxy
    have hmat : (R_inv * Q_hat_oldᴴ) * U_old = 1 := by
      rw [hU_old_eq, ← Matrix.mul_assoc, Matrix.mul_assoc R_inv, hQ_old_orth, Matrix.mul_one,
        hR_invR]
    simpa only [Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec] using h1
  have hU_new_inj : Function.Injective U_new.mulVec := fun x y hxy ↦ by
    have h1 := congrArg (R_inv * Q_tilde_mᴴ).mulVec hxy
    have hmat : (R_inv * Q_tilde_mᴴ) * U_new = 1 := by
      rw [hU_new_eq, ← Matrix.mul_assoc, Matrix.mul_assoc R_inv, hQ_tilde_orth, Matrix.mul_one,
        hR_invR]
    simpa only [Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec] using h1
  have hOld : IsOrthKrylovDecomp A U_old H_hat_old u_hat_old c_old := by
    refine isOrthKrylovDecomp_iff.mpr ⟨hU_old_inj, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, U_old, H_hat_old, u_hat_old, c_old, Matrix.mul_apply, Fin.sum_univ_three,
          Matrix.vecMulVec_apply, EuclideanSpace.single]
      norm_num
    · ext j
      fin_cases j <;>
        simp [U_old, u_hat_old, Matrix.mulVec, dotProduct, EuclideanSpace.single]
  have hQ_old_range : LinearMap.range Q_hat_old.toEuclideanLin =
      LinearMap.range U_old.toEuclideanLin := range_eq_of_eq_mul_unit hU_old_eq hRR
  have hQ_tilde_range : LinearMap.range Q_tilde_m.toEuclideanLin =
      LinearMap.range U_new.toEuclideanLin := range_eq_of_eq_mul_unit hU_new_eq hRR
  have hschur : IsOrderedSchurPartition H_hat_old V_ℓ V_perp S_ℓ S_ℓperp S_perp := by
    refine isOrderedSchurPartition_iff.mpr ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j; simp [V_ℓ, Matrix.mul_apply]
    · ext i j; fin_cases i; fin_cases j; simp [V_perp, Matrix.mul_apply]
    · ext i j; fin_cases i; fin_cases j; simp [V_ℓ, V_perp, Matrix.mul_apply]
    · intro i j hij; fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)
    · intro i j hij; fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)
    · ext i j; fin_cases i <;> fin_cases j <;> simp [H_hat_old, V_ℓ, S_ℓ, Matrix.mul_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [H_hat_old, V_ℓ, V_perp, S_ℓperp, S_perp, Matrix.mul_apply]
  have hdisj : ∀ μ : ℂ, S_ℓ.charpoly.IsRoot μ → ¬ S_perp.charpoly.IsRoot μ := by
    intro μ h1 h2
    have hμ1 := (isRoot_charpoly_iff_exists_diag_eq hschur.2.2.2.2.1 μ).mp h1
    have hμ2 := (isRoot_charpoly_iff_exists_diag_eq hschur.2.2.2.2.2.1 μ).mp h2
    rcases hμ1 with ⟨i, hi⟩
    rcases hμ2 with ⟨j, hj⟩
    fin_cases i; fin_cases j
    have h1' : (1 : ℂ) = μ := by simpa [S_ℓ] using hi
    have h2' : (2 : ℂ) = μ := by simpa [S_perp] using hj
    rw [← h1'] at h2'
    norm_num at h2'
  have hGV : (Q_hat_oldᴴ * A * Q_hat_old) * V_ℓ = V_ℓ * S_ℓ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q_hat_old, A, V_ℓ, S_ℓ, Matrix.mul_apply, Fin.sum_univ_three]
  have hAU_new : A * U_new = U_new * H_new + Matrix.vecMulVec u_new_raw.ofLp (star c_new) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, U_new, H_new, u_new_raw, c_new, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.vecMulVec_apply, EuclideanSpace.single]
    norm_num
  have hExpRand : IsKrylovExpansion A (by decide : 1 < 2) (U_old * V_ℓ) S_ℓ u_hat_old
      (V_ℓᴴ *ᵥ c_old) U_new H_new u_new_raw c_new := by
    refine isKrylovExpansion_iff.mpr
      ⟨(hOld.compress_of_isOrderedSchurPartition hschur).2.1, hU_new_inj, hAU_new, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
    · intro j; fin_cases j; ext i
      fin_cases i <;> simp [U_new, U_old, V_ℓ, Matrix.col_apply]
    · refine ⟨1, ![1], one_ne_zero, ?_⟩
      ext i
      fin_cases i <;>
        simp [U_new, U_old, V_ℓ, u_hat_old, Matrix.col_apply, EuclideanSpace.single]
    · intro i k hk hik; omega
    · intro k hk hk1; omega
    · intro j hj; fin_cases j <;> simp_all [c_new]
    · simp [c_new]
  have hNewRand : IsOrthKrylovDecomp A U_new (correctedKrylovMatrix U_new H_new u_new_raw c_new)
      (correctedNextVec U_new u_new_raw) c_new :=
    isOrthKrylovDecomp_correctedKrylovMatrix hU_new_inj hAU_new
  have hStdOld := hOld.isOrthonormalKrylovDecomp_of_orthonormal_basis hQ_old_orth hQ_old_range
  have hStdComp := hStdOld.compress hschur.2.1 hGV
  have hAQ_tilde : A * Q_tilde_m =
      Q_tilde_m * G_tilde_m + Matrix.vecMulVec q_tilde_next.ofLp (star c_tilde_m) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Q_tilde_m, G_tilde_m, q_tilde_next, c_tilde_m, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.vecMulVec_apply, EuclideanSpace.single]
  have hNewStd : IsOrthonormalKrylovDecomp A Q_tilde_m G_tilde_m q_tilde_next c_tilde_m := by
    refine isOrthonormalKrylovDecomp_iff.mpr ⟨hQ_tilde_orth, hAQ_tilde, ?_⟩
    ext j
    fin_cases j <;>
      simp [Q_tilde_m, q_tilde_next, Matrix.mulVec, dotProduct, EuclideanSpace.single]
  have hExpStd : IsKrylovExpansion A (by decide : 1 < 2) (Q_hat_old * V_ℓ) S_ℓ u_hat_old
      (V_ℓᴴ *ᵥ (((Q_hat_oldᴴ * U_old)⁻¹)ᴴ *ᵥ c_old))
      Q_tilde_m G_tilde_m q_tilde_next c_tilde_m := by
    refine isKrylovExpansion_iff.mpr
      ⟨(isOrthonormalKrylovDecomp_iff.mp hStdComp).2.1, hNewStd.isOrthKrylovDecomp.1,
        hAQ_tilde, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; fin_cases j; ext i
      fin_cases i <;> simp [Q_tilde_m, Q_hat_old, V_ℓ, Matrix.col_apply]
    · refine ⟨1, ![0], one_ne_zero, ?_⟩
      ext i
      fin_cases i <;>
        simp [Q_tilde_m, Q_hat_old, V_ℓ, u_hat_old, Matrix.col_apply, EuclideanSpace.single]
    · intro i k hk hik; omega
    · intro k hk hk1; omega
    · intro j hj; fin_cases j <;> simp_all [c_tilde_m]
    · simp [c_tilde_m]
  have hcorr_ne : correctedKrylovMatrix U_new H_new u_new_raw c_new ≠ H_new := by
    intro h_eq
    have hsim_vec : similarityCorrectionVec U_new u_new_raw = EuclideanSpace.single 0 1 := by
      have hproj : U_new.toEuclideanLin (EuclideanSpace.single 0 1) =
          EuclideanSpace.single 0 1 := by
        apply WithLp.ofLp_injective 2; ext i
        fin_cases i <;> simp [U_new, Matrix.toLpLin_apply, EuclideanSpace.single]
      have he1_orth :
          U_newᴴ *ᵥ (EuclideanSpace.single 1 1 : EuclideanSpace ℂ (Fin 3)).ofLp = 0 := by
        ext j
        fin_cases j <;> simp [U_new, Matrix.mulVec, dotProduct, EuclideanSpace.single]
      have hpinv_U : U_new.pinv * U_new = 1 := by
        have hdet : IsUnit (U_newᴴ * U_new).det := (Matrix.isUnit_iff_isUnit_det _).mp
          ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective U_new).mpr hU_new_inj)
        rw [Matrix.pinv_eq_of_mulVec_injective hU_new_inj, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ hdet]
      have hsplit : u_new_raw = U_new.toEuclideanLin (EuclideanSpace.single 0 1) +
          EuclideanSpace.single 1 1 := by rw [hproj]
      rw [hsplit, similarityCorrectionVec_def, map_add,
        ← similarityCorrectionVec_def U_new (EuclideanSpace.single 1 1),
        similarityCorrectionVec_eq_zero_of_orth he1_orth, add_zero]
      simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        hpinv_U, Matrix.toLpLin_one, LinearMap.id_apply]
    have h01 := congr_fun (congr_fun h_eq 0) 1
    rw [correctedKrylovMatrix_def, hsim_vec] at h01
    simp [Matrix.vecMulVec_apply, EuclideanSpace.single, c_new] at h01
  have hchar_ne : H_new.charpoly ≠ G_tilde_m.charpoly := by
    intro h_eq
    have hev := congrArg (Polynomial.eval (1 : ℂ)) h_eq
    have hH1 : H_new.charpoly.eval (1 : ℂ) = 1 := by
      rw [Matrix.eval_charpoly, Matrix.det_fin_two]
      simp [H_new]
    have hG1 : G_tilde_m.charpoly.eval (1 : ℂ) = 0 := by
      rw [Matrix.eval_charpoly, Matrix.det_fin_two]
      simp [G_tilde_m]
    rw [hH1, hG1] at hev
    exact one_ne_zero hev
  obtain ⟨heq, hchar, -, -, -⟩ := lemma_aKD (by decide : 1 < 2) hOld hQ_old_orth hQ_old_range
    hschur hdisj hschur.2.1 hschur.2.2.2.2.1 hGV (fun _ ↦ Iff.rfl)
    hExpRand hNewRand rfl hQ_tilde_orth hQ_tilde_range hExpStd hNewStd
  exact ⟨hU_old_not_orth, hU_new_not_orth, hcorr_ne, hchar_ne, hOld, hQ_old_orth, hQ_old_range,
    hschur, hdisj, hschur.2.1, hschur.2.2.2.2.1, hGV, hExpRand, hNewRand, hQ_tilde_orth,
    hQ_tilde_range, hExpStd, hNewStd, heq, hchar⟩

end Witness

end Papers.arxiv_2601_10248
