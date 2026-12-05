module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Binkowski, "Practical lower bounds
   for hybrid quantum interior point methods in linear programming", arXiv:2604.24362,
   https://arxiv.org/abs/2604.24362. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24362.NewtonSystems
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Spectral Conditioning, Hermitian Dilation, and Ritz Lower Bounds (`arXiv:2604.24362`)

This module formalizes the spectral and numerical linear algebra foundations of `arXiv:2604.24362`
(Footnote 2 at `main.tex:423` and Section 4.3 at `main.tex:522-537`):

## Main results

- `toEuclideanCLM_norm_eq_matrixSigmaMax`, `matrixSigmaMin_mul_norm_le_norm_toEuclideanLin`,
  `matrixCondNumber_eq_sigmaMax_div_sigmaMin`, `one_le_matrixCondNumber`,
  `matrixCondNumber_eq_eigMax_div_eigMin_of_posDef`: exact bridges between `matrixSigmaMax`,
  `matrixSigmaMin`, `matrixCondNumber` (`TauCeti.conditionNumber`), operator norms, and eigenvalues.
- `hermitianDilation_isHermitian`, `hermitianDilation_isUnit_iff`,
  `hermitianDilation_sparsity_eq`, `hermitianDilation_sigmaMax_eq`,
  `hermitianDilation_sigmaMin_eq`, `hermitianDilation_condNumber_eq`: non-Hermitian dilation
  `M̃ = [[0, M], [Mᴴ, 0]]` preserves invertibility, sparsity, extremal singular values, and
  condition number (Footnote 2, `main.tex:423`).
- `one_add_mul_transpose_eigenvalues_eq`, `one_add_mul_transpose_condNumber_eq`,
  `one_add_mul_transpose_condNumber_eq_of_le`, `one_add_mul_transpose_condNumber_eq_of_lt`,
  `mnesCanonical_condNumber_eq_of_le`, `mnesCanonical_condNumber_eq_of_lt`: MNES canonical-iterate
  eigenvalue identity `λᵢ(M̂) = 1 + σᵢ(F̄)²` and condition-number formulas including the `n - m < m`
  rank-deficiency case (`main.tex:524-528`).
- `ritz_le_matrixSigmaMax`, `matrixSigmaMin_le_ritz`,
  `matrixSigmaMin_le_finset_inf_unit_sample`, `finset_sup_unit_sample_le_matrixSigmaMax`,
  `condNumber_lower_bound_of_sigma_bounds`, `mnesCanonical_condNumber_lower_bound`,
  `mnesCanonical_condNumber_lower_bound_of_lt`: Krylov/Ritz interlacing and finite unit-vector
  sampling guarantees showing that underestimated `σ_max` and overestimated `σ_min` always yield a
  rigorous lower bound on the true condition number (`main.tex:529-537`).
-/

public section

namespace Papers.arxiv_2604_24362

open Matrix
open scoped InnerProductSpace

section PrivateEuclideanHelpers

private lemma ofLp_toEuclideanLin_eq {ι κ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ 𝕜) (x : EuclideanSpace 𝕜 κ) :
    (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := by
  rfl

private lemma toEuclideanLin_mul_eq {ι κ ν 𝕜 : Type*} [RCLike 𝕜]
    [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν]
    (A : Matrix ι κ 𝕜) (B : Matrix κ ν 𝕜) :
    (A * B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin := by
  ext x i
  simp [mulVec_mulVec]

private lemma toEuclideanLin_one_eq {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] :
    (1 : Matrix ι ι 𝕜).toEuclideanLin = LinearMap.id := by
  ext x i
  simp

private lemma mem_spanIndices_univ {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (e : OrthonormalBasis (Fin n) 𝕜 E) (x : E) :
    x ∈ e.spanIndices Set.univ :=
  e.mem_spanIndices_iff.mpr fun i hi ↦ absurd (Set.mem_univ i) hi

end PrivateEuclideanHelpers

section SingularValueAndNormBridges

/-- `matrixSigmaMax` is non-negative. -/
theorem matrixSigmaMax_nonneg {ι κ 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    [DecidableEq κ] (M : Matrix ι κ 𝕜) :
    0 ≤ matrixSigmaMax M := by
  rw [matrixSigmaMax_eq]
  exact M.toEuclideanLin.singularValues_nonneg 0

/-- `matrixSigmaMin` is non-negative. -/
theorem matrixSigmaMin_nonneg {ι κ 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    [DecidableEq κ] (M : Matrix ι κ 𝕜) :
    0 ≤ matrixSigmaMin M := by
  rw [matrixSigmaMin_eq]
  exact M.toEuclideanLin.singularValues_nonneg _

/-- The largest singular value is preserved under conjugate transpose: `σ_max(Mᴴ) = σ_max(M)`. -/
theorem matrixSigmaMax_conjTranspose {ι κ 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix ι κ 𝕜) :
    matrixSigmaMax Mᴴ = matrixSigmaMax M := by
  rw [matrixSigmaMax_eq, matrixSigmaMax_eq, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.singularValues_adjoint]

/-- The smallest singular value is preserved under conjugate transpose: `σ_min(Mᴴ) = σ_min(M)`. -/
theorem matrixSigmaMin_conjTranspose {ι κ 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix ι κ 𝕜) :
    matrixSigmaMin Mᴴ = matrixSigmaMin M := by
  rw [matrixSigmaMin_eq, matrixSigmaMin_eq, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.singularValues_adjoint, min_comm]

/-- Upper bound `‖M x‖ ≤ σ_max(M) · ‖x‖` for all vectors `x`. -/
theorem norm_toEuclideanLin_le_matrixSigmaMax {ι κ 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    [DecidableEq κ] (M : Matrix ι κ 𝕜) (x : EuclideanSpace 𝕜 κ) :
    ‖M.toEuclideanLin x‖ ≤ matrixSigmaMax M * ‖x‖ := by
  rw [matrixSigmaMax_eq]
  have hx : x ∈ M.toEuclideanLin.rightSingularBasis.spanIndices {i | 0 ≤ (i : ℕ)} := by
    have hset : ({i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 κ)) | 0 ≤ (i : ℕ)} : Set _) =
        Set.univ := by
      ext i; simp
    rw [hset]
    exact mem_spanIndices_univ _ x
  exact M.toEuclideanLin.norm_apply_le_singularValues_mul_norm hx

/-- Unit-vector upper bound: for `‖u‖ = 1`, `‖M u‖ ≤ σ_max(M)`. -/
theorem norm_toEuclideanLin_le_matrixSigmaMax_of_unit {ι κ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype κ] [DecidableEq κ] (M : Matrix ι κ 𝕜) {u : EuclideanSpace 𝕜 κ}
    (hu : ‖u‖ = 1) :
    ‖M.toEuclideanLin u‖ ≤ matrixSigmaMax M := by
  simpa [hu] using norm_toEuclideanLin_le_matrixSigmaMax M u

/-- Attainment of `σ_max(M)` on a unit right singular vector when `κ` is nonempty. -/
theorem exists_unit_norm_toEuclideanLin_eq_matrixSigmaMax {ι κ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty κ] (M : Matrix ι κ 𝕜) :
    ∃ u : EuclideanSpace 𝕜 κ, ‖u‖ = 1 ∧ ‖M.toEuclideanLin u‖ = matrixSigmaMax M := by
  have hpos : 0 < Module.finrank 𝕜 (EuclideanSpace 𝕜 κ) := by
    rw [finrank_euclideanSpace]
    exact Fintype.card_pos
  let i₀ : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 κ)) := ⟨0, hpos⟩
  refine ⟨M.toEuclideanLin.rightSingularBasis i₀,
    M.toEuclideanLin.rightSingularBasis.orthonormal.1 i₀, ?_⟩
  rw [matrixSigmaMax_eq]
  exact M.toEuclideanLin.norm_apply_rightSingularBasis i₀

/-- Lower bound `σ_min(M) · ‖x‖ ≤ ‖M x‖` for tall or square matrices (`|κ| ≤ |ι|`). -/
theorem matrixSigmaMin_mul_norm_le_norm_toEuclideanLin {ι κ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype κ] [DecidableEq κ] (M : Matrix ι κ 𝕜)
    (hcard : Fintype.card κ ≤ Fintype.card ι) (x : EuclideanSpace 𝕜 κ) :
    matrixSigmaMin M * ‖x‖ ≤ ‖M.toEuclideanLin x‖ := by
  rw [matrixSigmaMin_eq, min_eq_right hcard]
  by_cases hκ : IsEmpty κ
  · have hx0 : x = 0 := Subsingleton.elim x 0
    simp [hx0]
  · have hpos : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hκ)
    have hset :
        ({i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 κ)) | (i : ℕ) ≤ Fintype.card κ - 1} :
          Set _) = Set.univ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hi : (i : ℕ) < Fintype.card κ := by
        simpa [finrank_euclideanSpace] using i.isLt
      omega
    have hx : x ∈ M.toEuclideanLin.rightSingularBasis.spanIndices
        {i | (i : ℕ) ≤ Fintype.card κ - 1} := by
      rw [hset]
      exact mem_spanIndices_univ _ x
    exact M.toEuclideanLin.singularValues_mul_norm_le_norm_apply hx

/-- Unit-vector lower bound: for tall or square `M` (`|κ| ≤ |ι|`) and `‖u‖ = 1`,
`σ_min(M) ≤ ‖M u‖`. -/
theorem matrixSigmaMin_le_norm_toEuclideanLin_of_unit {ι κ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype κ] [DecidableEq κ] (M : Matrix ι κ 𝕜)
    (hcard : Fintype.card κ ≤ Fintype.card ι) {u : EuclideanSpace 𝕜 κ} (hu : ‖u‖ = 1) :
    matrixSigmaMin M ≤ ‖M.toEuclideanLin u‖ := by
  simpa [hu] using matrixSigmaMin_mul_norm_le_norm_toEuclideanLin M hcard u

/-- Attainment of `σ_min(M)` on a unit right singular vector for tall or square `M`
with nonempty `κ`. -/
theorem exists_unit_norm_toEuclideanLin_eq_matrixSigmaMin {ι κ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty κ] (M : Matrix ι κ 𝕜)
    (hcard : Fintype.card κ ≤ Fintype.card ι) :
    ∃ u : EuclideanSpace 𝕜 κ, ‖u‖ = 1 ∧ ‖M.toEuclideanLin u‖ = matrixSigmaMin M := by
  have hpos : 0 < Fintype.card κ := Fintype.card_pos
  have hlt : Fintype.card κ - 1 < Module.finrank 𝕜 (EuclideanSpace 𝕜 κ) := by
    rw [finrank_euclideanSpace]
    omega
  let iLast : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 κ)) := ⟨Fintype.card κ - 1, hlt⟩
  refine ⟨M.toEuclideanLin.rightSingularBasis iLast,
    M.toEuclideanLin.rightSingularBasis.orthonormal.1 iLast, ?_⟩
  rw [matrixSigmaMin_eq, min_eq_right hcard]
  exact M.toEuclideanLin.norm_apply_rightSingularBasis iLast

/-- For any square matrix `M`, the Euclidean operator norm equals `matrixSigmaMax M`. -/
theorem toEuclideanCLM_norm_eq_matrixSigmaMax {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι 𝕜) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) M‖ = matrixSigmaMax M := by
  by_cases hι : IsEmpty ι
  · have hM0 : M = 0 := Subsingleton.elim M 0
    subst hM0
    simp [matrixSigmaMax_eq]
  · have : Nonempty ι := not_isEmpty_iff.mp hι
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (matrixSigmaMax_nonneg M) fun x ↦ ?_
      rw [Matrix.toEuclideanCLM_apply]
      exact norm_toEuclideanLin_le_matrixSigmaMax M x
    · obtain ⟨u, hu, hMu⟩ := exists_unit_norm_toEuclideanLin_eq_matrixSigmaMax M
      have hle := (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) M).le_opNorm u
      rw [Matrix.toEuclideanCLM_apply, hu, mul_one, hMu] at hle
      exact hle

/-- Invertibility of `M` implies `0 < matrixSigmaMin M` on any nonempty index set. -/
theorem matrixSigmaMin_pos_of_isUnit {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι 𝕜} (hM : IsUnit M) :
    0 < matrixSigmaMin M := by
  have hinj : Function.Injective M.toEuclideanLin := by
    obtain ⟨N, hNM⟩ := hM.exists_left_inv
    intro x y hxy
    have h1 := congrArg N.toEuclideanLin hxy
    have hcomp : N.toEuclideanLin.comp M.toEuclideanLin = LinearMap.id := by
      rw [← toEuclideanLin_mul_eq, hNM, toEuclideanLin_one_eq]
    have h2 : (N.toEuclideanLin.comp M.toEuclideanLin) x =
        (N.toEuclideanLin.comp M.toEuclideanLin) y := h1
    simpa [hcomp] using h2
  have hpos := (M.toEuclideanLin.injective_iff_forall_lt_finrank_singularValues_pos.mp hinj)
    (Fintype.card ι - 1) (by rw [finrank_euclideanSpace]; have := Fintype.card_pos (α := ι); omega)
  simpa [matrixSigmaMin_eq] using hpos

/-- For an invertible square matrix `M` on a nonempty index set,
`‖Ring.inverse (toEuclideanCLM M)‖ = (matrixSigmaMin M)⁻¹`. -/
theorem toEuclideanCLM_inv_norm_eq_inv_matrixSigmaMin {ι 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι 𝕜} (hM : IsUnit M) :
    ‖Ring.inverse (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) M)‖ = (matrixSigmaMin M)⁻¹ := by
  set T := Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) M
  have hTunit : IsUnit T := hM.map (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜)).toRingHom
  obtain ⟨uT, huT⟩ := hTunit
  have hinv_eq : Ring.inverse T = (uT⁻¹ : _) := by
    rw [← huT, Ring.inverse_unit]
  have hleft : Ring.inverse T * T = 1 := by
    rw [hinv_eq, ← huT]; exact uT.inv_mul
  have hright : T * Ring.inverse T = 1 := by
    rw [hinv_eq, ← huT]; exact uT.mul_inv
  have hσpos : 0 < matrixSigmaMin M := matrixSigmaMin_pos_of_isUnit hM
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσpos.le) fun y ↦ ?_
    let x := Ring.inverse T y
    have hTx : T x = y := by
      change (T * Ring.inverse T) y = y
      rw [hright]; rfl
    have hlow : matrixSigmaMin M * ‖x‖ ≤ ‖T x‖ := by
      rw [Matrix.toEuclideanCLM_apply]
      exact matrixSigmaMin_mul_norm_le_norm_toEuclideanLin M le_rfl x
    rw [hTx] at hlow
    calc ‖x‖ = (matrixSigmaMin M)⁻¹ * (matrixSigmaMin M * ‖x‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hσpos.ne', one_mul]
      _ ≤ (matrixSigmaMin M)⁻¹ * ‖y‖ :=
          mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hσpos.le)
  · obtain ⟨u, hu, hMu⟩ := exists_unit_norm_toEuclideanLin_eq_matrixSigmaMin M le_rfl
    have hTu_norm : ‖T u‖ = matrixSigmaMin M := by
      rw [Matrix.toEuclideanCLM_apply]
      exact hMu
    have hinv_Tu : Ring.inverse T (T u) = u := by
      change (Ring.inverse T * T) u = u
      rw [hleft]; rfl
    have hle := (Ring.inverse T).le_opNorm (T u)
    rw [hinv_Tu, hu, hTu_norm] at hle
    exact (inv_le_iff_one_le_mul₀' hσpos).mpr (by simpa [mul_comm] using hle)

/-- Condition number formula `κ(M) = σ_max(M) / σ_min(M)` for invertible square matrices
(`main.tex:529`). -/
theorem matrixCondNumber_eq_sigmaMax_div_sigmaMin {ι 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι 𝕜} (hM : IsUnit M) :
    matrixCondNumber M = matrixSigmaMax M / matrixSigmaMin M := by
  rw [matrixCondNumber_eq, TauCeti.conditionNumber_def,
    toEuclideanCLM_norm_eq_matrixSigmaMax,
    toEuclideanCLM_inv_norm_eq_inv_matrixSigmaMin hM, div_eq_mul_inv]

/-- Every invertible square matrix on a nonempty index set has condition number `κ(M) ≥ 1`. -/
theorem one_le_matrixCondNumber {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι 𝕜} (hM : IsUnit M) :
    1 ≤ matrixCondNumber M := by
  rw [matrixCondNumber_eq]
  have hT : IsUnit (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) M) :=
    hM.map (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜)).toRingHom
  exact TauCeti.one_le_conditionNumber hT

/-- For any real symmetric positive definite matrix `H` on a nonempty index set,
`κ(H) = λ_max(H) / λ_min(H)` using the sorted antitone eigenvalues of `H.toEuclideanLin`. -/
theorem matrixCondNumber_eq_eigMax_div_eigMin_of_posDef {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    let hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH.1
    let hn : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
    matrixCondNumber H =
      hSym.eigenvalues hn ⟨0, Fintype.card_pos⟩ /
        hSym.eigenvalues hn ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  dsimp only
  set hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH.1
  set hn : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  have hpos_eig : ∀ i : Fin (Fintype.card ι), 0 < hSym.eigenvalues hn i := by
    intro i
    let e := hSym.eigenvectorBasis hn
    have hev : H.toEuclideanLin (e i) = (hSym.eigenvalues hn i) • e i :=
      hSym.apply_eigenvectorBasis hn i
    have hnorm : ‖e i‖ = 1 := e.orthonormal.1 i
    have hne : (e i).ofLp ≠ 0 := by
      intro h0
      have : e i = 0 := by ext k; exact congr_fun h0 k
      rw [this, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hquad := hH.re_dotProduct_pos hne
    have hinner : ⟪e i, H.toEuclideanLin (e i)⟫_ℝ = hSym.eigenvalues hn i := by
      rw [hev, inner_smul_right, real_inner_self_eq_norm_sq, hnorm]
      simp
    have hdot : RCLike.re (star (e i).ofLp ⬝ᵥ (H *ᵥ (e i).ofLp)) = hSym.eigenvalues hn i := by
      have h1 : ⟪e i, H.toEuclideanLin (e i)⟫_ℝ = star (e i).ofLp ⬝ᵥ (H *ᵥ (e i).ofLp) := by
        rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
        simp
      rw [RCLike.re_to_real, ← h1, hinner]
    linarith
  have hσ_eq : ∀ i : Fin (Fintype.card ι),
      H.toEuclideanLin.singularValues i = hSym.eigenvalues hn i := by
    intro i
    let e := hSym.eigenvectorBasis hn
    have hanti_sq : Antitone (fun k : Fin (Fintype.card ι) ↦ hSym.eigenvalues hn k ^ 2) := by
      intro a b hab
      have hle := hSym.eigenvalues_antitone hn hab
      have hpa := (hpos_eig a).le
      have hpb := (hpos_eig b).le
      nlinarith
    have heig_sq : ∀ k : Fin (Fintype.card ι),
        (LinearMap.adjoint H.toEuclideanLin ∘ₗ H.toEuclideanLin) (e k) =
          (hSym.eigenvalues hn k ^ 2) • e k := by
      intro k
      have hadj : LinearMap.adjoint H.toEuclideanLin = H.toEuclideanLin := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hH.1.eq]
      rw [LinearMap.comp_apply, hadj, hSym.apply_eigenvectorBasis hn k,
        map_smul, hSym.apply_eigenvectorBasis hn k, smul_smul, sq]
      simp [e]
    have hsq := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      H.toEuclideanLin e hanti_sq heig_sq i
    have h1 := H.toEuclideanLin.singularValues_nonneg i
    have h2 := (hpos_eig i).le
    nlinarith
  rw [matrixCondNumber_eq_sigmaMax_div_sigmaMin hH.isUnit, matrixSigmaMax_eq, matrixSigmaMin_eq,
    min_self]
  have h0 := hσ_eq ⟨0, Fintype.card_pos⟩
  have hL := hσ_eq ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  rw [h0, hL]

end SingularValueAndNormBridges

section HermitianDilationTheorems

/-- The Hermitian dilation `M̃ = [[0, M], [Mᴴ, 0]]` is Hermitian (Footnote 2, `main.tex:423`). -/
theorem hermitianDilation_isHermitian {ι 𝕜 : Type*} [RCLike 𝕜] (M : Matrix ι ι 𝕜) :
    (hermitianDilation M).IsHermitian := by
  rw [hermitianDilation_eq_fromBlocks, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
    conjTranspose_zero, conjTranspose_conjTranspose]

/-- The Hermitian dilation `M̃` is non-singular if and only if `M` is non-singular
(Footnote 2, `main.tex:423`). -/
theorem hermitianDilation_isUnit_iff {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι 𝕜) :
    IsUnit (hermitianDilation M) ↔ IsUnit M := by
  constructor
  · intro h
    obtain ⟨B, hBM⟩ := h.exists_right_inv
    have hblk : M * B.toBlocks₂₁ = 1 := by
      have hB : B = Matrix.fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ :=
        (Matrix.fromBlocks_toBlocks B).symm
      rw [hB, hermitianDilation_eq_fromBlocks, Matrix.fromBlocks_multiply] at hBM
      have h1 := congrArg Matrix.toBlocks₁₁ hBM
      have h1_one : (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) 𝕜).toBlocks₁₁ = 1 := by
        ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
      simpa [h1_one] using h1
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : M.det * B.toBlocks₂₁.det = 1 := by
      rw [← Matrix.det_mul, hblk, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (by rw [hdet]; exact one_ne_zero))
  · intro hM
    obtain ⟨N, hMN⟩ := hM.exists_right_inv
    obtain ⟨N', hN'M⟩ := hM.exists_left_inv
    have hNN' : N' = N := by
      calc N' = N' * (M * N) := by rw [hMN, Matrix.mul_one]
        _ = (N' * M) * N := by rw [Matrix.mul_assoc]
        _ = N := by rw [hN'M, Matrix.one_mul]
    subst hNN'
    have hMN_conj : Mᴴ * N'ᴴ = 1 := by
      rw [← conjTranspose_mul, hN'M, conjTranspose_one]
    have hN'M_conj : N'ᴴ * Mᴴ = 1 := by
      rw [← conjTranspose_mul, hMN, conjTranspose_one]
    let invM : Matrix (ι ⊕ ι) (ι ⊕ ι) 𝕜 := Matrix.fromBlocks 0 N'ᴴ N' 0
    have hmul_r : hermitianDilation M * invM = 1 := by
      simp [hermitianDilation_eq_fromBlocks, invM, Matrix.fromBlocks_multiply, hMN, hMN_conj,
        Matrix.fromBlocks_one]
    have hmul_l : invM * hermitianDilation M = 1 := by
      simp [hermitianDilation_eq_fromBlocks, invM, Matrix.fromBlocks_multiply, hN'M, hN'M_conj,
        Matrix.fromBlocks_one]
    exact ⟨⟨hermitianDilation M, invM, hmul_r, hmul_l⟩, rfl⟩

/-- The Hermitian dilation `M̃` has the exact same sparsity as `M`: `s(M̃) = s(M)`
(Footnote 2, `main.tex:423`). -/
theorem hermitianDilation_sparsity_eq {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
    (M : Matrix ι ι 𝕜) :
    matrixSparsity (hermitianDilation M) = matrixSparsity M := by
  classical
  have hrow_inl : ∀ i : ι, rowSparsity (hermitianDilation M) (.inl i) = rowSparsity M i := by
    intro i
    rw [rowSparsity_eq_card, rowSparsity_eq_card]
    refine Finset.card_bij (fun c _ ↦ match c with | .inl j => j | .inr j => j) ?_ ?_ ?_
    · rintro (j | j) hj
      · rw [Finset.mem_filter, hermitianDilation_apply_inl_inl] at hj
        exact absurd rfl hj.2
      · rw [Finset.mem_filter, hermitianDilation_apply_inl_inr] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩
    · rintro (j₁ | j₁) hj₁ (j₂ | j₂) hj₂ h
      · rw [Finset.mem_filter, hermitianDilation_apply_inl_inl] at hj₁; exact absurd rfl hj₁.2
      · rw [Finset.mem_filter, hermitianDilation_apply_inl_inl] at hj₁; exact absurd rfl hj₁.2
      · rw [Finset.mem_filter, hermitianDilation_apply_inl_inl] at hj₂; exact absurd rfl hj₂.2
      · exact congrArg Sum.inr h
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨Sum.inr j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [hermitianDilation_apply_inl_inr]
      exact hj.2
  have hrow_inr : ∀ i : ι, rowSparsity (hermitianDilation M) (.inr i) = colSparsity M i := by
    intro i
    rw [rowSparsity_eq_card, colSparsity_eq_card]
    refine Finset.card_bij (fun c _ ↦ match c with | .inl j => j | .inr j => j) ?_ ?_ ?_
    · rintro (j | j) hj
      · rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa [hermitianDilation_apply_inr_inl, conjTranspose_apply] using hj.2
      · rw [Finset.mem_filter, hermitianDilation_apply_inr_inr] at hj
        exact absurd rfl hj.2
    · rintro (j₁ | j₁) hj₁ (j₂ | j₂) hj₂ h
      · exact congrArg Sum.inl h
      · rw [Finset.mem_filter, hermitianDilation_apply_inr_inr] at hj₂; exact absurd rfl hj₂.2
      · rw [Finset.mem_filter, hermitianDilation_apply_inr_inr] at hj₁; exact absurd rfl hj₁.2
      · rw [Finset.mem_filter, hermitianDilation_apply_inr_inr] at hj₁; exact absurd rfl hj₁.2
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨Sum.inl j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simpa [hermitianDilation_apply_inr_inl, conjTranspose_apply] using hj.2
  have hcol_eq : ∀ c : ι ⊕ ι,
      colSparsity (hermitianDilation M) c = rowSparsity (hermitianDilation M) c := by
    intro c
    rw [colSparsity_eq_card, rowSparsity_eq_card]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hH := congr_fun (congr_fun (hermitianDilation_isHermitian M).eq c) r
    simp only [conjTranspose_apply] at hH
    rw [← hH]
    simp
  rw [matrixSparsity_eq_max, matrixSparsity_eq_max]
  have hsup_col : Finset.univ.sup (colSparsity (hermitianDilation M)) =
      Finset.univ.sup (rowSparsity (hermitianDilation M)) :=
    Finset.sup_congr rfl fun c _ ↦ hcol_eq c
  rw [hsup_col, max_self]
  apply le_antisymm
  · refine Finset.sup_le fun r _ ↦ ?_
    cases r with
    | inl i =>
      rw [hrow_inl]
      exact le_trans (Finset.le_sup (f := rowSparsity M) (Finset.mem_univ i)) (le_max_left _ _)
    | inr i =>
      rw [hrow_inr]
      exact le_trans (Finset.le_sup (f := colSparsity M) (Finset.mem_univ i)) (le_max_right _ _)
  · rw [max_le_iff]
    refine ⟨Finset.sup_le fun i _ ↦ ?_, Finset.sup_le fun i _ ↦ ?_⟩
    · rw [← hrow_inl i]
      exact Finset.le_sup (f := rowSparsity (hermitianDilation M)) (Finset.mem_univ (Sum.inl i))
    · rw [← hrow_inr i]
      exact Finset.le_sup (f := rowSparsity (hermitianDilation M)) (Finset.mem_univ (Sum.inr i))

/-- Helper: squared norm of `hermitianDilation M` applied to a block vector decomposes as
`‖M x₂‖² + ‖Mᴴ x₁‖²`. -/
private lemma norm_sq_hermitianDilation_apply {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι 𝕜) (x : EuclideanSpace 𝕜 (ι ⊕ ι)) :
    let x₁ : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (fun i ↦ x.ofLp (.inl i))
    let x₂ : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (fun i ↦ x.ofLp (.inr i))
    ‖(hermitianDilation M).toEuclideanLin x‖ ^ 2 =
      ‖M.toEuclideanLin x₂‖ ^ 2 + ‖Mᴴ.toEuclideanLin x₁‖ ^ 2 ∧
    ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
  dsimp only
  set x₁ : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (fun i ↦ x.ofLp (.inl i))
  set x₂ : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (fun i ↦ x.ofLp (.inr i))
  constructor
  · simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, ofLp_toEuclideanLin_eq]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hval : (hermitianDilation M *ᵥ x.ofLp) (.inl i) = (M *ᵥ x₂.ofLp) i := by
        simp [hermitianDilation_apply_inl_inl, hermitianDilation_apply_inl_inr, mulVec, dotProduct,
          Fintype.sum_sum_type, x₂]
      rw [hval]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hval : (hermitianDilation M *ᵥ x.ofLp) (.inr i) = (Mᴴ *ᵥ x₁.ofLp) i := by
        simp [hermitianDilation_apply_inr_inl, hermitianDilation_apply_inr_inr, mulVec, dotProduct,
          Fintype.sum_sum_type, x₁]
      rw [hval]
  · simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x₁, x₂]

/-- The Hermitian dilation `M̃` has the exact same largest singular value `σ_max(M̃) = σ_max(M)`
(Footnote 2, `main.tex:423`). -/
theorem hermitianDilation_sigmaMax_eq {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι 𝕜) :
    matrixSigmaMax (hermitianDilation M) = matrixSigmaMax M := by
  rw [← toEuclideanCLM_norm_eq_matrixSigmaMax, ← toEuclideanCLM_norm_eq_matrixSigmaMax]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have ⟨h1, h2⟩ := norm_sq_hermitianDilation_apply M x
    set x₁ : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (fun i ↦ x.ofLp (.inl i))
    set x₂ : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (fun i ↦ x.ofLp (.inr i))
    have hM2 : ‖M.toEuclideanLin x₂‖ ≤ matrixSigmaMax M * ‖x₂‖ :=
      norm_toEuclideanLin_le_matrixSigmaMax M x₂
    have hM1 : ‖Mᴴ.toEuclideanLin x₁‖ ≤ matrixSigmaMax M * ‖x₁‖ := by
      rw [← matrixSigmaMax_conjTranspose M]
      exact norm_toEuclideanLin_le_matrixSigmaMax Mᴴ x₁
    have hsq : ‖(hermitianDilation M).toEuclideanLin x‖ ^ 2 ≤
        (matrixSigmaMax M * ‖x‖) ^ 2 := by
      rw [h1, mul_pow, h2]
      have hsq1 : ‖Mᴴ.toEuclideanLin x₁‖ ^ 2 ≤ matrixSigmaMax M ^ 2 * ‖x₁‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hM1 2
      have hsq2 : ‖M.toEuclideanLin x₂‖ ^ 2 ≤ matrixSigmaMax M ^ 2 * ‖x₂‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hM2 2
      nlinarith
    have hle : ‖(hermitianDilation M).toEuclideanLin x‖ ≤ matrixSigmaMax M * ‖x‖ := by
      have hnonneg : 0 ≤ matrixSigmaMax M * ‖x‖ :=
        mul_nonneg (matrixSigmaMax_nonneg M) (norm_nonneg x)
      nlinarith [norm_nonneg ((hermitianDilation M).toEuclideanLin x)]
    rw [Matrix.toEuclideanCLM_apply, toEuclideanCLM_norm_eq_matrixSigmaMax]
    exact hle
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    let x : EuclideanSpace 𝕜 (ι ⊕ ι) :=
      WithLp.toLp 2 (fun c ↦ match c with | .inl _ => 0 | .inr i => y.ofLp i)
    have ⟨h1, h2⟩ := norm_sq_hermitianDilation_apply M x
    have hx1 : (WithLp.toLp 2 (fun i ↦ x.ofLp (.inl i)) : EuclideanSpace 𝕜 ι) = 0 := by
      ext i; rfl
    have hx2 : (WithLp.toLp 2 (fun i ↦ x.ofLp (.inr i)) : EuclideanSpace 𝕜 ι) = y := by
      ext i; rfl
    rw [hx1, hx2, map_zero, norm_zero, zero_pow two_ne_zero, add_zero] at h1
    rw [hx1, hx2, norm_zero, zero_pow two_ne_zero, zero_add] at h2
    have hnx : ‖x‖ = ‖y‖ := by nlinarith [norm_nonneg x, norm_nonneg y]
    have hMy : ‖M.toEuclideanLin y‖ = ‖(hermitianDilation M).toEuclideanLin x‖ := by
      nlinarith [norm_nonneg (M.toEuclideanLin y),
        norm_nonneg ((hermitianDilation M).toEuclideanLin x)]
    have hle := (Matrix.toEuclideanCLM (n := ι ⊕ ι) (𝕜 := 𝕜) (hermitianDilation M)).le_opNorm x
    rw [Matrix.toEuclideanCLM_apply] at hle ⊢
    rw [hMy, ← hnx]
    exact hle

/-- The Hermitian dilation `M̃` has the exact same smallest singular value `σ_min(M̃) = σ_min(M)`
(Footnote 2, `main.tex:423`). -/
theorem hermitianDilation_sigmaMin_eq {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (M : Matrix ι ι 𝕜) :
    matrixSigmaMin (hermitianDilation M) = matrixSigmaMin M := by
  apply le_antisymm
  · obtain ⟨u, hu, hMu⟩ := exists_unit_norm_toEuclideanLin_eq_matrixSigmaMin M le_rfl
    let x : EuclideanSpace 𝕜 (ι ⊕ ι) :=
      WithLp.toLp 2 (fun c ↦ match c with | .inl _ => 0 | .inr i => u.ofLp i)
    have ⟨h1, h2⟩ := norm_sq_hermitianDilation_apply M x
    have hx1 : (WithLp.toLp 2 (fun i ↦ x.ofLp (.inl i)) : EuclideanSpace 𝕜 ι) = 0 := by
      ext i; rfl
    have hx2 : (WithLp.toLp 2 (fun i ↦ x.ofLp (.inr i)) : EuclideanSpace 𝕜 ι) = u := by
      ext i; rfl
    rw [hx1, hx2, map_zero, norm_zero, zero_pow two_ne_zero, add_zero] at h1
    rw [hx1, hx2, norm_zero, zero_pow two_ne_zero, zero_add, hu] at h2
    have hnx : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
    have hMx : ‖(hermitianDilation M).toEuclideanLin x‖ = matrixSigmaMin M := by
      nlinarith [norm_nonneg ((hermitianDilation M).toEuclideanLin x),
        norm_nonneg (M.toEuclideanLin u), hMu]
    have hle := matrixSigmaMin_le_norm_toEuclideanLin_of_unit (hermitianDilation M) le_rfl hnx
    linarith
  · obtain ⟨x, hx, hMx⟩ :=
      exists_unit_norm_toEuclideanLin_eq_matrixSigmaMin (hermitianDilation M) le_rfl
    have ⟨h1, h2⟩ := norm_sq_hermitianDilation_apply M x
    set x₁ : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (fun i ↦ x.ofLp (.inl i))
    set x₂ : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (fun i ↦ x.ofLp (.inr i))
    have hM2 : matrixSigmaMin M * ‖x₂‖ ≤ ‖M.toEuclideanLin x₂‖ :=
      matrixSigmaMin_mul_norm_le_norm_toEuclideanLin M le_rfl x₂
    have hM1 : matrixSigmaMin M * ‖x₁‖ ≤ ‖Mᴴ.toEuclideanLin x₁‖ := by
      rw [← matrixSigmaMin_conjTranspose M]
      exact matrixSigmaMin_mul_norm_le_norm_toEuclideanLin Mᴴ le_rfl x₁
    have hsq1 : matrixSigmaMin M ^ 2 * ‖x₁‖ ^ 2 ≤ ‖Mᴴ.toEuclideanLin x₁‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (matrixSigmaMin_nonneg M) (norm_nonneg _)) hM1 2
    have hsq2 : matrixSigmaMin M ^ 2 * ‖x₂‖ ^ 2 ≤ ‖M.toEuclideanLin x₂‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (matrixSigmaMin_nonneg M) (norm_nonneg _)) hM2 2
    rw [hx, one_pow] at h2
    rw [hMx] at h1
    have hsq : matrixSigmaMin M ^ 2 ≤ matrixSigmaMin (hermitianDilation M) ^ 2 := by
      nlinarith
    nlinarith [matrixSigmaMin_nonneg M, matrixSigmaMin_nonneg (hermitianDilation M)]

/-- The Hermitian dilation `M̃ = [[0, M], [Mᴴ, 0]]` preserves the condition number identically:
`κ(M̃) = κ(M)` for every square matrix `M` (Footnote 2, `main.tex:423`). -/
theorem hermitianDilation_condNumber_eq {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι 𝕜) :
    matrixCondNumber (hermitianDilation M) = matrixCondNumber M := by
  by_cases hι : IsEmpty ι
  · have h2 : M = 0 := Subsingleton.elim _ _
    simp [matrixCondNumber_eq, h2, TauCeti.conditionNumber_def]
  · have : Nonempty ι := not_isEmpty_iff.mp hι
    by_cases hM : IsUnit M
    · have hMtilde : IsUnit (hermitianDilation M) := (hermitianDilation_isUnit_iff M).mpr hM
      rw [matrixCondNumber_eq_sigmaMax_div_sigmaMin hMtilde,
        matrixCondNumber_eq_sigmaMax_div_sigmaMin hM,
        hermitianDilation_sigmaMax_eq, hermitianDilation_sigmaMin_eq]
    · have hMtilde : ¬IsUnit (hermitianDilation M) := by
        rwa [hermitianDilation_isUnit_iff]
      have hT : ¬IsUnit (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) M) := by
        intro h
        exact hM (by
          have := h.map (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜)).symm.toRingHom
          simpa using this)
      have hTtilde :
          ¬IsUnit (Matrix.toEuclideanCLM (n := ι ⊕ ι) (𝕜 := 𝕜) (hermitianDilation M)) := by
        intro h
        exact hMtilde (by
          have := h.map (Matrix.toEuclideanCLM (n := ι ⊕ ι) (𝕜 := 𝕜)).symm.toRingHom
          simpa using this)
      rw [matrixCondNumber_eq, matrixCondNumber_eq,
        TauCeti.conditionNumber_of_not_isUnit hTtilde,
        TauCeti.conditionNumber_of_not_isUnit hT]

end HermitianDilationTheorems

section MNESSpectralTheorems

/-- `I + F Fᵀ` is symmetric (`IsHermitian`). -/
theorem one_add_mul_transpose_isHermitian {ι ν : Type*} [Fintype ν] [DecidableEq ι]
    (F : Matrix ι ν ℝ) :
    ((1 : Matrix ι ι ℝ) + F * Fᵀ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
    Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `I + F Fᵀ` is positive definite for any rectangular matrix `F`. -/
theorem one_add_mul_transpose_posDef {ι ν : Type*} [Finite ι] [Fintype ν] [DecidableEq ι]
    (F : Matrix ι ν ℝ) :
    ((1 : Matrix ι ι ℝ) + F * Fᵀ).PosDef := by
  have := Fintype.ofFinite ι
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨one_add_mul_transpose_isHermitian F, fun v hv ↦ ?_⟩
  have hquad : star v ⬝ᵥ (((1 : Matrix ι ι ℝ) + F * Fᵀ) *ᵥ v) =
      (∑ i : ι, v i ^ 2) + ∑ j : ν, (Fᵀ *ᵥ v) j ^ 2 := by
    rw [add_mulVec, one_mulVec, dotProduct_add, star_trivial, ← mulVec_mulVec,
      dotProduct_mulVec, ← mulVec_transpose]
    simp only [dotProduct]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad]
  have hv_pos : 0 < ∑ i : ι, v i ^ 2 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, v i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hF_nonneg : 0 ≤ ∑ j : ν, (Fᵀ *ᵥ v) j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Eigenvalue identity `λᵢ(I + F Fᵀ) = 1 + σᵢ(F)²` (`main.tex:524`). -/
theorem one_add_mul_transpose_eigenvalues_eq {ι ν : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ι] [DecidableEq ν] (F : Matrix ι ν ℝ) (i : Fin (Fintype.card ι)) :
    let hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (one_add_mul_transpose_isHermitian F)
    hSym.eigenvalues (finrank_euclideanSpace (𝕜 := ℝ) (ι := ι)) i =
      1 + F.toEuclideanLin.singularValues i ^ 2 := by
  dsimp only
  set hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (one_add_mul_transpose_isHermitian F)
  set hn : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  let hFF := F.toEuclideanLin.isSymmetric_self_comp_adjoint
  let w := hFF.eigenvectorBasis hn
  have hμ_anti : Antitone (fun k : Fin (Fintype.card ι) ↦
      1 + F.toEuclideanLin.singularValues k ^ 2) := by
    intro a b hab
    have hle := F.toEuclideanLin.sq_singularValues_antitone (Fin.le_def.mp hab)
    linarith
  have hw : ∀ k : Fin (Fintype.card ι),
      ((1 : Matrix ι ι ℝ) + F * Fᵀ).toEuclideanLin (w k) =
        (1 + F.toEuclideanLin.singularValues k ^ 2) • w k := by
    intro k
    have hcomp : (F * Fᵀ).toEuclideanLin =
        F.toEuclideanLin ∘ₗ LinearMap.adjoint F.toEuclideanLin := by
      rw [toEuclideanLin_mul_eq, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have heig : (F.toEuclideanLin ∘ₗ LinearMap.adjoint F.toEuclideanLin) (w k) =
        (hFF.eigenvalues hn k) • w k := hFF.apply_eigenvectorBasis hn k
    have hsq : F.toEuclideanLin.singularValues k ^ 2 = hFF.eigenvalues hn k :=
      LinearMap.sq_singularValues_eq_eigenvalues_self_comp_adjoint F.toEuclideanLin hn k.isLt
    rw [map_add, toEuclideanLin_one_eq, LinearMap.add_apply, LinearMap.id_apply, hcomp,
      heig, ← hsq, add_smul, one_smul]
  have heq := hSym.eigenvalues_eq_of_eigenbasis hn w hμ_anti hw
  exact congr_fun heq i

/-- Unified condition-number formula for `I + F Fᵀ` (`main.tex:525-528`):
`κ(I + F Fᵀ) = (1 + σ_max(F)²) / (1 + σ_{m-1}(F)²)`. -/
theorem one_add_mul_transpose_condNumber_eq {ι ν : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ι] [DecidableEq ν] [Nonempty ι] (F : Matrix ι ν ℝ) :
    matrixCondNumber ((1 : Matrix ι ι ℝ) + F * Fᵀ) =
      (1 + matrixSigmaMax F ^ 2) /
        (1 + F.toEuclideanLin.singularValues (Fintype.card ι - 1) ^ 2) := by
  have hpos := one_add_mul_transpose_posDef F
  rw [matrixCondNumber_eq_eigMax_div_eigMin_of_posDef hpos,
    one_add_mul_transpose_eigenvalues_eq F ⟨0, Fintype.card_pos⟩,
    one_add_mul_transpose_eigenvalues_eq F
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩,
    matrixSigmaMax_eq]

/-- Condition-number formula when `n - m ≥ m` (`|ι| ≤ |ν|`, `main.tex:526`):
`κ(I + F Fᵀ) = (1 + σ_max(F)²) / (1 + σ_min(F)²)`. -/
theorem one_add_mul_transpose_condNumber_eq_of_le {ι ν : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ι] [DecidableEq ν] [Nonempty ι] (F : Matrix ι ν ℝ)
    (hle : Fintype.card ι ≤ Fintype.card ν) :
    matrixCondNumber ((1 : Matrix ι ι ℝ) + F * Fᵀ) =
      (1 + matrixSigmaMax F ^ 2) / (1 + matrixSigmaMin F ^ 2) := by
  rw [one_add_mul_transpose_condNumber_eq F, matrixSigmaMin_eq, min_eq_left hle]

/-- Rank-deficient special case `n - m < m` (`|ν| < |ι|`, `main.tex:528`):
`σ_{m-1}(F) = 0`, `λ_min(I + F Fᵀ) = 1`, and `κ(I + F Fᵀ) = 1 + σ_max(F)²`. -/
theorem one_add_mul_transpose_condNumber_eq_of_lt {ι ν : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ι] [DecidableEq ν] [Nonempty ι] (F : Matrix ι ν ℝ)
    (hlt : Fintype.card ν < Fintype.card ι) :
    F.toEuclideanLin.singularValues (Fintype.card ι - 1) = 0 ∧
      matrixCondNumber ((1 : Matrix ι ι ℝ) + F * Fᵀ) = 1 + matrixSigmaMax F ^ 2 := by
  have hzero : F.toEuclideanLin.singularValues (Fintype.card ι - 1) = 0 := by
    apply LinearMap.singularValues_of_finrank_le
    rw [finrank_euclideanSpace]
    omega
  refine ⟨hzero, ?_⟩
  rw [one_add_mul_transpose_condNumber_eq F, hzero]
  simp

/-- Canonical-iterate MNES condition number formula for `n - m ≥ m` (`main.tex:524-527`). -/
theorem mnesCanonical_condNumber_eq_of_le {ι ν κ : Type*} [Fintype ι] [Fintype ν] [Fintype κ]
    [DecidableEq ι] [DecidableEq ν] [DecidableEq κ] [Nonempty ι]
    {A : Matrix ι κ ℝ} {e : ι ⊕ ν ≃ κ}
    (hAB : IsUnit (basicBlock A e)) (hle : Fintype.card ι ≤ Fintype.card ν) :
    matrixCondNumber (mnesMatrix A e (canonicalInitX κ) (canonicalInitS κ)) =
      (1 + matrixSigmaMax (reducedNonbasic A e) ^ 2) /
        (1 + matrixSigmaMin (reducedNonbasic A e) ^ 2) := by
  rw [mnesMatrix_canonicalInit_eq_one_add_mul_transpose hAB]
  exact one_add_mul_transpose_condNumber_eq_of_le (reducedNonbasic A e) hle

/-- Canonical-iterate MNES condition number formula for `n - m < m` (`main.tex:528`). -/
theorem mnesCanonical_condNumber_eq_of_lt {ι ν κ : Type*} [Fintype ι] [Fintype ν] [Fintype κ]
    [DecidableEq ι] [DecidableEq ν] [DecidableEq κ] [Nonempty ι]
    {A : Matrix ι κ ℝ} {e : ι ⊕ ν ≃ κ}
    (hAB : IsUnit (basicBlock A e)) (hlt : Fintype.card ν < Fintype.card ι) :
    matrixCondNumber (mnesMatrix A e (canonicalInitX κ) (canonicalInitS κ)) =
      1 + matrixSigmaMax (reducedNonbasic A e) ^ 2 := by
  rw [mnesMatrix_canonicalInit_eq_one_add_mul_transpose hAB]
  exact (one_add_mul_transpose_condNumber_eq_of_lt (reducedNonbasic A e) hlt).2

end MNESSpectralTheorems

section RitzAndSamplingLowerBounds

/-- Helper: an orthonormal-column matrix `Q` (`Qᴴ Q = 1`) defines an isometry on Euclidean space. -/
private lemma norm_toEuclideanLin_of_conjTranspose_mul_eq_one {κ α 𝕜 : Type*} [RCLike 𝕜]
    [Fintype κ] [Fintype α] [DecidableEq α]
    {Q : Matrix κ α 𝕜} (hQ : Qᴴ * Q = 1) (v : EuclideanSpace 𝕜 α) :
    ‖Q.toEuclideanLin v‖ = ‖v‖ := by
  classical
  have hsq : ‖Q.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    have hinner : ⟪Q.toEuclideanLin v, Q.toEuclideanLin v⟫_𝕜 = ⟪v, v⟫_𝕜 := by
      calc ⟪Q.toEuclideanLin v, Q.toEuclideanLin v⟫_𝕜
          = ⟪Q.toEuclideanLin v, (1 : Matrix κ κ 𝕜).toEuclideanLin (Q.toEuclideanLin v)⟫_𝕜 := by
              rw [toEuclideanLin_one_eq]; rfl
        _ = ⟪v, (Qᴴ * (1 : Matrix κ κ 𝕜) * Q).toEuclideanLin v⟫_𝕜 :=
              Matrix.inner_toEuclideanLin_toEuclideanLin Q (1 : Matrix κ κ 𝕜) v
        _ = ⟪v, (1 : Matrix α α 𝕜).toEuclideanLin v⟫_𝕜 := by rw [Matrix.mul_one, hQ]
        _ = ⟪v, v⟫_𝕜 := by rw [toEuclideanLin_one_eq]; rfl
    have h1 : (‖Q.toEuclideanLin v‖ ^ 2 : 𝕜) = (‖v‖ ^ 2 : 𝕜) := by
      simpa [inner_self_eq_norm_sq_to_K] using hinner
    exact_mod_cast h1
  nlinarith [norm_nonneg (Q.toEuclideanLin v), norm_nonneg v]

/-- Helper: Rayleigh quotient identity `‖F (Q v)‖² = θ · ‖v‖²` for a Ritz pair `(θ, v)`. -/
private lemma norm_sq_apply_of_ritz {ι κ α 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype κ] [Fintype α] [DecidableEq κ] [DecidableEq α]
    (F : Matrix ι κ 𝕜) (Q : Matrix κ α 𝕜) {θ : ℝ} {v : EuclideanSpace 𝕜 α}
    (hRitz : (Qᴴ * (Fᴴ * F) * Q).toEuclideanLin v = (θ : 𝕜) • v) :
    ‖F.toEuclideanLin (Q.toEuclideanLin v)‖ ^ 2 = θ * ‖v‖ ^ 2 := by
  classical
  have hinner : ⟪F.toEuclideanLin (Q.toEuclideanLin v), F.toEuclideanLin (Q.toEuclideanLin v)⟫_𝕜 =
      ((θ * ‖v‖ ^ 2 : ℝ) : 𝕜) := by
    calc ⟪F.toEuclideanLin (Q.toEuclideanLin v), F.toEuclideanLin (Q.toEuclideanLin v)⟫_𝕜
        = ⟪F.toEuclideanLin (Q.toEuclideanLin v),
            (1 : Matrix ι ι 𝕜).toEuclideanLin (F.toEuclideanLin (Q.toEuclideanLin v))⟫_𝕜 := by
            rw [toEuclideanLin_one_eq]; rfl
      _ = ⟪Q.toEuclideanLin v,
            (Fᴴ * (1 : Matrix ι ι 𝕜) * F).toEuclideanLin (Q.toEuclideanLin v)⟫_𝕜 :=
            Matrix.inner_toEuclideanLin_toEuclideanLin F (1 : Matrix ι ι 𝕜) (Q.toEuclideanLin v)
      _ = ⟪Q.toEuclideanLin v, (Fᴴ * F).toEuclideanLin (Q.toEuclideanLin v)⟫_𝕜 := by
            rw [Matrix.mul_one]
      _ = ⟪v, (Qᴴ * (Fᴴ * F) * Q).toEuclideanLin v⟫_𝕜 :=
            Matrix.inner_toEuclideanLin_toEuclideanLin Q (Fᴴ * F) v
      _ = ⟪v, (θ : 𝕜) • v⟫_𝕜 := by rw [hRitz]
      _ = ((θ * ‖v‖ ^ 2 : ℝ) : 𝕜) := by
            rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
            push_cast
            rfl
  have h1 : (‖F.toEuclideanLin (Q.toEuclideanLin v)‖ ^ 2 : 𝕜) = ((θ * ‖v‖ ^ 2 : ℝ) : 𝕜) := by
    simpa [inner_self_eq_norm_sq_to_K] using hinner
  exact_mod_cast h1

/-- Ritz value upper bound (`svds("LM")`, `main.tex:530`): any Ritz value `θ` of the subspace
projection `Qᴴ (Fᴴ F) Q` (for orthonormal basis columns `Qᴴ Q = 1`) satisfies
`0 ≤ θ` and `√θ ≤ σ_max(F)`. -/
theorem ritz_le_matrixSigmaMax {ι κ α 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq κ] [DecidableEq α]
    (F : Matrix ι κ 𝕜) {Q : Matrix κ α 𝕜} (hQ : Qᴴ * Q = 1)
    {θ : ℝ} {v : EuclideanSpace 𝕜 α} (hv : v ≠ 0)
    (hRitz : (Qᴴ * (Fᴴ * F) * Q).toEuclideanLin v = (θ : 𝕜) • v) :
    0 ≤ θ ∧ Real.sqrt θ ≤ matrixSigmaMax F := by
  let u := Q.toEuclideanLin v
  have hu_norm : ‖u‖ = ‖v‖ := norm_toEuclideanLin_of_conjTranspose_mul_eq_one hQ v
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hFu_sq : ‖F.toEuclideanLin u‖ ^ 2 = θ * ‖v‖ ^ 2 := norm_sq_apply_of_ritz F Q hRitz
  have hθ_nonneg : 0 ≤ θ := by
    have h0 : 0 ≤ θ * ‖v‖ ^ 2 := by rw [← hFu_sq]; exact sq_nonneg _
    exact nonneg_of_mul_nonneg_left h0 (sq_pos_of_pos hv_pos)
  have hle_u := norm_toEuclideanLin_le_matrixSigmaMax F u
  rw [hu_norm] at hle_u
  have hsq_le : θ * ‖v‖ ^ 2 ≤ matrixSigmaMax F ^ 2 * ‖v‖ ^ 2 := by
    rw [← hFu_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hle_u 2
  have hθ_le : θ ≤ matrixSigmaMax F ^ 2 :=
    le_of_mul_le_mul_right hsq_le (sq_pos_of_pos hv_pos)
  refine ⟨hθ_nonneg, ?_⟩
  calc Real.sqrt θ ≤ Real.sqrt (matrixSigmaMax F ^ 2) := Real.sqrt_le_sqrt hθ_le
    _ = matrixSigmaMax F := Real.sqrt_sq (matrixSigmaMax_nonneg F)

/-- Ritz value lower bound (`svds("SM")`, Cauchy interlacing, `main.tex:531`): for tall or square
`F` (`|κ| ≤ |ι|`), any Ritz value `θ` of `Qᴴ (Fᴴ F) Q` (`Qᴴ Q = 1`) satisfies
`σ_min(F) ≤ √θ`. -/
theorem matrixSigmaMin_le_ritz {ι κ α 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq κ] [DecidableEq α]
    (F : Matrix ι κ 𝕜) (hcard : Fintype.card κ ≤ Fintype.card ι)
    {Q : Matrix κ α 𝕜} (hQ : Qᴴ * Q = 1)
    {θ : ℝ} {v : EuclideanSpace 𝕜 α} (hv : v ≠ 0)
    (hRitz : (Qᴴ * (Fᴴ * F) * Q).toEuclideanLin v = (θ : 𝕜) • v) :
    matrixSigmaMin F ≤ Real.sqrt θ := by
  let u := Q.toEuclideanLin v
  have hu_norm : ‖u‖ = ‖v‖ := norm_toEuclideanLin_of_conjTranspose_mul_eq_one hQ v
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hFu_sq : ‖F.toEuclideanLin u‖ ^ 2 = θ * ‖v‖ ^ 2 := norm_sq_apply_of_ritz F Q hRitz
  have hlow := matrixSigmaMin_mul_norm_le_norm_toEuclideanLin F hcard u
  rw [hu_norm] at hlow
  have hsq_ge : matrixSigmaMin F ^ 2 * ‖v‖ ^ 2 ≤ θ * ‖v‖ ^ 2 := by
    rw [← hFu_sq, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (matrixSigmaMin_nonneg F) (norm_nonneg _)) hlow 2
  have hθ_ge : matrixSigmaMin F ^ 2 ≤ θ :=
    le_of_mul_le_mul_right hsq_ge (sq_pos_of_pos hv_pos)
  calc matrixSigmaMin F = Real.sqrt (matrixSigmaMin F ^ 2) :=
        (Real.sqrt_sq (matrixSigmaMin_nonneg F)).symm
    _ ≤ Real.sqrt θ := Real.sqrt_le_sqrt hθ_ge

/-- Random / finite unit-vector sampling fallback (`main.tex:532`): for any tall or square matrix
`F` (`|κ| ≤ |ι|`) and any nonempty finite sample `S` of unit vectors `w`,
`σ_min(F) ≤ min_{a ∈ S} ‖F w_a‖`. -/
theorem matrixSigmaMin_le_finset_inf_unit_sample {ι κ α 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (F : Matrix ι κ 𝕜) (hcard : Fintype.card κ ≤ Fintype.card ι)
    {S : Finset α} (hS : S.Nonempty) (w : α → EuclideanSpace 𝕜 κ)
    (hw : ∀ a ∈ S, ‖w a‖ = 1) :
    matrixSigmaMin F ≤ S.inf' hS (fun a ↦ ‖F.toEuclideanLin (w a)‖) := by
  refine Finset.le_inf' hS _ fun a ha ↦ ?_
  exact matrixSigmaMin_le_norm_toEuclideanLin_of_unit F hcard (hw a ha)

/-- Finite unit-vector sampling lower bound on `σ_max(F)`:
`max_{a ∈ S} ‖F w_a‖ ≤ σ_max(F)`. -/
theorem finset_sup_unit_sample_le_matrixSigmaMax {ι κ α 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (F : Matrix ι κ 𝕜) {S : Finset α} (hS : S.Nonempty) (w : α → EuclideanSpace 𝕜 κ)
    (hw : ∀ a ∈ S, ‖w a‖ = 1) :
    S.sup' hS (fun a ↦ ‖F.toEuclideanLin (w a)‖) ≤ matrixSigmaMax F := by
  refine Finset.sup'_le hS _ fun a ha ↦ ?_
  exact norm_toEuclideanLin_le_matrixSigmaMax_of_unit F (hw a ha)

/-- Condition-number lower bound for any invertible square matrix `M` (including the OSS matrix
`O`, `main.tex:529-533`): underestimating `σ_max` and overestimating `σ_min` always yields a
rigorous lower bound on `κ(M)`. -/
theorem condNumber_lower_bound_of_sigma_bounds {ι 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι 𝕜} (hM : IsUnit M)
    {sMaxLo sMinHi : ℝ} (hsMaxLo : sMaxLo ≤ matrixSigmaMax M)
    (hsMinHi : matrixSigmaMin M ≤ sMinHi) :
    sMaxLo / sMinHi ≤ matrixCondNumber M := by
  have hσMin_pos : 0 < matrixSigmaMin M := matrixSigmaMin_pos_of_isUnit hM
  rw [matrixCondNumber_eq_sigmaMax_div_sigmaMin hM]
  exact div_le_div₀ (matrixSigmaMax_nonneg M) hsMaxLo hσMin_pos hsMinHi

/-- Condition-number lower bound for the canonical-iterate MNES matrix when `n - m ≥ m`
(`main.tex:526-533`). -/
theorem mnesCanonical_condNumber_lower_bound {ι ν κ : Type*} [Fintype ι] [Fintype ν] [Fintype κ]
    [DecidableEq ι] [DecidableEq ν] [DecidableEq κ] [Nonempty ι]
    {A : Matrix ι κ ℝ} {e : ι ⊕ ν ≃ κ}
    (hAB : IsUnit (basicBlock A e)) (hle : Fintype.card ι ≤ Fintype.card ν)
    {sMaxLo sMinHi : ℝ} (hsMaxLo_nonneg : 0 ≤ sMaxLo)
    (hsMaxLo : sMaxLo ≤ matrixSigmaMax (reducedNonbasic A e))
    (hsMinHi : matrixSigmaMin (reducedNonbasic A e) ≤ sMinHi) :
    (1 + sMaxLo ^ 2) / (1 + sMinHi ^ 2) ≤
      matrixCondNumber (mnesMatrix A e (canonicalInitX κ) (canonicalInitS κ)) := by
  rw [mnesCanonical_condNumber_eq_of_le hAB hle]
  have hnum : 1 + sMaxLo ^ 2 ≤ 1 + matrixSigmaMax (reducedNonbasic A e) ^ 2 := by
    have hsq := pow_le_pow_left₀ hsMaxLo_nonneg hsMaxLo 2
    linarith
  have hden : 1 + matrixSigmaMin (reducedNonbasic A e) ^ 2 ≤ 1 + sMinHi ^ 2 := by
    have hsq := pow_le_pow_left₀ (matrixSigmaMin_nonneg _) hsMinHi 2
    linarith
  have hden_pos : 0 < 1 + matrixSigmaMin (reducedNonbasic A e) ^ 2 := by positivity
  have hnum_nonneg : 0 ≤ 1 + matrixSigmaMax (reducedNonbasic A e) ^ 2 := by positivity
  exact div_le_div₀ hnum_nonneg hnum hden_pos hden

/-- Condition-number lower bound for the canonical-iterate MNES matrix when `n - m < m`
(`main.tex:528-533`). -/
theorem mnesCanonical_condNumber_lower_bound_of_lt {ι ν κ : Type*} [Fintype ι] [Fintype ν]
    [Fintype κ] [DecidableEq ι] [DecidableEq ν] [DecidableEq κ] [Nonempty ι]
    {A : Matrix ι κ ℝ} {e : ι ⊕ ν ≃ κ}
    (hAB : IsUnit (basicBlock A e)) (hlt : Fintype.card ν < Fintype.card ι)
    {sMaxLo : ℝ} (hsMaxLo_nonneg : 0 ≤ sMaxLo)
    (hsMaxLo : sMaxLo ≤ matrixSigmaMax (reducedNonbasic A e)) :
    1 + sMaxLo ^ 2 ≤
      matrixCondNumber (mnesMatrix A e (canonicalInitX κ) (canonicalInitS κ)) := by
  rw [mnesCanonical_condNumber_eq_of_lt hAB hlt]
  have hsq := pow_le_pow_left₀ hsMaxLo_nonneg hsMaxLo 2
  linarith

end RitzAndSamplingLowerBounds

end Papers.arxiv_2604_24362

end
