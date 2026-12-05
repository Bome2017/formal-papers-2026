module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeff A. Bilmes, Gantavya Bhatt, Arnav M.
   Das, "How Much Is a Dataset Worth? Scaling Laws, the Vendi Score, and Matrix Spectral
   Functions", arXiv:2605.29448 (v2), https://arxiv.org/abs/2605.29448v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29448.Defs
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Analysis.Matrix.RankOnePerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

import PaperLib.Analysis.Matrix.LoewnerOrder
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Householder Reflectors, Factored Splitting, and Secular Interlacing

Formalization of Appendix G and Appendix H.1 of *How Much Is a Dataset Worth? Scaling Laws, the
Vendi Score, and Matrix Spectral Functions* (`arXiv:2605.29448v2`). Deflation, Demmel's lemma,
Loewner's theorem, PSD Case B updates, downdates, and rank-`k` updates continue in
`Papers/arxiv_2605_29448/RankOneUpdates.lean`.

## Main declarations

- Appendix G.1–G.2 (Householder reflectors & multiplicity-block invariance):
  `orthogonal_mul_transpose_eq_one`, `projector_idem_of_orthonormalCols`,
  `mulVec_neg_eigenvector`, `householder_toLp_eq`, `householder_normalized_eq`,
  `householder_basic_properties`, `householder_conj_smul_one`, `householder_conj_diagonal`,
  `householder_diag_literal_disproof`, `householder_mulVec_of_dotProduct_eq_zero`,
  `householder_mulVec_self`, `householder_dotProduct_preserve`, `orthogonal_mul_householder`,
  `householder_elim_sign`, `blockHouseholder_orthogonal`, `multiplicityBlock_spectral_invariance`.
- Appendix G.3 (factored decomposition & orthogonal splitting):
  `factored_symm_of_range`, `spectral_eq_sum_vecMulVec`, `spectral_mulVec_col`,
  `factored_eigenvector_lift`, `uParallel`, `uPerp`, `uParallel_add_uPerp`,
  `dotProduct_uParallel_uPerp`, `rankOne_update_of_uPerp_eq_zero`,
  `rankOne_eigenpair_correspondence`.
- Appendix H.1 (trace energy, secular equation & interlacing theorem):
  `isHermitian_diagAddRankOne`, `trace_rankOne_sub_eq`, `sum_eigenvaluesInc_rankOne_sub_eq`,
  `rankOne_scaled_eigenvector_update`, `secularFun`, `det_rankOne_sub_mul_one_eq_secular`,
  `det_rankOne_sub_mul_one_eq_poly`, `det_rankOne_sub_mul_one_at_pole`, `hasDerivAt_secularFun`,
  `rankOne_eigenvalue_updates`.

## Source correspondence

- Appendix G (`\label{sec:extr-background-review}`, L2903–3584): Householder properties,
  diagonal congruence repair (L3012–3028), multiplicity-block invariance, factored decomposition
  `B = U A Uᵀ` and `u = u_∥ + u_⊥`.
- Appendix H.1 (L3585–3988): `\label{eqn:incremental_eigenvalue_energy}`,
  `\label{thm:eigenvalue_updates}`.

## Formalization notes

- Appendix G (L3021–3026): the displayed expansion of `Hᵀ D H` prints leading `I` instead of
  `D`; refuted by `householder_diag_literal_disproof` (`D = 2 • 1`) and repaired in
  `householder_conj_diagonal`.
-/

public section

noncomputable section

open Matrix Finset
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2605_29448

/-! ### Appendix G.1–G.2: Orthogonal Columns, Householder Reflectors, Multiplicity Blocks -/

section AppendixG_Householder

/-- A square matrix with orthonormal columns (`Qᵀ * Q = 1`) also satisfies `Q * Qᵀ = 1`. -/
theorem orthogonal_mul_transpose_eq_one {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℝ} (hQ : Qᵀ * Q = 1) : Q * Qᵀ = 1 :=
  mul_eq_one_comm.mp hQ

/-- For an orthonormal-column matrix `Q` (`Qᵀ * Q = 1`), `Q * Qᵀ` is idempotent and fixes every
vector `Q *ᵥ y` in its column span. -/
theorem projector_idem_of_orthonormalCols {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {Q : Matrix m r ℝ} (hQ : Qᵀ * Q = 1) :
    (Q * Qᵀ) * (Q * Qᵀ) = Q * Qᵀ ∧ ∀ y : r → ℝ, (Q * Qᵀ) *ᵥ (Q *ᵥ y) = Q *ᵥ y := by
  refine ⟨?_, fun y ↦ ?_⟩
  · calc (Q * Qᵀ) * (Q * Qᵀ) = Q * (Qᵀ * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * Qᵀ := by rw [hQ, Matrix.mul_one]
  · rw [mulVec_mulVec, Matrix.mul_assoc, hQ, Matrix.mul_one]

/-- Negating an eigenvector preserves its eigenvalue equation. -/
theorem mulVec_neg_eigenvector {m : Type*} [Fintype m] {B : Matrix m m ℝ} {q : m → ℝ} {μ : ℝ}
    (hq : B *ᵥ q = μ • q) : B *ᵥ (-q) = μ • (-q) := by
  rw [mulVec_neg, hq, smul_neg]

/-- Explicit rank-one formula `1 - (2 / (u ⬝ᵥ u)) • vecMulVec u u` for `Matrix.householder` of a
nonzero Euclidean vector `u`. -/
theorem householder_toLp_eq {I : Type*} [Fintype I] [DecidableEq I] {u : I → ℝ} (hu : u ≠ 0) :
    Matrix.householder (WithLp.toLp 2 u) = 1 - (2 / (u ⬝ᵥ u)) • vecMulVec u u := by
  have huL : WithLp.toLp 2 u ≠ 0 := fun h ↦
    hu (by simpa only [WithLp.toLp_eq_zero] using h)
  have hnorm : ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  rw [Matrix.householder_of_ne_zero huL, hnorm]
  rfl

/-- Normalized form `1 - 2 • vecMulVec ubar ubar` for `Matrix.householder u` with
`ubar = (1 / ‖u‖) • u.ofLp`. -/
theorem householder_normalized_eq {I : Type*} [Fintype I] [DecidableEq I]
    {u : EuclideanSpace ℝ I} (hu : u ≠ 0) :
    let ubar : I → ℝ := (1 / ‖u‖) • u.ofLp
    Matrix.householder u = 1 - (2 : ℝ) • vecMulVec ubar ubar := by
  dsimp only
  rw [Matrix.householder_of_ne_zero hu]
  congr 1
  ext i j
  have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, star_trivial]
  field_simp

/-- Every real Householder reflector is symmetric, orthogonal, involutive, and full-rank, with
determinant `-1` for nonzero defining vectors. -/
theorem householder_basic_properties {I : Type*} [Fintype I] [DecidableEq I]
    (u : EuclideanSpace ℝ I) :
    (Matrix.householder u)ᵀ = Matrix.householder u ∧
    (Matrix.householder u)ᵀ * Matrix.householder u = 1 ∧
    Matrix.householder u * (Matrix.householder u)ᵀ = 1 ∧
    (Matrix.householder u)⁻¹ = Matrix.householder u ∧
    (Matrix.householder u).rank = Fintype.card I ∧
    (u ≠ 0 → (Matrix.householder u).det = -1) := by
  have hsym : (Matrix.householder u)ᵀ = Matrix.householder u := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_householder u
  have hmul : Matrix.householder u * Matrix.householder u = 1 := Matrix.householder_mul_self u
  have hinv : (Matrix.householder u)⁻¹ = Matrix.householder u := Matrix.inv_eq_right_inv hmul
  have hinj : Function.Injective (Matrix.householder u).mulVecLin := fun x y hxy ↦ by
    have h1 : (Matrix.householder u * Matrix.householder u) *ᵥ x =
        (Matrix.householder u * Matrix.householder u) *ᵥ y := by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      exact congrArg (Matrix.householder u).mulVec hxy
    simpa only [hmul, one_mulVec] using h1
  have hrank : (Matrix.householder u).rank = Fintype.card I := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
  refine ⟨hsym, ?_, ?_, hinv, hrank, fun hu ↦ Matrix.det_householder_of_ne_zero hu⟩
  · rw [hsym, hmul]
  · rw [hsym, hmul]

/-- A Householder reflector preserves scalar multiples of the identity under conjugation:
`Hᵀ * (d • 1) * H = d • 1`. -/
theorem householder_conj_smul_one {I : Type*} [Fintype I] [DecidableEq I]
    (u : EuclideanSpace ℝ I) (d : ℝ) :
    (Matrix.householder u)ᵀ * (d • (1 : Matrix I I ℝ)) * Matrix.householder u = d • 1 := by
  have hsym : (Matrix.householder u)ᵀ = Matrix.householder u :=
    (householder_basic_properties u).1
  rw [hsym, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.householder_mul_self]

/-- Repaired diagonal congruence formula (Appendix G, L3012–3028): for `H = householder u` and
`D = diagonal d`,
`Hᵀ * D * H = D - (2 / (uᵀ u)) u_d uᵀ - (2 / (uᵀ u)) u u_dᵀ + (4 (uᵀ D u) / (uᵀ u)^2) u uᵀ`. -/
theorem householder_conj_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    {u : EuclideanSpace ℝ I} (hu : u ≠ 0) (d : I → ℝ) :
    let H := Matrix.householder u
    let D := diagonal d
    let uu := u.ofLp ⬝ᵥ u.ofLp
    let ud := D *ᵥ u.ofLp
    let c := u.ofLp ⬝ᵥ ud
    Hᵀ * D * H =
      D - (2 / uu) • vecMulVec ud u.ofLp - (2 / uu) • vecMulVec u.ofLp ud +
        (4 * c / uu ^ 2) • vecMulVec u.ofLp u.ofLp := by
  dsimp only
  have hsym : (Matrix.householder u)ᵀ = Matrix.householder u :=
    (householder_basic_properties u).1
  have hH : Matrix.householder u = 1 - (2 / (u.ofLp ⬝ᵥ u.ofLp)) • vecMulVec u.ofLp u.ofLp := by
    have hnorm : ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    simpa [hnorm] using Matrix.householder_of_ne_zero hu
  rw [hsym, hH]
  set α : ℝ := 2 / (u.ofLp ⬝ᵥ u.ofLp)
  set P : Matrix I I ℝ := vecMulVec u.ofLp u.ofLp
  have hDP : diagonal d * P = vecMulVec (diagonal d *ᵥ u.ofLp) u.ofLp := by
    ext i j
    simp only [P, Matrix.diagonal_mul, Matrix.vecMulVec_apply, Matrix.mulVec_diagonal]
    ring
  have hPD : P * diagonal d = vecMulVec u.ofLp (diagonal d *ᵥ u.ofLp) := by
    ext i j
    simp only [P, Matrix.mul_diagonal, Matrix.vecMulVec_apply, Matrix.mulVec_diagonal]
    ring
  have hPDP : P * diagonal d * P = (u.ofLp ⬝ᵥ (diagonal d *ᵥ u.ofLp)) • P := by
    rw [Matrix.mul_assoc, hDP]
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      dotProduct, mulVec_diagonal]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hexp : (1 - α • P) * diagonal d * (1 - α • P) =
      diagonal d - α • (diagonal d * P) - α • (P * diagonal d) +
        (α * α) • (P * diagonal d * P) := by
    ext i j
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hexp, hPDP, hDP, hPD, smul_smul]
  congr 2
  dsimp only [α]
  ring

/-- Literal-statement disproof for Appendix G (L3021–3026): the printed formula with leading `1`
instead of `D` fails already on `D = 2 • 1` in dimension `2`. -/
theorem householder_diag_literal_disproof :
    let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal (fun _ ↦ 2)
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let H := Matrix.householder u
    let uu := u.ofLp ⬝ᵥ u.ofLp
    let ud := D *ᵥ u.ofLp
    let c := u.ofLp ⬝ᵥ ud
    u ≠ 0 ∧ D = (2 : ℝ) • 1 ∧
      Hᵀ * D * H ≠ 1 - (2 / uu) • vecMulVec ud u.ofLp - (2 / uu) • vecMulVec u.ofLp ud +
        (4 * c / uu ^ 2) • vecMulVec u.ofLp u.ofLp := by
  dsimp only
  have hu : (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)) ≠ 0 := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp at h0
  have hD : (diagonal (fun _ : Fin 2 ↦ (2 : ℝ))) = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨hu, hD, fun heq ↦ ?_⟩
  have hLHS : ((Matrix.householder (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)))ᵀ *
      diagonal (fun _ : Fin 2 ↦ (2 : ℝ)) *
      Matrix.householder (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))) 1 1 = 2 := by
    rw [hD, householder_conj_smul_one]
    simp
  have hRHS := congrFun (congrFun heq 1) 1
  rw [hLHS] at hRHS
  simp at hRHS

/-- Every vector orthogonal to `u` is an eigenvector of `Matrix.householder u` with eigenvalue
`1`. -/
theorem householder_mulVec_of_dotProduct_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    {u : EuclideanSpace ℝ I} {x : I → ℝ} (hx : x ⬝ᵥ u.ofLp = 0) :
    Matrix.householder u *ᵥ x = x := by
  have hinner : @inner ℝ _ _ u (WithLp.toLp 2 x) = 0 := by
    rw [PiLp.inner_apply]
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm, dotProduct] using hx
  exact congrArg WithLp.ofLp (Matrix.householder_toEuclideanLin_of_inner_eq_zero hinner)

/-- The defining vector `u` is an eigenvector of `Matrix.householder u` with eigenvalue `-1`. -/
theorem householder_mulVec_self {I : Type*} [Fintype I] [DecidableEq I]
    (u : EuclideanSpace ℝ I) : Matrix.householder u *ᵥ u.ofLp = -u.ofLp :=
  congrArg WithLp.ofLp (Matrix.householder_toEuclideanLin_self u)

/-- A Householder reflector preserves inner products and Euclidean norms under premultiplication,
and maps `y = H *ᵥ x` back to `x = H *ᵥ y`. -/
theorem householder_dotProduct_preserve {I : Type*} [Fintype I] [DecidableEq I]
    (u : EuclideanSpace ℝ I) (x y : I → ℝ) :
    (Matrix.householder u *ᵥ x) ⬝ᵥ (Matrix.householder u *ᵥ y) = x ⬝ᵥ y ∧
    ‖(Matrix.householder u).toEuclideanLin (WithLp.toLp 2 x)‖ = ‖WithLp.toLp 2 x‖ ∧
    (Matrix.householder u *ᵥ x = y → Matrix.householder u *ᵥ y = x) := by
  have hdot : ∀ a b : I → ℝ,
      (Matrix.householder u *ᵥ a) ⬝ᵥ (Matrix.householder u *ᵥ b) = a ⬝ᵥ b := fun a b ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
      (householder_basic_properties u).2.1, one_mulVec]
  have hnorm : ‖(Matrix.householder u).toEuclideanLin (WithLp.toLp 2 x)‖ = ‖WithLp.toLp 2 x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simpa only [toLpLin_apply, dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self] using hdot x x
  refine ⟨hdot x y, hnorm, fun hxy ↦ ?_⟩
  rw [← hxy, mulVec_mulVec, Matrix.householder_mul_self, one_mulVec]

/-- Post-multiplying an orthonormal-column matrix `Q` by a Householder reflector preserves
orthonormality, and for general orthogonal `Q` with `Qᵀ * Q = diagonal d` yields `Hᵀ * D * H`. -/
theorem orthogonal_mul_householder {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {Q : Matrix m r ℝ} (u : EuclideanSpace ℝ r) :
    (Qᵀ * Q = 1 → (Q * Matrix.householder u)ᵀ * (Q * Matrix.householder u) = 1) ∧
    (∀ d : r → ℝ, Qᵀ * Q = diagonal d →
      (Q * Matrix.householder u)ᵀ * (Q * Matrix.householder u) =
        (Matrix.householder u)ᵀ * diagonal d * Matrix.householder u) := by
  refine ⟨fun hQ ↦ ?_, fun d hQ ↦ ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul,
      (householder_basic_properties u).2.1]
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, ← Matrix.mul_assoc]

/-- Both Householder elimination signs `u = x + s * ‖x‖ • e_j` (`s = ±1`) reflect `x` onto
`-(s * ‖x‖) • e_j`, and any Householder reflection mapping `x` to `c • e_j` has `|c| = ‖x‖`. -/
theorem householder_elim_sign {I : Type*} [Fintype I] [DecidableEq I]
    (x : EuclideanSpace ℝ I) (j : I) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    let u := x + (s * ‖x‖) • EuclideanSpace.single j (1 : ℝ)
    (Matrix.householder u).toEuclideanLin x = -(s * ‖x‖) • EuclideanSpace.single j (1 : ℝ) ∧
    (∀ (w : EuclideanSpace ℝ I) (c : ℝ),
      (Matrix.householder w).toEuclideanLin x = c • EuclideanSpace.single j (1 : ℝ) →
        |c| = ‖x‖) := by
  dsimp only
  set u := x + (s * ‖x‖) • EuclideanSpace.single j (1 : ℝ)
  have href : (Matrix.householder u).toEuclideanLin x =
      -(s * ‖x‖) • EuclideanSpace.single j (1 : ℝ) := by
    by_cases hu : u = 0
    · have hx : x = -(s * ‖x‖) • EuclideanSpace.single j (1 : ℝ) := by
        have := eq_neg_of_add_eq_zero_left hu
        simpa [neg_smul] using this
      rw [hu, Matrix.householder_zero, Matrix.toLpLin_one, LinearMap.id_apply]
      conv_lhs => rw [hx]
    · have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hx_dot : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
      have hu_vec : u.ofLp = x.ofLp + (s * ‖x‖) • Pi.single j (1 : ℝ) := rfl
      have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 2 * (‖x‖ ^ 2 + s * ‖x‖ * x.ofLp j) := by
        rw [hu_vec, dotProduct_add, add_dotProduct, add_dotProduct, smul_dotProduct,
          dotProduct_smul, smul_dotProduct, dotProduct_smul, hx_dot]
        simp only [single_dotProduct, dotProduct_single, Pi.single_eq_same, smul_eq_mul, mul_one,
          one_mul]
        calc ‖x‖ ^ 2 + s * ‖x‖ * x.ofLp j + (s * ‖x‖ * x.ofLp j + s * ‖x‖ * (s * ‖x‖))
            = ‖x‖ ^ 2 + 2 * (s * ‖x‖ * x.ofLp j) + s ^ 2 * ‖x‖ ^ 2 := by ring
          _ = 2 * (‖x‖ ^ 2 + s * ‖x‖ * x.ofLp j) := by rw [hs2]; ring
      have hux : u.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 + s * ‖x‖ * x.ofLp j := by
        rw [hu_vec, add_dotProduct, smul_dotProduct, hx_dot]
        simp [smul_eq_mul, mul_comm]
      have hne0 : ‖x‖ ^ 2 + s * ‖x‖ * x.ofLp j ≠ 0 := by
        intro h0
        have hu0 : u.ofLp ⬝ᵥ u.ofLp = 0 := by rw [hu_dot, h0, mul_zero]
        have hnorm0 : ‖u‖ ^ 2 = 0 := by
          rw [EuclideanSpace.norm_sq_eq]
          simpa only [Real.norm_eq_abs, sq_abs, ← sq, dotProduct] using hu0
        exact hu (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
      have hcoeff : 2 / (u.ofLp ⬝ᵥ u.ofLp) * (u.ofLp ⬝ᵥ x.ofLp) = 1 := by
        rw [hu_dot, hux]
        have h2 : 2 * (‖x‖ ^ 2 + s * ‖x‖ * x.ofLp j) ≠ 0 := mul_ne_zero two_ne_zero hne0
        calc 2 / (2 * (‖x‖ ^ 2 + s * ‖x‖ * x.ofLp j)) * (‖x‖ ^ 2 + s * ‖x‖ * x.ofLp j)
            = (2 * (‖x‖ ^ 2 + s * ‖x‖ * x.ofLp j)) /
                (2 * (‖x‖ ^ 2 + s * ‖x‖ * x.ofLp j)) := by ring
          _ = 1 := div_self h2
      ext k
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, householder_toLp_eq fun h ↦
        hu (WithLp.ofLp_injective 2 (by rw [WithLp.ofLp_zero]; exact h))]
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_smul]
      have hu_k := congrFun hu_vec k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu_k
      rw [← mul_assoc, hcoeff, one_mul, hu_k]
      simp [Pi.single_apply]
  refine ⟨href, fun w c hc ↦ ?_⟩
  have hnorm := (householder_dotProduct_preserve w x.ofLp x.ofLp).2.1
  rw [hc, norm_smul, Real.norm_eq_abs] at hnorm
  have hsingle : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
  simpa [hsingle] using hnorm

/-- Block-diagonal orthogonal matrix `fromBlocks H 0 0 1` is orthogonal (`Hbarᵀ * Hbar = 1`). -/
theorem blockHouseholder_orthogonal {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    [DecidableEq I₁] [DecidableEq I₂] {H : Matrix I₁ I₁ ℝ} (hH : Hᵀ * H = 1) :
    let Hbar : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) ℝ := Matrix.fromBlocks H 0 0 1
    Hbarᵀ * Hbar = 1 ∧ Hbar * Hbarᵀ = 1 := by
  dsimp only
  have h1 : (Matrix.fromBlocks H (0 : Matrix I₁ I₂ ℝ) 0 1)ᵀ *
      Matrix.fromBlocks H (0 : Matrix I₁ I₂ ℝ) 0 1 = 1 := by
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
      Matrix.fromBlocks_multiply]
    simp [hH, Matrix.fromBlocks_one]
  exact ⟨h1, orthogonal_mul_transpose_eq_one h1⟩

/-- Multiplicity-block spectral invariance (`sec:anoth-prop-refl`, L3233–3334): if `Λ` is constant
`lam₀` on `I₁` (`I₁ ⊕ I₂`), `Q` has orthonormal columns, and `H : Matrix I₁ I₁ ℝ` is orthogonal
(e.g. a Householder reflector), then `Qbar = Q * fromBlocks H 0 0 1` preserves column
orthonormality, block inner products, and `Qbar * diagonal Λ * Qbarᵀ = Q * diagonal Λ * Qᵀ`. -/
theorem multiplicityBlock_spectral_invariance {E I₁ I₂ : Type*} [Fintype E] [Fintype I₁]
    [Fintype I₂] [DecidableEq I₁] [DecidableEq I₂]
    {Q : Matrix E (I₁ ⊕ I₂) ℝ} (hQ : Qᵀ * Q = 1)
    {Λ : I₁ ⊕ I₂ → ℝ} {lam₀ : ℝ} (hΛ : ∀ i : I₁, Λ (Sum.inl i) = lam₀)
    {H : Matrix I₁ I₁ ℝ} (hH : Hᵀ * H = 1) :
    let Q₁ : Matrix E I₁ ℝ := Matrix.of fun e i ↦ Q e (Sum.inl i)
    let Q₂ : Matrix E I₂ ℝ := Matrix.of fun e j ↦ Q e (Sum.inr j)
    let Q₁bar : Matrix E I₁ ℝ := Q₁ * Hᵀ
    let Hbar : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) ℝ := Matrix.fromBlocks H 0 0 1
    let Qbar : Matrix E (I₁ ⊕ I₂) ℝ := Q * Hbar
    Q₁barᵀ * Q₁bar = 1 ∧
    Q₁barᵀ * Q₂ = 0 ∧
    Qbarᵀ * Qbar = 1 ∧
    Qbar * diagonal Λ * Qbarᵀ = Q * diagonal Λ * Qᵀ := by
  dsimp only
  set Q₁ : Matrix E I₁ ℝ := Matrix.of fun e i ↦ Q e (Sum.inl i)
  set Q₂ : Matrix E I₂ ℝ := Matrix.of fun e j ↦ Q e (Sum.inr j)
  set Hbar : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) ℝ := Matrix.fromBlocks H 0 0 1
  have hQ₁ : Q₁ᵀ * Q₁ = 1 := by
    ext i₁ i₂
    have := congrFun (congrFun hQ (Sum.inl i₁)) (Sum.inl i₂)
    simpa [Q₁, Matrix.mul_apply, Matrix.one_apply] using this
  have hQ₁₂ : Q₁ᵀ * Q₂ = 0 := by
    ext i₁ i₂
    have := congrFun (congrFun hQ (Sum.inl i₁)) (Sum.inr i₂)
    simpa [Q₁, Q₂, Matrix.mul_apply, Matrix.one_apply] using this
  have hHt : H * Hᵀ = 1 := orthogonal_mul_transpose_eq_one hH
  have h1 : (Q₁ * Hᵀ)ᵀ * (Q₁ * Hᵀ) = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q₁ᵀ, hQ₁, Matrix.one_mul, hHt]
  have h2 : (Q₁ * Hᵀ)ᵀ * Q₂ = 0 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hQ₁₂, Matrix.mul_zero]
  have hHbar := blockHouseholder_orthogonal (I₂ := I₂) hH
  have h3 : (Q * Hbar)ᵀ * (Q * Hbar) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul,
      hHbar.1]
  have hdiag : Hbar * diagonal Λ * Hbarᵀ = diagonal Λ := by
    have hΛ_eq : diagonal Λ =
        Matrix.fromBlocks (lam₀ • (1 : Matrix I₁ I₁ ℝ)) 0 0 (diagonal (Λ ∘ Sum.inr)) := by
      ext (i | i) (j | j) <;> simp [Matrix.diagonal, Matrix.one_apply, mul_ite, hΛ]
    rw [hΛ_eq]
    simp only [Hbar, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, smul_zero, hHt]
  refine ⟨h1, h2, h3, ?_⟩
  calc (Q * Hbar) * diagonal Λ * (Q * Hbar)ᵀ
      = Q * (Hbar * diagonal Λ * Hbarᵀ) * Qᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Q * diagonal Λ * Qᵀ := by rw [hdiag]

end AppendixG_Householder

/-! ### Appendix G.3: Factored Decomposition `B = U A Uᵀ` & Orthogonal Splitting `u = u_∥ + u_⊥` -/

section AppendixG_Factored

/-- Range-basis factored representation (`sec:fact-eigen-decomp`, L3340–3365): if `B` is symmetric
and `(U * Uᵀ) * B = B` for orthonormal-column `U`, then `A := Uᵀ * B * U` is symmetric and
`B = U * A * Uᵀ`. -/
theorem factored_symm_of_range {m r : Type*} [Fintype m] [Fintype r]
    {B : Matrix m m ℝ} (hB : Bᵀ = B) (U : Matrix m r ℝ) (hproj : (U * Uᵀ) * B = B) :
    let A := Uᵀ * B * U
    Aᵀ = A ∧ B = U * A * Uᵀ := by
  dsimp only
  have hAt : (Uᵀ * B * U)ᵀ = Uᵀ * B * U := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hB, Matrix.mul_assoc]
  have hBU : B * (U * Uᵀ) = B := by
    calc B * (U * Uᵀ) = ((U * Uᵀ) * B)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hB, Matrix.mul_assoc]
      _ = B := by rw [hproj, hB]
  refine ⟨hAt, ?_⟩
  calc B = (U * Uᵀ) * B := hproj.symm
    _ = (U * Uᵀ) * (B * (U * Uᵀ)) := by rw [hBU]
    _ = U * (Uᵀ * B * U) * Uᵀ := by simp only [Matrix.mul_assoc]

/-- Rank-`r` spectral outer-product sum (`eq:diagonalization_eigen_decomposition`):
`Q * diagonal lam * Qᵀ = ∑ i, lam i • vecMulVec (fun row ↦ Q row i) (fun row ↦ Q row i)`. -/
theorem spectral_eq_sum_vecMulVec {m r : Type*} [Fintype r] [DecidableEq r]
    (Q : Matrix m r ℝ) (lam : r → ℝ) :
    Q * diagonal lam * Qᵀ = ∑ i, lam i • vecMulVec (fun row ↦ Q row i) (fun row ↦ Q row i) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Column eigenvector equation (`eq:diagonalization_eigen_decomposition_eigenvectors`): when
`Qᵀ * Q = 1`, each column of `Q` is an eigenvector of `Q * diagonal lam * Qᵀ`. -/
theorem spectral_mulVec_col {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {Q : Matrix m r ℝ} (hQ : Qᵀ * Q = 1) (lam : r → ℝ) (j : r) :
    (Q * diagonal lam * Qᵀ) *ᵥ (fun row ↦ Q row j) = lam j • (fun row ↦ Q row j) := by
  have hcol : Qᵀ *ᵥ (fun row ↦ Q row j) = Pi.single j (1 : ℝ) := by
    ext i
    have hij := congrFun (congrFun hQ i) j
    by_cases h : i = j
    · subst h; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply] using hij
    · simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, h, Ne.symm h]
        using hij
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hcol]
  ext row
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, mul_comm]

/-- Eigenvector lifting and spectral composition along `U` (`Uᵀ * U = 1`), plus zero-padding of a
low-rank spectral factorization (`L3427–3446`). -/
theorem factored_eigenvector_lift {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    [DecidableEq r] [DecidableEq p] {U : Matrix m r ℝ} (hU : Uᵀ * U = 1) :
    (∀ (A : Matrix r r ℝ) (y : r → ℝ) (μ : ℝ),
      A *ᵥ y = μ • y → (U * A * Uᵀ) *ᵥ (U *ᵥ y) = μ • (U *ᵥ y) ∧ (y ≠ 0 → U *ᵥ y ≠ 0)) ∧
    (∀ (Q : Matrix r r ℝ) (lam : r → ℝ), Qᵀ * Q = 1 →
      (U * Q)ᵀ * (U * Q) = 1 ∧
        U * (Q * diagonal lam * Qᵀ) * Uᵀ = (U * Q) * diagonal lam * (U * Q)ᵀ) ∧
    (∀ (Q : Matrix m r ℝ) (lam : r → ℝ),
      let Qpad : Matrix m (r ⊕ p) ℝ := Matrix.of fun i j ↦ Sum.elim (Q i) (fun _ ↦ 0) j
      let lamPad : r ⊕ p → ℝ := Sum.elim lam (fun _ ↦ 0)
      Qpad * diagonal lamPad * Qpadᵀ = Q * diagonal lam * Qᵀ) := by
  refine ⟨fun A y μ hy ↦ ⟨?_, fun hy0 h0 ↦ hy0 ?_⟩, fun Q lam hQ ↦ ⟨?_, ?_⟩, fun Q lam ↦ ?_⟩
  · have h2 : (U * A * Uᵀ) *ᵥ (U *ᵥ y) = U *ᵥ (A *ᵥ y) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec y Uᵀ U, hU, one_mulVec]
    rw [h2, hy, mulVec_smul]
  · have h1 : (Uᵀ * U) *ᵥ y = 0 := by rw [← mulVec_mulVec, h0, mulVec_zero]
    simpa only [hU, one_mulVec] using h1
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, hQ]
  · simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  · ext a b
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Fintype.sum_sum_type, Function.swap]

/-- Parallel projection `u_∥ = Q (Qᵀ u)` of `u` onto the column space of `Q`. -/
def uParallel {m r : Type*} [Fintype m] [Fintype r] (Q : Matrix m r ℝ) (u : m → ℝ) : m → ℝ :=
  Q *ᵥ (Qᵀ *ᵥ u)

/-- Unfolding equation for `uParallel`. -/
theorem uParallel_def {m r : Type*} [Fintype m] [Fintype r] (Q : Matrix m r ℝ) (u : m → ℝ) :
    uParallel Q u = Q *ᵥ (Qᵀ *ᵥ u) := by rfl

/-- Coordinatewise formula for `uParallel`. -/
@[simp]
theorem uParallel_apply {m r : Type*} [Fintype m] [Fintype r] (Q : Matrix m r ℝ) (u : m → ℝ)
    (i : m) : uParallel Q u i = (Q *ᵥ (Qᵀ *ᵥ u)) i := by rfl

/-- Orthogonal residual `u_⊥ = u - Q (Qᵀ u)` of `u` with respect to the column space of `Q`. -/
def uPerp {m r : Type*} [Fintype m] [Fintype r] (Q : Matrix m r ℝ) (u : m → ℝ) : m → ℝ :=
  u - uParallel Q u

/-- Unfolding equation for `uPerp`. -/
theorem uPerp_def {m r : Type*} [Fintype m] [Fintype r] (Q : Matrix m r ℝ) (u : m → ℝ) :
    uPerp Q u = u - uParallel Q u := by rfl

/-- Coordinatewise formula for `uPerp`. -/
@[simp]
theorem uPerp_apply {m r : Type*} [Fintype m] [Fintype r] (Q : Matrix m r ℝ) (u : m → ℝ)
    (i : m) : uPerp Q u i = u i - uParallel Q u i := by rfl

/-- `u = u_∥ + u_⊥`. -/
theorem uParallel_add_uPerp {m r : Type*} [Fintype m] [Fintype r]
    (Q : Matrix m r ℝ) (u : m → ℝ) : uParallel Q u + uPerp Q u = u := by
  ext i; simp

/-- When `Qᵀ * Q = 1`, `Qᵀ *ᵥ uPerp Q u = 0` and `uParallel Q u ⬝ᵥ uPerp Q u = 0`. -/
theorem dotProduct_uParallel_uPerp {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {Q : Matrix m r ℝ} (hQ : Qᵀ * Q = 1) (u : m → ℝ) :
    Qᵀ *ᵥ uPerp Q u = 0 ∧ uParallel Q u ⬝ᵥ uPerp Q u = 0 := by
  have hQtu : Qᵀ *ᵥ uPerp Q u = 0 := by
    rw [uPerp_def, mulVec_sub, uParallel_def, mulVec_mulVec, hQ, one_mulVec, sub_self]
  refine ⟨hQtu, ?_⟩
  rw [uParallel_def, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
    hQtu, dotProduct_zero]

/-- When `uPerp Q u = 0`, `Q * diagonal lam * Qᵀ + ρ • vecMulVec u u` reduces to
`Q * (diagonal lam + ρ • vecMulVec v v) * Qᵀ` with `v = Qᵀ *ᵥ u`. -/
theorem rankOne_update_of_uPerp_eq_zero {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (Q : Matrix m r ℝ) (lam : r → ℝ) (ρ : ℝ) {u : m → ℝ} (hu : uPerp Q u = 0) :
    let v := Qᵀ *ᵥ u
    Q * diagonal lam * Qᵀ + ρ • vecMulVec u u =
      Q * (diagonal lam + ρ • vecMulVec v v) * Qᵀ := by
  dsimp only
  have hu_eq : u = Q *ᵥ (Qᵀ *ᵥ u) := by
    rw [← uParallel_def]; exact sub_eq_zero.mp hu
  have houter : vecMulVec (Q *ᵥ (Qᵀ *ᵥ u)) (Q *ᵥ (Qᵀ *ᵥ u)) =
      Q * vecMulVec (Qᵀ *ᵥ u) (Qᵀ *ᵥ u) * Qᵀ := by
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply]
    rw [Finset.sum_mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  conv_lhs => rw [hu_eq, houter]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Eigenpair correspondence (`expln:updated_eigenvalues_eigenvectors`, L3511–3569): under
`Qᵀ * Q = 1` and `uPerp Q u = 0`, `(x, μ)` is an eigenpair of `B̃` iff `(y = Qᵀ x, μ)` is an
eigenpair of `Λ + ρ v vᵀ` (with `x = Q y`), and `Λ + ρ v vᵀ = U Λ' Uᵀ` lifts via `Q̃ = Q U`. -/
theorem rankOne_eigenpair_correspondence {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {Q : Matrix m r ℝ} (hQ : Qᵀ * Q = 1) (lam : r → ℝ) (ρ : ℝ) {u : m → ℝ}
    (hu : uPerp Q u = 0) :
    let v := Qᵀ *ᵥ u
    let Btilde := Q * diagonal lam * Qᵀ + ρ • vecMulVec u u
    let M := diagonal lam + ρ • vecMulVec v v
    (∀ (x : m → ℝ) (μ : ℝ), Btilde *ᵥ x = μ • x → M *ᵥ (Qᵀ *ᵥ x) = μ • (Qᵀ *ᵥ x)) ∧
    (∀ (y : r → ℝ) (μ : ℝ), M *ᵥ y = μ • y →
      Btilde *ᵥ (Q *ᵥ y) = μ • (Q *ᵥ y) ∧ (y ≠ 0 → Q *ᵥ y ≠ 0)) ∧
    (∀ (U : Matrix r r ℝ) (lam' : r → ℝ), Uᵀ * U = 1 → M = U * diagonal lam' * Uᵀ →
      (Q * U)ᵀ * (Q * U) = 1 ∧ Btilde = (Q * U) * diagonal lam' * (Q * U)ᵀ) := by
  dsimp only
  have hB : Q * diagonal lam * Qᵀ + ρ • vecMulVec u u =
      Q * (diagonal lam + ρ • vecMulVec (Qᵀ *ᵥ u) (Qᵀ *ᵥ u)) * Qᵀ :=
    rankOne_update_of_uPerp_eq_zero Q lam ρ hu
  refine ⟨fun x μ hx ↦ ?_, fun y μ hy ↦ ⟨?_, fun hy0 h0 ↦ hy0 ?_⟩,
    fun U lam' hU hM ↦ ⟨?_, ?_⟩⟩
  · have hQx : (Q * diagonal lam * Qᵀ + ρ • vecMulVec u u) *ᵥ x =
        Q *ᵥ ((diagonal lam + ρ • vecMulVec (Qᵀ *ᵥ u) (Qᵀ *ᵥ u)) *ᵥ (Qᵀ *ᵥ x)) := by
      rw [hB, ← mulVec_mulVec, ← mulVec_mulVec]
    have h1 := congrArg Qᵀ.mulVec (hQx.symm.trans hx)
    rwa [mulVec_mulVec, hQ, one_mulVec, mulVec_smul] at h1
  · calc (Q * diagonal lam * Qᵀ + ρ • vecMulVec u u) *ᵥ (Q *ᵥ y)
        = Q *ᵥ ((diagonal lam + ρ • vecMulVec (Qᵀ *ᵥ u) (Qᵀ *ᵥ u)) *ᵥ (Qᵀ *ᵥ (Q *ᵥ y))) := by
          rw [hB, ← mulVec_mulVec, ← mulVec_mulVec]
      _ = Q *ᵥ ((diagonal lam + ρ • vecMulVec (Qᵀ *ᵥ u) (Qᵀ *ᵥ u)) *ᵥ y) := by
          rw [mulVec_mulVec y Qᵀ Q, hQ, one_mulVec]
      _ = μ • (Q *ᵥ y) := by rw [hy, mulVec_smul]
  · have := congrArg Qᵀ.mulVec h0
    rwa [mulVec_mulVec, hQ, one_mulVec, mulVec_zero] at this
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul, hU]
  · rw [hB, hM]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]

end AppendixG_Factored

/-! ### Appendix H.1: Trace Identity, Secular Equation, and `thm:eigenvalue_updates` -/

section AppendixH_SecularAndUpdates

/-- Hermiticity helper for `diagonal lam + ρ • vecMulVec v v`. -/
theorem isHermitian_diagAddRankOne {m : Type*} [DecidableEq m]
    (lam v : m → ℝ) (ρ : ℝ) : (diagonal lam + ρ • vecMulVec v v).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.vecMulVec_apply]
  · simp [hij, Ne.symm hij, Matrix.vecMulVec_apply, mul_comm]

/-- Trace energy identity (`eqn:incremental_eigenvalue_energy`, L3643–3647):
`(B + ρ • vecMulVec u u).trace - B.trace = ρ * (u ⬝ᵥ u)`. -/
theorem trace_rankOne_sub_eq {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) (ρ : ℝ) :
    (B + ρ • vecMulVec u u).trace - B.trace = ρ * (u ⬝ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, Finset.sum_add_distrib, add_sub_cancel_left,
    dotProduct, Finset.mul_sum]

/-- Trace energy identity on ascending eigenvalues of `diagonal lam + ρ • vecMulVec v v`. -/
theorem sum_eigenvaluesInc_rankOne_sub_eq {m : ℕ} (lam v : Fin m → ℝ) (ρ : ℝ) :
    let C := diagonal lam + ρ • vecMulVec v v
    let hC : C.IsHermitian := isHermitian_diagAddRankOne lam v ρ
    (∑ i : Fin m, hC.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)) - ∑ i, lam i =
      ρ * (v ⬝ᵥ v) := by
  dsimp only
  set C := diagonal lam + ρ • vecMulVec v v
  set hC := isHermitian_diagAddRankOne lam v ρ
  have htr : ∑ i : Fin m, hC.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i) = C.trace := by
    let e₁ : Fin m ≃ Fin (Fintype.card (Fin m)) := Fin.castOrderIso (Fintype.card_fin m).symm
    let e₂ : Fin (Fintype.card (Fin m)) ≃ Fin m := Fintype.equivOfCardEq (Fintype.card_fin _)
    have h1 : ∑ i : Fin m, hC.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i) =
        ∑ k : Fin (Fintype.card (Fin m)), hC.eigenvalues₀ k := by
      calc ∑ i : Fin m, hC.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)
          = ∑ k : Fin (Fintype.card (Fin m)), hC.eigenvaluesInc k :=
            Fintype.sum_equiv e₁ _ _ (fun _ ↦ rfl)
        _ = ∑ k : Fin (Fintype.card (Fin m)), hC.eigenvalues₀ k.rev := rfl
        _ = ∑ k : Fin (Fintype.card (Fin m)), hC.eigenvalues₀ k :=
            Fintype.sum_equiv Fin.revPerm (fun k ↦ hC.eigenvalues₀ k.rev) hC.eigenvalues₀
              (fun _ ↦ rfl)
    have h2 : ∑ k : Fin (Fintype.card (Fin m)), hC.eigenvalues₀ k = ∑ j : Fin m, hC.eigenvalues j :=
      Fintype.sum_equiv e₂ hC.eigenvalues₀ hC.eigenvalues
        (fun k ↦ (hC.eigenvalues_apply_equivOfCardEq k).symm)
    rw [h1, h2, hC.trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [htr, ← trace_diagonal lam]
  exact trace_rankOne_sub_eq (diagonal lam) v ρ

/-- Scaled eigenvector rank-1 update (`sec:scal-eigenv-case`, L3743–3759): when `v = α • e_j`,
`diagonal lam + ρ • vecMulVec v v = diagonal (Function.update lam j (lam j + ρ * α^2))`. -/
theorem rankOne_scaled_eigenvector_update {m r : Type*} [Fintype r] [DecidableEq r]
    (Q : Matrix m r ℝ) (lam : r → ℝ) (j : r) (α ρ : ℝ) :
    let v : r → ℝ := α • Pi.single j 1
    let u : m → ℝ := α • (fun row ↦ Q row j)
    diagonal lam + ρ • vecMulVec v v = diagonal (Function.update lam j (lam j + ρ * α ^ 2)) ∧
      Q * diagonal lam * Qᵀ + ρ • vecMulVec u u =
        Q * diagonal (Function.update lam j (lam j + ρ * α ^ 2)) * Qᵀ := by
  dsimp only
  have hv : diagonal lam + ρ • vecMulVec (α • Pi.single j 1) (α • Pi.single j 1) =
      diagonal (Function.update lam j (lam j + ρ * α ^ 2)) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases haj : a = j
      · subst haj
        simp only [Matrix.add_apply, Matrix.diagonal_apply, ↓reduceIte, Matrix.smul_apply,
          Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Function.update_self]
        ring
      · simp [Matrix.vecMulVec_apply, haj, Function.update_of_ne]
    · simp only [Matrix.add_apply, Matrix.diagonal_apply, hab, ↓reduceIte, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, zero_add]
      by_cases ha : a = j
      · by_cases hb : b = j
        · exact False.elim (hab (ha.trans hb.symm))
        · simp [ha, hb]
      · simp [ha]
  refine ⟨hv, ?_⟩
  have hQ : ρ • vecMulVec (α • fun row ↦ Q row j) (α • fun row ↦ Q row j) =
      Q * (ρ • vecMulVec (α • Pi.single j 1) (α • Pi.single j 1)) * Qᵀ := by
    ext a b
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Pi.single_apply]
    rw [Finset.sum_eq_single j (fun x _ hx ↦ by simp [hx])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    rw [Finset.sum_eq_single j (fun x _ hx ↦ by simp [hx])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp only [↓reduceIte]
    ring
  rw [hQ]
  simp only [← hv, Matrix.mul_add, Matrix.add_mul]

/-- Secular function `f(μ) = 1 + ρ * ∑ i, v i ^ 2 / (lam i - μ)` (`eqn:secular_equation`,
L3795). -/
def secularFun {m : ℕ} (lam v : Fin m → ℝ) (ρ μ : ℝ) : ℝ :=
  1 + ρ * ∑ i, v i ^ 2 / (lam i - μ)

/-- Unfolding equation for `secularFun`. -/
theorem secularFun_def {m : ℕ} (lam v : Fin m → ℝ) (ρ μ : ℝ) :
    secularFun lam v ρ μ = 1 + ρ * ∑ i, v i ^ 2 / (lam i - μ) := by rfl

/-- Bridge between `secularFun` and `Matrix.addRationalSecular`. -/
theorem secularFun_eq_sub_addRationalSecular {m : ℕ} (lam v : Fin m → ℝ) (ρ μ : ℝ) :
    secularFun lam v ρ μ = 1 - ρ * Matrix.addRationalSecular lam (fun i ↦ v i ^ 2) μ := by
  rw [secularFun_def, Matrix.addRationalSecular_def, sub_eq_add_neg, ← mul_neg,
    ← Finset.sum_neg_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← div_neg, neg_sub]

/-- Secular determinant factorization (`eqn:secular_equation`, L3785–3797), valid for every `ρ : ℝ`
and every `μ` avoiding `lam k`. -/
theorem det_rankOne_sub_mul_one_eq_secular {m : ℕ} (lam v : Fin m → ℝ) (ρ μ : ℝ)
    (hμ : ∀ k, lam k ≠ μ) :
    (diagonal lam + ρ • vecMulVec v v - μ • (1 : Matrix (Fin m) (Fin m) ℝ)).det =
      (∏ j, (lam j - μ)) * secularFun lam v ρ μ := by
  rw [secularFun_eq_sub_addRationalSecular]
  exact Matrix.det_add_smul_vecMulVec_diagonal lam v ρ μ hμ

/-- Cleared-denominator polynomial form of the rank-1 characteristic determinant (L3876–3886),
valid for all `μ : ℝ` including poles `lam i`. -/
theorem det_rankOne_sub_mul_one_eq_poly {m : ℕ} (lam v : Fin m → ℝ) (ρ μ : ℝ) :
    (diagonal lam + ρ • vecMulVec v v - μ • (1 : Matrix (Fin m) (Fin m) ℝ)).det =
      (∏ j, (lam j - μ)) +
        ρ * ∑ k, v k ^ 2 * ∏ j ∈ Finset.univ.erase k, (lam j - μ) := by
  let Pmat : Matrix (Fin m) (Fin m) (Polynomial ℝ) :=
    diagonal (fun i ↦ Polynomial.C (lam i) - Polynomial.X) +
      Polynomial.C ρ • vecMulVec (fun i ↦ Polynomial.C (v i)) (fun i ↦ Polynomial.C (v i))
  let P : Polynomial ℝ := Pmat.det
  let Q : Polynomial ℝ :=
    (∏ j, (Polynomial.C (lam j) - Polynomial.X)) +
      Polynomial.C ρ * ∑ k, Polynomial.C (v k ^ 2) *
        ∏ j ∈ Finset.univ.erase k, (Polynomial.C (lam j) - Polynomial.X)
  have hP_eval : ∀ x : ℝ, P.eval x =
      (diagonal lam + ρ • vecMulVec v v - x • (1 : Matrix (Fin m) (Fin m) ℝ)).det := fun x ↦ by
    have hmap := RingHom.map_det (Polynomial.evalRingHom x) Pmat
    have hm : Pmat.map (Polynomial.evalRingHom x) =
        diagonal lam + ρ • vecMulVec v v - x • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Pmat, Matrix.vecMulVec_apply]; ring
      · simp [Pmat, hij, Matrix.vecMulVec_apply]
    rw [RingHom.mapMatrix_apply, hm] at hmap
    simpa only [Polynomial.coe_evalRingHom, P] using hmap
  have hQ_eval : ∀ x : ℝ, Q.eval x =
      (∏ j, (lam j - x)) + ρ * ∑ k, v k ^ 2 * ∏ j ∈ Finset.univ.erase k, (lam j - x) := fun x ↦ by
    simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp [Polynomial.coe_evalRingHom, Polynomial.eval_prod]
  have hinf : {x : ℝ | P.eval x = Q.eval x}.Infinite := by
    refine (Set.infinite_univ.sdiff (Set.finite_range lam)).mono fun x hx ↦ ?_
    have hx' : ∀ k, lam k ≠ x := fun k heq ↦ hx.2 ⟨k, heq⟩
    change P.eval x = Q.eval x
    rw [hP_eval, hQ_eval, det_rankOne_sub_mul_one_eq_secular lam v ρ x hx', secularFun_def,
      mul_add, mul_one, ← mul_assoc, mul_comm (∏ j, (lam j - x)) ρ, mul_assoc, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hne : lam k - x ≠ 0 := sub_ne_zero.mpr (hx' k)
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ lam j - x) (Finset.mem_univ k)]
    field_simp
  have heq := Polynomial.eq_of_infinite_eval_eq P Q hinf
  simpa only [hP_eval, hQ_eval] using congrArg (Polynomial.eval μ) heq

/-- At `μ = lam i`, the characteristic determinant equals
`ρ * v i ^ 2 * ∏ j ≠ i, (lam j - lam i)` (L3882–3886). -/
theorem det_rankOne_sub_mul_one_at_pole {m : ℕ} (lam v : Fin m → ℝ) (ρ : ℝ) (i : Fin m) :
    (diagonal lam + ρ • vecMulVec v v - lam i • (1 : Matrix (Fin m) (Fin m) ℝ)).det =
      ρ * v i ^ 2 * ∏ j ∈ Finset.univ.erase i, (lam j - lam i) := by
  rw [det_rankOne_sub_mul_one_eq_poly]
  have hprod0 : ∏ j : Fin m, (lam j - lam i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (lam i))
  have hsum : ∑ k : Fin m, v k ^ 2 * ∏ j ∈ Finset.univ.erase k, (lam j - lam i) =
      v i ^ 2 * ∏ j ∈ Finset.univ.erase i, (lam j - lam i) := by
    refine Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
    have h0 : ∏ j ∈ Finset.univ.erase k, (lam j - lam i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩) (sub_self _)
    rw [h0, mul_zero]
  rw [hprod0, zero_add, hsum, mul_assoc]

/-- Derivative of the secular function (`L3812`): away from poles `lam i`,
`f'(μ) = ρ * ∑ i, v i ^ 2 / (lam i - μ) ^ 2`. -/
theorem hasDerivAt_secularFun {m : ℕ} (lam v : Fin m → ℝ) (ρ μ : ℝ) (hμ : ∀ i, lam i ≠ μ) :
    HasDerivAt (secularFun lam v ρ) (ρ * ∑ i, v i ^ 2 / (lam i - μ) ^ 2) μ := by
  have hterm : ∀ i : Fin m,
      HasDerivAt (fun x ↦ v i ^ 2 / (lam i - x)) (v i ^ 2 / (lam i - μ) ^ 2) μ := fun i ↦ by
    have hsub : HasDerivAt (fun x ↦ lam i - x) (-1) μ := by
      simpa using HasDerivAt.const_sub (lam i) (hasDerivAt_id μ)
    have hinv := hsub.inv (sub_ne_zero.mpr (hμ i))
    have hmul := (hasDerivAt_const μ (v i ^ 2)).mul hinv
    convert hmul using 1
    · ext x; simp [div_eq_mul_inv]
    · ring
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  exact (hsum.const_mul ρ).const_add 1

private lemma rankOne_rank_le {m : ℕ} (v : Fin m → ℝ) (ρ : ℝ) :
    (ρ • vecMulVec v v).rank ≤ 1 := by
  rw [show ρ • vecMulVec v v = vecMulVec (ρ • v) v by
    ext i j; simp [Matrix.vecMulVec_apply]; ring]
  exact Matrix.rank_vecMulVec_le _ _

/-- Eigenvalue identification via an orthonormal eigenbasis on `Fin m`. -/
theorem eigenvaluesInc_of_eigenbasis_Fin {m : ℕ} (hm : 0 < m)
    {C : Matrix (Fin m) (Fin m) ℝ} (hC : C.IsHermitian) {μ : Fin m → ℝ}
    (hμ_anti : Antitone μ) {w : Fin m → (Fin m → ℝ)}
    (hw_orth : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0)
    (hw_eig : ∀ i, C *ᵥ w i = μ i • w i) (j : Fin m) :
    hC.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm j) = μ j.rev := by
  have : Nonempty (Fin (Fintype.card (Fin m))) := ⟨⟨0, by simp [hm]⟩⟩
  let e : Fin (Fintype.card (Fin m)) ≃o Fin m := Fin.castOrderIso (Fintype.card_fin m)
  let b₀ : Fin (Fintype.card (Fin m)) → EuclideanSpace ℝ (Fin m) :=
    fun i ↦ WithLp.toLp 2 (w (e i))
  have hb_orth : Orthonormal ℝ b₀ := by
    rw [orthonormal_iff_ite]
    intro i k
    rw [PiLp.inner_apply]
    simpa only [b₀, RCLike.inner_apply, conj_trivial, mul_comm, dotProduct,
      e.apply_eq_iff_eq] using hw_orth (e i) (e k)
  let B : Module.Basis (Fin (Fintype.card (Fin m))) ℝ (EuclideanSpace ℝ (Fin m)) :=
    basisOfOrthonormalOfCardEqFinrank hb_orth (by simp)
  let OB := B.toOrthonormalBasis (by simpa [B, coe_basisOfOrthonormalOfCardEqFinrank] using hb_orth)
  have hOB_apply : ∀ i, OB i = b₀ i := fun i ↦ by
    simp [OB, B, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  have heig : ∀ i, C.toEuclideanLin (OB i) = (μ (e i)) • OB i := fun i ↦ by
    rw [hOB_apply]
    ext a
    simpa [b₀, toLpLin_apply] using congrFun (hw_eig (e i)) a
  have hspec := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr hC) finrank_euclideanSpace OB
    (fun i k hik ↦ hμ_anti (e.monotone hik)) heig
  rw [Matrix.IsHermitian.eigenvaluesInc_def]
  have heq := congrFun hspec (Fin.cast (Fintype.card_fin m).symm j).rev
  simpa only [Matrix.IsHermitian.eigenvalues₀] using heq.trans (congrArg μ (Fin.ext (by simp [e])))

/-- **Theorem (`thm:eigenvalue_updates`, Appendix H.1, L3937–3967)**: general and strict interlacing
plus convex weight representation `λ'_i = λ_i + ρ p_i` (`p_i ∈ [0, 1]`, `∑ p_i = 1`) for rank-1
updates and downdates of a diagonal matrix. At `m = 1`, `λ'_0 = λ_0 + ρ` (`p_0 = 1`), so the outer
trace bound and `p_i < 1` are strict for `1 < m`. -/
theorem rankOne_eigenvalue_updates {m : ℕ} {lam v : Fin m → ℝ}
    (hlam : Monotone lam) (hv : v ⬝ᵥ v = 1) (ρ : ℝ) :
    let C : Matrix (Fin m) (Fin m) ℝ := diagonal lam + ρ • vecMulVec v v
    let hC : C.IsHermitian := isHermitian_diagAddRankOne lam v ρ
    let lam' : Fin m → ℝ := fun i ↦ hC.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)
    (∃ p : Fin m → ℝ, (∀ i, p i ∈ Set.Icc 0 1) ∧ ∑ i, p i = 1 ∧
      ∀ i, lam' i = lam i + ρ * p i) ∧
    (0 < ρ →
      (∀ i, lam i ≤ lam' i) ∧
      (∀ i (hi : i.1 + 1 < m), lam' i ≤ lam ⟨i.1 + 1, hi⟩) ∧
      (∀ hm : 0 < m, lam' ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ≤
        lam ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ + ρ)) ∧
    (ρ < 0 →
      (∀ i, lam' i ≤ lam i) ∧
      (∀ i (hi : 0 < i.1), lam ⟨i.1 - 1, by omega⟩ ≤ lam' i) ∧
      (∀ hm : 0 < m, lam ⟨0, hm⟩ + ρ ≤ lam' ⟨0, hm⟩)) ∧
    (StrictMono lam → (∀ i, v i ≠ 0) → ρ ≠ 0 →
      (∃ p : Fin m → ℝ, (∀ i, 0 < p i) ∧ (1 < m → ∀ i, p i < 1) ∧ ∑ i, p i = 1 ∧
        ∀ i, lam' i = lam i + ρ * p i) ∧
      (0 < ρ →
        (∀ i, lam i < lam' i) ∧
        (∀ i (hi : i.1 + 1 < m), lam' i < lam ⟨i.1 + 1, hi⟩) ∧
        (1 < m → ∀ hm : 0 < m, lam' ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ <
          lam ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ + ρ)) ∧
      (ρ < 0 →
        (∀ i, lam' i < lam i) ∧
        (∀ i (hi : 0 < i.1), lam ⟨i.1 - 1, by omega⟩ < lam' i) ∧
        (1 < m → ∀ hm : 0 < m, lam ⟨0, hm⟩ + ρ < lam' ⟨0, hm⟩))) := by
  dsimp only
  set C := diagonal lam + ρ • vecMulVec v v
  set hC := isHermitian_diagAddRankOne lam v ρ
  set hA := Matrix.isHermitian_diagonal lam
  let lam' : Fin m → ℝ := fun i ↦ hC.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i)
  have hm : 0 < m := by
    by_contra hm0
    have hz : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hz
    simp at hv
  have htr : ∑ i : Fin m, (lam' i - lam i) = ρ := by
    rw [Finset.sum_sub_distrib]
    simpa [hv] using sum_eigenvaluesInc_rankOne_sub_eq lam v ρ
  have hA_eq : ∀ i : Fin m, hA.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i) = lam i :=
    fun i ↦ by simpa using hA.eigenvaluesInc_diagonal hlam (Fin.cast (Fintype.card_fin m).symm i)
  have hpos_part : 0 < ρ →
      (∀ i, lam i ≤ lam' i) ∧
      (∀ i (hi : i.1 + 1 < m), lam' i ≤ lam ⟨i.1 + 1, hi⟩) ∧
      (∀ hm : 0 < m, lam' ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ≤
        lam ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ + ρ) := fun hρ ↦ by
    have hpsd : (C - diagonal lam).PosSemidef := by
      rw [show C - diagonal lam = ρ • vecMulVec v v by simp [C]]
      exact (Matrix.posSemidef_vecMulVec_self_star v).smul hρ.le
    have h1 : ∀ i, lam i ≤ lam' i := fun i ↦ by
      rw [← hA_eq i]
      exact hA.eigenvalues₀_mono_of_sub_posSemidef hC hpsd _
    have hrank : (C - diagonal lam).rank ≤ 1 := by
      rw [show C - diagonal lam = ρ • vecMulVec v v by simp [C]]
      exact rankOne_rank_le v ρ
    have h2 : ∀ i (hi : i.1 + 1 < m), lam' i ≤ lam ⟨i.1 + 1, hi⟩ := fun i hi ↦ by
      let j : Fin m := ⟨i.1 + 1, hi⟩
      rw [← hA_eq j]
      have hk : ((Fin.cast (Fintype.card_fin m).symm j).rev : ℕ) + 1 ≤
          ((Fin.cast (Fintype.card_fin m).symm i).rev : ℕ) := by
        have := i.isLt
        simp only [Fin.val_rev, Fin.val_cast, Fintype.card_fin, j]; omega
      exact hC.eigenvalues₀_le_of_rank_sub_le hA hrank hk
    have h3 : ∀ hm0 : 0 < m, lam' ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ ≤
        lam ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ + ρ := fun hm0 ↦ by
      let last : Fin m := ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩
      have hsingle : lam' last - lam last ≤ ∑ k : Fin m, (lam' k - lam k) :=
        Finset.single_le_sum (fun k _ ↦ sub_nonneg.mpr (h1 k)) (Finset.mem_univ last)
      linarith [htr]
    exact ⟨h1, h2, h3⟩
  have hneg_part : ρ < 0 →
      (∀ i, lam' i ≤ lam i) ∧
      (∀ i (hi : 0 < i.1), lam ⟨i.1 - 1, by omega⟩ ≤ lam' i) ∧
      (∀ hm : 0 < m, lam ⟨0, hm⟩ + ρ ≤ lam' ⟨0, hm⟩) := fun hρ ↦ by
    have hpsd : (diagonal lam - C).PosSemidef := by
      rw [show diagonal lam - C = (-ρ) • vecMulVec v v by ext i j; simp [C]]
      exact (Matrix.posSemidef_vecMulVec_self_star v).smul (neg_pos.mpr hρ).le
    have h1 : ∀ i, lam' i ≤ lam i := fun i ↦ by
      rw [← hA_eq i]
      exact hC.eigenvalues₀_mono_of_sub_posSemidef hA hpsd _
    have hrank : (diagonal lam - C).rank ≤ 1 := by
      rw [show diagonal lam - C = (-ρ) • vecMulVec v v by ext i j; simp [C]]
      exact rankOne_rank_le v (-ρ)
    have h2 : ∀ i (hi : 0 < i.1), lam ⟨i.1 - 1, by omega⟩ ≤ lam' i := fun i hi ↦ by
      let j : Fin m := ⟨i.1 - 1, by omega⟩
      rw [← hA_eq j]
      have hk : ((Fin.cast (Fintype.card_fin m).symm i).rev : ℕ) + 1 ≤
          ((Fin.cast (Fintype.card_fin m).symm j).rev : ℕ) := by
        have := i.isLt
        simp only [Fin.val_rev, Fin.val_cast, Fintype.card_fin, j]; omega
      exact hA.eigenvalues₀_le_of_rank_sub_le hC hrank hk
    have h3 : ∀ hm0 : 0 < m, lam ⟨0, hm0⟩ + ρ ≤ lam' ⟨0, hm0⟩ := fun hm0 ↦ by
      let z : Fin m := ⟨0, hm0⟩
      have hsingle : lam z - lam' z ≤ ∑ k : Fin m, (lam k - lam' k) :=
        Finset.single_le_sum (fun k _ ↦ sub_nonneg.mpr (h1 k)) (Finset.mem_univ z)
      have htr' : ∑ k : Fin m, (lam k - lam' k) = -ρ := by
        simpa [Finset.sum_sub_distrib] using congrArg Neg.neg htr
      linarith
    exact ⟨h1, h2, h3⟩
  have hgen_dist : ∃ p : Fin m → ℝ, (∀ i, p i ∈ Set.Icc 0 1) ∧ ∑ i, p i = 1 ∧
      ∀ i, lam' i = lam i + ρ * p i := by
    rcases lt_trichotomy ρ 0 with hρ | rfl | hρ
    · refine ⟨fun i ↦ (lam' i - lam i) / ρ, fun i ↦ ⟨?_, ?_⟩, ?_, fun i ↦ ?_⟩
      · exact div_nonneg_of_nonpos (sub_nonpos.mpr ((hneg_part hρ).1 i)) hρ.le
      · rw [div_le_iff_of_neg hρ]
        have hsum_neg : ∑ k : Fin m, (lam k - lam' k) = -ρ := by
          simpa [Finset.sum_sub_distrib] using congrArg Neg.neg htr
        have hle := Finset.single_le_sum
          (fun k _ ↦ sub_nonneg.mpr ((hneg_part hρ).1 k)) (Finset.mem_univ i)
        linarith
      · rw [← Finset.sum_div, htr, div_self hρ.ne]
      · rw [mul_div_cancel₀ _ hρ.ne]; ring
    · refine ⟨Pi.single ⟨0, hm⟩ 1, fun i ↦ ?_, by simp, fun i ↦ ?_⟩
      · by_cases hi : i = ⟨0, hm⟩ <;> simp [hi]
      · have hCeq : C = diagonal lam := by simp [C]
        rw [zero_mul, add_zero, ← hA_eq i]
        exact congrFun (hC.eigenvaluesInc_congr hCeq hA) _
    · refine ⟨fun i ↦ (lam' i - lam i) / ρ, fun i ↦ ⟨?_, ?_⟩, ?_, fun i ↦ ?_⟩
      · exact div_nonneg (sub_nonneg.mpr ((hpos_part hρ).1 i)) hρ.le
      · rw [div_le_one hρ]
        have hle := Finset.single_le_sum
          (fun k _ ↦ sub_nonneg.mpr ((hpos_part hρ).1 k)) (Finset.mem_univ i)
        linarith
      · rw [← Finset.sum_div, htr, div_self hρ.ne']
      · rw [mul_div_cancel₀ _ hρ.ne']; ring
  have hstrict_part : StrictMono lam → (∀ i, v i ≠ 0) → ρ ≠ 0 →
      (∃ p : Fin m → ℝ, (∀ i, 0 < p i) ∧ (1 < m → ∀ i, p i < 1) ∧ ∑ i, p i = 1 ∧
        ∀ i, lam' i = lam i + ρ * p i) ∧
      (0 < ρ →
        (∀ i, lam i < lam' i) ∧
        (∀ i (hi : i.1 + 1 < m), lam' i < lam ⟨i.1 + 1, hi⟩) ∧
        (1 < m → ∀ hm : 0 < m, lam' ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ <
          lam ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ + ρ)) ∧
      (ρ < 0 →
        (∀ i, lam' i < lam i) ∧
        (∀ i (hi : 0 < i.1), lam ⟨i.1 - 1, by omega⟩ < lam' i) ∧
        (1 < m → ∀ hm : 0 < m, lam ⟨0, hm⟩ + ρ < lam' ⟨0, hm⟩)) := by
    intro hlamS hvne hρ0
    have hsPos : 0 < ρ →
        (∀ i, lam i < lam' i) ∧
        (∀ i (hi : i.1 + 1 < m), lam' i < lam ⟨i.1 + 1, hi⟩) ∧
        (1 < m → ∀ hm : 0 < m, lam' ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ <
          lam ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ + ρ) := fun hρ ↦ by
      let lamD : Fin m → ℝ := fun i ↦ lam i.rev
      let vD : Fin m → ℝ := fun i ↦ v i.rev
      have hlamD : StrictAnti lamD := fun a b hab ↦ hlamS (Fin.rev_lt_rev.mpr hab)
      have hvD : ∀ i, vD i ≠ 0 := fun i ↦ hvne i.rev
      let μ := Matrix.rankOneAddEig hlamD hvD hρ
      have hμ_gt : ∀ j, lamD j < μ j := Matrix.rankOneAddEig_gt hlamD hvD hρ
      have hμ_lt : ∀ (j : Fin m) (hj : 0 < j.1), μ j < lamD ⟨j.1 - 1, by omega⟩ :=
        fun j hj ↦ Matrix.rankOneAddEig_lt hlamD hvD hρ hj
      have hμ_sec : ∀ j, ρ * Matrix.addRationalSecular lamD (fun k ↦ vD k ^ 2) (μ j) = 1 :=
        Matrix.rankOneAddEig_secular hlamD hvD hρ
      obtain ⟨hμ_anti, hμ_pole⟩ := Matrix.rankOneAddEig_strictAnti hlamD hvD hρ
      let w : Fin m → (Fin m → ℝ) :=
        fun j r ↦ Matrix.rankOneAddEigenvector lamD vD (μ j) r.rev
      have hw_orth : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0 := fun i j ↦ by
        have horth := Matrix.dotProduct_rankOneAddEigenvector ⟨⟨0, hm⟩, hvD _⟩
          hμ_anti.injective hμ_pole hμ_sec i j
        have hdot : w i ⬝ᵥ w j = Matrix.rankOneAddEigenvector lamD vD (μ i) ⬝ᵥ
            Matrix.rankOneAddEigenvector lamD vD (μ j) :=
          Fintype.sum_equiv Fin.revPerm
            (fun r ↦ Matrix.rankOneAddEigenvector lamD vD (μ i) r.rev *
              Matrix.rankOneAddEigenvector lamD vD (μ j) r.rev)
            (fun r ↦ Matrix.rankOneAddEigenvector lamD vD (μ i) r *
              Matrix.rankOneAddEigenvector lamD vD (μ j) r)
            (fun _ ↦ rfl)
        exact hdot.trans horth
      have hw_eig : ∀ j, C *ᵥ w j = μ j • w j := fun j ↦ by
        have he := Matrix.rankOneAdd_mulVec_eigenvector (α := ρ) (hμ_pole j) (hμ_sec j)
        ext r
        have hCr : (C *ᵥ w j) r =
            ((diagonal lamD + ρ • vecMulVec vD vD) *ᵥ
              Matrix.rankOneAddEigenvector lamD vD (μ j)) r.rev := by
          simp only [C, mulVec, dotProduct, Matrix.add_apply, Matrix.diagonal_apply,
            Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, w, lamD, vD]
          exact Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ by simp [Fin.rev_inj]
        rw [hCr, he]
        rfl
      have hlam'_eq : ∀ i, lam' i = μ i.rev := fun i ↦
        eigenvaluesInc_of_eigenbasis_Fin hm hC hμ_anti.antitone hw_orth hw_eig i
      have h1 : ∀ i, lam i < lam' i := fun i ↦ by
        rw [hlam'_eq i]; simpa [lamD] using hμ_gt i.rev
      have h2 : ∀ i (hi : i.1 + 1 < m), lam' i < lam ⟨i.1 + 1, hi⟩ := fun i hi ↦ by
        rw [hlam'_eq i]
        have hj : 0 < i.rev.1 := by simp only [Fin.val_rev]; omega
        have hlt := hμ_lt i.rev hj
        have hid : lamD ⟨i.rev.1 - 1, by omega⟩ = lam ⟨i.1 + 1, hi⟩ := by
          simp only [lamD]
          congr 1
          exact Fin.ext (by simp only [Fin.val_rev]; omega)
        exact hid ▸ hlt
      have h3 : 1 < m → ∀ hm0 : 0 < m, lam' ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ <
          lam ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ + ρ := fun hm1 hm0 ↦ by
        let last : Fin m := ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩
        let zero : Fin m := ⟨0, hm0⟩
        have hne : zero ≠ last := Fin.ne_of_lt (by simp [zero, last]; omega)
        have h0pos : 0 < lam' zero - lam zero := sub_pos.mpr (h1 zero)
        have hsum_le : (lam' zero - lam zero) + (lam' last - lam last) ≤
            ∑ k : Fin m, (lam' k - lam k) :=
          Finset.add_le_sum (fun k _ ↦ sub_nonneg.mpr ((hpos_part hρ).1 k))
            (Finset.mem_univ zero) (Finset.mem_univ last) hne
        linarith [htr]
      exact ⟨h1, h2, h3⟩
    have hsNeg : ρ < 0 →
        (∀ i, lam' i < lam i) ∧
        (∀ i (hi : 0 < i.1), lam ⟨i.1 - 1, by omega⟩ < lam' i) ∧
        (1 < m → ∀ hm : 0 < m, lam ⟨0, hm⟩ + ρ < lam' ⟨0, hm⟩) := fun hρ ↦ by
      set c := -ρ
      have hc : 0 < c := neg_pos.mpr hρ
      obtain ⟨ξ, ⟨hξ_lt, hξ_gt, hξ_sec⟩, _⟩ :=
        Matrix.existsUnique_rankOneSub_eig hlamS hvne hc
      obtain ⟨hξ_mono, hξ_pole⟩ := Matrix.strictMono_of_rankOneSub_interlacing hlamS hξ_lt hξ_gt
      let w : Fin m → (Fin m → ℝ) := fun j ↦ Matrix.rankOneSubEigenvector lam v (ξ j.rev)
      have hw_orth : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0 :=
        Matrix.dotProduct_rankOneSubEigenvector ⟨⟨0, hm⟩, hvne _⟩
          (hξ_mono.injective.comp Fin.revPerm.injective) (fun r k ↦ hξ_pole r.rev k)
          (fun r ↦ hξ_sec r.rev)
      have hCsub : C = diagonal lam - c • vecMulVec v v := by
        ext i j; simp [C, c]
      have hw_eig : ∀ j, C *ᵥ w j = ξ j.rev • w j := fun j ↦ by
        rw [hCsub]
        exact Matrix.rankOneSub_mulVec_eigenvector (hξ_pole j.rev) (hξ_sec j.rev)
      have hanti : Antitone (fun j : Fin m ↦ ξ j.rev) := fun a b hab ↦
        hξ_mono.monotone (Fin.rev_le_rev.mpr hab)
      have hlam'_eq : ∀ i, lam' i = ξ i := fun i ↦ by
        have heq := eigenvaluesInc_of_eigenbasis_Fin hm hC hanti hw_orth hw_eig i
        simpa only [Fin.rev_rev] using heq
      have h1 : ∀ i, lam' i < lam i := fun i ↦ by rw [hlam'_eq]; exact hξ_lt i
      have h2 : ∀ i (hi : 0 < i.1), lam ⟨i.1 - 1, by omega⟩ < lam' i := fun i hi ↦ by
        rw [hlam'_eq]; exact hξ_gt i hi
      have h3 : 1 < m → ∀ hm0 : 0 < m, lam ⟨0, hm0⟩ + ρ < lam' ⟨0, hm0⟩ := fun hm1 hm0 ↦ by
        let last : Fin m := ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩
        let zero : Fin m := ⟨0, hm0⟩
        have hne : zero ≠ last := Fin.ne_of_lt (by simp [zero, last]; omega)
        have hlpos : 0 < lam last - lam' last := sub_pos.mpr (h1 last)
        have hsum_le : (lam zero - lam' zero) + (lam last - lam' last) ≤
            ∑ k : Fin m, (lam k - lam' k) :=
          Finset.add_le_sum (fun k _ ↦ sub_nonneg.mpr ((hneg_part hρ).1 k))
            (Finset.mem_univ zero) (Finset.mem_univ last) hne
        have htr' : ∑ k : Fin m, (lam k - lam' k) = -ρ := by
          simpa [Finset.sum_sub_distrib] using congrArg Neg.neg htr
        linarith
      exact ⟨h1, h2, h3⟩
    have hdistS : ∃ p : Fin m → ℝ, (∀ i, 0 < p i) ∧ (1 < m → ∀ i, p i < 1) ∧ ∑ i, p i = 1 ∧
        ∀ i, lam' i = lam i + ρ * p i := by
      refine ⟨fun i ↦ (lam' i - lam i) / ρ, fun i ↦ ?_, fun hm1 i ↦ ?_, ?_, fun i ↦ ?_⟩
      · rcases lt_or_gt_of_ne hρ0 with hρ | hρ
        · exact div_pos_of_neg_of_neg (sub_neg.mpr ((hsNeg hρ).1 i)) hρ
        · exact div_pos (sub_pos.mpr ((hsPos hρ).1 i)) hρ
      · obtain ⟨k, hki⟩ : ∃ k : Fin m, k ≠ i :=
          ⟨if i.1 = 0 then ⟨1, hm1⟩ else ⟨0, hm⟩, fun h ↦ by
            split_ifs at h with hi0
            · have := congrArg Fin.val h; simp [hi0] at this
            · have := congrArg Fin.val h; exact hi0 (by simpa using this.symm)⟩
        have hpk : 0 < (lam' k - lam k) / ρ := by
          rcases lt_or_gt_of_ne hρ0 with hρ | hρ
          · exact div_pos_of_neg_of_neg (sub_neg.mpr ((hsNeg hρ).1 k)) hρ
          · exact div_pos (sub_pos.mpr ((hsPos hρ).1 k)) hρ
        have hpnn : ∀ j, 0 ≤ (lam' j - lam j) / ρ := fun j ↦ by
          rcases lt_or_gt_of_ne hρ0 with hρ | hρ
          · exact div_nonneg_of_nonpos (sub_nonpos.mpr ((hneg_part hρ).1 j)) hρ.le
          · exact div_nonneg (sub_nonneg.mpr ((hpos_part hρ).1 j)) hρ.le
        have hsum1 : ∑ j : Fin m, (lam' j - lam j) / ρ = 1 := by
          rw [← Finset.sum_div, htr, div_self hρ0]
        have hle : (lam' i - lam i) / ρ + (lam' k - lam k) / ρ ≤ 1 := by
          rw [← hsum1]
          exact Finset.add_le_sum (fun j _ ↦ hpnn j) (Finset.mem_univ i)
            (Finset.mem_univ k) hki.symm
        linarith
      · rw [← Finset.sum_div, htr, div_self hρ0]
      · rw [mul_div_cancel₀ _ hρ0]; ring
    exact ⟨hdistS, hsPos, hsNeg⟩
  exact ⟨hgen_dist, hpos_part, hneg_part, hstrict_part⟩

end AppendixH_SecularAndUpdates

end Papers.arxiv_2605_29448
