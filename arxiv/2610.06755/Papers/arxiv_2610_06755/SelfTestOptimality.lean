module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kulpe, Giulio Malavolta, Simon
   Schmidt, Michael Walter, "The Grothendieck Game and Self-Testing Continuous Groups",
   arXiv:2610.06755 (v1), https://arxiv.org/abs/2610.06755. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06755.CliffordGroupRep
public import Papers.arxiv_2610_06755.MajoranaTsirelson
public import Papers.arxiv_2610_06755.StateSeminorm
public import Papers.arxiv_2610_06755.VectorRigidity

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Optimality of Dimensional Dependence in Robust Majorana Self-Testing

This module formalizes Remark 5.9 of Kulpe, Malavolta, Schmidt, and Walter, *The Grothendieck
Game and Self-Testing Continuous Groups* (`arXiv:2610.06755v1`), under standard Lean axioms,
establishing that the quadratic $n$-dependence in the state error bound and the linear
$n$-dependence in each observable error bound of Majorana self-testing (`thm:self-testing`) are
optimal among uniform bounds linear in $\varepsilon$.

## Main declarations

* `Papers.arxiv_2610_06755.projCoordToEven`, `Papers.arxiv_2610_06755.projQuantumStrategy`:
  the $(m - 1)$-qubit Majorana quantum realization of the $(2m - 2)$-dimensional projection
  strategy `projVectorStrategyReduced (2 * m)` for $m \ge 2$.
* `Papers.arxiv_2610_06755.projQuantumStrategy_corr`,
  `Papers.arxiv_2610_06755.grothendieckGame_quantumBias_projQuantumStrategy`,
  `Papers.arxiv_2610_06755.isEpsOptimalQuantum_projQuantumStrategy`: exact correlation and
  $(2m - 1)^{-2}$-optimality of `projQuantumStrategy m hm` for $G_{2m}$.
* `Papers.arxiv_2610_06755.projQuantumStrategy_state_error_lower_bound`: universal
  $2 - \sqrt{2}$ state error lower bound for any local isometries $\Phi_A, \Phi_B$ and auxiliary
  state $|\mathrm{aux}\rangle$.
* `Papers.arxiv_2610_06755.reducedStateA_maxEntangledState`,
  `Papers.arxiv_2610_06755.reducedStateB_maxEntangledState`: reduced states of
  `maxEntangledState k` equal $2^{-k} I$.
* `Papers.arxiv_2610_06755.projQuantumStrategy_obsA_error_lower_bound`,
  `Papers.arxiv_2610_06755.projQuantumStrategy_obsB_error_lower_bound`: universal
  $2 / (2m - 1)$ observable error lower bounds for any local isometry $\Phi_A$ or $\Phi_B$.
* `Papers.arxiv_2610_06755.majorana_self_testing_state_optimal`,
  `Papers.arxiv_2610_06755.majorana_self_testing_obsA_optimal`,
  `Papers.arxiv_2610_06755.majorana_self_testing_obsB_optimal`,
  `Papers.arxiv_2610_06755.majorana_self_testing_obs_optimal`: lower bounds
  $(2 - \sqrt{2})(2m - 1)^2 \le f(2m)$ and $2(2m - 1) \le f(2m)$ for uniform $f(n)\varepsilon$
  bounds.

## Source correspondence

* `self-testing.tex` (Remark 5.9, lines 507–545).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Metric Matrix
open scoped InnerProductSpace Kronecker

namespace Papers.arxiv_2610_06755

attribute [local instance] ClassicalStrategy.isProb
/-! ### 1. Quantum Realization of the Projection Strategy -/

private lemma matrix_map_star_one {d : Type*} [DecidableEq d] :
    (1 : Matrix d d ℂ).map star = 1 := by
  ext a b; by_cases h : a = b; · { subst h; simp }; · simp [h]

private lemma matrix_map_star_mul {d : Type*} [Fintype d] (M N : Matrix d d ℂ) :
    M.map star * N.map star = (M * N).map star := by
  ext a b; simp [Matrix.mul_apply]

private lemma matrix_map_star_isHermitian {d : Type*} {M : Matrix d d ℂ} (hM : M.IsHermitian) :
    (M.map star).IsHermitian := by
  ext a b; simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_star]
  exact (congrFun (congrFun hM b) a).symm

private lemma real_coe_smul_matrix_map_star {r c : Type*} (t : ℝ) (M : Matrix r c ℂ) :
    ((t : ℂ) • M).map star = (t : ℂ) • M.map star := by
  ext i j; simp

private lemma matrix_sum_map_star {ι r c : Type*} (s : Finset ι) (f : ι → Matrix r c ℂ) :
    (∑ i ∈ s, f i).map star = ∑ i ∈ s, (f i).map star := by
  ext a b; simp [Matrix.sum_apply]

/-- Reindexing map identifying $\mathbb{R}^{2m - 2}$ with $\mathbb{R}^{2(m - 1)}$ for $m \ge 2$.
-/
noncomputable def projCoordToEven {m : ℕ} (hm : 2 ≤ m)
    (v : EuclideanSpace ℝ (Fin (2 * m - 2))) : EuclideanSpace ℝ (Fin (2 * (m - 1))) :=
  WithLp.toLp 2 fun i : Fin (2 * (m - 1)) ↦ v (Fin.cast (by omega) i)

/-- Definitional expansion of `projCoordToEven`. -/
theorem projCoordToEven_def {m : ℕ} (hm : 2 ≤ m) (v : EuclideanSpace ℝ (Fin (2 * m - 2))) :
    projCoordToEven hm v =
      WithLp.toLp 2 fun i : Fin (2 * (m - 1)) ↦ v (Fin.cast (by omega) i) := by
  rfl

/-- Coordinate evaluation of `projCoordToEven`. -/
@[simp, grind =]
theorem projCoordToEven_apply {m : ℕ} (hm : 2 ≤ m) (v : EuclideanSpace ℝ (Fin (2 * m - 2)))
    (i : Fin (2 * (m - 1))) :
    projCoordToEven hm v i = v (Fin.cast (by omega) i) := by
  rfl

/-- `projCoordToEven` preserves the real inner product. -/
theorem inner_projCoordToEven {m : ℕ} (hm : 2 ≤ m)
    (u v : EuclideanSpace ℝ (Fin (2 * m - 2))) :
    ⟪projCoordToEven hm u, projCoordToEven hm v⟫_ℝ = ⟪u, v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, projCoordToEven_apply]
  exact Equiv.sum_comp (finCongr (by omega : 2 * (m - 1) = 2 * m - 2)) fun j ↦ v j * u j

/-- `projCoordToEven` preserves the Euclidean norm. -/
@[simp, grind =]
theorem norm_projCoordToEven {m : ℕ} (hm : 2 ≤ m) (v : EuclideanSpace ℝ (Fin (2 * m - 2))) :
    ‖projCoordToEven hm v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, inner_projCoordToEven, ← norm_eq_sqrt_real_inner]

/-- `projCoordToEven` is Borel measurable. -/
@[fun_prop]
theorem measurable_projCoordToEven {m : ℕ} (hm : 2 ≤ m) :
    Measurable (projCoordToEven hm) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin (2 * (m - 1)) ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦
      (PiLp.continuous_apply 2 (fun _ : Fin (2 * m - 2) ↦ ℝ)
        (Fin.cast (by omega) i)).measurable)

private lemma measurable_projQuantumA {m : ℕ} (hm : 2 ≤ m) :
    Measurable (fun x : Sphere (2 * m) ↦ majoranaVec (m - 1)
      (projCoordToEven hm ((projVectorStrategyReduced (2 * m) (by omega)).a x :
        EuclideanSpace ℝ (Fin (2 * m - 2))))) := by
  rw [Matrix.measurable_iff]; intro r c
  simp only [majoranaVec_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hcoord : Measurable (fun x : Sphere (2 * m) ↦
      (projCoordToEven hm ((projVectorStrategyReduced (2 * m) (by omega)).a x :
        EuclideanSpace ℝ (Fin (2 * m - 2)))) i) :=
    (PiLp.continuous_apply 2 _ i).measurable.comp
      ((measurable_projCoordToEven hm).comp
        (measurable_subtype_coe.comp (projVectorStrategyReduced (2 * m) (by omega)).measurable_a))
  exact (Complex.continuous_ofReal.measurable.comp hcoord).mul measurable_const

/-- The $(m - 1)$-qubit Majorana quantum realization of the $(2m - 2)$-dimensional projection
strategy `projVectorStrategyReduced (2 * m)` for $m \ge 2$. -/
noncomputable def projQuantumStrategy (m : ℕ) (hm : 2 ≤ m) :
    QuantumStrategy (Sphere (2 * m)) (Sphere (2 * m)) (Fin (m - 1) → Bool) (Fin (m - 1) → Bool)
    where
  ψ := maxEntangledState (m - 1)
  norm_ψ := norm_maxEntangledState (m - 1)
  A x := majoranaVec (m - 1)
    (projCoordToEven hm ((projVectorStrategyReduced (2 * m) (by omega)).a x :
      EuclideanSpace ℝ (Fin (2 * m - 2))))
  B y := (majoranaVec (m - 1)
    (projCoordToEven hm ((projVectorStrategyReduced (2 * m) (by omega)).b y :
      EuclideanSpace ℝ (Fin (2 * m - 2))))).map star
  measurable_A := measurable_projQuantumA hm
  measurable_B := Matrix.measurable_iff.mpr fun _ _ ↦
    continuous_star.measurable.comp ((measurable_projQuantumA hm).eval_matrix)
  isHermitian_A x := majoranaVec_isHermitian (m - 1) _
  sq_A x := by
    rw [majoranaVec_mul_self, norm_projCoordToEven, norm_coe_sphere, one_pow,
      Complex.ofReal_one, one_smul]
  isHermitian_B y := matrix_map_star_isHermitian (majoranaVec_isHermitian (m - 1) _)
  sq_B y := by
    rw [matrix_map_star_mul, majoranaVec_mul_self, norm_projCoordToEven, norm_coe_sphere,
      one_pow, Complex.ofReal_one, one_smul, matrix_map_star_one]

/-- Shared bipartite state of `projQuantumStrategy m hm`. -/
@[simp, grind =]
theorem projQuantumStrategy_ψ (m : ℕ) (hm : 2 ≤ m) :
    (projQuantumStrategy m hm).ψ = maxEntangledState (m - 1) := by
  rfl

/-- Alice's observable in `projQuantumStrategy m hm`. -/
@[simp, grind =]
theorem projQuantumStrategy_A (m : ℕ) (hm : 2 ≤ m) (x : Sphere (2 * m)) :
    (projQuantumStrategy m hm).A x =
      majoranaVec (m - 1)
        (projCoordToEven hm ((projVectorStrategyReduced (2 * m) (by omega)).a x :
          EuclideanSpace ℝ (Fin (2 * m - 2)))) := by
  rfl

/-- Bob's observable in `projQuantumStrategy m hm`. -/
@[simp, grind =]
theorem projQuantumStrategy_B (m : ℕ) (hm : 2 ≤ m) (y : Sphere (2 * m)) :
    (projQuantumStrategy m hm).B y =
      (majoranaVec (m - 1)
        (projCoordToEven hm ((projVectorStrategyReduced (2 * m) (by omega)).b y :
          EuclideanSpace ℝ (Fin (2 * m - 2))))).map star := by
  rfl

/-- `projQuantumStrategy m hm` reproduces the pointwise correlations of
`projVectorStrategyReduced (2 * m)`. -/
@[grind =]
theorem projQuantumStrategy_corr (m : ℕ) (hm : 2 ≤ m) (x y : Sphere (2 * m)) :
    (projQuantumStrategy m hm).corr x y =
      (projVectorStrategyReduced (2 * m) (by omega)).corr x y := by
  rw [QuantumStrategy.corr_apply, projQuantumStrategy_ψ, projQuantumStrategy_A,
    projQuantumStrategy_B, inner_maxEntangledState_majoranaVec, Complex.ofReal_re,
    inner_projCoordToEven, VectorStrategy.corr_apply]

/-- The quantum bias of `projQuantumStrategy m hm` equals the vector bias of
`projVectorStrategyReduced (2 * m)` in $G_{2m}$. -/
theorem grothendieckGame_quantumBias_projQuantumStrategy (m : ℕ) (hm : 2 ≤ m) :
    (grothendieckGame (2 * m) (by omega)).quantumBias (projQuantumStrategy m hm) =
      (grothendieckGame (2 * m) (by omega)).vectorBias
        (projVectorStrategyReduced (2 * m) (by omega)) := by
  rw [grothendieckGame_quantumBias_eq, grothendieckGame_vectorBias_eq]
  simp_rw [projQuantumStrategy_corr, VectorStrategy.corr_apply]

/-- For $m \ge 2$, `projQuantumStrategy m hm` is $(2m - 1)^{-2}$-optimal for $G_{2m}$. -/
theorem isEpsOptimalQuantum_projQuantumStrategy (m : ℕ) (hm : 2 ≤ m) :
    (grothendieckGame (2 * m) (by omega)).IsEpsOptimalQuantum
      (1 / (2 * (m : ℝ) - 1) ^ 2) (projQuantumStrategy m hm) := by
  rw [XORGame.isEpsOptimalQuantum_iff, grothendieckGame_optQuantumBias,
    grothendieckGame_quantumBias_projQuantumStrategy]
  have hvec := isEpsOptimalVector_projVectorStrategyReduced (n := 2 * m) (by omega)
  rw [XORGame.isEpsOptimalVector_iff, grothendieckGame_optVectorBias] at hvec
  simpa using hvec

/-! ### 2. Matrix Cauchy–Schwarz and State Error Lower Bound -/

private lemma toEuclideanLin_ofLp_apply_rect {r s : Type*} [Fintype s] [DecidableEq s]
    (M : Matrix r s ℂ) (v : EuclideanSpace ℂ s) (i : r) :
    (Matrix.toEuclideanLin M v).ofLp i = ∑ j : s, M i j * v.ofLp j := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma inner_toEuclideanLin_right_rect {r s : Type*} [Fintype r] [Fintype s]
    [DecidableEq r] [DecidableEq s]
    (M : Matrix r s ℂ) (u : EuclideanSpace ℂ r) (v : EuclideanSpace ℂ s) :
    ⟪u, Matrix.toEuclideanLin M v⟫_ℂ = ⟪Matrix.toEuclideanLin Mᴴ u, v⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  simp_rw [toEuclideanLin_ofLp_apply_rect, Matrix.conjTranspose_apply, map_sum, map_mul,
    starRingEnd_apply, star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_toEuclideanLin_of_isComplexIsometry {dK dL : Type*}
    [Fintype dK] [Fintype dL] [DecidableEq dK]
    {W : Matrix dL dK ℂ} (hW : IsComplexIsometry W) (v : EuclideanSpace ℂ dK) :
    ‖Matrix.toEuclideanLin W v‖ = ‖v‖ := by
  classical
  have hinner :
      ⟪Matrix.toEuclideanLin W v, Matrix.toEuclideanLin W v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [inner_toEuclideanLin_right_rect W (Matrix.toEuclideanLin W v) v]
    have hmul : Matrix.toEuclideanLin Wᴴ (Matrix.toEuclideanLin W v) =
        Matrix.toEuclideanLin (Wᴴ * W) v := by
      ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have hone : Matrix.toEuclideanLin (1 : Matrix dK dK ℂ) v = v := by ext i; simp
    rw [hmul, hW, hone]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

private lemma trace_conjTranspose_mul_self_re {r s : Type*} [Fintype r] [Fintype s]
    (X : Matrix r s ℂ) :
    (Xᴴ * X).trace.re = ∑ j : s, ∑ i : r, ‖X i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma norm_trace_conjTranspose_mul_sq_le {r s : Type*} [Fintype r] [Fintype s]
    (X Y : Matrix r s ℂ) :
    ‖(Xᴴ * Y).trace‖ ^ 2 ≤ (Xᴴ * X).trace.re * (Yᴴ * Y).trace.re := by
  have htr : (Xᴴ * Y).trace = ∑ p : s × r, star (X p.2 p.1) * Y p.2 p.1 := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hnorm : ‖(Xᴴ * Y).trace‖ ≤ ∑ p : s × r, ‖X p.2 p.1‖ * ‖Y p.2 p.1‖ := by
    rw [htr]
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [norm_mul, norm_star]
  have hsq : ‖(Xᴴ * Y).trace‖ ^ 2 ≤ (∑ p : s × r, ‖X p.2 p.1‖ * ‖Y p.2 p.1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (s × r))
    (fun p ↦ ‖X p.2 p.1‖) (fun p ↦ ‖Y p.2 p.1‖)
  have hX : (Xᴴ * X).trace.re = ∑ p : s × r, ‖X p.2 p.1‖ ^ 2 := by
    rw [trace_conjTranspose_mul_self_re, Fintype.sum_prod_type]
  have hY : (Yᴴ * Y).trace.re = ∑ p : s × r, ‖Y p.2 p.1‖ ^ 2 := by
    rw [trace_conjTranspose_mul_self_re, Fintype.sum_prod_type]
  rw [hX, hY]
  exact hsq.trans hcs

/-- Universal state error lower bound for `projQuantumStrategy`: for any $m \ge 1$, any local
isometries $\Phi_A, \Phi_B$, and any unit auxiliary vector $|\mathrm{aux}\rangle$,
$$\|\mathrm{regroup}((\Phi_A \otimes \Phi_B)|\psi^+_{2^{m-1}}\rangle) -
  |\psi^+_{2^m}\rangle \otimes |\mathrm{aux}\rangle\|_2^2 \ge 2 - \sqrt{2}.$$ -/
theorem projQuantumStrategy_state_error_lower_bound {m : ℕ} (hm : 1 ≤ m)
    {dA_aux dB_aux : Type*} [Fintype dA_aux] [Fintype dB_aux]
    {ΦA : Matrix ((Fin m → Bool) × dA_aux) (Fin (m - 1) → Bool) ℂ} (hΦA : IsComplexIsometry ΦA)
    {ΦB : Matrix ((Fin m → Bool) × dB_aux) (Fin (m - 1) → Bool) ℂ} (hΦB : IsComplexIsometry ΦB)
    {aux : EuclideanSpace ℂ (dA_aux × dB_aux)} (haux : ‖aux‖ = 1) :
    2 - Real.sqrt 2 ≤
      ‖regroupBipartiteVec (Matrix.toEuclideanLin (ΦA ⊗ₖ ΦB) (maxEntangledState (m - 1))) -
        tensorVec (maxEntangledState m) aux‖ ^ 2 := by
  classical
  let φ : EuclideanSpace ℂ (((Fin m → Bool) × (Fin m → Bool)) × (dA_aux × dB_aux)) :=
    regroupBipartiteVec (Matrix.toEuclideanLin (ΦA ⊗ₖ ΦB) (maxEntangledState (m - 1)))
  let ψ : EuclideanSpace ℂ (((Fin m → Bool) × (Fin m → Bool)) × (dA_aux × dB_aux)) :=
    tensorVec (maxEntangledState m) aux
  have hφ_norm : ‖φ‖ = 1 := by
    dsimp [φ]
    rw [regroupBipartiteVec.norm_map,
      norm_toEuclideanLin_of_isComplexIsometry (isComplexIsometry_kronecker hΦA hΦB),
      norm_maxEntangledState]
  have hψ_norm : ‖ψ‖ = 1 := by
    dsimp [ψ]
    rw [norm_tensorVec, norm_maxEntangledState, haux, mul_one]
  have hsub_sq : ‖φ - ψ‖ ^ 2 = 2 - 2 * (⟪φ, ψ⟫_ℂ).re := by
    rw [norm_sub_sq (𝕜 := ℂ) φ ψ, hφ_norm, hψ_norm, RCLike.re_to_complex]; ring
  let c₁ : ℝ := (Real.sqrt (2 ^ (m - 1)))⁻¹
  let c₂ : ℝ := (Real.sqrt (2 ^ m))⁻¹
  let X : Matrix (Fin (m - 1) → Bool) ((Fin m → Bool) × dB_aux) ℂ := (c₁ : ℂ) • ΦBᵀ
  let A_aux : Matrix dA_aux dB_aux ℂ := Matrix.of fun a₁ a₂ ↦ aux.ofLp (a₁, a₂)
  let N₂ : Matrix ((Fin m → Bool) × dA_aux) ((Fin m → Bool) × dB_aux) ℂ :=
    (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) ⊗ₖ A_aux
  let Y : Matrix (Fin (m - 1) → Bool) ((Fin m → Bool) × dB_aux) ℂ := (c₂ : ℂ) • (ΦAᴴ * N₂)
  have hinner_eq : ⟪φ, ψ⟫_ℂ = (Xᴴ * Y).trace := by
    have hφ_coord (x₁ x₂ : Fin m → Bool) (a₁ : dA_aux) (a₂ : dB_aux) :
        φ.ofLp ((x₁, x₂), (a₁, a₂)) =
          (c₁ : ℂ) * ∑ y : Fin (m - 1) → Bool, ΦA (x₁, a₁) y * ΦB (x₂, a₂) y := by
      dsimp [φ]
      rw [regroupBipartiteVec_ofLp, toEuclideanLin_ofLp_apply_rect, Fintype.sum_prod_type]
      simp_rw [Matrix.kroneckerMap_apply]
      have hrow (y₁ : Fin (m - 1) → Bool) :
          (∑ y₂ : Fin (m - 1) → Bool,
            ΦA (x₁, a₁) y₁ * ΦB (x₂, a₂) y₂ * (maxEntangledState (m - 1)).ofLp (y₁, y₂)) =
            (c₁ : ℂ) * (ΦA (x₁, a₁) y₁ * ΦB (x₂, a₂) y₁) := by
        rw [Finset.sum_eq_single y₁]
        · simp [maxEntangledState_ofLp, c₁]; ring
        · intro y₂ _ hy₂; simp [maxEntangledState_ofLp, Ne.symm hy₂]
        · intro hy₁; exact (hy₁ (Finset.mem_univ y₁)).elim
      simp_rw [hrow, ← Finset.mul_sum]
    have hLHS : ⟪φ, ψ⟫_ℂ =
        ∑ x : Fin m → Bool, ∑ a₁ : dA_aux, ∑ a₂ : dB_aux, ∑ y : Fin (m - 1) → Bool,
          (c₁ : ℂ) * (c₂ : ℂ) * star (ΦA (x, a₁) y) * star (ΦB (x, a₂) y) *
            aux.ofLp (a₁, a₂) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.sum_eq_single x₁]
      · simp only [hφ_coord, ψ, tensorVec_ofLp, maxEntangledState_ofLp, ↓reduceIte]
        simp only [map_mul, map_sum, Complex.conj_ofReal]
        simp only [starRingEnd_apply]
        refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [c₂, Complex.ofReal_inv]
        ring
      · intro x₂ _ hx₂
        simp [ψ, tensorVec_ofLp, maxEntangledState_ofLp, Ne.symm hx₂]
      · intro hx₁; exact (hx₁ (Finset.mem_univ x₁)).elim
    have hRHS : (Xᴴ * Y).trace =
        ∑ x : Fin m → Bool, ∑ a₁ : dA_aux, ∑ a₂ : dB_aux, ∑ y : Fin (m - 1) → Bool,
          (c₁ : ℂ) * (c₂ : ℂ) * star (ΦA (x, a₁) y) * star (ΦB (x, a₂) y) *
            aux.ofLp (a₁, a₂) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, smul_eq_mul, X, Y, Matrix.transpose_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hxsum (a₂ : dB_aux) (y : Fin (m - 1) → Bool) :
          (∑ x' : Fin m → Bool, ∑ a₁ : dA_aux,
            star (ΦA (x', a₁) y) * (N₂ (x', a₁) (x, a₂))) =
            ∑ a₁ : dA_aux, star (ΦA (x, a₁) y) * aux.ofLp (a₁, a₂) := by
        rw [Finset.sum_eq_single x]
        · simp [N₂, Matrix.kroneckerMap_apply, A_aux]
        · intro x' _ hx'
          simp [N₂, Matrix.kroneckerMap_apply, hx']
        · intro hx'; exact (hx' (Finset.mem_univ x)).elim
      have hcol (a₂ : dB_aux) :
          (∑ y : Fin (m - 1) → Bool,
            star ((c₁ : ℂ) * ΦB (x, a₂) y) *
              ((c₂ : ℂ) * ∑ x' : Fin m → Bool, ∑ a₁ : dA_aux,
                star (ΦA (x', a₁) y) * N₂ (x', a₁) (x, a₂))) =
            ∑ a₁ : dA_aux, ∑ y : Fin (m - 1) → Bool,
              (c₁ : ℂ) * (c₂ : ℂ) * star (ΦA (x, a₁) y) * star (ΦB (x, a₂) y) *
                aux.ofLp (a₁, a₂) := by
        simp_rw [hxsum a₂, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hc1s : star (c₁ : ℂ) = (c₁ : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [star_mul, hc1s]
        change _ = (c₁ : ℂ) * (c₂ : ℂ) * star (ΦA (x, a₁) y) * star (ΦB (x, a₂) y) *
          aux.ofLp (a₁, a₂)
        ring
      simp_rw [hcol]
      exact Finset.sum_comm
    exact hLHS.trans hRHS.symm
  have hc₁_sq : c₁ ^ 2 = ((2 : ℝ) ^ (m - 1))⁻¹ := by
    dsimp [c₁]; rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hc₂_sq : c₂ ^ 2 = ((2 : ℝ) ^ m)⁻¹ := by
    dsimp [c₂]; rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hXX : (Xᴴ * X).trace.re = 1 := by
    rw [trace_conjTranspose_mul_self_re, Fintype.sum_prod_type]
    have hterm (x : Fin m → Bool) (a₂ : dB_aux) (y : Fin (m - 1) → Bool) :
        ‖X y (x, a₂)‖ ^ 2 = c₁ ^ 2 * ‖ΦB (x, a₂) y‖ ^ 2 := by
      simp [X, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hterm, ← Finset.mul_sum]
    have htrB : (∑ x : Fin m → Bool, ∑ a₂ : dB_aux, ∑ y : Fin (m - 1) → Bool,
        ‖ΦB (x, a₂) y‖ ^ 2) = (2 : ℝ) ^ (m - 1) := by
      rw [← Fintype.sum_prod_type
        (f := fun q : (Fin m → Bool) × dB_aux ↦ ∑ y : Fin (m - 1) → Bool, ‖ΦB q y‖ ^ 2),
        Finset.sum_comm, ← trace_conjTranspose_mul_self_re ΦB, hΦB, Matrix.trace_one,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Complex.natCast_re,
        Nat.cast_pow, Nat.cast_ofNat]
    rw [htrB, hc₁_sq, inv_mul_cancel₀ (by positivity)]
  have hYY : (Yᴴ * Y).trace.re ≤ 1 / 2 := by
    rw [trace_conjTranspose_mul_self_re, Fintype.sum_prod_type]
    have hY_entry (y : Fin (m - 1) → Bool) (x : Fin m → Bool) (a₂ : dB_aux) :
        Y y (x, a₂) = (c₂ : ℂ) * ∑ a₁ : dA_aux, star (ΦA (x, a₁) y) * aux.ofLp (a₁, a₂) := by
      simp only [Y, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type]
      congr 1
      rw [Finset.sum_eq_single x]
      · simp [N₂, Matrix.kroneckerMap_apply, A_aux]
      · intro x' _ hx'; simp [N₂, Matrix.kroneckerMap_apply, hx']
      · intro hx'; exact (hx' (Finset.mem_univ x)).elim
    have hcol_bound (y : Fin (m - 1) → Bool) (x : Fin m → Bool) (a₂ : dB_aux) :
        ‖Y y (x, a₂)‖ ^ 2 ≤ c₂ ^ 2 *
          ((∑ a₁ : dA_aux, ‖ΦA (x, a₁) y‖ ^ 2) * (∑ a₁ : dA_aux, ‖aux.ofLp (a₁, a₂)‖ ^ 2)) := by
      rw [hY_entry, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c₂)
      have hnorm_sum : ‖∑ a₁ : dA_aux, star (ΦA (x, a₁) y) * aux.ofLp (a₁, a₂)‖ ≤
          ∑ a₁ : dA_aux, ‖ΦA (x, a₁) y‖ * ‖aux.ofLp (a₁, a₂)‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun a₁ _ ↦ by rw [norm_mul, norm_star]
      have hsq : ‖∑ a₁ : dA_aux, star (ΦA (x, a₁) y) * aux.ofLp (a₁, a₂)‖ ^ 2 ≤
          (∑ a₁ : dA_aux, ‖ΦA (x, a₁) y‖ * ‖aux.ofLp (a₁, a₂)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
      exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun a₁ ↦ ‖ΦA (x, a₁) y‖) (fun a₁ ↦ ‖aux.ofLp (a₁, a₂)‖))
    have hsum_a₂ (y : Fin (m - 1) → Bool) (x : Fin m → Bool) :
        (∑ a₂ : dB_aux, ‖Y y (x, a₂)‖ ^ 2) ≤ c₂ ^ 2 * ∑ a₁ : dA_aux, ‖ΦA (x, a₁) y‖ ^ 2 := by
      calc (∑ a₂ : dB_aux, ‖Y y (x, a₂)‖ ^ 2)
          ≤ ∑ a₂ : dB_aux, c₂ ^ 2 * ((∑ a₁ : dA_aux, ‖ΦA (x, a₁) y‖ ^ 2) *
              (∑ a₁ : dA_aux, ‖aux.ofLp (a₁, a₂)‖ ^ 2)) :=
            Finset.sum_le_sum fun a₂ _ ↦ hcol_bound y x a₂
        _ = c₂ ^ 2 * ((∑ a₁ : dA_aux, ‖ΦA (x, a₁) y‖ ^ 2) *
              ∑ a₂ : dB_aux, ∑ a₁ : dA_aux, ‖aux.ofLp (a₁, a₂)‖ ^ 2) := by
            simp_rw [← Finset.mul_sum]
        _ = c₂ ^ 2 * ∑ a₁ : dA_aux, ‖ΦA (x, a₁) y‖ ^ 2 := by
            have haux_sum :
                (∑ a₂ : dB_aux, ∑ a₁ : dA_aux, ‖aux.ofLp (a₁, a₂)‖ ^ 2) = 1 := by
              rw [Finset.sum_comm,
                ← Fintype.sum_prod_type (f := fun p : dA_aux × dB_aux ↦ ‖aux.ofLp p‖ ^ 2),
                ← EuclideanSpace.norm_sq_eq, haux, one_pow]
            rw [haux_sum, mul_one]
    have hΦA_sum : (∑ x : Fin m → Bool, ∑ y : Fin (m - 1) → Bool, ∑ a₁ : dA_aux,
        ‖ΦA (x, a₁) y‖ ^ 2) = (2 : ℝ) ^ (m - 1) := by
      trans (∑ x : Fin m → Bool, ∑ a₁ : dA_aux, ∑ y : Fin (m - 1) → Bool, ‖ΦA (x, a₁) y‖ ^ 2)
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · rw [← Fintype.sum_prod_type
          (f := fun p : (Fin m → Bool) × dA_aux ↦ ∑ y : Fin (m - 1) → Bool, ‖ΦA p y‖ ^ 2),
          Finset.sum_comm, ← trace_conjTranspose_mul_self_re ΦA, hΦA, Matrix.trace_one,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Complex.natCast_re,
          Nat.cast_pow, Nat.cast_ofNat]
    calc (∑ x : Fin m → Bool, ∑ a₂ : dB_aux, ∑ y : Fin (m - 1) → Bool, ‖Y y (x, a₂)‖ ^ 2)
        = ∑ x : Fin m → Bool, ∑ y : Fin (m - 1) → Bool, ∑ a₂ : dB_aux, ‖Y y (x, a₂)‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ ≤ ∑ x : Fin m → Bool, ∑ y : Fin (m - 1) → Bool,
            c₂ ^ 2 * ∑ a₁ : dA_aux, ‖ΦA (x, a₁) y‖ ^ 2 :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hsum_a₂ y x
      _ = c₂ ^ 2 * (2 : ℝ) ^ (m - 1) := by
          simp_rw [← Finset.mul_sum]; rw [hΦA_sum]
      _ = 1 / 2 := by
          rw [hc₂_sq]
          have hm1 : m = (m - 1) + 1 := by omega
          nth_rw 1 [hm1]
          rw [pow_succ]
          have hpow : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
          field_simp [hpow]
  have hcs : ((⟪φ, ψ⟫_ℂ).re) ^ 2 ≤ 1 / 2 := by
    have hre_le : ((⟪φ, ψ⟫_ℂ).re) ^ 2 ≤ ‖⟪φ, ψ⟫_ℂ‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm ⟪φ, ψ⟫_ℂ) 2
      rwa [sq_abs] at h1
    have hnorm_le : ‖⟪φ, ψ⟫_ℂ‖ ^ 2 ≤ 1 / 2 := by
      rw [hinner_eq]
      calc ‖(Xᴴ * Y).trace‖ ^ 2
          ≤ (Xᴴ * X).trace.re * (Yᴴ * Y).trace.re := norm_trace_conjTranspose_mul_sq_le X Y
        _ ≤ 1 * (1 / 2) := by rw [hXX]; exact mul_le_mul_of_nonneg_left hYY zero_le_one
        _ = 1 / 2 := one_mul _
    exact hre_le.trans hnorm_le
  have h2re : 2 * (⟪φ, ψ⟫_ℂ).re ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  rw [show ‖φ - ψ‖ ^ 2 = 2 - 2 * (⟪φ, ψ⟫_ℂ).re from hsub_sq]
  linarith

/-! ### 3. Reduced States of `maxEntangledState` and Observable Error Lower Bounds -/

/-- The reduced state $\rho_A = \mathrm{Tr}_B |\psi^+_{2^k}\rangle\langle\psi^+_{2^k}|$ equals
the maximally mixed state $2^{-k} I$. -/
theorem reducedStateA_maxEntangledState (k : ℕ) :
    reducedStateA (maxEntangledState k) =
      ((2 ^ k : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) := by
  ext i j
  rw [reducedStateA_def, Matrix.partialTraceRight_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  simp only [pureStateMatrix_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      simp only [maxEntangledState_ofLp, ↓reduceIte, Complex.star_def, mul_one, map_inv₀,
        Complex.conj_ofReal]
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    · simp [maxEntangledState_ofLp, hij, Ne.symm hij]
  · intro z _ hzi
    simp [maxEntangledState_ofLp, hzi.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- The reduced state $\rho_B = \mathrm{Tr}_A |\psi^+_{2^k}\rangle\langle\psi^+_{2^k}|$ equals
the maximally mixed state $2^{-k} I$. -/
theorem reducedStateB_maxEntangledState (k : ℕ) :
    reducedStateB (maxEntangledState k) =
      ((2 ^ k : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) := by
  ext i j
  rw [reducedStateB_def, Matrix.partialTraceLeft_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  simp only [pureStateMatrix_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      simp only [maxEntangledState_ofLp, ↓reduceIte, Complex.star_def, mul_one, map_inv₀,
        Complex.conj_ofReal]
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    · simp [maxEntangledState_ofLp, hij]
  · intro z _ hzi
    simp [maxEntangledState_ofLp, hzi]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma integrable_projReduced_coord_mul {m : ℕ}
    (v : Sphere (2 * m) → Sphere (2 * m - 2)) (hv : Measurable v)
    (j : Fin (2 * m - 2)) (k : Fin (2 * m)) :
    Integrable (fun x : Sphere (2 * m) ↦
      (v x : EuclideanSpace ℝ (Fin (2 * m - 2))) j *
        (x : EuclideanSpace ℝ (Fin (2 * m))) k) (sigmaMeasure (2 * m)) := by
  refine Integrable.of_bound
    (((PiLp.continuous_apply 2 (fun _ : Fin (2 * m - 2) ↦ ℝ) j).measurable.comp
        (measurable_subtype_coe.comp hv)).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin (2 * m) ↦ ℝ) k).measurable.comp
        measurable_subtype_coe)).aestronglyMeasurable
    1 (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hv_le : |(v x : EuclideanSpace ℝ (Fin (2 * m - 2))) j| ≤ 1 := by
    calc |(v x : EuclideanSpace ℝ (Fin (2 * m - 2))) j|
        = ‖(v x : EuclideanSpace ℝ (Fin (2 * m - 2))) j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(v x : EuclideanSpace ℝ (Fin (2 * m - 2)))‖ := PiLp.norm_apply_le _ _
      _ = 1 := norm_coe_sphere (v x)
  have hx_le : |(x : EuclideanSpace ℝ (Fin (2 * m))) k| ≤ 1 := by
    calc |(x : EuclideanSpace ℝ (Fin (2 * m))) k|
        = ‖(x : EuclideanSpace ℝ (Fin (2 * m))) k‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(x : EuclideanSpace ℝ (Fin (2 * m)))‖ := PiLp.norm_apply_le _ _
      _ = 1 := norm_coe_sphere x
  simpa using mul_le_mul hv_le hx_le (abs_nonneg _) zero_le_one

private lemma kronecker_sum_left {r₁ r₂ c₁ c₂ ι : Type*} (s : Finset ι)
    (f : ι → Matrix r₁ c₁ ℂ) (B : Matrix r₂ c₂ ℂ) :
    (∑ i ∈ s, f i) ⊗ₖ B = ∑ i ∈ s, (f i ⊗ₖ B) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

private lemma kronecker_smul_left {r₁ r₂ c₁ c₂ : Type*}
    (c : ℂ) (A : Matrix r₁ c₁ ℂ) (B : Matrix r₂ c₂ ℂ) :
    (c • A) ⊗ₖ B = c • (A ⊗ₖ B) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp [Matrix.kroneckerMap_apply, mul_assoc]

private lemma projQuantumStrategy_obs_error_lower_bound_aux {m : ℕ} (hm : 2 ≤ m)
    {dAux : Type*} [Fintype dAux] [DecidableEq dAux]
    {Φ : Matrix ((Fin m → Bool) × dAux) (Fin (m - 1) → Bool) ℂ} (hΦ : IsComplexIsometry Φ)
    (U_tilde : Fin (2 * m - 2) → Matrix (Fin (m - 1) → Bool) (Fin (m - 1) → Bool) ℂ)
    (U : Fin (2 * m) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (S_op : Sphere (2 * m) → Matrix (Fin (m - 1) → Bool) (Fin (m - 1) → Bool) ℂ)
    (T_op : Sphere (2 * m) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (hUt_iso : ∀ j, IsComplexIsometry (U_tilde j))
    (hU_iso : ∀ k, IsComplexIsometry (U k))
    (hS_herm : ∀ x, (S_op x).IsHermitian)
    (hS_sq : ∀ x, S_op x * S_op x = 1)
    (hT_herm : ∀ x, (T_op x).IsHermitian)
    (hT_sq : ∀ x, T_op x * T_op x = 1)
    (hS_eq : ∀ x, S_op x = ∑ j : Fin (2 * m - 2),
      (((projVectorStrategyReduced (2 * m) (by omega)).a x :
        EuclideanSpace ℝ (Fin (2 * m - 2))) j : ℂ) • U_tilde j)
    (hT_eq : ∀ x, T_op x = ∑ k : Fin (2 * m),
      ((x : EuclideanSpace ℝ (Fin (2 * m))) k : ℂ) • U k) :
    2 / (2 * (m : ℝ) - 1) ≤
      ∫ x : Sphere (2 * m),
        stateSeminormSq (((2 ^ (m - 1) : ℝ)⁻¹ : ℂ) • 1)
          (Φ * S_op x - (T_op x ⊗ₖ (1 : Matrix dAux dAux ℂ)) * Φ)
        ∂sigmaMeasure (2 * m) := by
  have : IsProbabilityMeasure (sigmaMeasure (2 * m)) :=
    isProbabilityMeasure_sigmaMeasure (by omega)
  let aRed := (projVectorStrategyReduced (2 * m) (by omega)).a
  have haRed_meas : Measurable aRed := (projVectorStrategyReduced (2 * m) (by omega)).measurable_a
  let C : Fin (2 * m - 2) → Fin (2 * m) → ℝ := fun j k ↦
    ((U_tilde j)ᴴ * Φᴴ * (U k ⊗ₖ (1 : Matrix dAux dAux ℂ)) * Φ).trace.re
  have hpt (x : Sphere (2 * m)) :
      stateSeminormSq (((2 ^ (m - 1) : ℝ)⁻¹ : ℂ) • 1)
          (Φ * S_op x - (T_op x ⊗ₖ (1 : Matrix dAux dAux ℂ)) * Φ) =
        2 - 2 * (2 ^ (m - 1) : ℝ)⁻¹ *
          ∑ j : Fin (2 * m - 2), ∑ k : Fin (2 * m),
            ((aRed x : EuclideanSpace ℝ (Fin (2 * m - 2))) j *
              (x : EuclideanSpace ℝ (Fin (2 * m))) k) * C j k := by
    let A := Φ * S_op x
    let B := (T_op x ⊗ₖ (1 : Matrix dAux dAux ℂ)) * Φ
    have hAA : Aᴴ * A = 1 := by
      rw [show A = Φ * S_op x from rfl, conjTranspose_mul, (hS_herm x).eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc Φᴴ Φ (S_op x), hΦ, Matrix.one_mul, hS_sq x]
    have hBB : Bᴴ * B = 1 := by
      have hG : (T_op x ⊗ₖ (1 : Matrix dAux dAux ℂ))ᴴ *
          (T_op x ⊗ₖ (1 : Matrix dAux dAux ℂ)) = 1 := by
        rw [Matrix.conjTranspose_kronecker, (hT_herm x).eq, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, hT_sq x, Matrix.mul_one, Matrix.one_kronecker_one]
      rw [show B = (T_op x ⊗ₖ (1 : Matrix dAux dAux ℂ)) * Φ from rfl, conjTranspose_mul,
        Matrix.mul_assoc, ← Matrix.mul_assoc _ (T_op x ⊗ₖ 1) Φ, hG, Matrix.one_mul, hΦ]
    have hBA : (Bᴴ * A).trace.re = (Aᴴ * B).trace.re := by
      have hmat : Bᴴ * A = (Aᴴ * B)ᴴ := by
        rw [conjTranspose_mul Aᴴ B, conjTranspose_conjTranspose]
      rw [hmat, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
    have hdiff : ((A - B)ᴴ * (A - B)).trace.re = 2 * (2 ^ (m - 1) : ℝ) - 2 * (Aᴴ * B).trace.re := by
      have hmat : (A - B)ᴴ * (A - B) = Aᴴ * A - Aᴴ * B - Bᴴ * A + Bᴴ * B := by
        simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
      rw [hmat, hAA, hBB, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re]
      push_cast
      rw [hBA]
      ring
    have hAB : (Aᴴ * B).trace.re = ∑ j : Fin (2 * m - 2), ∑ k : Fin (2 * m),
        ((aRed x : EuclideanSpace ℝ (Fin (2 * m - 2))) j *
          (x : EuclideanSpace ℝ (Fin (2 * m))) k) * C j k := by
      have hS_conj : (S_op x)ᴴ = ∑ j : Fin (2 * m - 2),
          (((aRed x : EuclideanSpace ℝ (Fin (2 * m - 2))) j : ℝ) : ℂ) • (U_tilde j)ᴴ := by
        rw [hS_eq x, conjTranspose_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
      have hT_kron : T_op x ⊗ₖ (1 : Matrix dAux dAux ℂ) =
          ∑ k : Fin (2 * m), (((x : EuclideanSpace ℝ (Fin (2 * m))) k : ℝ) : ℂ) •
            (U k ⊗ₖ (1 : Matrix dAux dAux ℂ)) := by
        rw [hT_eq x, kronecker_sum_left]
        refine Finset.sum_congr rfl fun k _ ↦ kronecker_smul_left _ _ _
      have hmat : Aᴴ * B = ∑ j : Fin (2 * m - 2), ∑ k : Fin (2 * m),
          ((((aRed x : EuclideanSpace ℝ (Fin (2 * m - 2))) j *
            (x : EuclideanSpace ℝ (Fin (2 * m))) k : ℝ) : ℂ)) •
            ((U_tilde j)ᴴ * Φᴴ * (U k ⊗ₖ (1 : Matrix dAux dAux ℂ)) * Φ) := by
        dsimp [A, B]
        rw [conjTranspose_mul, hS_conj, hT_kron, Matrix.sum_mul, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.sum_mul, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        ext a b
        simp [mul_comm]
      rw [hmat, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.trace_smul, smul_eq_mul, ← Complex.real_smul, Complex.smul_re, smul_eq_mul]
    rw [stateSeminormSq_def, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_one,
      ← Complex.ofReal_inv, smul_eq_mul, ← Complex.real_smul, Complex.smul_re, smul_eq_mul,
      hdiff, hAB]
    have hpow : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    field_simp [hpow]
  simp_rw [hpt]
  have hint_jk (j : Fin (2 * m - 2)) (k : Fin (2 * m)) :
      Integrable (fun x : Sphere (2 * m) ↦
        ((aRed x : EuclideanSpace ℝ (Fin (2 * m - 2))) j *
          (x : EuclideanSpace ℝ (Fin (2 * m))) k) * C j k) (sigmaMeasure (2 * m)) :=
    (integrable_projReduced_coord_mul aRed haRed_meas j k).mul_const (C j k)
  have hint_sum : Integrable (fun x : Sphere (2 * m) ↦
      ∑ j : Fin (2 * m - 2), ∑ k : Fin (2 * m),
        ((aRed x : EuclideanSpace ℝ (Fin (2 * m - 2))) j *
          (x : EuclideanSpace ℝ (Fin (2 * m))) k) * C j k) (sigmaMeasure (2 * m)) :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_jk j k
  rw [integral_sub (integrable_const 2) (hint_sum.const_mul (2 * (2 ^ (m - 1) : ℝ)⁻¹)),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_jk j k]
  have hsum_eval : (∑ j : Fin (2 * m - 2), ∫ x : Sphere (2 * m),
      ∑ k : Fin (2 * m),
        ((aRed x : EuclideanSpace ℝ (Fin (2 * m - 2))) j *
          (x : EuclideanSpace ℝ (Fin (2 * m))) k) * C j k ∂sigmaMeasure (2 * m)) =
      (1 / (2 * (m : ℝ) - 1)) * ∑ j : Fin (2 * m - 2), C j ⟨j.val, by omega⟩ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hint_jk j k]
    have hk (k : Fin (2 * m)) : (∫ x : Sphere (2 * m),
        ((aRed x : EuclideanSpace ℝ (Fin (2 * m - 2))) j *
          (x : EuclideanSpace ℝ (Fin (2 * m))) k) * C j k ∂sigmaMeasure (2 * m)) =
        (if j.val = k.val then 1 / (2 * (m : ℝ) - 1) else 0) * C j k := by
      rw [integral_mul_const]
      have hm_int := integral_projReduced_mul_coord (n := 2 * m) (by omega) j k
      simpa [aRed] using congrArg (· * C j k) hm_int
    simp_rw [hk]
    rw [Finset.sum_eq_single (⟨j.val, by omega⟩ : Fin (2 * m))]
    · simp
    · intro k _ hne
      have hval : j.val ≠ k.val := fun heq ↦ hne (Fin.ext heq.symm)
      simp [hval]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hsum_eval]
  have hC_le (j : Fin (2 * m - 2)) : C j ⟨j.val, by omega⟩ ≤ (2 : ℝ) ^ (m - 1) := by
    let Xj : Matrix ((Fin m → Bool) × dAux) (Fin (m - 1) → Bool) ℂ := Φ * U_tilde j
    let Yj : Matrix ((Fin m → Bool) × dAux) (Fin (m - 1) → Bool) ℂ :=
      (U ⟨j.val, by omega⟩ ⊗ₖ (1 : Matrix dAux dAux ℂ)) * Φ
    have hXY : Xjᴴ * Yj = (U_tilde j)ᴴ * Φᴴ *
        (U ⟨j.val, by omega⟩ ⊗ₖ (1 : Matrix dAux dAux ℂ)) * Φ := by
      dsimp [Xj, Yj]; simp [conjTranspose_mul, Matrix.mul_assoc]
    have hXXj : (Xjᴴ * Xj).trace.re = (2 : ℝ) ^ (m - 1) := by
      have hiso : Xjᴴ * Xj = 1 := by
        dsimp [Xj]
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Φᴴ Φ (U_tilde j), hΦ,
          Matrix.one_mul, hUt_iso j]
      rw [hiso, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Complex.natCast_re, Nat.cast_pow, Nat.cast_ofNat]
    have hYYj : (Yjᴴ * Yj).trace.re = (2 : ℝ) ^ (m - 1) := by
      have hiso : Yjᴴ * Yj = 1 := by
        have hk : (U ⟨j.val, by omega⟩ ⊗ₖ (1 : Matrix dAux dAux ℂ))ᴴ *
            (U ⟨j.val, by omega⟩ ⊗ₖ (1 : Matrix dAux dAux ℂ)) = 1 := by
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
            ← Matrix.mul_kronecker_mul, hU_iso ⟨j.val, by omega⟩, Matrix.mul_one,
            Matrix.one_kronecker_one]
        dsimp [Yj]
        rw [conjTranspose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc _ (U ⟨j.val, by omega⟩ ⊗ₖ 1) Φ, hk, Matrix.one_mul, hΦ]
      rw [hiso, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Complex.natCast_re, Nat.cast_pow, Nat.cast_ofNat]
    have hcs := norm_trace_conjTranspose_mul_sq_le Xj Yj
    rw [hXY, hXXj, hYYj, ← sq] at hcs
    have hnorm_le : ‖((U_tilde j)ᴴ * Φᴴ * (U ⟨j.val, by omega⟩ ⊗ₖ (1 : Matrix dAux dAux ℂ)) *
        Φ).trace‖ ≤ (2 : ℝ) ^ (m - 1) :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hcs
    exact (Complex.re_le_norm _).trans hnorm_le
  have hsum_le : (∑ j : Fin (2 * m - 2), C j ⟨j.val, by omega⟩) ≤
      (2 * (m : ℝ) - 2) * (2 : ℝ) ^ (m - 1) := by
    calc (∑ j : Fin (2 * m - 2), C j ⟨j.val, by omega⟩)
        ≤ ∑ _ : Fin (2 * m - 2), (2 : ℝ) ^ (m - 1) := Finset.sum_le_sum fun j _ ↦ hC_le j
      _ = (2 * (m : ℝ) - 2) * (2 : ℝ) ^ (m - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_sub (by omega : 2 ≤ 2 * m)]
          push_cast; rfl
  have hm1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hcoef_nn : 0 ≤ 2 * (2 ^ (m - 1) : ℝ)⁻¹ * (1 / (2 * (m : ℝ) - 1)) := by positivity
  have hbound := mul_le_mul_of_nonneg_left hsum_le hcoef_nn
  have hpow : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
  have heq : 2 - 2 * (2 ^ (m - 1) : ℝ)⁻¹ * (1 / (2 * (m : ℝ) - 1)) *
      ((2 * (m : ℝ) - 2) * (2 : ℝ) ^ (m - 1)) = 2 / (2 * (m : ℝ) - 1) := by
    field_simp [hpow, hm1_pos.ne']; ring
  linarith

/-- Universal Alice observable error lower bound for `projQuantumStrategy`: for $m \ge 2$ and any
local isometry $\Phi_A$,
$$\mathbb{E}_{x \sim \sigma_{2m}} \|\Phi_A A(x) - (\gamma(x) \otimes I)\Phi_A\|_{\rho_A}^2
  \ge \frac{2}{2m - 1}.$$ -/
theorem projQuantumStrategy_obsA_error_lower_bound {m : ℕ} (hm : 2 ≤ m)
    {dA_aux : Type*} [Fintype dA_aux] [DecidableEq dA_aux]
    {ΦA : Matrix ((Fin m → Bool) × dA_aux) (Fin (m - 1) → Bool) ℂ} (hΦA : IsComplexIsometry ΦA) :
    2 / (2 * (m : ℝ) - 1) ≤
      ∫ x : Sphere (2 * m),
        stateSeminormSq (reducedStateA (projQuantumStrategy m hm).ψ)
          (ΦA * (projQuantumStrategy m hm).A x -
            (majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m))) ⊗ₖ
              (1 : Matrix dA_aux dA_aux ℂ)) * ΦA)
        ∂sigmaMeasure (2 * m) := by
  rw [projQuantumStrategy_ψ, reducedStateA_maxEntangledState]
  refine projQuantumStrategy_obs_error_lower_bound_aux hm hΦA
    (fun j ↦ majoranaMat (m - 1) (Fin.cast (by omega) j))
    (fun k ↦ majoranaMat m k)
    (fun x ↦ (projQuantumStrategy m hm).A x)
    (fun x ↦ majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m))))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j
    rw [isComplexIsometry_iff, (majoranaMat_isHermitian (m - 1) _).eq, majoranaMat_mul_self]
  · intro k
    rw [isComplexIsometry_iff, (majoranaMat_isHermitian m k).eq, majoranaMat_mul_self]
  · exact (projQuantumStrategy m hm).isHermitian_A
  · exact (projQuantumStrategy m hm).sq_A
  · intro x; exact majoranaVec_isHermitian m _
  · intro x; exact majoranaVec_mul_self_of_mem_sphere m x
  · intro x
    rw [projQuantumStrategy_A, majoranaVec_def]
    simp_rw [projCoordToEven_apply]
    exact (Equiv.sum_comp (finCongr (by omega : 2 * m - 2 = 2 * (m - 1))) fun i ↦
      (((projVectorStrategyReduced (2 * m) (by omega)).a x :
        EuclideanSpace ℝ (Fin (2 * m - 2))) (Fin.cast (by omega) i) : ℂ) •
          majoranaMat (m - 1) i).symm
  · intro x; rfl

/-- Universal Bob observable error lower bound for `projQuantumStrategy`: for $m \ge 2$ and any
local isometry $\Phi_B$,
$$\mathbb{E}_{y \sim \sigma_{2m}}
  \|\Phi_B B(y) - (\overline{\gamma(y)} \otimes I)\Phi_B\|_{\rho_B}^2
  \ge \frac{2}{2m - 1}.$$ -/
theorem projQuantumStrategy_obsB_error_lower_bound {m : ℕ} (hm : 2 ≤ m)
    {dB_aux : Type*} [Fintype dB_aux] [DecidableEq dB_aux]
    {ΦB : Matrix ((Fin m → Bool) × dB_aux) (Fin (m - 1) → Bool) ℂ} (hΦB : IsComplexIsometry ΦB) :
    2 / (2 * (m : ℝ) - 1) ≤
      ∫ y : Sphere (2 * m),
        stateSeminormSq (reducedStateB (projQuantumStrategy m hm).ψ)
          (ΦB * (projQuantumStrategy m hm).B y -
            ((majoranaVec m (y : EuclideanSpace ℝ (Fin (2 * m)))).map star ⊗ₖ
              (1 : Matrix dB_aux dB_aux ℂ)) * ΦB)
        ∂sigmaMeasure (2 * m) := by
  rw [projQuantumStrategy_ψ, reducedStateB_maxEntangledState]
  refine projQuantumStrategy_obs_error_lower_bound_aux hm hΦB
    (fun j ↦ (majoranaMat (m - 1) (Fin.cast (by omega) j)).map star)
    (fun k ↦ (majoranaMat m k).map star)
    (fun y ↦ (projQuantumStrategy m hm).B y)
    (fun y ↦ (majoranaVec m (y : EuclideanSpace ℝ (Fin (2 * m)))).map star)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j
    rw [isComplexIsometry_iff, (matrix_map_star_isHermitian (majoranaMat_isHermitian (m - 1) _)).eq,
      matrix_map_star_mul, majoranaMat_mul_self, matrix_map_star_one]
  · intro k
    rw [isComplexIsometry_iff, (matrix_map_star_isHermitian (majoranaMat_isHermitian m k)).eq,
      matrix_map_star_mul, majoranaMat_mul_self, matrix_map_star_one]
  · exact (projQuantumStrategy m hm).isHermitian_B
  · exact (projQuantumStrategy m hm).sq_B
  · intro y; exact matrix_map_star_isHermitian (majoranaVec_isHermitian m _)
  · intro y; rw [matrix_map_star_mul, majoranaVec_mul_self_of_mem_sphere, matrix_map_star_one]
  · intro y
    rw [projQuantumStrategy_B, majoranaVec_def, matrix_sum_map_star]
    simp_rw [real_coe_smul_matrix_map_star, projCoordToEven_apply,
      projVectorStrategyReduced_b_eq_a]
    exact (Equiv.sum_comp (finCongr (by omega : 2 * m - 2 = 2 * (m - 1))) fun i ↦
      (((projVectorStrategyReduced (2 * m) (by omega)).a y :
        EuclideanSpace ℝ (Fin (2 * m - 2))) (Fin.cast (by omega) i) : ℂ) •
          (majoranaMat (m - 1) i).map star).symm
  · intro y
    rw [majoranaVec_def, matrix_sum_map_star]
    simp_rw [real_coe_smul_matrix_map_star]

/-! ### 4. Optimality of Quadratic-$n$ State and Linear-$n$ Observable Dependence -/

private lemma projQuantumStrategy_eps_lt_one {m : ℕ} (hm : 2 ≤ m) :
    1 / (2 * (m : ℝ) - 1) ^ 2 < 1 := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : (9 : ℝ) ≤ (2 * (m : ℝ) - 1) ^ 2 := by nlinarith
  rw [div_lt_one (by linarith)]
  linarith

/-- **Optimality of Quadratic-$n$ State Error Dependence in Majorana Self-Testing**: any uniform
state-error bound $f(n)\varepsilon$ holding over all $\varepsilon$-optimal quantum strategies of
$G_{2m}$ ($0 \le \varepsilon < 1$) must satisfy $(2 - \sqrt{2})(2m - 1)^2 \le f(2m)$ for all
$m \ge 2$ (so $f(2m) = \Omega(m^2)$). -/
theorem majorana_self_testing_state_optimal {f : ℕ → ℝ}
    (hf : ∀ (m : ℕ) (hm : 1 ≤ m) {dA dB : Type} [Fintype dA] [DecidableEq dA]
      [Fintype dB] [DecidableEq dB] {ε : ℝ} (_ : 0 ≤ ε) (_ : ε < 1)
      (S : QuantumStrategy (Sphere (2 * m)) (Sphere (2 * m)) dA dB),
      (grothendieckGame (2 * m) (by omega)).IsEpsOptimalQuantum ε S →
      ∃ (dA_aux dB_aux : Type) (_ : Fintype dA_aux) (_ : DecidableEq dA_aux)
        (_ : Fintype dB_aux) (_ : DecidableEq dB_aux)
        (ΦA : Matrix ((Fin m → Bool) × dA_aux) dA ℂ)
        (ΦB : Matrix ((Fin m → Bool) × dB_aux) dB ℂ)
        (aux : EuclideanSpace ℂ (dA_aux × dB_aux)),
        IsComplexIsometry ΦA ∧ IsComplexIsometry ΦB ∧ ‖aux‖ = 1 ∧
        ‖regroupBipartiteVec (Matrix.toEuclideanLin (ΦA ⊗ₖ ΦB) S.ψ) -
          tensorVec (maxEntangledState m) aux‖ ^ 2 ≤ f (2 * m) * ε)
    {m : ℕ} (hm : 2 ≤ m) :
    (2 - Real.sqrt 2) * (2 * (m : ℝ) - 1) ^ 2 ≤ f (2 * m) := by
  obtain ⟨dA_aux, dB_aux, hFA, hDA, hFB, hDB, ΦA, ΦB, aux, hΦA, hΦB, haux, hupper⟩ :=
    hf m (by omega) (ε := 1 / (2 * (m : ℝ) - 1) ^ 2) (by positivity)
      (projQuantumStrategy_eps_lt_one hm) (projQuantumStrategy m hm)
      (isEpsOptimalQuantum_projQuantumStrategy m hm)
  have hlower := projQuantumStrategy_state_error_lower_bound (by omega : 1 ≤ m) hΦA hΦB haux
  rw [projQuantumStrategy_ψ] at hupper
  have hle : 2 - Real.sqrt 2 ≤ f (2 * m) * (1 / (2 * (m : ℝ) - 1) ^ 2) := hlower.trans hupper
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  have hden_pos : (0 : ℝ) < (2 * (m : ℝ) - 1) ^ 2 := sq_pos_of_pos hm1_pos
  have hmul := mul_le_mul_of_nonneg_right hle hden_pos.le
  have hrhs : f (2 * m) * (1 / (2 * (m : ℝ) - 1) ^ 2) * (2 * (m : ℝ) - 1) ^ 2 = f (2 * m) := by
    field_simp [hm1_pos.ne']
  linarith

/-- **Optimality of Linear-$n$ Alice Observable Error Dependence**: any uniform Alice observable
bound $f(n)\varepsilon$ holding over all $\varepsilon$-optimal quantum strategies of $G_{2m}$
($0 \le \varepsilon < 1$) must satisfy $2(2m - 1) \le f(2m)$ for all $m \ge 2$. -/
theorem majorana_self_testing_obsA_optimal {f : ℕ → ℝ}
    (hf : ∀ (m : ℕ) (hm : 1 ≤ m) {dA dB : Type} [Fintype dA] [DecidableEq dA]
      [Fintype dB] [DecidableEq dB] {ε : ℝ} (_ : 0 ≤ ε) (_ : ε < 1)
      (S : QuantumStrategy (Sphere (2 * m)) (Sphere (2 * m)) dA dB),
      (grothendieckGame (2 * m) (by omega)).IsEpsOptimalQuantum ε S →
      ∃ (dA_aux : Type) (_ : Fintype dA_aux) (_ : DecidableEq dA_aux)
        (ΦA : Matrix ((Fin m → Bool) × dA_aux) dA ℂ),
        IsComplexIsometry ΦA ∧
        ∫ x : Sphere (2 * m), stateSeminormSq (reducedStateA S.ψ)
          (ΦA * S.A x -
            (majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m))) ⊗ₖ
              (1 : Matrix dA_aux dA_aux ℂ)) * ΦA) ∂sigmaMeasure (2 * m) ≤
          f (2 * m) * ε)
    {m : ℕ} (hm : 2 ≤ m) :
    2 * (2 * (m : ℝ) - 1) ≤ f (2 * m) := by
  obtain ⟨dA_aux, hFA, hDA, ΦA, hΦA, hupper⟩ :=
    hf m (by omega) (ε := 1 / (2 * (m : ℝ) - 1) ^ 2) (by positivity)
      (projQuantumStrategy_eps_lt_one hm) (projQuantumStrategy m hm)
      (isEpsOptimalQuantum_projQuantumStrategy m hm)
  have hlower := projQuantumStrategy_obsA_error_lower_bound hm hΦA
  have hle : 2 / (2 * (m : ℝ) - 1) ≤ f (2 * m) * (1 / (2 * (m : ℝ) - 1) ^ 2) :=
    hlower.trans hupper
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (2 * (m : ℝ) - 1) ^ 2)
  have hlhs : 2 / (2 * (m : ℝ) - 1) * (2 * (m : ℝ) - 1) ^ 2 = 2 * (2 * (m : ℝ) - 1) := by
    field_simp [hm1_pos.ne']
  have hrhs : f (2 * m) * (1 / (2 * (m : ℝ) - 1) ^ 2) * (2 * (m : ℝ) - 1) ^ 2 = f (2 * m) := by
    field_simp [hm1_pos.ne']
  linarith

/-- **Optimality of Linear-$n$ Bob Observable Error Dependence**: any uniform Bob observable bound
$f(n)\varepsilon$ holding over all $\varepsilon$-optimal quantum strategies of $G_{2m}$
($0 \le \varepsilon < 1$) must satisfy $2(2m - 1) \le f(2m)$ for all $m \ge 2$. -/
theorem majorana_self_testing_obsB_optimal {f : ℕ → ℝ}
    (hf : ∀ (m : ℕ) (hm : 1 ≤ m) {dA dB : Type} [Fintype dA] [DecidableEq dA]
      [Fintype dB] [DecidableEq dB] {ε : ℝ} (_ : 0 ≤ ε) (_ : ε < 1)
      (S : QuantumStrategy (Sphere (2 * m)) (Sphere (2 * m)) dA dB),
      (grothendieckGame (2 * m) (by omega)).IsEpsOptimalQuantum ε S →
      ∃ (dB_aux : Type) (_ : Fintype dB_aux) (_ : DecidableEq dB_aux)
        (ΦB : Matrix ((Fin m → Bool) × dB_aux) dB ℂ),
        IsComplexIsometry ΦB ∧
        ∫ y : Sphere (2 * m), stateSeminormSq (reducedStateB S.ψ)
          (ΦB * S.B y -
            ((majoranaVec m (y : EuclideanSpace ℝ (Fin (2 * m)))).map star ⊗ₖ
              (1 : Matrix dB_aux dB_aux ℂ)) * ΦB) ∂sigmaMeasure (2 * m) ≤
          f (2 * m) * ε)
    {m : ℕ} (hm : 2 ≤ m) :
    2 * (2 * (m : ℝ) - 1) ≤ f (2 * m) := by
  obtain ⟨dB_aux, hFB, hDB, ΦB, hΦB, hupper⟩ :=
    hf m (by omega) (ε := 1 / (2 * (m : ℝ) - 1) ^ 2) (by positivity)
      (projQuantumStrategy_eps_lt_one hm) (projQuantumStrategy m hm)
      (isEpsOptimalQuantum_projQuantumStrategy m hm)
  have hlower := projQuantumStrategy_obsB_error_lower_bound hm hΦB
  have hle : 2 / (2 * (m : ℝ) - 1) ≤ f (2 * m) * (1 / (2 * (m : ℝ) - 1) ^ 2) :=
    hlower.trans hupper
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (2 * (m : ℝ) - 1) ^ 2)
  have hlhs : 2 / (2 * (m : ℝ) - 1) * (2 * (m : ℝ) - 1) ^ 2 = 2 * (2 * (m : ℝ) - 1) := by
    field_simp [hm1_pos.ne']
  have hrhs : f (2 * m) * (1 / (2 * (m : ℝ) - 1) ^ 2) * (2 * (m : ℝ) - 1) ^ 2 = f (2 * m) := by
    field_simp [hm1_pos.ne']
  linarith

/-- **Optimality of Linear-$n$ Observable Error Dependence in Majorana Self-Testing**: any uniform
Alice and Bob observable bounds $f_A(n)\varepsilon, f_B(n)\varepsilon$ holding over all
$\varepsilon$-optimal quantum strategies of $G_{2m}$ ($0 \le \varepsilon < 1$) must satisfy
$2(2m - 1) \le f_A(2m)$ and $2(2m - 1) \le f_B(2m)$ for all $m \ge 2$ (so $f_A(2m), f_B(2m) =
\Omega(m)$). -/
theorem majorana_self_testing_obs_optimal {fA fB : ℕ → ℝ}
    (hf : ∀ (m : ℕ) (hm : 1 ≤ m) {dA dB : Type} [Fintype dA] [DecidableEq dA]
      [Fintype dB] [DecidableEq dB] {ε : ℝ} (_ : 0 ≤ ε) (_ : ε < 1)
      (S : QuantumStrategy (Sphere (2 * m)) (Sphere (2 * m)) dA dB),
      (grothendieckGame (2 * m) (by omega)).IsEpsOptimalQuantum ε S →
      ∃ (dA_aux dB_aux : Type) (_ : Fintype dA_aux) (_ : DecidableEq dA_aux)
        (_ : Fintype dB_aux) (_ : DecidableEq dB_aux)
        (ΦA : Matrix ((Fin m → Bool) × dA_aux) dA ℂ)
        (ΦB : Matrix ((Fin m → Bool) × dB_aux) dB ℂ)
        (aux : EuclideanSpace ℂ (dA_aux × dB_aux)),
        IsComplexIsometry ΦA ∧ IsComplexIsometry ΦB ∧ ‖aux‖ = 1 ∧
        (∫ x : Sphere (2 * m), stateSeminormSq (reducedStateA S.ψ)
          (ΦA * S.A x -
            (majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m))) ⊗ₖ
              (1 : Matrix dA_aux dA_aux ℂ)) * ΦA) ∂sigmaMeasure (2 * m) ≤
          fA (2 * m) * ε) ∧
        (∫ y : Sphere (2 * m), stateSeminormSq (reducedStateB S.ψ)
          (ΦB * S.B y -
            ((majoranaVec m (y : EuclideanSpace ℝ (Fin (2 * m)))).map star ⊗ₖ
              (1 : Matrix dB_aux dB_aux ℂ)) * ΦB) ∂sigmaMeasure (2 * m) ≤
          fB (2 * m) * ε))
    {m : ℕ} (hm : 2 ≤ m) :
    2 * (2 * (m : ℝ) - 1) ≤ fA (2 * m) ∧ 2 * (2 * (m : ℝ) - 1) ≤ fB (2 * m) := by
  refine ⟨majorana_self_testing_obsA_optimal (fun m hm dA dB _ _ _ _ ε hε0 hε1 S hopt ↦ ?_) hm,
      majorana_self_testing_obsB_optimal (fun m hm dA dB _ _ _ _ ε hε0 hε1 S hopt ↦ ?_) hm⟩
  · obtain ⟨dA_aux, _, hFA, hDA, _, _, ΦA, _, _, hΦA, _, _, hA, _⟩ :=
      hf m hm hε0 hε1 S hopt
    exact ⟨dA_aux, hFA, hDA, ΦA, hΦA, hA⟩
  · obtain ⟨_, dB_aux, _, _, hFB, hDB, _, ΦB, _, _, hΦB, _, _, hB⟩ :=
      hf m hm hε0 hε1 S hopt
    exact ⟨dB_aux, hFB, hDB, ΦB, hΦB, hB⟩

end Papers.arxiv_2610_06755
