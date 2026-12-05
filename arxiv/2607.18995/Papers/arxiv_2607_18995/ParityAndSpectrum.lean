module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Regenauer-Lieb, Francois Nicot, Amir
   Saker, "Topological Foundations of Multi-Field Instabilities in Continua: Part 1: Foundations
   Part 2:Analytical Formulation for 1-D Spin Chains Part 3: Numerical Upscaling",
   arXiv:2607.18995 (v1), https://arxiv.org/abs/2607.18995. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2607_18995.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The Parity Theorem, Tridiagonal Chain Pfaffians, Skew Spectra, and Biot Orbits

Formalizes the Parity Theorem, tridiagonal chain Pfaffians and determinants, purely imaginary
conjugate-paired spectra and forced Stable/Gateway classification, and undrained 1-D Biot
poromechanical orbits for `arXiv:2607.18995v1`.

## Main declarations

* `Papers.«arxiv-2607.18995».det_eq_neg_one_pow_mul_det_of_skew`,
  `Papers.«arxiv-2607.18995».det_eq_zero_of_skew_of_odd`,
  `Papers.«arxiv-2607.18995».one_le_finrank_ker_of_skew_of_odd`,
  `Papers.«arxiv-2607.18995».exists_nullVec_of_skew_of_odd`
* `Papers.«arxiv-2607.18995».SkewSymmSpace`, `Papers.«arxiv-2607.18995».det_eq_pfaffian_sq_of_skew`,
  `Papers.«arxiv-2607.18995».det_nonneg_of_skew_even`,
  `Papers.«arxiv-2607.18995».isOpen_det_ne_zero_skewSymmSpace`,
  `Papers.«arxiv-2607.18995».dense_det_ne_zero_skewSymmSpace`
* `Papers.«arxiv-2607.18995».det_skewChain_odd`, `Papers.«arxiv-2607.18995».det_skewChain_even`,
  `Papers.«arxiv-2607.18995».pfaffian_skewChain_even`,
  `Papers.«arxiv-2607.18995».isUnit_skewChain_even_iff`
* `Papers.«arxiv-2607.18995».re_eq_zero_of_isRoot_charpoly_of_skew`,
  `Papers.«arxiv-2607.18995».rootMultiplicity_charpoly_conj`,
  `Papers.«arxiv-2607.18995».transpose_exp_smul_mul_self_of_skew`,
  `Papers.«arxiv-2607.18995».stableEquilibrium`, `Papers.«arxiv-2607.18995».stableForcedOrbit`,
  `Papers.«arxiv-2607.18995».gateway_unbounded_forced_response_of_odd`
* `Papers.«arxiv-2607.18995».biotMatrix`, `Papers.«arxiv-2607.18995».biotOrbit`,
  `Papers.«arxiv-2607.18995».periodic_biotOrbit`

## Source correspondence

* `Paper1_Foundations.tex` (`arXiv:2607.18995v1`): `\label{fig:arrow_of_time}`,
  `\label{sec:hasse_parity}`, `\label{eq:alternating}`, `\label{sec:parity}`, `\label{thm:parity}`,
  `\label{eq:chain_pfaffian}`, `\label{eq:spec_odd}`, `\label{eq:spec_even}`.
* `Paper1_Foundations_Supplement.tex` (`arXiv:2607.18995v1`): `\label{sec:parity_proof}`,
  `\label{thm:parity_supp}`, Classification Corollary (`Paper1_Foundations_Supplement.tex:200-208`),
  `\label{app:examples}`, `\label{app:biot}`, `\label{eq:biot_1D}`, `\label{eq:L2_biot}`.
-/

public section

namespace Papers.arxiv_2607_18995

open Matrix Polynomial

/-! ### 1. The Parity Theorem -/

/-- Over $\mathbb{R}$, every skew-symmetric matrix $\mathsf{L}^T = -\mathsf{L}$ is alternating. -/
theorem isAlternating_of_skew {I : Type*} {L : Matrix I I ℝ} (hL : Lᵀ = -L) : L.IsAlternating :=
  (Matrix.isAlternating_iff_transpose_eq_neg (fun _ hx ↦ by linarith) L).mpr hL
/-- Fundamental determinant parity identity $\det(\mathsf{L}) = (-1)^N \det(\mathsf{L})$. -/
theorem det_eq_neg_one_pow_mul_det_of_skew {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ} (hL : Lᵀ = -L) :
    L.det = (-1 : ℝ) ^ N * L.det := by
  conv_lhs => rw [← Matrix.det_transpose, hL, Matrix.det_neg, Fintype.card_fin]
/-- For odd $N$, every real $N \times N$ skew-symmetric matrix has $\det(\mathsf{L}) = 0$. -/
theorem det_eq_zero_of_skew_of_odd {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ}
    (hL : Lᵀ = -L) (hN : Odd N) : L.det = 0 := by
  have h := det_eq_neg_one_pow_mul_det_of_skew hL; rw [hN.neg_one_pow, neg_one_mul] at h; linarith
private theorem mulVec_transpose_eq_zero_of_skew {I : Type*} [Fintype I] {L : Matrix I I ℝ}
    {v : I → ℝ} (hL : Lᵀ = -L) (hv : L *ᵥ v = 0) : Lᵀ *ᵥ v = 0 := by
  rw [hL, Matrix.neg_mulVec, hv, neg_zero]
/-- Rank-nullity identity $\dim(\ker \mathsf{L}) = N - \mathrm{rank}(\mathsf{L})$. -/
theorem finrank_ker_eq_sub_rank {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) :
    Module.finrank ℝ (LinearMap.ker L.mulVecLin) = N - L.rank := by
  have h := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
  have hr : Module.finrank ℝ (LinearMap.range L.mulVecLin) = L.rank := rfl
  rw [Module.finrank_fin_fun] at h; omega
/-- When $N$ is odd and $\mathsf{L}^T = -\mathsf{L}$, there exists $\mathbf{v}_0 \ne \mathbf{0}$
with $\mathsf{L}\mathbf{v}_0 = \mathbf{0}$ and $\mathsf{L}^T\mathbf{v}_0 = \mathbf{0}$. -/
theorem exists_nullVec_of_skew_of_odd {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ}
    (hL : Lᵀ = -L) (hN : Odd N) : ∃ v : Fin N → ℝ, v ≠ 0 ∧ L *ᵥ v = 0 ∧ Lᵀ *ᵥ v = 0 := by
  obtain ⟨v, hv_ne, hv_ker⟩ :=
    Matrix.exists_mulVec_eq_zero_iff.mpr (det_eq_zero_of_skew_of_odd hL hN)
  exact ⟨v, hv_ne, hv_ker, mulVec_transpose_eq_zero_of_skew hL hv_ker⟩
/-- When $N$ is odd and $\mathsf{L}^T = -\mathsf{L}$, $\dim(\ker \mathsf{L}) \ge 1$. -/
theorem one_le_finrank_ker_of_skew_of_odd {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ}
    (hL : Lᵀ = -L) (hN : Odd N) : 1 ≤ Module.finrank ℝ (LinearMap.ker L.mulVecLin) := by
  obtain ⟨v, hv_ne, hv_ker, _⟩ := exists_nullVec_of_skew_of_odd hL hN
  have hmem : v ∈ LinearMap.ker L.mulVecLin := by
    simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hv_ker
  have _ : Nontrivial (LinearMap.ker L.mulVecLin) :=
    ⟨⟨v, hmem⟩, 0, fun h0 ↦ hv_ne (congrArg Subtype.val h0)⟩
  exact Nat.succ_le_of_lt Module.finrank_pos
/-- Every real skew-symmetric $(2m + 1) \times (2m + 1)$ matrix has rank at most $2m$. -/
theorem rank_le_of_skew_odd {m : ℕ} {L : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hL : Lᵀ = -L) : L.rank ≤ 2 * m := by
  have := finrank_ker_eq_sub_rank L; have := L.rank_le_width
  have := one_le_finrank_ker_of_skew_of_odd hL ⟨m, rfl⟩; omega
/-- Restriction of a skew-symmetric operator to any Gateway-level Hasse node is singular. -/
theorem det_subOp_eq_zero_of_isGatewayLayerLevel {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ}
    (hL : Lᵀ = -L) (σ : HasseNode N) (hσ : IsGatewayLayerLevel (hasseLevel σ)) :
    (subOp L σ).det = 0 := by
  have hskew : (subOp L σ)ᵀ = -subOp L σ := by
    ext i j; change subOp L σ j i = -subOp L σ i j; rw [subOp_apply, subOp_apply]
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hL i.1) j.1
  have hodd : Odd (Fintype.card σ.1) := by
    rw [Fintype.card_coe, ← hasseLevel_def]; exact isGatewayLayerLevel_iff.mp hσ
  exact Matrix.det_eq_zero_of_transpose_eq_neg_of_odd (fun _ hx ↦ by linarith) hskew hodd
/-- Cayley-Jacobi identity $\det(\mathsf{L}) = \mathrm{Pf}(\mathsf{L})^2$ in even dimension $2m$. -/
theorem det_eq_pfaffian_sq_of_skew {m : ℕ} {L : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    (hL : Lᵀ = -L) : L.det = (isAlternating_of_skew hL).pfaffian ^ 2 :=
  ((isAlternating_of_skew hL).pfaffian_sq_eq_det).symm
/-- Every even-dimensional real skew-symmetric matrix satisfies $\det(\mathsf{L}) \ge 0$. -/
theorem det_nonneg_of_skew_even {m : ℕ} {L : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    (hL : Lᵀ = -L) : 0 ≤ L.det := by rw [det_eq_pfaffian_sq_of_skew hL]; exact sq_nonneg _
/-- An even-dimensional real skew-symmetric matrix is invertible iff its Pfaffian is nonzero. -/
theorem isUnit_iff_pfaffian_ne_zero_of_skew {m : ℕ} {L : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    (hL : Lᵀ = -L) : IsUnit L ↔ (isAlternating_of_skew hL).pfaffian ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_eq_pfaffian_sq_of_skew hL, ne_eq,
    sq_eq_zero_iff]
/-- Space $\mathfrak{so}(n, \mathbb{R})$ of real $n \times n$ skew-symmetric channel matrices. -/
abbrev SkewSymmSpace (n : ℕ) : Type := {L : Matrix (Fin n) (Fin n) ℝ // Lᵀ = -L}
/-- Non-singular skew-symmetric matrices form an open set in `SkewSymmSpace (2 * m)`. -/
theorem isOpen_det_ne_zero_skewSymmSpace (m : ℕ) :
    IsOpen {L : SkewSymmSpace (2 * m) | (L : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ).det ≠ 0} :=
  isOpen_ne.preimage (Continuous.matrix_det continuous_subtype_val)
/-- Non-singular skew-symmetric matrices form a dense set in `SkewSymmSpace (2 * m)`. -/
theorem dense_det_ne_zero_skewSymmSpace (m : ℕ) :
    Dense {L : SkewSymmSpace (2 * m) | (L : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ).det ≠ 0} := by
  rw [dense_iff_inter_open]; intro U hU ⟨L, hLU⟩
  let J : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := Matrix.symplecticBlockDiag m ℝ
  have hJ : Jᵀ = -J := (Matrix.isAlternating_symplecticBlockDiag m ℝ).transpose_eq_neg
  let γ : ℝ → SkewSymmSpace (2 * m) := fun t ↦ ⟨(1 - t) • L.1 + t • J, by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, L.2, hJ, smul_neg,
      smul_neg, neg_add]⟩
  have hγ_cont : Continuous γ := Continuous.subtype_mk
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)) _
  have h0_mem : (0 : ℝ) ∈ γ ⁻¹' U := by
    have hγ0 : γ 0 = L := Subtype.ext (by simp [γ]); simp [hγ0, hLU]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hγ_cont) 0 h0_mem
  let Mpoly : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ[X] :=
    ((1 : ℝ[X]) - Polynomial.X) • L.1.map Polynomial.C + (Polynomial.X : ℝ[X]) • J.map Polynomial.C
  let P : ℝ[X] := Mpoly.det
  have hP_eval (t : ℝ) : P.eval t = (γ t).1.det := by
    change Polynomial.evalRingHom t Mpoly.det = (γ t).1.det
    rw [(Polynomial.evalRingHom t).map_det]; congr 1; ext i j
    simp only [Mpoly, γ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]
  have hP1 : P.eval 1 = 1 := by rw [hP_eval 1]; simp [γ, J, Matrix.det_symplecticBlockDiag]
  have hP_ne : P ≠ 0 := fun h0 ↦ by simp [h0] at hP1
  classical
  obtain ⟨t, ⟨⟨ht0, htε⟩, ht_nroot⟩⟩ :=
    ((Set.Ioo_infinite hε).sdiff P.roots.toFinset.finite_toSet).nonempty
  have ht_ball : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htε
  refine ⟨γ t, hball ht_ball, fun hdet0 ↦ ht_nroot ?_⟩
  rwa [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def,
    hP_eval]

/-! ### 2. Nearest-Neighbour Tridiagonal Chain Pfaffian and Determinant -/

/-- Every odd-sized nearest-neighbour skew-symmetric tridiagonal chain has determinant $0$. -/
theorem det_skewChain_odd (m : ℕ) (γ : ℕ → ℝ) : (skewChain (2 * m + 1) γ).det = 0 :=
  det_eq_zero_of_skew_of_odd (transpose_skewChain (2 * m + 1) γ) ⟨m, rfl⟩
/-- Even-chain determinant $\det(\mathsf{L}_{2m}(\gamma)) = (\prod_{k=0}^{m-1} \gamma_{2k})^2$. -/
theorem det_skewChain_even (m : ℕ) (γ : ℕ → ℝ) :
    (skewChain (2 * m) γ).det = (∏ k ∈ Finset.range m, γ (2 * k)) ^ 2 := by
  induction m with
  | zero => rw [Nat.mul_zero, skewChain_def, Matrix.det_tridiagonalMatrix_zero,
      Finset.prod_range_zero, one_pow]
  | succ m ih => rw [show 2 * (m + 1) = 2 * m + 2 by omega, skewChain_def,
      Matrix.det_tridiagonalMatrix_add_two, ← skewChain_def, ← skewChain_def, ih,
      Finset.prod_range_succ]; ring
/-- Closed-form Pfaffian $\mathrm{Pf}(\mathsf{L}_{2m}(\gamma)) = \prod_{k=0}^{m-1} \gamma_{2k}$. -/
theorem pfaffian_skewChain_even (m : ℕ) (γ : ℕ → ℝ) :
    (isAlternating_skewChain (2 * m) γ).pfaffian = ∏ k ∈ Finset.range m, γ (2 * k) := by
  induction m generalizing γ with
  | zero => rw [Matrix.IsAlternating.pfaffian_zero, Finset.prod_range_zero]
  | succ m ih =>
    rw [Matrix.IsAlternating.pfaffian_succ, Finset.sum_eq_single 0]
    · simp only [Fin.val_zero, pow_zero, one_mul]
      have h01 : skewChain (2 * (m + 1)) γ 0
          (Fin.cast (by omega) (0 : Fin (2 * m + 1)).succ) = γ 0 := by
        rw [skewChain_apply, show ((0 : Fin (2 * (m + 1))) : ℕ) = 0 from rfl,
          show ((Fin.cast (by omega) (0 : Fin (2 * m + 1)).succ : Fin (2 * (m + 1))) : ℕ) = 1
            from rfl]; norm_num
      have hsub : ((isAlternating_skewChain (2 * (m + 1)) γ).submatrix (fun j : Fin (2 * m) ↦
            Fin.cast (by omega) ((0 : Fin (2 * m + 1)).succAbove j).succ)).pfaffian =
          (isAlternating_skewChain (2 * m) (fun r ↦ γ (r + 2))).pfaffian :=
        Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ by
          simp only [Matrix.submatrix_apply, skewChain_apply, Fin.val_cast, Fin.val_succ,
            Fin.succAbove_zero]; split_ifs <;> first | rfl | omega
      rw [h01, hsub, ih (fun r ↦ γ (r + 2)), Finset.prod_range_succ', Nat.mul_zero, mul_comm]; rfl
    · intro k _ hk0
      have : (k : ℕ) ≠ 0 := Fin.val_ne_of_ne hk0
      have h0k : skewChain (2 * (m + 1)) γ 0 (Fin.cast (by omega) k.succ) = 0 := by
        simp only [skewChain_apply, Fin.val_zero, Fin.val_cast, Fin.val_succ]
        split_ifs <;> first | rfl | omega
      rw [h0k, mul_zero, zero_mul]
    · exact fun h ↦ (h (Finset.mem_univ 0)).elim
/-- $\mathsf{L}_{2m}(\gamma)$ is invertible iff $\gamma_{2k} \ne 0$ for all $k < m$. -/
theorem isUnit_skewChain_even_iff (m : ℕ) (γ : ℕ → ℝ) :
    IsUnit (skewChain (2 * m) γ) ↔ ∀ k < m, γ (2 * k) ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_skewChain_even, ne_eq, sq_eq_zero_iff,
    Finset.prod_eq_zero_iff]; push Not; simp [Finset.mem_range]
/-- Independence of the even-chain determinant from the alternating couplings $\gamma_{2k+1}$. -/
theorem det_skewChain_even_congr {m : ℕ} {γ₁ γ₂ : ℕ → ℝ} (h : ∀ k < m, γ₁ (2 * k) = γ₂ (2 * k)) :
    (skewChain (2 * m) γ₁).det = (skewChain (2 * m) γ₂).det := by
  rw [det_skewChain_even, det_skewChain_even]
  exact congrArg (· ^ 2) (Finset.prod_congr rfl fun k hk ↦ h k (Finset.mem_range.mp hk))
/-- Uniform chain determinants: $0$ in odd size $2m + 1$ and $\gamma^{2m}$ in even size $2m$. -/
theorem det_uniformSkewChain_odd_and_even (m : ℕ) (γ : ℝ) :
    (uniformSkewChain (2 * m + 1) γ).det = 0 ∧ (uniformSkewChain (2 * m) γ).det = γ ^ (2 * m) := by
  refine ⟨by rw [uniformSkewChain_def]; exact det_skewChain_odd m _, ?_⟩
  rw [uniformSkewChain_def, det_skewChain_even, Finset.prod_const, Finset.card_range, ← pow_mul,
    Nat.mul_comm]

/-! ### 3. Purely Imaginary Spectrum, Time-Reversal Symmetry, and Forced Classification -/

/-- Complexification of a real skew-symmetric matrix is skew-Hermitian. -/
theorem conjTranspose_map_complex_of_skew {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ} (hL : Lᵀ = -L) :
    (L.map (algebraMap ℝ ℂ))ᴴ = -(L.map (algebraMap ℝ ℂ)) := by
  ext i j; simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.neg_apply]
  have hij : L j i = -L i j := by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hL i) j
  exact (Complex.conj_ofReal (L j i)).trans (by rw [hij]; exact Complex.ofReal_neg (L i j))
private theorem dotProduct_star_self_ne_zero {N : ℕ} {v : Fin N → ℂ} (hv : v ≠ 0) :
    dotProduct (star v) v ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv; intro h0
  have hre : (dotProduct (star v) v).re = ∑ i : Fin N, Complex.normSq (v i) := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  rw [h0, Complex.zero_re] at hre
  linarith [Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (v i))
    ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩]
/-- Every complex eigenvalue $\mu$ of $\mathsf{L}_{\mathbb{C}}$ has $\mathrm{Re}\,\mu = 0$. -/
theorem re_eq_zero_of_mulVec_complex_of_skew {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ} (hL : Lᵀ = -L)
    {μ : ℂ} {v : Fin N → ℂ} (hv : v ≠ 0) (hμ : (L.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v) :
    μ.re = 0 := by
  let Lc : Matrix (Fin N) (Fin N) ℂ := L.map (algebraMap ℝ ℂ)
  have h1 : dotProduct (star v) (Lc *ᵥ v) = μ * dotProduct (star v) v := by
    rw [hμ, dotProduct_smul, smul_eq_mul]
  have h2 : dotProduct (star v) (Lc *ᵥ v) = -(star μ) * dotProduct (star v) v := by
    rw [Matrix.dotProduct_mulVec]
    have hst : star (Lc *ᵥ v) = star v ᵥ* Lcᴴ := Matrix.star_mulVec Lc v
    rw [conjTranspose_map_complex_of_skew hL, Matrix.vecMul_neg, hμ, star_smul] at hst
    rw [neg_eq_iff_eq_neg.mp hst.symm, neg_dotProduct, smul_dotProduct, smul_eq_mul, neg_mul]
  have hsum : (μ + star μ) * dotProduct (star v) v = 0 := by rw [add_mul, h1.symm.trans h2]; ring
  have hre := congrArg Complex.re
    ((mul_eq_zero.mp hsum).resolve_right (dotProduct_star_self_ne_zero hv))
  simp only [Complex.add_re, RCLike.star_def, Complex.conj_re, Complex.zero_re] at hre; linarith
/-- Roots of $\mathsf{L}_{\mathbb{C}}$'s charpoly are eigenvalues with nonzero eigenvectors. -/
theorem isRoot_charpoly_complex_iff_exists_mulVec {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (μ : ℂ) :
    (L.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ ↔
      ∃ v : Fin N → ℂ, v ≠ 0 ∧ (L.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  have hsc (v : Fin N → ℂ) : Matrix.scalar (Fin N) μ *ᵥ v = μ • v := by
    ext i; simp [Matrix.scalar_apply]
  refine ⟨fun ⟨v, hv, h0⟩ ↦ ⟨v, hv, ?_⟩, fun ⟨v, hv, heig⟩ ↦ ⟨v, hv, ?_⟩⟩
  · rw [Matrix.sub_mulVec, hsc, sub_eq_zero] at h0; exact h0.symm
  · rw [Matrix.sub_mulVec, hsc, heig, sub_self]
/-- Every complex root $\mu$ of $\mathsf{L}_{\mathbb{C}}$'s charpoly satisfies $\mu = i\omega$. -/
theorem re_eq_zero_of_isRoot_charpoly_of_skew {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ} (hL : Lᵀ = -L)
    {μ : ℂ} (hμ : (L.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    μ.re = 0 ∧ ∃ ω : ℝ, μ = Complex.I * ω := by
  obtain ⟨v, hv, hμv⟩ := (isRoot_charpoly_complex_iff_exists_mulVec L μ).mp hμ
  have hre := re_eq_zero_of_mulVec_complex_of_skew hL hv hμv
  exact ⟨hre, μ.im, Complex.ext (by simp [hre]) (by simp)⟩
/-- Conjugate root-multiplicity symmetry of the characteristic polynomial of a real matrix. -/
theorem rootMultiplicity_charpoly_conj {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (μ : ℂ) :
    (L.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity (star μ) =
      (L.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity μ := by
  let φ : ℂ →+* ℂ := starRingEnd ℂ
  have hmap : ((L.map (algebraMap ℝ ℂ)).charpoly).map φ = (L.map (algebraMap ℝ ℂ)).charpoly := by
    rw [Matrix.charpoly_map, Polynomial.map_map,
      show φ.comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ by ext r; exact Complex.conj_ofReal r]
  have heq := Polynomial.eq_rootMultiplicity_map
    (p := (L.map (algebraMap ℝ ℂ)).charpoly) (f := φ) φ.injective μ
  rw [hmap] at heq; exact heq.symm
private theorem charpoly_neg_matrix {R : Type*} [CommRing R] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) R) :
    (-M).charpoly = (-1 : R[X]) ^ N * M.charpoly.comp (-Polynomial.X) := by
  let ψ : R[X] →+* R[X] := Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X)
  have hcomp : M.charpoly.comp (-Polynomial.X) = ψ M.charpoly := rfl
  have hmat : ψ.mapMatrix M.charmatrix = -((-M).charmatrix) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [ψ, Matrix.charmatrix_apply_eq]; ring
    · simp [ψ, Matrix.charmatrix_apply_ne _ _ _ hij]
  have hdet : ψ M.charpoly = (-1 : R[X]) ^ N * (-M).charpoly := by
    rw [Matrix.charpoly, ψ.map_det, hmat, Matrix.det_neg, Fintype.card_fin, Matrix.charpoly]
  rw [hcomp, hdet, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
/-- Opposite-sign root-multiplicity pairing $\mathrm{mult}(-\mu) = \mathrm{mult}(\mu)$. -/
theorem rootMultiplicity_charpoly_neg_of_skew {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ}
    (hL : Lᵀ = -L) (μ : ℂ) : (L.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity (-μ) =
      (L.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity μ := by
  let Lc : Matrix (Fin N) (Fin N) ℂ := L.map (algebraMap ℝ ℂ)
  have hLcT : Lcᵀ = -Lc := by
    rw [← Matrix.transpose_map, hL, Matrix.map_neg (algebraMap ℝ ℂ) (map_neg _)]
  have hchar : Lc.charpoly = Polynomial.C ((-1 : ℂ) ^ N) * Lc.charpoly.comp (-Polynomial.X) := by
    conv_lhs => rw [← Matrix.charpoly_transpose Lc, hLcT, charpoly_neg_matrix Lc]
    simp
  conv_lhs => rw [hchar]
  rw [Polynomial.rootMultiplicity_C_mul (pow_ne_zero N (neg_ne_zero.mpr one_ne_zero)),
    show (-Polynomial.X : ℂ[X]) = Polynomial.C (-1 : ℂ) * Polynomial.X + Polynomial.C 0 by simp,
    Polynomial.rootMultiplicity_comp_C_mul_X_add_C Lc.charpoly (-1 : ℂ) 0 (-μ) isUnit_one.neg,
    neg_mul_neg, one_mul, add_zero]
/-- For odd $N$ and $\mathsf{L}^T = -\mathsf{L}$, $0$ is a root with multiplicity $\ge 1$. -/
theorem isRoot_zero_and_rootMultiplicity_pos_of_skew_of_odd {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ}
    (hL : Lᵀ = -L) (hN : Odd N) : (L.map (algebraMap ℝ ℂ)).charpoly.IsRoot 0 ∧
      1 ≤ (L.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity 0 := by
  let Lc : Matrix (Fin N) (Fin N) ℂ := L.map (algebraMap ℝ ℂ)
  have hroot : Lc.charpoly.IsRoot 0 := by
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly,
      show Matrix.scalar (Fin N) (0 : ℂ) - Lc = -Lc by ext i j; simp, Matrix.det_neg,
      show Lc.det = 0 by change ((algebraMap ℝ ℂ).mapMatrix L).det = 0; rw [← RingHom.map_det,
        det_eq_zero_of_skew_of_odd hL hN, map_zero], mul_zero]
  exact ⟨hroot, Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos Lc.charpoly_monic.ne_zero).mpr
    hroot)⟩
/-- Time-reversal group inverse $\exp(-t\mathsf{L}) \exp(t\mathsf{L}) = \mathbf{I}$. -/
theorem exp_neg_smul_mul_exp_smul {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    NormedSpace.exp ((-t) • L) * NormedSpace.exp (t • L) = 1 := by
  have hcomm : Commute ((-t) • L) (t • L) := ((Commute.refl L).smul_left (-t)).smul_right t
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, neg_add_cancel, zero_smul,
    NormedSpace.exp_zero]
/-- Orthogonality and time-reversal symmetry of free skew evolution $\exp(t\mathsf{L})$. -/
theorem transpose_exp_smul_mul_self_of_skew {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ}
    (hL : Lᵀ = -L) (t : ℝ) : (NormedSpace.exp (t • L))ᵀ = NormedSpace.exp ((-t) • L) ∧
      (NormedSpace.exp (t • L))ᵀ * NormedSpace.exp (t • L) = 1 := by
  have htr : (NormedSpace.exp (t • L))ᵀ = NormedSpace.exp ((-t) • L) := by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, hL, smul_neg, neg_smul]
  exact ⟨htr, htr ▸ exp_neg_smul_mul_exp_smul L t⟩
/-- Euclidean inner-product and norm conservation under $\exp(t\mathsf{L})$ for both parities. -/
theorem dotProduct_exp_smul_mulVec_of_skew {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ}
    (hL : Lᵀ = -L) (t : ℝ) (p₀ q₀ : Fin N → ℝ) :
    dotProduct (NormedSpace.exp (t • L) *ᵥ p₀) (NormedSpace.exp (t • L) *ᵥ q₀) =
      dotProduct p₀ q₀ := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    (transpose_exp_smul_mul_self_of_skew hL t).2, Matrix.one_mulVec]
/-- Time derivative of $t \mapsto \exp(t\mathsf{L})\mathbf{q}_0$. -/
theorem hasDerivAt_exp_smul_mulVec {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ)
    (q₀ : Fin N → ℝ) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L) *ᵥ q₀)
      (L *ᵥ (NormedSpace.exp (t • L) *ᵥ q₀)) t := by
  rw [hasDerivAt_pi]; intro i
  open scoped Matrix.Norms.Operator in
  let φc : Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ (M *ᵥ q₀) i, map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec],
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec] }
  open scoped Matrix.Norms.Operator in
  have h := φc.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' L t)
  change HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • L) *ᵥ q₀) i)
    (((L * NormedSpace.exp (t • L)) *ᵥ q₀) i) t at h
  rwa [← Matrix.mulVec_mulVec] at h
private theorem eq_zero_of_hasDerivAt_skew {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ} (hL : Lᵀ = -L)
    {δ : ℝ → Fin N → ℝ} (hδ0 : δ 0 = 0) (hδ : ∀ t, HasDerivAt δ (L *ᵥ δ t) t) (t : ℝ) :
    δ t = 0 := by
  let E : ℝ → ℝ := fun s ↦ ∑ i : Fin N, δ s i * δ s i
  have hE_deriv (s : ℝ) : HasDerivAt E 0 s := by
    have hc (i : Fin N) := hasDerivAt_pi.mp (hδ s) i
    have hsum : HasDerivAt E (∑ i : Fin N, ((L *ᵥ δ s) i * δ s i + δ s i * (L *ᵥ δ s) i)) s :=
      HasDerivAt.fun_sum fun i _ ↦ (hc i).mul (hc i)
    have hskew0 := dotProduct_mulVec_self_eq_zero_of_skew hL (δ s); simp only [dotProduct] at hskew0
    have h2 (i : Fin N) : (L *ᵥ δ s) i * δ s i + δ s i * (L *ᵥ δ s) i =
        2 * (δ s i * (L *ᵥ δ s) i) := by ring
    have hzero : (∑ i : Fin N, ((L *ᵥ δ s) i * δ s i + δ s i * (L *ᵥ δ s) i)) = 0 := by
      simp_rw [h2, ← Finset.mul_sum, hskew0, mul_zero]
    rwa [hzero] at hsum
  have hEt : ∑ i : Fin N, δ t i * δ t i = 0 := by
    simpa [E, hδ0] using is_const_of_deriv_eq_zero (fun s ↦ (hE_deriv s).differentiableAt)
      (fun s ↦ (hE_deriv s).deriv) t 0
  ext i; exact mul_self_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (δ t j)).mp hEt i
      (Finset.mem_univ i)
/-- Shifted equilibrium $\mathbf{q}_{\mathrm{eq}} = -\mathsf{L}^{-1}\mathbf{f}_0$ under forcing. -/
noncomputable def stableEquilibrium {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ)
    (f₀ : Fin N → ℝ) : Fin N → ℝ := -(L⁻¹ *ᵥ f₀)
theorem stableEquilibrium_def {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (f₀ : Fin N → ℝ) :
    stableEquilibrium L f₀ = -(L⁻¹ *ᵥ f₀) := by rfl
@[simp] theorem stableEquilibrium_apply {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (f₀ : Fin N → ℝ)
    (i : Fin N) : stableEquilibrium L f₀ i = -((L⁻¹ *ᵥ f₀) i) := by rfl
/-- Driven Stable Layer trajectory under constant forcing $\mathbf{f}_0$. -/
noncomputable def stableForcedOrbit {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ)
    (q₀ f₀ : Fin N → ℝ) (t : ℝ) : Fin N → ℝ :=
  stableEquilibrium L f₀ + NormedSpace.exp (t • L) *ᵥ (q₀ - stableEquilibrium L f₀)
theorem stableForcedOrbit_def {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (q₀ f₀ : Fin N → ℝ) (t : ℝ) :
    stableForcedOrbit L q₀ f₀ t =
      stableEquilibrium L f₀ + NormedSpace.exp (t • L) *ᵥ (q₀ - stableEquilibrium L f₀) := by rfl
@[simp] theorem stableForcedOrbit_zero {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (q₀ f₀ : Fin N → ℝ) :
    stableForcedOrbit L q₀ f₀ 0 = q₀ := by simp [stableForcedOrbit]
/-- Stable Layer forced confinement: $\mathbf{q}_{\mathrm{eq}}$ is the unique equilibrium and
`stableForcedOrbit` is the unique global solution, confined to a sphere around it. -/
theorem stable_layer_forced_confinement {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ}
    (hL : Lᵀ = -L) (hUnit : IsUnit L) (q₀ f₀ : Fin N → ℝ) :
    (∀ q : Fin N → ℝ, L *ᵥ q + f₀ = 0 ↔ q = stableEquilibrium L f₀) ∧
      (∀ t : ℝ, HasDerivAt (stableForcedOrbit L q₀ f₀)
        (L *ᵥ stableForcedOrbit L q₀ f₀ t + f₀) t) ∧
      (∀ q : ℝ → Fin N → ℝ, q 0 = q₀ → (∀ t : ℝ, HasDerivAt q (L *ᵥ q t + f₀) t) →
        ∀ t : ℝ, q t = stableForcedOrbit L q₀ f₀ t) ∧
      ∀ t : ℝ, dotProduct (stableForcedOrbit L q₀ f₀ t - stableEquilibrium L f₀)
          (stableForcedOrbit L q₀ f₀ t - stableEquilibrium L f₀) =
        dotProduct (q₀ - stableEquilibrium L f₀) (q₀ - stableEquilibrium L f₀) := by
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hUnit
  have heq_mul : L *ᵥ stableEquilibrium L f₀ = -f₀ := by
    rw [stableEquilibrium_def, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv L hdet, Matrix.one_mulVec]
  have hsol (s : ℝ) : HasDerivAt (stableForcedOrbit L q₀ f₀)
      (L *ᵥ stableForcedOrbit L q₀ f₀ s + f₀) s := by
    have hd := (hasDerivAt_const s (stableEquilibrium L f₀)).add
      (hasDerivAt_exp_smul_mulVec L (q₀ - stableEquilibrium L f₀) s)
    rwa [zero_add, show L *ᵥ (NormedSpace.exp (s • L) *ᵥ (q₀ - stableEquilibrium L f₀)) =
        L *ᵥ stableForcedOrbit L q₀ f₀ s + f₀ by
      rw [stableForcedOrbit_def, Matrix.mulVec_add, heq_mul, neg_add_eq_sub, sub_add_cancel]] at hd
  refine ⟨fun q ↦ ⟨fun hq ↦ ?_, fun hq ↦ by rw [hq, heq_mul, neg_add_cancel]⟩,
    hsol, fun q hq0 hq t ↦ ?_, fun t ↦ ?_⟩
  · have h2 := congrArg (L⁻¹ *ᵥ ·) (eq_neg_of_add_eq_zero_left hq)
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hdet, Matrix.one_mulVec,
      Matrix.mulVec_neg] at h2
  · refine sub_eq_zero.mp <| eq_zero_of_hasDerivAt_skew (δ := fun s ↦
      q s - stableForcedOrbit L q₀ f₀ s) hL (by simp [hq0]) (fun s ↦ ?_) t
    have hs := (hq s).sub (hsol s); rwa [add_sub_add_right_eq_sub, ← Matrix.mulVec_sub] at hs
  · rw [stableForcedOrbit_def, add_sub_cancel_left]
    exact dotProduct_exp_smul_mulVec_of_skew hL t _ _
/-- Along $\mathbf{v}_0 \in \ker \mathsf{L}$, forced trajectories satisfy
$\mathbf{v}_0^T \mathbf{q}(t) = \mathbf{v}_0^T \mathbf{q}_0 + (\mathbf{v}_0^T \mathbf{f}_0) t$. -/
theorem dotProduct_nullVec_forced_trajectory_of_skew {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ}
    (hL : Lᵀ = -L) {v₀ q₀ f₀ : Fin N → ℝ} (hv₀ : L *ᵥ v₀ = 0)
    {q : ℝ → Fin N → ℝ} (hq0 : q 0 = q₀) (hq : ∀ t, HasDerivAt q (L *ᵥ q t + f₀) t) (t : ℝ) :
    dotProduct v₀ (q t) = dotProduct v₀ q₀ + dotProduct v₀ f₀ * t := by
  let g : ℝ → ℝ := fun s ↦ dotProduct v₀ (q s) - dotProduct v₀ f₀ * s
  have hg_deriv (s : ℝ) : HasDerivAt g 0 s := by
    have hdot : HasDerivAt (fun u ↦ dotProduct v₀ (q u)) (dotProduct v₀ (L *ᵥ q s + f₀)) s :=
      HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp (hq s) i).const_mul (v₀ i)
    have hsub := hdot.sub ((hasDerivAt_id s).const_mul (dotProduct v₀ f₀))
    have hnull : dotProduct v₀ (L *ᵥ q s) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        mulVec_transpose_eq_zero_of_skew hL hv₀, zero_dotProduct]
    rwa [dotProduct_add, hnull, zero_add, mul_one, sub_self] at hsub
  have hgt : dotProduct v₀ (q t) - dotProduct v₀ f₀ * t = dotProduct v₀ q₀ := by
    simpa [g, hq0] using is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  linarith
/-- Gateway Layer unbounded forced response: for odd $N$, some $\mathbf{v}_0 \ne \mathbf{0}$ in
$\ker \mathsf{L}$ admits no equilibrium and drives all orbits unboundedly along $\mathbf{v}_0$. -/
theorem gateway_unbounded_forced_response_of_odd {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ}
    (hL : Lᵀ = -L) (hN : Odd N) (q₀ : Fin N → ℝ) :
    ∃ v₀ : Fin N → ℝ, v₀ ≠ 0 ∧ L *ᵥ v₀ = 0 ∧ (∀ q : Fin N → ℝ, L *ᵥ q + v₀ ≠ 0) ∧
      (∃ q : ℝ → Fin N → ℝ, q 0 = q₀ ∧ ∀ t : ℝ, HasDerivAt q (L *ᵥ q t + v₀) t) ∧
      ∀ (q : ℝ → Fin N → ℝ), q 0 = q₀ → (∀ t : ℝ, HasDerivAt q (L *ᵥ q t + v₀) t) →
        (∀ t : ℝ, dotProduct v₀ (q t) = dotProduct v₀ q₀ + dotProduct v₀ v₀ * t) ∧
        ∀ B : ℝ, ∃ t : ℝ, B < dotProduct v₀ (q t) := by
  obtain ⟨v₀, hv₀_ne, hv₀_ker, hv₀T_ker⟩ := exists_nullVec_of_skew_of_odd hL hN
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv₀_ne
  have hv₀_pos : 0 < dotProduct v₀ v₀ := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v₀ i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  refine ⟨v₀, hv₀_ne, hv₀_ker, fun q hq ↦ ?_,
    ⟨fun t ↦ NormedSpace.exp (t • L) *ᵥ q₀ + t • v₀, by simp, fun t ↦ ?_⟩, fun q hq0 hq ↦ ?_⟩
  · have hdot := congrArg (dotProduct v₀) hq
    rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hv₀T_ker,
      zero_dotProduct, zero_add, dotProduct_zero] at hdot; linarith
  · have hd := (hasDerivAt_exp_smul_mulVec L q₀ t).add ((hasDerivAt_id t).smul_const v₀)
    rwa [one_smul, show L *ᵥ (NormedSpace.exp (t • L) *ᵥ q₀) + v₀ =
        L *ᵥ (NormedSpace.exp (t • L) *ᵥ q₀ + t • v₀) + v₀ by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv₀_ker, smul_zero, add_zero]] at hd
  · have hlin := fun t ↦ dotProduct_nullVec_forced_trajectory_of_skew hL hv₀_ker hq0 hq t
    refine ⟨hlin, fun B ↦ ⟨(|B - dotProduct v₀ q₀| + 1) / dotProduct v₀ v₀, ?_⟩⟩
    rw [hlin, mul_div_cancel₀ _ (ne_of_gt hv₀_pos)]; linarith [le_abs_self (B - dotProduct v₀ q₀)]

/-! ### 4. Undrained 1-D Biot Poromechanics Example -/

/-- Skew-symmetric $2 \times 2$ undrained Biot operator with coupling $L_{VM} = b \sqrt{m_f}$. -/
noncomputable def biotMatrix (b m_f : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  uniformSkewChain 2 (b * Real.sqrt m_f)
theorem biotMatrix_def (b m_f : ℝ) :
    biotMatrix b m_f = uniformSkewChain 2 (b * Real.sqrt m_f) := by rfl
@[simp] theorem biotMatrix_apply (b m_f : ℝ) (i j : Fin 2) : biotMatrix b m_f i j =
    if (i : ℕ) = j then 0 else if (i : ℕ) + 1 = j then b * Real.sqrt m_f
    else if (i : ℕ) = (j : ℕ) + 1 then -(b * Real.sqrt m_f) else 0 := by
  rw [biotMatrix_def, uniformSkewChain_apply]
/-- Explicit $2 \times 2$ matrix presentation of `biotMatrix b m_f`. -/
theorem biotMatrix_eq_of (b m_f : ℝ) :
    biotMatrix b m_f = Matrix.of ![![0, b * Real.sqrt m_f], ![-(b * Real.sqrt m_f), 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem transpose_biotMatrix (b m_f : ℝ) : (biotMatrix b m_f)ᵀ = -biotMatrix b m_f := by
  rw [biotMatrix_def]; exact transpose_uniformSkewChain 2 (b * Real.sqrt m_f)
/-- For $m_f \ge 0$, the determinant of `biotMatrix b m_f` equals $b^2 m_f$. -/
theorem det_biotMatrix {b m_f : ℝ} (hm : 0 ≤ m_f) : (biotMatrix b m_f).det = b ^ 2 * m_f := by
  rw [biotMatrix_def, (det_uniformSkewChain_odd_and_even 1 (b * Real.sqrt m_f)).2, mul_pow,
    Real.sq_sqrt hm]
/-- Complex charpoly $X^2 + (b\sqrt{m_f})^2$ and roots $\pm i b\sqrt{m_f}$ of `biotMatrix`. -/
theorem charpoly_biotMatrix_complex_and_roots (b m_f : ℝ) :
    ((biotMatrix b m_f).map (algebraMap ℝ ℂ)).charpoly =
        Polynomial.X ^ 2 + Polynomial.C (((b * Real.sqrt m_f : ℝ) : ℂ) ^ 2) ∧
      ∀ μ : ℂ, ((biotMatrix b m_f).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ ↔
        μ = Complex.I * (b * Real.sqrt m_f : ℝ) ∨ μ = -(Complex.I * (b * Real.sqrt m_f : ℝ)) := by
  let ω : ℂ := (b * Real.sqrt m_f : ℝ)
  let Bc : Matrix (Fin 2) (Fin 2) ℂ := (biotMatrix b m_f).map (algebraMap ℝ ℂ)
  have htr : Bc.trace = 0 := by simp [Bc, Matrix.trace_fin_two]
  have hdet : Bc.det = ω ^ 2 := by simp [Bc, ω, Matrix.det_fin_two]; ring
  have hcp : Bc.charpoly = Polynomial.X ^ 2 + Polynomial.C (ω ^ 2) := by
    rw [Matrix.charpoly_fin_two, htr, hdet, map_zero, zero_mul, sub_zero]
  refine ⟨hcp, fun μ ↦ ?_⟩
  rw [Polynomial.IsRoot.def, hcp, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, show μ ^ 2 + ω ^ 2 = (μ - Complex.I * ω) * (μ + Complex.I * ω) by
      linear_combination ω ^ 2 * Complex.I_sq, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
/-- Explicit closed symplectic trajectory $(q_V(t), q_M(t))$ of the undrained 1-D Biot system. -/
noncomputable def biotOrbit (b m_f : ℝ) (q₀ : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ![q₀ 0 * Real.cos (b * Real.sqrt m_f * t) + q₀ 1 * Real.sin (b * Real.sqrt m_f * t),
    -q₀ 0 * Real.sin (b * Real.sqrt m_f * t) + q₀ 1 * Real.cos (b * Real.sqrt m_f * t)]
theorem biotOrbit_def (b m_f : ℝ) (q₀ : Fin 2 → ℝ) (t : ℝ) : biotOrbit b m_f q₀ t =
    ![q₀ 0 * Real.cos (b * Real.sqrt m_f * t) + q₀ 1 * Real.sin (b * Real.sqrt m_f * t),
      -q₀ 0 * Real.sin (b * Real.sqrt m_f * t) + q₀ 1 * Real.cos (b * Real.sqrt m_f * t)] := by rfl
@[simp] theorem biotOrbit_zero (b m_f : ℝ) (q₀ : Fin 2 → ℝ) : biotOrbit b m_f q₀ 0 = q₀ := by
  ext i; fin_cases i <;> simp [biotOrbit]
/-- `biotOrbit` equals $\exp(t\,\mathsf{L}_{\mathrm{Biot}})\mathbf{q}_0$, solves
$\dot{\mathbf{q}} = \mathsf{L}_{\mathrm{Biot}}\mathbf{q}$, and preserves energy and area. -/
theorem biotOrbit_dynamics_and_symplectic_invariance (b m_f : ℝ) (p₀ q₀ : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (biotOrbit b m_f q₀) (biotMatrix b m_f *ᵥ biotOrbit b m_f q₀ t) t ∧
      biotOrbit b m_f q₀ t = NormedSpace.exp (t • biotMatrix b m_f) *ᵥ q₀ ∧
      dotProduct (biotOrbit b m_f q₀ t) (biotOrbit b m_f q₀ t) = dotProduct q₀ q₀ ∧
      (biotOrbit b m_f p₀ t 0 * biotOrbit b m_f q₀ t 1 -
        biotOrbit b m_f p₀ t 1 * biotOrbit b m_f q₀ t 0 = p₀ 0 * q₀ 1 - p₀ 1 * q₀ 0) := by
  let ω := b * Real.sqrt m_f
  have hderiv (s : ℝ) :
      HasDerivAt (biotOrbit b m_f q₀) (biotMatrix b m_f *ᵥ biotOrbit b m_f q₀ s) s := by
    rw [hasDerivAt_pi]; intro i
    have hlin : HasDerivAt (fun u : ℝ ↦ ω * u) ω s := by simpa using (hasDerivAt_id s).const_mul ω
    have hcos := (Real.hasDerivAt_cos (ω * s)).comp s hlin
    have hsin := (Real.hasDerivAt_sin (ω * s)).comp s hlin
    fin_cases i
    · have hv0 : q₀ 0 * (-Real.sin (ω * s) * ω) + q₀ 1 * (Real.cos (ω * s) * ω) =
          (biotMatrix b m_f *ᵥ biotOrbit b m_f q₀ s) 0 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, biotMatrix_apply,
          biotOrbit_def, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num; ring
      exact hv0 ▸ ((hcos.const_mul (q₀ 0)).add (hsin.const_mul (q₀ 1)))
    · have hv1 : -q₀ 0 * (Real.cos (ω * s) * ω) + q₀ 1 * (-Real.sin (ω * s) * ω) =
          (biotMatrix b m_f *ᵥ biotOrbit b m_f q₀ s) 1 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, biotMatrix_apply,
          biotOrbit_def, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num; ring
      exact hv1 ▸ ((hsin.const_mul (-q₀ 0)).add (hcos.const_mul (q₀ 1)))
  have hexp : biotOrbit b m_f q₀ t = NormedSpace.exp (t • biotMatrix b m_f) *ᵥ q₀ := by
    refine sub_eq_zero.mp <| eq_zero_of_hasDerivAt_skew (δ := fun s ↦
      biotOrbit b m_f q₀ s - NormedSpace.exp (s • biotMatrix b m_f) *ᵥ q₀)
      (transpose_biotMatrix b m_f) (by simp) (fun s ↦ ?_) t
    have hs := (hderiv s).sub (hasDerivAt_exp_smul_mulVec (biotMatrix b m_f) q₀ s)
    rwa [← Matrix.mulVec_sub] at hs
  refine ⟨hderiv t, hexp, ?_, ?_⟩
  · rw [hexp]; exact dotProduct_exp_smul_mulVec_of_skew (transpose_biotMatrix b m_f) t q₀ q₀
  · simp only [biotOrbit_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (p₀ 0 * q₀ 1 - p₀ 1 * q₀ 0) * Real.cos_sq_add_sin_sq (ω * t)
/-- Period $2\pi / (b\sqrt{m_f})$ and half-period sign reversal of `biotOrbit b m_f q₀`. -/
theorem periodic_biotOrbit {b m_f : ℝ} (hb : b ≠ 0) (hm : 0 < m_f) (q₀ : Fin 2 → ℝ) :
    Function.Periodic (biotOrbit b m_f q₀) (2 * Real.pi / (b * Real.sqrt m_f)) ∧
      ∀ t : ℝ, biotOrbit b m_f q₀ (t + Real.pi / (b * Real.sqrt m_f)) = -biotOrbit b m_f q₀ t := by
  have hω : b * Real.sqrt m_f ≠ 0 := mul_ne_zero hb (ne_of_gt (Real.sqrt_pos.mpr hm))
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have harg : (b * Real.sqrt m_f) * (t + 2 * Real.pi / (b * Real.sqrt m_f)) =
        (b * Real.sqrt m_f) * t + 2 * Real.pi := by rw [mul_add, mul_div_cancel₀ _ hω]
    ext i; fin_cases i <;> simp [biotOrbit_def, harg, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have harg : (b * Real.sqrt m_f) * (t + Real.pi / (b * Real.sqrt m_f)) =
        (b * Real.sqrt m_f) * t + Real.pi := by rw [mul_add, mul_div_cancel₀ _ hω]
    ext i; fin_cases i
    · simp only [biotOrbit_def, harg, Real.cos_add_pi, Real.sin_add_pi, Pi.neg_apply,
        Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; ring
    · simp only [biotOrbit_def, harg, Real.cos_add_pi, Real.sin_add_pi, Pi.neg_apply,
        Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]; ring

end Papers.arxiv_2607_18995
