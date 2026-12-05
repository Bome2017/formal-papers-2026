module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Dogon and Thomas Vidick,
   "Polynomial Hilbert-Schmidt stability of the lamplighter group",
   arXiv:2607.20135 (v1), https://arxiv.org/abs/2607.20135.
   Original paper copyright (c) 2026 Alon Dogon and Thomas Vidick, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2607_20135.GroupStability
public import Papers.arxiv_2607_20135.LamplighterRep
public import Papers.arxiv_2607_20135.MainStability

/-!
# Polynomial Stability Rate and Stability Radius of the Lamplighter Group

Deduction of polynomial lower bounds on the $r$-stability rate and polynomial upper bounds on the
stability radius growth of the lamplighter group $\Gamma = \mathbb{Z}/2 \wr \mathbb{Z}$
(`SimpleGraph.LamplighterGroup`) from `MainStability`, following Alon Dogon and Thomas Vidick,
*Polynomial Hilbert–Schmidt stability of the lamplighter group*, `arXiv:2607.20135v1`, proved under
standard Lean axioms.

## Main declarations

- `LinearMap.exists_selfAdjoint_involution_two_mul_hsNorm_sq_le`,
  `Matrix.exists_selfAdjoint_involution_two_mul_hsNorm_sq_le`: sharp rounding of a unitary
  $U$ relative to a unitary approximation $W$ of $1$ and $U^2$, giving
  $2 \|U - A\|_{\mathrm{HS}}^2 \le \|W - 1\|_{\mathrm{HS}}^2 + \|W - U^2\|_{\mathrm{HS}}^2$.
- `exists_gamma_rep_comm_bound_of_le`, `exists_gamma_rep_comm_bound`: Lemma 7.5
  (`lem:gamma-rep`), converting a partial map $\varphi$ with `localDefect lampStdGen r φ < δ`
  ($r \ge 2$) to $T = \varphi(t)$ and a self-adjoint unitary involution $A$ with
  $\|\varphi(a) - A\|_{\mathrm{HS}} \le \delta$ and $\|[A_i, A_j]\|_{\mathrm{HS}} = O(r \delta)$
  for $|i|, |j| \le (r - 2) / 4$.
- `not_forall_pos_stabilityRate_ge_mul_pow70`: disproof of the unrestricted $\kappa > 0$ rate
  lower bound $c\,\kappa^{70} \le \mathrm{SRate}_\Gamma^{S, r_\kappa}(\kappa)$ in Theorem 1.2
  (since $\mathrm{SRate} \le 2$ everywhere).
- `exists_stabilityRate_lamplighter_ge_pow70_of_le_two`,
  `exists_stabilityRate_lamplighter_ge_min_two_pow70`,
  `exists_stabilityRadius_lamplighter_le_ceil_pow21`,
  `stabilityRadius_lamplighter_coarseGrowth_pow21`,
  `stabilityRadius_coarseGrowth_pow21_of_closure_eq_top`,
  `stabilityRadius_asymptoticLeENat_ceil_pow21_of_closure_eq_top`,
  `stabilityRadius_asymptoticLe_pow21_ge_one_of_closure_eq_top`,
  `isHSStableGroup_lamplighter`, `isHSStableGroup_lamplighter_of_closure_eq_top`,
  `lamplighter_rate_and_radius_bounds`: Theorem 1.2 (`thm:rate-radius-lamplighter`) and its
  asymptotic / coarse-growth / generator-independent consequences.

## Source correspondence

- `main_v1.tex` (`arXiv:2607.20135v1`):
  - Section 7, Lemma 7.5 (`\label{lem:gamma-rep}`, lines 1740–1763):
    `LinearMap.exists_selfAdjoint_involution_two_mul_hsNorm_sq_le`,
    `Matrix.exists_selfAdjoint_involution_two_mul_hsNorm_sq_le`,
    `exists_gamma_rep_comm_bound_of_le`, `exists_gamma_rep_comm_bound`.
  - Section 1, Theorem 1.2 (`\label{thm:rate-radius-lamplighter}`, lines 102–113) & Section 7,
    Proof of Theorem 1.2 (lines 1765–1774): `not_forall_pos_stabilityRate_ge_mul_pow70`,
    `exists_stabilityRate_lamplighter_ge_pow70_of_le_two`,
    `exists_stabilityRate_lamplighter_ge_min_two_pow70`,
    `exists_stabilityRadius_lamplighter_le_ceil_pow21`,
    `stabilityRadius_lamplighter_coarseGrowth_pow21`,
    `stabilityRadius_coarseGrowth_pow21_of_closure_eq_top`,
    `stabilityRadius_asymptoticLeENat_ceil_pow21_of_closure_eq_top`,
    `stabilityRadius_asymptoticLe_pow21_ge_one_of_closure_eq_top`,
    `isHSStableGroup_lamplighter`, `isHSStableGroup_lamplighter_of_closure_eq_top`,
    `lamplighter_rate_and_radius_bounds`.
-/

public section

namespace Papers.arxiv_2607_20135

open scoped InnerProductSpace ComplexOrder ComplexConjugate _root_.Matrix

/-! ### 1. Sharp Two-Sided Involution Rounding and `lem:gamma-rep` -/

section GammaRep

private lemma norm_apply_of_mem_unitary' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {U : H →ₗ[ℂ] H}
    (hU : U ∈ unitary (H →ₗ[ℂ] H)) (x : H) : ‖U x‖ = ‖x‖ := by
  have hsq : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ H, ← _root_.LinearMap.adjoint_inner_right,
      show _root_.LinearMap.adjoint U (U x) = (star U * U) x from rfl,
      Unitary.star_mul_self_of_mem hU, one_apply_eq_self,
      ← @InnerProductSpace.norm_sq_eq_re_inner ℂ H]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma pointwise_circle_round_ineq (μ : Circle) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    let s : ℂ := if 0 ≤ (μ : ℂ).re then 1 else -1
    2 * ‖(μ : ℂ) - s‖ ^ 2 ≤ (2 - 2 * w.re) + (2 - 2 * (star ((μ : ℂ) ^ 2) * w).re) := by
  intro s
  let z : ℂ := (μ : ℂ)
  have hz_sq : z.re * z.re + z.im * z.im = 1 := by
    simpa [z, Complex.normSq_apply] using Circle.normSq_coe μ
  have hnorm_UA : ‖z - s‖ ^ 2 = 2 - 2 * |z.re| := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp only [s]
    split_ifs with hre
    · rw [abs_of_nonneg hre]; simp; nlinarith [hz_sq]
    · rw [abs_of_neg (lt_of_not_ge hre)]; simp; nlinarith [hz_sq]
  let q : ℂ := star z * w
  have hq_norm : ‖q‖ ≤ 1 := by
    dsimp only [q]
    rw [norm_mul, norm_star, show ‖z‖ = 1 from Circle.norm_coe μ, one_mul]
    exact hw
  have hq_re : |q.re| ≤ 1 := (Complex.abs_re_le_norm q).trans hq_norm
  have hz_conj : z * star z = 1 := by
    change z * (starRingEnd ℂ) z = 1
    rw [Complex.mul_conj, show Complex.normSq z = 1 from Circle.normSq_coe μ, Complex.ofReal_one]
  have hw_eq : w = z * q := by
    dsimp only [q]; rw [← mul_assoc, hz_conj, one_mul]
  have hw2_eq : star (z ^ 2) * w = star z * q := by
    dsimp only [q]; rw [star_pow, sq, mul_assoc]
  have hsum_re : w.re + (star (z ^ 2) * w).re = 2 * z.re * q.re := by
    rw [congr_arg Complex.re hw_eq, hw2_eq]
    rw [← Complex.add_re, ← add_mul]
    have hadd : z + star z = ((2 * z.re : ℝ) : ℂ) := by
      change z + (starRingEnd ℂ) z = _; rw [Complex.add_conj]
    rw [hadd, Complex.re_ofReal_mul]
  have hprod_le : z.re * q.re ≤ |z.re| :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hq_re)
  change 2 * ‖z - s‖ ^ 2 ≤ (2 - 2 * w.re) + (2 - 2 * (star (z ^ 2) * w).re)
  linarith

/-- Sharp two-sided involution rounding for linear operators: for any unitary operators `U, W` on
a finite-dimensional complex inner product space `H`, there exists a self-adjoint unitary
involution `A` (`A ∈ unitary`, `IsSelfAdjoint A`, `A ^ 2 = 1`) such that
`2 * LinearMap.hsNorm (U - A) ^ 2 ≤ LinearMap.hsNorm (W - 1) ^ 2 +`
`LinearMap.hsNorm (W - U ^ 2) ^ 2`.
-/
theorem LinearMap.exists_selfAdjoint_involution_two_mul_hsNorm_sq_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {U W : H →ₗ[ℂ] H} (hU : U ∈ unitary (H →ₗ[ℂ] H)) (hW : W ∈ unitary (H →ₗ[ℂ] H)) :
    ∃ A ∈ unitary (H →ₗ[ℂ] H), IsSelfAdjoint A ∧ A ^ 2 = 1 ∧
      2 * LinearMap.hsNorm (U - A) ^ 2 ≤
        LinearMap.hsNorm (W - 1) ^ 2 + LinearMap.hsNorm (W - U ^ 2) ^ 2 := by
  obtain ⟨b, μ, hb⟩ := LinearMap.exists_orthonormalBasis_eigenvector_of_mem_unitary hU
  let s : Fin (Module.finrank ℂ H) → ℂ := fun k ↦ if 0 ≤ (μ k : ℂ).re then 1 else -1
  let D : Matrix (Fin (Module.finrank ℂ H)) (Fin (Module.finrank ℂ H)) ℂ := _root_.Matrix.diagonal s
  let Φ := _root_.LinearMap.toMatrixOrthonormal b
  let A : H →ₗ[ℂ] H := Φ.symm D
  have hD_sa : IsSelfAdjoint D := by
    rw [IsSelfAdjoint, _root_.Matrix.star_eq_conjTranspose, _root_.Matrix.diagonal_conjTranspose]
    exact congr_arg _root_.Matrix.diagonal
      (funext fun k ↦ by dsimp [s]; split_ifs <;> simp)
  have hD_sq : D * D = 1 := by
    rw [_root_.Matrix.diagonal_mul_diagonal, ← _root_.Matrix.diagonal_one]
    exact congr_arg _root_.Matrix.diagonal
      (funext fun k ↦ by dsimp [s]; split_ifs <;> norm_num)
  have hA_sa : IsSelfAdjoint A := by
    rw [IsSelfAdjoint, ← map_star]; exact congr_arg Φ.symm hD_sa.star_eq
  have hA_sq : A ^ 2 = 1 := by rw [sq, ← map_mul, hD_sq, map_one]
  have hA_u : A ∈ unitary (H →ₗ[ℂ] H) := by
    rw [Unitary.mem_iff, hA_sa.star_eq, ← sq]; exact ⟨hA_sq, hA_sq⟩
  refine ⟨A, hA_u, hA_sa, hA_sq, ?_⟩
  have hAb (k : Fin (Module.finrank ℂ H)) : A (b k) = s k • b k := by
    have hmat : _root_.LinearMap.toMatrix b.toBasis b.toBasis A = D := Φ.apply_symm_apply D
    have htoLin : A = _root_.Matrix.toLin b.toBasis b.toBasis D := by
      rw [← hmat, _root_.Matrix.toLin_toMatrix]
    rw [htoLin, ← b.coe_toBasis, _root_.Matrix.toLin_self]; simp [D, _root_.Matrix.diagonal]
  rw [LinearMap.hsNorm_sq_eq_sum_norm_apply_sq b (U - A),
    LinearMap.hsNorm_sq_eq_sum_norm_apply_sq b (W - 1),
    LinearMap.hsNorm_sq_eq_sum_norm_apply_sq b (W - U ^ 2),
    ← mul_add, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hbk : ‖b k‖ = 1 := b.orthonormal.1 k
  have hWb : ‖W (b k)‖ = 1 := (norm_apply_of_mem_unitary' hW (b k)).trans hbk
  have hUA : ‖(U - A) (b k)‖ ^ 2 = ‖(μ k : ℂ) - s k‖ ^ 2 := by
    rw [_root_.LinearMap.sub_apply, hb k, hAb k, ← sub_smul, norm_smul, hbk, mul_one]
  have hW1 : ‖(W - 1) (b k)‖ ^ 2 = 2 - 2 * (⟪b k, W (b k)⟫_ℂ).re := by
    rw [_root_.LinearMap.sub_apply, one_apply_eq_self,
      @norm_sub_sq ℂ H _ _ _ (W (b k)) (b k), hWb, hbk, one_pow]
    have hre : RCLike.re ⟪W (b k), b k⟫_ℂ = (⟪b k, W (b k)⟫_ℂ).re := by
      simpa using (@inner_re_symm ℂ H _ _ _ (W (b k)) (b k))
    rw [hre]; ring
  have hU2b : (U ^ 2) (b k) = ((μ k : ℂ) ^ 2) • b k := by
    rw [sq, mul_apply_eq_comp, hb k, map_smul, hb k, smul_smul, ← sq]
  have hWU2 : ‖(W - U ^ 2) (b k)‖ ^ 2 =
      2 - 2 * (star ((μ k : ℂ) ^ 2) * ⟪b k, W (b k)⟫_ℂ).re := by
    rw [_root_.LinearMap.sub_apply, hU2b, @norm_sub_sq ℂ H _ _ _ (W (b k)) (((μ k : ℂ) ^ 2) • b k),
      hWb, norm_smul, norm_pow, Circle.norm_coe, one_pow, one_mul, hbk, one_pow]
    have hre : RCLike.re ⟪W (b k), ((μ k : ℂ) ^ 2) • b k⟫_ℂ =
        (star ((μ k : ℂ) ^ 2) * ⟪b k, W (b k)⟫_ℂ).re := by
      have hsymm := @inner_re_symm ℂ H _ _ _ (W (b k)) (((μ k : ℂ) ^ 2) • b k)
      change _ = (⟪((μ k : ℂ) ^ 2) • b k, W (b k)⟫_ℂ).re at hsymm
      rw [hsymm, inner_smul_left]; rfl
    rw [hre]; ring
  rw [hUA, hW1, hWU2]
  have hw_le : ‖⟪b k, W (b k)⟫_ℂ‖ ≤ 1 := by
    simpa [hbk, hWb] using norm_inner_le_norm (b k) (W (b k))
  exact pointwise_circle_round_ineq (μ k) ⟪b k, W (b k)⟫_ℂ hw_le

/-- Matrix version of `LinearMap.exists_selfAdjoint_involution_two_mul_hsNorm_sq_le`. -/
theorem Matrix.exists_selfAdjoint_involution_two_mul_hsNorm_sq_le {d : ℕ}
    {U W : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ unitary (Matrix (Fin d) (Fin d) ℂ))
    (hW : W ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) :
    ∃ A ∈ unitary (Matrix (Fin d) (Fin d) ℂ), IsSelfAdjoint A ∧ A ^ 2 = 1 ∧
      2 * Matrix.hsNorm (U - A) ^ 2 ≤
        Matrix.hsNorm (W - 1) ^ 2 + Matrix.hsNorm (W - U ^ 2) ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  let Φ := _root_.LinearMap.toMatrixOrthonormal b
  obtain ⟨A_lin, hA_lin_u, hA_lin_sa, hA_lin_sq, hA_lin_le⟩ :=
    LinearMap.exists_selfAdjoint_involution_two_mul_hsNorm_sq_le
      (Unitary.map_mem Φ.symm hU) (Unitary.map_mem Φ.symm hW)
  refine ⟨Φ A_lin, Unitary.map_mem Φ hA_lin_u, ?_, ?_, ?_⟩
  · rw [IsSelfAdjoint, ← map_star]; exact congr_arg Φ hA_lin_sa.star_eq
  · rw [← map_pow, hA_lin_sq, map_one]
  · have h1 : Matrix.hsNorm (U - Φ A_lin) = LinearMap.hsNorm (Φ.symm U - A_lin) := by
      rw [← LinearMap.hsNorm_toMatrix b (Φ.symm U - A_lin), map_sub]
      change Matrix.hsNorm (U - Φ A_lin) = Matrix.hsNorm (Φ (Φ.symm U) - Φ A_lin)
      rw [Φ.apply_symm_apply]
    have h2 : Matrix.hsNorm (W - 1) = LinearMap.hsNorm (Φ.symm W - 1) := by
      rw [← LinearMap.hsNorm_toMatrix b (Φ.symm W - 1), map_sub]
      change Matrix.hsNorm (W - 1) = Matrix.hsNorm (Φ (Φ.symm W) - Φ 1)
      rw [Φ.apply_symm_apply, map_one]
    have h3 : Matrix.hsNorm (W - U ^ 2) = LinearMap.hsNorm (Φ.symm W - (Φ.symm U) ^ 2) := by
      rw [← LinearMap.hsNorm_toMatrix b (Φ.symm W - (Φ.symm U) ^ 2), map_sub]
      change Matrix.hsNorm (W - U ^ 2) = Matrix.hsNorm (Φ (Φ.symm W) - Φ ((Φ.symm U) ^ 2))
      rw [map_pow, Φ.apply_symm_apply, Φ.apply_symm_apply]
    rw [h1, h2, h3]; exact hA_lin_le

private lemma hsNorm_sub_comm' {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.hsNorm (A - B) = Matrix.hsNorm (B - A) := by
  rw [← Matrix.hsNorm_neg (B - A), neg_sub]

private lemma hsNorm_unitary_mul_sub_mul_le' {d : ℕ}
    (u u' v v' : unitary (Matrix (Fin d) (Fin d) ℂ)) :
    Matrix.hsNorm ((u * v).1 - (u' * v').1) ≤
      Matrix.hsNorm (u.1 - u'.1) + Matrix.hsNorm (v.1 - v'.1) := by
  have hsplit : (u * v).1 - (u' * v').1 = (u.1 - u'.1) * v.1 + u'.1 * (v.1 - v'.1) := by
    change u.1 * v.1 - u'.1 * v'.1 = _; rw [sub_mul, mul_sub]; abel
  rw [hsplit]
  exact (Matrix.hsNorm_add_le _ _).trans (by
    rw [Matrix.hsNorm_mul_right_of_mem_unitary v.2, Matrix.hsNorm_mul_left_of_mem_unitary u'.2])

private lemma hsNorm_unitary_pow_sub_pow_le' {d : ℕ}
    (u v : unitary (Matrix (Fin d) (Fin d) ℂ)) (n : ℕ) :
    Matrix.hsNorm ((u ^ n).1 - (v ^ n).1) ≤ (n : ℝ) * Matrix.hsNorm (u.1 - v.1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Nat.cast_succ, add_mul, one_mul]
    linarith [hsNorm_unitary_mul_sub_mul_le' u v (u ^ n) (v ^ n)]

private lemma hsNorm_unitary_lie_sub_lie_le' {d : ℕ}
    (a a' b b' : unitary (Matrix (Fin d) (Fin d) ℂ)) :
    Matrix.hsNorm (⁅a.1, b.1⁆ - ⁅a'.1, b'.1⁆) ≤
      2 * Matrix.hsNorm (a.1 - a'.1) + 2 * Matrix.hsNorm (b.1 - b'.1) := by
  have hlie : ⁅a.1, b.1⁆ - ⁅a'.1, b'.1⁆ =
      ((a * b).1 - (a' * b').1) - ((b * a).1 - (b' * a').1) := by
    simp only [Ring.lie_def, Submonoid.coe_mul]; abel
  rw [hlie]
  linarith [Matrix.hsNorm_sub_le ((a * b).1 - (a' * b').1) ((b * a).1 - (b' * a').1),
    hsNorm_unitary_mul_sub_mul_le' a a' b b', hsNorm_unitary_mul_sub_mul_le' b b' a a']

private lemma hsNorm_sub_le_add' {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.hsNorm (A - C) ≤ Matrix.hsNorm (A - B) + Matrix.hsNorm (B - C) := by
  simpa [sub_add_sub_cancel] using Matrix.hsNorm_add_le (A - B) (B - C)

private lemma pow_mem_wordBall' {G : Type*} [Group G] [DecidableEq G] {S : Finset G}
    {x : G} (hx : x ∈ Group.wordBall S 1) (n : ℕ) : x ^ n ∈ Group.wordBall S n := by
  induction n with
  | zero => simp [Group.wordBall_zero]
  | succ n ih =>
    rw [pow_succ, Group.wordBall_add]
    exact Finset.mul_mem_mul ih hx

private lemma mem_wordBall_lampGenT_zpow [DecidableEq SimpleGraph.LamplighterGroup] (q : ℤ) :
    lampGenT ^ q ∈ Group.wordBall lampStdGen q.natAbs := by
  have hT1 : lampGenT ∈ Group.wordBall lampStdGen 1 := by
    rw [Group.wordBall_one]; exact Group.subset_symmUnitFinset _ lampGenT_mem_lampStdGen
  have hTinv1 : lampGenT⁻¹ ∈ Group.wordBall lampStdGen 1 := by
    rw [Group.wordBall_one, Group.mem_symmUnitFinset_iff]
    exact Or.inr (Or.inl (by simp))
  rcases Int.eq_nat_or_neg q with ⟨n, rfl | rfl⟩
  · rw [Int.natAbs_natCast, zpow_natCast]
    exact pow_mem_wordBall' hT1 n
  · rw [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_mem_wordBall' hTinv1 n

private lemma hsNorm_map_zpow_lampGenT_sub_le {d r : ℕ}
    (φ : SimpleGraph.LamplighterGroup → unitary (Matrix (Fin d) (Fin d) ℂ)) {q : ℤ}
    (hq : q.natAbs ≤ r) :
    Matrix.hsNorm
        ((φ (lampGenT ^ q)).1 - ((φ lampGenT ^ q : unitary _) : Matrix (Fin d) (Fin d) ℂ)) ≤
      (3 * (q.natAbs : ℝ) + 1) * localDefect lampStdGen r φ := by
  classical
  have hT1 : lampGenT ∈ Group.wordBall lampStdGen 1 := by
    rw [Group.wordBall_one]; exact Group.subset_symmUnitFinset _ lampGenT_mem_lampStdGen
  have hTinv1 : lampGenT⁻¹ ∈ Group.wordBall lampStdGen 1 := by
    rw [Group.wordBall_one, Group.mem_symmUnitFinset_iff]
    exact Or.inr (Or.inl (by simp))
  have hld_nn := localDefect_nonneg lampStdGen r φ
  rcases Int.eq_nat_or_neg q with ⟨n, rfl | rfl⟩
  · rw [Int.natAbs_natCast, zpow_natCast, zpow_natCast]
    have hq' : n ≤ r := by simpa using hq
    refine (hsNorm_map_pow_sub_pow_le_localDefect (r := r) φ hT1 hq').trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hld_nn
  · rw [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    simp_rw [← inv_pow]
    have hq' : n ≤ r := by simpa [Int.natAbs_neg] using hq
    have h1 := hsNorm_map_pow_sub_pow_le_localDefect (r := r) φ hTinv1 hq'
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa using h1
    · have hT_ball : lampGenT ∈ Group.wordBall lampStdGen r :=
        Group.wordBall_mono (by omega : 1 ≤ r) hT1
      have hinv := hsNorm_map_inv_sub_inv_le_localDefect φ hT_ball
      have h2 : Matrix.hsNorm ((φ lampGenT⁻¹ ^ n).1 - (((φ lampGenT)⁻¹ ^ n : unitary _) :
          Matrix (Fin d) (Fin d) ℂ)) ≤ 2 * (n : ℝ) * localDefect lampStdGen r φ :=
        (hsNorm_unitary_pow_sub_pow_le' (φ lampGenT⁻¹) (φ lampGenT)⁻¹ n).trans (by
          have h21 : Matrix.hsNorm ((φ lampGenT⁻¹).1 - ((φ lampGenT)⁻¹).1) ≤
              2 * localDefect lampStdGen r φ := hinv
          calc (n : ℝ) * Matrix.hsNorm ((φ lampGenT⁻¹).1 - ((φ lampGenT)⁻¹).1)
              ≤ (n : ℝ) * (2 * localDefect lampStdGen r φ) :=
                mul_le_mul_of_nonneg_left h21 (Nat.cast_nonneg _)
            _ = 2 * (n : ℝ) * localDefect lampStdGen r φ := by ring)
      have htri := hsNorm_sub_le_add' (φ (lampGenT⁻¹ ^ n)).1 (φ lampGenT⁻¹ ^ n).1
        (((φ lampGenT)⁻¹ ^ n : unitary _) : Matrix (Fin d) (Fin d) ℂ)
      calc Matrix.hsNorm ((φ (lampGenT⁻¹ ^ n)).1 -
              (((φ lampGenT)⁻¹ ^ n : unitary _) : Matrix (Fin d) (Fin d) ℂ))
          ≤ Matrix.hsNorm ((φ (lampGenT⁻¹ ^ n)).1 - (φ lampGenT⁻¹ ^ n).1) +
              Matrix.hsNorm ((φ lampGenT⁻¹ ^ n).1 -
                (((φ lampGenT)⁻¹ ^ n : unitary _) : Matrix (Fin d) (Fin d) ℂ)) := htri
        _ ≤ (n + 1 : ℝ) * localDefect lampStdGen r φ +
              2 * (n : ℝ) * localDefect lampStdGen r φ := add_le_add h1 h2
        _ = (3 * (n : ℝ) + 1) * localDefect lampStdGen r φ := by ring

private lemma hsNorm_lie_comm_approx {d r : ℕ} {δ : ℝ}
    (φ : SimpleGraph.LamplighterGroup → unitary (Matrix (Fin d) (Fin d) ℂ))
    (hφ : localDefect lampStdGen r φ ≤ δ)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA_u : A ∈ unitary (Matrix (Fin d) (Fin d) ℂ))
    (hA_dist : Matrix.hsNorm ((φ lampGenA).1 - A) ≤ δ)
    {i j : ℤ} (hij : 2 * (i - j).natAbs + 2 ≤ r) :
    let uT := φ lampGenT
    let Ai := ((uT ^ (-i) : unitary _) : Matrix (Fin d) (Fin d) ℂ) * A *
      ((uT ^ i : unitary _) : Matrix (Fin d) (Fin d) ℂ)
    let Aj := ((uT ^ (-j) : unitary _) : Matrix (Fin d) (Fin d) ℂ) * A *
      ((uT ^ j : unitary _) : Matrix (Fin d) (Fin d) ℂ)
    Matrix.hsNorm ⁅Ai, Aj⁆ ≤ 7 * (r : ℝ) * δ := by
  classical
  intro uT Ai Aj
  let m : ℤ := j - i
  have hm_eq : m.natAbs = (i - j).natAbs := by rw [← Int.natAbs_neg (i - j), neg_sub]
  have hm_bd : 2 * m.natAbs + 2 ≤ r := by rwa [hm_eq]
  have hr2 : 2 ≤ r := by omega
  let n : ℕ := m.natAbs
  have hnm : n ≤ r := by omega
  let uA : unitary (Matrix (Fin d) (Fin d) ℂ) := ⟨A, hA_u⟩
  let X : unitary (Matrix (Fin d) (Fin d) ℂ) := uT ^ (-m) * uA * uT ^ m
  have hconj : ⁅Ai, Aj⁆ = ((uT ^ (-i) : unitary _) : Matrix (Fin d) (Fin d) ℂ) * ⁅A, X.1⁆ *
      ((uT ^ i : unitary _) : Matrix (Fin d) (Fin d) ℂ) := by
    have huAi : Ai = ((uT ^ (-i) : unitary _) : _) * A * ((uT ^ i : unitary _) : _) := rfl
    have huAj : Aj = ((uT ^ (-i) : unitary _) : _) * X.1 * ((uT ^ i : unitary _) : _) := by
      have hL : uT ^ (-i) * uT ^ (-m) = uT ^ (-j) := by rw [← zpow_add]; congr 1; omega
      have hR : uT ^ m * uT ^ i = uT ^ j := by rw [← zpow_add]; congr 1; omega
      change _ = (((uT ^ (-i) * (uT ^ (-m) * uA * uT ^ m) * uT ^ i : unitary _) :
        Matrix (Fin d) (Fin d) ℂ))
      rw [show uT ^ (-i) * (uT ^ (-m) * uA * uT ^ m) * uT ^ i =
        (uT ^ (-i) * uT ^ (-m)) * uA * (uT ^ m * uT ^ i) by group, hL, hR]; rfl
    have hmul : ((uT ^ i : unitary _) : Matrix (Fin d) (Fin d) ℂ) *
        ((uT ^ (-i) : unitary _) : Matrix (Fin d) (Fin d) ℂ) = 1 := by
      have h1 : uT ^ i * uT ^ (-i) = 1 := by rw [← zpow_add, add_neg_cancel, zpow_zero]
      exact congr_arg Subtype.val h1
    have hLterm : Ai * Aj = ((uT ^ (-i) : unitary _) : Matrix (Fin d) (Fin d) ℂ) * (A * X.1) *
        ((uT ^ i : unitary _) : Matrix (Fin d) (Fin d) ℂ) := by
      calc Ai * Aj
          = ((uT ^ (-i) : unitary _) : _) * A * (((uT ^ i : unitary _) : _) *
              ((uT ^ (-i) : unitary _) : _)) * (X.1 * ((uT ^ i : unitary _) : _)) := by
              simp only [huAi, huAj, mul_assoc]
        _ = _ := by rw [hmul, mul_one]; simp only [mul_assoc]
    have hRterm : Aj * Ai = ((uT ^ (-i) : unitary _) : Matrix (Fin d) (Fin d) ℂ) * (X.1 * A) *
        ((uT ^ i : unitary _) : Matrix (Fin d) (Fin d) ℂ) := by
      calc Aj * Ai
          = ((uT ^ (-i) : unitary _) : _) * X.1 * (((uT ^ i : unitary _) : _) *
              ((uT ^ (-i) : unitary _) : _)) * (A * ((uT ^ i : unitary _) : _)) := by
              simp only [huAi, huAj, mul_assoc]
        _ = _ := by rw [hmul, mul_one]; simp only [mul_assoc]
    simp only [Ring.lie_def, hLterm, hRterm, mul_sub, sub_mul]
  rw [hconj, Matrix.hsNorm_mul_right_of_mem_unitary (uT ^ i).2,
    Matrix.hsNorm_mul_left_of_mem_unitary (uT ^ (-i)).2]
  let c : SimpleGraph.LamplighterGroup := lampGenT ^ (-m) * lampGenA * lampGenT ^ m
  have hA1 : lampGenA ∈ Group.wordBall lampStdGen 1 := by
    rw [Group.wordBall_one]; exact Group.subset_symmUnitFinset _ lampGenA_mem_lampStdGen
  have hAr : lampGenA ∈ Group.wordBall lampStdGen r :=
    Group.wordBall_mono (by omega : 1 ≤ r) hA1
  have hTm : lampGenT ^ m ∈ Group.wordBall lampStdGen n := mem_wordBall_lampGenT_zpow m
  have hTnm : lampGenT ^ (-m) ∈ Group.wordBall lampStdGen n := by
    simpa [Int.natAbs_neg] using mem_wordBall_lampGenT_zpow (-m)
  have hTmr : lampGenT ^ m ∈ Group.wordBall lampStdGen r := Group.wordBall_mono hnm hTm
  have hTnmr : lampGenT ^ (-m) ∈ Group.wordBall lampStdGen r := Group.wordBall_mono hnm hTnm
  have hTA_ball : lampGenT ^ (-m) * lampGenA ∈ Group.wordBall lampStdGen (n + 1) := by
    rw [Group.wordBall_add]; exact Finset.mul_mem_mul hTnm hA1
  have hTA_r : lampGenT ^ (-m) * lampGenA ∈ Group.wordBall lampStdGen r :=
    Group.wordBall_mono (by omega) hTA_ball
  have hc_ball : c ∈ Group.wordBall lampStdGen (2 * n + 1) := by
    rw [show 2 * n + 1 = (n + 1) + n by omega, Group.wordBall_add]
    exact Finset.mul_mem_mul hTA_ball hTm
  have hc_r : c ∈ Group.wordBall lampStdGen r := Group.wordBall_mono (by omega) hc_ball
  have hAc_r : lampGenA * c ∈ Group.wordBall lampStdGen r := by
    refine Group.wordBall_mono (by omega : 1 + (2 * n + 1) ≤ r) ?_
    rw [Group.wordBall_add]; exact Finset.mul_mem_mul hA1 hc_ball
  have hcA_r : c * lampGenA ∈ Group.wordBall lampStdGen r := by
    refine Group.wordBall_mono (by omega : (2 * n + 1) + 1 ≤ r) ?_
    rw [Group.wordBall_add]; exact Finset.mul_mem_mul hc_ball hA1
  have hc_step1 : Matrix.hsNorm ((φ c).1 - (φ (lampGenT ^ (-m) * lampGenA) *
      φ (lampGenT ^ m)).1) ≤ δ :=
    (hsNorm_map_mul_sub_le_localDefect φ hTA_r hTmr hc_r).trans hφ
  have hc_step2 : Matrix.hsNorm ((φ (lampGenT ^ (-m) * lampGenA)).1 -
      (φ (lampGenT ^ (-m)) * φ lampGenA).1) ≤ δ :=
    (hsNorm_map_mul_sub_le_localDefect φ hTnmr hAr hTA_r).trans hφ
  have hTm_est : Matrix.hsNorm ((φ (lampGenT ^ m)).1 - (uT ^ m).1) ≤ (3 * (n : ℝ) + 1) * δ := by
    have h0 := hsNorm_map_zpow_lampGenT_sub_le φ (q := m) hnm
    exact h0.trans (mul_le_mul_of_nonneg_left hφ (by positivity))
  have hTnm_est : Matrix.hsNorm ((φ (lampGenT ^ (-m))).1 - (uT ^ (-m)).1) ≤
      (3 * (n : ℝ) + 1) * δ := by
    have h0 := hsNorm_map_zpow_lampGenT_sub_le φ (q := -m) (by simpa [Int.natAbs_neg] using hnm)
    simpa [n, Int.natAbs_neg] using h0.trans (mul_le_mul_of_nonneg_left hφ (by positivity))
  have hX_diff : Matrix.hsNorm ((φ c).1 - X.1) ≤ (6 * (n : ℝ) + 5) * δ := by
    have h1 := hsNorm_unitary_mul_sub_mul_le'
      (φ (lampGenT ^ (-m))) (uT ^ (-m)) (φ lampGenA) uA
    have h2 := hsNorm_unitary_mul_sub_mul_le'
      (φ (lampGenT ^ (-m) * lampGenA)) (uT ^ (-m) * uA) (φ (lampGenT ^ m)) (uT ^ m)
    have htri := hsNorm_sub_le_add' (φ c).1
      (φ (lampGenT ^ (-m) * lampGenA) * φ (lampGenT ^ m)).1 X.1
    have hsub := hsNorm_sub_le_add' (φ (lampGenT ^ (-m) * lampGenA)).1
      (φ (lampGenT ^ (-m)) * φ lampGenA).1 (uT ^ (-m) * uA).1
    have hmid : Matrix.hsNorm ((φ (lampGenT ^ (-m) * lampGenA)).1 - (uT ^ (-m) * uA).1) ≤
        (3 * (n : ℝ) + 3) * δ := by
      calc Matrix.hsNorm ((φ (lampGenT ^ (-m) * lampGenA)).1 - (uT ^ (-m) * uA).1)
          ≤ Matrix.hsNorm ((φ (lampGenT ^ (-m) * lampGenA)).1 -
              (φ (lampGenT ^ (-m)) * φ lampGenA).1) +
            Matrix.hsNorm ((φ (lampGenT ^ (-m)) * φ lampGenA).1 - (uT ^ (-m) * uA).1) := hsub
        _ ≤ δ + (Matrix.hsNorm ((φ (lampGenT ^ (-m))).1 - (uT ^ (-m)).1) +
              Matrix.hsNorm ((φ lampGenA).1 - uA.1)) := add_le_add hc_step2 h1
        _ ≤ δ + ((3 * (n : ℝ) + 1) * δ + δ) := by gcongr
        _ = (3 * (n : ℝ) + 3) * δ := by ring
    have h2' : Matrix.hsNorm ((φ (lampGenT ^ (-m) * lampGenA) * φ (lampGenT ^ m)).1 - X.1) ≤
        Matrix.hsNorm ((φ (lampGenT ^ (-m) * lampGenA)).1 - (uT ^ (-m) * uA).1) +
          Matrix.hsNorm ((φ (lampGenT ^ m)).1 - (uT ^ m).1) := h2
    calc Matrix.hsNorm ((φ c).1 - X.1)
        ≤ Matrix.hsNorm ((φ c).1 - (φ (lampGenT ^ (-m) * lampGenA) * φ (lampGenT ^ m)).1) +
          Matrix.hsNorm ((φ (lampGenT ^ (-m) * lampGenA) * φ (lampGenT ^ m)).1 - X.1) := htri
      _ ≤ δ + (Matrix.hsNorm ((φ (lampGenT ^ (-m) * lampGenA)).1 - (uT ^ (-m) * uA).1) +
            Matrix.hsNorm ((φ (lampGenT ^ m)).1 - (uT ^ m).1)) := add_le_add hc_step1 h2'
      _ ≤ δ + ((3 * (n : ℝ) + 3) * δ + (3 * (n : ℝ) + 1) * δ) := by gcongr
      _ = (6 * (n : ℝ) + 5) * δ := by ring
  have hcomm_phi : Matrix.hsNorm ⁅(φ lampGenA).1, (φ c).1⁆ ≤ 2 * δ := by
    have hcomm_G : lampGenA * c = c * lampGenA := (commute_lampGenA_inv_conj_zpow m).eq
    have hsplit : ⁅(φ lampGenA).1, (φ c).1⁆ =
        ((φ lampGenA).1 * (φ c).1 - (φ (lampGenA * c)).1) +
          ((φ (c * lampGenA)).1 - (φ c).1 * (φ lampGenA).1) := by
      rw [Ring.lie_def, hcomm_G]; abel
    rw [hsplit]
    have htri := Matrix.hsNorm_add_le
      ((φ lampGenA).1 * (φ c).1 - (φ (lampGenA * c)).1)
      ((φ (c * lampGenA)).1 - (φ c).1 * (φ lampGenA).1)
    have ha1 := (hsNorm_map_mul_sub_le_localDefect φ hAr hc_r hAc_r).trans hφ
    have ha2 := (hsNorm_map_mul_sub_le_localDefect φ hc_r hAr hcA_r).trans hφ
    rw [hsNorm_sub_comm'] at ha1
    linarith
  have hlie_diff := hsNorm_unitary_lie_sub_lie_le' uA (φ lampGenA) X (φ c)
  have htri_lie : Matrix.hsNorm ⁅A, X.1⁆ ≤
      Matrix.hsNorm (⁅A, X.1⁆ - ⁅(φ lampGenA).1, (φ c).1⁆) +
        Matrix.hsNorm ⁅(φ lampGenA).1, (φ c).1⁆ := by
    have h := Matrix.hsNorm_add_le (⁅A, X.1⁆ - ⁅(φ lampGenA).1, (φ c).1⁆)
      ⁅(φ lampGenA).1, (φ c).1⁆
    simpa [sub_add_cancel] using h
  rw [hsNorm_sub_comm' A (φ lampGenA).1, hsNorm_sub_comm' X.1 (φ c).1] at hlie_diff
  have hδ_nn : 0 ≤ δ := (localDefect_nonneg lampStdGen r φ).trans hφ
  have hr_ge : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have h12n : 12 * (n : ℝ) + 14 ≤ 7 * (r : ℝ) := by
    have h2n : 2 * (n : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast hm_bd
    linarith
  have hfinal : Matrix.hsNorm ⁅A, X.1⁆ ≤ (12 * (n : ℝ) + 14) * δ := by
    calc Matrix.hsNorm ⁅A, X.1⁆
        ≤ Matrix.hsNorm (⁅uA.1, X.1⁆ - ⁅(φ lampGenA).1, (φ c).1⁆) +
            Matrix.hsNorm ⁅(φ lampGenA).1, (φ c).1⁆ := htri_lie
      _ ≤ (2 * Matrix.hsNorm ((φ lampGenA).1 - A) + 2 * Matrix.hsNorm ((φ c).1 - X.1)) +
            2 * δ := add_le_add hlie_diff hcomm_phi
      _ ≤ (2 * δ + 2 * ((6 * (n : ℝ) + 5) * δ)) + 2 * δ := by gcongr
      _ = (12 * (n : ℝ) + 14) * δ := by ring
  exact hfinal.trans (mul_le_mul_of_nonneg_right h12n hδ_nn)

/-- Non-strict version of Lemma 7.5 (`lem:gamma-rep`): for `r ≥ 2` and
`φ : SimpleGraph.LamplighterGroup → unitary (Matrix (Fin d) (Fin d) ℂ)` with
`localDefect lampStdGen r φ ≤ δ`, taking `T = (φ lampGenT).1` gives a self-adjoint unitary
involution `A` with `‖φ(a) - A‖_HS ≤ δ` and `‖[A_i, A_j]‖_HS ≤ 7 * r * δ` whenever
`2 * (i - j).natAbs + 2 ≤ r`. -/
theorem exists_gamma_rep_comm_bound_of_le {d r : ℕ} (hr : 2 ≤ r) {δ : ℝ}
    (φ : SimpleGraph.LamplighterGroup → unitary (Matrix (Fin d) (Fin d) ℂ))
    (hφ : localDefect lampStdGen r φ ≤ δ) :
    ∃ A : Matrix (Fin d) (Fin d) ℂ,
      A ∈ unitary (Matrix (Fin d) (Fin d) ℂ) ∧ IsSelfAdjoint A ∧ A ^ 2 = 1 ∧
      Matrix.hsNorm ((φ lampGenA).1 - A) ≤ δ ∧
      ∀ i j : ℤ, 2 * (i - j).natAbs + 2 ≤ r →
        let uT := φ lampGenT
        let Ai := ((uT ^ (-i) : unitary _) : Matrix (Fin d) (Fin d) ℂ) * A *
          ((uT ^ i : unitary _) : Matrix (Fin d) (Fin d) ℂ)
        let Aj := ((uT ^ (-j) : unitary _) : Matrix (Fin d) (Fin d) ℂ) * A *
          ((uT ^ j : unitary _) : Matrix (Fin d) (Fin d) ℂ)
        Matrix.hsNorm ⁅Ai, Aj⁆ ≤ 7 * (r : ℝ) * δ := by
  classical
  have hW1 : Matrix.hsNorm ((φ 1).1 - 1) ≤ δ :=
    (hsNorm_map_one_sub_one_le_localDefect lampStdGen r φ).trans hφ
  have hAr : lampGenA ∈ Group.wordBall lampStdGen r :=
    Group.wordBall_mono (by omega : 1 ≤ r)
      (by rw [Group.wordBall_one]; exact Group.subset_symmUnitFinset _ lampGenA_mem_lampStdGen)
  have h1r : (1 : SimpleGraph.LamplighterGroup) ∈ Group.wordBall lampStdGen r :=
    Group.one_mem_wordBall lampStdGen r
  have hWU2 : Matrix.hsNorm ((φ 1).1 - (φ lampGenA).1 ^ 2) ≤ δ := by
    have hmul := hsNorm_map_mul_sub_le_localDefect φ hAr hAr (by simp [h1r])
    rw [lampGenA_mul_self, ← sq] at hmul
    exact hmul.trans hφ
  obtain ⟨A, hA_u, hA_sa, hA_sq, h2sq⟩ :=
    Matrix.exists_selfAdjoint_involution_two_mul_hsNorm_sq_le (φ lampGenA).2 (φ 1).2
  have hδ_nn : 0 ≤ δ := (localDefect_nonneg lampStdGen r φ).trans hφ
  have hsq1 : Matrix.hsNorm ((φ 1).1 - 1) ^ 2 ≤ δ ^ 2 :=
    pow_le_pow_left₀ (Matrix.hsNorm_nonneg _) hW1 2
  have hsq2 : Matrix.hsNorm ((φ 1).1 - (φ lampGenA).1 ^ 2) ^ 2 ≤ δ ^ 2 :=
    pow_le_pow_left₀ (Matrix.hsNorm_nonneg _) hWU2 2
  have hA_dist : Matrix.hsNorm ((φ lampGenA).1 - A) ≤ δ :=
    le_of_sq_le_sq (by linarith) hδ_nn
  exact ⟨A, hA_u, hA_sa, hA_sq, hA_dist, fun i j hij ↦
    hsNorm_lie_comm_approx φ hφ hA_u hA_dist hij⟩

/-- **Lemma 7.5** (`lem:gamma-rep`): for `r ≥ 2` and any unitary map
`φ : SimpleGraph.LamplighterGroup → unitary (Matrix (Fin d) (Fin d) ℂ)` with
`localDefect lampStdGen r φ < δ`, letting `T = (φ lampGenT).1` there exists a Hermitian unitary
involution `A` with `‖φ(a) - A‖_HS ≤ δ` and `‖[A_i, A_j]‖_HS = O(r δ)` for all `i, j : ℤ`
satisfying `|i|, |j| ≤ (r - 2) / 4`. -/
theorem exists_gamma_rep_comm_bound :
    ∃ C_const : ℝ, 0 < C_const ∧
      ∀ {d r : ℕ} (_ : 2 ≤ r) {δ : ℝ}
        (φ : SimpleGraph.LamplighterGroup → unitary (Matrix (Fin d) (Fin d) ℂ)),
        localDefect lampStdGen r φ < δ →
        ∃ (A T : Matrix (Fin d) (Fin d) ℂ) (_ : T ∈ unitary (Matrix (Fin d) (Fin d) ℂ)),
          T = (φ lampGenT).1 ∧ A ∈ unitary (Matrix (Fin d) (Fin d) ℂ) ∧
          IsSelfAdjoint A ∧ A ^ 2 = 1 ∧ Matrix.hsNorm ((φ lampGenA).1 - A) ≤ δ ∧
          ∀ i j : ℤ, (|i| : ℝ) ≤ ((r : ℝ) - 2) / 4 → (|j| : ℝ) ≤ ((r : ℝ) - 2) / 4 →
            let uT := φ lampGenT
            let Ai := ((uT ^ (-i) : unitary _) : Matrix (Fin d) (Fin d) ℂ) * A *
              ((uT ^ i : unitary _) : Matrix (Fin d) (Fin d) ℂ)
            let Aj := ((uT ^ (-j) : unitary _) : Matrix (Fin d) (Fin d) ℂ) * A *
              ((uT ^ j : unitary _) : Matrix (Fin d) (Fin d) ℂ)
            Matrix.hsNorm ⁅Ai, Aj⁆ ≤ C_const * (r : ℝ) * δ := by
  refine ⟨7, by norm_num, fun {d r} hr {δ} φ hφ ↦ ?_⟩
  obtain ⟨A, hA_u, hA_sa, hA_sq, hA_dist, hcomm⟩ :=
    exists_gamma_rep_comm_bound_of_le hr φ hφ.le
  refine ⟨A, (φ lampGenT).1, (φ lampGenT).2, rfl, hA_u, hA_sa, hA_sq, hA_dist, fun i j hi hj ↦ ?_⟩
  have hreal : 2 * ((i - j).natAbs : ℝ) + 2 ≤ (r : ℝ) := by
    have hij_abs : ((i - j).natAbs : ℝ) ≤ (|i| : ℝ) + (|j| : ℝ) := by
      have h1 : ((i - j).natAbs : ℝ) = ((|i - j| : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.natCast_natAbs]
      rw [h1, Int.cast_abs, Int.cast_sub]
      exact abs_sub (i : ℝ) (j : ℝ)
    linarith
  have hij : 2 * (i - j).natAbs + 2 ≤ r := by exact_mod_cast hreal
  exact hcomm i j hij

end GammaRep

/-! ### 2. Theorem 1.2: Stability Rate, Stability Radius Growth, and Erratum Disproof -/

section LamplighterRateAndRadius

/-- Disproof of the unrestricted `0 < κ` rate lower bound in Theorem 1.2: since
`stabilityRate ≤ 2` everywhere (`stabilityRate_le_two`), there do not exist `C, c > 0` such that
`c * κ ^ 70 ≤ stabilityRate lampStdGen ⌈C * κ ^ (-21 : ℝ)⌉₊ κ` for every `κ > 0`. -/
theorem not_forall_pos_stabilityRate_ge_mul_pow70 :
    ¬ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ κ : ℝ, 0 < κ →
        c * κ ^ 70 ≤ stabilityRate lampStdGen ⌈C * κ ^ (-21 : ℝ)⌉₊ κ := by
  rintro ⟨C, c, _, hc, hbound⟩
  let κ : ℝ := max 1 (3 / c)
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one (le_max_left 1 (3 / c))
  have hκ_ge1 : 1 ≤ κ := le_max_left 1 (3 / c)
  have hκ_ge3c : 3 / c ≤ κ := le_max_right 1 (3 / c)
  have hpow : κ ≤ κ ^ 70 := le_self_pow₀ hκ_ge1 (by omega)
  have h3 : 3 ≤ c * κ ^ 70 := calc
    (3 : ℝ) = c * (3 / c) := by field_simp
    _ ≤ c * κ := mul_le_mul_of_nonneg_left hκ_ge3c hc.le
    _ ≤ c * κ ^ 70 := mul_le_mul_of_nonneg_left hpow hc.le
  linarith [hbound κ hκ_pos, stabilityRate_le_two lampStdGen ⌈C * κ ^ (-21 : ℝ)⌉₊ κ]

private theorem exists_lamplighter_rate_and_radius_constants :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ {κ : ℝ}, 0 < κ → κ ≤ 2 →
        c * κ ^ 70 ≤ stabilityRate lampStdGen ⌈C * κ ^ (-21 : ℝ)⌉₊ κ) ∧
      (∀ {κ : ℝ}, 0 < κ →
        min 2 (c * κ ^ 70) ≤ stabilityRate lampStdGen ⌈C * κ ^ (-21 : ℝ)⌉₊ κ) ∧
      (∀ {t : ℝ}, 0 < t → stabilityRadius lampStdGen t ≤ (⌈C * t ^ 21⌉₊ : ℕ∞)) := by
  obtain ⟨C_m, c_m, hCm, hcm, hmain⟩ :=
    Matrix.exists_commuting_unitary_lamplighter_of_approx_ge
  let C : ℝ := 8 * C_m * (2 : ℝ) ^ 21 + 12 * (2 : ℝ) ^ 21
  have hC_pos : 0 < C := by positivity
  let c : ℝ := min (c_m / (7 * (2 : ℝ) ^ 7 * (C + (2 : ℝ) ^ 21) ^ 3))
    (min (1 / (3 * (2 : ℝ) ^ 69)) (2 / (2 : ℝ) ^ 70))
  have hc_pos : 0 < c := by positivity
  have hrate : ∀ {κ : ℝ}, 0 < κ → κ ≤ 2 →
      c * κ ^ 70 ≤ stabilityRate lampStdGen ⌈C * κ ^ (-21 : ℝ)⌉₊ κ := by
    intro κ hκ hκ2
    let r : ℕ := ⌈C * κ ^ (-21 : ℝ)⌉₊
    let M : ℕ := ⌈C_m * (κ / 2) ^ (-21 : ℝ)⌉₊
    let δ : ℝ := c * κ ^ 70
    have hz_pos : 0 < κ⁻¹ := inv_pos.mpr hκ
    have hz2 : 1 ≤ 2 * κ⁻¹ := by
      linarith [(one_div_le_one_div_of_le hκ hκ2).trans_eq (one_div κ)]
    have hz21 : 1 ≤ (2 : ℝ) ^ 21 * (κ⁻¹) ^ 21 := (one_le_pow₀ hz2).trans_eq (mul_pow _ _ _)
    have h21 : (-21 : ℝ) = -((21 : ℕ) : ℝ) := by norm_num
    have hκ_rpow : κ ^ (-21 : ℝ) = (κ⁻¹) ^ 21 := by
      rw [h21, Real.rpow_neg hκ.le, Real.rpow_natCast, inv_pow]
    have hκ2_rpow : (κ / 2) ^ (-21 : ℝ) = (2 : ℝ) ^ 21 * (κ⁻¹) ^ 21 := by
      rw [h21, Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div,
        div_eq_mul_inv, inv_pow, mul_comm]
    have hM_lt : (M : ℝ) < C_m * (2 : ℝ) ^ 21 * (κ⁻¹) ^ 21 + 1 := by
      have h := Nat.ceil_lt_add_one (a := C_m * (κ / 2) ^ (-21 : ℝ)) (by positivity)
      dsimp only [M]
      rw [hκ2_rpow, ← mul_assoc] at h ⊢
      exact h
    have hr_ge : 8 * (M : ℝ) + 4 ≤ (r : ℝ) := by
      have h1 : 8 * (M : ℝ) + 4 ≤ C * (κ⁻¹) ^ 21 := by
        have h4 : (12 : ℝ) ≤ 12 * ((2 : ℝ) ^ 21 * (κ⁻¹) ^ 21) := by
          have : (12 : ℝ) * 1 ≤ 12 * ((2 : ℝ) ^ 21 * (κ⁻¹) ^ 21) :=
            mul_le_mul_of_nonneg_left hz21 (by norm_num)
          linarith
        dsimp only [C]
        linarith [add_mul (8 * C_m * (2 : ℝ) ^ 21) (12 * (2 : ℝ) ^ 21) ((κ⁻¹) ^ 21)]
      exact h1.trans (hκ_rpow ▸ Nat.le_ceil (C * κ ^ (-21 : ℝ)))
    have hr_ge_nat : 8 * M + 4 ≤ r := by exact_mod_cast hr_ge
    have hM_pos : 1 ≤ M := Nat.ceil_pos.mpr (by positivity)
    have hr_ge2 : 2 ≤ r := by omega
    have hM_le_r : M ≤ r := by omega
    have hr_le : (r : ℝ) ≤ (C + (2 : ℝ) ^ 21) * (κ⁻¹) ^ 21 := by
      have h := (Nat.ceil_lt_add_one (a := C * (κ⁻¹) ^ 21) (by positivity)).le
      have h' : (r : ℝ) ≤ C * (κ⁻¹) ^ 21 + 1 := by
        dsimp only [r]; rw [hκ_rpow]; exact h
      calc (r : ℝ) ≤ C * (κ⁻¹) ^ 21 + 1 := h'
        _ ≤ C * (κ⁻¹) ^ 21 + (2 : ℝ) ^ 21 * (κ⁻¹) ^ 21 := add_le_add_right hz21 _
        _ = (C + (2 : ℝ) ^ 21) * (κ⁻¹) ^ 21 := (add_mul _ _ _).symm
    have hc1 : c ≤ c_m / (7 * (2 : ℝ) ^ 7 * (C + (2 : ℝ) ^ 21) ^ 3) := min_le_left _ _
    have hc2 : c ≤ 1 / (3 * (2 : ℝ) ^ 69) := (min_le_right _ _).trans (min_le_left _ _)
    have hc3 : c ≤ 2 / (2 : ℝ) ^ 70 := (min_le_right _ _).trans (min_le_right _ _)
    have hδ_pos : 0 < δ := by positivity
    have hδ_two : δ ≤ 2 := calc
      c * κ ^ 70 ≤ (2 / (2 : ℝ) ^ 70) * (2 : ℝ) ^ 70 :=
        mul_le_mul hc3 (pow_le_pow_left₀ hκ.le hκ2 70) (by positivity) (by positivity)
      _ = 2 := by ring
    have hδ_third : δ ≤ κ / 3 := calc
      c * κ ^ 70 = (c * κ ^ 69) * κ := by ring
      _ ≤ ((1 / (3 * (2 : ℝ) ^ 69)) * (2 : ℝ) ^ 69) * κ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hc2 (pow_le_pow_left₀ hκ.le hκ2 69) (by positivity) (by positivity)) hκ.le
      _ = κ / 3 := by ring
    have hcomm_eps : 7 * (r : ℝ) * δ ≤ c_m * (κ / 2) ^ 7 / (M : ℝ) ^ 2 := by
      have hMr : (M : ℝ) ≤ (r : ℝ) := by exact_mod_cast hM_le_r
      have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      have hM_pos' : (0 : ℝ) < (M : ℝ) := by positivity
      have hr3 : (r : ℝ) ^ 3 ≤ (C + (2 : ℝ) ^ 21) ^ 3 * (κ⁻¹) ^ 63 := by
        calc (r : ℝ) ^ 3 ≤ ((C + (2 : ℝ) ^ 21) * (κ⁻¹) ^ 21) ^ 3 :=
            pow_le_pow_left₀ hr_pos.le hr_le 3
          _ = (C + (2 : ℝ) ^ 21) ^ 3 * (κ⁻¹) ^ 63 := by ring
      have h7c : 7 * c * (C + (2 : ℝ) ^ 21) ^ 3 ≤ c_m / (2 : ℝ) ^ 7 := by
        have hpos : 0 < 7 * (2 : ℝ) ^ 7 * (C + (2 : ℝ) ^ 21) ^ 3 := by positivity
        have := mul_le_mul_of_nonneg_right hc1 hpos.le
        rw [div_mul_cancel₀ _ hpos.ne'] at this
        linarith
      have hdiv_r : 7 * (r : ℝ) * δ ≤ c_m * (κ / 2) ^ 7 / (r : ℝ) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hr_pos)]
        calc 7 * (r : ℝ) * (c * κ ^ 70) * (r : ℝ) ^ 2
            = 7 * c * (r : ℝ) ^ 3 * κ ^ 70 := by ring
          _ ≤ 7 * c * ((C + (2 : ℝ) ^ 21) ^ 3 * (κ⁻¹) ^ 63) * κ ^ 70 := by
              gcongr
          _ = (7 * c * (C + (2 : ℝ) ^ 21) ^ 3) * κ ^ 7 := by
              have hkne : κ ≠ 0 := hκ.ne'
              field_simp
          _ ≤ (c_m / (2 : ℝ) ^ 7) * κ ^ 7 :=
              mul_le_mul_of_nonneg_right h7c (by positivity)
          _ = c_m * (κ / 2) ^ 7 := by ring
      exact hdiv_r.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hM_pos')
        (pow_le_pow_left₀ hM_pos'.le hMr 2))
    refine le_stabilityRate hδ_pos hδ_two fun d φ hφ ↦ ?_
    obtain ⟨A, hA_u, _, hA_sq, hA_dist, hcomm⟩ :=
      exists_gamma_rep_comm_bound_of_le hr_ge2 φ hφ.le
    let ε : ℝ := c_m * (κ / 2) ^ 7 / (M : ℝ) ^ 2
    have hε_nn : 0 ≤ ε := by positivity
    have hA_sq_err : Matrix.hsNorm (A ^ 2 - 1) ≤ ε := by
      rw [hA_sq, sub_self, Matrix.hsNorm_zero]; exact hε_nn
    have hcomm_ε : ∀ i : ℕ, i ≤ 2 * M → Matrix.hsNorm
        ⁅A, (((φ lampGenT ^ (-(i : ℤ)) : unitary _) : Matrix (Fin d) (Fin d) ℂ)) * A *
          (((φ lampGenT ^ (i : ℤ) : unitary _) : Matrix (Fin d) (Fin d) ℂ))⁆ ≤ ε := by
      intro i hi
      have h0i : 2 * ((0 : ℤ) - (i : ℤ)).natAbs + 2 ≤ r := by
        rw [zero_sub, Int.natAbs_neg, Int.natAbs_natCast]; omega
      have hle := hcomm 0 (i : ℤ) h0i
      simpa using hle.trans hcomm_eps
    obtain ⟨A', hA'_u, T', hT'_u, hA'_sq, hcomm_out, hdistA, hdistT⟩ :=
      hmain (half_pos hκ) le_rfl le_rfl d hA_u (φ lampGenT).2 hA_sq_err hcomm_ε
    let uA' : unitary (Matrix (Fin d) (Fin d) ℂ) := ⟨A', hA'_u⟩
    let uT' : unitary (Matrix (Fin d) (Fin d) ℂ) := ⟨T', hT'_u⟩
    let π : SimpleGraph.LamplighterGroup →* unitary (Matrix (Fin d) (Fin d) ℂ) :=
      lampLift uA' uT' (Subtype.ext hA'_sq) fun n ↦ Subtype.ext (by
        have hc := (hcomm_out (-n)).eq
        simpa [uA', uT', neg_neg] using hc)
    refine (globalDefect_le_repDist lampStdGen φ π).trans_lt ?_
    rw [repDist_lt_iff hκ]
    intro g hg
    rcases mem_lampStdGen_iff.mp hg with rfl | rfl
    · have hπA : (π lampGenA).1 = A' := congr_arg Subtype.val (lampLift_lampGenA _ _ _ _)
      rw [hπA]
      exact (hsNorm_sub_le_add' (φ lampGenA).1 A A').trans_lt (by linarith)
    · have hπT : (π lampGenT).1 = T' := congr_arg Subtype.val (lampLift_lampGenT _ _ _ _)
      rw [hπT]; linarith
  have hmin : ∀ {κ : ℝ}, 0 < κ →
      min 2 (c * κ ^ 70) ≤ stabilityRate lampStdGen ⌈C * κ ^ (-21 : ℝ)⌉₊ κ := by
    intro κ hκ
    rcases le_or_gt κ 2 with hκ2 | hκ2
    · exact (min_le_right _ _).trans (hrate hκ hκ2)
    · rw [stabilityRate_eq_two_of_two_lt _ _ hκ2]; exact min_le_left _ _
  have hrad : ∀ {t : ℝ}, 0 < t → stabilityRadius lampStdGen t ≤ (⌈C * t ^ 21⌉₊ : ℕ∞) := by
    intro t ht
    rcases lt_or_ge t (1 / 2) with ht_half | ht_half
    · rw [stabilityRadius_eq_one_of_lt_half lampStdGen ht ht_half]
      exact Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (by positivity))
    · let κ : ℝ := 1 / t
      have hκ_pos : 0 < κ := one_div_pos.mpr ht
      have hκ2 : κ ≤ 2 := (one_div_le ht (by norm_num)).mpr (by linarith)
      have hpow_eq : κ ^ (-21 : ℝ) = t ^ (21 : ℕ) := by
        dsimp only [κ]
        rw [one_div, show (-21 : ℝ) = -((21 : ℕ) : ℝ) by norm_num, Real.inv_rpow ht.le,
          Real.rpow_neg ht.le, inv_inv, Real.rpow_natCast]
      have hpos_rate : 0 < stabilityRate lampStdGen ⌈C * t ^ 21⌉₊ (1 / t) :=
        lt_of_lt_of_le (by positivity : 0 < c * κ ^ 70) (hpow_eq ▸ hrate hκ_pos hκ2)
      exact stabilityRadius_le_coe_iff.mpr ⟨Nat.ceil_pos.mpr (by positivity), hpos_rate⟩
  exact ⟨C, c, hC_pos, hc_pos, hrate, hmin, hrad⟩

/-- **Theorem 1.2** (rate bound for $0 < \kappa \le 2$): there exist universal constants $C, c > 0$
such that for all $0 < \kappa \le 2$,
$c\,\kappa^{70} \le \mathrm{SRate}_\Gamma^{S, \lceil C \kappa^{-21}\rceil}(\kappa)$ for the
standard generating set $S = \{a, t\}$ of `SimpleGraph.LamplighterGroup`. -/
theorem exists_stabilityRate_lamplighter_ge_pow70_of_le_two :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {κ : ℝ}, 0 < κ → κ ≤ 2 →
        c * κ ^ 70 ≤ stabilityRate lampStdGen ⌈C * κ ^ (-21 : ℝ)⌉₊ κ := by
  obtain ⟨C, c, hC, hc, hrate, -, -⟩ := exists_lamplighter_rate_and_radius_constants
  exact ⟨C, c, hC, hc, hrate⟩

/-- **Theorem 1.2** (global rate bound for all $\kappa > 0$, capped at $2$): there exist universal
constants $C, c > 0$ such that for all $\kappa > 0$,
$\min(2, c\,\kappa^{70}) \le \mathrm{SRate}_\Gamma^{S, \lceil C \kappa^{-21}\rceil}(\kappa)$. -/
theorem exists_stabilityRate_lamplighter_ge_min_two_pow70 :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {κ : ℝ}, 0 < κ →
        min 2 (c * κ ^ 70) ≤ stabilityRate lampStdGen ⌈C * κ ^ (-21 : ℝ)⌉₊ κ := by
  obtain ⟨C, c, hC, hc, -, hmin, -⟩ := exists_lamplighter_rate_and_radius_constants
  exact ⟨C, c, hC, hc, hmin⟩

/-- **Theorem 1.2** (explicit polynomial radius upper bound): there exists $C > 0$ such that
`stabilityRadius lampStdGen t ≤ (⌈C * t ^ 21⌉₊ : ℕ∞)` for all $t > 0$. -/
theorem exists_stabilityRadius_lamplighter_le_ceil_pow21 :
    ∃ C : ℝ, 0 < C ∧
      ∀ {t : ℝ}, 0 < t → stabilityRadius lampStdGen t ≤ (⌈C * t ^ 21⌉₊ : ℕ∞) := by
  obtain ⟨C, -, hC, -, -, -, hrad⟩ := exists_lamplighter_rate_and_radius_constants
  exact ⟨C, hC, hrad⟩

/-- For every $t > 0$, `stabilityRadius lampStdGen t < ⊤`. -/
theorem stabilityRadius_lamplighter_lt_top {t : ℝ} (ht : 0 < t) :
    stabilityRadius lampStdGen t < ⊤ := by
  obtain ⟨C, _, hrad⟩ := exists_stabilityRadius_lamplighter_le_ceil_pow21
  exact (hrad ht).trans_lt (ENat.natCast_lt_top _)

/-- The lamplighter group `SimpleGraph.LamplighterGroup` is Hilbert–Schmidt stable with respect to
the standard generating set `lampStdGen`. -/
theorem isHSStableGroup_lamplighter :
    IsHSStableGroup SimpleGraph.LamplighterGroup lampStdGen :=
  isHSStableGroup_iff.mpr fun _ ht ↦ stabilityRadius_lamplighter_lt_top ht

/-- Coarse-growth $t^{21}$ upper bound for `stabilityRadius lampStdGen`. -/
theorem stabilityRadius_lamplighter_coarseGrowth_pow21 :
    CoarseGrowthLe (stabilityRadius lampStdGen) (fun t : ℝ ↦ (⌈t ^ 21⌉₊ : ℕ∞)) := by
  rw [coarseGrowthLe_iff]
  obtain ⟨C, _, hrad⟩ := exists_stabilityRadius_lamplighter_le_ceil_pow21
  let N : ℕ := max 1 ⌈C⌉₊
  refine ⟨N, le_max_left _ _, fun t ht ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left 1 ⌈C⌉₊
  have hC_le : C ≤ (N : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast le_max_right 1 ⌈C⌉₊)
  have hceil_le : ⌈C * t ^ 21⌉₊ ≤ N * ⌈(N : ℝ) * t ^ 21⌉₊ := by
    have hmul : C * t ^ 21 ≤ (N : ℝ) * ((N : ℝ) * t ^ 21) := by
      calc C * t ^ 21 ≤ (N : ℝ) * t ^ 21 :=
            mul_le_mul_of_nonneg_right hC_le (pow_nonneg ht.le 21)
        _ = 1 * ((N : ℝ) * t ^ 21) := (one_mul _).symm
        _ ≤ (N : ℝ) * ((N : ℝ) * t ^ 21) := mul_le_mul_of_nonneg_right hN1 (by positivity)
    refine Nat.ceil_le.mpr ?_
    push_cast
    exact hmul.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))
  have hmono : ⌈(N : ℝ) * t ^ 21⌉₊ ≤ ⌈((N : ℝ) * t) ^ 21⌉₊ := by
    refine Nat.ceil_mono ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hN1 (by omega : 21 ≠ 0)) (pow_nonneg ht.le 21)
  have hcast : (⌈C * t ^ 21⌉₊ : ℕ∞) ≤ (N : ℕ∞) * (⌈((N : ℝ) * t) ^ 21⌉₊ : ℕ∞) := by
    exact_mod_cast (hceil_le.trans (Nat.mul_le_mul_left _ hmono))
  exact (hrad ht).trans (hcast.trans le_self_add)

/-- Coarse-growth $t^{21}$ upper bound for `stabilityRadius S` with respect to any finite
generating set `S` of `SimpleGraph.LamplighterGroup`. -/
theorem stabilityRadius_coarseGrowth_pow21_of_closure_eq_top
    {S : Finset SimpleGraph.LamplighterGroup}
    (hS : Subgroup.closure (S : Set SimpleGraph.LamplighterGroup) = ⊤) :
    CoarseGrowthLe (stabilityRadius S) (fun t : ℝ ↦ (⌈t ^ 21⌉₊ : ℕ∞)) :=
  (stabilityRadius_coarseGrowthLe_of_closure_eq_top closure_lampStdGen hS).trans
    stabilityRadius_lamplighter_coarseGrowth_pow21 (fun _ ht₁ _ _ h ↦
      Nat.cast_le.mpr (Nat.ceil_mono (pow_le_pow_left₀ ht₁.le h 21)))

/-- Qualitative Hilbert–Schmidt stability of `SimpleGraph.LamplighterGroup` with respect to any
finite generating set `S`. -/
theorem isHSStableGroup_lamplighter_of_closure_eq_top
    {S : Finset SimpleGraph.LamplighterGroup}
    (hS : Subgroup.closure (S : Set SimpleGraph.LamplighterGroup) = ⊤) :
    IsHSStableGroup SimpleGraph.LamplighterGroup S := by
  rw [isHSStableGroup_iff]
  intro t ht
  obtain ⟨C, _, hbound⟩ :=
    coarseGrowthLe_iff.mp (stabilityRadius_coarseGrowth_pow21_of_closure_eq_top hS)
  have hbound' : stabilityRadius S t ≤ (C : ℕ∞) * (⌈((C : ℝ) * t) ^ 21⌉₊ : ℕ∞) + (C : ℕ∞) :=
    hbound t ht
  exact hbound'.trans_lt (WithTop.add_lt_top.mpr
    ⟨WithTop.mul_lt_top (ENat.natCast_lt_top C) (ENat.natCast_lt_top _), ENat.natCast_lt_top C⟩)

/-- **Theorem 1.2** (generator-independent purely multiplicative asymptotic dominance
$\mathrm{SRad}_\Gamma^S(t) \preceq \lceil t^{21}\rceil$): for every finite generating set $S$ of
`SimpleGraph.LamplighterGroup`, `AsymptoticLeENat (stabilityRadius S) (fun t ↦ (⌈t ^ 21⌉₊ : ℕ∞))`.
-/
theorem stabilityRadius_asymptoticLeENat_ceil_pow21_of_closure_eq_top
    {S : Finset SimpleGraph.LamplighterGroup}
    (hS : Subgroup.closure (S : Set SimpleGraph.LamplighterGroup) = ⊤) :
    AsymptoticLeENat (stabilityRadius S) (fun t : ℝ ↦ (⌈t ^ 21⌉₊ : ℕ∞)) := by
  have hstd :
      AsymptoticLeENat (stabilityRadius lampStdGen) (fun t : ℝ ↦ (⌈t ^ 21⌉₊ : ℕ∞)) := by
    obtain ⟨C, _, hrad⟩ := exists_stabilityRadius_lamplighter_le_ceil_pow21
    let N : ℕ := max 1 ⌈C⌉₊
    rw [asymptoticLeENat_iff]
    refine ⟨N, le_max_left _ _, fun t ht ↦ ?_⟩
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left 1 ⌈C⌉₊
    have hC_le : C ≤ (N : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast le_max_right 1 ⌈C⌉₊)
    have hceil_le : ⌈C * t ^ 21⌉₊ ≤ N * ⌈(N : ℝ) * t ^ 21⌉₊ := by
      have hmul : C * t ^ 21 ≤ (N : ℝ) * ((N : ℝ) * t ^ 21) := by
        calc C * t ^ 21 ≤ (N : ℝ) * t ^ 21 :=
              mul_le_mul_of_nonneg_right hC_le (pow_nonneg ht.le 21)
          _ = 1 * ((N : ℝ) * t ^ 21) := (one_mul _).symm
          _ ≤ (N : ℝ) * ((N : ℝ) * t ^ 21) := mul_le_mul_of_nonneg_right hN1 (by positivity)
      refine Nat.ceil_le.mpr ?_
      push_cast
      exact hmul.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))
    have hmono : ⌈(N : ℝ) * t ^ 21⌉₊ ≤ ⌈((N : ℝ) * t) ^ 21⌉₊ := by
      refine Nat.ceil_mono ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hN1 (by omega : 21 ≠ 0)) (pow_nonneg ht.le 21)
    have hcast : (⌈C * t ^ 21⌉₊ : ℕ∞) ≤ (N : ℕ∞) * (⌈((N : ℝ) * t) ^ 21⌉₊ : ℕ∞) := by
      exact_mod_cast (hceil_le.trans (Nat.mul_le_mul_left _ hmono))
    exact (hrad ht).trans hcast
  exact (stabilityRadius_asymptoticLeENat_of_closure_eq_top closure_lampStdGen hS).trans hstd

/-- **Theorem 1.2** (generator-independent real polynomial bound for $t \ge 1$): for every finite
generating set $S$ of `SimpleGraph.LamplighterGroup`, there exists $K \ge 1$ such that
`((stabilityRadius S t).toNat : ℝ) ≤ K * (K * t) ^ 21` for all $t \ge 1$. -/
theorem stabilityRadius_asymptoticLe_pow21_ge_one_of_closure_eq_top
    {S : Finset SimpleGraph.LamplighterGroup}
    (hS : Subgroup.closure (S : Set SimpleGraph.LamplighterGroup) = ⊤) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ, 1 ≤ t →
      ((stabilityRadius S t).toNat : ℝ) ≤ K * (K * t) ^ 21 := by
  have hfin : ∀ t : ℝ, 0 < t → stabilityRadius S t < ⊤ :=
    fun t ht ↦ isHSStableGroup_iff.mp (isHSStableGroup_lamplighter_of_closure_eq_top hS) t ht
  obtain ⟨C, hC, hcg⟩ :=
    coarseGrowthLe_iff.mp (stabilityRadius_coarseGrowth_pow21_of_closure_eq_top hS)
  let K : ℝ := (C : ℝ) * (C : ℝ) ^ 21 + (2 * (C : ℝ)) * (2 : ℝ) ^ 21
  have hK1 : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ (C : ℝ) := Nat.one_le_cast.mpr hC
    have h2 : (1 : ℝ) ≤ (C : ℝ) * (C : ℝ) ^ 21 :=
      h1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1))
    dsimp only [K]; linarith [show 0 ≤ (2 * (C : ℝ)) * (2 : ℝ) ^ 21 by positivity]
  refine ⟨K, hK1, fun t ht1 ↦ ?_⟩
  have ht : 0 < t := by linarith
  have hbound : stabilityRadius S t ≤ (C : ℕ∞) * (⌈((C : ℝ) * t) ^ 21⌉₊ : ℕ∞) + (C : ℕ∞) :=
    hcg t ht
  have hnat : (stabilityRadius S t).toNat ≤ C * ⌈((C : ℝ) * t) ^ 21⌉₊ + C := by
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (hfin t ht).ne
    rw [← hn] at hbound ⊢
    norm_cast at hbound ⊢
  have hnat_real : ((stabilityRadius S t).toNat : ℝ) ≤
      (C : ℝ) * (((C : ℝ) * t) ^ 21 + 1) + (C : ℝ) := by
    have hceil := (Nat.ceil_lt_add_one (a := ((C : ℝ) * t) ^ 21) (by positivity)).le
    have hcast : ((stabilityRadius S t).toNat : ℝ) ≤
        (C : ℝ) * (⌈((C : ℝ) * t) ^ 21⌉₊ : ℝ) + (C : ℝ) := by
      exact_mod_cast hnat
    exact hcast.trans (by gcongr)
  have h1_t : (1 : ℝ) ≤ (2 : ℝ) ^ 21 * t ^ 21 :=
    (one_le_pow₀ (by linarith : 1 ≤ 2 * t)).trans_eq (mul_pow _ _ _)
  have hCt_le : (C : ℝ) * (((C : ℝ) * t) ^ 21 + 1) + (C : ℝ) ≤ K * t ^ 21 := by
    have h2C : 2 * (C : ℝ) ≤ (2 * (C : ℝ)) * ((2 : ℝ) ^ 21 * t ^ 21) := by
      calc 2 * (C : ℝ) = (2 * (C : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (2 * (C : ℝ)) * ((2 : ℝ) ^ 21 * t ^ 21) :=
            mul_le_mul_of_nonneg_left h1_t (by positivity)
    calc (C : ℝ) * (((C : ℝ) * t) ^ 21 + 1) + (C : ℝ)
        = (C : ℝ) * (C : ℝ) ^ 21 * t ^ 21 + 2 * (C : ℝ) := by rw [mul_pow]; ring
      _ ≤ (C : ℝ) * (C : ℝ) ^ 21 * t ^ 21 + (2 * (C : ℝ)) * ((2 : ℝ) ^ 21 * t ^ 21) := by
          gcongr
      _ = K * t ^ 21 := by dsimp only [K]; ring
  have hKt : K * t ^ 21 ≤ K * (K * t) ^ 21 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (pow_nonneg ht.le 21) (one_le_pow₀ hK1)) (by positivity)
  exact hnat_real.trans (hCt_le.trans hKt)

/-- **Theorem 1.2** (`thm:rate-radius-lamplighter`, bundled formulation): combined quantitative
polynomial stability rate (`0 < κ ≤ 2` and `min 2` global bound) and stability radius upper bound
for `SimpleGraph.LamplighterGroup`. -/
theorem lamplighter_rate_and_radius_bounds :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ {κ : ℝ}, 0 < κ → κ ≤ 2 →
        c * κ ^ 70 ≤ stabilityRate lampStdGen ⌈C * κ ^ (-21 : ℝ)⌉₊ κ) ∧
      (∀ {κ : ℝ}, 0 < κ →
        min 2 (c * κ ^ 70) ≤ stabilityRate lampStdGen ⌈C * κ ^ (-21 : ℝ)⌉₊ κ) ∧
      (∀ {t : ℝ}, 0 < t → stabilityRadius lampStdGen t ≤ (⌈C * t ^ 21⌉₊ : ℕ∞)) ∧
      IsHSStableGroup SimpleGraph.LamplighterGroup lampStdGen ∧
      (∀ {S : Finset SimpleGraph.LamplighterGroup},
        Subgroup.closure (S : Set SimpleGraph.LamplighterGroup) = ⊤ →
        CoarseGrowthLe (stabilityRadius S) (fun t : ℝ ↦ (⌈t ^ 21⌉₊ : ℕ∞)) ∧
        AsymptoticLeENat (stabilityRadius S) (fun t : ℝ ↦ (⌈t ^ 21⌉₊ : ℕ∞)) ∧
        (∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ, 1 ≤ t →
          ((stabilityRadius S t).toNat : ℝ) ≤ K * (K * t) ^ 21)) := by
  obtain ⟨C, c, hC, hc, hrate, hmin, hrad⟩ := exists_lamplighter_rate_and_radius_constants
  exact ⟨C, c, hC, hc, hrate, hmin, hrad, isHSStableGroup_lamplighter, fun hS ↦
    ⟨stabilityRadius_coarseGrowth_pow21_of_closure_eq_top hS,
      stabilityRadius_asymptoticLeENat_ceil_pow21_of_closure_eq_top hS,
      stabilityRadius_asymptoticLe_pow21_ge_one_of_closure_eq_top hS⟩⟩

end LamplighterRateAndRadius

end Papers.arxiv_2607_20135
