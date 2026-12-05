module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazim I. Mahmudov, "Finite-Approximate
   Solvability of Linear Operator Equations", arXiv:2604.22279,
   https://arxiv.org/abs/2604.22279. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22279.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Counterexamples and Sharpness Results for Finite-Approximate Solvability

This module formalizes Examples 5–7 of Section 2 of Nazim I. Mahmudov,
*Finite-Approximate Solvability of Linear Operator Equations* (`arXiv:2604.22279`), together with
counterexamples demonstrating the necessity of the structural hypotheses in Theorem 4 and the
sharpened range characterization.

## Main declarations

- **Example 5 (`COAT_2026.tex:272-290`)**: `Ex1Space`, `ex1L`, `ex1Subspace`, `ex1Target`,
  `not_finiteDimensional_ex1Subspace`, `ex1_not_isFiniteApproxSolvable`,
  `ex1_not_isUnit_regOperator`, and the strictly positive Gram-operator refinement
  `ex1StrictPosL` (`ex1StrictPosL_gramOperator_strict_pos`,
  `ex1StrictPos_not_isUnit_regOperator`).
- **Example 6 (`COAT_2026.tex:292-311`)**: `Ex2Space`, `ex2Gamma`, `isSelfAdjoint_ex2Gamma`,
  `ex2Gamma_nonneg`, `ex2Gamma_ne_gramOperator`, and `ex2_counterexample_equivalence`.
- **Example 7 (`COAT_2026.tex:313-340`)**: `Ex3Space`, `ex3L`, `ex3Pi`, `ex3Target`,
  `ex3Pi_comp_ex3Pi`, `ex3Pi_not_idempotent`, `ex3RegOp`, `isUnit_ex3RegOp`,
  `ex3Residual`, `ex3Control`, `tendsto_ex3Residual`, and `ex3_constraint_fails`.
- **Formalization-note counterexamples (`COAT_2026.tex:70-73, 104-107, 156-163`)**:
  `errata_range_criterion_not_sufficient`, `errata_range_criterion_not_necessary`, and
  `errata_thm1_requires_ker_disjoint`.
-/

namespace Papers.arxiv_2604_22279

public section

section Example1

/-- Real Hilbert space $\ell^2(\mathbb{N})$ used in Example 5 (`COAT_2026.tex:273`). -/
abbrev Ex1Space := lp (fun _ : ℕ ↦ ℝ) 2

/-- The rank-one operator $L(t) = t e_0$ from $\mathbb{R}$ to $\ell^2(\mathbb{N})$
(0-indexed counterpart of $L(t) = t e_1$ in `COAT_2026.tex:275`). -/
noncomputable def ex1L : ℝ →L[ℝ] Ex1Space :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (lp.single 2 0 1)

/-- Definition lemma for `ex1L`. -/
theorem ex1L_def :
    ex1L = (ContinuousLinearMap.id ℝ ℝ).smulRight (lp.single 2 0 1) := by
  unfold ex1L
  rfl

/-- Evaluation of `ex1L`. -/
@[simp]
theorem ex1L_apply (t : ℝ) : ex1L t = t • lp.single 2 0 1 := by
  rw [ex1L_def]
  rfl

private theorem ex1L_adjoint_apply (x : Ex1Space) : ex1L.adjoint x = x 0 := by
  have h1 : inner ℝ (ex1L.adjoint x) (1 : ℝ) = inner ℝ x (ex1L 1) :=
    ContinuousLinearMap.adjoint_inner_left ex1L 1 x
  rw [ex1L_apply, one_smul, lp.inner_single_right] at h1
  simpa [RCLike.inner_apply] using h1

/-- The infinite-dimensional constraint subspace $\overline{\mathrm{span}}\{e_1, e_2, \dots\} =
(\mathrm{span}\{e_0\})^\perp \subset \ell^2(\mathbb{N})$ (`COAT_2026.tex:279`). -/
noncomputable def ex1Subspace : Submodule ℝ Ex1Space :=
  (Submodule.span ℝ {lp.single 2 0 (1 : ℝ)})ᗮ

/-- Definition lemma for `ex1Subspace`. -/
theorem ex1Subspace_def :
    ex1Subspace = (Submodule.span ℝ {lp.single 2 0 (1 : ℝ)})ᗮ := by
  unfold ex1Subspace
  rfl

/-- Orthogonal projection instance for the closed subspace `ex1Subspace`. -/
instance instHasOrthogonalProjectionEx1Subspace : ex1Subspace.HasOrthogonalProjection := by
  unfold ex1Subspace
  infer_instance

/-- Membership in `ex1Subspace` is vanishing of the $0$-th coordinate. -/
theorem mem_ex1Subspace_iff (x : Ex1Space) : x ∈ ex1Subspace ↔ x 0 = 0 := by
  rw [ex1Subspace_def, Submodule.mem_orthogonal_singleton_iff_inner_left, lp.inner_single_right]
  simp [RCLike.inner_apply]

/-- The constraint subspace `ex1Subspace` is infinite-dimensional. -/
theorem not_finiteDimensional_ex1Subspace : ¬ FiniteDimensional ℝ ex1Subspace := by
  let v : ℕ → ex1Subspace := fun n ↦
    ⟨lp.single 2 (n + 1) (1 : ℝ), (mem_ex1Subspace_iff _).mpr (by simp [lp.single_apply])⟩
  have hv : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro s g hg n hn
    have hcoord := congrArg (fun y : ex1Subspace ↦ (y : Ex1Space) (n + 1)) hg
    simp only [ZeroMemClass.coe_zero, Submodule.coe_sum, Submodule.coe_smul, lp.coeFn_sum,
      lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, lp.single_apply,
      Pi.single_apply] at hcoord
    rw [Finset.sum_eq_single n] at hcoord
    · simpa using hcoord
    · intro i _ hi
      simp [hi.symm]
    · intro hns
      exact False.elim (hns hn)
  exact fun _ ↦ Module.Finite.not_linearIndependent_of_infinite v hv

/-- The target vector $h = e_1 \in \ell^2(\mathbb{N})$ (0-indexed counterpart of $h = e_2$ in
`COAT_2026.tex:279`). -/
noncomputable def ex1Target : Ex1Space :=
  lp.single 2 1 1

/-- Definition lemma for `ex1Target`. -/
theorem ex1Target_def : ex1Target = lp.single 2 1 1 := by
  unfold ex1Target
  rfl

private theorem ex1Target_ne_zero : ex1Target ≠ 0 := by
  intro h0
  have h1 := congrArg (fun x : Ex1Space ↦ x 1) h0
  simp [ex1Target_def, lp.single_apply] at h1

private theorem ex1Target_mem_ex1Subspace : ex1Target ∈ ex1Subspace :=
  (mem_ex1Subspace_iff ex1Target).mpr (by simp [ex1Target_def, lp.single_apply])

private theorem ex1Subspace_starProjection_ex1Target :
    ex1Subspace.starProjection ex1Target = ex1Target :=
  Submodule.starProjection_eq_self_iff.mpr ex1Target_mem_ex1Subspace

private theorem ex1Subspace_starProjection_ex1L (u : ℝ) :
    ex1Subspace.starProjection (ex1L u) = 0 := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := ex1Subspace) (zero_mem _) ?_
  intro y hy
  rw [ex1Subspace_def, Submodule.mem_orthogonal_singleton_iff_inner_right] at hy
  rw [sub_zero, ex1L_apply, inner_smul_left, hy, mul_zero]

/-- Example 5 (`COAT_2026.tex:281-285`): finite-approximate solvability fails for `ex1L`,
`ex1Subspace`, and `ex1Target`. -/
theorem ex1_not_isFiniteApproxSolvable :
    ¬ IsFiniteApproxSolvable ex1L ex1Subspace ex1Target := by
  intro hsol
  rcases hsol 1 zero_lt_one with ⟨u, _, hproj⟩
  rw [map_sub, ex1Subspace_starProjection_ex1L, ex1Subspace_starProjection_ex1Target,
    zero_sub, neg_eq_zero] at hproj
  exact ex1Target_ne_zero hproj

/-- In Example 5 (`COAT_2026.tex:287`), $T_\alpha = \alpha(I - \pi) + \Gamma$ is in fact never
invertible for any $\alpha \in \mathbb{R}$ because $h = e_1 \in \ker T_\alpha \setminus \{0\}$. -/
theorem ex1_not_isUnit_regOperator (α : ℝ) :
    ¬ IsUnit (regOperator ex1L ex1Subspace α) := by
  have hker : regOperator ex1L ex1Subspace α ex1Target = 0 := by
    rw [regOperator_apply, ex1Subspace_starProjection_ex1Target, sub_self, smul_zero, zero_add]
    have hadj : ex1L.adjoint ex1Target = 0 := by
      rw [ex1L_adjoint_apply]
      simp [ex1Target_def, lp.single_apply]
    rw [hadj, map_zero]
  rintro ⟨u, hu⟩
  have h0 : (u : Ex1Space →L[ℝ] Ex1Space) ex1Target = 0 := by rwa [hu]
  have hinv : ex1Target =
      (↑u⁻¹ : Ex1Space →L[ℝ] Ex1Space) ((u : Ex1Space →L[ℝ] Ex1Space) ex1Target) := by
    change ex1Target =
      ((u⁻¹ * u : (Ex1Space →L[ℝ] Ex1Space)ˣ) : Ex1Space →L[ℝ] Ex1Space) ex1Target
    simp
  rw [h0, map_zero] at hinv
  exact ex1Target_ne_zero hinv

private noncomputable def ex1StrictPosLinear : Ex1Space →ₗ[ℝ] Ex1Space where
  toFun x := ⟨fun n ↦ (1 / (n + 1 : ℝ)) * x n, by
    refine Memℓp.mono' (lp.memℓp x) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    have hle : 1 / (n + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact mul_le_of_le_one_left (abs_nonneg _) hle⟩
  map_add' x y := by
    ext n
    change (1 / (n + 1 : ℝ)) * (x n + y n) =
      (1 / (n + 1 : ℝ)) * x n + (1 / (n + 1 : ℝ)) * y n
    ring
  map_smul' c x := by
    ext n
    change (1 / (n + 1 : ℝ)) * (c * x n) = c * ((1 / (n + 1 : ℝ)) * x n)
    ring

/-- Diagonal compact operator $L(e_n) = \frac{1}{n+1} e_n$ on $\ell^2(\mathbb{N})$ whose Gram
operator $\Gamma = L L^*$ is strictly positive yet $T_\alpha$ still fails to be invertible on the
infinite-dimensional subspace `ex1Subspace`. -/
noncomputable def ex1StrictPosL : Ex1Space →L[ℝ] Ex1Space :=
  ex1StrictPosLinear.mkContinuous 1 fun x ↦ by
    rw [one_mul]
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have hsum_y : Summable fun n : ℕ ↦ ‖(ex1StrictPosLinear x) n‖ ^ (2 : ENNReal).toReal :=
      (lp.memℓp (ex1StrictPosLinear x)).summable hp
    have hsum_x : Summable fun n : ℕ ↦ ‖x n‖ ^ (2 : ENNReal).toReal :=
      (lp.memℓp x).summable hp
    have hterm : ∀ n : ℕ,
        ‖(ex1StrictPosLinear x) n‖ ^ (2 : ENNReal).toReal ≤ ‖x n‖ ^ (2 : ENNReal).toReal := by
      intro n
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
      change |(1 / (n + 1 : ℝ)) * x n| ≤ |x n|
      rw [abs_mul, abs_of_pos (by positivity)]
      have hle : 1 / (n + 1 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact mul_le_of_le_one_left (abs_nonneg _) hle
    have htsum := hsum_y.tsum_le_tsum hterm hsum_x
    rw [← lp.norm_rpow_eq_tsum hp, ← lp.norm_rpow_eq_tsum hp] at htsum
    have htwo : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
    rw [htwo] at htsum
    norm_cast at htsum
    rw [sq, sq] at htsum
    nlinarith [norm_nonneg (ex1StrictPosLinear x), norm_nonneg x]

/-- Evaluation of `ex1StrictPosL` at coordinate `n`. -/
@[simp]
theorem ex1StrictPosL_apply (x : Ex1Space) (n : ℕ) :
    ex1StrictPosL x n = (1 / (n + 1 : ℝ)) * x n := by
  unfold ex1StrictPosL ex1StrictPosLinear
  rfl

private theorem ex1StrictPosL_adjoint_eq : ex1StrictPosL.adjoint = ex1StrictPosL := by
  ext x n
  have hadj : inner ℝ (ex1StrictPosL.adjoint x) (lp.single 2 n 1) =
      inner ℝ x (ex1StrictPosL (lp.single 2 n 1)) :=
    ContinuousLinearMap.adjoint_inner_left ex1StrictPosL (lp.single 2 n 1) x
  rw [lp.inner_single_right, lp.inner_eq_tsum] at hadj
  have h2 : (∑' i : ℕ, inner ℝ (x i) (ex1StrictPosL (lp.single 2 n (1 : ℝ)) i)) =
      (1 / (n + 1 : ℝ)) * x n := by
    rw [tsum_eq_single n]
    · simp [lp.single_apply, RCLike.inner_apply, mul_comm]
    · intro i hi
      simp [lp.single_apply, hi]
  rw [h2] at hadj
  simpa [RCLike.inner_apply] using hadj

/-- `gramOperator ex1StrictPosL` is strictly positive on $\ell^2(\mathbb{N})$. -/
theorem ex1StrictPosL_gramOperator_strict_pos (x : Ex1Space) (hx : x ≠ 0) :
    0 < inner ℝ (gramOperator ex1StrictPosL x) x := by
  rw [inner_gramOperator_self, ex1StrictPosL_adjoint_eq]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hne : ex1StrictPosL x ≠ 0 := by
    intro h0
    apply hx
    ext n
    have hn := congrArg (fun y : Ex1Space ↦ y n) h0
    rw [ex1StrictPosL_apply, lp.coeFn_zero, Pi.zero_apply, mul_eq_zero] at hn
    rcases hn with hinv | hxn
    · exfalso
      exact absurd hinv (by positivity)
    · exact hxn
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- Even when $\Gamma = L L^*$ is strictly positive, dropping finite-dimensionality of $H_0$
causes $T_\alpha = \alpha(I - \pi) + \Gamma$ to fail to be invertible (`0` lies in its continuous
spectrum). -/
theorem ex1StrictPos_not_isUnit_regOperator (α : ℝ) :
    ¬ IsUnit (regOperator ex1StrictPosL ex1Subspace α) := by
  rintro ⟨u, hu⟩
  set Uinv : Ex1Space →L[ℝ] Ex1Space := ↑u⁻¹
  set C : ℝ := ‖Uinv‖
  obtain ⟨N, hN⟩ := exists_nat_gt C
  let e : Ex1Space := lp.single 2 (N + 1) (1 : ℝ)
  have he_mem : e ∈ ex1Subspace :=
    (mem_ex1Subspace_iff e).mpr (by simp [e, lp.single_apply])
  have he_proj : ex1Subspace.starProjection e = e :=
    Submodule.starProjection_eq_self_iff.mpr he_mem
  have he_op : regOperator ex1StrictPosL ex1Subspace α e =
      (1 / ((N + 2 : ℝ) ^ 2)) • e := by
    rw [regOperator_apply, he_proj, sub_self, smul_zero, zero_add, ex1StrictPosL_adjoint_eq]
    ext k
    simp only [ex1StrictPosL_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, e,
      lp.single_apply, Pi.single_apply]
    by_cases hk : k = N + 1
    · subst hk
      simp only [↓reduceIte, mul_one, one_div]
      push_cast
      field_simp
      ring
    · simp [hk]
  have hnorm_e : ‖e‖ = 1 := by
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have hpow : ‖e‖ ^ (2 : ENNReal).toReal = 1 := by
      rw [lp.norm_rpow_eq_tsum hp, tsum_eq_single (N + 1)]
      · simp [e, lp.single_apply]
      · intro i hi
        simp [e, lp.single_apply, hi]
    have htwo : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
    rw [htwo] at hpow
    norm_cast at hpow
    nlinarith [norm_nonneg e]
  have hbound : 1 ≤ C * (1 / ((N + 2 : ℝ) ^ 2)) := by
    calc
      1 = ‖e‖ := hnorm_e.symm
      _ = ‖Uinv ((u : Ex1Space →L[ℝ] Ex1Space) e)‖ := by
          congr 1
          change e = ((u⁻¹ * u : (Ex1Space →L[ℝ] Ex1Space)ˣ) : Ex1Space →L[ℝ] Ex1Space) e
          simp
      _ ≤ C * ‖(u : Ex1Space →L[ℝ] Ex1Space) e‖ := ContinuousLinearMap.le_opNorm Uinv _
      _ = C * ‖regOperator ex1StrictPosL ex1Subspace α e‖ := by rw [hu]
      _ = C * ‖(1 / ((N + 2 : ℝ) ^ 2)) • e‖ := by rw [he_op]
      _ = C * (1 / ((N + 2 : ℝ) ^ 2)) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hnorm_e, mul_one]
  have hNpos : (0 : ℝ) < (N + 2 : ℝ) ^ 2 := by positivity
  rw [mul_one_div, le_div_iff₀ hNpos, one_mul] at hbound
  have hNcast : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

end Example1

section Example2

/-- Three-dimensional Euclidean space $\mathbb{R}^3$ used in Example 6 (`COAT_2026.tex:293`). -/
abbrev Ex2Space := EuclideanSpace ℝ (Fin 3)

private noncomputable def ex2GammaLinear : Ex2Space →ₗ[ℝ] Ex2Space where
  toFun x := WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 2 then 0 else x i)
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

/-- The diagonal positive semidefinite operator $\Gamma = \mathrm{diag}(1, 1, 0)$ on
$\mathbb{R}^3$ (`COAT_2026.tex:295-300`). -/
noncomputable def ex2Gamma : Ex2Space →L[ℝ] Ex2Space :=
  ex2GammaLinear.toContinuousLinearMap

/-- Coordinate evaluation of `ex2Gamma`. -/
@[simp]
theorem ex2Gamma_apply (x : Ex2Space) (i : Fin 3) :
    ex2Gamma x i = if i = 2 then 0 else x i := by
  unfold ex2Gamma ex2GammaLinear
  rfl

/-- `ex2Gamma` is self-adjoint. -/
theorem isSelfAdjoint_ex2Gamma : IsSelfAdjoint ex2Gamma := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  norm_num

/-- `ex2Gamma` is positive semidefinite. -/
theorem ex2Gamma_nonneg (x : Ex2Space) : 0 ≤ inner ℝ (ex2Gamma x) x := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  norm_num
  nlinarith

/-- `ex2Gamma` has rank $2$, whereas every Gram operator $L L^*$ with $L \colon \mathbb{R} \to
\mathbb{R}^3$ has rank at most $1$; hence $\Gamma \neq L L^*$ for all $L$ (`COAT_2026.tex:302`). -/
theorem ex2Gamma_ne_gramOperator (L : ℝ →L[ℝ] Ex2Space) : gramOperator L ≠ ex2Gamma := by
  intro heq
  have hle1 :
      Module.finrank ℝ (LinearMap.range (gramOperator L : Ex2Space →ₗ[ℝ] Ex2Space)) ≤ 1 := by
    have hsub : LinearMap.range (gramOperator L : Ex2Space →ₗ[ℝ] Ex2Space) ≤
        LinearMap.range (L : ℝ →ₗ[ℝ] Ex2Space) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨L.adjoint x, rfl⟩
    calc
      Module.finrank ℝ (LinearMap.range (gramOperator L : Ex2Space →ₗ[ℝ] Ex2Space))
          ≤ Module.finrank ℝ (LinearMap.range (L : ℝ →ₗ[ℝ] Ex2Space)) :=
            Submodule.finrank_mono hsub
      _ ≤ Module.finrank ℝ ℝ := LinearMap.finrank_range_le _
      _ = 1 := Module.finrank_self ℝ
  let e : Fin 2 → LinearMap.range (ex2Gamma : Ex2Space →ₗ[ℝ] Ex2Space) := fun j ↦
    ⟨EuclideanSpace.single (Fin.castSucc j) 1, ⟨EuclideanSpace.single (Fin.castSucc j) 1, by
      ext i
      fin_cases j <;> fin_cases i <;> simp⟩⟩
  have hind : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hcoord := congrArg (fun y : LinearMap.range (ex2Gamma : Ex2Space →ₗ[ℝ] Ex2Space) ↦
      (y : Ex2Space) (Fin.castSucc j)) hg
    fin_cases j
    · simpa [e, Fin.sum_univ_two] using hcoord
    · simpa [e, Fin.sum_univ_two] using hcoord
  have hge2 : 2 ≤ Module.finrank ℝ (LinearMap.range (ex2Gamma : Ex2Space →ₗ[ℝ] Ex2Space)) := by
    simpa using hind.fintype_card_le_finrank
  rw [heq] at hle1
  omega

private noncomputable def ex2RegInvLinear (α : ℝ) : Ex2Space →ₗ[ℝ] Ex2Space where
  toFun x := WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 2 then α⁻¹ * x i else (α + 1)⁻¹ * x i)
  map_add' x y := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [mul_left_comm]

private noncomputable def ex2RegInv (α : ℝ) : Ex2Space →L[ℝ] Ex2Space :=
  (ex2RegInvLinear α).toContinuousLinearMap

private theorem ex2RegInv_apply (α : ℝ) (x : Ex2Space) (i : Fin 3) :
    ex2RegInv α x i = if i = 2 then α⁻¹ * x i else (α + 1)⁻¹ * x i := rfl

private theorem ex2Reg_inverse_eq (α : ℝ) (hα : 0 < α) :
    ((α : ℝ) • ContinuousLinearMap.id ℝ Ex2Space + ex2Gamma).inverse = ex2RegInv α := by
  have hα0 : α ≠ 0 := hα.ne'
  refine ContinuousLinearMap.inverse_eq ?_ ?_
  · ext x i
    fin_cases i <;> simp [ex2RegInv_apply, hα0] <;> field_simp
  · ext x i
    fin_cases i <;> simp [ex2RegInv_apply, hα0] <;> field_simp

/-- Replacing $L L^*$ by `ex2Gamma` breaks Theorem 4: for $L = 0$, $H_0 = \{0\}$, and $h = e_0$,
$\alpha(\alpha I + \Gamma)^{-1} h \to 0$ as $\alpha \to 0^+$ even though $L u = h$ is not
finite-approximately solvable. -/
theorem ex2_counterexample_equivalence :
    (∀ α : ℝ, 0 < α → IsUnit ((α : ℝ) • ContinuousLinearMap.id ℝ Ex2Space + ex2Gamma)) ∧
    Filter.Tendsto
      (fun α : ℝ ↦ α • (((α : ℝ) • ContinuousLinearMap.id ℝ Ex2Space + ex2Gamma).inverse
        (EuclideanSpace.single 0 1)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    ¬ IsFiniteApproxSolvable (0 : ℝ →L[ℝ] Ex2Space) (⊥ : Submodule ℝ Ex2Space)
      (EuclideanSpace.single 0 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α hα
    have hα0 : α ≠ 0 := hα.ne'
    refine ⟨⟨(α : ℝ) • ContinuousLinearMap.id ℝ Ex2Space + ex2Gamma, ex2RegInv α, ?_, ?_⟩, rfl⟩
    · ext x i
      fin_cases i <;> simp [ex2RegInv_apply, hα0] <;> field_simp
    · ext x i
      fin_cases i <;> simp [ex2RegInv_apply, hα0] <;> field_simp
  · have hev : (fun α : ℝ ↦ α • (((α : ℝ) • ContinuousLinearMap.id ℝ Ex2Space + ex2Gamma).inverse
        (EuclideanSpace.single 0 1))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun α : ℝ ↦ (α / (α + 1)) • EuclideanSpace.single 0 (1 : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      rw [ex2Reg_inverse_eq α hα]
      ext i
      fin_cases i <;> simp [ex2RegInv_apply, div_eq_mul_inv]
    rw [Filter.tendsto_congr' hev]
    have hlim : Filter.Tendsto (fun α : ℝ ↦ α / (α + 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : ContinuousAt (fun α : ℝ ↦ α / (α + 1)) 0 :=
        ContinuousAt.div continuousAt_id (continuousAt_id.add continuousAt_const) (by norm_num)
      have hcw : Filter.Tendsto (fun α : ℝ ↦ α / (α + 1))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 / (0 + 1))) :=
        hc.continuousWithinAt
      simpa using hcw
    simpa using hlim.smul_const (EuclideanSpace.single 0 (1 : ℝ))
  · intro hsol
    rcases hsol 1 zero_lt_one with ⟨u, hnorm, _⟩
    have h1 : ‖(0 : ℝ →L[ℝ] Ex2Space) u - EuclideanSpace.single 0 (1 : ℝ)‖ = 1 := by
      simp [PiLp.norm_single]
    linarith

end Example2

section Example3

/-- Two-dimensional Euclidean space $\mathbb{R}^2$ used in Example 7 (`COAT_2026.tex:314`). -/
abbrev Ex3Space := EuclideanSpace ℝ (Fin 2)

/-- The identity operator $L = I$ on $\mathbb{R}^2$ (`COAT_2026.tex:314`). -/
noncomputable def ex3L : Ex3Space →L[ℝ] Ex3Space :=
  ContinuousLinearMap.id ℝ Ex3Space

/-- Definition lemma for `ex3L`. -/
theorem ex3L_def : ex3L = ContinuousLinearMap.id ℝ Ex3Space := by
  unfold ex3L
  rfl

/-- Evaluation of `ex3L`. -/
@[simp]
theorem ex3L_apply (x : Ex3Space) : ex3L x = x := by
  rw [ex3L_def]
  rfl

private noncomputable def ex3PiLinear : Ex3Space →ₗ[ℝ] Ex3Space where
  toFun x := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 1 else 0)
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

/-- The nilpotent matrix $\pi = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ on $\mathbb{R}^2$
(`COAT_2026.tex:316-320`). -/
noncomputable def ex3Pi : Ex3Space →L[ℝ] Ex3Space :=
  ex3PiLinear.toContinuousLinearMap

/-- Coordinate evaluation of `ex3Pi`. -/
@[simp]
theorem ex3Pi_apply (x : Ex3Space) (i : Fin 2) :
    ex3Pi x i = if i = 0 then x 1 else 0 := by
  unfold ex3Pi ex3PiLinear
  rfl

/-- The target vector $h = (0, 1)^T \in \mathbb{R}^2$ (`COAT_2026.tex:324`). -/
noncomputable def ex3Target : Ex3Space :=
  EuclideanSpace.single 1 1

/-- Definition lemma for `ex3Target`. -/
theorem ex3Target_def : ex3Target = EuclideanSpace.single 1 1 := by
  unfold ex3Target
  rfl

/-- $\pi^2 = 0$ (`COAT_2026.tex:322`). -/
theorem ex3Pi_comp_ex3Pi : ex3Pi ∘L ex3Pi = 0 := by
  ext x i
  fin_cases i <;> simp

/-- $\pi$ is not idempotent ($\pi^2 \neq \pi$, `COAT_2026.tex:322`). -/
theorem ex3Pi_not_idempotent : ex3Pi ∘L ex3Pi ≠ ex3Pi := by
  intro h
  have h0 := congrArg (fun f : Ex3Space →L[ℝ] Ex3Space ↦ f ex3Target 0) h
  simp [ex3Target_def] at h0

/-- The regularized operator $\alpha(I - \pi) + \Gamma$ formed with the non-projection `ex3Pi`
(`COAT_2026.tex:328`). -/
noncomputable def ex3RegOp (α : ℝ) : Ex3Space →L[ℝ] Ex3Space :=
  (α : ℝ) • (ContinuousLinearMap.id ℝ Ex3Space - ex3Pi) + gramOperator ex3L

/-- Definition lemma for `ex3RegOp`. -/
theorem ex3RegOp_def (α : ℝ) :
    ex3RegOp α = (α : ℝ) • (ContinuousLinearMap.id ℝ Ex3Space - ex3Pi) + gramOperator ex3L := by
  unfold ex3RegOp
  rfl

private theorem ex3RegOp_apply (α : ℝ) (x : Ex3Space) (i : Fin 2) :
    ex3RegOp α x i = if i = 0 then (α + 1) * x 0 - α * x 1 else (α + 1) * x 1 := by
  rw [ex3RegOp_def]
  fin_cases i <;> simp [gramOperator_apply, ex3L_def, ContinuousLinearMap.adjoint_id] <;> ring

private noncomputable def ex3RegOpInvLinear (α : ℝ) : Ex3Space →ₗ[ℝ] Ex3Space where
  toFun y := WithLp.toLp 2 (fun i : Fin 2 ↦
    if i = 0 then (α + 1)⁻¹ * y 0 + (α / (α + 1) ^ 2) * y 1 else (α + 1)⁻¹ * y 1)
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

private noncomputable def ex3RegOpInv (α : ℝ) : Ex3Space →L[ℝ] Ex3Space :=
  (ex3RegOpInvLinear α).toContinuousLinearMap

private theorem ex3RegOpInv_apply (α : ℝ) (y : Ex3Space) (i : Fin 2) :
    ex3RegOpInv α y i =
      if i = 0 then (α + 1)⁻¹ * y 0 + (α / (α + 1) ^ 2) * y 1 else (α + 1)⁻¹ * y 1 := rfl

private theorem ex3RegOp_comp_inv (α : ℝ) (hα : 0 < α) :
    ex3RegOp α ∘L ex3RegOpInv α = ContinuousLinearMap.id ℝ Ex3Space := by
  have hα1 : α + 1 ≠ 0 := by linarith
  ext y i
  fin_cases i
  · simp [ex3RegOp_apply, ex3RegOpInv_apply]
    field_simp
    ring
  · simp [ex3RegOp_apply, ex3RegOpInv_apply, hα1]

private theorem ex3RegOpInv_comp_op (α : ℝ) (hα : 0 < α) :
    ex3RegOpInv α ∘L ex3RegOp α = ContinuousLinearMap.id ℝ Ex3Space := by
  have hα1 : α + 1 ≠ 0 := by linarith
  ext x i
  fin_cases i
  · simp [ex3RegOp_apply, ex3RegOpInv_apply]
    field_simp
    ring
  · simp [ex3RegOp_apply, ex3RegOpInv_apply, hα1]

/-- For every $\alpha > 0$, `ex3RegOp α` is invertible. -/
theorem isUnit_ex3RegOp (α : ℝ) (hα : 0 < α) : IsUnit (ex3RegOp α) :=
  ⟨⟨ex3RegOp α, ex3RegOpInv α, ex3RegOp_comp_inv α hα, ex3RegOpInv_comp_op α hα⟩, rfl⟩

/-- The scaled residual $y_\alpha = \alpha(\alpha(I - \pi) + \Gamma)^{-1} h$ in Example 7
(`COAT_2026.tex:328`). -/
noncomputable def ex3Residual (α : ℝ) : Ex3Space :=
  (α : ℝ) • ((ex3RegOp α).inverse ex3Target)

/-- Definition lemma for `ex3Residual`. -/
theorem ex3Residual_def (α : ℝ) :
    ex3Residual α = (α : ℝ) • ((ex3RegOp α).inverse ex3Target) := by
  unfold ex3Residual
  rfl

/-- The candidate control $u_\alpha = L^*(\alpha(I - \pi) + \Gamma)^{-1} h$ in Example 7
(`COAT_2026.tex:333`). -/
noncomputable def ex3Control (α : ℝ) : Ex3Space :=
  ex3L.adjoint ((ex3RegOp α).inverse ex3Target)

/-- Definition lemma for `ex3Control`. -/
theorem ex3Control_def (α : ℝ) :
    ex3Control α = ex3L.adjoint ((ex3RegOp α).inverse ex3Target) := by
  unfold ex3Control
  rfl

/-- Explicit closed form for `ex3Residual α` when $\alpha > 0$. -/
theorem ex3Residual_eq (α : ℝ) (hα : 0 < α) :
    ex3Residual α =
      (α ^ 2 / (α + 1) ^ 2) • EuclideanSpace.single 0 1 +
        (α / (α + 1)) • EuclideanSpace.single 1 1 := by
  have hinv := ContinuousLinearMap.inverse_eq (ex3RegOp_comp_inv α hα) (ex3RegOpInv_comp_op α hα)
  rw [ex3Residual_def, hinv]
  ext i
  fin_cases i <;> simp [ex3RegOpInv_apply, ex3Target_def] <;> ring

/-- Explicit closed form for `ex3Control α` when $\alpha > 0$. -/
theorem ex3Control_eq (α : ℝ) (hα : 0 < α) :
    ex3Control α =
      (α / (α + 1) ^ 2) • EuclideanSpace.single 0 1 +
        (α + 1)⁻¹ • EuclideanSpace.single 1 1 := by
  have hinv := ContinuousLinearMap.inverse_eq (ex3RegOp_comp_inv α hα) (ex3RegOpInv_comp_op α hα)
  rw [ex3Control_def, hinv, ex3L_def, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
  ext i
  fin_cases i <;> simp [ex3RegOpInv_apply, ex3Target_def]

/-- As $\alpha \to 0^+$, $y_\alpha \to 0$ (`COAT_2026.tex:328`). -/
theorem tendsto_ex3Residual :
    Filter.Tendsto ex3Residual (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hev : ex3Residual =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun α : ℝ ↦ (α ^ 2 / (α + 1) ^ 2) • EuclideanSpace.single 0 (1 : ℝ) +
        (α / (α + 1)) • EuclideanSpace.single 1 (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    exact ex3Residual_eq α hα
  rw [Filter.tendsto_congr' hev]
  have h1 : Filter.Tendsto (fun α : ℝ ↦ α ^ 2 / (α + 1) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : ContinuousAt (fun α : ℝ ↦ α ^ 2 / (α + 1) ^ 2) 0 :=
      ContinuousAt.div (continuousAt_id.pow 2)
        ((continuousAt_id.add continuousAt_const).pow 2) (by norm_num)
    have hcw : Filter.Tendsto (fun α : ℝ ↦ α ^ 2 / (α + 1) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 ^ 2 / (0 + 1) ^ 2)) :=
      hc.continuousWithinAt
    simpa using hcw
  have h2 : Filter.Tendsto (fun α : ℝ ↦ α / (α + 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : ContinuousAt (fun α : ℝ ↦ α / (α + 1)) 0 :=
      ContinuousAt.div continuousAt_id (continuousAt_id.add continuousAt_const) (by norm_num)
    have hcw : Filter.Tendsto (fun α : ℝ ↦ α / (α + 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 / (0 + 1))) :=
      hc.continuousWithinAt
    simpa using hcw
  simpa using (h1.smul_const (EuclideanSpace.single 0 (1 : ℝ))).add
    (h2.smul_const (EuclideanSpace.single 1 (1 : ℝ)))

/-- For every $\alpha > 0$, the constructed control $u_\alpha$ fails the linear constraint
$\pi(L u_\alpha) = \pi h$ (`COAT_2026.tex:333-337`). -/
theorem ex3_constraint_fails (α : ℝ) (hα : 0 < α) :
    ex3Pi (ex3L (ex3Control α)) ≠ ex3Pi ex3Target := by
  intro heq
  have h0 := congrArg (fun x : Ex3Space ↦ x 0) heq
  rw [ex3L_apply, ex3Control_eq α hα] at h0
  simp [ex3Target_def] at h0
  linarith

end Example3

section Errata

/-- Diagonal operator $L(t) = (t, t)$ from $\mathbb{R}$ to $\mathbb{R}^2$ used to test the
characterization remarks in `COAT_2026.tex:70-73, 104-107`. -/
noncomputable def errataL : ℝ →L[ℝ] Ex3Space :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight
    (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)

/-- Definition lemma for `errataL`. -/
theorem errataL_def :
    errataL = (ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) := by
  unfold errataL
  rfl

/-- Evaluation of `errataL`. -/
@[simp]
theorem errataL_apply (t : ℝ) :
    errataL t = t • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) := by
  rw [errataL_def]
  rfl

/-- One-dimensional horizontal axis $H_0 = \mathrm{span}\{e_0\} \subset \mathbb{R}^2$. -/
noncomputable def errataH₀ : Submodule ℝ Ex3Space :=
  Submodule.span ℝ {EuclideanSpace.single 0 (1 : ℝ)}

/-- Definition lemma for `errataH₀`. -/
theorem errataH₀_def :
    errataH₀ = Submodule.span ℝ {EuclideanSpace.single 0 (1 : ℝ)} := by
  unfold errataH₀
  rfl

/-- Orthogonal projection instance for the finite-dimensional subspace `errataH₀`. -/
instance instHasOrthogonalProjectionErrataH₀ : errataH₀.HasOrthogonalProjection := by
  unfold errataH₀
  infer_instance

private theorem errataH₀_starProjection_apply (x : Ex3Space) :
    errataH₀.starProjection x = x 0 • EuclideanSpace.single 0 1 := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := errataH₀) ?_ ?_
  · rw [errataH₀_def]
    exact Submodule.mem_span_singleton.mpr ⟨x 0, rfl⟩
  · intro y hy
    rw [errataH₀_def] at hy
    rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    simp only [PiLp.inner_apply (f := fun _ : Fin 2 ↦ ℝ), RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.single_apply]
    norm_num

/-- Counterexample to sufficiency of the uncoupled range condition (`COAT_2026.tex:70-73, 104-107`):
with $L(t) = (t, t)$, $H_0 = \mathrm{span}\{e_0\}$, and $h = e_0$, both
$\pi h \in \mathrm{Range}(\pi L)$ and $(I - \pi) h \in \overline{\mathrm{Range}(L)}$ hold, yet
$L u = h$ is not finite-approximately solvable. -/
theorem errata_range_criterion_not_sufficient :
    let h : Ex3Space := EuclideanSpace.single 0 1
    errataH₀.starProjection h ∈ Set.range (fun u : ℝ ↦ errataH₀.starProjection (errataL u)) ∧
      h - errataH₀.starProjection h ∈ closure (Set.range errataL) ∧
      ¬ IsFiniteApproxSolvable errataL errataH₀ h := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨1, ?_⟩
    ext i
    fin_cases i <;> simp [errataH₀_starProjection_apply]
  · have hzero : EuclideanSpace.single 0 (1 : ℝ) -
        errataH₀.starProjection (EuclideanSpace.single 0 1) = errataL 0 := by
      ext i
      fin_cases i <;> simp [errataH₀_starProjection_apply]
    rw [hzero]
    exact subset_closure ⟨0, rfl⟩
  · intro hsol
    rcases hsol (1 / 2) (by norm_num) with ⟨u, hnorm, hproj⟩
    have hu0 := congrArg (fun x : Ex3Space ↦ x 0) hproj
    have hu1 : u = 1 := by
      have hu0' : u - 1 = 0 := by
        simpa [errataH₀_starProjection_apply] using hu0
      linarith
    subst hu1
    have hdiff : errataL 1 - EuclideanSpace.single 0 (1 : ℝ) = EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp
    rw [hdiff, PiLp.norm_single] at hnorm
    norm_num at hnorm

/-- Counterexample to necessity of the uncoupled range condition (`COAT_2026.tex:70-73, 104-107`):
with $L(t) = (t, t)$, $H_0 = \mathrm{span}\{e_0\}$, and $h = (1, 1) = L(1)$, the equation is
finite-approximately solvable, yet $(I - \pi) h = e_1 \notin \overline{\mathrm{Range}(L)}$. -/
theorem errata_range_criterion_not_necessary :
    let h : Ex3Space := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    IsFiniteApproxSolvable errataL errataH₀ h ∧
      h - errataH₀.starProjection h ∉ closure (Set.range errataL) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro ε hε
    refine ⟨1, ?_, ?_⟩
    · have heq : errataL 1 - (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 1) = 0 := by
        simp
      rw [heq, norm_zero]
      exact hε
    · have heq : errataL 1 - (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 1) = 0 := by
        simp
      rw [heq, map_zero]
  · intro hmem
    rw [Metric.mem_closure_iff] at hmem
    rcases hmem (1 / 2) (by norm_num) with ⟨y, ⟨t, rfl⟩, hdist⟩
    let d : Ex3Space :=
      (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ) -
        errataH₀.starProjection
          (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))) - errataL t
    have hc0 : |t| < 1 / 2 := by
      have hle : ‖d 0‖ ≤ ‖d‖ := PiLp.norm_apply_le (p := (2 : ENNReal)) d 0
      have h0 : d 0 = -t := by
        simp [d, errataH₀_starProjection_apply]
      rw [h0, Real.norm_eq_abs, abs_neg] at hle
      rw [dist_eq_norm] at hdist
      linarith
    have hc1 : |1 - t| < 1 / 2 := by
      have hle : ‖d 1‖ ≤ ‖d‖ := PiLp.norm_apply_le (p := (2 : ENNReal)) d 1
      have h1 : d 1 = 1 - t := by
        simp [d, errataH₀_starProjection_apply]
      rw [h1, Real.norm_eq_abs] at hle
      rw [dist_eq_norm] at hdist
      linarith
    have habs : (1 : ℝ) ≤ |t| + |1 - t| := by
      calc
        (1 : ℝ) = |t + (1 - t)| := by norm_num
        _ ≤ |t| + |1 - t| := abs_add_le t (1 - t)
    linarith

/-- Counterexample showing that Theorem 4 (`COAT_2026.tex:156-163`) requires the non-degeneracy
hypothesis $\ker \Gamma \cap H_0 = \{0\}$ (`COAT_2026.tex:167`): for $H = U = \mathbb{R}$, $L = 0$,
$H_0 = \mathbb{R}$, and $h = 0$, $L u = h$ is trivially solvable, yet $T_\alpha = 0$ is never
invertible for any $\alpha \in \mathbb{R}$. -/
theorem errata_thm1_requires_ker_disjoint :
    IsFiniteApproxSolvable (0 : ℝ →L[ℝ] ℝ) (⊤ : Submodule ℝ ℝ) (0 : ℝ) ∧
      ∀ α : ℝ, ¬ IsUnit (regOperator (0 : ℝ →L[ℝ] ℝ) (⊤ : Submodule ℝ ℝ) α) := by
  refine ⟨?_, ?_⟩
  · intro ε hε
    exact ⟨0, by simpa using hε, by simp⟩
  · intro α hunit
    rcases hunit with ⟨u, hu⟩
    have htop : (⊤ : Submodule ℝ ℝ).starProjection (1 : ℝ) = 1 :=
      Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top
    have h1 : regOperator (0 : ℝ →L[ℝ] ℝ) (⊤ : Submodule ℝ ℝ) α 1 = 0 := by
      rw [regOperator_apply, htop]
      simp
    have hu1 : (u : ℝ →L[ℝ] ℝ) 1 = 0 := by rwa [hu]
    have hinv : (1 : ℝ) = (↑u⁻¹ : ℝ →L[ℝ] ℝ) ((u : ℝ →L[ℝ] ℝ) 1) := by
      change (1 : ℝ) = ((u⁻¹ * u : (ℝ →L[ℝ] ℝ)ˣ) : ℝ →L[ℝ] ℝ) 1
      simp
    rw [hu1, map_zero] at hinv
    norm_num at hinv

end Errata

end

end Papers.arxiv_2604_22279
