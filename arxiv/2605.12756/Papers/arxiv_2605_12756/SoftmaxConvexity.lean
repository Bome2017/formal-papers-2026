module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehang Du, Hangfeng He, Weijie Su,
   "Uncovering Symmetry Transfer in Large Language Models via Layer-Peeled Optimization",
   arXiv:2605.12756 (v1), https://arxiv.org/abs/2605.12756. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp

/-!
# Strict Convexity of Softmax Cross-Entropy on the Zero-Sum Subspace

This module formalizes the exact first- and second-order differential calculus, Hessian positive
semidefiniteness, convexity, strict convexity on the zero-sum subspace, and finite Jensen equality
characterization for the softmax cross-entropy objective `u ↦ -∑ i, p i * log (softmax u i)`:

1. **Zero-sum subspace and centering projection**: `zeroSumSubspace`,
   `projZeroSum`, membership, constant-shift residuals, and linearity.
2. **Softmax cross-entropy functional**: `ceSoftmaxFun`, log-sum-exp identity when
   `∑ i, p i = 1`, and constant-shift invariance.
3. **Exact gradient and Hessian**: `gradCeSoftmax`,
   `hasFDerivAt_ceSoftmaxFun`, `ceSoftmaxHessian`,
   `hasFDerivAt_softmax_coord`, `hasFDerivAt_gradCeSoftmax`, and
   `isSymm_ceSoftmaxHessian`.
4. **Hessian quadratic form and definiteness**: `dotProduct_ceSoftmaxHessian_mulVec`
   (variance representation), `posSemidef_ceSoftmaxHessian`, and strict positivity on
   nonzero vectors in `zeroSumSubspace` (`pos_dotProduct_ceSoftmaxHessian_mulVec`).
5. **Convexity, strict convexity, and finite Jensen equality**:
   `convexOn_ceSoftmaxFun`, `strictConvexOn_zeroSumSubspace_ceSoftmaxFun`,
   `mul_ceSoftmaxFun_average_le_sum`,
   `eq_add_const_of_sum_ceSoftmaxFun_eq`, and concrete `Fin 2` non-vacuity and
   domain-sharpness witnesses.

## Main declarations

- `zeroSumSubspace`, `zeroSumSubspace_def`,
  `mem_zeroSumSubspace_iff`, `const_mem_zeroSumSubspace_iff`,
  `projZeroSum`, `projZeroSum_def`, `projZeroSum_apply`,
  `projZeroSum_mem`, `sub_projZeroSum_eq_const`,
  `eq_projZeroSum_add_const`, `projZeroSum_add`,
  `projZeroSum_smul`, `projZeroSum_sum`,
  `projZeroSum_eq_self`, `projZeroSum_add_const`.
- `ceSoftmaxFun`, `ceSoftmaxFun_def`,
  `ceSoftmaxFun_eq_logSumExp_sub`, `ceSoftmaxFun_add_const`,
  `ceSoftmaxFun_add_const_vec`.
- `gradCeSoftmax`, `gradCeSoftmax_def`,
  `gradCeSoftmax_apply`, `hasFDerivAt_logSumExp`,
  `hasFDerivAt_ceSoftmaxFun`, `fderiv_ceSoftmaxFun_apply`.
- `ceSoftmaxHessian`, `ceSoftmaxHessian_def`,
  `ceSoftmaxHessian_apply`, `hasFDerivAt_softmax_coord`,
  `hasFDerivAt_gradCeSoftmax`, `isSymm_ceSoftmaxHessian`.
- `dotProduct_ceSoftmaxHessian_mulVec`, `posSemidef_ceSoftmaxHessian`,
  `pos_dotProduct_ceSoftmaxHessian_mulVec`.
- `convexOn_ceSoftmaxFun`, `strictConvexOn_zeroSumSubspace_ceSoftmaxFun`,
  `mul_ceSoftmaxFun_average_le_sum`,
  `eq_add_const_of_sum_ceSoftmaxFun_eq`,
  `not_strictConvexOn_univ_ceSoftmaxFun`.
- `witnessProbFin2`, `witnessZeroSumFin2`,
  `witness_strictConvex_fin2`, `not_strictConvexOn_univ_ceSoftmaxFun_fin2`.

## Source correspondence

- `\label{lem:softmax_ce_strict_convexity_V0}` in
  `main.tex`: `zeroSumSubspace`,
  `ceSoftmaxFun`, `gradCeSoftmax`, `hasFDerivAt_ceSoftmaxFun`,
  `ceSoftmaxHessian`, `hasFDerivAt_softmax_coord`,
  `hasFDerivAt_gradCeSoftmax`, `isSymm_ceSoftmaxHessian`,
  `dotProduct_ceSoftmaxHessian_mulVec`, `posSemidef_ceSoftmaxHessian`,
  `pos_dotProduct_ceSoftmaxHessian_mulVec`, `convexOn_ceSoftmaxFun`, and
  `strictConvexOn_zeroSumSubspace_ceSoftmaxFun`.
- Finite Jensen equality step in the proofs of `\label{thm:single_block_cyclic}` and
  `\label{thm:multi_block_cyclic}` in `main.tex`:
  `projZeroSum`, `mul_ceSoftmaxFun_average_le_sum`, and
  `eq_add_const_of_sum_ceSoftmaxFun_eq`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12756

open scoped Matrix


/-! ### 1. Zero-sum subspace and centering projection -/

/-- The zero-sum subspace $\mathcal{V}_0 = \{v \in \mathbb{R}^m : \sum_{i=0}^{m-1} v_i = 0\}$
inside `Fin m → ℝ`. -/
def zeroSumSubspace (m : ℕ) : Submodule ℝ (Fin m → ℝ) where
  carrier := {v | ∑ i : Fin m, v i = 0}
  add_mem' {u v} hu hv := by
    change ∑ i : Fin m, u i = 0 at hu
    change ∑ i : Fin m, v i = 0 at hv
    change ∑ i : Fin m, (u + v) i = 0
    simp [Finset.sum_add_distrib, hu, hv]
  zero_mem' := by simp
  smul_mem' c {v} hv := by
    change ∑ i : Fin m, v i = 0 at hv
    change ∑ i : Fin m, (c • v) i = 0
    simp [← Finset.mul_sum, hv]

/-- Definitional expansion of the carrier of `zeroSumSubspace`. -/
lemma zeroSumSubspace_def (m : ℕ) :
    (zeroSumSubspace m : Set (Fin m → ℝ)) = {v | ∑ i : Fin m, v i = 0} :=
  rfl

/-- Membership characterization for `zeroSumSubspace`. -/
@[simp, grind =]
lemma mem_zeroSumSubspace_iff {m : ℕ} {v : Fin m → ℝ} :
    v ∈ zeroSumSubspace m ↔ ∑ i : Fin m, v i = 0 :=
  Iff.rfl

/-- For `0 < m`, a constant vector `fun _ ↦ c` lies in `zeroSumSubspace m` if and only if
`c = 0`. -/
theorem const_mem_zeroSumSubspace_iff {m : ℕ} (hm : 0 < m) {c : ℝ} :
    (fun _ : Fin m ↦ c) ∈ zeroSumSubspace m ↔ c = 0 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp [mem_zeroSumSubspace_iff, Finset.sum_const, nsmul_eq_mul, hm0]

/-- Mean-centering projection `u ↦ (fun i ↦ u i - m⁻¹ * ∑ j, u j)` onto `zeroSumSubspace m`.
When `m = 0`, `(0 : ℝ)⁻¹ = 0` so it evaluates to the unique vector on `Fin 0`; membership in
`zeroSumSubspace m` is guarded by `0 < m` in `projZeroSum_mem`. -/
noncomputable def projZeroSum (m : ℕ) (u : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ u i - (m : ℝ)⁻¹ * ∑ j : Fin m, u j

/-- Function-level definitional expansion of `projZeroSum`. -/
lemma projZeroSum_def (m : ℕ) (u : Fin m → ℝ) :
    projZeroSum m u = fun i ↦ u i - (m : ℝ)⁻¹ * ∑ j : Fin m, u j :=
  rfl

/-- Coordinatewise evaluation formula for `projZeroSum`. -/
@[simp, grind =]
lemma projZeroSum_apply (m : ℕ) (u : Fin m → ℝ) (i : Fin m) :
    projZeroSum m u i = u i - (m : ℝ)⁻¹ * ∑ j : Fin m, u j :=
  rfl

/-- For `0 < m`, the mean-centered projection `projZeroSum m u` belongs to `zeroSumSubspace m`. -/
theorem projZeroSum_mem {m : ℕ} (hm : 0 < m) (u : Fin m → ℝ) :
    projZeroSum m u ∈ zeroSumSubspace m := by
  rw [mem_zeroSumSubspace_iff]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  calc
    ∑ i : Fin m, projZeroSum m u i
      = ∑ i : Fin m, u i - ∑ _i : Fin m, (m : ℝ)⁻¹ * ∑ j : Fin m, u j := by
          simp_rw [projZeroSum_apply, Finset.sum_sub_distrib]
    _ = ∑ i : Fin m, u i - (m : ℝ) * ((m : ℝ)⁻¹ * ∑ j : Fin m, u j) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = 0 := by rw [mul_inv_cancel_left₀ hm0, sub_self]

/-- The residual `u - projZeroSum m u` is the constant vector with entry `(m : ℝ)⁻¹ * ∑ j, u j`. -/
theorem sub_projZeroSum_eq_const (m : ℕ) (u : Fin m → ℝ) :
    u - projZeroSum m u = fun _ ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, u j := by
  ext i
  simp [projZeroSum_apply]

/-- Decomposition of `u` as `projZeroSum m u` plus a constant shift vector. -/
theorem eq_projZeroSum_add_const (m : ℕ) (u : Fin m → ℝ) :
    u = projZeroSum m u + fun _ ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, u j := by
  ext i
  simp [projZeroSum_apply]

/-- Additivity of `projZeroSum`. -/
theorem projZeroSum_add (m : ℕ) (u v : Fin m → ℝ) :
    projZeroSum m (u + v) = projZeroSum m u + projZeroSum m v := by
  ext i
  simp only [projZeroSum_apply, Pi.add_apply, Finset.sum_add_distrib]
  ring

/-- Scalar homogeneity of `projZeroSum`. -/
theorem projZeroSum_smul (m : ℕ) (c : ℝ) (u : Fin m → ℝ) :
    projZeroSum m (c • u) = c • projZeroSum m u := by
  ext i
  simp only [projZeroSum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Commutation of `projZeroSum` with finite sums. -/
theorem projZeroSum_sum {ι : Type*} (m : ℕ) (s : Finset ι) (z : ι → Fin m → ℝ) :
    projZeroSum m (∑ j ∈ s, z j) = ∑ j ∈ s, projZeroSum m (z j) := by
  ext i
  simp only [projZeroSum_apply, Finset.sum_apply, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]

/-- `projZeroSum m` fixes every vector already in `zeroSumSubspace m`. -/
theorem projZeroSum_eq_self {m : ℕ} {v : Fin m → ℝ} (hv : v ∈ zeroSumSubspace m) :
    projZeroSum m v = v := by
  ext i
  rw [projZeroSum_apply, mem_zeroSumSubspace_iff.mp hv, mul_zero, sub_zero]

/-- For `0 < m`, `projZeroSum m` is invariant under constant coordinate shifts. -/
theorem projZeroSum_add_const {m : ℕ} (hm : 0 < m) (u : Fin m → ℝ) (c : ℝ) :
    projZeroSum m (fun i ↦ u i + c) = projZeroSum m u := by
  ext i
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [projZeroSum_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_add]
  rw [inv_mul_cancel_left₀ hm0]
  ring

/-! ### 2. Softmax cross-entropy objective -/

/-- The cross-entropy loss of softmax logits `u : Fin m → ℝ` against a target weight vector
`p : Fin m → ℝ`: $-\sum_{i=0}^{m-1} p_i \log(\mathrm{softmax}(u)_i)$. -/
noncomputable def ceSoftmaxFun {m : ℕ} (p u : Fin m → ℝ) : ℝ :=
  -∑ i : Fin m, p i * Real.log (Finset.univ.softmax u i)

/-- Definitional expansion of `ceSoftmaxFun`. -/
lemma ceSoftmaxFun_def {m : ℕ} (p u : Fin m → ℝ) :
    ceSoftmaxFun p u = -∑ i : Fin m, p i * Real.log (Finset.univ.softmax u i) :=
  rfl

private lemma pos_of_sum_eq_one {m : ℕ} {p : Fin m → ℝ} (hp : ∑ i : Fin m, p i = 1) : 0 < m := by
  by_contra hm
  have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
  subst hm0
  simp at hp

/-- Whenever `∑ i, p i = 1`, `ceSoftmaxFun p u` equals `Finset.univ.logSumExp u - ∑ i, p i * u i`.
-/
theorem ceSoftmaxFun_eq_logSumExp_sub {m : ℕ} {p : Fin m → ℝ} (hp : ∑ i : Fin m, p i = 1)
    (u : Fin m → ℝ) :
    ceSoftmaxFun p u = Finset.univ.logSumExp u - ∑ i : Fin m, p i * u i := by
  have hm : 0 < m := pos_of_sum_eq_one hp
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [ceSoftmaxFun_def]
  have hterm (i : Fin m) :
      p i * Real.log (Finset.univ.softmax u i) = p i * u i - p i * Finset.univ.logSumExp u := by
    rw [Finset.log_softmax Finset.univ_nonempty u i, mul_sub]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
  ring

/-- Adding a constant `c` to every coordinate of `u` leaves `ceSoftmaxFun p u` unchanged. -/
@[simp]
theorem ceSoftmaxFun_add_const {m : ℕ} (p u : Fin m → ℝ) (c : ℝ) :
    ceSoftmaxFun p (fun i ↦ u i + c) = ceSoftmaxFun p u := by
  rw [ceSoftmaxFun_def, ceSoftmaxFun_def, Finset.softmax_add_const]

/-- Adding a constant vector `fun _ ↦ c` to `u` leaves `ceSoftmaxFun p u` unchanged. -/
theorem ceSoftmaxFun_add_const_vec {m : ℕ} (p u : Fin m → ℝ) (c : ℝ) :
    ceSoftmaxFun p (u + fun _ ↦ c) = ceSoftmaxFun p u :=
  ceSoftmaxFun_add_const p u c

/-! ### 3. Exact gradient and Hessian of `ceSoftmaxFun` -/

/-- The gradient vector `Finset.univ.softmax u - p` of `ceSoftmaxFun p` at logits `u`. -/
noncomputable def gradCeSoftmax {m : ℕ} (p u : Fin m → ℝ) : Fin m → ℝ :=
  Finset.univ.softmax u - p

/-- Function-level definitional expansion of `gradCeSoftmax`. -/
lemma gradCeSoftmax_def {m : ℕ} (p u : Fin m → ℝ) :
    gradCeSoftmax p u = Finset.univ.softmax u - p :=
  rfl

/-- Coordinatewise evaluation formula for `gradCeSoftmax`. -/
@[simp, grind =]
lemma gradCeSoftmax_apply {m : ℕ} (p u : Fin m → ℝ) (i : Fin m) :
    gradCeSoftmax p u i = Finset.univ.softmax u i - p i :=
  rfl

/-- For `0 < m`, the Fréchet derivative of `Finset.univ.logSumExp` at `u : Fin m → ℝ` is the
continuous linear functional `v ↦ Finset.univ.softmax u ⬝ᵥ v`. -/
theorem hasFDerivAt_logSumExp {m : ℕ} (hm : 0 < m) (u : Fin m → ℝ) :
    HasFDerivAt (fun x : Fin m → ℝ ↦ Finset.univ.logSumExp x)
      (dotProductBilin ℝ ℝ (Finset.univ.softmax u)).toContinuousLinearMap u := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hexp_sum :
      HasFDerivAt (fun x : Fin m → ℝ ↦ ∑ k : Fin m, Real.exp (x k))
        (∑ k : Fin m,
          Real.exp (u k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k) u := by
    have hterm (k : Fin m) :
        HasFDerivAt (fun x : Fin m → ℝ ↦ Real.exp (x k))
          (Real.exp (u k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k) u := by
      have hc := (Real.hasDerivAt_exp (u k)).comp_hasFDerivAt u
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k).hasFDerivAt
      exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    simpa only [Finset.sum_fn] using HasFDerivAt.sum fun k _ ↦ hterm k
  have hlog :=
    (Real.hasDerivAt_log (Finset.sum_exp_pos Finset.univ_nonempty u).ne').comp_hasFDerivAt u
      hexp_sum
  refine (hlog.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    LinearMap.coe_toContinuousLinearMap', dotProductBilin_apply_apply, dotProduct,
    Finset.softmax_apply, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- For `0 < m` and `∑ i, p i = 1`, `ceSoftmaxFun p` is Fréchet differentiable at `u` with
derivative `v ↦ gradCeSoftmax p u ⬝ᵥ v`. -/
theorem hasFDerivAt_ceSoftmaxFun {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ} (hp : ∑ i : Fin m, p i = 1)
    (u : Fin m → ℝ) :
    HasFDerivAt (ceSoftmaxFun p)
      (dotProductBilin ℝ ℝ (gradCeSoftmax p u)).toContinuousLinearMap u := by
  have hlog := hasFDerivAt_logSumExp hm u
  have hlin :
      HasFDerivAt (fun x : Fin m → ℝ ↦ ∑ i : Fin m, p i * x i)
        (dotProductBilin ℝ ℝ p).toContinuousLinearMap u :=
    (dotProductBilin ℝ ℝ p).toContinuousLinearMap.hasFDerivAt
  have hsub := hlog.fun_sub hlin
  refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
  · exact ceSoftmaxFun_eq_logSumExp_sub hp x
  · ext v
    simp [gradCeSoftmax_def]

/-- Formula for `fderiv ℝ (ceSoftmaxFun p) u v` when `0 < m` and `∑ i, p i = 1`. -/
theorem fderiv_ceSoftmaxFun_apply {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ} (hp : ∑ i : Fin m, p i = 1)
    (u v : Fin m → ℝ) :
    fderiv ℝ (ceSoftmaxFun p) u v = gradCeSoftmax p u ⬝ᵥ v := by
  rw [(hasFDerivAt_ceSoftmaxFun hm hp u).fderiv]
  simp

/-- The Hessian matrix $\mathrm{diag}(q) - q q^\top$ of `ceSoftmaxFun p` at probability weights
`q = Finset.univ.softmax u`. -/
noncomputable def ceSoftmaxHessian {m : ℕ} (q : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal q - Matrix.vecMulVec q q

/-- Definitional expansion of `ceSoftmaxHessian`. -/
lemma ceSoftmaxHessian_def {m : ℕ} (q : Fin m → ℝ) :
    ceSoftmaxHessian q = Matrix.diagonal q - Matrix.vecMulVec q q :=
  rfl

/-- Entrywise evaluation formula for `ceSoftmaxHessian`. -/
@[simp, grind =]
lemma ceSoftmaxHessian_apply {m : ℕ} (q : Fin m → ℝ) (i j : Fin m) :
    ceSoftmaxHessian q i j = (if i = j then q i else 0) - q i * q j := by
  simp [ceSoftmaxHessian, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

/-- Fréchet derivative of each softmax coordinate `x ↦ Finset.univ.softmax x i` at `u`, matching
the `i`-th row of `ceSoftmaxHessian (Finset.univ.softmax u)`. -/
theorem hasFDerivAt_softmax_coord {m : ℕ} (u : Fin m → ℝ) (i : Fin m) :
    HasFDerivAt (fun x : Fin m → ℝ ↦ Finset.univ.softmax x i)
      (dotProductBilin ℝ ℝ (ceSoftmaxHessian (Finset.univ.softmax u) i)).toContinuousLinearMap
      u := by
  have hm : 0 < m := i.pos
  have _ : Nonempty (Fin m) := ⟨i⟩
  have hsoftmax_eq (x : Fin m → ℝ) :
      Finset.univ.softmax x i = Real.exp (x i - Finset.univ.logSumExp x) := by
    rw [Real.exp_sub, Finset.exp_logSumExp Finset.univ_nonempty x, Finset.softmax_apply]
  have hdiff :
      HasFDerivAt (fun x : Fin m → ℝ ↦ x i - Finset.univ.logSumExp x)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i -
          (dotProductBilin ℝ ℝ (Finset.univ.softmax u)).toContinuousLinearMap) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt.sub
      (hasFDerivAt_logSumExp hm u)
  have hexp := (Real.hasDerivAt_exp (u i - Finset.univ.logSumExp u)).comp_hasFDerivAt u hdiff
  refine (hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
  · exact hsoftmax_eq x
  · ext v
    have hval : Real.exp (u i - Finset.univ.logSumExp u) = Finset.univ.softmax u i :=
      (hsoftmax_eq u).symm
    simp only [smul_apply, sub_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', dotProductBilin_apply_apply, dotProduct,
      ceSoftmaxHessian_apply, smul_eq_mul, hval, sub_mul, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Fréchet derivative of `gradCeSoftmax p` at `u` is
`ceSoftmaxHessian (Finset.univ.softmax u)` viewed as a continuous linear endomorphism. -/
theorem hasFDerivAt_gradCeSoftmax {m : ℕ} (p u : Fin m → ℝ) :
    HasFDerivAt (gradCeSoftmax p)
      (ceSoftmaxHessian (Finset.univ.softmax u)).toLin'.toContinuousLinearMap u := by
  have hsoftmax :
      HasFDerivAt (fun x : Fin m → ℝ ↦ Finset.univ.softmax x)
        (ceSoftmaxHessian (Finset.univ.softmax u)).toLin'.toContinuousLinearMap u := by
    refine hasFDerivAt_pi'' fun i ↦ ?_
    refine (hasFDerivAt_softmax_coord u i).congr_fderiv ?_
    ext v
    simp [Matrix.mulVec, dotProduct]
  have hgrad : HasFDerivAt (fun x : Fin m → ℝ ↦ Finset.univ.softmax x - p)
      (ceSoftmaxHessian (Finset.univ.softmax u)).toLin'.toContinuousLinearMap u :=
    hsoftmax.sub_const p
  exact hgrad.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ rfl)

/-- `ceSoftmaxHessian q` is a symmetric matrix for every `q : Fin m → ℝ`. -/
theorem isSymm_ceSoftmaxHessian {m : ℕ} (q : Fin m → ℝ) :
    (ceSoftmaxHessian q).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, ceSoftmaxHessian_apply, mul_comm]
  by_cases h : i = j
  · subst h; rfl
  · simp [h, Ne.symm h]

/-! ### 4. Hessian quadratic form and positive (semi)definiteness -/

/-- Exact variance identity for the Hessian quadratic form: whenever `∑ i, q i = 1`,
`v ⬝ᵥ (ceSoftmaxHessian q *ᵥ v) = ∑ i, q i * (v i - ∑ j, q j * v j) ^ 2`. -/
theorem dotProduct_ceSoftmaxHessian_mulVec {m : ℕ} {q : Fin m → ℝ} (hq : ∑ i : Fin m, q i = 1)
    (v : Fin m → ℝ) :
    v ⬝ᵥ (ceSoftmaxHessian q *ᵥ v) = ∑ i : Fin m, q i * (v i - ∑ j : Fin m, q j * v j) ^ 2 := by
  set μ : ℝ := ∑ j : Fin m, q j * v j
  have hquad :
      v ⬝ᵥ (ceSoftmaxHessian q *ᵥ v) = (∑ i : Fin m, q i * v i ^ 2) - μ ^ 2 := by
    rw [ceSoftmaxHessian_def, Matrix.sub_mulVec, dotProduct_sub,
      show Matrix.diagonal q *ᵥ v = fun i ↦ q i * v i from funext (Matrix.mulVec_diagonal q v),
      Matrix.vecMulVec_mulVec]
    have hdiag : v ⬝ᵥ (fun i ↦ q i * v i) = ∑ i : Fin m, q i * v i ^ 2 := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hrank : v ⬝ᵥ (MulOpposite.op (q ⬝ᵥ v) • q) = μ ^ 2 := by
      simp only [dotProduct, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      have hsum : ∑ i : Fin m, v i * (q i * ∑ j : Fin m, q j * v j) = μ * μ := by
        calc
          ∑ i : Fin m, v i * (q i * μ)
            = ∑ i : Fin m, (q i * v i) * μ := Finset.sum_congr rfl fun i _ ↦ by ring
          _ = μ * μ := by rw [← Finset.sum_mul]
      rw [hsum, sq]
    rw [hdiag, hrank]
  have hvar :
      ∑ i : Fin m, q i * (v i - μ) ^ 2 = (∑ i : Fin m, q i * v i ^ 2) - μ ^ 2 := by
    calc
      ∑ i : Fin m, q i * (v i - μ) ^ 2
        = ∑ i : Fin m, (q i * v i ^ 2 - 2 * μ * (q i * v i) + q i * μ ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : Fin m, q i * v i ^ 2) - 2 * μ * (∑ i : Fin m, q i * v i) +
            (∑ i : Fin m, q i) * μ ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              ← Finset.sum_mul]
      _ = (∑ i : Fin m, q i * v i ^ 2) - μ ^ 2 := by
            rw [hq, one_mul]
            change (∑ i : Fin m, q i * v i ^ 2) - 2 * μ * μ + μ ^ 2 =
              (∑ i : Fin m, q i * v i ^ 2) - μ ^ 2
            ring
  rw [hquad, hvar]

/-- Whenever `q` has nonnegative coordinates summing to `1`, `ceSoftmaxHessian q` is positive
semidefinite. -/
theorem posSemidef_ceSoftmaxHessian {m : ℕ} {q : Fin m → ℝ} (hq_nn : ∀ i : Fin m, 0 ≤ q i)
    (hq_sum : ∑ i : Fin m, q i = 1) :
    (ceSoftmaxHessian q).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_ceSoftmaxHessian q)) fun v ↦ ?_
  rw [star_trivial, dotProduct_ceSoftmaxHessian_mulVec hq_sum v]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hq_nn i) (sq_nonneg _)

/-- Whenever `q` has strictly positive coordinates summing to `1`, the Hessian quadratic form
`v ⬝ᵥ (ceSoftmaxHessian q *ᵥ v)` is strictly positive for every nonzero `v ∈ zeroSumSubspace m`. -/
theorem pos_dotProduct_ceSoftmaxHessian_mulVec {m : ℕ} {q : Fin m → ℝ}
    (hq_pos : ∀ i : Fin m, 0 < q i) (hq_sum : ∑ i : Fin m, q i = 1) {v : Fin m → ℝ}
    (hv_mem : v ∈ zeroSumSubspace m) (hv_ne : v ≠ 0) :
    0 < v ⬝ᵥ (ceSoftmaxHessian q *ᵥ v) := by
  have hm : 0 < m := pos_of_sum_eq_one hq_sum
  rw [dotProduct_ceSoftmaxHessian_mulVec hq_sum v]
  set μ : ℝ := ∑ j : Fin m, q j * v j
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ q i * (v i - μ) ^ 2 :=
    fun i _ ↦ mul_nonneg (hq_pos i).le (sq_nonneg _)
  refine lt_of_le_of_ne (Finset.sum_nonneg hnonneg) ?_
  intro hzero
  have hterm : ∀ i : Fin m, q i * (v i - μ) ^ 2 = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero.symm i (Finset.mem_univ i)
  have hv_const : v = fun _ ↦ μ := by
    ext i
    have hsq : (v i - μ) ^ 2 = 0 := (mul_eq_zero.mp (hterm i)).resolve_left (hq_pos i).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  rw [hv_const, const_mem_zeroSumSubspace_iff hm] at hv_mem
  apply hv_ne
  ext i
  rw [hv_const, hv_mem, Pi.zero_apply]

/-! ### 5. Convexity, strict convexity on `zeroSumSubspace`, and finite Jensen equality -/

private lemma ceSoftmaxFun_line_deriv2 {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∑ i : Fin m, p i = 1) (u v : Fin m → ℝ) :
    Differentiable ℝ (fun t : ℝ ↦ ceSoftmaxFun p (u + t • v)) ∧
      Differentiable ℝ (deriv (fun t : ℝ ↦ ceSoftmaxFun p (u + t • v))) ∧
      ∀ t : ℝ,
        (deriv^[2] (fun s : ℝ ↦ ceSoftmaxFun p (u + s • v))) t =
          v ⬝ᵥ (ceSoftmaxHessian (Finset.univ.softmax (u + t • v)) *ᵥ v) := by
  let φ : ℝ → ℝ := fun t ↦ ceSoftmaxFun p (u + t • v)
  let φ' : ℝ → ℝ := fun t ↦ gradCeSoftmax p (u + t • v) ⬝ᵥ v
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ u + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add u
  have hφ_deriv (t : ℝ) : HasDerivAt φ (φ' t) t := by
    have h := (hasFDerivAt_ceSoftmaxFun hm hp (u + t • v)).comp_hasDerivAt t (hline t)
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp [φ'])
  have hderiv_eq : deriv φ = φ' := funext fun t ↦ (hφ_deriv t).deriv
  let L : (Fin m → ℝ) →L[ℝ] ℝ := ((dotProductBilin ℝ ℝ).flip v).toContinuousLinearMap
  have hφ'_deriv (t : ℝ) :
      HasDerivAt φ' (v ⬝ᵥ (ceSoftmaxHessian (Finset.univ.softmax (u + t • v)) *ᵥ v)) t := by
    have hcomp :=
      (L.hasFDerivAt.comp (u + t • v) (hasFDerivAt_gradCeSoftmax p (u + t • v))).comp_hasDerivAt
        t (hline t)
    refine hcomp.congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, L, LinearMap.coe_toContinuousLinearMap',
      LinearMap.flip_apply, dotProductBilin_apply_apply, Matrix.toLin'_apply]
    exact dotProduct_comm _ v
  refine ⟨fun t ↦ (hφ_deriv t).differentiableAt, ?_, fun t ↦ ?_⟩
  · rw [hderiv_eq]
    exact fun t ↦ (hφ'_deriv t).differentiableAt
  · change deriv (deriv φ) t = _
    rw [hderiv_eq]
    exact (hφ'_deriv t).deriv

/-- For `0 < m` and `∑ i, p i = 1`, `ceSoftmaxFun p` is convex on `Set.univ`. -/
theorem convexOn_ceSoftmaxFun {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ} (hp : ∑ i : Fin m, p i = 1) :
    ConvexOn ℝ Set.univ (ceSoftmaxFun p) := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  obtain ⟨hd1, hd2, hd2_eq⟩ := ceSoftmaxFun_line_deriv2 hm hp x (y - x)
  have hconv := convexOn_univ_of_deriv2_nonneg hd1 hd2 fun t ↦ by
    rw [hd2_eq t]
    have hpos_semi := posSemidef_ceSoftmaxHessian
      (fun i ↦ Finset.softmax_nonneg Finset.univ (x + t • (y - x)) i)
      (Finset.sum_softmax Finset.univ_nonempty (x + t • (y - x)))
    simpa [star_trivial] using hpos_semi.dotProduct_mulVec_nonneg (y - x)
  have hline := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) ha hb hab
  have hcomb : x + (a * 0 + b * 1) • (y - x) = a • x + b • y := by
    rw [show a = 1 - b by linarith]
    simp only [mul_zero, zero_add, mul_one]
    module
  simpa only [smul_eq_mul, zero_smul, add_zero, one_smul, add_sub_cancel, hcomb] using hline

/-- For `0 < m` and `∑ i, p i = 1`, `ceSoftmaxFun p` is strictly convex on the zero-sum subspace
`zeroSumSubspace m`. -/
theorem strictConvexOn_zeroSumSubspace_ceSoftmaxFun {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∑ i : Fin m, p i = 1) :
    StrictConvexOn ℝ (zeroSumSubspace m : Set (Fin m → ℝ)) (ceSoftmaxFun p) := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨(zeroSumSubspace m).convex, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  have hv_mem : y - x ∈ zeroSumSubspace m := (zeroSumSubspace m).sub_mem hy hx
  have hv_ne : y - x ≠ 0 := sub_ne_zero.mpr hne.symm
  obtain ⟨hd1, _, hd2_eq⟩ := ceSoftmaxFun_line_deriv2 hm hp x (y - x)
  have hsc := strictConvexOn_univ_of_deriv2_pos hd1.continuous fun t ↦ by
    rw [hd2_eq t]
    exact pos_dotProduct_ceSoftmaxHessian_mulVec
      (fun i ↦ Finset.softmax_pos Finset.univ_nonempty (x + t • (y - x)) i)
      (Finset.sum_softmax Finset.univ_nonempty (x + t • (y - x))) hv_mem hv_ne
  have hline := hsc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) zero_ne_one ha hb hab
  have hcomb : x + (a * 0 + b * 1) • (y - x) = a • x + b • y := by
    rw [show a = 1 - b by linarith]
    simp only [mul_zero, zero_add, mul_one]
    module
  simpa only [smul_eq_mul, zero_smul, add_zero, one_smul, add_sub_cancel, hcomb] using hline

/-- Finite Jensen inequality for `ceSoftmaxFun p` over `Fin n` (`0 < m`, `0 < n`,
`∑ i, p i = 1`). -/
theorem mul_ceSoftmaxFun_average_le_sum {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {p : Fin m → ℝ}
    (hp : ∑ i : Fin m, p i = 1) (z : Fin n → Fin m → ℝ) :
    (n : ℝ) * ceSoftmaxFun p ((n : ℝ)⁻¹ • ∑ j : Fin n, z j) ≤
      ∑ j : Fin n, ceSoftmaxFun p (z j) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_w : ∑ _j : Fin n, (n : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hn_pos.ne']
  have hjensen := (convexOn_ceSoftmaxFun hm hp).map_sum_le
    (t := Finset.univ) (w := fun _ : Fin n ↦ (n : ℝ)⁻¹) (p := z)
    (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) hsum_w (fun _ _ ↦ Set.mem_univ _)
  rw [← Finset.smul_sum] at hjensen
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  exact (le_inv_mul_iff₀ hn_pos).mp hjensen

/-- Finite Jensen equality characterization: if `0 < m`, `0 < n`, `∑ i, p i = 1`, and
`∑ j : Fin n, ceSoftmaxFun p (z j) = (n : ℝ) * ceSoftmaxFun p ((n : ℝ)⁻¹ • ∑ j, z j)`, then all
vectors `z j` agree up to constant coordinate shifts with a common `z₀ ∈ zeroSumSubspace m`. -/
theorem eq_add_const_of_sum_ceSoftmaxFun_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {p : Fin m → ℝ}
    (hp : ∑ i : Fin m, p i = 1) (z : Fin n → Fin m → ℝ)
    (heq : ∑ j : Fin n, ceSoftmaxFun p (z j) =
      (n : ℝ) * ceSoftmaxFun p ((n : ℝ)⁻¹ • ∑ j : Fin n, z j)) :
    ∃ z₀ ∈ zeroSumSubspace m, ∀ j : Fin n, ∃ β : ℝ, z j = z₀ + fun _ ↦ β := by
  let z' : Fin n → Fin m → ℝ := fun j ↦ projZeroSum m (z j)
  let z₀ : Fin m → ℝ := projZeroSum m ((n : ℝ)⁻¹ • ∑ j : Fin n, z j)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hz₀_mem : z₀ ∈ zeroSumSubspace m := projZeroSum_mem hm _
  have hz'_mem : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      z' j ∈ (zeroSumSubspace m : Set (Fin m → ℝ)) :=
    fun j _ ↦ projZeroSum_mem hm (z j)
  have hz₀_avg : z₀ = ∑ j : Fin n, (n : ℝ)⁻¹ • z' j := by
    simp only [z₀, projZeroSum_smul, projZeroSum_sum, Finset.smul_sum, z']
  have hterm (j : Fin n) : ceSoftmaxFun p (z j) = ceSoftmaxFun p (z' j) := by
    conv_lhs => rw [eq_projZeroSum_add_const m (z j)]
    exact ceSoftmaxFun_add_const_vec p (z' j) _
  have havg : ceSoftmaxFun p ((n : ℝ)⁻¹ • ∑ j : Fin n, z j) = ceSoftmaxFun p z₀ := by
    conv_lhs => rw [eq_projZeroSum_add_const m ((n : ℝ)⁻¹ • ∑ j : Fin n, z j)]
    exact ceSoftmaxFun_add_const_vec p z₀ _
  have heq' :
      ceSoftmaxFun p (∑ j : Fin n, (n : ℝ)⁻¹ • z' j) =
        ∑ j : Fin n, (n : ℝ)⁻¹ • ceSoftmaxFun p (z' j) := by
    rw [← hz₀_avg, ← havg]
    simp_rw [smul_eq_mul, ← Finset.mul_sum, ← hterm]
    rw [heq, inv_mul_cancel_left₀ hn_pos.ne']
  have hsum_w : ∑ _j : Fin n, (n : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hn_pos.ne']
  have hall :=
    ((strictConvexOn_zeroSumSubspace_ceSoftmaxFun hm hp).map_sum_eq_iff
      (t := Finset.univ) (w := fun _ : Fin n ↦ (n : ℝ)⁻¹) (p := z')
      (fun _ _ ↦ inv_pos.mpr hn_pos) hsum_w hz'_mem).mp heq'
  refine ⟨z₀, hz₀_mem, fun j ↦ ⟨(m : ℝ)⁻¹ * ∑ i : Fin m, z j i, ?_⟩⟩
  have hj := hall j (Finset.mem_univ j)
  rw [← hz₀_avg] at hj
  conv_lhs => rw [eq_projZeroSum_add_const m (z j)]
  rw [show projZeroSum m (z j) = z' j from rfl, hj]

/-- For every `0 < m` and every `p : Fin m → ℝ`, `ceSoftmaxFun p` fails to be strictly convex on
all of `Set.univ` because it is invariant along constant shifts `fun _ ↦ c`. -/
theorem not_strictConvexOn_univ_ceSoftmaxFun {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) :
    ¬ StrictConvexOn ℝ Set.univ (ceSoftmaxFun p) := by
  intro hsc
  have hne : (0 : Fin m → ℝ) ≠ (1 : Fin m → ℝ) := by
    intro h
    have h0 := congrFun h ⟨0, hm⟩
    simp at h0
  have hlt := hsc.2 (Set.mem_univ (0 : Fin m → ℝ)) (Set.mem_univ (1 : Fin m → ℝ)) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h1 : ceSoftmaxFun p ((1 / 2 : ℝ) • (0 : Fin m → ℝ) + (1 / 2 : ℝ) • (1 : Fin m → ℝ)) =
      ceSoftmaxFun p 0 := by
    rw [show (1 / 2 : ℝ) • (0 : Fin m → ℝ) + (1 / 2 : ℝ) • (1 : Fin m → ℝ) =
        fun i ↦ (0 : Fin m → ℝ) i + (1 / 2 : ℝ) by ext i; simp,
      ceSoftmaxFun_add_const]
  have h2 : ceSoftmaxFun p (1 : Fin m → ℝ) = ceSoftmaxFun p 0 := by
    rw [show (1 : Fin m → ℝ) = fun i ↦ (0 : Fin m → ℝ) i + (1 : ℝ) by ext i; simp,
      ceSoftmaxFun_add_const]
  simp only [smul_eq_mul, h1, h2] at hlt
  linarith

/-! ### 6. Concrete `Fin 2` non-vacuity and sharpness witnesses -/

/-- Concrete nonuniform target probability vector `(1/3, 2/3)` on `Fin 2`. -/
noncomputable def witnessProbFin2 : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then (1 / 3 : ℝ) else 2 / 3

/-- Concrete nonzero direction `(1, -1)` in `zeroSumSubspace 2`. -/
noncomputable def witnessZeroSumFin2 : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then (1 : ℝ) else -1

/-- Positive `Fin 2` non-vacuity witness: `witnessProbFin2` is a nonuniform probability vector,
`witnessZeroSumFin2` is nonzero in `zeroSumSubspace 2`, the Hessian quadratic form at `0` is
strictly positive on `witnessZeroSumFin2`, and strict midpoint convexity holds on
`zeroSumSubspace 2`. -/
theorem witness_strictConvex_fin2 :
    (∀ i : Fin 2, 0 ≤ witnessProbFin2 i) ∧
    (∑ i : Fin 2, witnessProbFin2 i = 1) ∧
    witnessZeroSumFin2 ∈ zeroSumSubspace 2 ∧
    witnessZeroSumFin2 ≠ 0 ∧
    0 < witnessZeroSumFin2 ⬝ᵥ
      (ceSoftmaxHessian (Finset.univ.softmax (0 : Fin 2 → ℝ)) *ᵥ witnessZeroSumFin2) ∧
    ceSoftmaxFun witnessProbFin2
        ((1 / 2 : ℝ) • (0 : Fin 2 → ℝ) + (1 / 2 : ℝ) • witnessZeroSumFin2) <
      (1 / 2 : ℝ) * ceSoftmaxFun witnessProbFin2 0 +
        (1 / 2 : ℝ) * ceSoftmaxFun witnessProbFin2 witnessZeroSumFin2 := by
  have hp_nn : ∀ i : Fin 2, 0 ≤ witnessProbFin2 i := fun i ↦ by
    fin_cases i <;> norm_num [witnessProbFin2]
  have hp_sum : ∑ i : Fin 2, witnessProbFin2 i = 1 := by
    simp [Fin.sum_univ_two, witnessProbFin2]
    norm_num
  have hv_mem : witnessZeroSumFin2 ∈ zeroSumSubspace 2 := by
    simp [mem_zeroSumSubspace_iff, Fin.sum_univ_two, witnessZeroSumFin2]
  have hv_ne : witnessZeroSumFin2 ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [witnessZeroSumFin2] at h0
  have hquad_pos :
      0 < witnessZeroSumFin2 ⬝ᵥ
        (ceSoftmaxHessian (Finset.univ.softmax (0 : Fin 2 → ℝ)) *ᵥ witnessZeroSumFin2) := by
    refine pos_dotProduct_ceSoftmaxHessian_mulVec ?_ ?_ hv_mem hv_ne
    · exact fun i ↦ Finset.softmax_pos Finset.univ_nonempty 0 i
    · exact Finset.sum_softmax Finset.univ_nonempty 0
  have hsc := strictConvexOn_zeroSumSubspace_ceSoftmaxFun (by norm_num) hp_sum
  have hlt := hsc.2 (zeroSumSubspace 2).zero_mem hv_mem hv_ne.symm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  exact ⟨hp_nn, hp_sum, hv_mem, hv_ne, hquad_pos, hlt⟩

/-- Negative sharpness witness on `Fin 2`: `(1 : Fin 2 → ℝ)` lies outside `zeroSumSubspace 2` and
annihilates the Hessian quadratic form, so `ceSoftmaxFun witnessProbFin2` is not strictly convex
on all of `Set.univ`. -/
theorem not_strictConvexOn_univ_ceSoftmaxFun_fin2 :
    (1 : Fin 2 → ℝ) ∉ zeroSumSubspace 2 ∧
    (1 : Fin 2 → ℝ) ⬝ᵥ
      (ceSoftmaxHessian (Finset.univ.softmax (0 : Fin 2 → ℝ)) *ᵥ (1 : Fin 2 → ℝ)) = 0 ∧
    ¬ StrictConvexOn ℝ Set.univ (ceSoftmaxFun witnessProbFin2) := by
  refine ⟨?_, ?_, not_strictConvexOn_univ_ceSoftmaxFun (by norm_num) witnessProbFin2⟩
  · simp [mem_zeroSumSubspace_iff]
  · rw [dotProduct_ceSoftmaxHessian_mulVec (Finset.sum_softmax Finset.univ_nonempty 0)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Finset.sum_softmax Finset.univ_nonempty 0]


end Papers.arxiv_2605_12756
