module

public import Papers.arxiv_2609_37197.Preliminaries

/-!
# Failure of the $Q_0$-Property for Nonsymmetric Rank-One Multiplicative Maps

This module formalizes the negative half of the characterization of the $Q_0$-property for rank-one
multiplicative maps $M_A(X) = A X A^\top$ on `Matrix.SymmFrobenius n`:

1. **Symmetry versus linear independence of rank-one outer products**: for nonzero vectors
   `x, y : n → ℝ`, the outer product `Matrix.vecMulVec x y` is symmetric if and only if `x` and `y`
   are linearly dependent (`Papers.arxiv_2609_37197.isSymm_vecMulVec_iff_not_linearIndependent`).
2. **Explicit feasible-yet-unsolvable semidefinite complementarity witnesses**: when `x, y : n → ℝ`
   are linearly independent, Gram–Schmidt orthonormalization produces orthonormal vectors `u, v`
   with $y = \beta_1 u + \beta_2 v$ ($\beta_2 > 0$), reduced via $M_{-A} = M_A$ to $\beta_1 \le 0$.
   In both the orthogonal case ($\beta_1 = 0$) and the oblique case ($\beta_1 < 0$), an explicit
   indefinite symmetric matrix `Q` makes $\mathrm{SDLCP}(M_{x y^\top}, Q)$ feasible along the ray
   $Z_t = t (u - v)(u - v)^\top$ while admitting no complementary solution; see
   `exists_isSDLCPFeasible_and_not_isSDLCPSolvable_vecMulVec_of_linearIndependent`.
3. **Failure of the $Q_0$-property for nonsymmetric rank-one matrices**: $M_{x y^\top}$ fails to
   have the $Q_0$-property whenever `x, y` are linearly independent
   (`Papers.arxiv_2609_37197.not_hasQ0Property_multiplicativeMap_vecMulVec_of_linearIndependent`),
   and hence $M_A$ fails to have the $Q_0$-property for every nonsymmetric rank-one matrix `A`
   (`Papers.arxiv_2609_37197.not_hasQ0Property_multiplicativeMap_of_rank_eq_one_of_not_isSymm`),
   together with concrete `Fin 2` witnesses covering both the orthogonal and non-orthogonal regimes.

## Main declarations

All declarations are placed in `namespace Papers.arxiv_2609_37197`:

- **Symmetry of rank-one outer products**:
  `isSymm_vecMulVec_iff_not_linearIndependent`.
- **Feasible-yet-unsolvable witnesses and failure of the $Q_0$-property**:
  `exists_isSDLCPFeasible_and_not_isSDLCPSolvable_vecMulVec_of_linearIndependent`,
  `not_hasQ0Property_multiplicativeMap_vecMulVec_of_linearIndependent`,
  `not_hasQ0Property_multiplicativeMap_of_rank_eq_one_of_not_isSymm`.
- **Concrete `Fin 2` orthogonal and non-orthogonal benchmarks**:
  `linearIndependent_e0_e1_fin_two`, `rank_vecMulVec_e0_e1_fin_two`,
  `not_isSymm_vecMulVec_e0_e1_fin_two`,
  `not_hasQ0Property_multiplicativeMap_vecMulVec_e0_e1_fin_two`,
  `linearIndependent_e0_neg_one_one_fin_two`,
  `not_hasQ0Property_multiplicativeMap_vecMulVec_e0_neg_one_one_fin_two`.

## Source correspondence

- `arXiv:2609.37197v1`, Section 3 ("$M_A$ is not a $Q_0$-operator, when $A$ is rank one
  nonsymmetric"):
  - Nonsymmetric rank-one statement:
    `isSymm_vecMulVec_iff_not_linearIndependent`,
    `not_hasQ0Property_multiplicativeMap_of_rank_eq_one_of_not_isSymm`.
  - Theorem 3.1 (`\label{thm:notQ0}`) and Case 1 / Case 2 witness constructions:
    `exists_isSDLCPFeasible_and_not_isSDLCPSolvable_vecMulVec_of_linearIndependent`,
    `not_hasQ0Property_multiplicativeMap_vecMulVec_of_linearIndependent`,
    `linearIndependent_e0_e1_fin_two`, `rank_vecMulVec_e0_e1_fin_two`,
    `not_isSymm_vecMulVec_e0_e1_fin_two`,
    `not_hasQ0Property_multiplicativeMap_vecMulVec_e0_e1_fin_two`,
    `linearIndependent_e0_neg_one_one_fin_two`,
    `not_hasQ0Property_multiplicativeMap_vecMulVec_e0_neg_one_one_fin_two`.
-/

@[expose] public section

namespace Papers.arxiv_2609_37197

open Matrix Complementarity

/-! ### Symmetry versus linear independence for rank-one outer products -/

section VecMulVecSymm

/-- For nonzero real vectors `x, y : n → ℝ`, the rank-one outer product `Matrix.vecMulVec x y` is
symmetric if and only if `x` and `y` are not linearly independent over `ℝ`. -/
theorem isSymm_vecMulVec_iff_not_linearIndependent {n : Type*} {x y : n → ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    (Matrix.vecMulVec x y).IsSymm ↔ ¬ LinearIndependent ℝ ![x, y] := by
  rw [linearIndependent_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, not_and,
    not_forall, not_ne_iff]
  refine ⟨fun hsymm _ ↦ ?_, fun hdep ↦ ?_⟩
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy
    have hentry : ∀ i j : n, x i * y j = x j * y i := fun i j ↦ by
      have hij := congrFun (congrFun hsymm j) i
      simpa only [transpose_apply, vecMulVec_apply] using hij
    have hyi₀ : y i₀ ≠ 0 := fun h0 ↦ by
      have h1 := hentry i₀ j₀
      rw [h0, mul_zero] at h1
      exact mul_ne_zero hi₀ hj₀ h1
    refine ⟨x i₀ / y i₀, ?_⟩
    ext k
    simp only [Pi.smul_apply, smul_eq_mul]
    calc (x i₀ / y i₀) * y k
      _ = (x i₀ * y k) / y i₀ := by ring
      _ = (x k * y i₀) / y i₀ := by rw [hentry i₀ k]
      _ = x k := mul_div_cancel_right₀ (x k) hyi₀
  · obtain ⟨a, ha⟩ := hdep hy
    rw [← ha]
    ext i j
    simp only [transpose_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    ring

end VecMulVecSymm

/-! ### Case 1 and Case 2 witnesses and failure of the $Q_0$-property -/

section NonsymmetricRankOne

variable {n : Type*} [Fintype n]

private lemma dotProduct_self_pos_of_ne_zero {x : n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))
    (Ne.symm (dotProduct_self_eq_zero.not.mpr hx))

private lemma vecMulVec_mulVec (x y z : n → ℝ) :
    Matrix.vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_outerSelf_mulVec (w z : n → ℝ) :
    z ⬝ᵥ ((Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 w)).toMatrix *ᵥ z) = (w ⬝ᵥ z) ^ 2 := by
  rw [Matrix.SymmFrobenius.toMatrix_outerSelf, WithLp.ofLp_toLp, vecMulVec_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_comm z w, sq]

private lemma multiplicativeMap_vecMulVec_eq_smul_outerSelf {x y u : n → ℝ} {nx : ℝ}
    (hx : x = nx • u) (hnx : nx ^ 2 = x ⬝ᵥ x) (X : Matrix.SymmFrobenius n) :
    multiplicativeMap (Matrix.vecMulVec x y) X =
      ((x ⬝ᵥ x) * (y ⬝ᵥ (X.toMatrix *ᵥ y))) •
        Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 u) := by
  have hlp : (WithLp.toLp 2 x : EuclideanSpace ℝ n) = nx • WithLp.toLp 2 u := by ext i; simp [hx]
  rw [multiplicativeMap_vecMulVec, hlp, Matrix.SymmFrobenius.outerSelf_smul, hnx, smul_smul,
    mul_comm]

/-- Gram–Schmidt orthonormalization for two linearly independent vectors `x, y : n → ℝ`, producing
orthonormal `u, v : n → ℝ` with `x = ‖x‖ • u` and `y = β₁ • u + β₂ • v` (`β₂ > 0`). -/
private lemma exists_orthonormal_decomp_of_linearIndependent {x y : n → ℝ}
    (hxy : LinearIndependent ℝ ![x, y]) :
    ∃ (u v : n → ℝ) (nx β₁ β₂ : ℝ),
      0 < nx ∧ nx ^ 2 = x ⬝ᵥ x ∧ x = nx • u ∧
      u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ u ⬝ᵥ v = 0 ∧
      0 < β₂ ∧ y = β₁ • u + β₂ • v := by
  have hx : x ≠ 0 := by simpa using hxy.ne_zero (0 : Fin 2)
  have hy : y ≠ 0 := by simpa using hxy.ne_zero (1 : Fin 2)
  have hlin := (linearIndependent_fin2.mp hxy).2
  have hnot_smul : ∀ c : ℝ, c • x ≠ y := fun c hc ↦ by
    rcases eq_or_ne c 0 with rfl | hc0
    · simp only [zero_smul] at hc; exact hy hc.symm
    · refine hlin c⁻¹ ?_
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← hc,
        inv_smul_smul₀ hc0]
  have hxx : 0 < x ⬝ᵥ x := dotProduct_self_pos_of_ne_zero hx
  let nx : ℝ := Real.sqrt (x ⬝ᵥ x)
  have hnx_pos : 0 < nx := Real.sqrt_pos.mpr hxx
  have hnx_sq : nx ^ 2 = x ⬝ᵥ x := Real.sq_sqrt hxx.le
  let u : n → ℝ := nx⁻¹ • x
  have hx_eq : x = nx • u := by simp [u, smul_smul, mul_inv_cancel₀ hnx_pos.ne']
  have huu : u ⬝ᵥ u = 1 := by
    simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← hnx_sq]
    field_simp [hnx_pos.ne']
  let β₁ : ℝ := u ⬝ᵥ y
  let w : n → ℝ := y - β₁ • u
  have huw : u ⬝ᵥ w = 0 := by simp [w, β₁, dotProduct_sub, dotProduct_smul, huu]
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hy_u : y = β₁ • u := sub_eq_zero.mp hw0
    exact hnot_smul (β₁ * nx⁻¹) (by simp [hy_u, u, smul_smul])
  have hww : 0 < w ⬝ᵥ w := dotProduct_self_pos_of_ne_zero hw_ne
  let β₂ : ℝ := Real.sqrt (w ⬝ᵥ w)
  have hβ₂_pos : 0 < β₂ := Real.sqrt_pos.mpr hww
  have hβ₂_sq : β₂ ^ 2 = w ⬝ᵥ w := Real.sq_sqrt hww.le
  let v : n → ℝ := β₂⁻¹ • w
  have hvv : v ⬝ᵥ v = 1 := by
    simp only [v, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← hβ₂_sq]
    field_simp [hβ₂_pos.ne']
  have huv : u ⬝ᵥ v = 0 := by simp [v, dotProduct_smul, huw]
  have hy_eq : y = β₁ • u + β₂ • v := by simp [v, w, smul_smul, mul_inv_cancel₀ hβ₂_pos.ne']
  exact ⟨u, v, nx, β₁, β₂, hnx_pos, hnx_sq, hx_eq, huu, hvv, huv, hβ₂_pos, hy_eq⟩

/-- Orthogonal regime (`y = β₂ • v`): for `Q = -α • u uᵀ + η • v vᵀ` with `0 < α` and `0 < η`,
every `Z_t = t • (u - v)(u - v)ᵀ` with `α / (β₂ ^ 2 * (x ⬝ᵥ x)) ≤ t` is feasible for
$\mathrm{SDLCP}(M_{x y^\top}, Q)$, whereas $\mathrm{SDLCP}(M_{x y^\top}, Q)$ is unsolvable. -/
private lemma case1_feasiblePt_and_not_solvable {x y u v : n → ℝ} {nx β₂ α η t : ℝ}
    (hnx_pos : 0 < nx) (hnx_sq : nx ^ 2 = x ⬝ᵥ x) (hx_eq : x = nx • u)
    (huu : u ⬝ᵥ u = 1) (hvv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0)
    (hβ₂_pos : 0 < β₂) (hy_eq : y = β₂ • v) (hα : 0 < α) (hη : 0 < η)
    (ht : α / (β₂ ^ 2 * (x ⬝ᵥ x)) ≤ t) :
    let Q : Matrix.SymmFrobenius n :=
      -α • Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 u) +
        η • Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 v)
    let Z : Matrix.SymmFrobenius n :=
      t • Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (u - v))
    IsSDLCPFeasiblePt (multiplicativeMap (Matrix.vecMulVec x y)) Q Z ∧
      ¬ IsSDLCPSolvable (multiplicativeMap (Matrix.vecMulVec x y)) Q := by
  intro Q Z
  have hxx_pos : 0 < x ⬝ᵥ x := hnx_sq ▸ sq_pos_of_pos hnx_pos
  have hlam_pos : 0 < β₂ ^ 2 * (x ⬝ᵥ x) := mul_pos (sq_pos_of_pos hβ₂_pos) hxx_pos
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos hα hlam_pos) ht
  have hlam_t : α ≤ (β₂ ^ 2 * (x ⬝ᵥ x)) * t := by linarith [(div_le_iff₀ hlam_pos).mp ht]
  refine ⟨?_, ?_⟩
  · rw [isSDLCPFeasiblePt_iff]
    refine ⟨?_, ?_⟩
    · rw [show Z.toMatrix =
          t • (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (u - v))).toMatrix from
        map_smul _ _ _]
      exact (Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf _).smul ht_pos.le
    · have huv_y : (u - v) ⬝ᵥ y = -β₂ := by
        simp [hy_eq, sub_dotProduct, dotProduct_smul, huv, hvv]
      have hyZy : y ⬝ᵥ (Z.toMatrix *ᵥ y) = t * β₂ ^ 2 := by
        simp only [Z, map_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          dotProduct_outerSelf_mulVec, huv_y]
        ring
      have hWZ : multiplicativeMap (Matrix.vecMulVec x y) Z + Q =
          ((β₂ ^ 2 * (x ⬝ᵥ x)) * t - α) • Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 u) +
            η • Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 v) := by
        rw [multiplicativeMap_vecMulVec_eq_smul_outerSelf hx_eq hnx_sq Z, hyZy]
        dsimp only [Q]
        module
      rw [hWZ, map_add, map_smul, map_smul]
      exact ((Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf _).smul
        (sub_nonneg.mpr hlam_t)).add
          ((Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf _).smul hη.le)
  · rw [isSDLCPSolvable_iff]
    rintro ⟨X, hsol⟩
    set δ : ℝ := (x ⬝ᵥ x) * (y ⬝ᵥ (X.toMatrix *ᵥ y))
    have hW : multiplicativeMap (Matrix.vecMulVec x y) X + Q =
        (δ - α) • Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 u) +
          η • Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 v) := by
      rw [multiplicativeMap_vecMulVec_eq_smul_outerSelf hx_eq hnx_sq X]
      dsimp only [Q, δ]
      module
    have huWu_nn := hsol.posSemidef_add.dotProduct_mulVec_nonneg u
    have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm, huv]
    have huWu_eq : star u ⬝ᵥ
        ((multiplicativeMap (Matrix.vecMulVec x y) X + Q).toMatrix *ᵥ u) =
        δ - α := by
      rw [star_trivial, hW, map_add, map_smul, map_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, dotProduct_outerSelf_mulVec, dotProduct_outerSelf_mulVec, huu, hvu]
      ring
    have hδα : 0 ≤ δ - α := by linarith
    have hinner := hsol.inner_eq_zero
    rw [hW, inner_add_right, inner_smul_right, inner_smul_right,
      Matrix.SymmFrobenius.inner_outerSelf_right, Matrix.SymmFrobenius.inner_outerSelf_right,
      WithLp.ofLp_toLp, WithLp.ofLp_toLp] at hinner
    have huXu_nn : 0 ≤ u ⬝ᵥ (X.toMatrix *ᵥ u) := by
      simpa only [star_trivial] using hsol.posSemidef_left.dotProduct_mulVec_nonneg u
    have hvXv_nn : 0 ≤ v ⬝ᵥ (X.toMatrix *ᵥ v) := by
      simpa only [star_trivial] using hsol.posSemidef_left.dotProduct_mulVec_nonneg v
    have hvXv_zero : v ⬝ᵥ (X.toMatrix *ᵥ v) = 0 := by
      nlinarith [mul_nonneg hδα huXu_nn, mul_nonneg hη.le hvXv_nn]
    have hyXy_zero : y ⬝ᵥ (X.toMatrix *ᵥ y) = 0 := by
      simp [hy_eq, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, hvXv_zero]
    have hδ_zero : δ = 0 := by simp [δ, hyXy_zero]
    linarith

/-- Oblique regime ($\beta_1 < 0$): with `η = -β₁ / β₂ > 0` and
`Q = -(α + η ^ 2) • u uᵀ + (η • u - v)(η • u - v)ᵀ` (whose matrix is
`-α • u uᵀ - η • (u vᵀ + v uᵀ) + v vᵀ`), every `Z_t = t • (u - v)(u - v)ᵀ` with
`(α + η ^ 2) / ((β₁ - β₂) ^ 2 * (x ⬝ᵥ x)) ≤ t` is feasible for $\mathrm{SDLCP}(M_{x y^\top}, Q)$,
whereas $\mathrm{SDLCP}(M_{x y^\top}, Q)$ is unsolvable. -/
private lemma case2_feasiblePt_and_not_solvable {x y u v : n → ℝ} {nx β₁ β₂ α t : ℝ}
    (hnx_pos : 0 < nx) (hnx_sq : nx ^ 2 = x ⬝ᵥ x) (hx_eq : x = nx • u)
    (huu : u ⬝ᵥ u = 1) (hvv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0)
    (hβ₁_neg : β₁ < 0) (hβ₂_pos : 0 < β₂) (hy_eq : y = β₁ • u + β₂ • v) (hα : 0 < α)
    (ht : (α + (-β₁ / β₂) ^ 2) / ((β₁ - β₂) ^ 2 * (x ⬝ᵥ x)) ≤ t) :
    let η : ℝ := -β₁ / β₂
    let Q : Matrix.SymmFrobenius n :=
      -(α + η ^ 2) • Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 u) +
        Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (η • u - v))
    let Z : Matrix.SymmFrobenius n :=
      t • Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (u - v))
    Q.toMatrix =
        -α • Matrix.vecMulVec u u - η • (Matrix.vecMulVec u v + Matrix.vecMulVec v u) +
          Matrix.vecMulVec v v ∧
      IsSDLCPFeasiblePt (multiplicativeMap (Matrix.vecMulVec x y)) Q Z ∧
      ¬ IsSDLCPSolvable (multiplicativeMap (Matrix.vecMulVec x y)) Q := by
  intro η Q Z
  have hxx_pos : 0 < x ⬝ᵥ x := by
    rw [← hnx_sq]
    exact sq_pos_of_pos hnx_pos
  have hdiff_neg : β₁ - β₂ < 0 := by linarith
  have hlam_pos : 0 < (β₁ - β₂) ^ 2 * (x ⬝ᵥ x) :=
    mul_pos (sq_pos_of_neg hdiff_neg) hxx_pos
  have hαη_pos : 0 < α + η ^ 2 := add_pos_of_pos_of_nonneg hα (sq_nonneg η)
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos hαη_pos hlam_pos) ht
  have hlam_t : α + η ^ 2 ≤ ((β₁ - β₂) ^ 2 * (x ⬝ᵥ x)) * t := by
    have h1 := (div_le_iff₀ hlam_pos).mp ht
    linarith
  have hv_u : v ⬝ᵥ u = 0 := by rw [dotProduct_comm, huv]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [Q, map_add, map_smul, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply]
    ring
  · rw [isSDLCPFeasiblePt_iff]
    refine ⟨?_, ?_⟩
    · rw [show Z.toMatrix =
          t • (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (u - v))).toMatrix from
        map_smul _ _ _]
      exact (Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf _).smul ht_pos.le
    · have huv_y : (u - v) ⬝ᵥ y = β₁ - β₂ := by
        simp only [hy_eq, sub_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul, huu, hvv,
          huv, hv_u]
        ring
      have hyZy : y ⬝ᵥ (Z.toMatrix *ᵥ y) = t * (β₁ - β₂) ^ 2 := by
        simp only [Z, map_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          dotProduct_outerSelf_mulVec, huv_y]
      have hWZ : multiplicativeMap (Matrix.vecMulVec x y) Z + Q =
          (((β₁ - β₂) ^ 2 * (x ⬝ᵥ x)) * t - (α + η ^ 2)) •
            Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 u) +
            Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (η • u - v)) := by
        rw [multiplicativeMap_vecMulVec_eq_smul_outerSelf hx_eq hnx_sq Z, hyZy]
        dsimp only [Q]
        module
      rw [hWZ, map_add, map_smul]
      exact ((Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf _).smul
        (sub_nonneg.mpr hlam_t)).add (Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf _)
  · rw [isSDLCPSolvable_iff]
    rintro ⟨X, hsol⟩
    set δ : ℝ := (x ⬝ᵥ x) * (y ⬝ᵥ (X.toMatrix *ᵥ y))
    let w : n → ℝ := η • u - v
    have hW : multiplicativeMap (Matrix.vecMulVec x y) X + Q =
        (δ - α - η ^ 2) • Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 u) +
          Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 w) := by
      rw [multiplicativeMap_vecMulVec_eq_smul_outerSelf hx_eq hnx_sq X]
      dsimp only [Q, δ, w]
      module
    let z : n → ℝ := u + η • v
    have huz : u ⬝ᵥ z = 1 := by
      simp [z, dotProduct_add, dotProduct_smul, huu, huv]
    have hwz : w ⬝ᵥ z = 0 := by
      simp only [w, z, sub_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, huu, hvv, huv, hv_u]
      ring
    have hzWz_nn := hsol.posSemidef_add.dotProduct_mulVec_nonneg z
    have hzWz_eq : star z ⬝ᵥ
        ((multiplicativeMap (Matrix.vecMulVec x y) X + Q).toMatrix *ᵥ z) =
        δ - α - η ^ 2 := by
      rw [star_trivial, hW, map_add, map_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_outerSelf_mulVec,
        dotProduct_outerSelf_mulVec, huz, hwz]
      ring
    have hδ_bound : 0 ≤ δ - α - η ^ 2 := by linarith
    have hinner := hsol.inner_eq_zero
    rw [hW, inner_add_right, inner_smul_right,
      Matrix.SymmFrobenius.inner_outerSelf_right, Matrix.SymmFrobenius.inner_outerSelf_right,
      WithLp.ofLp_toLp, WithLp.ofLp_toLp] at hinner
    have huXu_nn : 0 ≤ u ⬝ᵥ (X.toMatrix *ᵥ u) := by
      simpa only [star_trivial] using hsol.posSemidef_left.dotProduct_mulVec_nonneg u
    have hwXw_nn : 0 ≤ w ⬝ᵥ (X.toMatrix *ᵥ w) := by
      simpa only [star_trivial] using hsol.posSemidef_left.dotProduct_mulVec_nonneg w
    have hwXw_zero : w ⬝ᵥ (X.toMatrix *ᵥ w) = 0 := by
      nlinarith [mul_nonneg hδ_bound huXu_nn]
    have hy_smul : y = (-β₂) • w := by
      ext i
      simp only [hy_eq, w, η, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hβ₂_pos.ne']
      ring
    have hyXy_zero : y ⬝ᵥ (X.toMatrix *ᵥ y) = 0 := by
      rw [hy_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, hwXw_zero, smul_zero,
        smul_zero]
    have hδ_zero : δ = 0 := by simp [δ, hyXy_zero]
    nlinarith [sq_nonneg η]

/-- When `x, y : n → ℝ` are linearly independent, there exists a symmetric matrix
`Q : Matrix.SymmFrobenius n` such that $\mathrm{SDLCP}(M_{x y^\top}, Q)$ is feasible yet admits no
complementary solution. -/
theorem exists_isSDLCPFeasible_and_not_isSDLCPSolvable_vecMulVec_of_linearIndependent
    {x y : n → ℝ} (hxy : LinearIndependent ℝ ![x, y]) :
    ∃ Q : Matrix.SymmFrobenius n,
      IsSDLCPFeasible (multiplicativeMap (Matrix.vecMulVec x y)) Q ∧
      ¬ IsSDLCPSolvable (multiplicativeMap (Matrix.vecMulVec x y)) Q := by
  obtain ⟨u, v, nx, β₁, β₂, hnx_pos, hnx_sq, hx_eq, huu, hvv, huv, hβ₂_pos, hy_eq⟩ :=
    exists_orthonormal_decomp_of_linearIndependent hxy
  rcases lt_trichotomy β₁ 0 with hβ₁_neg | rfl | hβ₁_pos
  · obtain ⟨-, hfeas, hnsolv⟩ :=
      case2_feasiblePt_and_not_solvable hnx_pos hnx_sq hx_eq huu hvv huv hβ₁_neg hβ₂_pos hy_eq
        one_pos (le_refl _)
    exact ⟨_, isSDLCPFeasible_iff.mpr ⟨_, hfeas⟩, hnsolv⟩
  · have hy0 : y = β₂ • v := by simp [hy_eq]
    obtain ⟨hfeas, hnsolv⟩ :=
      case1_feasiblePt_and_not_solvable hnx_pos hnx_sq hx_eq huu hvv huv hβ₂_pos hy0
        one_pos one_pos (le_refl _)
    exact ⟨_, isSDLCPFeasible_iff.mpr ⟨_, hfeas⟩, hnsolv⟩
  · have hneg_vec : Matrix.vecMulVec x (-y) = -Matrix.vecMulVec x y := by
      ext i j
      simp [Matrix.vecMulVec_apply]
    have hneg_map :
        multiplicativeMap (Matrix.vecMulVec x (-y)) =
          multiplicativeMap (Matrix.vecMulVec x y) := by
      rw [hneg_vec, multiplicativeMap_neg]
    have hvv' : (-v) ⬝ᵥ (-v) = 1 := by simp [hvv]
    have huv' : u ⬝ᵥ (-v) = 0 := by simp [huv]
    have hβ₁_neg' : -β₁ < 0 := neg_lt_zero.mpr hβ₁_pos
    have hy_eq' : -y = (-β₁) • u + β₂ • (-v) := by
      ext i
      simp only [hy_eq, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    obtain ⟨-, hfeas, hnsolv⟩ :=
      case2_feasiblePt_and_not_solvable hnx_pos hnx_sq hx_eq huu hvv' huv' hβ₁_neg' hβ₂_pos
        hy_eq' one_pos (le_refl _)
    rw [hneg_map] at hfeas hnsolv
    exact ⟨_, isSDLCPFeasible_iff.mpr ⟨_, hfeas⟩, hnsolv⟩

/-- For linearly independent vectors `x, y : n → ℝ`, the rank-one multiplicative map
`multiplicativeMap (Matrix.vecMulVec x y)` does not have the $Q_0$-property. -/
theorem not_hasQ0Property_multiplicativeMap_vecMulVec_of_linearIndependent {x y : n → ℝ}
    (hxy : LinearIndependent ℝ ![x, y]) :
    ¬ HasQ0Property (multiplicativeMap (Matrix.vecMulVec x y)) := by
  intro hQ0
  obtain ⟨Q, hfeas, hnsolv⟩ :=
    exists_isSDLCPFeasible_and_not_isSDLCPSolvable_vecMulVec_of_linearIndependent hxy
  exact hnsolv (hasQ0Property_iff.mp hQ0 Q hfeas)

/-- Whenever `A : Matrix n n ℝ` is a nonsymmetric rank-one matrix, the multiplicative map $M_A$
does not possess the $Q_0$-property. -/
theorem not_hasQ0Property_multiplicativeMap_of_rank_eq_one_of_not_isSymm {A : Matrix n n ℝ}
    (hA_rank : A.rank = 1) (hA_not_symm : ¬ A.IsSymm) :
    ¬ HasQ0Property (multiplicativeMap A) := by
  obtain ⟨x, y, hx, hy, rfl⟩ := exists_vecMulVec_of_rank_eq_one hA_rank
  have hxy : LinearIndependent ℝ ![x, y] :=
    not_not.mp ((isSymm_vecMulVec_iff_not_linearIndependent hx hy).not.mp hA_not_symm)
  exact not_hasQ0Property_multiplicativeMap_vecMulVec_of_linearIndependent hxy

end NonsymmetricRankOne

/-! ### Concrete `Fin 2` benchmarks -/

section FinTwoBenchmarks

/-- The standard basis pair `![1, 0], ![0, 1]` in `Fin 2 → ℝ` is linearly independent over `ℝ`. -/
theorem linearIndependent_e0_e1_fin_two :
    LinearIndependent ℝ ![![(1 : ℝ), 0], ![0, 1]] := by
  rw [linearIndependent_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨fun h0 ↦ one_ne_zero (α := ℝ) (by simpa using congrFun h0 (1 : Fin 2)), fun a ha ↦ ?_⟩
  exact zero_ne_one (α := ℝ) (by simpa using congrFun ha (0 : Fin 2))

/-- The nonsymmetric outer product `vecMulVec ![1, 0] ![0, 1]` on `Fin 2` has rank `1`. -/
theorem rank_vecMulVec_e0_e1_fin_two :
    (Matrix.vecMulVec ![(1 : ℝ), 0] ![0, 1]).rank = 1 :=
  rank_vecMulVec_of_ne_zero
    (fun h0 ↦ one_ne_zero (α := ℝ) (by simpa using congrFun h0 (0 : Fin 2)))
    (fun h0 ↦ one_ne_zero (α := ℝ) (by simpa using congrFun h0 (1 : Fin 2)))

/-- The outer product `vecMulVec ![1, 0] ![0, 1]` on `Fin 2` is not symmetric. -/
theorem not_isSymm_vecMulVec_e0_e1_fin_two :
    ¬ (Matrix.vecMulVec ![(1 : ℝ), 0] ![0, 1]).IsSymm := by
  rw [isSymm_vecMulVec_iff_not_linearIndependent
    (fun h0 ↦ one_ne_zero (α := ℝ) (by simpa using congrFun h0 (0 : Fin 2)))
    (fun h0 ↦ one_ne_zero (α := ℝ) (by simpa using congrFun h0 (1 : Fin 2)))]
  exact not_not.mpr linearIndependent_e0_e1_fin_two

/-- Concrete orthogonal benchmark on `Fin 2`: the rank-one multiplicative map associated with
`vecMulVec ![1, 0] ![0, 1]` fails to have the $Q_0$-property. -/
theorem not_hasQ0Property_multiplicativeMap_vecMulVec_e0_e1_fin_two :
    ¬ HasQ0Property
      (multiplicativeMap (Matrix.vecMulVec ![(1 : ℝ), 0] ![0, 1])) :=
  not_hasQ0Property_multiplicativeMap_vecMulVec_of_linearIndependent
    linearIndependent_e0_e1_fin_two

/-- The non-orthogonal pair `![1, 0], ![-1, 1]` in `Fin 2 → ℝ` is linearly independent over `ℝ`. -/
theorem linearIndependent_e0_neg_one_one_fin_two :
    LinearIndependent ℝ ![![(1 : ℝ), 0], ![-1, 1]] := by
  rw [linearIndependent_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨fun h0 ↦ one_ne_zero (α := ℝ) (by simpa using congrFun h0 (1 : Fin 2)), fun a ha ↦ ?_⟩
  have ha0 : a * (-1) = 1 := by simpa using congrFun ha (0 : Fin 2)
  have ha1 : a * 1 = 0 := by simpa using congrFun ha (1 : Fin 2)
  linarith

/-- Concrete non-orthogonal (oblique) benchmark on `Fin 2`: the rank-one multiplicative map
associated with `vecMulVec ![1, 0] ![-1, 1]` fails to have the $Q_0$-property. -/
theorem not_hasQ0Property_multiplicativeMap_vecMulVec_e0_neg_one_one_fin_two :
    ¬ HasQ0Property
      (multiplicativeMap (Matrix.vecMulVec ![(1 : ℝ), 0] ![-1, 1])) :=
  not_hasQ0Property_multiplicativeMap_vecMulVec_of_linearIndependent
    linearIndependent_e0_neg_one_one_fin_two

end FinTwoBenchmarks

end Papers.arxiv_2609_37197
