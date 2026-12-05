module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umesh Vaidya, "Discovering the
   Kalman-Bucy-Koopman Filter", arXiv:2606.30487v1, https://arxiv.org/abs/2606.30487. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2606_30487.MatrixBridge

/-!
# Output Spanning Assumption and Least-Squares Koopman Projection

Formalization of Assumption 3 and the $L^2$ and empirical least-squares
output projection normal equations in Section III (lines 771–802) of Umesh Vaidya, *"Discovering
the Kalman-Bucy-Koopman Filter"* (`arXiv:2606.30487v1`):

* Output spanning predicate `IsInEigenfunctionSpanOn`: `h(x) = C Φ(x)` on `Ω`;
* $L^2$ projection objective `leastSquaresCostL2`, Gram matrix `gramMatrixL2`, cross-correlation
  vector `crossVecL2`, positive semidefiniteness, normal equation optimality, and inverse
  minimizer formula;
* Empirical sample-based Gram matrix `gramMatrixEmpirical`, cross-correlation
  `crossVecEmpirical`, and normal equation optimality.

## Main declarations

* `IsInEigenfunctionSpanOn`, `isInEigenfunctionSpanOn_def`, `isInEigenfunctionSpanOn_iff`:
  output spanning predicate.
* `leastSquaresCostL2`, `gramMatrixL2`, `crossVecL2`, `gramMatrixL2_posSemidef`,
  `leastSquaresCostL2_normalEq_iff`, `leastSquaresCostL2_isMinOn_inv`: $L^2$ normal equations.
* `gramMatrixEmpirical`, `crossVecEmpirical`, `leastSquaresCostEmpirical`,
  `gramMatrixEmpirical_posSemidef`, `leastSquaresCostEmpirical_normalEq_iff`,
  `leastSquaresCostEmpirical_isMinOn_inv`: empirical least-squares normal equations.

## Source correspondence

Corresponds to `NonlinearEstimation.tex`, Section III (lines
771–802): Assumption 3 and Eqs. (36)–(39).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2606_30487

section LeastSquaresOutputProjection

/-- Predicate asserting that the output map `h` lies in the linear span of the Koopman
eigenfunction map `Φ` on `Ω` via coefficient matrix `C`, i.e., `h(x) = C Φ(x)` for all `x ∈ Ω`. -/
def IsInEigenfunctionSpanOn {n p : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (C : Matrix (Fin p) (Fin n) ℝ) : Prop :=
  ∀ x ∈ Ω, h x = matCLM C (Φ x)

/-- Definitional unfolding of `IsInEigenfunctionSpanOn`. -/
theorem isInEigenfunctionSpanOn_def {n p : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (C : Matrix (Fin p) (Fin n) ℝ) :
    IsInEigenfunctionSpanOn Φ h Ω C = (∀ x ∈ Ω, h x = matCLM C (Φ x)) := rfl

@[simp, grind =]
theorem isInEigenfunctionSpanOn_iff {n p : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {C : Matrix (Fin p) (Fin n) ℝ} :
    IsInEigenfunctionSpanOn Φ h Ω C ↔ ∀ x ∈ Ω, h x = matCLM C (Φ x) := Iff.rfl

private lemma real_inner_eq_sum {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = ∑ j : Fin n, u.ofLp j * v.ofLp j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dotProduct]

private lemma integrable_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hsub : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).fun_add hsub

private lemma quad_min_of_normal_iff {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG_psd : G.PosSemidef) (b : EuclideanSpace ℝ (Fin n)) (c₀ : ℝ)
    {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : ∀ c, J c = c₀ - 2 * ⟪c, b⟫_ℝ + ⟪c, matCLM G c⟫_ℝ)
    (cStar : EuclideanSpace ℝ (Fin n)) :
    matCLM G cStar = b ↔ IsMinOn J Set.univ cStar := by
  have hG_symm : G.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG_psd.isHermitian
  have hadj : ∀ u v : EuclideanSpace ℝ (Fin n),
      ⟪u, matCLM G v⟫_ℝ = ⟪v, matCLM G u⟫_ℝ := fun u v ↦ by
    conv_lhs => rw [← hG_symm.eq, ← matCLM_adjoint]
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hdiff : ∀ c w : EuclideanSpace ℝ (Fin n),
      J (c + w) - J c =
        2 * ⟪w, matCLM G c - b⟫_ℝ + ⟪w, matCLM G w⟫_ℝ := fun c w ↦ by
    rw [hJ (c + w), hJ c]
    simp only [map_add, inner_add_left, inner_add_right, inner_sub_right, hadj c w]
    ring
  constructor
  · intro hnorm
    rw [isMinOn_univ_iff]
    intro c
    have hc : J c = J cStar + ⟪c - cStar, matCLM G (c - cStar)⟫_ℝ := by
      have h1 := hdiff cStar (c - cStar)
      rw [add_sub_cancel, hnorm, sub_self, inner_zero_right, mul_zero, zero_add] at h1
      linarith
    have hnn : 0 ≤ ⟪c - cStar, matCLM G (c - cStar)⟫_ℝ := by
      rw [real_inner_comm]
      simpa only [RCLike.re_to_real, ContinuousLinearMap.reApplyInnerSelf_apply] using
        (posSemidef_iff_isPositive_matCLM.mp hG_psd).re_inner_nonneg_left (c - cStar)
    linarith
  · intro hmin
    rw [isMinOn_univ_iff] at hmin
    set r : EuclideanSpace ℝ (Fin n) := matCLM G cStar - b
    by_contra hr
    have hr_ne : r ≠ 0 := sub_ne_zero.mpr hr
    have hrG_nn : 0 ≤ ⟪r, matCLM G r⟫_ℝ := by
      rw [real_inner_comm]
      simpa only [RCLike.re_to_real, ContinuousLinearMap.reApplyInnerSelf_apply] using
        (posSemidef_iff_isPositive_matCLM.mp hG_psd).re_inner_nonneg_left r
    let D : ℝ := ⟪r, matCLM G r⟫_ℝ + 1
    have hD_pos : 0 < D := by linarith
    let eps : ℝ := -(‖r‖ ^ 2 / D)
    have hquad := hdiff cStar (eps • r)
    have hge : 0 ≤ J (cStar + eps • r) - J cStar := sub_nonneg.mpr (hmin _)
    rw [hquad, map_smul, inner_smul_left, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hge
    have hval : 2 * (eps * ‖r‖ ^ 2) + eps * (eps * ⟪r, matCLM G r⟫_ℝ) =
        (‖r‖ ^ 4 / D) * (-2 + ⟪r, matCLM G r⟫_ℝ / D) := by
      dsimp only [eps]
      field_simp
    have hlt : (‖r‖ ^ 4 / D) * (-2 + ⟪r, matCLM G r⟫_ℝ / D) < 0 := by
      have hfrac : ⟪r, matCLM G r⟫_ℝ / D < 1 :=
        (div_lt_one hD_pos).mpr (by dsimp only [D]; linarith)
      have hnum : 0 < ‖r‖ ^ 4 / D := div_pos (pow_pos (norm_pos_iff.mpr hr_ne) 4) hD_pos
      exact mul_neg_of_pos_of_neg hnum (by linarith)
    linarith

/-- $L^2$ least-squares objective `∫ x, (hᵢ x - ⟪c, Φ x⟫)²` (`eq:optimization_prob`, line 781). -/
noncomputable def leastSquaresCostL2 {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hᵢ : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x, (hᵢ x - ⟪c, Φ x⟫_ℝ) ^ 2

/-- $L^2$ Gram matrix `G = ∫ Φ(x) Φ(x)ᵀ dx` (`eq:Gb_definition`, line 792). -/
noncomputable def gramMatrixL2 {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ ∫ x, (Φ x).ofLp j * (Φ x).ofLp k

/-- $L^2$ cross-correlation vector `bᵢ = ∫ Φ(x) hᵢ(x) dx` (`eq:Gb_definition`, line 792). -/
noncomputable def crossVecL2 {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hᵢ : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ ∫ x, (Φ x).ofLp j * hᵢ x

/-- Symmetry and positive semidefiniteness of `gramMatrixL2 Φ` under pairwise product
integrability. -/
theorem gramMatrixL2_posSemidef {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ_int : ∀ j k : Fin n, Integrable (fun x ↦ (Φ x).ofLp j * (Φ x).ofLp k)) :
    (gramMatrixL2 Φ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun u ↦ ?_⟩
  · ext j k
    simp only [Matrix.conjTranspose_apply, star_trivial, gramMatrixL2, Matrix.of_apply, mul_comm]
  · have hid : star u ⬝ᵥ (gramMatrixL2 Φ *ᵥ u) = ∫ x, ⟪WithLp.toLp 2 u, Φ x⟫_ℝ ^ 2 := by
      have h1 : star u ⬝ᵥ (gramMatrixL2 Φ *ᵥ u) =
          ∑ j : Fin n, ∑ k : Fin n, ∫ x, (u j * u k) * ((Φ x).ofLp j * (Φ x).ofLp k) := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, gramMatrixL2, Matrix.of_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        calc u j * ((∫ x, (Φ x).ofLp j * (Φ x).ofLp k) * u k)
            = (u j * u k) * ∫ x, (Φ x).ofLp j * (Φ x).ofLp k := by ring
          _ = ∫ x, (u j * u k) * ((Φ x).ofLp j * (Φ x).ofLp k) :=
              (integral_const_mul _ _).symm
      have h2 : (∫ x, ⟪WithLp.toLp 2 u, Φ x⟫_ℝ ^ 2) =
          ∑ j : Fin n, ∑ k : Fin n, ∫ x, (u j * u k) * ((Φ x).ofLp j * (Φ x).ofLp k) := by
        have hfn : (fun x ↦ ⟪WithLp.toLp 2 u, Φ x⟫_ℝ ^ 2) =
            fun x ↦ ∑ j : Fin n, ∑ k : Fin n, (u j * u k) * ((Φ x).ofLp j * (Φ x).ofLp k) := by
          ext x
          rw [real_inner_eq_sum]
          simp only [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        rw [hfn, integral_finsetSum _ fun j _ ↦ integrable_sum fun k _ ↦
          (hΦ_int j k).const_mul (u j * u k)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact integral_finsetSum _ fun k _ ↦ (hΦ_int j k).const_mul (u j * u k)
      exact h1.trans h2.symm
    rw [hid]
    exact integral_nonneg fun x ↦ sq_nonneg _

private lemma leastSquaresCostL2_expansion {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hᵢ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_int : Integrable (fun x ↦ hᵢ x ^ 2))
    (hcross_int : ∀ j : Fin n, Integrable (fun x ↦ (Φ x).ofLp j * hᵢ x))
    (hΦ_int : ∀ j k : Fin n, Integrable (fun x ↦ (Φ x).ofLp j * (Φ x).ofLp k))
    (c : EuclideanSpace ℝ (Fin n)) :
    leastSquaresCostL2 Φ hᵢ c =
      (∫ x, hᵢ x ^ 2) - 2 * ⟪c, crossVecL2 Φ hᵢ⟫_ℝ +
        ⟪c, matCLM (gramMatrixL2 Φ) c⟫_ℝ := by
  have hcΦ_h : Integrable (fun x ↦ 2 * ⟪c, Φ x⟫_ℝ * hᵢ x) := by
    have hfn : (fun x ↦ 2 * ⟪c, Φ x⟫_ℝ * hᵢ x) =
        fun x ↦ ∑ j : Fin n, (2 * c.ofLp j) * ((Φ x).ofLp j * hᵢ x) := by
      ext x
      rw [real_inner_eq_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfn]
    exact integrable_sum fun j _ ↦ (hcross_int j).const_mul _
  have hcΦ_sq : Integrable (fun x ↦ ⟪c, Φ x⟫_ℝ ^ 2) := by
    have hfn : (fun x ↦ ⟪c, Φ x⟫_ℝ ^ 2) =
        fun x ↦ ∑ j : Fin n, ∑ k : Fin n,
          (c.ofLp j * c.ofLp k) * ((Φ x).ofLp j * (Φ x).ofLp k) := by
      ext x
      rw [real_inner_eq_sum]
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfn]
    exact integrable_sum fun j _ ↦ integrable_sum fun k _ ↦ (hΦ_int j k).const_mul _
  have hh_sub : Integrable (fun x ↦ hᵢ x ^ 2 - 2 * ⟪c, Φ x⟫_ℝ * hᵢ x) :=
    hh_int.sub hcΦ_h
  have hid : (fun x ↦ (hᵢ x - ⟪c, Φ x⟫_ℝ) ^ 2) =
      fun x ↦ (hᵢ x ^ 2 - 2 * ⟪c, Φ x⟫_ℝ * hᵢ x) + ⟪c, Φ x⟫_ℝ ^ 2 := by
    ext x
    ring
  rw [leastSquaresCostL2, hid, integral_add hh_sub hcΦ_sq, integral_sub hh_int hcΦ_h]
  have h1 : (∫ x, 2 * ⟪c, Φ x⟫_ℝ * hᵢ x) = 2 * ⟪c, crossVecL2 Φ hᵢ⟫_ℝ := by
    have hfn : (fun x ↦ 2 * ⟪c, Φ x⟫_ℝ * hᵢ x) =
        fun x ↦ ∑ j : Fin n, (2 * c.ofLp j) * ((Φ x).ofLp j * hᵢ x) := by
      ext x
      rw [real_inner_eq_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfn, integral_finsetSum _ fun j _ ↦ (hcross_int j).const_mul _]
    simp only [integral_const_mul, real_inner_eq_sum, crossVecL2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∫ x, ⟪c, Φ x⟫_ℝ ^ 2) = ⟪c, matCLM (gramMatrixL2 Φ) c⟫_ℝ := by
    have hfn : (fun x ↦ ⟪c, Φ x⟫_ℝ ^ 2) =
        fun x ↦ ∑ j : Fin n, ∑ k : Fin n,
          (c.ofLp j * c.ofLp k) * ((Φ x).ofLp j * (Φ x).ofLp k) := by
      ext x
      rw [real_inner_eq_sum]
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfn, integral_finsetSum _ fun j _ ↦ integrable_sum fun k _ ↦ (hΦ_int j k).const_mul _]
    simp only [inner_matCLM_right, dotProduct, Matrix.mulVec, gramMatrixL2, Matrix.of_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ (hΦ_int j k).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul]
    ring
  rw [h1, h2]

/-- **$L^2$ normal equation optimality (`eq:step2`, line 789)**: `G c* = bᵢ` iff `c*` globally
minimizes `leastSquaresCostL2 Φ hᵢ`. -/
theorem leastSquaresCostL2_normalEq_iff {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hᵢ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_int : Integrable (fun x ↦ hᵢ x ^ 2))
    (hcross_int : ∀ j : Fin n, Integrable (fun x ↦ (Φ x).ofLp j * hᵢ x))
    (hΦ_int : ∀ j k : Fin n, Integrable (fun x ↦ (Φ x).ofLp j * (Φ x).ofLp k))
    (cStar : EuclideanSpace ℝ (Fin n)) :
    matCLM (gramMatrixL2 Φ) cStar = crossVecL2 Φ hᵢ ↔
      IsMinOn (leastSquaresCostL2 Φ hᵢ) Set.univ cStar :=
  quad_min_of_normal_iff (gramMatrixL2_posSemidef hΦ_int) (crossVecL2 Φ hᵢ)
    (∫ x, hᵢ x ^ 2) (leastSquaresCostL2_expansion hh_int hcross_int hΦ_int) cStar

/-- Unique $L^2$ minimizer `c* = G⁻¹ bᵢ` when `gramMatrixL2 Φ` is invertible. -/
theorem leastSquaresCostL2_isMinOn_inv {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hᵢ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_int : Integrable (fun x ↦ hᵢ x ^ 2))
    (hcross_int : ∀ j : Fin n, Integrable (fun x ↦ (Φ x).ofLp j * hᵢ x))
    (hΦ_int : ∀ j k : Fin n, Integrable (fun x ↦ (Φ x).ofLp j * (Φ x).ofLp k))
    (hG : IsUnit (gramMatrixL2 Φ)) :
    IsMinOn (leastSquaresCostL2 Φ hᵢ) Set.univ
      (matCLM (gramMatrixL2 Φ)⁻¹ (crossVecL2 Φ hᵢ)) :=
  (leastSquaresCostL2_normalEq_iff hh_int hcross_int hΦ_int _).mp
    (matCLM_apply_inv_self hG (crossVecL2 Φ hᵢ))

/-- Empirical sample Gram matrix `Ĝ = (1/L) ∑_k Φ(x_k) Φ(x_k)ᵀ` (`line 796`). -/
noncomputable def gramMatrixEmpirical {n L : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xs : Fin L → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (L : ℝ)⁻¹ • Matrix.of fun j k ↦ ∑ l : Fin L, (Φ (xs l)).ofLp j * (Φ (xs l)).ofLp k

/-- Empirical sample cross-correlation vector `b̂ᵢ = (1/L) ∑_k Φ(x_k) hᵢ(x_k)` (`line 796`). -/
noncomputable def crossVecEmpirical {n L : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hᵢ : EuclideanSpace ℝ (Fin n) → ℝ)
    (xs : Fin L → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (L : ℝ)⁻¹ • WithLp.toLp 2 fun j ↦ ∑ l : Fin L, (Φ (xs l)).ofLp j * hᵢ (xs l)

/-- Empirical least-squares objective `(1/L) ∑_k (hᵢ(x_k) - ⟪c, Φ(x_k)⟫)²`. -/
noncomputable def leastSquaresCostEmpirical {n L : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hᵢ : EuclideanSpace ℝ (Fin n) → ℝ)
    (xs : Fin L → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (L : ℝ)⁻¹ * ∑ l : Fin L, (hᵢ (xs l) - ⟪c, Φ (xs l)⟫_ℝ) ^ 2

/-- Symmetry and positive semidefiniteness of the empirical Gram matrix `gramMatrixEmpirical`. -/
theorem gramMatrixEmpirical_posSemidef {n L : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xs : Fin L → EuclideanSpace ℝ (Fin n)) :
    (gramMatrixEmpirical Φ xs).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun u ↦ ?_⟩
  · ext j k
    simp only [Matrix.conjTranspose_apply, star_trivial, gramMatrixEmpirical, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, mul_comm]
  · have hid : star u ⬝ᵥ (gramMatrixEmpirical Φ xs *ᵥ u) =
        (L : ℝ)⁻¹ * ∑ l : Fin L, ⟪WithLp.toLp 2 u, Φ (xs l)⟫_ℝ ^ 2 := by
      have hlhs : star u ⬝ᵥ (gramMatrixEmpirical Φ xs *ᵥ u) =
          (L : ℝ)⁻¹ * ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin L,
            (u j * (Φ (xs l)).ofLp j) * (u k * (Φ (xs l)).ofLp k) := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, gramMatrixEmpirical, Matrix.smul_apply,
          Matrix.of_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
          Finset.sum_congr rfl fun l _ ↦ by ring
      have hrhs : (L : ℝ)⁻¹ * ∑ l : Fin L, ⟪WithLp.toLp 2 u, Φ (xs l)⟫_ℝ ^ 2 =
          (L : ℝ)⁻¹ * ∑ l : Fin L, ∑ j : Fin n, ∑ k : Fin n,
            (u j * (Φ (xs l)).ofLp j) * (u k * (Φ (xs l)).ofLp k) := by
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [real_inner_eq_sum]
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hlhs, hrhs]
      congr 1
      calc ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin L,
              (u j * (Φ (xs l)).ofLp j) * (u k * (Φ (xs l)).ofLp k)
          = ∑ j : Fin n, ∑ l : Fin L, ∑ k : Fin n,
              (u j * (Φ (xs l)).ofLp j) * (u k * (Φ (xs l)).ofLp k) :=
              Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ = ∑ l : Fin L, ∑ j : Fin n, ∑ k : Fin n,
              (u j * (Φ (xs l)).ofLp j) * (u k * (Φ (xs l)).ofLp k) := Finset.sum_comm
    rw [hid]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L))
      (Finset.sum_nonneg fun l _ ↦ sq_nonneg _)

/-- Empirical normal equation optimality (`line 799`): `Ĝ c* = b̂ᵢ` iff `c*` globally minimizes
`leastSquaresCostEmpirical Φ hᵢ xs`. -/
theorem leastSquaresCostEmpirical_normalEq_iff {n L : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hᵢ : EuclideanSpace ℝ (Fin n) → ℝ)
    (xs : Fin L → EuclideanSpace ℝ (Fin n))
    (cStar : EuclideanSpace ℝ (Fin n)) :
    matCLM (gramMatrixEmpirical Φ xs) cStar = crossVecEmpirical Φ hᵢ xs ↔
      IsMinOn (leastSquaresCostEmpirical Φ hᵢ xs) Set.univ cStar := by
  refine quad_min_of_normal_iff (gramMatrixEmpirical_posSemidef Φ xs)
    (crossVecEmpirical Φ hᵢ xs) ((L : ℝ)⁻¹ * ∑ l : Fin L, hᵢ (xs l) ^ 2) (fun c ↦ ?_) cStar
  have h1 : ∀ l : Fin L, (hᵢ (xs l) - ⟪c, Φ (xs l)⟫_ℝ) ^ 2 =
      hᵢ (xs l) ^ 2 - 2 * (⟪c, Φ (xs l)⟫_ℝ * hᵢ (xs l)) + ⟪c, Φ (xs l)⟫_ℝ ^ 2 := fun l ↦ by ring
  simp only [leastSquaresCostEmpirical, h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_add, mul_sub]
  have hc1 : (L : ℝ)⁻¹ * ∑ l : Fin L, 2 * (⟪c, Φ (xs l)⟫_ℝ * hᵢ (xs l)) =
      2 * ⟪c, crossVecEmpirical Φ hᵢ xs⟫_ℝ := by
    have hL : (L : ℝ)⁻¹ * ∑ l : Fin L, 2 * (⟪c, Φ (xs l)⟫_ℝ * hᵢ (xs l)) =
        2 * (L : ℝ)⁻¹ * ∑ l : Fin L, ∑ j : Fin n,
          c.ofLp j * ((Φ (xs l)).ofLp j * hᵢ (xs l)) := by
      simp only [real_inner_eq_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hR : 2 * ⟪c, crossVecEmpirical Φ hᵢ xs⟫_ℝ =
        2 * (L : ℝ)⁻¹ * ∑ j : Fin n, ∑ l : Fin L,
          c.ofLp j * ((Φ (xs l)).ofLp j * hᵢ (xs l)) := by
      simp only [crossVecEmpirical, inner_smul_right, real_inner_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hL, hR, Finset.sum_comm]
  have hc2 : (L : ℝ)⁻¹ * ∑ l : Fin L, ⟪c, Φ (xs l)⟫_ℝ ^ 2 =
      ⟪c, matCLM (gramMatrixEmpirical Φ xs) c⟫_ℝ := by
    have hL : (L : ℝ)⁻¹ * ∑ l : Fin L, ⟪c, Φ (xs l)⟫_ℝ ^ 2 =
        (L : ℝ)⁻¹ * ∑ l : Fin L, ∑ j : Fin n, ∑ k : Fin n,
          (c.ofLp j * (Φ (xs l)).ofLp j) * (c.ofLp k * (Φ (xs l)).ofLp k) := by
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [real_inner_eq_sum]
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hR : ⟪c, matCLM (gramMatrixEmpirical Φ xs) c⟫_ℝ =
        (L : ℝ)⁻¹ * ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin L,
          (c.ofLp j * (Φ (xs l)).ofLp j) * (c.ofLp k * (Φ (xs l)).ofLp k) := by
      rw [inner_matCLM_right]
      simp only [dotProduct, Matrix.mulVec, gramMatrixEmpirical, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hL, hR]
    congr 1
    calc ∑ l : Fin L, ∑ j : Fin n, ∑ k : Fin n,
            (c.ofLp j * (Φ (xs l)).ofLp j) * (c.ofLp k * (Φ (xs l)).ofLp k)
        = ∑ j : Fin n, ∑ l : Fin L, ∑ k : Fin n,
            (c.ofLp j * (Φ (xs l)).ofLp j) * (c.ofLp k * (Φ (xs l)).ofLp k) := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin L,
            (c.ofLp j * (Φ (xs l)).ofLp j) * (c.ofLp k * (Φ (xs l)).ofLp k) :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  rw [hc1, hc2]

/-- Empirical normal-equation solution `c* = Ĝ⁻¹ b̂ᵢ` when `gramMatrixEmpirical Φ xs` is
invertible (`line 799`). -/
theorem leastSquaresCostEmpirical_isMinOn_inv {n L : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hᵢ : EuclideanSpace ℝ (Fin n) → ℝ)
    (xs : Fin L → EuclideanSpace ℝ (Fin n))
    (hG : IsUnit (gramMatrixEmpirical Φ xs)) :
    IsMinOn (leastSquaresCostEmpirical Φ hᵢ xs) Set.univ
      (matCLM (gramMatrixEmpirical Φ xs)⁻¹ (crossVecEmpirical Φ hᵢ xs)) :=
  (leastSquaresCostEmpirical_normalEq_iff Φ hᵢ xs _).mp
    (matCLM_apply_inv_self hG (crossVecEmpirical Φ hᵢ xs))

end LeastSquaresOutputProjection

end Papers.arxiv_2606_30487
