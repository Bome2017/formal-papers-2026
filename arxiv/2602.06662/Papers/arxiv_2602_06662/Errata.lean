module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, "Quantitative Stability of the
   Betke-Henk-Wills Conjecture", arXiv:2602.06662 (v1), https://arxiv.org/abs/2602.06662.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06662.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Counterexamples to Uncorrected Statements in `arXiv:2602.06662v1`

Formal counterexamples on genuine `ConvexBody (EuclideanSpace ℝ (Fin 2))` and `stdLattice 2`
carriers documenting three statement discrepancies in Chao Wang,
*Quantitative Stability of the Betke-Henk-Wills Conjecture*, `arXiv:2602.06662v1`:

* `lipschitz_unscaled_counterexample` (`lem:lipschitz`, `V2.tex:123-128`): an origin-symmetric box
  `K = [-100, 100] × [-1, 1]` and shear `e(x₀, x₁) = (x₀, x₀ / 10 + x₁)` satisfying
  `‖e - I‖ ≤ 1 / 10` and `λ_0(K, ℤ^2) = 1 / 100`, while `λ_0(e K, ℤ^2) ≥ 1 / 10`, refuting
  `λ_0(T K) ≤ (1 + ‖T - I‖) λ_0(K)` without the geometric condition factor `R / r`.
* `explicit_radius_noninteger_counterexample` (Theorem 6, `V2.tex:230-256`): for the non-integer
  box `K₀ = [-10, 10] × [-149 / 100, 149 / 100]`, exact boundary-to-exterior-lattice distance
  `Δ = 51 / 100`, and planar rotation `R` by `θ = 3 / 100` (`det R = 1`), we have
  `‖R - I‖ < Δ / (√2 (10 + Δ))` and `61 ≤ G(R K₀, ℤ^2)` (exceeding
  `G(K₀, ℤ^2) - (2^2 - 1) = 63 - 3 = 60`, directly refuting the `2^d - 1` vertex-drop step of
  Theorem 5 when `α_i ∉ ℤ`), `84 ≤ ℛ(R K₀, ℤ^2)`, and
  `∃ y ∈ ℤ^2 \ K₀, √2 (10 + Δ) < ‖y‖` (refuting the proof's worst-case norm bound on
  `ℤ^d \ K₀`, even though `G ≤ ℛ` holds in dimension `2`).
* `lp_threshold_integer_coord_counterexample` (Theorem 7, `V2.tex:265-274`): for
  `α = (1, 3 / 2)`, the unique non-integer coordinate `i = 1` gives threshold
  `ln 2 / ln(3 / 2) > 0`, yet for every `p ≥ 1` the point `(1, 1) ∈ K_∞ ∩ ℤ^2` satisfies
  `1 < ∑ i, |z_i / α_i|^p`, so `K_p ∩ ℤ^2 ≠ K_∞ ∩ ℤ^2`.
-/

public section

open Module Submodule
open scoped Pointwise Topology

namespace Papers.arxiv_2602_06662

/-! ### Planar linear transformations and successive-minima helper -/

private lemma continuous_shear2D_fun (c : ℝ) :
    Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![x 0, c * x 0 + x 1] := by
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  have hpi : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ ![x 0, c * x 0 + x 1] :=
    continuous_pi fun i ↦ by
      fin_cases i
      · exact hc0
      · exact (continuous_const.mul hc0).add hc1
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi

/-- Planar horizontal shear `(x₀, x₁) ↦ (x₀, c * x₀ + x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def shear2D (c : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun x ↦ WithLp.toLp 2 ![x 0, c * x 0 + x 1]
    invFun := fun y ↦ WithLp.toLp 2 ![y 0, -c * y 0 + y 1]
    map_add' := fun x y ↦ by
      ext i
      fin_cases i <;> simp; ring
    map_smul' := fun r x ↦ by
      ext i
      fin_cases i <;> simp; ring
    left_inv := fun x ↦ by
      ext i
      fin_cases i <;> simp
    right_inv := fun y ↦ by
      ext i
      fin_cases i <;> simp
    continuous_toFun := continuous_shear2D_fun c
    continuous_invFun := continuous_shear2D_fun (-c) }

@[simp]
lemma shear2D_apply_zero (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (shear2D c x) 0 = x 0 := by
  simp [shear2D]

@[simp]
lemma shear2D_apply_one (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (shear2D c x) 1 = c * x 0 + x 1 := by
  simp [shear2D]

/-- Planar rotation by angle `θ` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rot2D (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2
    ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]
  invFun y := WithLp.toLp 2
    ![Real.cos θ * y 0 + Real.sin θ * y 1, -Real.sin θ * y 0 + Real.cos θ * y 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r x := by
    ext i
    fin_cases i <;> simp <;> ring
  left_inv x := by
    ext i
    fin_cases i
    · simp only [Matrix.cons_val_zero]
      calc Real.cos θ * (Real.cos θ * x 0 - Real.sin θ * x 1) +
            Real.sin θ * (Real.sin θ * x 0 + Real.cos θ * x 1)
          = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * x 0 := by ring
        _ = x 0 := by rw [Real.sin_sq_add_cos_sq, one_mul]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc -Real.sin θ * (Real.cos θ * x 0 - Real.sin θ * x 1) +
            Real.cos θ * (Real.sin θ * x 0 + Real.cos θ * x 1)
          = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * x 1 := by ring
        _ = x 1 := by rw [Real.sin_sq_add_cos_sq, one_mul]
  right_inv y := by
    ext i
    fin_cases i
    · simp only [Matrix.cons_val_zero]
      calc Real.cos θ * (Real.cos θ * y 0 + Real.sin θ * y 1) -
            Real.sin θ * (-Real.sin θ * y 0 + Real.cos θ * y 1)
          = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * y 0 := by ring
        _ = y 0 := by rw [Real.sin_sq_add_cos_sq, one_mul]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc Real.sin θ * (Real.cos θ * y 0 + Real.sin θ * y 1) +
            Real.cos θ * (-Real.sin θ * y 0 + Real.cos θ * y 1)
          = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * y 1 := by ring
        _ = y 1 := by rw [Real.sin_sq_add_cos_sq, one_mul]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_eq,
      EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    calc (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 +
          (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2
        = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
      _ = x 0 ^ 2 + x 1 ^ 2 := by rw [Real.sin_sq_add_cos_sq, one_mul]

@[simp]
lemma rot2D_apply_zero (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (rot2D θ x) 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := by
  simp [rot2D]

@[simp]
lemma rot2D_apply_one (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (rot2D θ x) 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := by
  simp [rot2D]

@[simp]
lemma rot2D_symm_apply_zero (θ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ((rot2D θ).symm y) 0 = Real.cos θ * y 0 + Real.sin θ * y 1 := by
  change (rot2D θ).invFun y 0 = _
  simp [rot2D]

@[simp]
lemma rot2D_symm_apply_one (θ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ((rot2D θ).symm y) 1 = -Real.sin θ * y 0 + Real.cos θ * y 1 := by
  change (rot2D θ).invFun y 1 = _
  simp [rot2D, neg_mul]

/-- The planar rotation `rot2D θ` has determinant `1`. -/
theorem det_rot2D (θ : ℝ) :
    LinearMap.det ((rot2D θ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb : ∀ i : Fin 2, b i = EuclideanSpace.single i (1 : ℝ) := fun i ↦ by
    simp [b, EuclideanSpace.basisFun_apply]
  have hrepr : ∀ (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), b.repr x i = x i := fun x i ↦ by
    simp [b, EuclideanSpace.basisFun_repr]
  simp only [LinearMap.toMatrix_apply, hb, hrepr]
  change ((rot2D θ (EuclideanSpace.single 0 (1 : ℝ))) 0) *
      ((rot2D θ (EuclideanSpace.single 1 (1 : ℝ))) 1) -
    ((rot2D θ (EuclideanSpace.single 1 (1 : ℝ))) 0) *
      ((rot2D θ (EuclideanSpace.single 0 (1 : ℝ))) 1) = 1
  simp only [rot2D_apply_zero, rot2D_apply_one, PiLp.single_apply,
    ↓reduceIte, one_ne_zero, zero_ne_one]
  calc (Real.cos θ * 1 - Real.sin θ * 0) * (Real.sin θ * 0 + Real.cos θ * 1) -
        (Real.cos θ * 0 - Real.sin θ * 1) * (Real.sin θ * 1 + Real.cos θ * 0)
      = Real.sin θ ^ 2 + Real.cos θ ^ 2 := by ring
    _ = 1 := Real.sin_sq_add_cos_sq θ

private lemma le_successiveMin_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {K : ConvexBody E}
    (hK : 0 ∈ interior (K : Set E)) (hE : 0 < Module.finrank ℝ E) {c : ℝ}
    (hc : ∀ x ∈ L, x ≠ 0 → ∀ t : ℝ, 0 ≤ t → t < c → x ∉ t • (K : Set E)) :
    c ≤ ZLattice.successiveMin L K ⟨0, hE⟩ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hxL, hx0, hxK⟩ := (ZLattice.successiveMin_zero_le_iff L hK hE
    (ZLattice.successiveMin_nonneg L K ⟨0, hE⟩)).1 le_rfl
  exact hc x hxL hx0 _ (ZLattice.successiveMin_nonneg L K ⟨0, hE⟩) hlt hxK

private lemma shear2D_sub_id_norm_le :
    ‖((shear2D (1 / 10) : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
      ContinuousLinearMap.id ℝ _‖ ≤ 1 / 10 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)),
    EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    mul_pow, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Fin.sum_univ_two, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.id_apply, PiLp.sub_apply,
    shear2D_apply_zero, shear2D_apply_one, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-! ### Erratum 1: Unscaled Lipschitz bound on successive minima (`lem:lipschitz`) -/

/-- **Counterexample to unscaled `lem:lipschitz` (`V2.tex:123-128`)**:
For `K = [-100, 100] × [-1, 1]` and the shear `e(x₀, x₁) = (x₀, x₀ / 10 + x₁)`, we have
`IsOriginSymmetric K`, `0 ∈ interior (K : Set _)`, `‖e - I‖ ≤ 1 / 10`, and
`λ_0(K, ℤ^2) = 1 / 100`, yet `1 / 10 ≤ λ_0(e K, ℤ^2)`, so
`λ_0(e K, ℤ^2) ≤ (1 + ‖e - I‖) * λ_0(K, ℤ^2)` fails (`1 / 10 > 11 / 1000`). -/
theorem lipschitz_unscaled_counterexample :
    let α : Fin 2 → ℝ := ![100, 1]
    have hα : ∀ i, 0 < α i := fun i ↦ by fin_cases i <;> norm_num [α]
    let K := boxBody α hα
    let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := shear2D (1 / 10)
    let idx0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
      ⟨0, by rw [finrank_euclideanSpace_fin]; norm_num⟩
    IsOriginSymmetric K ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ‖(e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
        ContinuousLinearMap.id ℝ _‖ ≤ 1 / 10 ∧
      ZLattice.successiveMin (stdLattice 2) K idx0 = 1 / 100 ∧
      1 / 10 ≤ ZLattice.successiveMin (stdLattice 2)
        (K.map (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) idx0 ∧
      ¬ (ZLattice.successiveMin (stdLattice 2)
            (K.map (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) idx0 ≤
          (1 + ‖(e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
            ContinuousLinearMap.id ℝ _‖) *
            ZLattice.successiveMin (stdLattice 2) K idx0) := by
  intro α hα K e idx0
  have hK_min : ZLattice.successiveMin (stdLattice 2) K idx0 = 1 / 100 := by
    have hanti : Antitone α := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [α]
    have h0 : idx0 = (0 : Fin 2).cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm := by
      ext
      rfl
    rw [h0]
    simpa [K, α] using successiveMin_stdLattice_boxBody α hα hanti 0
  have heK_min : 1 / 10 ≤ ZLattice.successiveMin (stdLattice 2)
      (K.map (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) idx0 := by
    have hK0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
        interior ((K.map (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
          Set (EuclideanSpace ℝ (Fin 2)))) := by
      rw [ConvexBody.coe_map]
      have himg : ((e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) '' (K : Set _) =
          e.toHomeomorph '' (K : Set _) := rfl
      rw [himg, ← e.toHomeomorph.image_interior]
      exact ⟨0, zero_mem_interior_boxBody α hα, map_zero e⟩
    have hfin : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [finrank_euclideanSpace_fin]
      norm_num
    refine le_successiveMin_zero (stdLattice 2) hK0 hfin ?_
    rintro w hwL hw0 t ht hlt ⟨y, hyK, hty⟩
    rw [ConvexBody.coe_map] at hyK
    obtain ⟨x, hxK, rfl⟩ := hyK
    rw [SetLike.mem_coe, mem_boxBody_iff] at hxK
    have hx0 : |x 0| ≤ 100 := by simpa [α] using hxK 0
    have hx1 : |x 1| ≤ 1 := by simpa [α] using hxK 1
    choose z hz using mem_stdLattice_iff.1 hwL
    have hw0_eq : (z 0 : ℝ) = t * x 0 := by
      have := (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hty).symm
      simpa [hz 0, e] using this
    have hw1_eq : (z 1 : ℝ) = t * ((1 / 10 : ℝ) * x 0 + x 1) := by
      have := (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hty).symm
      simpa [hz 1, e] using this
    have hcomb : (((10 * z 1 - z 0 : ℤ) : ℝ)) = 10 * t * x 1 := by
      push_cast
      linarith
    have habs_comb : |(((10 * z 1 - z 0 : ℤ) : ℝ))| < 1 := by
      rw [hcomb, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_of_nonneg ht]
      nlinarith [abs_nonneg (x 1)]
    rw [← Int.cast_abs] at habs_comb
    have habs_int : |10 * z 1 - z 0| < (1 : ℤ) :=
      (Int.cast_lt (R := ℝ)).1 (by simpa using habs_comb)
    have hbounds := abs_lt.1 habs_int
    have hz_rel : z 0 = 10 * z 1 := by omega
    have hz1_ne : z 1 ≠ 0 := by
      intro hz10
      apply hw0
      ext i
      fin_cases i
      · simp [← hz 0, hz_rel, hz10]
      · simp [← hz 1, hz10]
    have hz0_ge : (10 : ℝ) ≤ |(z 0 : ℝ)| := by
      rw [hz_rel, Int.cast_mul, Int.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
      have h1 : (1 : ℤ) ≤ |z 1| := Int.one_le_abs hz1_ne
      have h1r : (1 : ℝ) ≤ |(z 1 : ℝ)| := by exact_mod_cast h1
      linarith
    have hz0_lt : |(z 0 : ℝ)| < 10 := by
      rw [hw0_eq, abs_mul, abs_of_nonneg ht]
      nlinarith [abs_nonneg (x 0)]
    linarith
  refine ⟨isOriginSymmetric_boxBody α hα, zero_mem_interior_boxBody α hα,
    shear2D_sub_id_norm_le, hK_min, heK_min, ?_⟩
  intro hbad
  have hnorm := shear2D_sub_id_norm_le
  rw [hK_min] at hbad
  linarith

/-! ### Erratum 2: Non-integer box rotation inside the explicit radius (`V2.tex:230-256`) -/

private lemma rot2D_sub_id_norm_le {θ : ℝ} (hcos : 1 - θ ^ 2 / 2 ≤ Real.cos θ)
    (hθ : 0 ≤ θ) :
    ‖((rot2D θ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
      ContinuousLinearMap.id ℝ _‖ ≤ θ := by
  refine ContinuousLinearMap.opNorm_le_bound _ hθ fun x ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hθ (norm_nonneg _)),
    EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    mul_pow, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Fin.sum_univ_two, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.id_apply, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  change ((rot2D θ x) 0 - x 0) ^ 2 + ((rot2D θ x) 1 - x 1) ^ 2 ≤
    θ ^ 2 * (x 0 ^ 2 + x 1 ^ 2)
  simp only [rot2D_apply_zero, rot2D_apply_one]
  have hid : ((Real.cos θ * x 0 - Real.sin θ * x 1) - x 0) ^ 2 +
      ((Real.sin θ * x 0 + Real.cos θ * x 1) - x 1) ^ 2 =
      (2 - 2 * Real.cos θ + (Real.sin θ ^ 2 + Real.cos θ ^ 2 - 1)) *
        (x 0 ^ 2 + x 1 ^ 2) := by ring
  rw [hid, Real.sin_sq_add_cos_sq, sub_self, add_zero]
  have h2cos : 2 - 2 * Real.cos θ ≤ θ ^ 2 := by linarith
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma exact_dist_frontier_box_51_100
    (hα : ∀ i, 0 < (![10, 149 / 100] : Fin 2 → ℝ) i) :
    sInf {r : ℝ | ∃ x ∈ frontier (boxBody ![10, 149 / 100] hα : Set (EuclideanSpace ℝ (Fin 2))),
      ∃ y ∈ (stdLattice 2 : Set (EuclideanSpace ℝ (Fin 2))) \
        (boxBody ![10, 149 / 100] hα : Set _),
      r = dist x y} = 51 / 100 := by
  let α : Fin 2 → ℝ := ![10, 149 / 100]
  let K₀ := boxBody α hα
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 149 / 100]
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  have hx₀_mem : x₀ ∈ (K₀ : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [SetLike.mem_coe, mem_boxBody_iff]
    intro i
    fin_cases i <;> norm_num [x₀, α]
  have hx₀_front : x₀ ∈ frontier (K₀ : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [frontier, K₀.isCompact.isClosed.closure_eq]
    refine ⟨hx₀_mem, fun hint ↦ ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    obtain ⟨ε, hε, hball⟩ := hint
    let x' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 149 / 100 + ε / 2]
    have hx'_ball : x' ∈ Metric.ball x₀ ε := by
      rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin 2, ‖(x' - x₀) i‖ ^ 2 = (ε / 2) ^ 2 := by
        simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, x', x₀,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      rw [hsum, Real.sqrt_sq (by linarith)]
      linarith
    have hx'K := hball hx'_ball
    rw [SetLike.mem_coe, mem_boxBody_iff] at hx'K
    have h1 : |x' 1| ≤ 149 / 100 := by simpa [α] using hx'K 1
    have h2 : x' 1 = 149 / 100 + ε / 2 := by simp [x']
    rw [h2, abs_of_pos (by linarith)] at h1
    linarith
  have hy₀_mem : y₀ ∈ (stdLattice 2 : Set (EuclideanSpace ℝ (Fin 2))) \ (K₀ : Set _) := by
    refine ⟨mem_stdLattice_iff.2 fun i ↦ ?_, fun hyK ↦ ?_⟩
    · fin_cases i
      · exact ⟨0, by simp [y₀]⟩
      · exact ⟨2, by simp [y₀]⟩
    · rw [SetLike.mem_coe, mem_boxBody_iff] at hyK
      have : |y₀ 1| ≤ 149 / 100 := by simpa [α] using hyK 1
      norm_num [y₀] at this
  have hdist₀ : dist x₀ y₀ = 51 / 100 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 2, ‖(x₀ - y₀) i‖ ^ 2 = (51 / 100 : ℝ) ^ 2 := by
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, x₀, y₀,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    rw [hsum, Real.sqrt_sq (by norm_num)]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ ⟨x₀, hx₀_front, y₀, hy₀_mem, hdist₀.symm⟩
    rintro r ⟨x, _, y, _, rfl⟩
    exact dist_nonneg
  · refine le_csInf ⟨51 / 100, x₀, hx₀_front, y₀, hy₀_mem, hdist₀.symm⟩ ?_
    rintro r ⟨x, hxF, y, hyDiff, rfl⟩
    have hxK : x ∈ (K₀ : Set (EuclideanSpace ℝ (Fin 2))) := by
      have := frontier_subset_closure hxF
      rwa [K₀.isCompact.isClosed.closure_eq] at this
    rw [SetLike.mem_coe, mem_boxBody_iff] at hxK
    obtain ⟨hyL, hyNotK⟩ := hyDiff
    rw [SetLike.mem_coe, mem_boxBody_iff, not_forall] at hyNotK
    obtain ⟨i, hi⟩ := hyNotK
    push Not at hi
    choose z hz using mem_stdLattice_iff.1 hyL
    have hcoord_le : |x i - y i| ≤ dist x y := by
      rw [← Real.norm_eq_abs, dist_eq_norm]
      exact PiLp.norm_apply_le (x - y) i
    fin_cases i
    · rw [Fin.zero_eta] at hcoord_le
      dsimp only at hcoord_le
      have hx0 : |x 0| ≤ 10 := by simpa [α] using hxK 0
      have hy0 : (10 : ℝ) < |(z 0 : ℝ)| := by simpa [α, hz 0] using hi
      rw [← Int.cast_abs] at hy0
      have hz0_gt : (10 : ℤ) < |z 0| := (Int.cast_lt (R := ℝ)).1 (by simpa using hy0)
      have hz0_ge : (11 : ℝ) ≤ |(z 0 : ℝ)| := by
        exact_mod_cast (show (11 : ℤ) ≤ |z 0| by omega)
      have htri : |(z 0 : ℝ)| - |x 0| ≤ |x 0 - y 0| := by
        rw [← hz 0, abs_sub_comm]
        exact abs_sub_abs_le_abs_sub _ _
      linarith
    · rw [Fin.mk_one] at hcoord_le
      dsimp only at hcoord_le
      have hx1 : |x 1| ≤ 149 / 100 := by simpa [α] using hxK 1
      have hy1 : (149 / 100 : ℝ) < |(z 1 : ℝ)| := by simpa [α, hz 1] using hi
      rw [← Int.cast_abs] at hy1
      have hz1_gt : (1 : ℤ) < |z 1| := by
        have : (149 / 100 : ℝ) < ((|z 1| : ℤ) : ℝ) := by simpa using hy1
        by_contra hle
        push Not at hle
        have : ((|z 1| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hle
        linarith
      have hz1_ge : (2 : ℝ) ≤ |(z 1 : ℝ)| := by
        exact_mod_cast (show (2 : ℤ) ≤ |z 1| by omega)
      have htri : |(z 1 : ℝ)| - |x 1| ≤ |x 1 - y 1| := by
        rw [← hz 1, abs_sub_comm]
        exact abs_sub_abs_le_abs_sub _ _
      linarith

private lemma latticePointCount_rot_box_ge_61
    (hα : ∀ i, 0 < (![10, 149 / 100] : Fin 2 → ℝ) i)
    (hsin_abs : |Real.sin (3 / 100)| ≤ 3 / 100)
    (hcos_le : Real.cos (3 / 100) ≤ 1)
    (hcos_nonneg : 0 ≤ Real.cos (3 / 100)) :
    61 ≤ latticePointCount (stdLattice 2)
      ((boxBody ![10, 149 / 100] hα).map
        ((rot2D (3 / 100) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) := by
  let α : Fin 2 → ℝ := ![10, 149 / 100]
  let K₀ := boxBody α hα
  let R := rot2D (3 / 100)
  have hsin_le : Real.sin (3 / 100) ≤ 3 / 100 := (abs_le.1 hsin_abs).2
  have hsin_nonneg : 0 ≤ Real.sin (3 / 100) := by
    have hgt : (3 / 100 : ℝ) - (3 / 100 : ℝ) ^ 3 / 6 < Real.sin (3 / 100) :=
      Real.sin_gt_sub_cube (by norm_num)
    linarith
  let S₁ : Finset (ℤ × ℤ) := (Finset.Icc (-10 : ℤ) 10) ×ˢ ({0} : Finset ℤ)
  let S₂ : Finset (ℤ × ℤ) := (Finset.Icc (-9 : ℤ) 9) ×ˢ ({-1, 1} : Finset ℤ)
  let S₃ : Finset (ℤ × ℤ) := {(10, -1), (-10, 1)}
  let S : Finset (ℤ × ℤ) := S₁ ∪ S₂ ∪ S₃
  have h12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hp1 hp2
    simp only [S₁, S₂, Finset.mem_product, Finset.mem_singleton, Finset.mem_insert] at hp1 hp2
    omega
  have h123 : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hp12 hp3
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_singleton, Finset.mem_insert, Prod.mk.injEq] at hp12 hp3
    omega
  have hS₁ : S₁.card = 21 := by
    dsimp only [S₁]
    rw [Finset.card_product, Int.card_Icc, Finset.card_singleton]
    omega
  have hS₂ : S₂.card = 38 := by
    dsimp only [S₂]
    rw [Finset.card_product, Int.card_Icc, Finset.card_pair (by omega : (-1 : ℤ) ≠ 1)]
    omega
  have hS₃ : S₃.card = 2 :=
    Finset.card_pair (by decide : ((10 : ℤ), (-1 : ℤ)) ≠ (-10, 1))
  have hScard : S.card = 61 := by
    have h1 : S.card = (S₁ ∪ S₂).card + S₃.card := Finset.card_union_of_disjoint h123
    have h2 : (S₁ ∪ S₂).card = S₁.card + S₂.card := Finset.card_union_of_disjoint h12
    omega
  let emb : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ (stdLatticeEquiv 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2))
  have hemb_inj : Function.Injective emb := by
    intro p q hpq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpq
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hpq
    simp only [emb, stdLatticeEquiv_apply_coord, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_inj] at h0 h1
    exact Prod.ext h0 h1
  have hsub : (emb '' (S : Set (ℤ × ℤ))) ⊆
      ((K₀.map (R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        Set (EuclideanSpace ℝ (Fin 2))) ∩ (stdLattice 2 : Set _)) := by
    rintro _ ⟨p, hpS, rfl⟩
    refine ⟨?_, (stdLatticeEquiv 2 ![p.1, p.2]).2⟩
    rw [ConvexBody.coe_map]
    refine ⟨R.symm (emb p), ?_, by simp⟩
    rw [SetLike.mem_coe, mem_boxBody_iff]
    have hp0 : (emb p) 0 = (p.1 : ℝ) := by simp [emb]
    have hp1 : (emb p) 1 = (p.2 : ℝ) := by simp [emb]
    simp only [Finset.mem_coe, S, S₁, S₂, S₃, Finset.mem_union, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_singleton, Finset.mem_insert] at hpS
    rcases hpS with (⟨⟨hlo, hhi⟩, hp2⟩ | ⟨⟨hlo, hhi⟩, hp2⟩) | (hp_eq | hp_eq)
    · have hp1r : |(p.1 : ℝ)| ≤ 10 := by
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · exact_mod_cast hlo
        · exact_mod_cast hhi
      have hp2r : (p.2 : ℝ) = 0 := by exact_mod_cast hp2
      intro i
      fin_cases i
      · rw [Fin.zero_eta]
        simp only [R, rot2D_symm_apply_zero, hp0, hp1, hp2r, mul_zero, add_zero,
          abs_mul, abs_of_nonneg hcos_nonneg, α, Matrix.cons_val_zero]
        calc Real.cos (3 / 100) * |(p.1 : ℝ)| ≤ 1 * 10 :=
              mul_le_mul hcos_le hp1r (abs_nonneg _) zero_le_one
          _ = 10 := one_mul 10
      · rw [Fin.mk_one]
        simp only [R, rot2D_symm_apply_one, hp0, hp1, hp2r, mul_zero, add_zero,
          abs_mul, abs_neg, α, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        calc |Real.sin (3 / 100)| * |(p.1 : ℝ)| ≤ (3 / 100) * 10 :=
              mul_le_mul hsin_abs hp1r (abs_nonneg _) (by norm_num)
          _ ≤ 149 / 100 := by norm_num
    · have hp1r : |(p.1 : ℝ)| ≤ 9 := by
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · exact_mod_cast hlo
        · exact_mod_cast hhi
      have hp2_abs : |(p.2 : ℝ)| = 1 := by
        rcases hp2 with h | h <;> simp [h]
      intro i
      fin_cases i
      · rw [Fin.zero_eta]
        simp only [R, rot2D_symm_apply_zero, hp0, hp1, α, Matrix.cons_val_zero]
        calc |Real.cos (3 / 100) * (p.1 : ℝ) + Real.sin (3 / 100) * (p.2 : ℝ)|
            ≤ |Real.cos (3 / 100) * (p.1 : ℝ)| + |Real.sin (3 / 100) * (p.2 : ℝ)| := abs_add_le _ _
          _ = Real.cos (3 / 100) * |(p.1 : ℝ)| + |Real.sin (3 / 100)| * |(p.2 : ℝ)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hcos_nonneg]
          _ ≤ 1 * 9 + (3 / 100) * 1 := by
              refine add_le_add
                (mul_le_mul hcos_le hp1r (abs_nonneg _) zero_le_one)
                (mul_le_mul hsin_abs hp2_abs.le (abs_nonneg _) (by norm_num))
          _ ≤ 10 := by norm_num
      · rw [Fin.mk_one]
        simp only [R, rot2D_symm_apply_one, hp0, hp1, α, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        calc |-Real.sin (3 / 100) * (p.1 : ℝ) + Real.cos (3 / 100) * (p.2 : ℝ)|
            ≤ |-Real.sin (3 / 100) * (p.1 : ℝ)| + |Real.cos (3 / 100) * (p.2 : ℝ)| :=
              abs_add_le _ _
          _ = |Real.sin (3 / 100)| * |(p.1 : ℝ)| + Real.cos (3 / 100) * |(p.2 : ℝ)| := by
              rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hcos_nonneg]
          _ ≤ (3 / 100) * 9 + 1 * 1 := by
              refine add_le_add
                (mul_le_mul hsin_abs hp1r (abs_nonneg _) (by norm_num))
                (mul_le_mul hcos_le hp2_abs.le (abs_nonneg _) zero_le_one)
          _ ≤ 149 / 100 := by norm_num
    · have hp0' : (emb p) 0 = 10 := by rw [hp0, hp_eq]; simp
      have hp1' : (emb p) 1 = -1 := by rw [hp1, hp_eq]; simp
      intro i
      fin_cases i
      · rw [Fin.zero_eta]
        simp only [R, rot2D_symm_apply_zero, hp0', hp1', α, Matrix.cons_val_zero, abs_le]
        constructor <;> linarith
      · rw [Fin.mk_one]
        simp only [R, rot2D_symm_apply_one, hp0', hp1', α, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, abs_le]
        constructor <;> linarith
    · have hp0' : (emb p) 0 = -10 := by rw [hp0, hp_eq]; simp
      have hp1' : (emb p) 1 = 1 := by rw [hp1, hp_eq]; simp
      intro i
      fin_cases i
      · rw [Fin.zero_eta]
        simp only [R, rot2D_symm_apply_zero, hp0', hp1', α, Matrix.cons_val_zero, abs_le]
        constructor <;> linarith
      · rw [Fin.mk_one]
        simp only [R, rot2D_symm_apply_one, hp0', hp1', α, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, abs_le]
        constructor <;> linarith
  rw [latticePointCount_def]
  have hdisc : DiscreteTopology (stdLattice 2).toAddSubgroup :=
    inferInstanceAs (DiscreteTopology (stdLattice 2))
  have hfin_int : ((K₀.map (R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      Set (EuclideanSpace ℝ (Fin 2))) ∩ (stdLattice 2 : Set _)).Finite :=
    AddSubgroup.finite_inter (stdLattice 2).toAddSubgroup (K₀.map _).isBounded
  calc 61 = S.card := hScard.symm
    _ = (emb '' (S : Set (ℤ × ℤ))).ncard := by
        rw [Set.ncard_image_of_injective _ hemb_inj, Set.ncard_coe_finset]
    _ ≤ ((K₀.map (R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
          Set (EuclideanSpace ℝ (Fin 2))) ∩ (stdLattice 2 : Set _)).ncard :=
        Set.ncard_le_ncard hsub hfin_int

private lemma bhwBound_rot_box_ge_84
    (hα : ∀ i, 0 < (![10, 149 / 100] : Fin 2 → ℝ) i)
    (hsin_abs : |Real.sin (3 / 100)| ≤ 3 / 100)
    (hcos_le : Real.cos (3 / 100) ≤ 1)
    (hcos_nonneg : 0 ≤ Real.cos (3 / 100)) :
    84 ≤ bhwBound (stdLattice 2)
      ((boxBody ![10, 149 / 100] hα).map
        ((rot2D (3 / 100) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) := by
  let α : Fin 2 → ℝ := ![10, 149 / 100]
  let K₀ := boxBody α hα
  let R := rot2D (3 / 100)
  let KR := K₀.map (R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
  have hK0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      interior (KR : Set (EuclideanSpace ℝ (Fin 2))) := by
    dsimp only [KR]
    rw [ConvexBody.coe_map]
    have himg : ((R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) '' (K₀ : Set _) =
        R.toHomeomorph '' (K₀ : Set _) := rfl
    rw [himg, ← R.toHomeomorph.image_interior]
    exact ⟨0, zero_mem_interior_boxBody α hα, map_zero R⟩
  have hfin : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  let idx0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨0, hfin⟩
  let idx1 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
    ⟨1, by rw [finrank_euclideanSpace_fin]; norm_num⟩
  have he0_mem : EuclideanSpace.single 0 (1 : ℝ) ∈ stdLattice 2 :=
    Submodule.subset_span (Set.mem_range_self 0)
  have he1_mem : EuclideanSpace.single 1 (1 : ℝ) ∈ stdLattice 2 :=
    Submodule.subset_span (Set.mem_range_self 1)
  have hmin0_le : ZLattice.successiveMin (stdLattice 2) KR idx0 ≤ 1 / 10 := by
    let v : Fin (idx0 + 1) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    have hv_lin : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hi0 : i = ⟨0, Nat.zero_lt_succ _⟩ := by
        ext
        have : (i : ℕ) < idx0 + 1 := i.2
        have : (idx0 : ℕ) = 0 := rfl
        omega
      subst hi0
      have hsum : (∑ x : Fin (idx0 + 1), g x • v x) =
          g ⟨0, Nat.zero_lt_succ _⟩ • EuclideanSpace.single 0 (1 : ℝ) := by
        have huniv : (Finset.univ : Finset (Fin (idx0 + 1))) = {⟨0, Nat.zero_lt_succ _⟩} := by
          ext x
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          ext
          have : (x : ℕ) < idx0 + 1 := x.2
          have : (idx0 : ℕ) = 0 := rfl
          omega
        rw [huniv, Finset.sum_singleton]
      rw [hsum] at hg
      have := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hg
      simpa using this
    refine ZLattice.successiveMin_le (by norm_num) hv_lin (fun _ ↦ he0_mem) fun _ ↦ ?_
    refine ⟨(10 : ℝ) • EuclideanSpace.single 0 (1 : ℝ), ?_, ?_⟩
    · dsimp only [KR]
      refine ConvexBody.mem_map.2
        ⟨(10 : ℝ) • R.symm (EuclideanSpace.single 0 (1 : ℝ)), ?_, ?_⟩
      · rw [mem_boxBody_iff]
        intro i
        fin_cases i
        · rw [Fin.zero_eta]
          simp only [R, PiLp.smul_apply, smul_eq_mul, rot2D_symm_apply_zero,
            PiLp.single_apply, ↓reduceIte, one_ne_zero, mul_one, mul_zero, add_zero,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_of_nonneg hcos_nonneg,
            α, Matrix.cons_val_zero]
          linarith
        · rw [Fin.mk_one]
          simp only [R, PiLp.smul_apply, smul_eq_mul, rot2D_symm_apply_one,
            PiLp.single_apply, ↓reduceIte, one_ne_zero, mul_one, mul_zero, add_zero,
            abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 10),
            α, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          linarith
      · rw [map_smul]
        congr 1
        exact R.apply_symm_apply _
    · dsimp only [v]
      rw [smul_smul, show (1 / 10 : ℝ) * 10 = 1 by norm_num, one_smul]
  have hsin_le : Real.sin (3 / 100) ≤ 3 / 100 := (abs_le.1 hsin_abs).2
  have hsin_ge : 29 / 1000 ≤ Real.sin (3 / 100) := by
    have hgt : (3 / 100 : ℝ) - (3 / 100 : ℝ) ^ 3 / 6 < Real.sin (3 / 100) :=
      Real.sin_gt_sub_cube (by norm_num)
    linarith
  have hmin1_le : ZLattice.successiveMin (stdLattice 2) KR idx1 ≤ 2 / 3 := by
    let b2 : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![EuclideanSpace.single 0 (1 : ℝ),
        (6 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)]
    have hb2_lin : LinearIndependent ℝ b2 := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hg
      have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hg
      simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply, b2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, PiLp.single_apply, ↓reduceIte, zero_ne_one,
        one_ne_zero, mul_one, mul_zero, add_zero, zero_add] at h0 h1
      fin_cases i <;> simp <;> linarith
    let fIdx : Fin (idx1 + 1) ↪ Fin 2 :=
      ⟨fun j ↦ ⟨j.1, by
        have : (j : ℕ) < idx1 + 1 := j.2
        have : (idx1 : ℕ) = 1 := rfl
        omega⟩, fun a b hab ↦ by
        ext
        exact congr_arg Fin.val hab⟩
    let v : Fin (idx1 + 1) → EuclideanSpace ℝ (Fin 2) := b2 ∘ fIdx
    have hv_lin : LinearIndependent ℝ v := hb2_lin.comp fIdx fIdx.injective
    refine ZLattice.successiveMin_le (by norm_num) hv_lin ?_ ?_
    · intro j
      have hj : (fIdx j).1 = 0 ∨ (fIdx j).1 = 1 := by omega
      rcases hj with hj0 | hj1
      · have hfj : fIdx j = 0 := by ext; exact hj0
        simp only [v, Function.comp_apply, hfj, b2, Matrix.cons_val_zero]
        exact he0_mem
      · have hfj : fIdx j = 1 := by ext; exact hj1
        simp only [v, Function.comp_apply, hfj, b2, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have h6e0 : (6 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) ∈ stdLattice 2 := by
          rw [mem_stdLattice_iff]
          intro i
          fin_cases i
          · exact ⟨6, by simp⟩
          · exact ⟨0, by simp⟩
        exact Submodule.add_mem _ h6e0 he1_mem
    · intro j
      have hj : (fIdx j).1 = 0 ∨ (fIdx j).1 = 1 := by omega
      rcases hj with hj0 | hj1
      · have hfj : fIdx j = 0 := by ext; exact hj0
        refine ⟨(3 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ), ?_, ?_⟩
        · dsimp only [KR]
          refine ConvexBody.mem_map.2
            ⟨(3 / 2 : ℝ) • R.symm (EuclideanSpace.single 0 (1 : ℝ)), ?_, ?_⟩
          · rw [mem_boxBody_iff]
            intro i
            fin_cases i
            · rw [Fin.zero_eta]
              simp only [R, PiLp.smul_apply, smul_eq_mul, rot2D_symm_apply_zero,
                PiLp.single_apply, ↓reduceIte, one_ne_zero, mul_one, mul_zero, add_zero,
                abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_of_nonneg hcos_nonneg,
                α, Matrix.cons_val_zero]
              linarith
            · rw [Fin.mk_one]
              simp only [R, PiLp.smul_apply, smul_eq_mul, rot2D_symm_apply_one,
                PiLp.single_apply, ↓reduceIte, one_ne_zero, mul_one, mul_zero, add_zero,
                abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
                α, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              linarith
          · rw [map_smul]
            congr 1
            exact R.apply_symm_apply _
        · simp only [v, Function.comp_apply, hfj, b2, Matrix.cons_val_zero]
          rw [smul_smul, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, one_smul]
      · have hfj : fIdx j = 1 := by ext; exact hj1
        let w61 : EuclideanSpace ℝ (Fin 2) :=
          (6 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)
        refine ⟨(3 / 2 : ℝ) • w61, ?_, ?_⟩
        · dsimp only [KR]
          refine ConvexBody.mem_map.2 ⟨(3 / 2 : ℝ) • R.symm w61, ?_, ?_⟩
          · rw [mem_boxBody_iff]
            intro i
            fin_cases i
            · rw [Fin.zero_eta]
              simp only [R, w61, PiLp.smul_apply, smul_eq_mul, rot2D_symm_apply_zero,
                PiLp.add_apply, PiLp.single_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
                mul_one, mul_zero, add_zero, zero_add, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), α, Matrix.cons_val_zero]
              have habs : |Real.cos (3 / 100) * 6 + Real.sin (3 / 100)| ≤ 603 / 100 := by
                calc |Real.cos (3 / 100) * 6 + Real.sin (3 / 100)|
                      ≤ |Real.cos (3 / 100) * 6| + |Real.sin (3 / 100)| := abs_add_le _ _
                  _ = Real.cos (3 / 100) * 6 + |Real.sin (3 / 100)| := by
                      rw [abs_mul, abs_of_nonneg hcos_nonneg,
                        abs_of_pos (by norm_num : (0 : ℝ) < 6)]
                  _ ≤ 603 / 100 := by linarith
              linarith
            · rw [Fin.mk_one]
              simp only [R, w61, PiLp.smul_apply, smul_eq_mul, rot2D_symm_apply_one,
                PiLp.add_apply, PiLp.single_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
                mul_one, mul_zero, add_zero, zero_add, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), α,
                Matrix.cons_val_one, Matrix.cons_val_fin_one]
              have habs : |-Real.sin (3 / 100) * 6 + Real.cos (3 / 100)| ≤ 826 / 1000 := by
                rw [abs_le]
                constructor <;> linarith
              linarith
          · rw [map_smul]
            congr 1
            exact R.apply_symm_apply _
        · simp only [v, Function.comp_apply, hfj, b2, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          rw [smul_smul, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, one_smul]
  have hmin0_pos : 0 < ZLattice.successiveMin (stdLattice 2) KR idx0 :=
    ZLattice.successiveMin_pos (stdLattice 2) hK0 idx0
  have hmin1_pos : 0 < ZLattice.successiveMin (stdLattice 2) KR idx1 :=
    ZLattice.successiveMin_pos (stdLattice 2) hK0 idx1
  have hf0 : 21 ≤ ⌊2 / ZLattice.successiveMin (stdLattice 2) KR idx0 + 1⌋₊ := by
    refine Nat.le_floor ?_
    have : (20 : ℝ) ≤ 2 / ZLattice.successiveMin (stdLattice 2) KR idx0 := by
      rw [le_div_iff₀ hmin0_pos]
      linarith
    push_cast
    linarith
  have hf1 : 4 ≤ ⌊2 / ZLattice.successiveMin (stdLattice 2) KR idx1 + 1⌋₊ := by
    refine Nat.le_floor ?_
    have : (3 : ℝ) ≤ 2 / ZLattice.successiveMin (stdLattice 2) KR idx1 := by
      rw [le_div_iff₀ hmin1_pos]
      linarith
    push_cast
    linarith
  rw [bhwBound_def]
  let eFin : Fin 2 ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
    finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm
  rw [← eFin.prod_comp, Fin.prod_univ_two]
  have he0 : eFin 0 = idx0 := by ext; rfl
  have he1 : eFin 1 = idx1 := by ext; rfl
  rw [he0, he1]
  exact Nat.mul_le_mul hf0 hf1

/-- **Counterexample to proof claims in Theorem 6 (`V2.tex:230-256`)**:
For `α = (10, 149 / 100)`, `K₀ = boxBody α hα`, exact Euclidean distance `Δ = 51 / 100` from
`frontier (K₀ : Set _)` to `(stdLattice 2 : Set _) \ K₀`, and the planar rotation `R` by
`θ = 3 / 100` (`det R = 1`):
1. `sInf {r : ℝ | ∃ x ∈ frontier (K₀ : Set _), ∃ y ∈ (stdLattice 2 : Set _) \ K₀, r = dist x y} =`
   `Δ`,
2. `‖R - I‖ < Δ / (√2 (10 + Δ))`,
3. `61 ≤ latticePointCount (stdLattice 2) (K₀.map R)` (exceeding
   `G(K₀, ℤ^2) - (2^2 - 1) = 63 - 3 = 60`, directly refuting the `2^d - 1` vertex-drop step
   `V2.tex:207` of Theorem 5 when `α_i ∉ ℤ`),
4. `84 ≤ bhwBound (stdLattice 2) (K₀.map R)`,
5. `¬ ∀ y ∈ (stdLattice 2 : Set _) \ K₀, ‖y‖ ≤ √2 (10 + Δ)` (refuting the proof's worst-case
   norm bound `‖y‖_2 ≤ (α_1 + Δ)√d` at `V2.tex:251`). -/
theorem explicit_radius_noninteger_counterexample :
    let α : Fin 2 → ℝ := ![10, 149 / 100]
    have hα : ∀ i, 0 < α i := fun i ↦ by fin_cases i <;> norm_num [α]
    let K₀ := boxBody α hα
    let Δ : ℝ := 51 / 100
    let θ : ℝ := 3 / 100
    let R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := rot2D θ
    LinearMap.det (R : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 1 ∧
      sInf {r : ℝ | ∃ x ∈ frontier (K₀ : Set (EuclideanSpace ℝ (Fin 2))),
        ∃ y ∈ (stdLattice 2 : Set (EuclideanSpace ℝ (Fin 2))) \ (K₀ : Set _),
        r = dist x y} = Δ ∧
      ‖(R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
        ContinuousLinearMap.id ℝ _‖ < Δ / (Real.sqrt 2 * (10 + Δ)) ∧
      61 ≤ latticePointCount (stdLattice 2)
        (K₀.map (R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) ∧
      84 ≤ bhwBound (stdLattice 2)
        (K₀.map (R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) ∧
      ¬ (∀ y ∈ (stdLattice 2 : Set (EuclideanSpace ℝ (Fin 2))) \ (K₀ : Set _),
        ‖y‖ ≤ Real.sqrt 2 * (10 + Δ)) := by
  intro α hα K₀ Δ θ R
  have hsin_abs : |Real.sin θ| ≤ 3 / 100 := by
    have h1 := Real.abs_sin_le_abs (x := θ)
    have h2 : |θ| = 3 / 100 := by
      dsimp only [θ]
      norm_num
    rw [h2] at h1
    exact h1
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hcos_ge : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
  have hcos_nonneg : 0 ≤ Real.cos θ := by
    have : (19991 / 20000 : ℝ) ≤ 1 - θ ^ 2 / 2 := by norm_num [θ]
    linarith
  refine ⟨det_rot2D θ, exact_dist_frontier_box_51_100 hα, ?_,
    latticePointCount_rot_box_ge_61 hα hsin_abs hcos_le hcos_nonneg,
    bhwBound_rot_box_ge_84 hα hsin_abs hcos_le hcos_nonneg, ?_⟩
  · have hnorm_le : ‖(R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
        ContinuousLinearMap.id ℝ _‖ ≤ 3 / 100 :=
      rot2D_sub_id_norm_le hcos_ge (by norm_num [θ])
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hden_pos : 0 < Real.sqrt 2 * (10 + Δ) := by
      have : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      have : 0 < 10 + Δ := by norm_num [Δ]
      positivity
    have hden_lt : Real.sqrt 2 * (10 + Δ) < (3 / 2) * (10 + Δ) := by
      have : 0 < 10 + Δ := by norm_num [Δ]
      nlinarith
    have hlt_rhs : (3 / 100 : ℝ) < Δ / (Real.sqrt 2 * (10 + Δ)) := by
      rw [lt_div_iff₀ hden_pos]
      nlinarith [show Δ = 51 / 100 from rfl]
    exact lt_of_le_of_lt hnorm_le hlt_rhs
  · intro hall
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![11, 11]
    have hy_mem : y ∈ (stdLattice 2 : Set (EuclideanSpace ℝ (Fin 2))) \ (K₀ : Set _) := by
      refine ⟨mem_stdLattice_iff.2 fun i ↦ ?_, fun hyK ↦ ?_⟩
      · fin_cases i <;> exact ⟨11, by simp [y]⟩
      · rw [SetLike.mem_coe, mem_boxBody_iff] at hyK
        have : |y 0| ≤ 10 := by simpa [α] using hyK 0
        norm_num [y] at this
    have hbound := hall y hy_mem
    have hnorm_y : ‖y‖ = 11 * Real.sqrt 2 := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin 2, ‖y i‖ ^ 2 = 121 * 2 := by
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, y,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
      rw [hsum, Real.sqrt_mul (by norm_num),
        show (121 : ℝ) = 11 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hlt : Real.sqrt 2 * (10 + Δ) < 11 * Real.sqrt 2 := by
      have : (10 + Δ) * Real.sqrt 2 < 11 * Real.sqrt 2 :=
        mul_lt_mul_of_pos_right (by norm_num [Δ]) hsqrt2_pos
      linarith
    linarith

/-! ### Erratum 3: Integer coordinates in the `L_p` threshold (`thm:lp`, `V2.tex:265-274`) -/

/-- **Counterexample to Theorem 7 (`V2.tex:265-274`)**:
For `α = (1, 3 / 2)`, the unique non-integer index `i = 1` produces a positive threshold
`Real.log 2 / Real.log ((3 / 2) / 1) > 0`, yet for every `p ≥ 1`, the lattice point
`z = e_0 + e_1 ∈ K_∞ ∩ ℤ^2` satisfies `1 < ∑ i, |z_i / α_i|^p`, so
`K_p ∩ ℤ^2 ≠ K_∞ ∩ ℤ^2`. -/
theorem lp_threshold_integer_coord_counterexample :
    let α : Fin 2 → ℝ := ![1, 3 / 2]
    have hα : ∀ i, 0 < α i := fun i ↦ by fin_cases i <;> norm_num [α]
    (∀ i : Fin 2, (¬ ∃ n : ℤ, (n : ℝ) = α i) ↔ i = 1) ∧
      0 < Real.log 2 / Real.log ((3 / 2) / 1) ∧
      ∀ p : ℝ, 1 ≤ p →
        let z : EuclideanSpace ℝ (Fin 2) :=
          EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
        z ∈ (boxBody α hα : Set (EuclideanSpace ℝ (Fin 2))) ∩ (stdLattice 2 : Set _) ∧
          1 < ∑ i : Fin 2, |z i / α i| ^ p ∧
          {x : EuclideanSpace ℝ (Fin 2) | ∑ i : Fin 2, |x i / α i| ^ p ≤ 1} ∩
            (stdLattice 2 : Set _) ≠
            (boxBody α hα : Set (EuclideanSpace ℝ (Fin 2))) ∩ (stdLattice 2 : Set _) := by
  intro α hα
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, iff_false, not_not]
      exact ⟨1, by simp [α]⟩
    · simp only [Fin.mk_one, Fin.isValue, iff_true, not_exists]
      intro n hn
      have hn2 : ((2 * n : ℤ) : ℝ) = 3 := by
        push_cast
        have : (n : ℝ) = 3 / 2 := by simpa [α] using hn
        linarith
      have : (2 * n : ℤ) = 3 := (Int.cast_inj (α := ℝ)).1 (by simpa using hn2)
      omega
  · exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  · intro p _ z
    have hz_mem : z ∈ (boxBody α hα : Set (EuclideanSpace ℝ (Fin 2))) ∩ (stdLattice 2 : Set _) := by
      refine ⟨?_, Submodule.add_mem _ (Submodule.subset_span (Set.mem_range_self 0))
        (Submodule.subset_span (Set.mem_range_self 1))⟩
      rw [SetLike.mem_coe, mem_boxBody_iff]
      intro i
      fin_cases i <;> norm_num [z, α, Pi.single_apply]
    have hsum : 1 < ∑ i : Fin 2, |z i / α i| ^ p := by
      simp only [Fin.sum_univ_two, z, α, PiLp.add_apply, PiLp.single_apply,
        ↓reduceIte, zero_ne_one, one_ne_zero, add_zero, zero_add,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h0 : |(1 : ℝ) / 1| ^ p = 1 := by norm_num
      have h1 : |(1 : ℝ) / (3 / 2)| ^ p = (2 / 3 : ℝ) ^ p := by
        congr 1
        norm_num
      rw [h0, h1]
      have hpos : (0 : ℝ) < (2 / 3 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
      linarith
    refine ⟨hz_mem, hsum, fun heq ↦ ?_⟩
    have hz_in : z ∈ {x : EuclideanSpace ℝ (Fin 2) | ∑ i : Fin 2, |x i / α i| ^ p ≤ 1} ∩
        (stdLattice 2 : Set _) := by
      rw [heq]
      exact hz_mem
    exact not_le_of_gt hsum hz_in.1

end Papers.arxiv_2602_06662
