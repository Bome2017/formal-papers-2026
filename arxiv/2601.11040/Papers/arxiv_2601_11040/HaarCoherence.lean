module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao Yi, "Certifying unknown-basis
   pure-state entanglement dimensionality with few measurement settings", arXiv:2601.11040,
   https://arxiv.org/abs/2601.11040. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2601_11040.FrameReduction
public import Papers.arxiv_2601_11040.LevyLemma
public import TauCeti.Topology.Algebra.UnitaryGroup
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Haar-Random Unitary Measure and Coherence Concentration (Appendix D.2–D.3)

This module formalizes the Lipschitz bounds (`main.tex:581`), **Lemma** (`lem:randomweyl`,
`main.tex:545-550`), the normalized Haar probability measure on $U(d)$, and **Lemma**
(`lem:muU`, `main.tex:562-567`) of `arXiv:2601.11040`.

## Main definitions
- `haarUnitaryMeasure`: normalized Haar probability measure on `Matrix.unitaryGroup (Fin d) ℂ`.
- `unitarySphereAct`: action of `U ∈ U(d)` on unit vectors in `ℂ^d`.

## Main results
- `lipschitzWith_two_abs_inner_self`, `lipschitzWith_two_re_inner_self`: `2`-Lipschitz bounds
  (`main.tex:581`).
- `haar_state_max_pauli_tail`: **Lemma** (`lem:randomweyl`, `main.tex:545-550`).
- `map_haarUnitaryMeasure_apply_eq_uniformSphere`: every column of a Haar unitary is uniform on
  the complex unit sphere.
- `haar_unitary_muU_tail`: **Lemma** (`lem:muU`, `main.tex:562-567`), bounding $\mu_U$ via the
  four-vector polarization identity.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Real Finset TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2601_11040

/-! ### Section 3: Lipschitz bounds (`main.tex:581`) and `lem:randomweyl` (`main.tex:545-550`) -/

private lemma norm_toEuclideanLin_le_of_norm_le_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : ‖A‖ ≤ 1) (x : EuclideanSpace ℂ (Fin d)) : ‖A.toEuclideanLin x‖ ≤ ‖x‖ := by
  have h := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)).le_opNorm x
  have hnorm : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ = ‖A‖ := by
    rw [Matrix.l2_opNorm_def]; rfl
  rw [hnorm] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg x) hA)

/-- A unitary matrix preserves the Euclidean norm under `Matrix.toEuclideanLin`. -/
theorem norm_toEuclideanLin_unitary {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (x : EuclideanSpace ℂ (Fin d)) :
    ‖U.toEuclideanLin x‖ = ‖x‖ := by
  have hinner : ⟪U.toEuclideanLin x, U.toEuclideanLin x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hmul : Uᴴ.toEuclideanLin (U.toEuclideanLin x) = x := by
      ext k; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hU']
    rw [hmul]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
  have hre := congr_arg Complex.re hinner
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  nlinarith [norm_nonneg (U.toEuclideanLin x), norm_nonneg x]

/-- A unitary matrix has `ℓ₂` operator norm at most `1`. -/
theorem l2_opNorm_le_one_of_mem_unitaryGroup {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) : ‖U‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  exact (norm_toEuclideanLin_unitary hU x).le

/-- `f₁(v) = |⟨v | P | v⟩|` is `2`-Lipschitz on the unit sphere when `‖P‖ ≤ 1` (`main.tex:581`). -/
theorem lipschitzWith_two_abs_inner_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : ‖A‖ ≤ 1) :
    LipschitzWith 2 (fun v : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      ‖⟪(v : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin v⟫_ℂ‖) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  simp only [NNReal.coe_ofNat, Subtype.dist_eq, dist_eq_norm]
  have hAop := norm_toEuclideanLin_le_of_norm_le_one hA
  have hu1 : ‖(u : EuclideanSpace ℂ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hv1 : ‖(v : EuclideanSpace ℂ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hdiff : ⟪(u : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin u⟫_ℂ -
      ⟪(v : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin v⟫_ℂ =
      ⟪(u : EuclideanSpace ℂ (Fin d)) - v, A.toEuclideanLin u⟫_ℂ +
      ⟪(v : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin ((u : EuclideanSpace ℂ (Fin d)) -
        v)⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]; ring
  calc
    |‖⟪(u : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin u⟫_ℂ‖ -
        ‖⟪(v : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin v⟫_ℂ‖|
      ≤ ‖⟪(u : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin u⟫_ℂ -
          ⟪(v : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin v⟫_ℂ‖ := abs_norm_sub_norm_le _ _
    _ ≤ ‖⟪(u : EuclideanSpace ℂ (Fin d)) - v, A.toEuclideanLin u⟫_ℂ‖ +
        ‖⟪(v : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin ((u : EuclideanSpace ℂ (Fin d)) -
          v)⟫_ℂ‖ := by
        rw [hdiff]; exact norm_add_le _ _
    _ ≤ ‖(u : EuclideanSpace ℂ (Fin d)) - v‖ * ‖A.toEuclideanLin u‖ +
        ‖(v : EuclideanSpace ℂ (Fin d))‖ * ‖A.toEuclideanLin ((u : EuclideanSpace ℂ (Fin d)) -
          v)‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖(u : EuclideanSpace ℂ (Fin d)) - v‖ * 1 + 1 * ‖(u : EuclideanSpace ℂ (Fin d)) - v‖ := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left ((hAop u).trans_eq hu1) (norm_nonneg _)
        · rw [hv1, one_mul, one_mul]; exact hAop _
    _ = 2 * ‖(u : EuclideanSpace ℂ (Fin d)) - v‖ := by ring

/-- `f₂(w) = |⟨v | P | w⟩|` is `1`-Lipschitz on the unit sphere for unit `v` and `‖P‖ ≤ 1`
(`main.tex:581`). -/
theorem lipschitzWith_one_abs_inner_left {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : ‖A‖ ≤ 1)
    {v : EuclideanSpace ℂ (Fin d)} (hv : ‖v‖ = 1) :
    LipschitzWith 1 (fun w : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      ‖⟪v, A.toEuclideanLin w⟫_ℂ‖) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro w₁ w₂
  simp only [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm]
  have hAop := norm_toEuclideanLin_le_of_norm_le_one hA
  calc
    |‖⟪v, A.toEuclideanLin w₁⟫_ℂ‖ - ‖⟪v, A.toEuclideanLin w₂⟫_ℂ‖|
      ≤ ‖⟪v, A.toEuclideanLin w₁⟫_ℂ - ⟪v, A.toEuclideanLin w₂⟫_ℂ‖ := abs_norm_sub_norm_le _ _
    _ = ‖⟪v, A.toEuclideanLin ((w₁ : EuclideanSpace ℂ (Fin d)) - w₂)⟫_ℂ‖ := by
        rw [← inner_sub_right, ← map_sub]
    _ ≤ ‖v‖ * ‖A.toEuclideanLin ((w₁ : EuclideanSpace ℂ (Fin d)) - w₂)‖ := norm_inner_le_norm _ _
    _ ≤ 1 * ‖(w₁ : EuclideanSpace ℂ (Fin d)) - w₂‖ := by
        rw [hv]; exact mul_le_mul_of_nonneg_left (hAop _) zero_le_one
    _ = ‖(w₁ : EuclideanSpace ℂ (Fin d)) - w₂‖ := one_mul _

/-- `v ↦ Re ⟨v | P | v⟩` is `2`-Lipschitz on the unit sphere when `‖P‖ ≤ 1`. -/
theorem lipschitzWith_two_re_inner_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : ‖A‖ ≤ 1) :
    LipschitzWith 2 (fun v : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      (⟪(v : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin v⟫_ℂ).re) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  simp only [NNReal.coe_ofNat, Subtype.dist_eq, dist_eq_norm]
  have hAop := norm_toEuclideanLin_le_of_norm_le_one hA
  have hu1 : ‖(u : EuclideanSpace ℂ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hv1 : ‖(v : EuclideanSpace ℂ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hdiff : ⟪(u : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin u⟫_ℂ -
      ⟪(v : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin v⟫_ℂ =
      ⟪(u : EuclideanSpace ℂ (Fin d)) - v, A.toEuclideanLin u⟫_ℂ +
      ⟪(v : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin ((u : EuclideanSpace ℂ (Fin d)) -
        v)⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]; ring
  calc
    |(⟪(u : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin u⟫_ℂ).re -
        (⟪(v : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin v⟫_ℂ).re|
      = |(⟪(u : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin u⟫_ℂ -
          ⟪(v : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin v⟫_ℂ).re| := by
        rw [Complex.sub_re]
    _ ≤ ‖⟪(u : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin u⟫_ℂ -
          ⟪(v : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin v⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖(u : EuclideanSpace ℂ (Fin d)) - v‖ * 1 + 1 * ‖(u : EuclideanSpace ℂ (Fin d)) - v‖ := by
        rw [hdiff]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left ((hAop u).trans_eq hu1) (norm_nonneg _))
        · exact (norm_inner_le_norm _ _).trans (by rw [hv1, one_mul, one_mul]; exact hAop _)
    _ = 2 * ‖(u : EuclideanSpace ℂ (Fin d)) - v‖ := by ring

/-- Expectation of `Re ⟨v | A | v⟩` over a Haar random state `|v⟩ ∈ S(ℂ^d)` equals
`(Re Tr A) / d`. -/
theorem integral_re_inner_uniformSphere {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ∫ v : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1,
        (⟪(v : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin v⟫_ℂ).re
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin d)) =
      A.trace.re / (d : ℝ) := by
  let B : EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ LinearMap.toContinuousLinearMap
          { toFun := fun y ↦ (⟪x, A.toEuclideanLin y⟫_ℂ).re
            map_add' := fun y₁ y₂ ↦ by simp [map_add, inner_add_right]
            map_smul' := fun c y ↦ by
              change (⟪x, A.toEuclideanLin ((c : ℂ) • y)⟫_ℂ).re =
                c * (⟪x, A.toEuclideanLin y⟫_ℂ).re
              rw [map_smul, inner_smul_right]
              simp }
        map_add' := fun x₁ x₂ ↦ by ext y; simp [inner_add_left]
        map_smul' := fun c x ↦ by
          ext y
          change (⟪(c : ℂ) • x, A.toEuclideanLin y⟫_ℂ).re =
            c * (⟪x, A.toEuclideanLin y⟫_ℂ).re
          rw [inner_smul_left]
          simp }
  let eR : OrthonormalBasis (Fin (2 * d)) ℝ (EuclideanSpace ℂ (Fin d)) :=
    (EuclideanSpace.basisFun (Fin (2 * d)) ℝ).map
      (TauCeti.complexEuclideanRealLinearIsometryEquiv d).symm
  have h := TauCeti.Probability.integral_bilinear_self_uniformSphereMeasure eR B
  have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) = 2 * d := by
    have hf := (TauCeti.complexEuclideanRealLinearIsometryEquiv d).toLinearEquiv.finrank_eq
    rwa [finrank_euclideanSpace_fin] at hf
  rw [hfin] at h
  -- Evaluate `∑ k : Fin (2 * d), B (eR k) (eR k) = 2 * (A.trace).re`.
  have hsum : ∑ k : Fin (2 * d), B (eR k) (eR k) = 2 * A.trace.re := by
    let eqv : Fin d × Fin 2 ≃ Fin (2 * d) :=
      finProdFinEquiv.trans (finCongr (Nat.mul_comm d 2))
    rw [← Equiv.sum_comp eqv]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply,
      Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have he0 : eR (eqv (j, 0)) = EuclideanSpace.single j (1 : ℂ) := by
      ext m
      simp only [eR, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply,
        TauCeti.complexEuclideanRealLinearIsometryEquiv_symm_apply, PiLp.single_apply,
        eqv, Equiv.trans_apply, finCongr_apply]
      by_cases hm : m = j
      · subst hm; simp
      · have hne0 : Fin.cast (Nat.mul_comm d 2) (finProdFinEquiv (m, (0 : Fin 2))) ≠
            Fin.cast (Nat.mul_comm d 2) (finProdFinEquiv (j, (0 : Fin 2))) := by
          intro heq
          have := finProdFinEquiv.injective (Fin.cast_injective _ heq)
          exact hm (Prod.mk.inj this).1
        have hne1 : Fin.cast (Nat.mul_comm d 2) (finProdFinEquiv (m, (1 : Fin 2))) ≠
            Fin.cast (Nat.mul_comm d 2) (finProdFinEquiv (j, (0 : Fin 2))) := by
          intro heq
          have := finProdFinEquiv.injective (Fin.cast_injective _ heq)
          exact absurd (Prod.mk.inj this).2 (by decide)
        simp [hm, hne0, hne1]
    have he1 : eR (eqv (j, 1)) = EuclideanSpace.single j Complex.I := by
      ext m
      simp only [eR, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply,
        TauCeti.complexEuclideanRealLinearIsometryEquiv_symm_apply, PiLp.single_apply,
        eqv, Equiv.trans_apply, finCongr_apply]
      by_cases hm : m = j
      · subst hm
        have hne : Fin.cast (Nat.mul_comm d 2) (finProdFinEquiv (m, (0 : Fin 2))) ≠
            Fin.cast (Nat.mul_comm d 2) (finProdFinEquiv (m, (1 : Fin 2))) := by
          intro heq
          have := finProdFinEquiv.injective (Fin.cast_injective _ heq)
          exact absurd (Prod.mk.inj this).2 (by decide)
        simp [hne]
      · have hne0 : Fin.cast (Nat.mul_comm d 2) (finProdFinEquiv (m, (0 : Fin 2))) ≠
            Fin.cast (Nat.mul_comm d 2) (finProdFinEquiv (j, (1 : Fin 2))) := by
          intro heq
          have := finProdFinEquiv.injective (Fin.cast_injective _ heq)
          exact hm (Prod.mk.inj this).1
        have hne1 : Fin.cast (Nat.mul_comm d 2) (finProdFinEquiv (m, (1 : Fin 2))) ≠
            Fin.cast (Nat.mul_comm d 2) (finProdFinEquiv (j, (1 : Fin 2))) := by
          intro heq
          have := finProdFinEquiv.injective (Fin.cast_injective _ heq)
          exact hm (Prod.mk.inj this).1
        simp [hm, hne0, hne1]
    have hdiag0 : B (eR (eqv (j, 0))) (eR (eqv (j, 0))) = (A j j).re := by
      rw [he0]
      have h1 : A.toEuclideanLin (EuclideanSpace.single j (1 : ℂ)) =
          WithLp.toLp 2 (fun i ↦ A i j) := by
        ext i; simp [Matrix.toLpLin_apply]
      change (⟪EuclideanSpace.single j (1 : ℂ),
        A.toEuclideanLin (EuclideanSpace.single j (1 : ℂ))⟫_ℂ).re = (A j j).re
      rw [h1]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply]
    have hdiag1 : B (eR (eqv (j, 1))) (eR (eqv (j, 1))) = (A j j).re := by
      rw [he1]
      have hsingle : EuclideanSpace.single j Complex.I =
          Complex.I • EuclideanSpace.single j (1 : ℂ) := by
        ext m; by_cases hm : m = j <;> simp [hm]
      rw [hsingle]
      change (⟪Complex.I • EuclideanSpace.single j (1 : ℂ),
        A.toEuclideanLin (Complex.I • EuclideanSpace.single j (1 : ℂ))⟫_ℂ).re = (A j j).re
      rw [map_smul, inner_smul_left, inner_smul_right]
      simp only [Complex.conj_I]
      have hI : -Complex.I * (Complex.I * ⟪EuclideanSpace.single j (1 : ℂ),
          A.toEuclideanLin (EuclideanSpace.single j (1 : ℂ))⟫_ℂ) =
          ⟪EuclideanSpace.single j (1 : ℂ),
            A.toEuclideanLin (EuclideanSpace.single j (1 : ℂ))⟫_ℂ := by
        rw [← mul_assoc]; simp
      rw [hI]
      simpa [B, he0] using hdiag0
    rw [hdiag0, hdiag1]; ring
  have hcast : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; ring
  rw [hsum, hcast, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h
  exact h

/-- Single-operator Pauli tail for a Haar-random state `|v⟩ ∈ S(ℂ^d)`:
for any traceless Hermitian unitary `P ∈ U(d)` (`d ≥ 1`) and `ε ≥ 0`,
`Pr { |⟨v | P | v⟩| ≥ ε } ≤ 2 exp(-d ε² / (6 π²))`. -/
theorem haar_state_pauli_tail {d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin d) (Fin d) ℂ}
    (hHerm : A.IsHermitian) (hNorm : ‖A‖ ≤ 1) (hTr : A.trace = 0) {ε : ℝ} (hε : 0 ≤ ε) :
    (uniformSphereMeasure (EuclideanSpace ℂ (Fin d))).real
        {v | ε ≤ ‖⟪(v : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin v⟫_ℂ‖} ≤
      2 * Real.exp (-((d : ℝ) * ε ^ 2) / (6 * Real.pi ^ 2)) := by
  have hmean := integral_re_inner_uniformSphere A
  rw [hTr, Complex.zero_re, zero_div] at hmean
  have hlevy := levy_lemma_complex_tight hd (L := 2) (by norm_num)
    (lipschitzWith_two_re_inner_self hNorm) hε
  rw [hmean] at hlevy
  have hreal (v : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
      ‖⟪(v : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin v⟫_ℂ‖ =
        |(⟪(v : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin v⟫_ℂ).re| := by
    have hconj : star ⟪(v : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin v⟫_ℂ =
        ⟪(v : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin v⟫_ℂ := by
      rw [Complex.star_def, inner_conj_symm, isHermitian_inner_toEuclideanLin hHerm]
    have him : (⟪(v : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin v⟫_ℂ).im = 0 := by
      have h := congr_arg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    have heq : ⟪(v : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin v⟫_ℂ =
        ((⟪(v : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin v⟫_ℂ).re : ℂ) :=
      Complex.ext rfl (by simp [him])
    conv_lhs => rw [heq]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hset : {v : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 |
      ε ≤ ‖⟪(v : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin v⟫_ℂ‖} =
      {v : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 |
        ε ≤ |(⟪(v : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin v⟫_ℂ).re - 0|} := by
    ext v; simp [hreal v]
  rw [hset]
  refine hlevy.trans_eq ?_
  congr 2
  norm_num
  ring

/-- **Lemma (`lem:randomweyl`, `main.tex:545-550`)**:
For a Haar-random pure state `|v⟩ ∈ S(ℂ^d)` (`d ≥ 2`), `0 < η ≤ 1`, and any Hermitian
operator basis `{P_a}_{a ∈ κ}` with `‖P_a‖ ≤ 1` (in particular the `n`-qubit Pauli group),
`Pr { max_{a ≠ idIdx} |⟨v | P_a | v⟩|² ≥ 18 π² log(d / η) / d } ≤ η`. -/
theorem haar_state_max_pauli_tail {d : ℕ} (hd : 2 ≤ d)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : κ → Matrix (Fin d) (Fin d) ℂ} {idIdx : κ}
    (hP : IsHermitianOperatorBasis P idIdx)
    (hNorm : ∀ a, ‖P a‖ ≤ 1)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (uniformSphereMeasure (EuclideanSpace ℂ (Fin d))).real
        {v | ∃ a ≠ idIdx,
          18 * Real.pi ^ 2 * Real.log ((d : ℝ) / η) / (d : ℝ) ≤
            ‖⟪(v : EuclideanSpace ℂ (Fin d)), (P a).toEuclideanLin v⟫_ℂ‖ ^ 2} ≤ η := by
  have : Nontrivial (EuclideanSpace ℂ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  set σ := uniformSphereMeasure (EuclideanSpace ℂ (Fin d))
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog_nn : 0 ≤ Real.log ((d : ℝ) / η) := Real.log_nonneg (by rw [one_le_div hη0]; linarith)
  set ε := Real.sqrt (18 * Real.pi ^ 2 * Real.log ((d : ℝ) / η) / (d : ℝ))
  have hε : 0 ≤ ε := Real.sqrt_nonneg _
  have hε_sq : ε ^ 2 = 18 * Real.pi ^ 2 * Real.log ((d : ℝ) / η) / (d : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hnorm_le (a : κ) : ‖P a‖ ≤ 1 := hNorm a
  have hsub : {v : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 |
      ∃ a ≠ idIdx, ε ^ 2 ≤ ‖⟪(v : EuclideanSpace ℂ (Fin d)), (P a).toEuclideanLin v⟫_ℂ‖ ^ 2} ⊆
      ⋃ a ∈ Finset.univ.erase idIdx,
        {v | ε ≤ ‖⟪(v : EuclideanSpace ℂ (Fin d)), (P a).toEuclideanLin v⟫_ℂ‖} := by
    rintro v ⟨a, ha, hge⟩
    refine Set.mem_iUnion₂.mpr ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩, ?_⟩
    exact le_of_sq_le_sq hge (norm_nonneg _)
  rw [← hε_sq]
  have hcard : ((Finset.univ.erase idIdx).card : ℝ) ≤ (d : ℝ) ^ 2 := by
    have h1 : (Finset.univ.erase idIdx).card ≤ Fintype.card κ :=
      (Finset.card_le_univ _).trans_eq rfl
    have h2 : Fintype.card κ = d * d := by simpa [Fintype.card_fin] using hP.card_eq
    have h3 : (Finset.univ.erase idIdx).card ≤ d ^ 2 := by rw [sq, ← h2]; exact h1
    exact_mod_cast h3
  calc
    σ.real {v | ∃ a ≠ idIdx, ε ^ 2 ≤
        ‖⟪(v : EuclideanSpace ℂ (Fin d)), (P a).toEuclideanLin v⟫_ℂ‖ ^ 2}
      ≤ σ.real (⋃ a ∈ Finset.univ.erase idIdx,
          {v | ε ≤ ‖⟪(v : EuclideanSpace ℂ (Fin d)), (P a).toEuclideanLin v⟫_ℂ‖}) :=
        measureReal_mono hsub (measure_ne_top σ _)
    _ ≤ ∑ a ∈ Finset.univ.erase idIdx,
          σ.real {v | ε ≤ ‖⟪(v : EuclideanSpace ℂ (Fin d)), (P a).toEuclideanLin v⟫_ℂ‖} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _a ∈ Finset.univ.erase idIdx,
          2 * Real.exp (-((d : ℝ) * ε ^ 2) / (6 * Real.pi ^ 2)) :=
        Finset.sum_le_sum fun a ha ↦
          haar_state_pauli_tail (by omega) (hP.isHermitian a) (hnorm_le a)
            (hP.trace_eq_zero (Finset.mem_erase.mp ha).1) hε
    _ = ((Finset.univ.erase idIdx).card : ℝ) *
          (2 * Real.exp (-((d : ℝ) * ε ^ 2) / (6 * Real.pi ^ 2))) := by
        simp [nsmul_eq_mul]
    _ ≤ (d : ℝ) ^ 2 * (2 * Real.exp (-((d : ℝ) * ε ^ 2) / (6 * Real.pi ^ 2))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ η := by
        have harg : -((d : ℝ) * ε ^ 2) / (6 * Real.pi ^ 2) = -3 * Real.log ((d : ℝ) / η) := by
          rw [hε_sq]
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          field_simp [hd_pos.ne', hpi]
          ring
        rw [harg]
        have hexp : Real.exp (-3 * Real.log ((d : ℝ) / η)) = (η / (d : ℝ)) ^ 3 := by
          have hr : 0 < (d : ℝ) / η := div_pos hd_pos hη0
          rw [show -3 * Real.log ((d : ℝ) / η) = (3 : ℕ) * Real.log (η / (d : ℝ)) by
            rw [Real.log_div hη0.ne' hd_pos.ne', Real.log_div hd_pos.ne' hη0.ne']; push_cast; ring]
          rw [← Real.log_pow, Real.exp_log (pow_pos (div_pos hη0 hd_pos) 3)]
        rw [hexp, div_pow]
        have h2d : 2 * η ^ 3 ≤ (d : ℝ) * η := by
          have hη_sq : η ^ 2 ≤ 1 := by nlinarith
          nlinarith
        have h1 : (d : ℝ) ^ 2 * (2 * (η ^ 3 / (d : ℝ) ^ 3)) = 2 * η ^ 3 / (d : ℝ) := by
          field_simp [hd_pos.ne']
        rw [h1, div_le_iff₀ hd_pos]
        linarith

/-! ### Section 4: Normalized Haar probability measure on `U(d)` and Lemma `lem:muU` -/

/-- The whole compact group `U(d)` as a `PositiveCompacts`. -/
@[expose] def unitaryGroupUnivCompact (d : ℕ) :
    TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin d) ℂ) :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp [interior_univ]⟩

/-- The canonical normalized Haar probability measure on the compact unitary group
`Matrix.unitaryGroup (Fin d) ℂ`. -/
@[expose] def haarUnitaryMeasure (d : ℕ) : Measure (Matrix.unitaryGroup (Fin d) ℂ) :=
  Measure.haarMeasure (unitaryGroupUnivCompact d)

/-- `haarUnitaryMeasure d` is a Haar measure on `Matrix.unitaryGroup (Fin d) ℂ`. -/
instance isHaarMeasure_haarUnitaryMeasure (d : ℕ) :
    (haarUnitaryMeasure d).IsHaarMeasure := by
  unfold haarUnitaryMeasure
  infer_instance

/-- `haarUnitaryMeasure d` is a probability measure on `Matrix.unitaryGroup (Fin d) ℂ`. -/
instance isProbabilityMeasure_haarUnitaryMeasure (d : ℕ) :
    IsProbabilityMeasure (haarUnitaryMeasure d) where
  measure_univ := by
    have h := Measure.haarMeasure_closure_self (K₀ := unitaryGroupUnivCompact d)
    simpa [haarUnitaryMeasure, unitaryGroupUnivCompact] using h

/-- Compactness of `U(d)` implies right multiplication invariance of `haarUnitaryMeasure d`. -/
theorem map_mul_right_haarUnitaryMeasure (d : ℕ) (V : Matrix.unitaryGroup (Fin d) ℂ) :
    (haarUnitaryMeasure d).map (fun U ↦ U * V) = haarUnitaryMeasure d := by
  let μ := haarUnitaryMeasure d
  let ν := μ.map (fun U ↦ U * V)
  have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦ U * V) :=
    continuous_id.mul continuous_const
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hcont.aemeasurable).mpr inferInstance
  have hν_left : ν.IsMulLeftInvariant := by
    refine ⟨fun W ↦ ?_⟩
    dsimp only [ν]
    have hW : Continuous (fun x : Matrix.unitaryGroup (Fin d) ℂ ↦ W * x) :=
      Continuous.mul continuous_const continuous_id
    rw [Measure.map_map hW.measurable hcont.measurable]
    have hassoc : (fun x : Matrix.unitaryGroup (Fin d) ℂ ↦ W * x) ∘ (fun U ↦ U * V) =
        (fun U ↦ U * V) ∘ (fun U ↦ W * U) := by
      ext U; simp [mul_assoc]
    rw [hassoc, ← Measure.map_map hcont.measurable hW.measurable,
      MeasureTheory.map_mul_left_eq_self μ W]
  have hν_haar : ν.IsHaarMeasure := by
    refine Measure.isHaarMeasure_of_isCompact_nonempty_interior ν Set.univ isCompact_univ
      (by simp [interior_univ]) ?_ ?_
    · rw [measure_univ]; exact one_ne_zero
    · rw [measure_univ]; exact ENNReal.one_ne_top
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure ν μ

/-- Unitary action on the unit sphere `U ↦ U v`. -/
@[expose] def unitarySphereAct {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (v : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 :=
  ⟨(U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin v, by
    rw [mem_sphere_zero_iff_norm, norm_toEuclideanLin_unitary U.2, mem_sphere_zero_iff_norm.mp v.2]⟩

private theorem continuous_unitarySphereAct {d : ℕ} :
    Continuous (fun p : Matrix.unitaryGroup (Fin d) ℂ ×
        Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      unitarySphereAct p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  have hentry (i j : Fin d) : Continuous fun A : Matrix (Fin d) (Fin d) ℂ ↦ A i j :=
    LinearMap.continuous_of_finiteDimensional
      ({ toFun := fun A ↦ A i j
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ)
  have h1 : Continuous fun p : Matrix.unitaryGroup (Fin d) ℂ ×
      Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      (p.1 : Matrix (Fin d) (Fin d) ℂ) *ᵥ (p.2 : EuclideanSpace ℂ (Fin d)).ofLp := by
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    have hterm (j : Fin d) : Continuous fun p : Matrix.unitaryGroup (Fin d) ℂ ×
        Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
        (p.1 : Matrix (Fin d) (Fin d) ℂ) i j * (p.2 : EuclideanSpace ℂ (Fin d)).ofLp j := by
      have hA : Continuous fun p : Matrix.unitaryGroup (Fin d) ℂ ×
          Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
          (p.1 : Matrix (Fin d) (Fin d) ℂ) i j :=
        (hentry i j).comp (continuous_subtype_val.comp continuous_fst)
      have hv : Continuous fun p : Matrix.unitaryGroup (Fin d) ℂ ×
          Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
          (p.2 : EuclideanSpace ℂ (Fin d)).ofLp j :=
        (continuous_apply j).comp
          ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d ↦ ℂ)).continuous.comp
            (continuous_subtype_val.comp continuous_snd))
      exact hA.mul hv
    classical
    refine Finset.induction_on (Finset.univ : Finset (Fin d)) (by simpa using continuous_const)
      fun a s ha ih ↦ ?_
    exact ((hterm a).add ih).congr fun p ↦ by simp [Pi.add_apply, Finset.sum_insert ha]
  exact (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d ↦ ℂ)).symm.continuous.comp h1

private theorem exists_unitary_map_vec {d : ℕ}
    (w x : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    ∃ V : Matrix.unitaryGroup (Fin d) ℂ, unitarySphereAct V w = x := by
  have hd : 0 < d := by
    by_contra h
    have h0 : d = 0 := by omega
    subst h0
    have h1 := mem_sphere_zero_iff_norm.mp w.2
    have h2 : ‖(w : EuclideanSpace ℂ (Fin 0))‖ = 0 := by
      simp [Subsingleton.elim (w : EuclideanSpace ℂ (Fin 0)) 0]
    linarith
  let i0 : Fin d := ⟨0, hd⟩
  let s : Set (Fin d) := {i0}
  let vw : Fin d → EuclideanSpace ℂ (Fin d) := fun _ ↦ (w : EuclideanSpace ℂ (Fin d))
  let vx : Fin d → EuclideanSpace ℂ (Fin d) := fun _ ↦ (x : EuclideanSpace ℂ (Fin d))
  have hw_orth : Orthonormal ℂ (s.domRestrict vw) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i = i0 := hi
    have hj' : j = i0 := hj
    subst hi'; subst hj'
    simp [vw, inner_self_eq_norm_sq_to_K, mem_sphere_zero_iff_norm.mp w.2]
  have hx_orth : Orthonormal ℂ (s.domRestrict vx) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i = i0 := hi
    have hj' : j = i0 := hj
    subst hi'; subst hj'
    simp [vx, inner_self_eq_norm_sq_to_K, mem_sphere_zero_iff_norm.mp x.2]
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = Fintype.card (Fin d) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨bw, hbw⟩ := hw_orth.exists_orthonormalBasis_extension_of_card_eq hfin
  obtain ⟨bx, hbx⟩ := hx_orth.exists_orthonormalBasis_extension_of_card_eq hfin
  -- Define unitary linear isometry sending `bw i ↦ bx i`, and extract its matrix.
  let Ulin : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) :=
    bw.repr.trans bx.repr.symm
  let Vmat : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of fun i j ↦ (Ulin (EuclideanSpace.single j (1 : ℂ))).ofLp i
  have hV_apply (z : EuclideanSpace ℂ (Fin d)) : Vmat.toEuclideanLin z = Ulin z := by
    have hz : z = ∑ j : Fin d, z.ofLp j • EuclideanSpace.single j (1 : ℂ) := by
      ext i
      simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
    conv_rhs => rw [hz]
    rw [map_sum]
    ext i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Vmat, Matrix.of_apply,
      WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      map_smul]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hV_mem : Vmat ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    have h1 := Ulin.inner_map_map (EuclideanSpace.single i (1 : ℂ))
      (EuclideanSpace.single j (1 : ℂ))
    rw [← hV_apply, ← hV_apply, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at h1
    have hmul (z : EuclideanSpace ℂ (Fin d)) :
        Vmatᴴ.toEuclideanLin (Vmat.toEuclideanLin z) = (Vmatᴴ * Vmat).toEuclideanLin z := by
      ext k; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hmul] at h1
    have hcol : (Vmatᴴ * Vmat).toEuclideanLin (EuclideanSpace.single j (1 : ℂ)) =
        WithLp.toLp 2 (fun k ↦ (Vmatᴴ * Vmat) k j) := by
      ext k; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.col_apply]
    have hL : ⟪EuclideanSpace.single i (1 : ℂ),
        (Vmatᴴ * Vmat).toEuclideanLin (EuclideanSpace.single j (1 : ℂ))⟫_ℂ =
        (Vmatᴴ * Vmat) i j := by
      rw [hcol]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply]
    have hR : ⟪EuclideanSpace.single i (1 : ℂ), EuclideanSpace.single j (1 : ℂ)⟫_ℂ =
        (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply,
        Matrix.one_apply, eq_comm]
    rw [hL, hR] at h1
    exact h1
  refine ⟨⟨Vmat, hV_mem⟩, Subtype.ext ?_⟩
  simp only [unitarySphereAct, hV_apply]
  have hw0 : (w : EuclideanSpace ℂ (Fin d)) = bw i0 := (hbw i0 rfl).symm
  have hx0 : (x : EuclideanSpace ℂ (Fin d)) = bx i0 := (hbx i0 rfl).symm
  rw [hw0, hx0]
  simp [Ulin]

/-- **Column marginal of Haar-random unitaries**: for any unit vector `w ∈ S(ℂ^d)`,
the pushforward of `haarUnitaryMeasure d` under `U ↦ U w` equals `uniformSphereMeasure (ℂ^d)`. -/
theorem map_haarUnitaryMeasure_apply_eq_uniformSphere {d : ℕ}
    (w : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    (haarUnitaryMeasure d).map (fun U ↦ unitarySphereAct U w) =
      uniformSphereMeasure (EuclideanSpace ℂ (Fin d)) := by
  have hd : 1 ≤ d := by
    by_contra h
    have h0 : d = 0 := by omega
    subst h0
    have h1 := mem_sphere_zero_iff_norm.mp w.2
    have h2 : ‖(w : EuclideanSpace ℂ (Fin 0))‖ = 0 := by
      simp [Subsingleton.elim (w : EuclideanSpace ℂ (Fin 0)) 0]
    linarith
  have : Nontrivial (EuclideanSpace ℂ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  set μU := haarUnitaryMeasure d
  set σ := uniformSphereMeasure (EuclideanSpace ℂ (Fin d))
  have hact_w : Measurable (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦ unitarySphereAct U w) :=
    (continuous_unitarySphereAct.comp (continuous_id.prodMk continuous_const)).measurable
  ext s hs
  rw [Measure.map_apply hact_w hs]
  -- For every fixed `U`, `x ↦ U x` preserves `σ`.
  have hU_pres (U : Matrix.unitaryGroup (Fin d) ℂ) :
      ∫⁻ x, s.indicator 1 (unitarySphereAct U x) ∂σ = σ s := by
    have hUU : (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    have hU'U : (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.2
    let fU : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d) :=
      { toLinearEquiv :=
          (LinearEquiv.ofLinearMap
            (Matrix.toEuclideanLin (U : Matrix (Fin d) (Fin d) ℂ))
            (Matrix.toEuclideanLin ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ))
            (by ext z i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hUU])
            (by ext z i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hU'U])).restrictScalars ℝ
        norm_map' := fun z ↦ norm_toEuclideanLin_unitary U.2 z }
    have hmap : Measure.map (unitarySphereAct U) σ = σ := by
      have h := fU.map_uniformSphereMeasure
      have hfU_eq : Subtype.map fU (fun x hx ↦ by simpa using hx) = unitarySphereAct U := by
        ext x i; rfl
      simpa [σ, hfU_eq] using h
    have hmeas_U : Measurable (unitarySphereAct U) :=
      (continuous_unitarySphereAct.comp (continuous_const.prodMk continuous_id)).measurable
    rw [← lintegral_indicator_one hs]
    conv_rhs => rw [← hmap]
    rw [lintegral_map (measurable_one.indicator hs) hmeas_U]
  -- By right invariance of `μU`, `∫⁻ U, 1_s(U x) ∂μU` is independent of `x ∈ S(ℂ^d)`.
  have hx_const (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
      ∫⁻ U, s.indicator 1 (unitarySphereAct U x) ∂μU =
        μU ((fun U ↦ unitarySphereAct U w) ⁻¹' s) := by
    obtain ⟨V, hV⟩ := exists_unitary_map_vec w x
    have hcomp (U : Matrix.unitaryGroup (Fin d) ℂ) :
        unitarySphereAct U x = unitarySphereAct (U * V) w := by
      rw [← hV]
      ext i
      simp [unitarySphereAct, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    simp_rw [hcomp]
    have hmul_meas : Measurable (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦ U * V) :=
      (continuous_id.mul continuous_const).measurable
    let g : Matrix.unitaryGroup (Fin d) ℂ → ℝ≥0∞ :=
      fun U ↦ s.indicator (1 : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 → ℝ≥0∞)
        (unitarySphereAct U w)
    have hg_meas : Measurable g := (measurable_one.indicator hs).comp hact_w
    calc
      ∫⁻ U, s.indicator 1 (unitarySphereAct (U * V) w) ∂μU
        = ∫⁻ U, g (U * V) ∂μU := rfl
      _ = ∫⁻ U, g U ∂(μU.map (fun U ↦ U * V)) := (lintegral_map hg_meas hmul_meas).symm
      _ = ∫⁻ U, g U ∂μU := by rw [map_mul_right_haarUnitaryMeasure d V]
      _ = μU ((fun U ↦ unitarySphereAct U w) ⁻¹' s) := by
          have hpre : g = ((fun U ↦ unitarySphereAct U w) ⁻¹' s).indicator 1 := by
            ext U; by_cases hU : unitarySphereAct U w ∈ s <;> simp [g, hU]
          rw [hpre, lintegral_indicator_one (hact_w hs)]
  -- Swap integrals via Tonelli's theorem.
  have hmeas_joint : Measurable (Function.uncurry fun
      (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1)
      (U : Matrix.unitaryGroup (Fin d) ℂ) ↦
      s.indicator (1 : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 → ℝ≥0∞)
        (unitarySphereAct U x)) :=
    (measurable_one.indicator hs).comp (continuous_unitarySphereAct.comp continuous_swap).measurable
  calc
    μU ((fun U ↦ unitarySphereAct U w) ⁻¹' s)
      = ∫⁻ _x, μU ((fun U ↦ unitarySphereAct U w) ⁻¹' s) ∂σ := by
        rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ x, ∫⁻ U, s.indicator 1 (unitarySphereAct U x) ∂μU ∂σ := by
        simp_rw [hx_const]
    _ = ∫⁻ U, ∫⁻ x, s.indicator 1 (unitarySphereAct U x) ∂σ ∂μU :=
        lintegral_lintegral_swap hmeas_joint.aemeasurable
    _ = ∫⁻ _U, σ s ∂μU := by simp_rw [hU_pres]
    _ = σ s := by rw [lintegral_const, measure_univ, mul_one]

/-- Four-vector polarization inequality for Hermitian operators:
for any orthonormal `u ⊥ v` and Hermitian `A`,
`‖⟨u | A | v⟩‖² ≤ (1/2) (‖⟨w₊|A|w₊⟩‖² + ‖⟨w₋|A|w₋⟩‖² + ‖⟨w₊ᵢ|A|w₊ᵢ⟩‖² + ‖⟨w₋ᵢ|A|w₋ᵢ⟩‖²)`. -/
private theorem sq_norm_inner_le_polarization {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℂ (Fin d)) :
    let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    let wp := c • (u + v)
    let wm := c • (u - v)
    let wpi := c • (u + Complex.I • v)
    let wmi := c • (u - Complex.I • v)
    ‖⟪u, A.toEuclideanLin v⟫_ℂ‖ ^ 2 ≤
      (1 / 2 : ℝ) * (‖⟪wp, A.toEuclideanLin wp⟫_ℂ‖ ^ 2 + ‖⟪wm, A.toEuclideanLin wm⟫_ℂ‖ ^ 2 +
        ‖⟪wpi, A.toEuclideanLin wpi⟫_ℂ‖ ^ 2 + ‖⟪wmi, A.toEuclideanLin wmi⟫_ℂ‖ ^ 2) := by
  intro c wp wm wpi wmi
  have hvu : ⟪v, A.toEuclideanLin u⟫_ℂ = star ⟪u, A.toEuclideanLin v⟫_ℂ := by
    rw [Complex.star_def, inner_conj_symm, isHermitian_inner_toEuclideanLin hA]
  have hc2 : (starRingEnd ℂ) c * c = (1 / 2 : ℂ) := by
    dsimp [c]
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hre : ⟪wp, A.toEuclideanLin wp⟫_ℂ - ⟪wm, A.toEuclideanLin wm⟫_ℂ =
      ((2 * (⟪u, A.toEuclideanLin v⟫_ℂ).re : ℝ) : ℂ) := by
    simp only [wp, wm, map_smul, map_add, map_sub, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    have hsum : ⟪u, A.toEuclideanLin v⟫_ℂ + ⟪v, A.toEuclideanLin u⟫_ℂ =
        ((2 * (⟪u, A.toEuclideanLin v⟫_ℂ).re : ℝ) : ℂ) := by
      rw [hvu, Complex.star_def, Complex.add_conj]
    linear_combination
      2 * (⟪u, A.toEuclideanLin v⟫_ℂ + ⟪v, A.toEuclideanLin u⟫_ℂ) * hc2 + hsum
  have him : ⟪wmi, A.toEuclideanLin wmi⟫_ℂ - ⟪wpi, A.toEuclideanLin wpi⟫_ℂ =
      ((2 * (⟪u, A.toEuclideanLin v⟫_ℂ).im : ℝ) : ℂ) := by
    simp only [wpi, wmi, map_smul, map_add, map_sub, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, Complex.conj_I]
    have hdiff : Complex.I * (⟪v, A.toEuclideanLin u⟫_ℂ - ⟪u, A.toEuclideanLin v⟫_ℂ) =
        ((2 * (⟪u, A.toEuclideanLin v⟫_ℂ).im : ℝ) : ℂ) := by
      rw [hvu, Complex.star_def]
      apply Complex.ext <;>
        simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.ofReal_im] <;> ring
    linear_combination
      2 * Complex.I * (⟪v, A.toEuclideanLin u⟫_ℂ - ⟪u, A.toEuclideanLin v⟫_ℂ) * hc2 + hdiff
  have hre_le : 2 * |(⟪u, A.toEuclideanLin v⟫_ℂ).re| ≤
      ‖⟪wp, A.toEuclideanLin wp⟫_ℂ‖ + ‖⟪wm, A.toEuclideanLin wm⟫_ℂ‖ := by
    have h := congr_arg (fun z : ℂ ↦ ‖z‖) hre
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos] at h
    rw [← h]
    exact norm_sub_le _ _
  have him_le : 2 * |(⟪u, A.toEuclideanLin v⟫_ℂ).im| ≤
      ‖⟪wmi, A.toEuclideanLin wmi⟫_ℂ‖ + ‖⟪wpi, A.toEuclideanLin wpi⟫_ℂ‖ := by
    have h := congr_arg (fun z : ℂ ↦ ‖z‖) him
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos] at h
    rw [← h]
    exact norm_sub_le _ _
  have hnorm_sq : ‖⟪u, A.toEuclideanLin v⟫_ℂ‖ ^ 2 =
      (⟪u, A.toEuclideanLin v⟫_ℂ).re ^ 2 + (⟪u, A.toEuclideanLin v⟫_ℂ).im ^ 2 := by
    simpa [Complex.normSq_apply, sq] using Complex.sq_norm ⟪u, A.toEuclideanLin v⟫_ℂ
  have h1 : 4 * (⟪u, A.toEuclideanLin v⟫_ℂ).re ^ 2 ≤
      2 * (‖⟪wp, A.toEuclideanLin wp⟫_ℂ‖ ^ 2 + ‖⟪wm, A.toEuclideanLin wm⟫_ℂ‖ ^ 2) := by
    have hsq := pow_le_pow_left₀ (by positivity) hre_le 2
    rw [mul_pow, sq_abs] at hsq
    nlinarith [sq_nonneg (‖⟪wp, A.toEuclideanLin wp⟫_ℂ‖ - ‖⟪wm, A.toEuclideanLin wm⟫_ℂ‖)]
  have h2 : 4 * (⟪u, A.toEuclideanLin v⟫_ℂ).im ^ 2 ≤
      2 * (‖⟪wmi, A.toEuclideanLin wmi⟫_ℂ‖ ^ 2 + ‖⟪wpi, A.toEuclideanLin wpi⟫_ℂ‖ ^ 2) := by
    have hsq := pow_le_pow_left₀ (by positivity) him_le 2
    rw [mul_pow, sq_abs] at hsq
    nlinarith [sq_nonneg (‖⟪wmi, A.toEuclideanLin wmi⟫_ℂ‖ - ‖⟪wpi, A.toEuclideanLin wpi⟫_ℂ‖)]
  linarith

/-- **Lemma (`lem:muU`, `main.tex:562-567`)**:
For a Haar-random unitary `U ∈ U(d)` (`d ≥ 2`), an orthonormal family `l : Fin χ → ℂ^d`
(`χ ≥ 1`), a Hermitian operator basis `{P_a}` with `‖P_a‖ ≤ 1`, and `0 < η ≤ 1`, the rotated
coherence parameter `μ_U = d max_{a ≠ idIdx} ∑_{i,j} |⟨l_i | U† P_a U | l_j⟩|²` satisfies
`Pr { μ_U ≥ 120 π² χ² log(d / η) } ≤ ((χ² + χ) / 2) η`. -/
theorem haar_unitary_muU_tail {d : ℕ} (hd : 2 ≤ d)
    {χ : ℕ} (hχ : 1 ≤ χ)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : κ → Matrix (Fin d) (Fin d) ℂ} {idIdx : κ}
    (hP : IsHermitianOperatorBasis P idIdx)
    (hNorm : ∀ a, ‖P a‖ ≤ 1)
    {l : Fin χ → EuclideanSpace ℂ (Fin d)} (hl : Orthonormal ℂ l)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (haarUnitaryMeasure d).real
        {U | 120 * Real.pi ^ 2 * (χ : ℝ) ^ 2 * Real.log ((d : ℝ) / η) ≤
          muZero P idIdx (fun i ↦ (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i))} ≤
      ((χ : ℝ) ^ 2 + (χ : ℝ)) / 2 * η := by
  set μU := haarUnitaryMeasure d
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog_pos : 0 < Real.log ((d : ℝ) / η) := Real.log_pos (by rw [one_lt_div hη0]; linarith)
  have hlog4 : Real.log ((d : ℝ) / (η / 4)) ≤ 3 * Real.log ((d : ℝ) / η) := by
    have h4eq : (d : ℝ) / (η / 4) = 4 * ((d : ℝ) / η) := by ring
    rw [h4eq, Real.log_mul (by norm_num) (div_pos hd_pos hη0).ne']
    have h4le : (4 : ℝ) ≤ ((d : ℝ) / η) ^ 2 := by
      have : (2 : ℝ) ≤ (d : ℝ) / η := by rw [le_div_iff₀ hη0]; linarith
      nlinarith
    have hlog4' : Real.log 4 ≤ 2 * Real.log ((d : ℝ) / η) := by
      have := Real.log_le_log (by norm_num) h4le
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    linarith
  -- Helper: single unit vector tail transported from `uniformSphereMeasure` to
  -- `haarUnitaryMeasure`.
  have hvec_tail (w : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) {η' : ℝ}
      (hη'0 : 0 < η') (hη'1 : η' ≤ 1) :
      μU.real {U | ∃ a ≠ idIdx,
          18 * Real.pi ^ 2 * Real.log ((d : ℝ) / η') / (d : ℝ) ≤
            ‖⟪(U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin w,
              (P a).toEuclideanLin ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin w)⟫_ℂ‖ ^ 2} ≤
        η' := by
    let Eset : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :=
      {v | ∃ a ≠ idIdx, 18 * Real.pi ^ 2 * Real.log ((d : ℝ) / η') / (d : ℝ) ≤
        ‖⟪(v : EuclideanSpace ℂ (Fin d)), (P a).toEuclideanLin v⟫_ℂ‖ ^ 2}
    have hE_closed : IsClosed Eset := by
      have heq : Eset = ⋃ a ∈ Finset.univ.erase idIdx,
          {v : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 |
            18 * Real.pi ^ 2 * Real.log ((d : ℝ) / η') / (d : ℝ) ≤
              ‖⟪(v : EuclideanSpace ℂ (Fin d)), (P a).toEuclideanLin v⟫_ℂ‖ ^ 2} := by
        ext v; simp [Eset]
      rw [heq]
      refine Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun a _ ↦ ?_
      have hcont : Continuous fun v : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
          ‖⟪(v : EuclideanSpace ℂ (Fin d)), (P a).toEuclideanLin v⟫_ℂ‖ ^ 2 := by
        have hlin : Continuous (Matrix.toEuclideanLin (P a)) :=
          LinearMap.continuous_of_finiteDimensional _
        fun_prop
      exact isClosed_le continuous_const hcont
    have hact_meas : Measurable (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦ unitarySphereAct U w) :=
      (continuous_unitarySphereAct.comp (continuous_id.prodMk continuous_const)).measurable
    have hpre : {U : Matrix.unitaryGroup (Fin d) ℂ | ∃ a ≠ idIdx,
        18 * Real.pi ^ 2 * Real.log ((d : ℝ) / η') / (d : ℝ) ≤
          ‖⟪(U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin w,
            (P a).toEuclideanLin ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin w)⟫_ℂ‖ ^ 2} =
        (fun U ↦ unitarySphereAct U w) ⁻¹' Eset := rfl
    have hmap_real : μU.real ((fun U ↦ unitarySphereAct U w) ⁻¹' Eset) =
        (μU.map (fun U ↦ unitarySphereAct U w)).real Eset := by
      simp [Measure.real, Measure.map_apply hact_meas hE_closed.measurableSet]
    rw [hpre, hmap_real, map_haarUnitaryMeasure_apply_eq_uniformSphere w]
    exact haar_state_max_pauli_tail hd hP hNorm hη'0 hη'1
  -- Set threshold `T := 120 * π² * log(d / η) / d`.
  set T : ℝ := 120 * Real.pi ^ 2 * Real.log ((d : ℝ) / η) / (d : ℝ)
  have hT_pos : 0 < T := by positivity
  -- Define bad event for each diagonal `i` and each off-diagonal pair `i < j`.
  let badDiag (i : Fin χ) : Set (Matrix.unitaryGroup (Fin d) ℂ) :=
    {U | ∃ a ≠ idIdx,
      T ≤ ‖⟪(U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i),
        (P a).toEuclideanLin ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i))⟫_ℂ‖ ^ 2}
  let badOff (p : Fin χ × Fin χ) : Set (Matrix.unitaryGroup (Fin d) ℂ) :=
    {U | ∃ a ≠ idIdx,
      T ≤ ‖⟪(U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l p.1),
        (P a).toEuclideanLin ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l p.2))⟫_ℂ‖ ^ 2}
  -- Each diagonal bad event has probability ≤ η.
  have hdiag_le (i : Fin χ) : μU.real (badDiag i) ≤ η := by
    let wi : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 :=
      ⟨l i, mem_sphere_zero_iff_norm.mpr (hl.1 i)⟩
    have hsub : badDiag i ⊆ {U | ∃ a ≠ idIdx,
        18 * Real.pi ^ 2 * Real.log ((d : ℝ) / η) / (d : ℝ) ≤
          ‖⟪(U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin wi,
            (P a).toEuclideanLin ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin wi)⟫_ℂ‖ ^ 2} := by
      rintro U ⟨a, ha, hge⟩
      refine ⟨a, ha, le_trans ?_ hge⟩
      dsimp [T]
      have : 18 * Real.pi ^ 2 * Real.log ((d : ℝ) / η) ≤
          120 * Real.pi ^ 2 * Real.log ((d : ℝ) / η) := by nlinarith [sq_nonneg Real.pi]
      exact div_le_div_of_nonneg_right this hd_pos.le
    exact (measureReal_mono hsub).trans (hvec_tail wi hη0 hη1)
  -- Each off-diagonal pair `p.1 < p.2` has probability ≤ η via the 4-vector polarization trick!
  have hoff_le (p : Fin χ × Fin χ) (hp : p.1 < p.2) : μU.real (badOff p) ≤ η := by
    have hne : p.1 ≠ p.2 := ne_of_lt hp
    have horth : ⟪l p.1, l p.2⟫_ℂ = 0 := hl.2 hne
    let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    have hnorm_comb (ζ : ℂ) (hζ : ‖ζ‖ = 1) : ‖c • (l p.1 + ζ • l p.2)‖ = 1 := by
      have hsq : ‖c • (l p.1 + ζ • l p.2)‖ ^ 2 = 1 := by
        rw [norm_smul, mul_pow]
        have hc : ‖c‖ ^ 2 = (2 : ℝ)⁻¹ := by
          simp [c, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hadd : ‖l p.1 + ζ • l p.2‖ ^ 2 = 2 := by
          have horth' : ⟪l p.1, ζ • l p.2⟫_ℂ = 0 := by rw [inner_smul_right, horth, mul_zero]
          simp only [sq]
          rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth',
            hl.1 p.1, norm_smul, hζ, hl.1 p.2]
          norm_num
        rw [hc, hadd]; norm_num
      nlinarith [norm_nonneg (c • (l p.1 + ζ • l p.2))]
    let wp : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 :=
      ⟨c • (l p.1 + (1 : ℂ) • l p.2), mem_sphere_zero_iff_norm.mpr (hnorm_comb 1 (by simp))⟩
    let wm : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 :=
      ⟨c • (l p.1 + (-1 : ℂ) • l p.2), mem_sphere_zero_iff_norm.mpr (hnorm_comb (-1) (by simp))⟩
    let wpi : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 :=
      ⟨c • (l p.1 + Complex.I • l p.2),
        mem_sphere_zero_iff_norm.mpr (hnorm_comb Complex.I (by simp))⟩
    let wmi : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 :=
      ⟨c • (l p.1 + (-Complex.I) • l p.2),
        mem_sphere_zero_iff_norm.mpr (hnorm_comb (-Complex.I) (by simp))⟩
    let ev (w : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :=
      {U : Matrix.unitaryGroup (Fin d) ℂ | ∃ a ≠ idIdx,
        18 * Real.pi ^ 2 * Real.log ((d : ℝ) / (η / 4)) / (d : ℝ) ≤
          ‖⟪(U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin w,
            (P a).toEuclideanLin ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin w)⟫_ℂ‖ ^ 2}
    have hsub : badOff p ⊆ ev wp ∪ ev wm ∪ ev wpi ∪ ev wmi := by
      intro U hU
      by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      rcases hnot with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      obtain ⟨a, ha, hgt⟩ := hU
      have hbd (w : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) (hnw : U ∉ ev w) :
          ‖⟪(U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin w,
            (P a).toEuclideanLin ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin w)⟫_ℂ‖ ^ 2 <
            18 * Real.pi ^ 2 * Real.log ((d : ℝ) / (η / 4)) / (d : ℝ) := by
        change ¬ ∃ b ≠ idIdx,
          18 * Real.pi ^ 2 * Real.log ((d : ℝ) / (η / 4)) / (d : ℝ) ≤
            ‖⟪(U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin w,
              (P b).toEuclideanLin ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin w)⟫_ℂ‖ ^ 2 at hnw
        push Not at hnw
        exact hnw a ha
      have hpol := sq_norm_inner_le_polarization (hP.isHermitian a)
        ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l p.1))
        ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l p.2))
      dsimp only at hpol
      -- Identify the 4 polarization vectors with `U wp, U wm, U wpi, U wmi`.
      have heq_p : c • ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l p.1) +
          (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l p.2)) =
          (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin wp := by
        simp [wp, map_smul, map_add]
      have heq_m : c • ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l p.1) -
          (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l p.2)) =
          (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin wm := by
        simp [wm, map_smul, map_add, sub_eq_add_neg]
      have heq_pi : c • ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l p.1) +
          Complex.I • (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l p.2)) =
          (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin wpi := by
        simp [wpi, map_smul, map_add]
      have heq_mi : c • ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l p.1) -
          Complex.I • (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l p.2)) =
          (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin wmi := by
        simp [wmi, map_smul, map_add, sub_eq_add_neg]
      rw [heq_p, heq_m, heq_pi, heq_mi] at hpol
      have hb1 := hbd wp h1
      have hb2 := hbd wm h2
      have hb3 := hbd wpi h3
      have hb4 := hbd wmi h4
      have h2bound : 2 * (18 * Real.pi ^ 2 * Real.log ((d : ℝ) / (η / 4)) / (d : ℝ)) < T := by
        dsimp [T]
        have h1' : 36 * Real.pi ^ 2 * Real.log ((d : ℝ) / (η / 4)) <
            120 * Real.pi ^ 2 * Real.log ((d : ℝ) / η) := by
          have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
          nlinarith [mul_pos hpi2 hlog_pos]
        calc
          2 * (18 * Real.pi ^ 2 * Real.log ((d : ℝ) / (η / 4)) / (d : ℝ))
            = 36 * Real.pi ^ 2 * Real.log ((d : ℝ) / (η / 4)) / (d : ℝ) := by ring
          _ < 120 * Real.pi ^ 2 * Real.log ((d : ℝ) / η) / (d : ℝ) :=
              div_lt_div_of_pos_right h1' hd_pos
      linarith
    have hη4_pos : 0 < η / 4 := by linarith
    have hη4_le : η / 4 ≤ 1 := by linarith
    calc
      μU.real (badOff p) ≤ μU.real (ev wp ∪ ev wm ∪ ev wpi ∪ ev wmi) := measureReal_mono hsub
      _ ≤ μU.real (ev wp) + μU.real (ev wm) + μU.real (ev wpi) + μU.real (ev wmi) := by
          have h1 := measureReal_union_le (μ := μU) (ev wp ∪ ev wm ∪ ev wpi) (ev wmi)
          have h2 := measureReal_union_le (μ := μU) (ev wp ∪ ev wm) (ev wpi)
          have h3 := measureReal_union_le (μ := μU) (ev wp) (ev wm)
          linarith
      _ ≤ η / 4 + η / 4 + η / 4 + η / 4 :=
          add_le_add (add_le_add (add_le_add (hvec_tail wp hη4_pos hη4_le)
            (hvec_tail wm hη4_pos hη4_le)) (hvec_tail wpi hη4_pos hη4_le))
            (hvec_tail wmi hη4_pos hη4_le)
      _ = η := by ring
  -- Combine diagonal and strict upper-triangle events.
  let offPairs : Finset (Fin χ × Fin χ) := Finset.univ.filter fun p : Fin χ × Fin χ ↦ p.1 < p.2
  have hoff_card : (offPairs.card : ℝ) = ((χ : ℝ) ^ 2 - (χ : ℝ)) / 2 := by
    have h2 : 2 * offPairs.card + χ = χ * χ := by
      have hpart : (Finset.univ : Finset (Fin χ × Fin χ)).card =
          (Finset.univ.filter fun p : Fin χ × Fin χ ↦ p.1 < p.2).card +
          (Finset.univ.filter fun p : Fin χ × Fin χ ↦ p.1 = p.2).card +
          (Finset.univ.filter fun p : Fin χ × Fin χ ↦ p.2 < p.1).card := by
        have h1 : (Finset.univ : Finset (Fin χ × Fin χ)) =
            (Finset.univ.filter fun p : Fin χ × Fin χ ↦ p.1 < p.2) ∪
            (Finset.univ.filter fun p : Fin χ × Fin χ ↦ p.1 = p.2) ∪
            (Finset.univ.filter fun p : Fin χ × Fin χ ↦ p.2 < p.1) := by
          ext ⟨i, j⟩
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
          rcases lt_trichotomy i j with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        have hd1 : Disjoint (Finset.univ.filter fun p : Fin χ × Fin χ ↦ p.1 < p.2)
            (Finset.univ.filter fun p : Fin χ × Fin χ ↦ p.1 = p.2) := by
          rw [Finset.disjoint_filter]; intro p _ h1 h2; exact ne_of_lt h1 h2
        have hd2 : Disjoint ((Finset.univ.filter fun p : Fin χ × Fin χ ↦ p.1 < p.2) ∪
            (Finset.univ.filter fun p : Fin χ × Fin χ ↦ p.1 = p.2))
            (Finset.univ.filter fun p : Fin χ × Fin χ ↦ p.2 < p.1) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          rcases hp1 with h | h
          · exact lt_asymm h hp2
          · rw [h] at hp2; exact lt_irrefl _ hp2
        conv_lhs => rw [h1]
        rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
      have hsym : (Finset.univ.filter fun p : Fin χ × Fin χ ↦ p.2 < p.1).card = offPairs.card := by
        refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
          (fun p hp ↦ by simpa [offPairs] using hp)
          (fun a _ b _ hab ↦ by rcases Prod.mk.inj hab with ⟨h1, h2⟩; exact Prod.ext h2 h1)
          (fun p hp ↦ ⟨(p.2, p.1), by simpa [offPairs] using hp, rfl⟩)
      have hdiag : (Finset.univ.filter fun p : Fin χ × Fin χ ↦ p.1 = p.2).card = χ := by
        have heq : (Finset.univ.filter fun p : Fin χ × Fin χ ↦ p.1 = p.2) =
            Finset.image (fun i : Fin χ ↦ (i, i)) Finset.univ := by
          ext ⟨i, j⟩; simp [eq_comm]
        rw [heq, Finset.card_image_of_injective _ (fun a b hab ↦ (Prod.mk.inj hab).1),
          Finset.card_univ, Fintype.card_fin]
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hpart
      rw [hsym, hdiag] at hpart
      dsimp [offPairs] at hpart ⊢
      omega
    have h2R : 2 * (offPairs.card : ℝ) + (χ : ℝ) = (χ : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast h2
    linarith
  have hcover : {U : Matrix.unitaryGroup (Fin d) ℂ |
      120 * Real.pi ^ 2 * (χ : ℝ) ^ 2 * Real.log ((d : ℝ) / η) ≤
      muZero P idIdx (fun i ↦ (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i))} ⊆
      (⋃ i : Fin χ, badDiag i) ∪ (⋃ p ∈ offPairs, badOff p) := by
    intro U hU
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    rcases hnot with ⟨hdiag_ok, hoff_ok⟩
    have hentry_lt (a : κ) (ha : a ≠ idIdx) (i j : Fin χ) :
        ‖⟪(U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i),
          (P a).toEuclideanLin
            ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l j))⟫_ℂ‖ ^ 2 < T := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hmem : (i, j) ∈ offPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
        have hok := hoff_ok (i, j) hmem
        change ¬ ∃ b ≠ idIdx, T ≤
          ‖⟪(U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i),
            (P b).toEuclideanLin
              ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l j))⟫_ℂ‖ ^ 2 at hok
        push Not at hok
        exact hok a ha
      · have hok := hdiag_ok i
        change ¬ ∃ b ≠ idIdx, T ≤
          ‖⟪(U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i),
            (P b).toEuclideanLin
              ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i))⟫_ℂ‖ ^ 2 at hok
        push Not at hok
        exact hok a ha
      · have hmem : (j, i) ∈ offPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩
        have hok := hoff_ok (j, i) hmem
        change ¬ ∃ b ≠ idIdx, T ≤
          ‖⟪(U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l j),
            (P b).toEuclideanLin
              ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i))⟫_ℂ‖ ^ 2 at hok
        push Not at hok
        have hconj : ‖⟪(U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i),
            (P a).toEuclideanLin ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l j))⟫_ℂ‖ =
            ‖⟪(U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l j),
              (P a).toEuclideanLin ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i))⟫_ℂ‖ := by
          rw [← isHermitian_inner_toEuclideanLin (hP.isHermitian a), ← inner_conj_symm,
            Complex.norm_conj]
        rw [hconj]
        exact hok a ha
    have hmu_lt :
        muZero P idIdx (fun i ↦ (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i)) <
          120 * Real.pi ^ 2 * (χ : ℝ) ^ 2 * Real.log ((d : ℝ) / η) := by
      refine muZero_lt P idIdx _ (by positivity) fun a ha' ↦ ?_
      have hne_fin : (Finset.univ : Finset (Fin χ)).Nonempty :=
        ⟨⟨0, hχ⟩, Finset.mem_univ _⟩
      have hsum_lt :
          ∑ i : Fin χ, ∑ j : Fin χ,
              ‖⟪(U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i),
                (P a).toEuclideanLin ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l j))⟫_ℂ‖ ^ 2 <
            (χ : ℝ) ^ 2 * T := by
        calc
          ∑ i : Fin χ, ∑ j : Fin χ,
              ‖⟪(U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i),
                (P a).toEuclideanLin ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l j))⟫_ℂ‖ ^ 2
            < ∑ _i : Fin χ, ∑ _j : Fin χ, T :=
              Finset.sum_lt_sum_of_nonempty hne_fin fun i _ ↦
                Finset.sum_lt_sum_of_nonempty hne_fin fun j _ ↦ hentry_lt a ha' i j
          _ = (χ : ℝ) ^ 2 * T := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      have hmul := mul_lt_mul_of_pos_left hsum_lt
        (show (0 : ℝ) < (Fintype.card (Fin d) : ℝ) by rw [Fintype.card_fin]; exact hd_pos)
      refine hmul.trans_eq ?_
      simp only [Fintype.card_fin, T]
      field_simp [hd_pos.ne']
    exact not_lt_of_ge hU hmu_lt
  calc
    μU.real {U | 120 * Real.pi ^ 2 * (χ : ℝ) ^ 2 * Real.log ((d : ℝ) / η) ≤
        muZero P idIdx (fun i ↦ (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i))}
      ≤ μU.real ((⋃ i : Fin χ, badDiag i) ∪ (⋃ p ∈ offPairs, badOff p)) :=
        measureReal_mono hcover
    _ ≤ μU.real (⋃ i : Fin χ, badDiag i) + μU.real (⋃ p ∈ offPairs, badOff p) :=
        measureReal_union_le _ _
    _ ≤ (∑ i : Fin χ, μU.real (badDiag i)) + (∑ p ∈ offPairs, μU.real (badOff p)) :=
        add_le_add (measureReal_iUnion_fintype_le _) (measureReal_biUnion_finset_le _ _)
    _ ≤ (∑ _i : Fin χ, η) + (∑ _p ∈ offPairs, η) :=
        add_le_add (Finset.sum_le_sum fun i _ ↦ hdiag_le i)
          (Finset.sum_le_sum fun p hp ↦ hoff_le p (Finset.mem_filter.mp hp).2)
    _ = ((χ : ℝ) + (offPairs.card : ℝ)) * η := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ = ((χ : ℝ) ^ 2 + (χ : ℝ)) / 2 * η := by rw [hoff_card]; ring


end Papers.arxiv_2601_11040
