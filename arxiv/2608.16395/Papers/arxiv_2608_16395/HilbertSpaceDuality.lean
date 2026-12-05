module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Dannemüller, Tim Netzer, "Operator
   Systems in Duality", arXiv:2608.16395, https://arxiv.org/abs/2608.16395. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16395.SeparableEmbeddingDuality
public import Papers.arxiv_2608_16395.NonSeparableNoDual
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.UnitInterval
public import TauCeti.MeasureTheory.Function.Lp.LinftyAlgebra

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Non-Uniqueness of Dual Operator Systems

Formalization of Section 3.6 from Markus Dannemüller and Tim Netzer,
*Operator Systems in Duality* (`arXiv:2608.16395`), building on
`Papers.arxiv_2608_16395.SeparableEmbeddingDuality` and
`Papers.arxiv_2608_16395.NonSeparableNoDual`:
- **Section 3.6** (lines 824–836): non-uniqueness of the dual — `C([0, 1], ℂ)` is in operator
  system duality both with itself (`operatorSystemDuality_continuousUnitInterval_self`) and with
  `L^∞([0, 1], λ)` (`operatorSystemDuality_continuousUnitInterval_linftyUnitInterval`) under
  `⟨f, g⟩ = ∫ x in [0,1], f(x) g(x) dλ(x)`, and the two dual systems are not unital completely
  order isomorphic
  (`not_exists_completeOrderIso_continuousUnitInterval_linftyUnitInterval`).

## Source correspondence

- `duality.tex`, Section 3.6 (lines 824–836).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder ENNReal InnerProductSpace Matrix Topology
open Filter Function MeasureTheory Set TensorProduct

namespace Papers.arxiv_2608_16395

section NonUniquenessOfDual

private instance instIsOpenPosMeasureUnitInterval :
    (volume : Measure unitInterval).IsOpenPosMeasure where
  open_pos U hU hUne := by
    obtain ⟨x₀, hx₀⟩ := hUne; rw [isOpen_induced_iff] at hU; obtain ⟨V, hV_open, rfl⟩ := hU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open (x₀ : ℝ) hx₀
    rw [unitInterval.volume_apply]
    have hsub : Set.Ioo (max 0 ((x₀ : ℝ) - ε)) (min 1 ((x₀ : ℝ) + ε)) ⊆
        Subtype.val '' ((Subtype.val : unitInterval → ℝ) ⁻¹' V) := fun y hy ↦ by
      refine ⟨⟨y, ⟨le_trans (le_max_left _ _) hy.1.le, le_trans hy.2.le (min_le_left _ _)⟩⟩,
        hball ?_, rfl⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [lt_of_le_of_lt (le_max_right _ _) hy.1],
        by linarith [lt_of_lt_of_le hy.2 (min_le_right _ _)]⟩
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono hsub))
    rw [Real.volume_Ioo]
    have hlt : max 0 ((x₀ : ℝ) - ε) < min 1 ((x₀ : ℝ) + ε) := by
      have hx0 : 0 ≤ (x₀ : ℝ) := x₀.2.1; have hx1 : (x₀ : ℝ) ≤ 1 := x₀.2.2
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)

private lemma continuous_integrable_unitInterval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] {f : unitInterval → E} (hf : Continuous f) :
    Integrable f (volume : Measure unitInterval) :=
  memLp_one_iff_integrable.mp (ContinuousMap.memLp (p := 1) volume ℝ ⟨f, hf⟩)

/-- The operator system `C([0, 1], ℂ)` (Section 3.6, lines 826–831). -/
def unitIntervalOpSys : OperatorSystem (selfAdjoint C(unitInterval, ℂ)) :=
  cstarOpSys C(unitInterval, ℂ)

/-- The order unit `1 ∈ L^∞([0, 1], μ)_sa` represented by the constant function `1`. -/
def lpUnit (μ : Measure unitInterval) [IsFiniteMeasure μ] :
    selfAdjoint (Lp ℂ ⊤ μ) :=
  ⟨ContinuousMap.toLp ⊤ μ ℂ (1 : C(unitInterval, ℂ)), by
    rw [selfAdjoint.mem_iff]; apply Lp.ext
    filter_upwards [Lp.coeFn_star (ContinuousMap.toLp ⊤ μ ℂ (1 : C(unitInterval, ℂ))),
      ContinuousMap.coeFn_toLp (p := ⊤) (μ := μ) (𝕜 := ℂ) (1 : C(unitInterval, ℂ))] with x hx1 hx2
    rw [hx1, Pi.star_apply, hx2]
    simp⟩

private def lpSaRe (g : Lp ℂ ⊤ (volume : Measure unitInterval)) :
    selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval)) :=
  ⟨(1 / 2 : ℝ) • (g + star g), by
    rw [selfAdjoint.mem_iff, star_smul, star_add, star_star, add_comm, star_trivial]⟩

private def lpSaIm (g : Lp ℂ ⊤ (volume : Measure unitInterval)) :
    selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval)) :=
  ⟨(1 / 2 : ℝ) • (-Complex.I • g + Complex.I • star g), by
    rw [selfAdjoint.mem_iff, star_smul, star_add, star_smul, star_smul, star_neg,
      star_star, Complex.star_def, Complex.conj_I, neg_neg, add_comm, star_trivial]⟩

/-- Canonical `ℝ`-linear map `Her_m(L^∞([0, 1])_sa) →ₗ[ℝ] Mat_m(L^∞([0, 1]))`. -/
def toLinftyMat (m : ℕ) :
    HerSpace m (selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval))) →ₗ[ℝ]
      Matrix (Fin m) (Fin m) (Lp ℂ ⊤ (volume : Measure unitInterval)) :=
  TensorProduct.lift
    { toFun := fun M ↦
        { toFun := fun g ↦ Matrix.of fun i j ↦ ((M : Matrix (Fin m) (Fin m) ℂ) i j) • g.1
          map_add' := fun _ _ ↦ Matrix.ext fun i j ↦ by simp [smul_add]
          map_smul' := fun r g ↦ Matrix.ext fun i j ↦ by
            simp only [Matrix.of_apply, selfAdjoint.val_smul, RingHom.id_apply, Matrix.smul_apply]
            rw [← IsScalarTower.algebraMap_smul ℂ r, ← IsScalarTower.algebraMap_smul ℂ r,
              smul_smul, smul_smul, mul_comm] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Matrix.ext fun i j ↦ by simp [add_smul]
      map_smul' := fun r M ↦ LinearMap.ext fun g ↦ Matrix.ext fun i j ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          Matrix.of_apply, Matrix.smul_apply, selfAdjoint.val_smul]
        rw [← IsScalarTower.algebraMap_smul ℂ r, ← IsScalarTower.algebraMap_smul ℂ r,
          smul_eq_mul, smul_smul] }

private lemma toLinftyMat_injective (m : ℕ) : Function.Injective (toLinftyMat m) := by
  let invF : Matrix (Fin m) (Fin m) (Lp ℂ ⊤ (volume : Measure unitInterval)) →
      HerSpace m (selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval))) := fun X ↦
    ∑ i : Fin m, ∑ j : Fin m, (1 / 2 : ℝ) •
      (symMatPlus m i j ⊗ₜ[ℝ] lpSaRe (X i j) + symMatMinus m i j ⊗ₜ[ℝ] lpSaIm (X i j))
  have h1 : ∀ z : HerSpace m (selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval))),
      invF (toLinftyMat m z) = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul M g =>
      have hre : ∀ c : ℂ, lpSaRe (c • g.1) = c.re • g :=
        fun c ↦ Subtype.ext <| by
          dsimp [lpSaRe]
          rw [star_smul, g.2.star_eq, ← add_smul, ← IsScalarTower.algebraMap_smul ℂ (1 / 2 : ℝ),
            smul_smul, ← IsScalarTower.algebraMap_smul ℂ c.re]
          congr 1
          apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]; ring
      have him : ∀ c : ℂ, lpSaIm (c • g.1) = c.im • g :=
        fun c ↦ Subtype.ext <| by
          dsimp [lpSaIm]
          rw [star_smul, g.2.star_eq, smul_smul, smul_smul, ← add_smul,
            ← IsScalarTower.algebraMap_smul ℂ (1 / 2 : ℝ), smul_smul,
            ← IsScalarTower.algebraMap_smul ℂ c.im]
          congr 1
          apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]; ring
      have hsum_eq : invF (toLinftyMat m (M ⊗ₜ[ℝ] g)) =
          (∑ i : Fin m, ∑ j : Fin m, (1 / 2 : ℝ) •
            (((M : Matrix (Fin m) (Fin m) ℂ) i j).re • symMatPlus m i j +
             ((M : Matrix (Fin m) (Fin m) ℂ) i j).im • symMatMinus m i j)) ⊗ₜ[ℝ] g := by
        dsimp only [invF]
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hij : toLinftyMat m (M ⊗ₜ[ℝ] g) i j =
            ((M : Matrix (Fin m) (Fin m) ℂ) i j) • g.1 := rfl
        rw [hij, hre, him, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul', TensorProduct.smul_tmul', ← TensorProduct.add_tmul,
          TensorProduct.smul_tmul']
      rw [hsum_eq]
      congr 1; apply Subtype.ext; ext r s
      have hcoe_sum : ∀ (F : Fin m → HerMat m),
          ((∑ k : Fin m, F k : HerMat m) : Matrix (Fin m) (Fin m) ℂ) =
            ∑ k : Fin m, (F k : Matrix (Fin m) (Fin m) ℂ) :=
        fun F ↦ map_sum (AddSubgroup.subtype _) F Finset.univ
      have hinner : ∀ i : Fin m,
          ((∑ j : Fin m, (1 / 2 : ℝ) •
            (((M : Matrix (Fin m) (Fin m) ℂ) i j).re • symMatPlus m i j +
             ((M : Matrix (Fin m) (Fin m) ℂ) i j).im • symMatMinus m i j) : HerMat m) :
            Matrix (Fin m) (Fin m) ℂ) r s =
          (∑ j : Fin m,
            (if r = i ∧ s = j then (1 / 2 : ℝ) • ((M : Matrix (Fin m) (Fin m) ℂ) i j) else 0)) +
          (∑ j : Fin m,
            (if r = j ∧ s = i then
              (1 / 2 : ℝ) • star ((M : Matrix (Fin m) (Fin m) ℂ) i j) else 0)) := fun i ↦ by
        rw [hcoe_sum, Matrix.sum_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [selfAdjoint.val_smul, AddSubgroup.coe_add, Matrix.smul_apply, Matrix.add_apply,
          symMatPlus_coe, symMatMinus_coe, Matrix.of_apply]
        split_ifs <;> apply Complex.ext <;> simp
      rw [hcoe_sum, Matrix.sum_apply]
      conv_lhs => arg 2; ext i; rw [hinner i]
      rw [Finset.sum_add_distrib,
          Finset.sum_eq_single r
            (fun i _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi.symm])
            (fun h ↦ absurd (Finset.mem_univ r) h),
          Finset.sum_eq_single s (fun _ _ hj ↦ by simp [hj.symm])
            (fun h ↦ absurd (Finset.mem_univ s) h),
          Finset.sum_eq_single s
            (fun i _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi.symm])
            (fun h ↦ absurd (Finset.mem_univ s) h),
          Finset.sum_eq_single r (fun _ _ hj ↦ by simp [hj.symm])
            (fun h ↦ absurd (Finset.mem_univ r) h)]
      simp only [and_self, ↓reduceIte]
      rw [show star ((M : Matrix (Fin m) (Fin m) ℂ) s r) =
          (M : Matrix (Fin m) (Fin m) ℂ) r s by
          simpa [Matrix.star_apply] using congrFun (congrFun M.2.star_eq r) s, ← add_smul]
      norm_num
    | add x y hx hy =>
      have hre_add : ∀ a b : Lp ℂ ⊤ (volume : Measure unitInterval),
          lpSaRe (a + b) = lpSaRe a + lpSaRe b := fun a b ↦ Subtype.ext <| by
        dsimp [lpSaRe]; simp only [star_add, smul_add]; abel
      have him_add : ∀ a b : Lp ℂ ⊤ (volume : Measure unitInterval),
          lpSaIm (a + b) = lpSaIm a + lpSaIm b := fun a b ↦ Subtype.ext <| by
        dsimp [lpSaIm]; simp only [star_add, smul_add]; abel
      calc invF (toLinftyMat m (x + y)) = invF (toLinftyMat m x) + invF (toLinftyMat m y) := by
            simp only [invF, map_add, Matrix.add_apply, hre_add, him_add, TensorProduct.tmul_add,
              smul_add, Finset.sum_add_distrib]
            abel
        _ = x + y := congrArg₂ (· + ·) hx hy
  rw [injective_iff_map_eq_zero]; intro z hz
  have hre0 : lpSaRe 0 = 0 := Subtype.ext (by simp [lpSaRe])
  have him0 : lpSaIm 0 = 0 := Subtype.ext (by simp [lpSaIm])
  rw [← h1 z, hz]
  simp [invF, hre0, him0]

/-- Pointwise matrix evaluation of `z ∈ Her_m(L^∞([0, 1])_sa)` at `x ∈ [0, 1]`. -/
def evalLinftyMat (m : ℕ)
    (z : HerSpace m (selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval)))) (x : unitInterval) :
    CStarMatrix (Fin m) (Fin m) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j ↦ (toLinftyMat m z i j) x)

private lemma toLinftyMat_tmul_ae (m : ℕ) (M : HerMat m)
    (g : selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval))) (i j : Fin m) :
    ∀ᵐ x ∂(volume : Measure unitInterval),
      (toLinftyMat m (M ⊗ₜ[ℝ] g) i j) x = ((M : Matrix (Fin m) (Fin m) ℂ) i j) * g.1 x := by
  have h1 : toLinftyMat m (M ⊗ₜ[ℝ] g) i j = ((M : Matrix (Fin m) (Fin m) ℂ) i j) • g.1 := by
    simp [toLinftyMat]
  rw [h1]; filter_upwards [Lp.coeFn_smul ((M : Matrix (Fin m) (Fin m) ℂ) i j) g.1] with x hx
  simp [hx]

private lemma evalLinftyMat_zero (m : ℕ) :
    ∀ᵐ x ∂(volume : Measure unitInterval), evalLinftyMat m 0 x = 0 := by
  have hall : ∀ p : Fin m × Fin m, ∀ᵐ x ∂(volume : Measure unitInterval),
      (toLinftyMat m 0 p.1 p.2) x = 0 := fun p ↦ by rw [map_zero]; exact Lp.coeFn_zero ℂ ⊤ volume
  filter_upwards [(ae_ball_iff (Finset.univ : Finset (Fin m × Fin m)).countable_toSet).mpr
    fun p _ ↦ hall p] with x hx
  ext i j; simp only [evalLinftyMat, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
    CStarMatrix.zero_apply]; exact hx ⟨i, j⟩ (Finset.mem_univ _)

private lemma evalLinftyMat_add (m : ℕ)
    (a b : HerSpace m (selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval)))) :
    ∀ᵐ x ∂(volume : Measure unitInterval),
      evalLinftyMat m (a + b) x = evalLinftyMat m a x + evalLinftyMat m b x := by
  have hall : ∀ p : Fin m × Fin m, ∀ᵐ x ∂(volume : Measure unitInterval),
      (toLinftyMat m (a + b) p.1 p.2) x =
        (toLinftyMat m a p.1 p.2) x + (toLinftyMat m b p.1 p.2) x := fun p ↦ by
    rw [map_add, Matrix.add_apply]
    filter_upwards [Lp.coeFn_add (toLinftyMat m a p.1 p.2) (toLinftyMat m b p.1 p.2)] with x hx
    rw [hx, Pi.add_apply]
  filter_upwards [(ae_ball_iff (Finset.univ : Finset (Fin m × Fin m)).countable_toSet).mpr
    fun p _ ↦ hall p] with x hx
  ext i j; simp only [evalLinftyMat, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
    CStarMatrix.add_apply]; exact hx ⟨i, j⟩ (Finset.mem_univ _)

private lemma evalLinftyMat_smul (m : ℕ) (c : ℝ)
    (a : HerSpace m (selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval)))) :
    ∀ᵐ x ∂(volume : Measure unitInterval),
      evalLinftyMat m (c • a) x = c • evalLinftyMat m a x := by
  have hall : ∀ p : Fin m × Fin m, ∀ᵐ x ∂(volume : Measure unitInterval),
      (toLinftyMat m (c • a) p.1 p.2) x = c • (toLinftyMat m a p.1 p.2) x := fun p ↦ by
    rw [map_smul, Matrix.smul_apply]
    filter_upwards [Lp.coeFn_smul c (toLinftyMat m a p.1 p.2)] with x hx; rw [hx, Pi.smul_apply]
  filter_upwards [(ae_ball_iff (Finset.univ : Finset (Fin m × Fin m)).countable_toSet).mpr
    fun p _ ↦ hall p] with x hx
  ext i j; simp only [evalLinftyMat, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
    CStarMatrix.smul_apply]; exact hx ⟨i, j⟩ (Finset.mem_univ _)

private lemma evalLinftyMat_unit (m : ℕ) :
    ∀ᵐ x ∂(volume : Measure unitInterval),
      evalLinftyMat m (herUnit m (lpUnit volume)) x = 1 := by
  have hall : ∀ p : Fin m × Fin m, ∀ᵐ x ∂(volume : Measure unitInterval),
      (toLinftyMat m (herUnit m (lpUnit volume)) p.1 p.2) x = if p.1 = p.2 then 1 else 0 :=
    fun p ↦ by
      filter_upwards [toLinftyMat_tmul_ae m 1 (lpUnit volume) p.1 p.2,
        ContinuousMap.coeFn_toLp (p := ⊤) (μ := (volume : Measure unitInterval)) (𝕜 := ℂ)
          (1 : C(unitInterval, ℂ))] with x hx1 hx2
      rw [herUnit_def, hx1]
      change ((1 : HerMat m) : Matrix (Fin m) (Fin m) ℂ) p.1 p.2 *
        (ContinuousMap.toLp ⊤ (volume : Measure unitInterval) ℂ 1) x = _
      rw [hx2]; simp [Matrix.one_apply]
  filter_upwards [(ae_ball_iff (Finset.univ : Finset (Fin m × Fin m)).countable_toSet).mpr
    fun p _ ↦ hall p] with x hx
  ext i j; simp only [evalLinftyMat, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
    CStarMatrix.one_apply]; exact hx ⟨i, j⟩ (Finset.mem_univ _)

private lemma evalLinftyMat_isSelfAdjoint (m : ℕ)
    (z : HerSpace m (selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval)))) :
    ∀ᵐ x ∂(volume : Measure unitInterval), IsSelfAdjoint (evalLinftyMat m z x) := by
  induction z using TensorProduct.inductionOn with
  | tmul M g =>
    filter_upwards [(ae_ball_iff (Finset.univ : Finset (Fin m × Fin m)).countable_toSet).mpr
        fun p _ ↦ toLinftyMat_tmul_ae m M g p.1 p.2,
      Lp.coeFn_star g.1] with x hx hxs
    rw [IsSelfAdjoint]; ext i j
    have hg : star (g.1 x) = g.1 x := by rw [← Pi.star_apply, ← hxs, g.2.star_eq]
    have hM : star ((M : Matrix (Fin m) (Fin m) ℂ) j i) = (M : Matrix (Fin m) (Fin m) ℂ) i j := by
      simpa [Matrix.star_apply] using congrFun (congrFun M.2.star_eq i) j
    simp only [evalLinftyMat, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    rw [hx ⟨i, j⟩ (Finset.mem_univ _), hx ⟨j, i⟩ (Finset.mem_univ _), star_mul', hg, hM, mul_comm]
  | add z₁ z₂ ih₁ ih₂ =>
    filter_upwards [ih₁, ih₂, evalLinftyMat_add m z₁ z₂] with x hx1 hx2 hadd
    rw [hadd]; exact hx1.add hx2

private lemma evalLinftyMat_conj {m n : ℕ} (y : Matrix (Fin m) (Fin n) ℂ)
    (z : HerSpace m (selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval)))) :
    ∀ᵐ x ∂(volume : Measure unitInterval), ∀ i j : Fin n,
      evalLinftyMat n (conjHerSpace _ y z) x i j =
        ∑ k : Fin m, ∑ l : Fin m, star (y k i) * evalLinftyMat m z x k l * y l j := by
  induction z using TensorProduct.inductionOn with
  | tmul M g =>
    let My : HerMat n := ⟨yᴴ * (M : Matrix (Fin m) (Fin m) ℂ) * y,
      by rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        ← Matrix.star_eq_conjTranspose, M.2.star_eq, ← Matrix.mul_assoc]⟩
    filter_upwards [(ae_ball_iff (Finset.univ : Finset (Fin n × Fin n)).countable_toSet).mpr
        fun p _ ↦ toLinftyMat_tmul_ae n My g p.1 p.2,
      (ae_ball_iff (Finset.univ : Finset (Fin m × Fin m)).countable_toSet).mpr
        fun q _ ↦ toLinftyMat_tmul_ae m M g q.1 q.2] with x hxn hxm i j
    have hconj_eq : conjHerMat y M = My := rfl
    simp only [evalLinftyMat, CStarMatrix.ofMatrix_apply, Matrix.of_apply, conjHerSpace_tmul,
      hconj_eq]
    rw [hxn ⟨i, j⟩ (Finset.mem_univ _)]
    simp only [My, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hxm ⟨k, l⟩ (Finset.mem_univ _)]
    ring
  | add z₁ z₂ ih₁ ih₂ =>
    filter_upwards [ih₁, ih₂, evalLinftyMat_add n (conjHerSpace _ y z₁) (conjHerSpace _ y z₂),
      evalLinftyMat_add m z₁ z₂] with x hx1 hx2 hadd1 hadd2 i j
    rw [map_add, hadd1, hadd2, CStarMatrix.add_apply, hx1 i j, hx2 i j,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [CStarMatrix.add_apply]; ring

/-- The positive matrix cone at level `m` on `L^∞([0, 1], λ)_sa`. -/
def linftyUnitIntervalCone (m : ℕ) :
    PointedCone ℝ (HerSpace m (selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval)))) where
  carrier := {z | ∀ᵐ x ∂(volume : Measure unitInterval),
      (0 : CStarMatrix (Fin m) (Fin m) ℂ) ≤ evalLinftyMat m z x}
  zero_mem' := by filter_upwards [evalLinftyMat_zero m] with x hx; rw [hx]
  add_mem' {a b} ha hb := by
    filter_upwards [ha, hb, evalLinftyMat_add m a b] with x hxa hxb hadd
    rw [hadd]; exact add_nonneg hxa hxb
  smul_mem' c {a} ha := by
    filter_upwards [ha, evalLinftyMat_smul m c a] with x hxa hsmul
    change (0 : CStarMatrix (Fin m) (Fin m) ℂ) ≤ evalLinftyMat m ((c : ℝ) • a) x
    rw [hsmul]; exact smul_nonneg c.2 hxa

/-- The operator system `L^∞([0, 1], λ)` on `selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval))`
with level-`m` cone given by a.e. positive semidefinite matrix-valued functions
(Section 3.6, lines 826–831). -/
def linftyUnitIntervalOpSys :
    OperatorSystem (selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval))) where
  cone := linftyUnitIntervalCone
  unit := lpUnit volume
  aous m :=
    { cone := linftyUnitIntervalCone m
      unit := herUnit m (lpUnit volume)
      unit_mem := by
        filter_upwards [evalLinftyMat_unit m] with x hx; rw [hx]; exact zero_le_one
      salient x hx hnegx := by
        have hzero : ∀ᵐ t ∂(volume : Measure unitInterval), evalLinftyMat m x t = 0 := by
          filter_upwards [hx, hnegx, evalLinftyMat_smul m (-1) x] with t h1 h2 hneg
          rw [show (-x) = (-1 : ℝ) • x by simp, hneg, neg_one_smul] at h2
          exact le_antisymm (neg_nonneg.mp h2) h1
        apply toLinftyMat_injective m
        refine Matrix.ext fun i j ↦ Lp.ext ?_
        filter_upwards [hzero, Lp.coeFn_zero ℂ ⊤ (volume : Measure unitInterval)] with t ht hz
        have hij := congrFun (congrFun ht i) j
        simpa [evalLinftyMat, hz] using hij
      orderUnit x := by
        let E : Fin m → Fin m → CStarMatrix (Fin m) (Fin m) ℂ :=
          fun i j ↦ CStarMatrix.ofMatrix (Matrix.single i j 1)
        let C : ℝ := ∑ i : Fin m, ∑ j : Fin m, ‖toLinftyMat m x i j‖ * ‖E i j‖
        refine ⟨C + 1, by positivity, ?_⟩
        have hnorm : ∀ p : Fin m × Fin m, ∀ᵐ t ∂(volume : Measure unitInterval),
            ‖(toLinftyMat m x p.1 p.2) t‖ ≤ ‖toLinftyMat m x p.1 p.2‖ :=
          fun p ↦ Lp.ae_norm_le_norm_top (toLinftyMat m x p.1 p.2)
        filter_upwards [evalLinftyMat_add m ((C + 1) • herUnit m (lpUnit volume)) x,
          evalLinftyMat_smul m (C + 1) (herUnit m (lpUnit volume)), evalLinftyMat_unit m,
          evalLinftyMat_isSelfAdjoint m x,
          (ae_ball_iff (Finset.univ : Finset (Fin m × Fin m)).countable_toSet).mpr
            fun p _ ↦ hnorm p] with t hadd hsmul hunit hsa hle
        rw [hadd, hsmul, hunit]
        have hcsum : ∀ {ι : Type} (S : Finset ι) (F : ι → CStarMatrix (Fin m) (Fin m) ℂ)
            (p q : Fin m), (∑ a ∈ S, F a) p q = ∑ a ∈ S, F a p q := fun S F p q ↦ by
          induction S using Finset.cons_induction with
          | empty => rfl
          | cons a s has ih => simp [ih]
        have hdecomp : evalLinftyMat m x t =
            ∑ i : Fin m, ∑ j : Fin m, ((toLinftyMat m x i j) t) • E i j := by
          ext r s; rw [hcsum]; simp_rw [hcsum]
          rw [Finset.sum_eq_single r
              (fun i _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [E, hi])
              (fun h ↦ absurd (Finset.mem_univ r) h),
            Finset.sum_eq_single s (fun _ _ hj ↦ by simp [E, hj])
              (fun h ↦ absurd (Finset.mem_univ s) h)]
          simp [evalLinftyMat, E]
        have hB_le : ‖evalLinftyMat m x t‖ ≤ C := by
          rw [hdecomp]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hle ⟨i, j⟩ (Finset.mem_univ _)) (norm_nonneg _)
        have hneg_le := hsa.neg.le_algebraMap_norm_self
        rw [norm_neg, Algebra.algebraMap_eq_smul_one] at hneg_le
        have h1 := add_le_add_right hneg_le (evalLinftyMat m x t)
        rw [add_neg_cancel, add_comm] at h1
        have h2 : (C + 1) • (1 : CStarMatrix (Fin m) (Fin m) ℂ) + evalLinftyMat m x t =
            (‖evalLinftyMat m x t‖ • (1 : CStarMatrix (Fin m) (Fin m) ℂ) + evalLinftyMat m x t) +
              (C - ‖evalLinftyMat m x t‖ + 1) • 1 := by
          rw [add_smul, add_smul, sub_smul, one_smul]; abel
        rw [h2]; exact add_nonneg h1 (smul_nonneg (by linarith) zero_le_one)
      archimedean x hx := by
        have hall : ∀ n : ℕ, ∀ᵐ t ∂(volume : Measure unitInterval),
            (0 : CStarMatrix (Fin m) (Fin m) ℂ) ≤
              (1 / ((n : ℝ) + 1)) • 1 + evalLinftyMat m x t := fun n ↦ by
          filter_upwards [hx (1 / ((n : ℝ) + 1)) (by positivity),
            evalLinftyMat_add m ((1 / ((n : ℝ) + 1)) • herUnit m (lpUnit volume)) x,
            evalLinftyMat_smul m (1 / ((n : ℝ) + 1)) (herUnit m (lpUnit volume)),
            evalLinftyMat_unit m] with t h1 h2 h3 h4
          rwa [h2, h3, h4] at h1
        filter_upwards [ae_all_iff.mpr hall] with t ht
        have hlim : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1)) •
            (1 : CStarMatrix (Fin m) (Fin m) ℂ) + evalLinftyMat m x t)) atTop
            (𝓝 ((0 : ℝ) • (1 : CStarMatrix (Fin m) (Fin m) ℂ) + evalLinftyMat m x t)) :=
          Tendsto.add (Tendsto.smul tendsto_one_div_add_atTop_nhds_zero_nat tendsto_const_nhds)
            tendsto_const_nhds
        rw [zero_smul, zero_add] at hlim
        exact isClosed_Ici.mem_of_tendsto hlim (Filter.Eventually.of_forall ht) }
  aous_cone _ := rfl
  aous_unit _ := rfl
  conj_mem {m n} y {z} hz := by
    filter_upwards [hz, evalLinftyMat_conj y z] with t hzt hconj
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at hzt ⊢
    intro w
    let u : Fin m → ℂ := fun k ↦ ∑ i : Fin n, y k i * w i
    have hsum : ∑ i : Fin n, ∑ j : Fin n,
        star (w i) * evalLinftyMat n (conjHerSpace _ y z) t i j * w j =
        ∑ k : Fin m, ∑ l : Fin m, star (u k) * evalLinftyMat m z t k l * u l := by
      simp only [hconj, u, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]
      conv_lhs => arg 2; ext k; arg 2; ext i; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext k; arg 2; ext l; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]; exact hzt u

/-- Integral pairing `⟨f, g⟩ = ∫_0^1 f(x) g(x) dλ(x)` between `C([0, 1], ℂ)_sa` and
`L^∞([0, 1], λ)_sa` (Section 3.6, line 828). -/
def unitIntervalIntegralPairing :
    selfAdjoint C(unitInterval, ℂ) →ₗ[ℝ]
      selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval)) →ₗ[ℝ] ℝ where
  toFun f :=
    { toFun := fun g ↦
        (∫ x : unitInterval, (f : C(unitInterval, ℂ)) x * g.1 x ∂volume).re
      map_add' := fun g₁ g₂ ↦ by
        have hint : ∀ h : selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval)),
            Integrable (fun x : unitInterval ↦
              (f : C(unitInterval, ℂ)) x * h.1 x) volume := fun h ↦
          (memLp_one_iff_integrable.mpr (continuous_integrable_unitInterval
            (f : C(unitInterval, ℂ)).continuous)).integrable_mul (Lp.memLp h.1)
        have hae : (fun x : unitInterval ↦
            (f : C(unitInterval, ℂ)) x * (g₁ + g₂).1 x) =ᵐ[volume]
            fun x ↦ (f : C(unitInterval, ℂ)) x * g₁.1 x +
              (f : C(unitInterval, ℂ)) x * g₂.1 x := by
          filter_upwards [Lp.coeFn_add g₁.1 g₂.1] with x hx
          rw [AddSubgroup.coe_add, hx, Pi.add_apply, mul_add]
        rw [integral_congr_ae hae, integral_add (hint g₁) (hint g₂), Complex.add_re]
      map_smul' := fun r g ↦ by
        have hae : (fun x : unitInterval ↦
            (f : C(unitInterval, ℂ)) x * (r • g).1 x) =ᵐ[volume]
            fun x ↦ (r : ℂ) * ((f : C(unitInterval, ℂ)) x * g.1 x) := by
          filter_upwards [Lp.coeFn_smul r g.1] with x hx
          simp only [selfAdjoint.val_smul, hx, Pi.smul_apply, Complex.real_smul]; ring
        rw [integral_congr_ae hae, integral_const_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply, smul_eq_mul] }
  map_add' f₁ f₂ := LinearMap.ext fun g ↦ by
    have hint : ∀ h : selfAdjoint C(unitInterval, ℂ),
        Integrable (fun x : unitInterval ↦
          (h : C(unitInterval, ℂ)) x * g.1 x) volume := fun h ↦
      (memLp_one_iff_integrable.mpr (continuous_integrable_unitInterval
        (h : C(unitInterval, ℂ)).continuous)).integrable_mul (Lp.memLp g.1)
    change (∫ x : unitInterval, ((f₁ + f₂ : _) : C(unitInterval, ℂ)) x * g.1 x ∂volume).re =
      (∫ x : unitInterval, (f₁ : C(unitInterval, ℂ)) x * g.1 x ∂volume).re +
        (∫ x : unitInterval, (f₂ : C(unitInterval, ℂ)) x * g.1 x ∂volume).re
    simp only [AddSubgroup.coe_add, ContinuousMap.add_apply, add_mul]
    rw [integral_add (hint f₁) (hint f₂), Complex.add_re]
  map_smul' r f := LinearMap.ext fun g ↦ by
    change (∫ x : unitInterval, ((r • f : _) : C(unitInterval, ℂ)) x * g.1 x ∂volume).re =
      r * (∫ x : unitInterval, (f : C(unitInterval, ℂ)) x * g.1 x ∂volume).re
    simp only [selfAdjoint.val_smul, ContinuousMap.smul_apply, Complex.real_smul, mul_assoc,
      integral_const_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private def continuousToLinftySA :
    selfAdjoint C(unitInterval, ℂ) →ₗ[ℝ]
      selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval)) where
  toFun f := ⟨ContinuousMap.toLp ⊤ (volume : Measure unitInterval) ℂ (f : C(unitInterval, ℂ)), by
    rw [selfAdjoint.mem_iff]; apply Lp.ext
    filter_upwards [Lp.coeFn_star (ContinuousMap.toLp ⊤ (volume : Measure unitInterval) ℂ
        (f : C(unitInterval, ℂ))),
      ContinuousMap.coeFn_toLp (p := ⊤) (μ := (volume : Measure unitInterval)) (𝕜 := ℂ)
        (f : C(unitInterval, ℂ))] with x hx1 hx2
    have hfx : star ((f : C(unitInterval, ℂ)) x) = (f : C(unitInterval, ℂ)) x :=
      congrFun (congrArg DFunLike.coe f.2.star_eq) x
    rw [hx1, Pi.star_apply, hx2, hfx]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' r f := Subtype.ext <| by
    change ContinuousMap.toLp ⊤ (volume : Measure unitInterval) ℂ
      ((r : ℂ) • (f : C(unitInterval, ℂ))) = _
    rw [map_smul]; rfl

/-- **Section 3.6 (first duality, line 826)**: `C([0, 1], ℂ)` is in operator system duality with
itself under the Lebesgue integral pairing. -/
theorem operatorSystemDuality_continuousUnitInterval_self :
    Nonempty (OperatorSystemDuality unitIntervalOpSys unitIntervalOpSys) := by
  let τ : C(unitInterval, ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ x : unitInterval, f x ∂volume
        map_add' := fun f g ↦ integral_add
          (continuous_integrable_unitInterval f.continuous)
          (continuous_integrable_unitInterval g.continuous)
        map_smul' := fun c f ↦ by simp [integral_const_mul] }
      1 (fun f ↦ by
        calc ‖∫ x : unitInterval, f x ∂volume‖ ≤ ∫ x : unitInterval, ‖f x‖ ∂volume :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _, ‖f‖ ∂volume := integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
              (Filter.Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)
          _ = 1 * ‖f‖ := by simp [Measure.real])
  refine operatorSystemDuality_cstarAlgebra_self (τ := τ) ⟨by simp [τ],
    fun f hf ↦ ?_, fun f g ↦ by simp [τ, mul_comm], fun f hf htr0 ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hf
    have hsg : ∀ x : unitInterval, (star g * g) x = ((‖g x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
      simp [Complex.conj_mul']
    have hint : Integrable (fun x : unitInterval ↦ (star g * g) x) volume :=
      continuous_integrable_unitInterval (star g * g).continuous
    change 0 ≤ (∫ x : unitInterval, (star g * g) x ∂volume).re ∧
      (∫ x : unitInterval, (star g * g) x ∂volume).im = 0
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint,
      ← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
    exact ⟨integral_nonneg fun x ↦ by
        change 0 ≤ ((star g * g) x).re; rw [hsg x, Complex.ofReal_re]; positivity,
      by simp only [Complex.imCLM_apply, hsg, Complex.ofReal_im, integral_zero]⟩
  · obtain ⟨g, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hf
    have hsg : ∀ x : unitInterval, (star g * g) x = ((‖g x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
      simp [Complex.conj_mul']
    have hint : Integrable (fun x : unitInterval ↦ ((star g * g) x).re) volume :=
      continuous_integrable_unitInterval (Complex.continuous_re.comp (star g * g).continuous)
    have hre0 : ∫ x : unitInterval, ((star g * g) x).re ∂volume = 0 := by
      have h1 : (∫ x : unitInterval, (star g * g) x ∂volume).re = 0 := by
        change (τ (star g * g)).re = 0; rw [htr0]; simp
      rwa [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _
        (continuous_integrable_unitInterval (star g * g).continuous)] at h1
    have hae : (fun x : unitInterval ↦ ((star g * g) x).re) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg
        (fun x ↦ by rw [hsg x, Complex.ofReal_re]; positivity) hint).mp hre0
    have hg0 : g = 0 := by
      ext x
      have hpt := congrFun ((Complex.continuous_re.comp (star g * g).continuous).ae_eq_iff_eq
        volume continuous_zero |>.mp hae) x
      rw [Function.comp_apply, hsg x, Complex.ofReal_re, Pi.zero_apply, sq_eq_zero_iff,
        norm_eq_zero] at hpt
      simpa using hpt
    simp [hg0]

private def rankOneHerMat {m : ℕ} (v : Fin m → ℂ) : HerMat m :=
  ⟨Matrix.of fun i j ↦ v i * star (v j), by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; ext i j
    simp [Matrix.conjTranspose_apply, mul_comm]⟩

private lemma rankOneHerMat_nonneg {m : ℕ} (v : Fin m → ℂ) :
    (0 : CStarMatrix (Fin m) (Fin m) ℂ) ≤
      CStarMatrix.ofMatrix (rankOneHerMat v : Matrix (Fin m) (Fin m) ℂ) := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro w
  have hrew : ∑ i : Fin m, ∑ j : Fin m,
      star (w i) * (CStarMatrix.ofMatrix (rankOneHerMat v : Matrix (Fin m) (Fin m) ℂ) i j) * w j =
      star (∑ j : Fin m, star (v j) * w j) * (∑ j : Fin m, star (v j) * w j) := by
    simp only [rankOneHerMat, CStarMatrix.ofMatrix_apply, Matrix.of_apply, star_sum, star_mul',
      star_star, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew]; exact star_mul_self_nonneg _

private lemma re_sum_mul_nonneg_of_nonneg {m : ℕ}
    {A B : CStarMatrix (Fin m) (Fin m) ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ (∑ i : Fin m, ∑ j : Fin m, A i j * B j i).re := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB
  have hrew : ∑ i : Fin m, ∑ j : Fin m, (star R * R) i j * (star S * S) j i =
      ∑ k : Fin m, ∑ l : Fin m,
        star (∑ j : Fin m, R k j * star (S l j)) * (∑ j : Fin m, R k j * star (S l j)) := by
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, Finset.sum_mul, Finset.mul_sum,
      star_sum, star_mul', star_star]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => arg 2; ext p; arg 2; ext i; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => arg 2; ext k; arg 2; ext l; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun l _ ↦ ?_
  set z := ∑ j : Fin m, R k j * star (S l j)
  rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

private lemma ae_nonneg_of_forall_continuous_nonneg_integral {g : unitInterval → ℝ}
    (hg_mem : MemLp g ⊤ (volume : Measure unitInterval))
    (hpos : ∀ φ : C(unitInterval, ℝ), (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x : unitInterval, φ x * g x ∂volume) :
    0 ≤ᵐ[volume] g := by
  have hg_int : Integrable g volume := hg_mem.integrable le_top
  refine ae_nonneg_of_forall_setIntegral_nonneg hg_int fun s hs _ ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let C : ℝ := ‖hg_mem.toLp g‖ + 1
  have hC : 0 < C := by positivity
  let ind : Lp ℝ 1 (volume : Measure unitInterval) :=
    indicatorConstLp 1 hs (measure_ne_top _ s) (1 : ℝ)
  have hmem_cl :
      ind ∈ closure (Set.range (ContinuousMap.toLp 1 (volume : Measure unitInterval) ℝ)) :=
    (ContinuousMap.toLp_denseRange (p := 1) ℝ (volume : Measure unitInterval) ℝ
      ENNReal.one_ne_top) ind
  obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem_cl (ε / C) (div_pos hε hC)
  rw [dist_comm] at hdist
  let ψ : C(unitInterval, ℝ) := ⟨fun x ↦ max (φ x) 0, φ.continuous.max continuous_const⟩
  have hψ_nonneg : ∀ x, 0 ≤ ψ x := fun _ ↦ le_max_right _ _
  have hψ_int : Integrable (fun x : unitInterval ↦ ψ x * g x) volume :=
    (memLp_one_iff_integrable.mpr
      (continuous_integrable_unitInterval ψ.continuous)).integrable_mul hg_mem
  have hind_eq : ∫ x in s, g x ∂volume =
      ∫ x : unitInterval, s.indicator (fun _ ↦ (1 : ℝ)) x * g x ∂volume := by
    rw [← integral_indicator hs]; congr 1; ext x; by_cases hx : x ∈ s <;> simp [hx]
  have hind_int :
      Integrable (fun x : unitInterval ↦ s.indicator (fun _ ↦ (1 : ℝ)) x * g x) volume :=
    (hg_int.indicator hs).congr (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ s <;> simp [hx])
  have hbound : ‖(∫ x : unitInterval, ψ x * g x ∂volume) - (∫ x in s, g x ∂volume)‖ ≤
      C * dist (ContinuousMap.toLp 1 (volume : Measure unitInterval) ℝ φ) ind := by
    rw [hind_eq, ← integral_sub hψ_int hind_int]
    have hae_le :
        (fun x : unitInterval ↦ ‖ψ x * g x - s.indicator (fun _ ↦ (1 : ℝ)) x * g x‖) ≤ᵐ[volume]
        fun x ↦ C * ‖(ContinuousMap.toLp 1 (volume : Measure unitInterval) ℝ φ) x - ind x‖ := by
      filter_upwards [Lp.ae_norm_le_norm_top (hg_mem.toLp g), hg_mem.coeFn_toLp,
        ContinuousMap.coeFn_toLp (p := 1) (μ := (volume : Measure unitInterval)) (𝕜 := ℝ) φ,
        indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := measure_ne_top _ s) (c := (1 : ℝ))]
        with x hgx hgf hxφ hxind
      rw [hgf] at hgx
      have hsub : ‖ψ x * g x - s.indicator (fun _ ↦ (1 : ℝ)) x * g x‖ =
          |ψ x - s.indicator (fun _ ↦ (1 : ℝ)) x| * ‖g x‖ := by
        rw [← sub_mul, norm_mul, Real.norm_eq_abs]
      have hlip : |ψ x - s.indicator (fun _ ↦ (1 : ℝ)) x| ≤
          ‖(ContinuousMap.toLp 1 (volume : Measure unitInterval) ℝ φ) x - ind x‖ := by
        rw [hxφ, hxind, Real.norm_eq_abs]
        have hmax : max (s.indicator (fun _ ↦ (1 : ℝ)) x) 0 = s.indicator (fun _ ↦ (1 : ℝ)) x :=
          max_eq_left (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
        calc |max (φ x) 0 - s.indicator (fun _ ↦ (1 : ℝ)) x|
            = |max (φ x) 0 - max (s.indicator (fun _ ↦ (1 : ℝ)) x) 0| := by rw [hmax]
          _ ≤ |φ x - s.indicator (fun _ ↦ (1 : ℝ)) x| := abs_max_sub_max_le_abs _ _ _
      calc ‖ψ x * g x - s.indicator (fun _ ↦ (1 : ℝ)) x * g x‖
          = |ψ x - s.indicator (fun _ ↦ (1 : ℝ)) x| * ‖g x‖ := hsub
        _ ≤ ‖(ContinuousMap.toLp 1 (volume : Measure unitInterval) ℝ φ) x - ind x‖ * C :=
            mul_le_mul hlip (hgx.trans (by linarith)) (norm_nonneg _) (norm_nonneg _)
        _ = C * ‖(ContinuousMap.toLp 1 (volume : Measure unitInterval) ℝ φ) x - ind x‖ :=
            mul_comm _ _
    have hint_rhs : Integrable (fun x : unitInterval ↦
        C * ‖(ContinuousMap.toLp 1 (volume : Measure unitInterval) ℝ φ) x - ind x‖) volume := by
      have hdiff : Integrable (fun x : unitInterval ↦
          ‖((ContinuousMap.toLp 1 (volume : Measure unitInterval) ℝ φ) - ind) x‖) volume :=
        (Lp.memLp _).norm.integrable le_rfl
      refine (hdiff.const_mul C).congr ?_
      filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 1 (volume : Measure unitInterval) ℝ φ) ind]
        with x hx
      change C * ‖((ContinuousMap.toLp 1 (volume : Measure unitInterval) ℝ φ) - ind) x‖ =
        C * ‖(ContinuousMap.toLp 1 (volume : Measure unitInterval) ℝ φ) x - ind x‖
      rw [hx, Pi.sub_apply]
    calc ‖∫ x : unitInterval, (ψ x * g x - s.indicator (fun _ ↦ (1 : ℝ)) x * g x) ∂volume‖
        ≤ ∫ x : unitInterval, ‖ψ x * g x - s.indicator (fun _ ↦ (1 : ℝ)) x * g x‖ ∂volume :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : unitInterval,
            C * ‖(ContinuousMap.toLp 1 (volume : Measure unitInterval) ℝ φ) x - ind x‖ ∂volume :=
          integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint_rhs hae_le
      _ = C * dist (ContinuousMap.toLp 1 (volume : Measure unitInterval) ℝ φ) ind := by
          rw [integral_const_mul, dist_eq_norm, L1.norm_eq_integral_norm]
          congr 1; refine integral_congr_ae ?_
          filter_upwards
            [Lp.coeFn_sub (ContinuousMap.toLp 1 (volume : Measure unitInterval) ℝ φ) ind]
            with x hx
          change ‖(ContinuousMap.toLp 1 (volume : Measure unitInterval) ℝ φ) x - ind x‖ =
            ‖((ContinuousMap.toLp 1 (volume : Measure unitInterval) ℝ φ) - ind) x‖
          rw [hx, Pi.sub_apply]
  have hlt : C * dist (ContinuousMap.toLp 1 (volume : Measure unitInterval) ℝ φ) ind < ε := by
    calc C * dist (ContinuousMap.toLp 1 (volume : Measure unitInterval) ℝ φ) ind
        < C * (ε / C) := mul_lt_mul_of_pos_left hdist hC
      _ = ε := mul_div_cancel₀ _ hC.ne'
  have habs : (∫ x : unitInterval, ψ x * g x ∂volume) - (∫ x in s, g x ∂volume) ≤
      ‖(∫ x : unitInterval, ψ x * g x ∂volume) - (∫ x in s, g x ∂volume)‖ := by
    rw [Real.norm_eq_abs]; exact le_abs_self _
  have h2 := hpos ψ hψ_nonneg
  linarith

/-- **Section 3.6 (second duality, lines 827–830)**: `C([0, 1], ℂ)` and `L^∞([0, 1], λ)` are in
operator system duality under `unitIntervalIntegralPairing`. -/
theorem operatorSystemDuality_continuousUnitInterval_linftyUnitInterval :
    Nonempty (OperatorSystemDuality unitIntervalOpSys linftyUnitIntervalOpSys) := by
  have hB : IsDualPair unitIntervalIntegralPairing := by
    refine ⟨fun f hf ↦ ?_, fun g hg ↦ ?_⟩
    · have h0 := hf (continuousToLinftySA f)
      have hae : (fun x : unitInterval ↦ (f : C(unitInterval, ℂ)) x *
          (continuousToLinftySA f).1 x) =ᵐ[volume]
          fun x ↦ ((‖(f : C(unitInterval, ℂ)) x‖ ^ 2 : ℝ) : ℂ) := by
        filter_upwards [ContinuousMap.coeFn_toLp (p := ⊤) (μ := (volume : Measure unitInterval))
          (𝕜 := ℂ) (f : C(unitInterval, ℂ))] with x hx
        change (f : C(unitInterval, ℂ)) x *
            (ContinuousMap.toLp ⊤ (volume : Measure unitInterval) ℂ
              (f : C(unitInterval, ℂ))) x = _
        rw [hx]
        have hstar : star ((f : C(unitInterval, ℂ)) x) = (f : C(unitInterval, ℂ)) x :=
          congrFun (congrArg DFunLike.coe f.2.star_eq) x
        calc (f : C(unitInterval, ℂ)) x * (f : C(unitInterval, ℂ)) x
            = star ((f : C(unitInterval, ℂ)) x) * (f : C(unitInterval, ℂ)) x := by
                conv_lhs => arg 1; rw [← hstar]
          _ = ((‖(f : C(unitInterval, ℂ)) x‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      dsimp [unitIntervalIntegralPairing] at h0; rw [integral_congr_ae hae] at h0
      have hint : Integrable (fun x : unitInterval ↦ ‖(f : C(unitInterval, ℂ)) x‖ ^ 2) volume :=
        continuous_integrable_unitInterval ((f : C(unitInterval, ℂ)).continuous.norm.pow 2)
      have hre0 : ∫ x : unitInterval, ‖(f : C(unitInterval, ℂ)) x‖ ^ 2 ∂volume = 0 := by
        have hcomp : ∫ x : unitInterval, ((‖(f : C(unitInterval, ℂ)) x‖ ^ 2 : ℝ) : ℂ) ∂volume =
            ((∫ x : unitInterval, ‖(f : C(unitInterval, ℂ)) x‖ ^ 2 ∂volume : ℝ) : ℂ) :=
          integral_ofReal
        rw [hcomp, Complex.ofReal_re] at h0; exact h0
      have hae0 : (fun x : unitInterval ↦ ‖(f : C(unitInterval, ℂ)) x‖ ^ 2) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hre0
      apply Subtype.ext; ext x
      simpa using congrFun (((f : C(unitInterval, ℂ)).continuous.norm.pow 2).ae_eq_iff_eq
        volume continuous_zero |>.mp hae0) x
    · have hint_sa_zero : ∀ k : selfAdjoint C(unitInterval, ℂ),
          ∫ x : unitInterval, (k : C(unitInterval, ℂ)) x * g.1 x ∂volume = 0 := fun k ↦ by
        have hre0 : (∫ x : unitInterval, (k : C(unitInterval, ℂ)) x * g.1 x ∂volume).re = 0 := hg k
        let fr : unitInterval → ℝ := fun x ↦ ((k : C(unitInterval, ℂ)) x).re * (g.1 x).re
        have hae_re : (fun x : unitInterval ↦ (k : C(unitInterval, ℂ)) x * g.1 x) =ᵐ[volume]
            fun x ↦ (fr x : ℂ) := by
          filter_upwards [Lp.coeFn_star g.1] with x hxs
          have hkx : ((k : C(unitInterval, ℂ)) x).im = 0 := by
            have h1 := congrArg Complex.im (congrFun (congrArg DFunLike.coe k.2.star_eq) x)
            simp only [ContinuousMap.star_apply, Complex.star_def, Complex.conj_im] at h1; linarith
          have hgx : (g.1 x).im = 0 := by
            have h1 := congrArg Complex.im (by rw [← Pi.star_apply, ← hxs, g.2.star_eq] :
              star (g.1 x) = g.1 x)
            simp only [Complex.star_def, Complex.conj_im] at h1; linarith
          apply Complex.ext <;> simp [fr, hkx, hgx]
        have him0 : (∫ x : unitInterval, (k : C(unitInterval, ℂ)) x * g.1 x ∂volume).im = 0 := by
          rw [integral_congr_ae hae_re, integral_complex_ofReal, Complex.ofReal_im]
        exact Complex.ext (by simpa using hre0) (by simpa using him0)
      have hint_c : ∀ h : C(unitInterval, ℂ),
          ∫ x : unitInterval, h x * g.1 x ∂volume = 0 := fun h ↦ by
        have hdecomp1 : (fun x : unitInterval ↦ h x * g.1 x) =
            fun x ↦ ((saRe h : C(unitInterval, ℂ)) x * g.1 x) +
              Complex.I * ((saIm h : C(unitInterval, ℂ)) x * g.1 x) := funext fun x ↦ by
          have hx := congrFun (congrArg DFunLike.coe (saRe_add_I_smul_saIm h)) x
          simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul] at hx
          rw [← hx]; ring
        have hint_sa : ∀ k : selfAdjoint C(unitInterval, ℂ),
            Integrable (fun x : unitInterval ↦ (k : C(unitInterval, ℂ)) x * g.1 x) volume :=
          fun k ↦ (memLp_one_iff_integrable.mpr (continuous_integrable_unitInterval
            (k : C(unitInterval, ℂ)).continuous)).integrable_mul (Lp.memLp g.1)
        rw [hdecomp1, integral_add (hint_sa _) ((hint_sa _).const_mul _), integral_const_mul,
          hint_sa_zero (saRe h), hint_sa_zero (saIm h)]; simp
      let Ψ : Lp ℂ 1 (volume : Measure unitInterval) →L[ℂ] ℂ :=
        LinearMap.mkContinuous
          { toFun := fun u ↦ ∫ x : unitInterval, u x * g.1 x ∂volume
            map_add' := fun u₁ u₂ ↦ by
              have hint : ∀ w : Lp ℂ 1 (volume : Measure unitInterval),
                  Integrable (fun x : unitInterval ↦ w x * g.1 x) volume := fun w ↦
                (Lp.memLp w).integrable_mul (Lp.memLp g.1)
              have hae : (fun x : unitInterval ↦ (u₁ + u₂) x * g.1 x) =ᵐ[volume]
                  fun x ↦ u₁ x * g.1 x + u₂ x * g.1 x := by
                filter_upwards [Lp.coeFn_add u₁ u₂] with x hx
                rw [hx, Pi.add_apply, add_mul]
              rw [integral_congr_ae hae, integral_add (hint u₁) (hint u₂)]
            map_smul' := fun c u ↦ by
              have hae : (fun x : unitInterval ↦ (c • u) x * g.1 x) =ᵐ[volume]
                  fun x ↦ c * (u x * g.1 x) := by
                filter_upwards [Lp.coeFn_smul c u] with x hx; simp [hx, mul_assoc]
              rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
          ‖g.1‖
          (fun u ↦ by
            calc ‖∫ x : unitInterval, u x * g.1 x ∂volume‖
                ≤ ∫ x : unitInterval, ‖u x * g.1 x‖ ∂volume :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ x : unitInterval, ‖g.1‖ * ‖u x‖ ∂volume :=
                  integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                    ((Lp.memLp u).norm.integrable le_rfl |>.const_mul _) (by
                      filter_upwards [Lp.ae_norm_le_norm_top g.1] with x hx
                      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
              _ = ‖g.1‖ * ‖u‖ := by
                  rw [integral_const_mul, L1.norm_eq_integral_norm])
      have hΨ_zero : Ψ = 0 := by
        ext u
        simp only [zero_apply]
        refine (ContinuousMap.toLp_denseRange (p := 1) ℂ (volume : Measure unitInterval) ℂ
          ENNReal.one_ne_top).induction_on
          u (isClosed_eq Ψ.continuous continuous_const) fun h ↦ ?_
        change ∫ x : unitInterval,
            (ContinuousMap.toLp 1 (volume : Measure unitInterval) ℂ h) x * g.1 x ∂volume = 0
        have hae : (fun x : unitInterval ↦
            (ContinuousMap.toLp 1 (volume : Measure unitInterval) ℂ h) x * g.1 x) =ᵐ[volume]
            fun x ↦ h x * g.1 x := by
          filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (μ := (volume : Measure unitInterval))
            (𝕜 := ℂ) h] with x hx; rw [hx]
        rw [integral_congr_ae hae]; exact hint_c h
      have hg_ae0 : (g.1 : unitInterval → ℂ) =ᵐ[volume] 0 :=
        ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
          (μ := (volume : Measure unitInterval))
          (fun s hs _ ↦ ((Lp.memLp g.1).integrable le_top).integrableOn)
          (fun s hs _ ↦ by
            have h0 : Ψ (indicatorConstLp 1 hs (measure_ne_top volume s) (1 : ℂ)) = 0 := by
              rw [hΨ_zero]; rfl
            change ∫ x : unitInterval,
              (indicatorConstLp 1 hs (measure_ne_top volume s) (1 : ℂ)) x * g.1 x ∂volume = 0 at h0
            have hae : (fun x : unitInterval ↦
                (indicatorConstLp 1 hs (measure_ne_top volume s) (1 : ℂ)) x * g.1 x) =ᵐ[volume]
                s.indicator (fun x ↦ g.1 x) := by
              filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hs)
                (hμs := measure_ne_top volume s) (c := (1 : ℂ))] with x hx
              rw [hx]; by_cases hxs : x ∈ s <;> simp [hxs]
            rw [integral_congr_ae hae, integral_indicator hs] at h0
            exact h0)
      apply Subtype.ext; apply Lp.ext
      filter_upwards [hg_ae0, Lp.coeFn_zero ℂ ⊤ (volume : Measure unitInterval)] with x hx1 hx2
      rw [AddSubgroup.coe_zero, hx1, hx2]
  refine ⟨{ pairing := unitIntervalIntegralPairing
            isDualPair := hB
            levelwise_conic := fun m ↦ ?_ }⟩
  let Φ_C := herSpaceEquivSelfAdjointMatrix m C(unitInterval, ℂ)
  have hint_pair : ∀ (a : HerSpace m (selfAdjoint C(unitInterval, ℂ)))
      (b : HerSpace m (selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval)))),
      Integrable (fun x : unitInterval ↦ ∑ i : Fin m, ∑ j : Fin m,
        ((Φ_C a : CStarMatrix (Fin m) (Fin m) C(unitInterval, ℂ)) i j x) *
          evalLinftyMat m b x j i) volume := fun a b ↦
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (memLp_one_iff_integrable.mpr (continuous_integrable_unitInterval
        ((Φ_C a : CStarMatrix (Fin m) (Fin m) C(unitInterval, ℂ)) i j).continuous)).integrable_mul
        (Lp.memLp (toLinftyMat m b j i))
  have hpair_eq : ∀ (a : HerSpace m (selfAdjoint C(unitInterval, ℂ)))
      (b : HerSpace m (selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval)))),
      matrixDualPairing unitIntervalIntegralPairing m a b =
        (∫ x : unitInterval, (∑ i : Fin m, ∑ j : Fin m,
          ((Φ_C a : CStarMatrix (Fin m) (Fin m) C(unitInterval, ℂ)) i j x) *
            evalLinftyMat m b x j i) ∂volume).re := by
    intro a b; induction a using TensorProduct.inductionOn with
    | tmul M f =>
      induction b using TensorProduct.inductionOn with
      | tmul N g =>
        have hae : (fun x : unitInterval ↦ ∑ i : Fin m, ∑ j : Fin m,
            ((Φ_C (M ⊗ₜ[ℝ] f) : CStarMatrix (Fin m) (Fin m) C(unitInterval, ℂ)) i j x) *
              evalLinftyMat m (N ⊗ₜ[ℝ] g) x j i) =ᵐ[volume]
            fun x ↦ Matrix.trace ((M : Matrix (Fin m) (Fin m) ℂ) *
              (N : Matrix (Fin m) (Fin m) ℂ)) *
              ((f : C(unitInterval, ℂ)) x * g.1 x) := by
          have hall : ∀ p : Fin m × Fin m, ∀ᵐ x ∂(volume : Measure unitInterval),
              (toLinftyMat m (N ⊗ₜ[ℝ] g) p.2 p.1) x =
                ((N : Matrix (Fin m) (Fin m) ℂ) p.2 p.1) * g.1 x :=
            fun p ↦ toLinftyMat_tmul_ae m N g p.2 p.1
          filter_upwards [(ae_ball_iff (Finset.univ : Finset (Fin m × Fin m)).countable_toSet).mpr
            fun p _ ↦ hall p] with x hx
          simp only [Φ_C, herSpaceEquivSelfAdjointMatrix_tmul, ContinuousMap.smul_apply,
            smul_eq_mul, evalLinftyMat, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
            Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hx ⟨i, j⟩ (Finset.mem_univ _)]
          ring
        have him_fg : (∫ x : unitInterval,
            (f : C(unitInterval, ℂ)) x * g.1 x ∂volume).im = 0 := by
          let fr : unitInterval → ℝ := fun x ↦ ((f : C(unitInterval, ℂ)) x).re * (g.1 x).re
          have hae_re : (fun x : unitInterval ↦
              (f : C(unitInterval, ℂ)) x * g.1 x) =ᵐ[volume]
              fun x ↦ (fr x : ℂ) := by
            filter_upwards [Lp.coeFn_star g.1] with x hxs
            have hfx : ((f : C(unitInterval, ℂ)) x).im = 0 := by
              have h1 := congrArg Complex.im (congrFun (congrArg DFunLike.coe f.2.star_eq) x)
              simp only [ContinuousMap.star_apply, Complex.star_def, Complex.conj_im] at h1
              linarith
            have hgx : (g.1 x).im = 0 := by
              have h1 := congrArg Complex.im (by rw [← Pi.star_apply, ← hxs, g.2.star_eq] :
                star (g.1 x) = g.1 x)
              simp only [Complex.star_def, Complex.conj_im] at h1; linarith
            apply Complex.ext <;> simp [fr, hfx, hgx]
          rw [integral_congr_ae hae_re, integral_complex_ofReal, Complex.ofReal_im]
        rw [integral_congr_ae hae, integral_const_mul, Complex.mul_re, him_fg, mul_zero, sub_zero,
          matrixDualPairing_tmul, herTracePairing_apply, unitIntervalIntegralPairing,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      | add b₁ b₂ hy₁ hy₂ =>
        rw [(matrixDualPairing unitIntervalIntegralPairing m (M ⊗ₜ[ℝ] f)).map_add, hy₁, hy₂,
          ← Complex.add_re]
        refine congrArg Complex.re
          (((integral_add (hint_pair (M ⊗ₜ[ℝ] f) b₁) (hint_pair (M ⊗ₜ[ℝ] f) b₂)).symm).trans
            (integral_congr_ae ?_))
        filter_upwards [evalLinftyMat_add m b₁ b₂] with x hx
        simp only [hx, CStarMatrix.add_apply, mul_add, Finset.sum_add_distrib]
    | add a₁ a₂ hx₁ hx₂ =>
      rw [(matrixDualPairing unitIntervalIntegralPairing m).map_add, LinearMap.add_apply,
        hx₁, hx₂, ← Complex.add_re]
      refine congrArg Complex.re
        (((integral_add (hint_pair a₁ b) (hint_pair a₂ b)).symm).trans
          (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)))
      simp only [map_add, AddSubgroup.coe_add, CStarMatrix.add_apply, ContinuousMap.add_apply,
        add_mul, Finset.sum_add_distrib]
  have hnonneg_pair : ∀ a ∈ unitIntervalOpSys.cone m, ∀ b ∈ linftyUnitIntervalOpSys.cone m,
      0 ≤ matrixDualPairing unitIntervalIntegralPairing m a b := by
    intro a ha b hb
    rw [hpair_eq a b, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm _ (hint_pair a b)]
    refine integral_nonneg_of_ae ?_
    change (0 : CStarMatrix (Fin m) (Fin m) C(unitInterval, ℂ)) ≤ Φ_C a at ha
    obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    filter_upwards [hb] with x hbx
    let Ax : CStarMatrix (Fin m) (Fin m) ℂ :=
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦ (Φ_C a : CStarMatrix _ _ C(unitInterval, ℂ)) i j x)
    let Rx : CStarMatrix (Fin m) (Fin m) ℂ :=
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦ R i j x)
    have hAx : Ax = star Rx * Rx := by
      ext i j
      have h1 := congrFun (congrArg DFunLike.coe (congrFun (congrFun hR i) j)) x
      simpa [Ax, Rx, CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.mul_apply,
        CStarMatrix.star_apply] using h1
    have hAx_nonneg : 0 ≤ Ax := by rw [hAx]; exact star_mul_self_nonneg Rx
    simpa [Ax, CStarMatrix.ofMatrix_apply, Matrix.of_apply] using
      re_sum_mul_nonneg_of_nonneg hAx_nonneg hbx
  have hcone_eq : linftyUnitIntervalOpSys.cone m =
      PointedCone.dual (matrixDualPairing unitIntervalIntegralPairing m)
        (unitIntervalOpSys.cone m : Set (HerSpace m (selfAdjoint C(unitInterval, ℂ)))) := by
    ext b; rw [PointedCone.mem_dual]
    refine ⟨fun hb a ha ↦ hnonneg_pair a ha b hb, fun hb ↦ ?_⟩
    change ∀ᵐ x ∂(volume : Measure unitInterval),
      (0 : CStarMatrix (Fin m) (Fin m) ℂ) ≤ evalLinftyMat m b x
    have hrat : ∀ q : Fin m → ℚ × ℚ, ∀ᵐ x ∂(volume : Measure unitInterval),
        0 ≤ (∑ i : Fin m, ∑ j : Fin m,
          star (((q i).1 : ℂ) + ((q i).2 : ℂ) * Complex.I) *
            evalLinftyMat m b x i j * (((q j).1 : ℂ) + ((q j).2 : ℂ) * Complex.I)).re := by
      intro q
      let w : Fin m → ℂ := fun i ↦ ((q i).1 : ℂ) + ((q i).2 : ℂ) * Complex.I
      let gw : unitInterval → ℝ := fun x ↦
        (∑ i : Fin m, ∑ j : Fin m, star (w i) * evalLinftyMat m b x i j * w j).re
      have hmem_sum : ∀ {ι : Type} (S : Finset ι) (G : ι → unitInterval → ℂ),
          (∀ i ∈ S, MemLp (G i) ⊤ volume) → MemLp (fun x ↦ ∑ i ∈ S, G i x) ⊤ volume :=
        fun S G hG ↦ by
          induction S using Finset.cons_induction with
          | empty => simp
          | cons a s has ih =>
            exact MemLp.ae_eq (Filter.Eventually.of_forall fun x ↦ by simp [Finset.sum_cons])
              ((hG a (Finset.mem_cons_self a s)).add
                (ih fun i hi ↦ hG i (Finset.mem_cons_of_mem hi)))
      have hsum_mem : MemLp (fun x : unitInterval ↦
          ∑ i : Fin m, ∑ j : Fin m, star (w i) * evalLinftyMat m b x i j * w j) ⊤ volume := by
        refine hmem_sum _ _ fun i _ ↦ hmem_sum _ _ fun j _ ↦ ?_
        have hij := Lp.memLp (toLinftyMat m b i j)
        exact MemLp.ae_eq (Filter.Eventually.of_forall
          fun x ↦ by simp [evalLinftyMat, CStarMatrix.ofMatrix_apply, Matrix.of_apply]; ring)
          ((hij.const_mul (star (w i))).const_smul (w j))
      have hgw_mem : MemLp gw ⊤ volume :=
        MemLp.of_le hsum_mem
          (Complex.continuous_re.comp_aestronglyMeasurable hsum_mem.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs]
            exact Complex.abs_re_le_norm _)
      refine ae_nonneg_of_forall_continuous_nonneg_integral hgw_mem fun φ hφ ↦ ?_
      let φ_sa : selfAdjoint C(unitInterval, ℂ) :=
        ⟨⟨fun x ↦ (φ x : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩, by
          rw [selfAdjoint.mem_iff]; ext x; simp⟩
      have hmem : rankOneHerMat w ⊗ₜ[ℝ] φ_sa ∈ unitIntervalOpSys.cone m := by
        change (0 : CStarMatrix (Fin m) (Fin m) C(unitInterval, ℂ)) ≤ _
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · rw [show (Φ_C (rankOneHerMat w ⊗ₜ[ℝ] φ_sa) :
              CStarMatrix (Fin 0) (Fin 0) C(unitInterval, ℂ)) = 0 by ext i; exact Fin.elim0 i]
        · let i₀ : Fin m := ⟨0, hm⟩
          let R : CStarMatrix (Fin m) (Fin m) C(unitInterval, ℂ) :=
            CStarMatrix.ofMatrix (Matrix.of fun r s ↦
              if r = i₀ then
                ⟨fun x ↦ star (w s) * (Real.sqrt (φ x) : ℂ),
                  continuous_const.mul
                    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp φ.continuous))⟩
              else 0)
          have hsq : (Φ_C (rankOneHerMat w ⊗ₜ[ℝ] φ_sa) :
              CStarMatrix (Fin m) (Fin m) C(unitInterval, ℂ)) = star R * R := by
            ext i j x
            rw [CStarMatrix.mul_apply, Finset.sum_eq_single i₀
              (fun r _ hr ↦ by simp [R, CStarMatrix.ofMatrix_apply, hr])
              (fun h ↦ absurd (Finset.mem_univ i₀) h)]
            simp only [Φ_C, herSpaceEquivSelfAdjointMatrix_tmul, rankOneHerMat, φ_sa, R,
              CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply, ↓reduceIte,
              ContinuousMap.mul_apply, ContinuousMap.star_apply, ContinuousMap.smul_apply,
              ContinuousMap.coe_mk, smul_eq_mul, star_mul', Complex.star_def,
              Complex.conj_ofReal, Complex.conj_conj]
            have hrt : (Real.sqrt (φ x) : ℂ) * (Real.sqrt (φ x) : ℂ) = (φ x : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hφ x)]
            calc (w i * (starRingEnd ℂ) (w j)) * (φ x : ℂ)
                = (w i * (starRingEnd ℂ) (w j)) *
                    ((Real.sqrt (φ x) : ℂ) * (Real.sqrt (φ x) : ℂ)) := by rw [hrt]
              _ = _ := by ring
          rw [hsq]; exact star_mul_self_nonneg R
      have h0 := hb hmem
      rw [hpair_eq] at h0
      have hint_eq : ∫ x : unitInterval, (∑ i : Fin m, ∑ j : Fin m,
          ((Φ_C (rankOneHerMat w ⊗ₜ[ℝ] φ_sa) :
            CStarMatrix (Fin m) (Fin m) C(unitInterval, ℂ)) i j x) *
            evalLinftyMat m b x j i) ∂volume =
          ∫ x : unitInterval, (φ x : ℂ) *
            (∑ i : Fin m, ∑ j : Fin m, star (w i) * evalLinftyMat m b x i j * w j) ∂volume := by
        congr 1; ext x
        simp only [Φ_C, herSpaceEquivSelfAdjointMatrix_tmul, rankOneHerMat, φ_sa, Matrix.of_apply,
          ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hprod_int : Integrable (fun x : unitInterval ↦
          (φ x : ℂ) * (∑ i : Fin m, ∑ j : Fin m, star (w i) * evalLinftyMat m b x i j * w j))
          volume :=
        (memLp_one_iff_integrable.mpr (continuous_integrable_unitInterval
          (Complex.continuous_ofReal.comp φ.continuous))).integrable_mul hsum_mem
      rw [hint_eq, ← Complex.reCLM_apply,
        ← ContinuousLinearMap.integral_comp_comm _ hprod_int] at h0
      have hre_eq : (fun x : unitInterval ↦
          Complex.reCLM ((φ x : ℂ) * ∑ i : Fin m, ∑ j : Fin m,
            star (w i) * evalLinftyMat m b x i j * w j)) =
          fun x ↦ φ x * gw x := funext fun x ↦ by
        simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, gw]
      rwa [hre_eq] at h0
    filter_upwards [ae_all_iff.mpr hrat, evalLinftyMat_isSelfAdjoint m b] with x hx_rat hx_sa
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro z
    let F : (Fin m → ℂ) → ℝ := fun v ↦
      (∑ i : Fin m, ∑ j : Fin m, star (v i) * evalLinftyMat m b x i j * v j).re
    have hF_cont : Continuous F := by
      dsimp [F]
      fun_prop
    let ιC : (Fin m → ℚ × ℚ) → (Fin m → ℂ) := fun q i ↦ ((q i).1 : ℂ) + ((q i).2 : ℂ) * Complex.I
    have happrox : ∀ n : ℕ, ∀ i : Fin m, ∃ p : ℚ × ℚ,
        dist ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) (z i) < 1 / ((n : ℝ) + 1) := fun n i ↦ by
      have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨q₁, hq₁⟩ := Rat.denseRange_cast.exists_dist_lt (z i).re (half_pos hε)
      obtain ⟨q₂, hq₂⟩ := Rat.denseRange_cast.exists_dist_lt (z i).im (half_pos hε)
      refine ⟨(q₁, q₂), ?_⟩
      have hdiff : ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) - z i =
          (((q₁ : ℝ) - (z i).re : ℝ) : ℂ) + (((q₂ : ℝ) - (z i).im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      calc dist ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) (z i)
          = ‖((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) - z i‖ := dist_eq_norm _ _
        _ ≤ ‖(((q₁ : ℝ) - (z i).re : ℝ) : ℂ)‖ +
              ‖(((q₂ : ℝ) - (z i).im : ℝ) : ℂ) * Complex.I‖ := by
            rw [hdiff]; exact norm_add_le _ _
        _ = |(q₁ : ℝ) - (z i).re| + |(q₂ : ℝ) - (z i).im| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ = dist (z i).re (q₁ : ℝ) + dist (z i).im (q₂ : ℝ) := by
            rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (z i).re, abs_sub_comm (z i).im]
        _ < (1 / ((n : ℝ) + 1)) / 2 + (1 / ((n : ℝ) + 1)) / 2 := add_lt_add hq₁ hq₂
        _ = 1 / ((n : ℝ) + 1) := add_halves _
    choose qSeq hqSeq using happrox
    have hq_tendsto : Tendsto (fun n : ℕ ↦ ιC (qSeq n)) atTop (𝓝 z) := by
      rw [tendsto_pi_nhds]; intro i
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
      refine ⟨N₀, fun n hn ↦ ?_⟩
      have hle_n : 1 / ((n : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hn 1)
      exact lt_trans (lt_of_lt_of_le (hqSeq n i) hle_n) hN₀
    have hFz_re : 0 ≤ F z :=
      isClosed_Ici.mem_of_tendsto ((hF_cont.tendsto z).comp hq_tendsto)
        (Filter.Eventually.of_forall fun n ↦ hx_rat (qSeq n))
    have hFz_im :
        (∑ i : Fin m, ∑ j : Fin m, star (z i) * evalLinftyMat m b x i j * z j).im = 0 := by
      set S : ℂ := ∑ i : Fin m, ∑ j : Fin m, star (z i) * evalLinftyMat m b x i j * z j
      have hqf_sa : IsSelfAdjoint S := by
        simp only [S, IsSelfAdjoint]
        simp_rw [star_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hij : star (evalLinftyMat m b x j i) = evalLinftyMat m b x i j := by
          simpa [CStarMatrix.star_apply] using congrFun (congrFun hx_sa.star_eq i) j
        simp only [star_mul', star_star, hij]; ring
      have h1 : (star S).im = S.im := congrArg Complex.im hqf_sa.star_eq
      rw [Complex.star_def, Complex.conj_im] at h1
      linarith
    rw [Complex.nonneg_iff]; exact ⟨hFz_re, hFz_im.symm⟩
  have hdual_eq : unitIntervalOpSys.cone m =
      PointedCone.dual (matrixDualPairing unitIntervalIntegralPairing m).flip
        (linftyUnitIntervalOpSys.cone m :
          Set (HerSpace m (selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval))))) := by
    ext a; rw [PointedCone.mem_dual]
    refine ⟨fun ha b hb ↦ hnonneg_pair a ha b hb, fun ha ↦ ?_⟩
    change (0 : CStarMatrix (Fin m) (Fin m) C(unitInterval, ℂ)) ≤ Φ_C a
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro v
    let h : C(unitInterval, ℂ) := ∑ i : Fin m, ∑ j : Fin m,
      star (v i) * ((Φ_C a : CStarMatrix _ _ C(unitInterval, ℂ)) i j) * v j
    have him : ∀ x₀ : unitInterval, (h x₀).im = 0 := fun x₀ ↦ by
      have hqf_sa : IsSelfAdjoint (h x₀) := by
        simp only [h, ContinuousMap.sum_apply, ContinuousMap.mul_apply, ContinuousMap.star_apply,
          IsSelfAdjoint]
        simp_rw [star_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hij : star ((Φ_C a : CStarMatrix _ _ C(unitInterval, ℂ)) j i x₀) =
            (Φ_C a : CStarMatrix _ _ C(unitInterval, ℂ)) i j x₀ := by
          have h1 := congrFun (congrFun (Φ_C a).2.star_eq i) j
          simpa [CStarMatrix.star_apply] using congrFun (congrArg DFunLike.coe h1) x₀
        simp only [star_mul', star_star, hij]; ring
      have h1 := congrArg Complex.im hqf_sa.star_eq
      simp only [Complex.star_def, Complex.conj_im] at h1; linarith
    have hre : ∀ x₀ : unitInterval, 0 ≤ (h x₀).re := fun x₀ ↦ by
      by_contra hlt; push Not at hlt
      let w : Fin m → ℂ := fun i ↦ v i x₀
      let hw_cont : C(unitInterval, ℂ) :=
        ∑ i : Fin m, ∑ j : Fin m, star (ContinuousMap.const unitInterval (w i)) *
          ((Φ_C a : CStarMatrix _ _ C(unitInterval, ℂ)) i j) *
          ContinuousMap.const unitInterval (w j)
      have hw_x0 : hw_cont x₀ = h x₀ := by simp [hw_cont, h, w]
      have hlt_w : (hw_cont x₀).re < 0 := by rw [hw_x0]; exact hlt
      have hcont_w : Continuous fun x : unitInterval ↦ (hw_cont x).re :=
        Complex.continuous_re.comp hw_cont.continuous
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_w.continuousAt
        (-(hw_cont x₀).re / 2) (by linarith)
      let U : Set unitInterval := Metric.ball x₀ δ
      have hU_meas : MeasurableSet U := Metric.isOpen_ball.measurableSet
      have hU_pos : 0 < volume U :=
        Metric.isOpen_ball.measure_pos volume ⟨x₀, Metric.mem_ball_self hδ⟩
      let indU : Lp ℂ ⊤ (volume : Measure unitInterval) :=
        indicatorConstLp ⊤ hU_meas (measure_ne_top _ U) (1 : ℂ)
      let gU : selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval)) :=
        ⟨indU, by
          rw [selfAdjoint.mem_iff]; apply Lp.ext
          filter_upwards [Lp.coeFn_star indU,
            indicatorConstLp_coeFn (p := ⊤) (hs := hU_meas) (hμs := measure_ne_top _ U)
              (c := (1 : ℂ))] with x hx1 hx2
          rw [hx1, Pi.star_apply, hx2]; by_cases hxu : x ∈ U <;> simp [hxu]⟩
      let b : HerSpace m (selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval))) :=
        rankOneHerMat w ⊗ₜ[ℝ] gU
      have hb_mem : b ∈ linftyUnitIntervalOpSys.cone m := by
        change ∀ᵐ x ∂(volume : Measure unitInterval),
          (0 : CStarMatrix (Fin m) (Fin m) ℂ) ≤ evalLinftyMat m b x
        have hall : ∀ p : Fin m × Fin m, ∀ᵐ x ∂(volume : Measure unitInterval),
            (toLinftyMat m b p.1 p.2) x =
              ((rankOneHerMat w : Matrix (Fin m) (Fin m) ℂ) p.1 p.2) * indU x :=
          fun p ↦ toLinftyMat_tmul_ae m (rankOneHerMat w) gU p.1 p.2
        filter_upwards [(ae_ball_iff (Finset.univ : Finset (Fin m × Fin m)).countable_toSet).mpr
            fun p _ ↦ hall p,
          indicatorConstLp_coeFn (p := ⊤) (hs := hU_meas) (hμs := measure_ne_top _ U)
            (c := (1 : ℂ))] with x hx hxu
        by_cases hx_in : x ∈ U
        · have heq : evalLinftyMat m b x =
              CStarMatrix.ofMatrix (rankOneHerMat w : Matrix (Fin m) (Fin m) ℂ) := by
            ext i j
            simp only [evalLinftyMat, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
            rw [hx ⟨i, j⟩ (Finset.mem_univ _), hxu, Set.indicator_of_mem hx_in, mul_one]
          rw [heq]; exact rankOneHerMat_nonneg w
        · have heq : evalLinftyMat m b x = 0 := by
            ext i j
            simp only [evalLinftyMat, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
              CStarMatrix.zero_apply]
            rw [hx ⟨i, j⟩ (Finset.mem_univ _), hxu, Set.indicator_of_notMem hx_in, mul_zero]
          rw [heq]
      have h0 := ha hb_mem
      rw [LinearMap.flip_apply, hpair_eq] at h0
      have hint_eq : ∫ x : unitInterval, (∑ i : Fin m, ∑ j : Fin m,
          ((Φ_C a : CStarMatrix (Fin m) (Fin m) C(unitInterval, ℂ)) i j x) *
            evalLinftyMat m b x j i) ∂volume =
          ∫ x in U, ∑ i : Fin m, ∑ j : Fin m,
            star (w i) * ((Φ_C a : CStarMatrix _ _ C(unitInterval, ℂ)) i j x) * w j ∂volume := by
        rw [← integral_indicator hU_meas]; refine integral_congr_ae ?_
        have hall : ∀ p : Fin m × Fin m, ∀ᵐ x ∂(volume : Measure unitInterval),
            (toLinftyMat m b p.2 p.1) x =
              ((rankOneHerMat w : Matrix (Fin m) (Fin m) ℂ) p.2 p.1) * indU x :=
          fun p ↦ toLinftyMat_tmul_ae m (rankOneHerMat w) gU p.2 p.1
        filter_upwards [(ae_ball_iff (Finset.univ : Finset (Fin m × Fin m)).countable_toSet).mpr
            fun p _ ↦ hall p,
          indicatorConstLp_coeFn (p := ⊤) (hs := hU_meas) (hμs := measure_ne_top _ U)
            (c := (1 : ℂ))] with x hx hxu
        by_cases hx_in : x ∈ U
        · simp only [evalLinftyMat, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
            Set.indicator_of_mem hx_in]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hx ⟨i, j⟩ (Finset.mem_univ _), hxu, Set.indicator_of_mem hx_in]
          simp only [rankOneHerMat, Matrix.of_apply, mul_one]
          ring
        · simp only [Set.indicator_of_notMem hx_in]
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          simp only [evalLinftyMat, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
          rw [hx ⟨i, j⟩ (Finset.mem_univ _), hxu, Set.indicator_of_notMem hx_in, mul_zero,
            mul_zero]
      have hint_eq' : ∫ x in U, (∑ i : Fin m, ∑ j : Fin m,
          star (w i) * ((Φ_C a : CStarMatrix _ _ C(unitInterval, ℂ)) i j x) * w j) ∂volume =
          ∫ x in U, hw_cont x ∂volume := by
        congr 1; ext x; simp [hw_cont]
      have hint_w : Integrable (fun x : unitInterval ↦ hw_cont x) (volume.restrict U) :=
        (continuous_integrable_unitInterval hw_cont.continuous).integrableOn
      rw [hint_eq, hint_eq', ← Complex.reCLM_apply,
        ← ContinuousLinearMap.integral_comp_comm _ hint_w] at h0
      have hint_w_re :
          Integrable (fun x : unitInterval ↦ Complex.reCLM (hw_cont x)) (volume.restrict U) :=
        (continuous_integrable_unitInterval hcont_w).integrableOn
      have hle_const : ∫ x in U, Complex.reCLM (hw_cont x) ∂volume ≤
          ∫ _ in U, ((hw_cont x₀).re / 2) ∂volume := by
        refine integral_mono_ae hint_w_re (integrable_const _) ?_
        filter_upwards [ae_restrict_mem hU_meas] with x hxU
        have hd1 := hball hxU
        rw [Real.dist_eq, abs_lt] at hd1
        change (hw_cont x).re ≤ (hw_cont x₀).re / 2
        linarith [hd1.2]
      have hconst_neg : ∫ _ in U, ((hw_cont x₀).re / 2) ∂volume < 0 := by
        rw [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ]
        exact mul_neg_of_pos_of_neg (ENNReal.toReal_pos hU_pos.ne' (measure_ne_top _ U))
          (by linarith [hlt_w])
      linarith
    rw [ContinuousMap.le_def]; intro x₀
    rw [ContinuousMap.coe_zero, Pi.zero_apply, Complex.nonneg_iff]
    exact ⟨hre x₀, (him x₀).symm⟩
  exact ⟨hcone_eq, hdual_eq⟩

private lemma norm_continuousUnitInterval_le_iff (f : selfAdjoint C(unitInterval, ℂ)) (r : ℝ)
    (hr : 0 ≤ r) :
    ‖(f : C(unitInterval, ℂ))‖ ≤ r ↔
      herUnit 1 (r • unitIntervalOpSys.unit - f) ∈ unitIntervalOpSys.cone 1 ∧
      herUnit 1 (r • unitIntervalOpSys.unit + f) ∈ unitIntervalOpSys.cone 1 := by
  have hcone1 : ∀ g : selfAdjoint C(unitInterval, ℂ),
      herUnit 1 g ∈ unitIntervalOpSys.cone 1 ↔
        (0 : C(unitInterval, ℂ)) ≤ (g : C(unitInterval, ℂ)) := fun g ↦ by
    change (0 : CStarMatrix (Fin 1) (Fin 1) C(unitInterval, ℂ)) ≤
      (herSpaceEquivSelfAdjointMatrix 1 C(unitInterval, ℂ) (herUnit 1 g) :
        CStarMatrix (Fin 1) (Fin 1) C(unitInterval, ℂ)) ↔ _
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    refine ⟨fun h ↦ by simpa [herUnit_def, herSpaceEquivSelfAdjointMatrix_tmul] using h (fun _ ↦ 1),
      fun hg v ↦ ?_⟩
    have hrew : ∑ i : Fin 1, ∑ j : Fin 1, star (v i) *
        ((herSpaceEquivSelfAdjointMatrix 1 C(unitInterval, ℂ) (herUnit 1 g) :
          CStarMatrix (Fin 1) (Fin 1) C(unitInterval, ℂ)) i j) * v j =
        star (v 0) * (g : C(unitInterval, ℂ)) * v 0 := by
      simp [herUnit_def, herSpaceEquivSelfAdjointMatrix_tmul]
    rw [hrew]; exact star_left_conjugate_nonneg hg (v 0)
  rw [hcone1, hcone1]
  simp only [AddSubgroup.coe_sub, AddSubgroup.coe_add, selfAdjoint.val_smul, unitIntervalOpSys,
    cstarOpSys_unit, sub_nonneg]
  have him : ∀ x : unitInterval, ((f : C(unitInterval, ℂ)) x).im = 0 := fun x ↦ by
    have h1 := congrArg Complex.im (congrFun (congrArg DFunLike.coe f.2.star_eq) x)
    simp only [ContinuousMap.star_apply, Complex.star_def, Complex.conj_im] at h1; linarith
  have hnorm_pt : ∀ x : unitInterval,
      ‖(f : C(unitInterval, ℂ)) x‖ = |((f : C(unitInterval, ℂ)) x).re| := fun x ↦ by
    conv_lhs => rw [← Complex.re_add_im ((f : C(unitInterval, ℂ)) x)]
    rw [him x, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs]
  rw [(f : C(unitInterval, ℂ)).norm_le hr, ContinuousMap.le_def, ContinuousMap.le_def]
  refine ⟨fun hle ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩, fun ⟨h1, h2⟩ x ↦ ?_⟩
  · have hx := hle x
    rw [hnorm_pt x, abs_le] at hx
    rw [ContinuousMap.smul_apply, ContinuousMap.one_apply, Complex.real_smul, mul_one,
      Complex.le_def, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hx.2, him x⟩
  · have hx := hle x
    rw [hnorm_pt x, abs_le] at hx
    rw [ContinuousMap.coe_zero, Pi.zero_apply, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, ContinuousMap.one_apply, Complex.real_smul, mul_one,
      Complex.nonneg_iff, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
      him x, add_zero]
    exact ⟨by linarith [hx.1], rfl⟩
  · have hx1 := h1 x; have hx2 := h2 x
    rw [ContinuousMap.smul_apply, ContinuousMap.one_apply, Complex.real_smul, mul_one,
      Complex.le_def, Complex.ofReal_re] at hx1
    rw [ContinuousMap.coe_zero, Pi.zero_apply, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, ContinuousMap.one_apply, Complex.real_smul, mul_one,
      Complex.nonneg_iff, Complex.add_re, Complex.ofReal_re] at hx2
    rw [hnorm_pt x, abs_le]; exact ⟨by linarith [hx2.1], hx1.1⟩

private lemma norm_linftyUnitInterval_le_iff
    (g : selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval))) (r : ℝ) (hr : 0 ≤ r) :
    ‖g.1‖ ≤ r ↔
      herUnit 1 (r • linftyUnitIntervalOpSys.unit - g) ∈ linftyUnitIntervalOpSys.cone 1 ∧
      herUnit 1 (r • linftyUnitIntervalOpSys.unit + g) ∈ linftyUnitIntervalOpSys.cone 1 := by
  have hcone1 : ∀ z : selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval)),
      herUnit 1 z ∈ linftyUnitIntervalOpSys.cone 1 ↔
        ∀ᵐ x ∂(volume : Measure unitInterval), 0 ≤ (z.1 x).re := fun z ↦ by
    change (∀ᵐ x ∂(volume : Measure unitInterval),
      (0 : CStarMatrix (Fin 1) (Fin 1) ℂ) ≤ evalLinftyMat 1 (herUnit 1 z) x) ↔ _
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · filter_upwards [hz] with x hx
      have h0 := (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hx) (fun _ ↦ 1)
      simp only [evalLinftyMat, CStarMatrix.ofMatrix_apply, Matrix.of_apply, herUnit_def,
        toLinftyMat, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        selfAdjoint.val_one, Matrix.one_apply, ↓reduceIte, one_smul, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, star_one, one_mul, mul_one,
        Complex.nonneg_iff] at h0
      exact h0.1
    · filter_upwards [hz, Lp.coeFn_star z.1] with x hxr hxs
      rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro v
      have him : (z.1 x).im = 0 := by
        have h1 := congrArg Complex.im (by rw [← Pi.star_apply, ← hxs, z.2.star_eq] :
          star (z.1 x) = z.1 x)
        simp only [Complex.star_def, Complex.conj_im] at h1; linarith
      have hval : (z.1 x) = ((z.1 x).re : ℂ) := Complex.ext rfl him
      simp only [evalLinftyMat, CStarMatrix.ofMatrix_apply, Matrix.of_apply, herUnit_def,
        toLinftyMat, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        selfAdjoint.val_one, Matrix.one_apply, ↓reduceIte, one_smul, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      have hmul : star (v 0) * ((z.1 x).re : ℂ) * v 0 =
          (((‖v 0‖ ^ 2 * (z.1 x).re : ℝ)) : ℂ) := by
        calc star (v 0) * ((z.1 x).re : ℂ) * v 0
            = (star (v 0) * v 0) * ((z.1 x).re : ℂ) := by ring
          _ = ((‖v 0‖ ^ 2 : ℝ) : ℂ) * ((z.1 x).re : ℂ) := by
              rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
          _ = (((‖v 0‖ ^ 2 * (z.1 x).re : ℝ)) : ℂ) := (Complex.ofReal_mul _ _).symm
      rw [hval, hmul, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨mul_nonneg (sq_nonneg _) hxr, rfl⟩
  have hnorm_iff_ae : ‖g.1‖ ≤ r ↔
      ∀ᵐ x ∂(volume : Measure unitInterval), ‖g.1 x‖ ≤ r :=
    ⟨fun hle ↦ (Lp.ae_norm_le_norm_top g.1).mono fun _ hx ↦ hx.trans hle,
      Lp.norm_top_le_of_ae_bound hr⟩
  rw [hcone1, hcone1, hnorm_iff_ae]
  have hsub_ae : ∀ᵐ x ∂(volume : Measure unitInterval),
      ((r • linftyUnitIntervalOpSys.unit - g).1 x).re = r - (g.1 x).re := by
    filter_upwards [Lp.coeFn_sub (r • (lpUnit volume).1) g.1,
      Lp.coeFn_smul r (lpUnit volume).1,
      ContinuousMap.coeFn_toLp (p := ⊤) (μ := (volume : Measure unitInterval)) (𝕜 := ℂ)
        (1 : C(unitInterval, ℂ))]
      with x hsub hsmul h1u
    change ((r • (lpUnit volume).1 - g.1) x).re = r - (g.1 x).re
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, Complex.real_smul]
    change ((r : ℂ) * (ContinuousMap.toLp ⊤ (volume : Measure unitInterval) ℂ 1) x -
      g.1 x).re = r - (g.1 x).re
    rw [h1u]; simp
  have hadd_ae : ∀ᵐ x ∂(volume : Measure unitInterval),
      ((r • linftyUnitIntervalOpSys.unit + g).1 x).re = r + (g.1 x).re := by
    filter_upwards [Lp.coeFn_add (r • (lpUnit volume).1) g.1,
      Lp.coeFn_smul r (lpUnit volume).1,
      ContinuousMap.coeFn_toLp (p := ⊤) (μ := (volume : Measure unitInterval)) (𝕜 := ℂ)
        (1 : C(unitInterval, ℂ))]
      with x hadd hsmul h1u
    change ((r • (lpUnit volume).1 + g.1) x).re = r + (g.1 x).re
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, Complex.real_smul]
    change ((r : ℂ) * (ContinuousMap.toLp ⊤ (volume : Measure unitInterval) ℂ 1) x +
      g.1 x).re = r + (g.1 x).re
    rw [h1u]; simp
  refine ⟨fun hle ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · filter_upwards [hle, hsub_ae] with x hnx hsub
    linarith [(Complex.re_le_norm _).trans hnx]
  · filter_upwards [hle, hadd_ae] with x hnx hadd
    have hre_ge : -r ≤ (g.1 x).re :=
      (neg_le_neg ((Complex.abs_re_le_norm (g.1 x)).trans hnx)).trans (neg_abs_le (g.1 x).re)
    linarith
  · filter_upwards [h1, h2, hsub_ae, hadd_ae, Lp.coeFn_star g.1]
      with x h1x h2x hsub hadd hxs
    have him : (g.1 x).im = 0 := by
      have h_im := congrArg Complex.im (by rw [← Pi.star_apply, ← hxs, g.2.star_eq] :
        star (g.1 x) = g.1 x)
      simp only [Complex.star_def, Complex.conj_im] at h_im; linarith
    have hnorm_eq : ‖g.1 x‖ = |(g.1 x).re| := by
      conv_lhs => rw [← Complex.re_add_im (g.1 x)]
      rw [him, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, abs_le]; constructor <;> linarith

/-- **Section 3.6 (non-isomorphism, lines 830–836)**: `C([0, 1], ℂ)` and `L^∞([0, 1], λ)` are not
unital completely order isomorphic, since `C([0, 1], ℂ)_sa` is separable while `L^∞([0, 1], λ)_sa`
is non-separable. -/
theorem not_exists_completeOrderIso_continuousUnitInterval_linftyUnitInterval :
    ¬ ∃ φ : selfAdjoint C(unitInterval, ℂ) ≃ₗ[ℝ]
        selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval)),
      unitIntervalOpSys.IsCompleteOrderIso linftyUnitIntervalOpSys φ := by
  rintro ⟨φ, hφ⟩
  have hnorm_eq : ∀ f : selfAdjoint C(unitInterval, ℂ),
      ‖(φ f).1‖ = ‖(f : C(unitInterval, ℂ))‖ := fun f ↦ by
    have hcone_iff : ∀ g : selfAdjoint C(unitInterval, ℂ),
        herUnit 1 g ∈ unitIntervalOpSys.cone 1 ↔
          herUnit 1 (φ g) ∈ linftyUnitIntervalOpSys.cone 1 := fun g ↦ by
      refine ⟨fun hg ↦ hφ.2.1 1 (Submodule.mem_map.mpr ⟨herUnit 1 g, hg, ?_⟩),
        fun hg ↦ hφ.2.2 1 (Submodule.mem_map.mpr ⟨herUnit 1 (φ g), hg, ?_⟩)⟩
      · change ampMap 1 φ.toLinearMap (1 ⊗ₜ[ℝ] g) = 1 ⊗ₜ[ℝ] φ g
        rw [ampMap_tmul]; rfl
      · change ampMap 1 φ.symm.toLinearMap (1 ⊗ₜ[ℝ] φ g) = 1 ⊗ₜ[ℝ] g
        rw [ampMap_tmul]; simp
    have hiff : ∀ r : ℝ, 0 ≤ r →
        (‖(f : C(unitInterval, ℂ))‖ ≤ r ↔ ‖(φ f).1‖ ≤ r) := fun r hr ↦ by
      rw [norm_continuousUnitInterval_le_iff f r hr, norm_linftyUnitInterval_le_iff (φ f) r hr,
        hcone_iff (r • unitIntervalOpSys.unit - f), hcone_iff (r • unitIntervalOpSys.unit + f)]
      simp only [map_sub, map_add, map_smul, show φ unitIntervalOpSys.unit =
        linftyUnitIntervalOpSys.unit from hφ.1]
    exact le_antisymm ((hiff _ (norm_nonneg _)).mp le_rfl) ((hiff _ (norm_nonneg _)).mpr le_rfl)
  have hisom : Isometry (fun f : selfAdjoint C(unitInterval, ℂ) ↦ φ f) := by
    rw [isometry_iff_dist_eq]; intro f₁ f₂
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, ← AddSubgroup.coe_sub,
      ← AddSubgroup.coe_sub, ← map_sub]
    exact hnorm_eq (f₁ - f₂)
  have hsep_C : TopologicalSpace.SeparableSpace (selfAdjoint C(unitInterval, ℂ)) := by
    let projSA : C(unitInterval, ℂ) → selfAdjoint C(unitInterval, ℂ) := fun f ↦
      ⟨(2⁻¹ : ℝ) • (f + star f), by
        rw [selfAdjoint.mem_iff, star_smul, star_add, star_star, star_trivial, add_comm]⟩
    have hcont0 : Continuous (fun f : C(unitInterval, ℂ) ↦ (2⁻¹ : ℝ) • (f + star f)) :=
      (continuous_id.add continuous_star).const_smul (2⁻¹ : ℝ)
    have hcont : Continuous projSA := Continuous.subtype_mk hcont0 _
    have hsurj : Function.Surjective projSA := fun x ↦
      ⟨x.1, Subtype.ext <| by
        dsimp [projSA]; rw [x.2.star_eq, ← two_smul ℝ x.1, smul_smul]; norm_num⟩
    exact hsurj.denseRange.separableSpace hcont
  have hsep_L : TopologicalSpace.SeparableSpace
      (selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval))) :=
    φ.surjective.denseRange.separableSpace hisom.continuous
  let χ : unitInterval → selfAdjoint (Lp ℂ ⊤ (volume : Measure unitInterval)) := fun t ↦
    ⟨indicatorConstLp ⊤ measurableSet_Iic (measure_ne_top _ (Set.Iic t)) (1 : ℂ), by
      rw [selfAdjoint.mem_iff]; apply Lp.ext
      filter_upwards [Lp.coeFn_star (indicatorConstLp ⊤ measurableSet_Iic
          (measure_ne_top _ (Set.Iic t)) (1 : ℂ)),
        indicatorConstLp_coeFn (p := ⊤) (hs := measurableSet_Iic)
          (hμs := measure_ne_top _ (Set.Iic t)) (c := (1 : ℂ))] with x hx1 hx2
      rw [hx1, Pi.star_apply, hx2]; by_cases hxt : x ∈ Set.Iic t <;> simp [hxt]⟩
  have hpair_sep : Pairwise fun s t : unitInterval ↦ 1 ≤ dist (χ s) (χ t) := by
    intro s t hst
    suffices hlt : ∀ a b : unitInterval, a < b → 1 ≤ dist (χ a) (χ b) by
      rcases lt_trichotomy s t with h | rfl | h
      · exact hlt s t h
      · exact absurd rfl hst
      · rw [dist_comm]; exact hlt t s h
    intro a b hab
    rw [Subtype.dist_eq, dist_eq_norm]
    by_contra hlt1; push Not at hlt1
    have hvol_pos : 0 < volume (Set.Ioc a b) := by
      rw [unitInterval.volume_Ioc, ENNReal.ofReal_pos]; exact sub_pos.mpr hab
    have : NeBot (ae (volume.restrict (Set.Ioc a b))) :=
      ae_neBot.mpr (by simpa [Measure.restrict_apply_univ] using hvol_pos.ne')
    have hev : ∀ᵐ x ∂volume.restrict (Set.Ioc a b),
        x ∈ Set.Ioc a b ∧
        ‖((χ a).1 - (χ b).1) x‖ ≤ ‖(χ a).1 - (χ b).1‖ ∧
        ((χ a).1 - (χ b).1) x = (χ a).1 x - (χ b).1 x ∧
        (χ a).1 x = (Set.Iic a).indicator (fun _ ↦ (1 : ℂ)) x ∧
        (χ b).1 x = (Set.Iic b).indicator (fun _ ↦ (1 : ℂ)) x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (Lp.ae_norm_le_norm_top ((χ a).1 - (χ b).1)),
        ae_restrict_of_ae (Lp.coeFn_sub (χ a).1 (χ b).1),
        ae_restrict_of_ae (indicatorConstLp_coeFn (p := ⊤) (hs := measurableSet_Iic)
          (hμs := measure_ne_top _ (Set.Iic a)) (c := (1 : ℂ))),
        ae_restrict_of_ae (indicatorConstLp_coeFn (p := ⊤) (hs := measurableSet_Iic)
          (hμs := measure_ne_top _ (Set.Iic b)) (c := (1 : ℂ)))] with x h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨x, hx_ioc, hnx, hsub, hxa, hxb⟩ := hev.exists
    rw [hsub, hxa, hxb, Set.indicator_of_notMem (not_le.mpr hx_ioc.1),
      Set.indicator_of_mem hx_ioc.2, zero_sub, norm_neg, norm_one] at hnx
    linarith
  obtain ⟨D, hD_count, hD_dense⟩ := hsep_L.exists_countable_dense
  have hinj : ∀ t : unitInterval, ∃ d ∈ D, dist (χ t) d < 1 / 2 := fun t ↦
    Metric.mem_closure_iff.mp (hD_dense (χ t)) (1 / 2) (by norm_num)
  choose f hfD hfd using hinj
  have hf_inj : Function.Injective f := by
    intro s t hst; by_contra hne
    have h1 := hpair_sep hne
    have h2 : dist (χ s) (χ t) ≤ dist (χ s) (f s) + dist (f t) (χ t) := by
      rw [← hst]; exact dist_triangle (χ s) (f s) (χ t)
    rw [dist_comm (f t) (χ t)] at h2
    linarith [hfd s, hfd t]
  have hU_count : (Set.univ : Set unitInterval).Countable :=
    (hD_count.preimage hf_inj).mono fun t _ ↦ hfD t
  have hvol0 : (volume : Measure unitInterval) Set.univ = 0 :=
    hU_count.measure_zero (volume : Measure unitInterval)
  exact one_ne_zero (measure_univ.symm.trans hvol0)

end NonUniquenessOfDual

end Papers.arxiv_2608_16395
