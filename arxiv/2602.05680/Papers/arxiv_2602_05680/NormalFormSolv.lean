module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Bridges, David J. B. Lloyd,
   Daniel J. Ratliff, Patrick Sprenger, "Heteroclinic connections between finite-amplitude
   periodic orbits emerging from a codimension two singularity", arXiv:2602.05680,
   https://arxiv.org/abs/2602.05680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2602_05680.ActionDerivatives
public import Papers.arxiv_2602_05680.FloquetJordan
public import Papers.arxiv_2602_05680.NormalForm
public import Papers.arxiv_2602_05680.PeriodicOrbits
public import Papers.arxiv_2602_05680.PrimaryODE

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unconditional `O(ε⁴)` `Solv` Orthogonality (Appendix B, `(B-3)`)

Proves that every component of the `O(ε⁴)` remainder `normalFormSolv` (`Solv` in `(B-3)`) is
automatically orthogonal to `û_z` under `periodicInnerProd` for every smooth periodic solution
family of `(3.2)` satisfying `L(0) ξ₃ = rhs_{ξ₃}`, `xi3DerivResidual = 0`, and
`L(0) ξ₄ = xi4Forcing`, **without** requiring `A_k = 0` or `A_{kk} = 0`:
1. `periodicInnerProd_uz_solvQ1Sq_eq_zero`: `⟪û_z, solvQ1Sq⟫ = 0` (`q_X^2` term).
2. `periodicInnerProd_uz_solvQQ2_eq_zero`: `⟪û_z, solvQQ2⟫ = 0` (`q q_{XX}` term).
3. `periodicInnerProd_uz_normalFormSolv_eq_zero`: `⟪û_z, normalFormSolv⟫ = 0` (`Solv` total).

All results are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_05680

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

section SolvOrthogonality

private lemma ii_prod_nf {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    IntervalIntegrable (fun z ↦ f z * g z) volume 0 (2 * Real.pi) :=
  (hf.mul hg).intervalIntegrable _ _

private lemma ii_const_prod_nf {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (c : ℝ) :
    IntervalIntegrable (fun z ↦ f z * (c * g z)) volume 0 (2 * Real.pi) :=
  (hf.mul (continuous_const.mul hg)).intervalIntegrable _ _

private lemma ii_left_const_nf {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (c : ℝ) :
    IntervalIntegrable (fun z ↦ (c * f z) * g z) volume 0 (2 * Real.pi) :=
  ((continuous_const.mul hf).mul hg).intervalIntegrable _ _

private lemma ii_mul_add_nf {a b c : ℝ → ℝ}
    (hab : IntervalIntegrable (fun z ↦ a z * b z) volume 0 (2 * Real.pi))
    (hac : IntervalIntegrable (fun z ↦ a z * c z) volume 0 (2 * Real.pi)) :
    IntervalIntegrable (fun z ↦ a z * (b z + c z)) volume 0 (2 * Real.pi) := by
  rw [show (fun z ↦ a z * (b z + c z)) = fun z ↦ a z * b z + a z * c z from
    funext fun z ↦ mul_add _ _ _]
  exact hab.add hac

private lemma ii_add_mul_nf {a b c : ℝ → ℝ}
    (hac : IntervalIntegrable (fun z ↦ a z * c z) volume 0 (2 * Real.pi))
    (hbc : IntervalIntegrable (fun z ↦ b z * c z) volume 0 (2 * Real.pi)) :
    IntervalIntegrable (fun z ↦ (a z + b z) * c z) volume 0 (2 * Real.pi) := by
  rw [show (fun z ↦ (a z + b z) * c z) = fun z ↦ a z * c z + b z * c z from
    funext fun z ↦ add_mul _ _ _]
  exact hac.add hbc

private lemma continuous_V_comp_nf {V' V'' : ℝ → ℝ} {I : Set ℝ} {k₀ : ℝ} (hk : k₀ ∈ I)
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV : ∀ y, HasDerivAt V' (V'' y) y) :
    Continuous fun z ↦ V' (û k₀ z) :=
  (continuous_iff_continuousAt.2 fun y ↦ (hV y).continuousAt).comp
    (contDiff_slice_fst hk hu).continuous

private lemma familyMixedDeriv_deriv_iteratedDeriv_solv {n m r : ℕ} (û : ℝ → ℝ → ℝ)
    (k z : ℝ) :
    iteratedDeriv r (familyMixedDeriv û n m k) z = familyMixedDeriv û n (m + r) k z := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ',
      show deriv (familyMixedDeriv û n m k) = familyMixedDeriv û n (m + 1) k from
        funext fun w ↦ (familyMixedDeriv_succ_snd û n m k w).symm,
      ih, show m + 1 + r = m + (r + 1) by omega]

private lemma periodicInnerProd_iteratedDeriv3_right_nf {f g : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hg : Function.Periodic g (2 * Real.pi))
    (hf3 : ContDiff ℝ 3 f) (hg3 : ContDiff ℝ 3 g) :
    periodicInnerProd f (iteratedDeriv 3 g) = -periodicInnerProd (iteratedDeriv 3 f) g := by
  linarith [periodicInnerProd_iteratedDeriv3_left hf hg hf3 hg3]

private lemma periodicInnerProd_uz_xi3Forcing_sum {σ k₀ : ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hk : k₀ ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi)) :
    periodicInnerProd (familyMixedDeriv û 2 0 k₀) (xi3Forcing σ k₀ û) +
      periodicInnerProd (familyMixedDeriv û 1 0 k₀) (xi3ForcingParamDeriv σ k₀ û) +
      6 * k₀ ^ 2 * periodicInnerProd (familyMixedDeriv û 0 1 k₀) (familyMixedDeriv û 2 2 k₀) +
      σ * periodicInnerProd (familyMixedDeriv û 0 1 k₀) (familyMixedDeriv û 2 0 k₀) +
      12 * k₀ * periodicInnerProd (familyMixedDeriv û 0 1 k₀) (familyMixedDeriv û 1 2 k₀) = 0 := by
  let sl (n m : ℕ) := contDiff_familyMixedDeriv_slice hI hk (hu.of_le (by simp))
    (r := 1) (n := n) (m := m) le_rfl
  let c (n m : ℕ) := (sl n m).continuous
  have ibp_sym : ∀ {n₁ m₁ n₂ m₂ : ℕ},
      periodicInnerProd (familyMixedDeriv û n₁ m₁ k₀) (familyMixedDeriv û n₂ (m₂ + 1) k₀) =
        -periodicInnerProd (familyMixedDeriv û n₁ (m₁ + 1) k₀) (familyMixedDeriv û n₂ m₂ k₀) :=
    fun {n₁ m₁ n₂ m₂} ↦ periodicInnerProd_familyMixedDeriv_deriv_right
      (N := max (n₁ + m₁ + 1) (n₂ + m₂ + 1)) hI hk (hu.of_le (by simp)) hper
      (le_max_left _ _) (le_max_right _ _)
  have h1 : periodicInnerProd (familyMixedDeriv û 2 0 k₀) (xi3Forcing σ k₀ û) =
      -(4 * k₀ ^ 3 * periodicInnerProd (familyMixedDeriv û 2 0 k₀) (familyMixedDeriv û 1 3 k₀) +
        6 * k₀ ^ 2 * periodicInnerProd (familyMixedDeriv û 2 0 k₀) (familyMixedDeriv û 0 3 k₀) +
        2 * σ * k₀ * periodicInnerProd (familyMixedDeriv û 2 0 k₀) (familyMixedDeriv û 1 1 k₀) +
        σ * periodicInnerProd (familyMixedDeriv û 2 0 k₀) (familyMixedDeriv û 0 1 k₀)) := by
    have i1 := ii_const_prod_nf (c 2 0) (c 1 3) (4 * k₀ ^ 3)
    have i2 := ii_const_prod_nf (c 2 0) (c 0 3) (6 * k₀ ^ 2)
    have i3 := ii_const_prod_nf (c 2 0) (c 1 1) (2 * σ * k₀)
    have i4 := ii_const_prod_nf (c 2 0) (c 0 1) σ
    rw [xi3Forcing_def, periodicInnerProd_neg_right]
    rw [show (fun z ↦ 4 * k₀ ^ 3 * familyMixedDeriv û 1 3 k₀ z +
        6 * k₀ ^ 2 * familyMixedDeriv û 0 3 k₀ z +
        2 * σ * k₀ * familyMixedDeriv û 1 1 k₀ z +
        σ * familyMixedDeriv û 0 1 k₀ z) = fun z ↦
        ((4 * k₀ ^ 3 * familyMixedDeriv û 1 3 k₀ z +
          6 * k₀ ^ 2 * familyMixedDeriv û 0 3 k₀ z) +
          2 * σ * k₀ * familyMixedDeriv û 1 1 k₀ z) +
          σ * familyMixedDeriv û 0 1 k₀ z from funext fun z ↦ by ring,
      periodicInnerProd_add_right (ii_mul_add_nf (ii_mul_add_nf i1 i2) i3) i4,
      periodicInnerProd_add_right (ii_mul_add_nf i1 i2) i3,
      periodicInnerProd_add_right i1 i2,
      periodicInnerProd_smul_right, periodicInnerProd_smul_right,
      periodicInnerProd_smul_right, periodicInnerProd_smul_right]
  have h2 : periodicInnerProd (familyMixedDeriv û 1 0 k₀) (xi3ForcingParamDeriv σ k₀ û) =
      -(4 * k₀ ^ 3 * periodicInnerProd (familyMixedDeriv û 1 0 k₀) (familyMixedDeriv û 2 3 k₀) +
        18 * k₀ ^ 2 * periodicInnerProd (familyMixedDeriv û 1 0 k₀) (familyMixedDeriv û 1 3 k₀) +
        12 * k₀ * periodicInnerProd (familyMixedDeriv û 1 0 k₀) (familyMixedDeriv û 0 3 k₀) +
        2 * σ * k₀ * periodicInnerProd (familyMixedDeriv û 1 0 k₀) (familyMixedDeriv û 2 1 k₀) +
        3 * σ * periodicInnerProd (familyMixedDeriv û 1 0 k₀) (familyMixedDeriv û 1 1 k₀)) := by
    have i1 := ii_const_prod_nf (c 1 0) (c 2 3) (4 * k₀ ^ 3)
    have i2 := ii_const_prod_nf (c 1 0) (c 1 3) (18 * k₀ ^ 2)
    have i3 := ii_const_prod_nf (c 1 0) (c 0 3) (12 * k₀)
    have i4 := ii_const_prod_nf (c 1 0) (c 2 1) (2 * σ * k₀)
    have i5 := ii_const_prod_nf (c 1 0) (c 1 1) (3 * σ)
    rw [xi3ForcingParamDeriv_def, periodicInnerProd_neg_right]
    rw [show (fun z ↦ 4 * k₀ ^ 3 * familyMixedDeriv û 2 3 k₀ z +
        18 * k₀ ^ 2 * familyMixedDeriv û 1 3 k₀ z +
        12 * k₀ * familyMixedDeriv û 0 3 k₀ z +
        2 * σ * k₀ * familyMixedDeriv û 2 1 k₀ z +
        3 * σ * familyMixedDeriv û 1 1 k₀ z) = fun z ↦
        (((4 * k₀ ^ 3 * familyMixedDeriv û 2 3 k₀ z +
          18 * k₀ ^ 2 * familyMixedDeriv û 1 3 k₀ z) +
          12 * k₀ * familyMixedDeriv û 0 3 k₀ z) +
          2 * σ * k₀ * familyMixedDeriv û 2 1 k₀ z) +
          3 * σ * familyMixedDeriv û 1 1 k₀ z from funext fun z ↦ by ring,
      periodicInnerProd_add_right (ii_mul_add_nf (ii_mul_add_nf (ii_mul_add_nf i1 i2) i3) i4) i5,
      periodicInnerProd_add_right (ii_mul_add_nf (ii_mul_add_nf i1 i2) i3) i4,
      periodicInnerProd_add_right (ii_mul_add_nf i1 i2) i3,
      periodicInnerProd_add_right i1 i2,
      periodicInnerProd_smul_right, periodicInnerProd_smul_right, periodicInnerProd_smul_right,
      periodicInnerProd_smul_right, periodicInnerProd_smul_right]
  have e20_13 : periodicInnerProd (familyMixedDeriv û 2 0 k₀) (familyMixedDeriv û 1 3 k₀) =
      -periodicInnerProd (familyMixedDeriv û 2 1 k₀) (familyMixedDeriv û 1 2 k₀) := ibp_sym
  have e10_23 : periodicInnerProd (familyMixedDeriv û 1 0 k₀) (familyMixedDeriv û 2 3 k₀) =
      periodicInnerProd (familyMixedDeriv û 2 1 k₀) (familyMixedDeriv û 1 2 k₀) := by
    rw [ibp_sym (n₁ := 1) (m₁ := 0) (n₂ := 2) (m₂ := 2),
      ibp_sym (n₁ := 1) (m₁ := 1) (n₂ := 2) (m₂ := 1), neg_neg,
      periodicInnerProd_comm]
  have e20_03 : periodicInnerProd (familyMixedDeriv û 2 0 k₀) (familyMixedDeriv û 0 3 k₀) =
      periodicInnerProd (familyMixedDeriv û 0 1 k₀) (familyMixedDeriv û 2 2 k₀) := by
    rw [ibp_sym (n₁ := 2) (m₁ := 0) (n₂ := 0) (m₂ := 2),
      ibp_sym (n₁ := 2) (m₁ := 1) (n₂ := 0) (m₂ := 1), neg_neg,
      periodicInnerProd_comm]
  have e10_13 : periodicInnerProd (familyMixedDeriv û 1 0 k₀) (familyMixedDeriv û 1 3 k₀) = 0 := by
    rw [ibp_sym (n₁ := 1) (m₁ := 0) (n₂ := 1) (m₂ := 2)]
    have h0 := periodicInnerProd_self_deriv_eq_zero (familyMixedDeriv_periodic hI hper 1 1 hk)
      (sl 1 1)
    rw [show deriv (familyMixedDeriv û 1 1 k₀) = familyMixedDeriv û 1 2 k₀ from
      funext fun z ↦ (familyMixedDeriv_succ_snd û 1 1 k₀ z).symm] at h0
    rw [h0, neg_zero]
  have e10_03 : periodicInnerProd (familyMixedDeriv û 1 0 k₀) (familyMixedDeriv û 0 3 k₀) =
      periodicInnerProd (familyMixedDeriv û 0 1 k₀) (familyMixedDeriv û 1 2 k₀) := by
    rw [ibp_sym (n₁ := 1) (m₁ := 0) (n₂ := 0) (m₂ := 2),
      ibp_sym (n₁ := 1) (m₁ := 1) (n₂ := 0) (m₂ := 1), neg_neg,
      periodicInnerProd_comm]
  have e20_11 : periodicInnerProd (familyMixedDeriv û 2 0 k₀) (familyMixedDeriv û 1 1 k₀) =
      -periodicInnerProd (familyMixedDeriv û 1 0 k₀) (familyMixedDeriv û 2 1 k₀) := by
    rw [ibp_sym (n₁ := 2) (m₁ := 0) (n₂ := 1) (m₂ := 0), periodicInnerProd_comm]
  have e10_11 : periodicInnerProd (familyMixedDeriv û 1 0 k₀) (familyMixedDeriv û 1 1 k₀) = 0 := by
    have h0 := periodicInnerProd_self_deriv_eq_zero (familyMixedDeriv_periodic hI hper 1 0 hk)
      (sl 1 0)
    rw [show deriv (familyMixedDeriv û 1 0 k₀) = familyMixedDeriv û 1 1 k₀ from
      funext fun z ↦ (familyMixedDeriv_succ_snd û 1 0 k₀ z).symm] at h0
    exact h0
  rw [h1, h2, e20_13, e10_23, e20_03, e10_13, e10_03, e20_11, e10_11,
    periodicInnerProd_comm (familyMixedDeriv û 2 0 k₀) (familyMixedDeriv û 0 1 k₀)]
  ring

private lemma periodicInnerProd_uz_Vppp_sq {σ k₀ : ℝ} {V'' V''' : ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hk : k₀ ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV2 : ∀ y, HasDerivAt V'' (V''' y) y) (hV3c : Continuous V''')
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    {ξ₃ : SmoothPeriodic}
    (hξ₃ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₃.1 z = xi3Forcing σ k₀ û z) :
    (1 / 2 : ℝ) * periodicInnerProd (familyMixedDeriv û 0 1 k₀)
        (fun z ↦ V''' (û k₀ z) * ξ₃.1 z ^ 2) =
      periodicInnerProd (fun z ↦ -(4 * k₀ ^ 3 * familyMixedDeriv û 1 4 k₀ z +
        6 * k₀ ^ 2 * familyMixedDeriv û 0 4 k₀ z +
        2 * σ * k₀ * familyMixedDeriv û 1 2 k₀ z +
        σ * familyMixedDeriv û 0 2 k₀ z)) ξ₃.1 := by
  have hu0 : ContDiff ℝ ∞ (û k₀) := contDiff_slice_fst hk hu
  have hξ4 := smoothPeriodic_contDiff_nat ξ₃ 4
  have hξper := smoothPeriodic_periodic ξ₃
  have hV2c : Continuous fun z ↦ V'' (û k₀ z) := continuous_V_comp_nf hk hu hV2
  have hV3uc : Continuous fun z ↦ V''' (û k₀ z) := hV3c.comp hu0.continuous
  have hper_f : Function.Periodic (fun z ↦ V'' (û k₀ z) * ξ₃.1 z ^ 2) (2 * Real.pi) := fun z ↦ by
    dsimp only; rw [hper k₀ hk z, hξper z]
  have hd_f : ∀ z, HasDerivAt (fun w ↦ V'' (û k₀ w) * ξ₃.1 w ^ 2)
      (V''' (û k₀ z) * deriv (û k₀) z * ξ₃.1 z ^ 2 +
        2 * (V'' (û k₀ z) * ξ₃.1 z) * deriv ξ₃.1 z) z := fun z ↦ by
    have hd1 := (hV2 (û k₀ z)).comp z (hu0.differentiable (by simp) z).hasDerivAt
    have hd2 := (hξ4.differentiable (by norm_num) z).hasDerivAt.fun_pow 2
    refine (hd1.fun_mul hd2).congr_deriv ?_; simp only [Function.comp_apply]; ring
  have hcont_d : Continuous (deriv fun w ↦ V'' (û k₀ w) * ξ₃.1 w ^ 2) := by
    rw [show (deriv fun w ↦ V'' (û k₀ w) * ξ₃.1 w ^ 2) = fun z ↦
        V''' (û k₀ z) * deriv (û k₀) z * ξ₃.1 z ^ 2 +
          2 * (V'' (û k₀ z) * ξ₃.1 z) * deriv ξ₃.1 z from funext fun z ↦ (hd_f z).deriv]
    exact ((hV3uc.mul (hu0.continuous_deriv (by simp))).mul (hξ4.continuous.pow 2)).add
      ((continuous_const.mul (hV2c.mul hξ4.continuous)).mul (hξ4.continuous_deriv (by norm_num)))
  have hint0 := integral_deriv_periodic_eq_zero hper_f
    (fun z _ ↦ (hd_f z).differentiableAt) (hcont_d.intervalIntegrable _ _)
  have hint1 : ∫ z in (0 : ℝ)..(2 * Real.pi),
      (V''' (û k₀ z) * deriv (û k₀) z * ξ₃.1 z ^ 2 +
        2 * (V'' (û k₀ z) * ξ₃.1 z) * deriv ξ₃.1 z) = 0 := by
    rwa [show (fun z ↦ V''' (û k₀ z) * deriv (û k₀) z * ξ₃.1 z ^ 2 +
        2 * (V'' (û k₀ z) * ξ₃.1 z) * deriv ξ₃.1 z) =
        deriv fun w ↦ V'' (û k₀ w) * ξ₃.1 w ^ 2 from funext fun z ↦ (hd_f z).deriv.symm]
  have hiA : IntervalIntegrable (fun z ↦ familyMixedDeriv û 0 1 k₀ z *
      (V''' (û k₀ z) * ξ₃.1 z ^ 2)) volume 0 (2 * Real.pi) :=
    ((contDiff_familyMixedDeriv_slice hI hk (hu.of_le (by simp))
      (r := 0) (n := 0) (m := 1) le_rfl).continuous.mul
      (hV3uc.mul (hξ4.continuous.pow 2))).intervalIntegrable _ _
  have hiB : IntervalIntegrable (fun z ↦ 2 * ((V'' (û k₀ z) * ξ₃.1 z) * deriv ξ₃.1 z))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((hV2c.mul hξ4.continuous).mul
      (hξ4.continuous_deriv (by norm_num)))).intervalIntegrable _ _
  have hsum0 : periodicInnerProd (familyMixedDeriv û 0 1 k₀)
        (fun z ↦ V''' (û k₀ z) * ξ₃.1 z ^ 2) +
      2 * periodicInnerProd (fun z ↦ V'' (û k₀ z) * ξ₃.1 z) (deriv ξ₃.1) = 0 := by
    simp only [periodicInnerProd_apply]
    rw [show (fun z ↦ familyMixedDeriv û 0 1 k₀ z * (V''' (û k₀ z) * ξ₃.1 z ^ 2)) =
        fun z ↦ V''' (û k₀ z) * deriv (û k₀) z * ξ₃.1 z ^ 2 from funext fun z ↦ by
      rw [familyMixedDeriv_zero_one]; ring] at hiA ⊢
    rw [show (fun z ↦ V''' (û k₀ z) * deriv (û k₀) z * ξ₃.1 z ^ 2 +
        2 * (V'' (û k₀ z) * ξ₃.1 z) * deriv ξ₃.1 z) = fun z ↦
        V''' (û k₀ z) * deriv (û k₀) z * ξ₃.1 z ^ 2 +
        2 * ((V'' (û k₀ z) * ξ₃.1 z) * deriv ξ₃.1 z) from funext fun z ↦ by ring,
      intervalIntegral.integral_add hiA hiB, intervalIntegral.integral_const_mul] at hint1
    have := congrArg (Real.pi⁻¹ * 2⁻¹ * ·) hint1
    linarith
  have hsub_eq : (fun z ↦ V'' (û k₀ z) * ξ₃.1 z) = fun z ↦
      xi3Forcing σ k₀ û z - (k₀ ^ 4 * iteratedDeriv 4 ξ₃.1 z +
        σ * k₀ ^ 2 * iteratedDeriv 2 ξ₃.1 z) := funext fun z ↦ by
    have hz := hξ₃ z; rw [rescaledLinOp_apply] at hz; linarith
  have hcF : Continuous (xi3Forcing σ k₀ û) := by
    let sl (n m : ℕ) := contDiff_familyMixedDeriv_slice hI hk (hu.of_le (by simp))
      (r := 0) (n := n) (m := m) le_rfl
    simp only [xi3Forcing_def]
    exact ((((continuous_const.mul (sl 1 3).continuous).add
      (continuous_const.mul (sl 0 3).continuous)).add
      (continuous_const.mul (sl 1 1).continuous)).add
      (continuous_const.mul (sl 0 1).continuous)).neg
  have hiF : IntervalIntegrable (fun z ↦ xi3Forcing σ k₀ û z * deriv ξ₃.1 z)
      volume 0 (2 * Real.pi) :=
    (hcF.mul (hξ4.continuous_deriv (by norm_num))).intervalIntegrable _ _
  have hi42 : IntervalIntegrable (fun z ↦ (k₀ ^ 4 * iteratedDeriv 4 ξ₃.1 z +
      σ * k₀ ^ 2 * iteratedDeriv 2 ξ₃.1 z) * deriv ξ₃.1 z) volume 0 (2 * Real.pi) :=
    (((continuous_const.mul (hξ4.continuous_iteratedDeriv 4 le_rfl)).add
      (continuous_const.mul (hξ4.continuous_iteratedDeriv 2 (by norm_num)))).mul
      (hξ4.continuous_deriv (by norm_num))).intervalIntegrable _ _
  have h4_0 : periodicInnerProd (iteratedDeriv 4 ξ₃.1) (deriv ξ₃.1) = 0 := by
    have hξ5 : ContDiff ℝ 5 ξ₃.1 := smoothPeriodic_contDiff_nat ξ₃ 5
    have hp3 : Function.Periodic (iteratedDeriv 3 ξ₃.1) (2 * Real.pi) :=
      periodic_iteratedDeriv hξper 3
    have hc3 : ContDiff ℝ 1 (iteratedDeriv 3 ξ₃.1) :=
      contDiff_iteratedDeriv_of_le (k := 3) (m := 1) (hξ5.of_le (by norm_num))
    have hc1 : ContDiff ℝ 1 (iteratedDeriv 1 ξ₃.1) :=
      contDiff_iteratedDeriv_of_le (k := 1) (m := 1) (hξ4.of_le (by norm_num))
    rw [show iteratedDeriv 4 ξ₃.1 = deriv (iteratedDeriv 3 ξ₃.1) from
        iteratedDeriv_succ (f := ξ₃.1) (n := 3),
      show deriv ξ₃.1 = iteratedDeriv 1 ξ₃.1 from (iteratedDeriv_one (f := ξ₃.1)).symm,
      periodicInnerProd_deriv_left hp3 (periodic_iteratedDeriv hξper 1) hc3 hc1]
    have hself := periodicInnerProd_self_deriv_eq_zero (periodic_iteratedDeriv hξper 2)
      (contDiff_iteratedDeriv_of_le (k := 2) (m := 1) (hξ4.of_le (by norm_num)))
    rw [show deriv (iteratedDeriv 2 ξ₃.1) = iteratedDeriv 3 ξ₃.1 from
      (iteratedDeriv_succ (f := ξ₃.1) (n := 2)).symm] at hself
    rw [show deriv (iteratedDeriv 1 ξ₃.1) = iteratedDeriv 2 ξ₃.1 from
        (iteratedDeriv_succ (f := ξ₃.1) (n := 1)).symm,
      periodicInnerProd_comm, hself, neg_zero]
  have h2_0 : periodicInnerProd (iteratedDeriv 2 ξ₃.1) (deriv ξ₃.1) = 0 := by
    rw [periodicInnerProd_comm]
    exact periodicInnerProd_deriv_iteratedDeriv2_eq_zero hξper (hξ4.of_le (by norm_num))
  have h42_0 : periodicInnerProd (fun z ↦ k₀ ^ 4 * iteratedDeriv 4 ξ₃.1 z +
      σ * k₀ ^ 2 * iteratedDeriv 2 ξ₃.1 z) (deriv ξ₃.1) = 0 := by
    have hi4 := ii_left_const_nf (hξ4.continuous_iteratedDeriv 4 le_rfl)
      (hξ4.continuous_deriv (by norm_num)) (k₀ ^ 4)
    have hi2 := ii_left_const_nf (hξ4.continuous_iteratedDeriv 2 (by norm_num))
      (hξ4.continuous_deriv (by norm_num)) (σ * k₀ ^ 2)
    rw [periodicInnerProd_add_left hi4 hi2, periodicInnerProd_smul_left,
      periodicInnerProd_smul_left, h4_0, h2_0, mul_zero, mul_zero, add_zero]
  have hF_cd : ContDiff ℝ 1 (xi3Forcing σ k₀ û) := by
    let sl (n m : ℕ) := contDiff_familyMixedDeriv_slice hI hk (hu.of_le (by simp))
      (r := 1) (n := n) (m := m) le_rfl
    rw [xi3Forcing_def]
    exact ((((contDiff_const.mul (sl 1 3)).add (contDiff_const.mul (sl 0 3))).add
      (contDiff_const.mul (sl 1 1))).add (contDiff_const.mul (sl 0 1))).neg
  have hF_per : Function.Periodic (xi3Forcing σ k₀ û) (2 * Real.pi) := fun z ↦ by
    simp only [xi3Forcing_apply]
    rw [familyMixedDeriv_periodic hI hper 1 3 hk z, familyMixedDeriv_periodic hI hper 0 3 hk z,
      familyMixedDeriv_periodic hI hper 1 1 hk z, familyMixedDeriv_periodic hI hper 0 1 hk z]
  have hdF : deriv (xi3Forcing σ k₀ û) = fun z ↦ -(4 * k₀ ^ 3 * familyMixedDeriv û 1 4 k₀ z +
      6 * k₀ ^ 2 * familyMixedDeriv û 0 4 k₀ z + 2 * σ * k₀ * familyMixedDeriv û 1 2 k₀ z +
      σ * familyMixedDeriv û 0 2 k₀ z) := funext fun z ↦ by
    let dz (n m : ℕ) := hasDerivAt_familyMixedDeriv_snd (n := n) (m := m) hI hk
      (hu.of_le (by simp)) le_rfl (z := z)
    have hd := ((((dz 1 3).const_mul (4 * k₀ ^ 3)).fun_add
      ((dz 0 3).const_mul (6 * k₀ ^ 2))).fun_add ((dz 1 1).const_mul (2 * σ * k₀))).fun_add
      ((dz 0 1).const_mul σ) |>.neg
    rw [xi3Forcing_def]; exact hd.deriv
  have hibpF := periodicInnerProd_deriv_left hF_per hξper hF_cd (hξ4.of_le (by norm_num))
  rw [hsub_eq, periodicInnerProd_sub_left hiF hi42, h42_0, sub_zero] at hsum0
  rw [hdF] at hibpF
  linarith

private lemma periodicInnerProd_uz_xi3k_deriv3 {σ k₀ : ℝ} {V' V'' V''' : ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hk : k₀ ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hV3c : Continuous V''')
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {ξ₃ ξ₃k : SmoothPeriodic}
    (hξ₃k : ∀ z, xi3DerivResidual σ k₀ V'' V''' û ξ₃.1 ξ₃k.1 z = 0) :
    periodicInnerProd (familyMixedDeriv û 0 1 k₀)
        (fun z ↦ 4 * k₀ ^ 3 * iteratedDeriv 3 ξ₃k.1 z + 2 * σ * k₀ * deriv ξ₃k.1 z) =
      periodicInnerProd (familyMixedDeriv û 1 0 k₀) (xi3ForcingParamDeriv σ k₀ û) -
      periodicInnerProd (fun z ↦ 4 * k₀ ^ 3 * familyMixedDeriv û 1 4 k₀ z +
        2 * σ * k₀ * familyMixedDeriv û 1 2 k₀ z +
        V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2) ξ₃.1 := by
  let sl (n m : ℕ) := contDiff_familyMixedDeriv_slice hI hk (hu.of_le (by simp))
    (r := 4) (n := n) (m := m) le_rfl
  have hξ3_4 := smoothPeriodic_contDiff_nat ξ₃ 4
  have hξk_4 := smoothPeriodic_contDiff_nat ξ₃k 4
  have hξk_per := smoothPeriodic_periodic ξ₃k
  have hi3 := ii_const_prod_nf (sl 0 1).continuous (hξk_4.continuous_iteratedDeriv 3 (by norm_num))
    (4 * k₀ ^ 3)
  have hi1 := ii_const_prod_nf (sl 0 1).continuous (hξk_4.continuous_deriv (by norm_num))
    (2 * σ * k₀)
  rw [periodicInnerProd_add_right hi3 hi1, periodicInnerProd_smul_right,
    periodicInnerProd_smul_right,
    periodicInnerProd_iteratedDeriv3_right_nf (familyMixedDeriv_periodic hI hper 0 1 hk) hξk_per
      ((sl 0 1).of_le (by norm_num)) (hξk_4.of_le (by norm_num)),
    periodicInnerProd_deriv_right (familyMixedDeriv_periodic hI hper 0 1 hk) hξk_per
      ((sl 0 1).of_le (by norm_num)) (hξk_4.of_le (by norm_num)),
    show iteratedDeriv 3 (familyMixedDeriv û 0 1 k₀) = familyMixedDeriv û 0 4 k₀ from
      funext fun z ↦ familyMixedDeriv_deriv_iteratedDeriv_solv û k₀ z,
    show deriv (familyMixedDeriv û 0 1 k₀) = familyMixedDeriv û 0 2 k₀ from
      funext fun z ↦ (familyMixedDeriv_succ_snd û 0 1 k₀ z).symm]
  have hi04 := ii_left_const_nf (sl 0 4).continuous hξk_4.continuous (4 * k₀ ^ 3)
  have hi02 := ii_left_const_nf (sl 0 2).continuous hξk_4.continuous (2 * σ * k₀)
  have hL10 : (fun z ↦ -(4 * k₀ ^ 3 * familyMixedDeriv û 0 4 k₀ z +
      2 * σ * k₀ * familyMixedDeriv û 0 2 k₀ z)) =
      rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 1 0 k₀) := funext fun z ↦ by
    have h0 := pdeParamDeriv1_eq_zero hI hk hu hV1 hres z
    rw [pdeParamDeriv1_apply] at h0; linarith
  have hcomb : 4 * k₀ ^ 3 * (-periodicInnerProd (familyMixedDeriv û 0 4 k₀) ξ₃k.1) +
      2 * σ * k₀ * (-periodicInnerProd (familyMixedDeriv û 0 2 k₀) ξ₃k.1) =
      periodicInnerProd (rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 1 0 k₀)) ξ₃k.1 := by
    rw [← hL10, periodicInnerProd_neg_left, periodicInnerProd_add_left hi04 hi02,
      periodicInnerProd_smul_left, periodicInnerProd_smul_left]
    ring
  rw [hcomb, periodicInnerProd_rescaledLinOp_comm (familyMixedDeriv_periodic hI hper 1 0 hk)
    hξk_per (sl 1 0) hξk_4 (continuous_V_comp_nf hk hu hV2)]
  have hLξk : rescaledLinOp σ k₀ V'' (û k₀) ξ₃k.1 = fun z ↦ xi3ForcingParamDeriv σ k₀ û z -
      (4 * k₀ ^ 3 * iteratedDeriv 4 ξ₃.1 z + 2 * σ * k₀ * iteratedDeriv 2 ξ₃.1 z +
        V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₃.1 z) := funext fun z ↦ by
    have h0 := hξ₃k z; rw [xi3DerivResidual_apply] at h0; linarith
  have hiP : IntervalIntegrable (fun z ↦ familyMixedDeriv û 1 0 k₀ z *
      xi3ForcingParamDeriv σ k₀ û z) volume 0 (2 * Real.pi) := by
    have hcP : Continuous (xi3ForcingParamDeriv σ k₀ û) := by
      simp only [xi3ForcingParamDeriv_def]
      exact ((((continuous_const.mul (sl 2 3).continuous).add
        (continuous_const.mul (sl 1 3).continuous)).add
        (continuous_const.mul (sl 0 3).continuous)).add
        (continuous_const.mul (sl 2 1).continuous)).add
        (continuous_const.mul (sl 1 1).continuous) |>.neg
    exact ((sl 1 0).continuous.mul hcP).intervalIntegrable _ _
  have hiQ : IntervalIntegrable (fun z ↦ familyMixedDeriv û 1 0 k₀ z *
      (4 * k₀ ^ 3 * iteratedDeriv 4 ξ₃.1 z + 2 * σ * k₀ * iteratedDeriv 2 ξ₃.1 z +
        V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₃.1 z)) volume 0 (2 * Real.pi) := by
    have hcQ : Continuous fun z ↦ 4 * k₀ ^ 3 * iteratedDeriv 4 ξ₃.1 z +
        2 * σ * k₀ * iteratedDeriv 2 ξ₃.1 z +
        V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₃.1 z :=
      ((continuous_const.mul (hξ3_4.continuous_iteratedDeriv 4 le_rfl)).add
        (continuous_const.mul (hξ3_4.continuous_iteratedDeriv 2 (by norm_num)))).add
        (((hV3c.comp (contDiff_slice_fst hk hu).continuous).mul (sl 1 0).continuous).mul
          hξ3_4.continuous)
    exact ((sl 1 0).continuous.mul hcQ).intervalIntegrable _ _
  rw [hLξk, periodicInnerProd_sub_right hiP hiQ]
  congr 1
  have h14 := ii_const_prod_nf (sl 1 0).continuous (hξ3_4.continuous_iteratedDeriv 4 le_rfl)
    (4 * k₀ ^ 3)
  have h12 := ii_const_prod_nf (sl 1 0).continuous
    (hξ3_4.continuous_iteratedDeriv 2 (by norm_num)) (2 * σ * k₀)
  have hV' : IntervalIntegrable (fun z ↦ familyMixedDeriv û 1 0 k₀ z *
      (V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₃.1 z)) volume 0 (2 * Real.pi) := by
    have hc : Continuous fun z ↦ familyMixedDeriv û 1 0 k₀ z *
        (V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₃.1 z) :=
      (sl 1 0).continuous.mul
        (((hV3c.comp (contDiff_slice_fst hk hu).continuous).mul (sl 1 0).continuous).mul
          hξ3_4.continuous)
    exact hc.intervalIntegrable _ _
  have h_ibp4 : periodicInnerProd (familyMixedDeriv û 1 0 k₀) (iteratedDeriv 4 ξ₃.1) =
      periodicInnerProd (familyMixedDeriv û 1 4 k₀) ξ₃.1 := by
    rw [← periodicInnerProd_iteratedDeriv4_left (familyMixedDeriv_periodic hI hper 1 0 hk)
        (smoothPeriodic_periodic ξ₃) (sl 1 0) hξ3_4,
      show iteratedDeriv 4 (familyMixedDeriv û 1 0 k₀) = familyMixedDeriv û 1 4 k₀ from
        funext fun z ↦ familyMixedDeriv_deriv_iteratedDeriv_solv û k₀ z]
  have h_ibp2 : periodicInnerProd (familyMixedDeriv û 1 0 k₀) (iteratedDeriv 2 ξ₃.1) =
      periodicInnerProd (familyMixedDeriv û 1 2 k₀) ξ₃.1 := by
    rw [← periodicInnerProd_iteratedDeriv2_left (familyMixedDeriv_periodic hI hper 1 0 hk)
        (smoothPeriodic_periodic ξ₃) ((sl 1 0).of_le (by norm_num)) (hξ3_4.of_le (by norm_num)),
      show iteratedDeriv 2 (familyMixedDeriv û 1 0 k₀) = familyMixedDeriv û 1 2 k₀ from
        funext fun z ↦ familyMixedDeriv_deriv_iteratedDeriv_solv û k₀ z]
  have hV_eq : periodicInnerProd (familyMixedDeriv û 1 0 k₀)
        (fun z ↦ V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₃.1 z) =
      periodicInnerProd (fun z ↦ V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2) ξ₃.1 := by
    simp only [periodicInnerProd_apply]
    refine congrArg (Real.pi⁻¹ * 2⁻¹ * ·) (intervalIntegral.integral_congr fun z _ ↦ by ring)
  rw [periodicInnerProd_add_right (ii_mul_add_nf h14 h12) hV',
    periodicInnerProd_add_right h14 h12, periodicInnerProd_smul_right,
    periodicInnerProd_smul_right, h_ibp4, h_ibp2, hV_eq]
  have l14 := ii_left_const_nf (sl 1 4).continuous hξ3_4.continuous (4 * k₀ ^ 3)
  have l12 := ii_left_const_nf (sl 1 2).continuous hξ3_4.continuous (2 * σ * k₀)
  have lV : IntervalIntegrable (fun z ↦ (V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2) *
      ξ₃.1 z) volume 0 (2 * Real.pi) :=
    (((hV3c.comp (contDiff_slice_fst hk hu).continuous).mul ((sl 1 0).continuous.pow 2)).mul
      hξ3_4.continuous).intervalIntegrable _ _
  rw [periodicInnerProd_add_left (ii_add_mul_nf l14 l12) lV, periodicInnerProd_add_left l14 l12,
    periodicInnerProd_smul_left, periodicInnerProd_smul_left]

/-- **Unconditional orthogonality of the `q_X^2` component of `Solv` (`⟪û_z, solvQ1Sq⟫ = 0`)**:
holds for every solution family of `(3.2)` with `L(0) ξ₃ = rhs_{ξ₃}` and
`xi3DerivResidual = 0` without requiring `A_k = 0` or `A_{kk} = 0`. -/
theorem periodicInnerProd_uz_solvQ1Sq_eq_zero {σ k₀ : ℝ} {V' V'' V''' : ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hk : k₀ ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hV3c : Continuous V''')
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {ξ₃ ξ₃k : SmoothPeriodic}
    (hξ₃ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₃.1 z = xi3Forcing σ k₀ û z)
    (hξ₃k : ∀ z, xi3DerivResidual σ k₀ V'' V''' û ξ₃.1 ξ₃k.1 z = 0) :
    periodicInnerProd (deriv (û k₀)) (solvQ1Sq σ k₀ V''' û ξ₃.1 ξ₃k.1) = 0 := by
  let sl (n m : ℕ) := contDiff_familyMixedDeriv_slice hI hk (hu.of_le (by simp))
    (r := 4) (n := n) (m := m) le_rfl
  have hξ3_4 := smoothPeriodic_contDiff_nat ξ₃ 4
  have hξk_4 := smoothPeriodic_contDiff_nat ξ₃k 4
  have hV3uc : Continuous fun z ↦ V''' (û k₀ z) := hV3c.comp (contDiff_slice_fst hk hu).continuous
  have hA := periodicInnerProd_uz_xi3k_deriv3 hI hk hu hV1 hV2 hV3c hper hres hξ₃k
  have hVsq := periodicInnerProd_uz_Vppp_sq hI hk hu hV2 hV3c hper hξ₃
  have hξ3_deriv : periodicInnerProd (familyMixedDeriv û 0 1 k₀)
        (fun z ↦ 6 * k₀ ^ 2 * iteratedDeriv 3 ξ₃.1 z + σ * deriv ξ₃.1 z) =
      -periodicInnerProd (fun z ↦ 6 * k₀ ^ 2 * familyMixedDeriv û 0 4 k₀ z +
        σ * familyMixedDeriv û 0 2 k₀ z) ξ₃.1 := by
    have i1 := ii_const_prod_nf (sl 0 1).continuous
      (hξ3_4.continuous_iteratedDeriv 3 (by norm_num)) (6 * k₀ ^ 2)
    have i2 := ii_const_prod_nf (sl 0 1).continuous (hξ3_4.continuous_deriv (by norm_num)) σ
    have l1 := ii_left_const_nf (sl 0 4).continuous hξ3_4.continuous (6 * k₀ ^ 2)
    have l2 := ii_left_const_nf (sl 0 2).continuous hξ3_4.continuous σ
    rw [periodicInnerProd_add_right i1 i2, periodicInnerProd_smul_right,
      periodicInnerProd_smul_right,
      periodicInnerProd_iteratedDeriv3_right_nf (familyMixedDeriv_periodic hI hper 0 1 hk)
        (smoothPeriodic_periodic ξ₃) ((sl 0 1).of_le (by norm_num))
        (hξ3_4.of_le (by norm_num)),
      periodicInnerProd_deriv_right (familyMixedDeriv_periodic hI hper 0 1 hk)
        (smoothPeriodic_periodic ξ₃) ((sl 0 1).of_le (by norm_num))
        (hξ3_4.of_le (by norm_num)),
      show iteratedDeriv 3 (familyMixedDeriv û 0 1 k₀) = familyMixedDeriv û 0 4 k₀ from
        funext fun z ↦ familyMixedDeriv_deriv_iteratedDeriv_solv û k₀ z,
      show deriv (familyMixedDeriv û 0 1 k₀) = familyMixedDeriv û 0 2 k₀ from
        funext fun z ↦ (familyMixedDeriv_succ_snd û 0 1 k₀ z).symm,
      periodicInnerProd_add_left l1 l2, periodicInnerProd_smul_left, periodicInnerProd_smul_left]
    ring
  have hL20 : rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 2 0 k₀) = fun z ↦
      -(8 * k₀ ^ 3 * familyMixedDeriv û 1 4 k₀ z + 12 * k₀ ^ 2 * familyMixedDeriv û 0 4 k₀ z +
        4 * σ * k₀ * familyMixedDeriv û 1 2 k₀ z + 2 * σ * familyMixedDeriv û 0 2 k₀ z +
        V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2) := funext fun z ↦ by
    have h0 := pdeParamDeriv2_eq_zero hI hk hu hV1 hV2 hres z
    rw [pdeParamDeriv2_apply] at h0; linarith
  have hL20_pair : periodicInnerProd (rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 2 0 k₀))
      ξ₃.1 = periodicInnerProd (familyMixedDeriv û 2 0 k₀) (xi3Forcing σ k₀ û) := by
    rw [periodicInnerProd_rescaledLinOp_comm (familyMixedDeriv_periodic hI hper 2 0 hk)
      (smoothPeriodic_periodic ξ₃) (sl 2 0) hξ3_4 (continuous_V_comp_nf hk hu hV2),
      show rescaledLinOp σ k₀ V'' (û k₀) ξ₃.1 = xi3Forcing σ k₀ û from funext hξ₃]
  have hξ₃_tot :
      -(periodicInnerProd (fun z ↦ 4 * k₀ ^ 3 * familyMixedDeriv û 1 4 k₀ z +
        2 * σ * k₀ * familyMixedDeriv û 1 2 k₀ z +
        V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2) ξ₃.1) -
      periodicInnerProd (fun z ↦ 6 * k₀ ^ 2 * familyMixedDeriv û 0 4 k₀ z +
        σ * familyMixedDeriv û 0 2 k₀ z) ξ₃.1 +
      periodicInnerProd (fun z ↦ -(4 * k₀ ^ 3 * familyMixedDeriv û 1 4 k₀ z +
        6 * k₀ ^ 2 * familyMixedDeriv û 0 4 k₀ z +
        2 * σ * k₀ * familyMixedDeriv û 1 2 k₀ z +
        σ * familyMixedDeriv û 0 2 k₀ z)) ξ₃.1 =
      periodicInnerProd (familyMixedDeriv û 2 0 k₀) (xi3Forcing σ k₀ û) := by
    rw [← hL20_pair, hL20]
    have ha : Continuous fun z ↦ 4 * k₀ ^ 3 * familyMixedDeriv û 1 4 k₀ z +
        2 * σ * k₀ * familyMixedDeriv û 1 2 k₀ z +
        V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2 :=
      ((continuous_const.mul (sl 1 4).continuous).add
        (continuous_const.mul (sl 1 2).continuous)).add
        (hV3uc.mul ((sl 1 0).continuous.pow 2))
    have hb : Continuous fun z ↦ 6 * k₀ ^ 2 * familyMixedDeriv û 0 4 k₀ z +
        σ * familyMixedDeriv û 0 2 k₀ z :=
      (continuous_const.mul (sl 0 4).continuous).add
        (continuous_const.mul (sl 0 2).continuous)
    have hc : Continuous fun z ↦ -(4 * k₀ ^ 3 * familyMixedDeriv û 1 4 k₀ z +
        6 * k₀ ^ 2 * familyMixedDeriv û 0 4 k₀ z + 2 * σ * k₀ * familyMixedDeriv û 1 2 k₀ z +
        σ * familyMixedDeriv û 0 2 k₀ z) :=
      (((continuous_const.mul (sl 1 4).continuous).add
        (continuous_const.mul (sl 0 4).continuous)).add
        (continuous_const.mul (sl 1 2).continuous)).add
        (continuous_const.mul (sl 0 2).continuous) |>.neg
    have hpt2 : (fun z ↦ -(8 * k₀ ^ 3 * familyMixedDeriv û 1 4 k₀ z +
          12 * k₀ ^ 2 * familyMixedDeriv û 0 4 k₀ z +
          4 * σ * k₀ * familyMixedDeriv û 1 2 k₀ z + 2 * σ * familyMixedDeriv û 0 2 k₀ z +
          V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2)) =
        fun z ↦ -((4 * k₀ ^ 3 * familyMixedDeriv û 1 4 k₀ z +
          2 * σ * k₀ * familyMixedDeriv û 1 2 k₀ z +
          V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2) +
          (6 * k₀ ^ 2 * familyMixedDeriv û 0 4 k₀ z + σ * familyMixedDeriv û 0 2 k₀ z)) +
          -(4 * k₀ ^ 3 * familyMixedDeriv û 1 4 k₀ z + 6 * k₀ ^ 2 * familyMixedDeriv û 0 4 k₀ z +
          2 * σ * k₀ * familyMixedDeriv û 1 2 k₀ z + σ * familyMixedDeriv û 0 2 k₀ z) :=
      funext fun z ↦ by ring
    have hab : Continuous fun z ↦ -((4 * k₀ ^ 3 * familyMixedDeriv û 1 4 k₀ z +
        2 * σ * k₀ * familyMixedDeriv û 1 2 k₀ z +
        V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2) +
        (6 * k₀ ^ 2 * familyMixedDeriv û 0 4 k₀ z + σ * familyMixedDeriv û 0 2 k₀ z)) :=
      (ha.add hb).neg
    have h1 := periodicInnerProd_add_left (ii_prod_nf hab hξ3_4.continuous)
      (ii_prod_nf hc hξ3_4.continuous)
    have h2 := periodicInnerProd_add_left (ii_prod_nf ha hξ3_4.continuous)
      (ii_prod_nf hb hξ3_4.continuous)
    rw [hpt2]
    rw [h1, periodicInnerProd_neg_left, periodicInnerProd_neg_left, h2]
    ring
  have h01_02 : periodicInnerProd (familyMixedDeriv û 0 1 k₀) (familyMixedDeriv û 0 2 k₀) = 0 := by
    have h0 := periodicInnerProd_self_deriv_eq_zero (familyMixedDeriv_periodic hI hper 0 1 hk)
      ((sl 0 1).of_le (by norm_num))
    rw [show deriv (familyMixedDeriv û 0 1 k₀) = familyMixedDeriv û 0 2 k₀ from
      funext fun z ↦ (familyMixedDeriv_succ_snd û 0 1 k₀ z).symm] at h0
    exact h0
  have cA : Continuous fun z ↦ 4 * k₀ ^ 3 * iteratedDeriv 3 ξ₃k.1 z + 2 * σ * k₀ * deriv ξ₃k.1 z :=
    (continuous_const.mul (hξk_4.continuous_iteratedDeriv 3 (by norm_num))).add
      (continuous_const.mul (hξk_4.continuous_deriv (by norm_num)))
  have cB : Continuous fun z ↦ 6 * k₀ ^ 2 * iteratedDeriv 3 ξ₃.1 z + σ * deriv ξ₃.1 z :=
    (continuous_const.mul (hξ3_4.continuous_iteratedDeriv 3 (by norm_num))).add
      (continuous_const.mul (hξ3_4.continuous_deriv (by norm_num)))
  have cC : Continuous fun z ↦ 6 * k₀ ^ 2 * familyMixedDeriv û 2 2 k₀ z +
      σ * familyMixedDeriv û 2 0 k₀ z + 12 * k₀ * familyMixedDeriv û 1 2 k₀ z +
      3 * familyMixedDeriv û 0 2 k₀ z :=
    (((continuous_const.mul (sl 2 2).continuous).add (continuous_const.mul (sl 2 0).continuous)).add
      (continuous_const.mul (sl 1 2).continuous)).add (continuous_const.mul (sl 0 2).continuous)
  have cD : Continuous fun z ↦ (1 / 2 : ℝ) * (V''' (û k₀ z) * ξ₃.1 z ^ 2) :=
    continuous_const.mul (hV3uc.mul (hξ3_4.continuous.pow 2))
  have hsolv_eq : solvQ1Sq σ k₀ V''' û ξ₃.1 ξ₃k.1 = fun z ↦
      ((4 * k₀ ^ 3 * iteratedDeriv 3 ξ₃k.1 z + 2 * σ * k₀ * deriv ξ₃k.1 z) +
        (6 * k₀ ^ 2 * iteratedDeriv 3 ξ₃.1 z + σ * deriv ξ₃.1 z)) +
      (6 * k₀ ^ 2 * familyMixedDeriv û 2 2 k₀ z + σ * familyMixedDeriv û 2 0 k₀ z +
        12 * k₀ * familyMixedDeriv û 1 2 k₀ z + 3 * familyMixedDeriv û 0 2 k₀ z) +
      (1 / 2 : ℝ) * (V''' (û k₀ z) * ξ₃.1 z ^ 2) := funext fun z ↦ by
    simp only [solvQ1Sq_apply]; ring
  rw [show deriv (û k₀) = familyMixedDeriv û 0 1 k₀ from
      funext fun z ↦ (familyMixedDeriv_zero_one û k₀ z).symm,
    hsolv_eq,
    periodicInnerProd_add_right (ii_mul_add_nf (ii_mul_add_nf
      (ii_prod_nf (sl 0 1).continuous cA) (ii_prod_nf (sl 0 1).continuous cB))
      (ii_prod_nf (sl 0 1).continuous cC)) (ii_prod_nf (sl 0 1).continuous cD),
    periodicInnerProd_add_right (ii_mul_add_nf
      (ii_prod_nf (sl 0 1).continuous cA) (ii_prod_nf (sl 0 1).continuous cB))
      (ii_prod_nf (sl 0 1).continuous cC),
    periodicInnerProd_add_right (ii_prod_nf (sl 0 1).continuous cA)
      (ii_prod_nf (sl 0 1).continuous cB),
    periodicInnerProd_smul_right, hA, hξ3_deriv, hVsq]
  have hC_exp : periodicInnerProd (familyMixedDeriv û 0 1 k₀)
        (fun z ↦ 6 * k₀ ^ 2 * familyMixedDeriv û 2 2 k₀ z + σ * familyMixedDeriv û 2 0 k₀ z +
          12 * k₀ * familyMixedDeriv û 1 2 k₀ z + 3 * familyMixedDeriv û 0 2 k₀ z) =
      6 * k₀ ^ 2 * periodicInnerProd (familyMixedDeriv û 0 1 k₀) (familyMixedDeriv û 2 2 k₀) +
      σ * periodicInnerProd (familyMixedDeriv û 0 1 k₀) (familyMixedDeriv û 2 0 k₀) +
      12 * k₀ * periodicInnerProd (familyMixedDeriv û 0 1 k₀) (familyMixedDeriv û 1 2 k₀) := by
    have j1 := ii_const_prod_nf (sl 0 1).continuous (sl 2 2).continuous (6 * k₀ ^ 2)
    have j2 := ii_const_prod_nf (sl 0 1).continuous (sl 2 0).continuous σ
    have j3 := ii_const_prod_nf (sl 0 1).continuous (sl 1 2).continuous (12 * k₀)
    have j4 := ii_const_prod_nf (sl 0 1).continuous (sl 0 2).continuous 3
    rw [periodicInnerProd_add_right (ii_mul_add_nf (ii_mul_add_nf j1 j2) j3) j4,
      periodicInnerProd_add_right (ii_mul_add_nf j1 j2) j3, periodicInnerProd_add_right j1 j2,
      periodicInnerProd_smul_right, periodicInnerProd_smul_right,
      periodicInnerProd_smul_right, periodicInnerProd_smul_right, h01_02, mul_zero, add_zero]
  rw [hC_exp]
  linear_combination hξ₃_tot + periodicInnerProd_uz_xi3Forcing_sum hI hk hu hper

/-- **Unconditional orthogonality of the `q q_{XX}` component of `Solv` (`⟪û_z, solvQQ2⟫ = 0`)**:
holds for every solution family of `(3.2)` with `L(0) ξ₃ = rhs_{ξ₃}`, `xi3DerivResidual = 0`,
and `L(0) ξ₄ = xi4Forcing` without requiring `A_k = 0` or `A_{kk} = 0`. -/
theorem periodicInnerProd_uz_solvQQ2_eq_zero {σ k₀ : ℝ} {V' V'' V''' : ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hk : k₀ ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hV3c : Continuous V''')
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {ξ₃ ξ₃k ξ₄ : SmoothPeriodic}
    (hξ₃ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₃.1 z = xi3Forcing σ k₀ û z)
    (hξ₃k : ∀ z, xi3DerivResidual σ k₀ V'' V''' û ξ₃.1 ξ₃k.1 z = 0)
    (hξ₄ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₄.1 z = xi4Forcing σ k₀ û ξ₃.1 z) :
    periodicInnerProd (deriv (û k₀)) (solvQQ2 σ k₀ V''' û ξ₃.1 ξ₃k.1 ξ₄.1) = 0 := by
  let sl (n m : ℕ) := contDiff_familyMixedDeriv_slice hI hk (hu.of_le (by simp))
    (r := 5) (n := n) (m := m) le_rfl
  have hξ3_4 := smoothPeriodic_contDiff_nat ξ₃ 4
  have hξ4_4 := smoothPeriodic_contDiff_nat ξ₄ 4
  have hξk_4 := smoothPeriodic_contDiff_nat ξ₃k 4
  have hV3uc : Continuous fun z ↦ V''' (û k₀ z) := hV3c.comp (contDiff_slice_fst hk hu).continuous
  have hA := periodicInnerProd_uz_xi3k_deriv3 hI hk hu hV1 hV2 hV3c hper hres hξ₃k
  have hξ4_piece : periodicInnerProd (familyMixedDeriv û 0 1 k₀)
        (fun z ↦ 4 * k₀ ^ 3 * iteratedDeriv 4 ξ₄.1 z + 2 * σ * k₀ * iteratedDeriv 2 ξ₄.1 z +
          V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₄.1 z) =
      -periodicInnerProd (fun z ↦ 4 * k₀ ^ 3 * familyMixedDeriv û 1 4 k₀ z +
        2 * σ * k₀ * familyMixedDeriv û 1 2 k₀ z) ξ₃.1 -
      4 * k₀ * periodicInnerProd (familyMixedDeriv û 0 1 k₀) (familyMixedDeriv û 1 2 k₀) := by
    have i4 := ii_const_prod_nf (sl 0 1).continuous
      (hξ4_4.continuous_iteratedDeriv 4 le_rfl) (4 * k₀ ^ 3)
    have i2 := ii_const_prod_nf (sl 0 1).continuous
      (hξ4_4.continuous_iteratedDeriv 2 (by norm_num)) (2 * σ * k₀)
    have iV' : IntervalIntegrable (fun z ↦ familyMixedDeriv û 0 1 k₀ z *
        (V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₄.1 z)) volume 0 (2 * Real.pi) :=
      ((sl 0 1).continuous.mul
        (((hV3uc.mul (sl 1 0).continuous).mul hξ4_4.continuous))).intervalIntegrable _ _
    rw [periodicInnerProd_add_right (ii_mul_add_nf i4 i2) iV', periodicInnerProd_add_right i4 i2,
      periodicInnerProd_smul_right, periodicInnerProd_smul_right,
      ← periodicInnerProd_iteratedDeriv4_left (familyMixedDeriv_periodic hI hper 0 1 hk)
        (smoothPeriodic_periodic ξ₄) ((sl 0 1).of_le (by norm_num)) hξ4_4,
      ← periodicInnerProd_iteratedDeriv2_left (familyMixedDeriv_periodic hI hper 0 1 hk)
        (smoothPeriodic_periodic ξ₄) ((sl 0 1).of_le (by norm_num)) (hξ4_4.of_le (by norm_num)),
      show iteratedDeriv 4 (familyMixedDeriv û 0 1 k₀) = familyMixedDeriv û 0 5 k₀ from
        funext fun z ↦ familyMixedDeriv_deriv_iteratedDeriv_solv û k₀ z,
      show iteratedDeriv 2 (familyMixedDeriv û 0 1 k₀) = familyMixedDeriv û 0 3 k₀ from
        funext fun z ↦ familyMixedDeriv_deriv_iteratedDeriv_solv û k₀ z]
    have hL11 : (fun z ↦ 4 * k₀ ^ 3 * familyMixedDeriv û 0 5 k₀ z +
        2 * σ * k₀ * familyMixedDeriv û 0 3 k₀ z +
        V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * familyMixedDeriv û 0 1 k₀ z) =
        fun z ↦ -rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 1 1 k₀) z := funext fun z ↦ by
      have h0 := pdeParamDeriv1_derivZ_eq_zero hI hk hu hV1 hV2 hres z; linarith
    have l05 := ii_left_const_nf (sl 0 5).continuous hξ4_4.continuous (4 * k₀ ^ 3)
    have l03 := ii_left_const_nf (sl 0 3).continuous hξ4_4.continuous (2 * σ * k₀)
    have lV : IntervalIntegrable (fun z ↦ (V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z *
        familyMixedDeriv û 0 1 k₀ z) * ξ₄.1 z) volume 0 (2 * Real.pi) :=
      (((hV3uc.mul (sl 1 0).continuous).mul (sl 0 1).continuous).mul
        hξ4_4.continuous).intervalIntegrable _ _
    have hVswap : periodicInnerProd (familyMixedDeriv û 0 1 k₀)
          (fun z ↦ V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₄.1 z) =
        periodicInnerProd (fun z ↦ V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z *
          familyMixedDeriv û 0 1 k₀ z) ξ₄.1 := by
      simp only [periodicInnerProd_apply]
      exact congrArg (Real.pi⁻¹ * 2⁻¹ * ·) (intervalIntegral.integral_congr fun z _ ↦ by ring)
    rw [hVswap, ← periodicInnerProd_smul_left, ← periodicInnerProd_smul_left,
      ← periodicInnerProd_add_left l05 l03,
      ← periodicInnerProd_add_left (ii_add_mul_nf l05 l03) lV,
      hL11, periodicInnerProd_neg_left,
      periodicInnerProd_rescaledLinOp_comm (familyMixedDeriv_periodic hI hper 1 1 hk)
        (smoothPeriodic_periodic ξ₄) ((sl 1 1).of_le (by norm_num)) hξ4_4
        (continuous_V_comp_nf hk hu hV2),
      show rescaledLinOp σ k₀ V'' (û k₀) ξ₄.1 = xi4Forcing σ k₀ û ξ₃.1 from funext hξ₄]
    have k1 := ii_const_prod_nf (sl 1 1).continuous
      (hξ3_4.continuous_iteratedDeriv 3 (by norm_num)) (4 * k₀ ^ 3)
    have k2 := ii_const_prod_nf (sl 1 1).continuous (hξ3_4.continuous_deriv (by norm_num))
      (2 * σ * k₀)
    have k3 := ii_const_prod_nf (sl 1 1).continuous (sl 1 2).continuous (6 * k₀ ^ 2)
    have k4 := ii_const_prod_nf (sl 1 1).continuous (sl 1 0).continuous σ
    have k5 := ii_const_prod_nf (sl 1 1).continuous (sl 0 2).continuous (4 * k₀)
    rw [xi4Forcing_def, periodicInnerProd_neg_right, neg_neg,
      show (fun z ↦ 4 * k₀ ^ 3 * iteratedDeriv 3 ξ₃.1 z + 2 * σ * k₀ * deriv ξ₃.1 z +
          6 * k₀ ^ 2 * familyMixedDeriv û 1 2 k₀ z + σ * familyMixedDeriv û 1 0 k₀ z +
          4 * k₀ * familyMixedDeriv û 0 2 k₀ z) = fun z ↦
        (((4 * k₀ ^ 3 * iteratedDeriv 3 ξ₃.1 z + 2 * σ * k₀ * deriv ξ₃.1 z) +
          6 * k₀ ^ 2 * familyMixedDeriv û 1 2 k₀ z) +
          σ * familyMixedDeriv û 1 0 k₀ z) + 4 * k₀ * familyMixedDeriv û 0 2 k₀ z from
        funext fun z ↦ by ring,
      periodicInnerProd_add_right (ii_mul_add_nf (ii_mul_add_nf (ii_mul_add_nf k1 k2) k3) k4) k5,
      periodicInnerProd_add_right (ii_mul_add_nf (ii_mul_add_nf k1 k2) k3) k4,
      periodicInnerProd_add_right (ii_mul_add_nf k1 k2) k3,
      periodicInnerProd_add_right k1 k2,
      periodicInnerProd_smul_right, periodicInnerProd_smul_right, periodicInnerProd_smul_right,
      periodicInnerProd_smul_right, periodicInnerProd_smul_right,
      periodicInnerProd_iteratedDeriv3_right_nf (familyMixedDeriv_periodic hI hper 1 1 hk)
        (smoothPeriodic_periodic ξ₃) ((sl 1 1).of_le (by norm_num)) (hξ3_4.of_le (by norm_num)),
      periodicInnerProd_deriv_right (familyMixedDeriv_periodic hI hper 1 1 hk)
        (smoothPeriodic_periodic ξ₃) ((sl 1 1).of_le (by norm_num)) (hξ3_4.of_le (by norm_num)),
      show iteratedDeriv 3 (familyMixedDeriv û 1 1 k₀) = familyMixedDeriv û 1 4 k₀ from
        funext fun z ↦ familyMixedDeriv_deriv_iteratedDeriv_solv û k₀ z,
      show deriv (familyMixedDeriv û 1 1 k₀) = familyMixedDeriv û 1 2 k₀ from
        funext fun z ↦ (familyMixedDeriv_succ_snd û 1 1 k₀ z).symm]
    have h11_12 := periodicInnerProd_self_deriv_eq_zero (familyMixedDeriv_periodic hI hper 1 1 hk)
      ((sl 1 1).of_le (by norm_num))
    rw [show deriv (familyMixedDeriv û 1 1 k₀) = familyMixedDeriv û 1 2 k₀ from
      funext fun z ↦ (familyMixedDeriv_succ_snd û 1 1 k₀ z).symm] at h11_12
    have h10_11 := periodicInnerProd_self_deriv_eq_zero (familyMixedDeriv_periodic hI hper 1 0 hk)
      ((sl 1 0).of_le (by norm_num))
    rw [show deriv (familyMixedDeriv û 1 0 k₀) = familyMixedDeriv û 1 1 k₀ from
      funext fun z ↦ (familyMixedDeriv_succ_snd û 1 0 k₀ z).symm,
      periodicInnerProd_comm] at h10_11
    have h11_02 : periodicInnerProd (familyMixedDeriv û 1 1 k₀) (familyMixedDeriv û 0 2 k₀) =
        -periodicInnerProd (familyMixedDeriv û 0 1 k₀) (familyMixedDeriv û 1 2 k₀) := by
      rw [periodicInnerProd_familyMixedDeriv_deriv_right (N := 3) hI hk (hu.of_le (by simp))
        hper (by omega) (by omega), periodicInnerProd_comm]
    have l14 := ii_left_const_nf (sl 1 4).continuous hξ3_4.continuous (4 * k₀ ^ 3)
    have l12 := ii_left_const_nf (sl 1 2).continuous hξ3_4.continuous (2 * σ * k₀)
    rw [h11_12, h10_11, h11_02, periodicInnerProd_add_left l14 l12,
      periodicInnerProd_smul_left, periodicInnerProd_smul_left]
    ring
  have hξ3_piece : periodicInnerProd (familyMixedDeriv û 0 1 k₀)
        (fun z ↦ 12 * k₀ ^ 2 * iteratedDeriv 3 ξ₃.1 z + 2 * σ * deriv ξ₃.1 z) =
      -periodicInnerProd (fun z ↦ 12 * k₀ ^ 2 * familyMixedDeriv û 0 4 k₀ z +
        2 * σ * familyMixedDeriv û 0 2 k₀ z) ξ₃.1 := by
    have i1 := ii_const_prod_nf (sl 0 1).continuous
      (hξ3_4.continuous_iteratedDeriv 3 (by norm_num)) (12 * k₀ ^ 2)
    have i2 := ii_const_prod_nf (sl 0 1).continuous (hξ3_4.continuous_deriv (by norm_num)) (2 * σ)
    have l1 := ii_left_const_nf (sl 0 4).continuous hξ3_4.continuous (12 * k₀ ^ 2)
    have l2 := ii_left_const_nf (sl 0 2).continuous hξ3_4.continuous (2 * σ)
    rw [periodicInnerProd_add_right i1 i2, periodicInnerProd_smul_right,
      periodicInnerProd_smul_right,
      periodicInnerProd_iteratedDeriv3_right_nf (familyMixedDeriv_periodic hI hper 0 1 hk)
        (smoothPeriodic_periodic ξ₃) ((sl 0 1).of_le (by norm_num)) (hξ3_4.of_le (by norm_num)),
      periodicInnerProd_deriv_right (familyMixedDeriv_periodic hI hper 0 1 hk)
        (smoothPeriodic_periodic ξ₃) ((sl 0 1).of_le (by norm_num)) (hξ3_4.of_le (by norm_num)),
      show iteratedDeriv 3 (familyMixedDeriv û 0 1 k₀) = familyMixedDeriv û 0 4 k₀ from
        funext fun z ↦ familyMixedDeriv_deriv_iteratedDeriv_solv û k₀ z,
      show deriv (familyMixedDeriv û 0 1 k₀) = familyMixedDeriv û 0 2 k₀ from
        funext fun z ↦ (familyMixedDeriv_succ_snd û 0 1 k₀ z).symm,
      periodicInnerProd_add_left l1 l2, periodicInnerProd_smul_left, periodicInnerProd_smul_left]
    ring
  have hL20 : rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 2 0 k₀) = fun z ↦
      -(8 * k₀ ^ 3 * familyMixedDeriv û 1 4 k₀ z + 12 * k₀ ^ 2 * familyMixedDeriv û 0 4 k₀ z +
        4 * σ * k₀ * familyMixedDeriv û 1 2 k₀ z + 2 * σ * familyMixedDeriv û 0 2 k₀ z +
        V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2) := funext fun z ↦ by
    have h0 := pdeParamDeriv2_eq_zero hI hk hu hV1 hV2 hres z
    rw [pdeParamDeriv2_apply] at h0; linarith
  have hL20_pair : periodicInnerProd (rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 2 0 k₀))
      ξ₃.1 = periodicInnerProd (familyMixedDeriv û 2 0 k₀) (xi3Forcing σ k₀ û) := by
    rw [periodicInnerProd_rescaledLinOp_comm (familyMixedDeriv_periodic hI hper 2 0 hk)
      (smoothPeriodic_periodic ξ₃) ((sl 2 0).of_le (by norm_num)) hξ3_4
      (continuous_V_comp_nf hk hu hV2),
      show rescaledLinOp σ k₀ V'' (û k₀) ξ₃.1 = xi3Forcing σ k₀ û from funext hξ₃]
  have hξ₃_tot :
      -periodicInnerProd (fun z ↦ 4 * k₀ ^ 3 * familyMixedDeriv û 1 4 k₀ z +
        2 * σ * k₀ * familyMixedDeriv û 1 2 k₀ z) ξ₃.1 -
      periodicInnerProd (fun z ↦ 4 * k₀ ^ 3 * familyMixedDeriv û 1 4 k₀ z +
        2 * σ * k₀ * familyMixedDeriv û 1 2 k₀ z +
        V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2) ξ₃.1 -
      periodicInnerProd (fun z ↦ 12 * k₀ ^ 2 * familyMixedDeriv û 0 4 k₀ z +
        2 * σ * familyMixedDeriv û 0 2 k₀ z) ξ₃.1 =
      periodicInnerProd (familyMixedDeriv û 2 0 k₀) (xi3Forcing σ k₀ û) := by
    rw [← hL20_pair, hL20, periodicInnerProd_neg_left]
    have ha : Continuous fun z ↦ 4 * k₀ ^ 3 * familyMixedDeriv û 1 4 k₀ z +
        2 * σ * k₀ * familyMixedDeriv û 1 2 k₀ z :=
      (continuous_const.mul (sl 1 4).continuous).add (continuous_const.mul (sl 1 2).continuous)
    have hV10 : Continuous fun z ↦ V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2 :=
      hV3uc.mul ((sl 1 0).continuous.pow 2)
    have h1 := periodicInnerProd_add_left (ii_prod_nf ha hξ3_4.continuous)
      (ii_prod_nf hV10 hξ3_4.continuous)
    have l14 := ii_left_const_nf (sl 1 4).continuous hξ3_4.continuous (4 * k₀ ^ 3)
    have l12 := ii_left_const_nf (sl 1 2).continuous hξ3_4.continuous (2 * σ * k₀)
    have l04 := ii_left_const_nf (sl 0 4).continuous hξ3_4.continuous (12 * k₀ ^ 2)
    have l02 := ii_left_const_nf (sl 0 2).continuous hξ3_4.continuous (2 * σ)
    rw [periodicInnerProd_add_left l14 l12, periodicInnerProd_smul_left,
      periodicInnerProd_smul_left] at h1 ⊢
    rw [periodicInnerProd_add_left l04 l02, periodicInnerProd_smul_left,
      periodicInnerProd_smul_left]
    have hsum_eq : periodicInnerProd (fun z ↦ 8 * k₀ ^ 3 * familyMixedDeriv û 1 4 k₀ z +
        12 * k₀ ^ 2 * familyMixedDeriv û 0 4 k₀ z +
        4 * σ * k₀ * familyMixedDeriv û 1 2 k₀ z + 2 * σ * familyMixedDeriv û 0 2 k₀ z +
        V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2) ξ₃.1 =
      8 * k₀ ^ 3 * periodicInnerProd (familyMixedDeriv û 1 4 k₀) ξ₃.1 +
      12 * k₀ ^ 2 * periodicInnerProd (familyMixedDeriv û 0 4 k₀) ξ₃.1 +
      4 * σ * k₀ * periodicInnerProd (familyMixedDeriv û 1 2 k₀) ξ₃.1 +
      2 * σ * periodicInnerProd (familyMixedDeriv û 0 2 k₀) ξ₃.1 +
      periodicInnerProd (fun z ↦ V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2) ξ₃.1 := by
      have k8 := ii_left_const_nf (sl 1 4).continuous hξ3_4.continuous (8 * k₀ ^ 3)
      have k12 := ii_left_const_nf (sl 0 4).continuous hξ3_4.continuous (12 * k₀ ^ 2)
      have k4 := ii_left_const_nf (sl 1 2).continuous hξ3_4.continuous (4 * σ * k₀)
      have k2 := ii_left_const_nf (sl 0 2).continuous hξ3_4.continuous (2 * σ)
      have kV := ii_prod_nf hV10 hξ3_4.continuous
      rw [periodicInnerProd_add_left (ii_add_mul_nf (ii_add_mul_nf (ii_add_mul_nf k8 k12) k4) k2)
          kV,
        periodicInnerProd_add_left (ii_add_mul_nf (ii_add_mul_nf k8 k12) k4) k2,
        periodicInnerProd_add_left (ii_add_mul_nf k8 k12) k4,
        periodicInnerProd_add_left k8 k12,
        periodicInnerProd_smul_left, periodicInnerProd_smul_left,
        periodicInnerProd_smul_left, periodicInnerProd_smul_left]
    rw [hsum_eq]; linear_combination -h1
  have h01_02 : periodicInnerProd (familyMixedDeriv û 0 1 k₀) (familyMixedDeriv û 0 2 k₀) = 0 := by
    have h0 := periodicInnerProd_self_deriv_eq_zero (familyMixedDeriv_periodic hI hper 0 1 hk)
      ((sl 0 1).of_le (by norm_num))
    rw [show deriv (familyMixedDeriv û 0 1 k₀) = familyMixedDeriv û 0 2 k₀ from
      funext fun z ↦ (familyMixedDeriv_succ_snd û 0 1 k₀ z).symm] at h0
    exact h0
  have c4 : Continuous fun z ↦ 4 * k₀ ^ 3 * iteratedDeriv 4 ξ₄.1 z +
      2 * σ * k₀ * iteratedDeriv 2 ξ₄.1 z +
      V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₄.1 z :=
    ((continuous_const.mul (hξ4_4.continuous_iteratedDeriv 4 le_rfl)).add
      (continuous_const.mul (hξ4_4.continuous_iteratedDeriv 2 (by norm_num)))).add
      ((hV3uc.mul (sl 1 0).continuous).mul hξ4_4.continuous)
  have cK : Continuous fun z ↦ 4 * k₀ ^ 3 * iteratedDeriv 3 ξ₃k.1 z + 2 * σ * k₀ * deriv ξ₃k.1 z :=
    (continuous_const.mul (hξk_4.continuous_iteratedDeriv 3 (by norm_num))).add
      (continuous_const.mul (hξk_4.continuous_deriv (by norm_num)))
  have c3 : Continuous fun z ↦ 12 * k₀ ^ 2 * iteratedDeriv 3 ξ₃.1 z + 2 * σ * deriv ξ₃.1 z :=
    (continuous_const.mul (hξ3_4.continuous_iteratedDeriv 3 (by norm_num))).add
      (continuous_const.mul (hξ3_4.continuous_deriv (by norm_num)))
  have cU : Continuous fun z ↦ 6 * k₀ ^ 2 * familyMixedDeriv û 2 2 k₀ z +
      σ * familyMixedDeriv û 2 0 k₀ z + 16 * k₀ * familyMixedDeriv û 1 2 k₀ z +
      4 * familyMixedDeriv û 0 2 k₀ z :=
    (((continuous_const.mul (sl 2 2).continuous).add (continuous_const.mul (sl 2 0).continuous)).add
      (continuous_const.mul (sl 1 2).continuous)).add (continuous_const.mul (sl 0 2).continuous)
  have hsolv_eq : solvQQ2 σ k₀ V''' û ξ₃.1 ξ₃k.1 ξ₄.1 = fun z ↦
      (((4 * k₀ ^ 3 * iteratedDeriv 4 ξ₄.1 z + 2 * σ * k₀ * iteratedDeriv 2 ξ₄.1 z +
          V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₄.1 z) +
        (4 * k₀ ^ 3 * iteratedDeriv 3 ξ₃k.1 z + 2 * σ * k₀ * deriv ξ₃k.1 z)) +
        (12 * k₀ ^ 2 * iteratedDeriv 3 ξ₃.1 z + 2 * σ * deriv ξ₃.1 z)) +
      (6 * k₀ ^ 2 * familyMixedDeriv û 2 2 k₀ z + σ * familyMixedDeriv û 2 0 k₀ z +
        16 * k₀ * familyMixedDeriv û 1 2 k₀ z + 4 * familyMixedDeriv û 0 2 k₀ z) :=
    funext fun z ↦ by simp only [solvQQ2_apply]; ring
  rw [show deriv (û k₀) = familyMixedDeriv û 0 1 k₀ from
      funext fun z ↦ (familyMixedDeriv_zero_one û k₀ z).symm,
    hsolv_eq,
    periodicInnerProd_add_right (ii_mul_add_nf (ii_mul_add_nf
      (ii_prod_nf (sl 0 1).continuous c4) (ii_prod_nf (sl 0 1).continuous cK))
      (ii_prod_nf (sl 0 1).continuous c3)) (ii_prod_nf (sl 0 1).continuous cU),
    periodicInnerProd_add_right (ii_mul_add_nf
      (ii_prod_nf (sl 0 1).continuous c4) (ii_prod_nf (sl 0 1).continuous cK))
      (ii_prod_nf (sl 0 1).continuous c3),
    periodicInnerProd_add_right (ii_prod_nf (sl 0 1).continuous c4)
      (ii_prod_nf (sl 0 1).continuous cK),
    hξ4_piece, hA, hξ3_piece]
  have hU_exp : periodicInnerProd (familyMixedDeriv û 0 1 k₀)
        (fun z ↦ 6 * k₀ ^ 2 * familyMixedDeriv û 2 2 k₀ z + σ * familyMixedDeriv û 2 0 k₀ z +
          16 * k₀ * familyMixedDeriv û 1 2 k₀ z + 4 * familyMixedDeriv û 0 2 k₀ z) =
      6 * k₀ ^ 2 * periodicInnerProd (familyMixedDeriv û 0 1 k₀) (familyMixedDeriv û 2 2 k₀) +
      σ * periodicInnerProd (familyMixedDeriv û 0 1 k₀) (familyMixedDeriv û 2 0 k₀) +
      16 * k₀ * periodicInnerProd (familyMixedDeriv û 0 1 k₀) (familyMixedDeriv û 1 2 k₀) := by
    have j1 := ii_const_prod_nf (sl 0 1).continuous (sl 2 2).continuous (6 * k₀ ^ 2)
    have j2 := ii_const_prod_nf (sl 0 1).continuous (sl 2 0).continuous σ
    have j3 := ii_const_prod_nf (sl 0 1).continuous (sl 1 2).continuous (16 * k₀)
    have j4 := ii_const_prod_nf (sl 0 1).continuous (sl 0 2).continuous 4
    rw [periodicInnerProd_add_right (ii_mul_add_nf (ii_mul_add_nf j1 j2) j3) j4,
      periodicInnerProd_add_right (ii_mul_add_nf j1 j2) j3, periodicInnerProd_add_right j1 j2,
      periodicInnerProd_smul_right, periodicInnerProd_smul_right,
      periodicInnerProd_smul_right, periodicInnerProd_smul_right, h01_02, mul_zero, add_zero]
  rw [hU_exp]
  linear_combination hξ₃_tot + periodicInnerProd_uz_xi3Forcing_sum hI hk hu hper

/-- **Unconditional `O(ε⁴)` `Solv` orthogonality (`⟪û_z, normalFormSolv⟫ = 0`, `(B-3)`)**:
holds for every solution family of `(3.2)` with `L(0) ξ₃ = rhs_{ξ₃}`, `xi3DerivResidual = 0`,
and `L(0) ξ₄ = xi4Forcing`, without requiring `A_k = 0` or `A_{kk} = 0`. -/
theorem periodicInnerProd_uz_normalFormSolv_eq_zero {σ k₀ : ℝ}
    {V' V'' V''' V'''' V''''' : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hk : k₀ ∈ I)
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hV3 : ∀ y, HasDerivAt V''' (V'''' y) y) (hV4 : ∀ y, HasDerivAt V'''' (V''''' y) y)
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    (q : ℝ → ℝ) {ξ₃ ξ₃k ξ₄ : SmoothPeriodic}
    (hξ₃ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₃.1 z = xi3Forcing σ k₀ û z)
    (hξ₃k : ∀ z, xi3DerivResidual σ k₀ V'' V''' û ξ₃.1 ξ₃k.1 z = 0)
    (hξ₄ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₄.1 z = xi4Forcing σ k₀ û ξ₃.1 z) (X : ℝ) :
    periodicInnerProd (deriv (û k₀))
      (normalFormSolv σ k₀ V'' V''' V'''' V''''' û q ξ₃.1 ξ₃k.1 ξ₄.1 X) = 0 := by
  have hV3c : Continuous V''' := continuous_iff_continuousAt.2 fun y ↦ (hV3 y).continuousAt
  let sl (n m : ℕ) := contDiff_familyMixedDeriv_slice hI hk (hu.of_le (by simp))
    (r := 4) (n := n) (m := m) le_rfl
  have hξ3_4 := smoothPeriodic_contDiff_nat ξ₃ 4
  have hξ4_4 := smoothPeriodic_contDiff_nat ξ₄ 4
  have hξk_4 := smoothPeriodic_contDiff_nat ξ₃k 4
  have hV3uc : Continuous fun z ↦ V''' (û k₀ z) := hV3c.comp (contDiff_slice_fst hk hu).continuous
  have hcQ1 : Continuous (solvQ1Sq σ k₀ V''' û ξ₃.1 ξ₃k.1) := by
    simp only [solvQ1Sq_def]
    exact ((((((((continuous_const.mul (hξk_4.continuous_iteratedDeriv 3 (by norm_num))).add
      (continuous_const.mul (hξk_4.continuous_deriv (by norm_num)))).add
      (continuous_const.mul (hξ3_4.continuous_iteratedDeriv 3 (by norm_num)))).add
      (continuous_const.mul (hξ3_4.continuous_deriv (by norm_num)))).add
      (continuous_const.mul (sl 2 2).continuous)).add
      (continuous_const.mul (sl 2 0).continuous)).add
      (continuous_const.mul (sl 1 2).continuous)).add
      (continuous_const.mul (sl 0 2).continuous)).add
      ((continuous_const.mul hV3uc).mul (hξ3_4.continuous.pow 2))
  have hcQ2 : Continuous (solvQQ2 σ k₀ V''' û ξ₃.1 ξ₃k.1 ξ₄.1) := by
    simp only [solvQQ2_def]
    exact ((((((((((continuous_const.mul (hξ4_4.continuous_iteratedDeriv 4 le_rfl)).add
      (continuous_const.mul (hξ4_4.continuous_iteratedDeriv 2 (by norm_num)))).add
      (continuous_const.mul (hξk_4.continuous_iteratedDeriv 3 (by norm_num)))).add
      (continuous_const.mul (hξk_4.continuous_deriv (by norm_num)))).add
      (continuous_const.mul (hξ3_4.continuous_iteratedDeriv 3 (by norm_num)))).add
      (continuous_const.mul (hξ3_4.continuous_deriv (by norm_num)))).add
      (continuous_const.mul (sl 2 2).continuous)).add
      (continuous_const.mul (sl 2 0).continuous)).add
      (continuous_const.mul (sl 1 2).continuous)).add
      (continuous_const.mul (sl 0 2).continuous)).add
      ((hV3uc.mul (sl 1 0).continuous).mul hξ4_4.continuous)
  have hfn : normalFormSolv σ k₀ V'' V''' V'''' V''''' û q ξ₃.1 ξ₃k.1 ξ₄.1 X = fun z ↦
      deriv q X ^ 2 * solvQ1Sq σ k₀ V''' û ξ₃.1 ξ₃k.1 z +
      (q X * iteratedDeriv 2 q X) * solvQQ2 σ k₀ V''' û ξ₃.1 ξ₃k.1 ξ₄.1 z := funext fun z ↦ by
    have h4 := pdeParamDeriv4_eq_zero hI hk hu hV1 hV2 hV3 hV4 hres z
    simp only [normalFormSolv_apply, h4, mul_zero, zero_add]
  have cuz : Continuous (deriv (û k₀)) := (contDiff_slice_fst hk hu).continuous_deriv (by simp)
  rw [hfn, periodicInnerProd_add_right (ii_const_prod_nf cuz hcQ1 _) (ii_const_prod_nf cuz hcQ2 _),
    periodicInnerProd_smul_right, periodicInnerProd_smul_right,
    periodicInnerProd_uz_solvQ1Sq_eq_zero hI hk hu hV1 hV2 hV3c hper hres hξ₃ hξ₃k,
    periodicInnerProd_uz_solvQQ2_eq_zero hI hk hu hV1 hV2 hV3c hper hres hξ₃ hξ₃k hξ₄,
    mul_zero, mul_zero, add_zero]

end SolvOrthogonality

end Papers.arxiv_2602_05680
