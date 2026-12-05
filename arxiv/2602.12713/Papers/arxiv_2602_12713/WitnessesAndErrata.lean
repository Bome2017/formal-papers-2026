module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gérard Letac, Mauro Piccioni, Jacek
   Wesołowski, "GIG random matrices and a Yang-Baxter extension of the Matsumoto-Yor property",
   arXiv:2602.12713, https://arxiv.org/abs/2602.12713. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MatrixVariateGIG
public import Papers.arxiv_2602_12713.Characterization
public import Papers.arxiv_2602_12713.Defs
public import Papers.arxiv_2602_12713.JacobianAndDirect
public import Papers.arxiv_2602_12713.YangBaxter

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.SpecialFunctions.MultivariateGamma.Integral

/-!
# Joint Non-Vacuity Witnesses and Errata Counterexamples (`arXiv:2602.12713`)

This module provides compiling `2 × 2` genuine-carrier witnesses and counterexamples for
Letac, Piccioni, and Wesołowski (`arXiv:2602.12713`), proved under standard Lean axioms:

1. **Joint non-vacuity witness (`mgig_characterization_and_yb_joint_witness`)**: inhabits
   `direc_mgig`, `chara_mgig`, `charac_mgig`, and `symPhi_yangBaxter` simultaneously on
   non-trivial `2 × 2` matrix parameters (including non-commuting matrices `x₀ * y₀ ≠ y₀ * x₀`).
2. **Erratum 1 counterexample (`chara_without_UV_indep_counterexample`)**: shows Theorem 1.2
fails as stated without the independence hypothesis `IndepFun U V P`.
3. **Erratum 2 counterexample (`charac_zero_beta_counterexample`)**: shows Theorem 2.1 fails for
`α = 1, β = 0` (`α, β ≥ 0` distinct, matrix Matsumoto-Yor case),
   where `X ~ MGIG(-2, I, I)` and `Y ~ Wishart(2, I)` yield independent `(U, V) = symPsi 1 0 (X, Y)`
   yet `Y` is not an `MGIG` law with positive-definite parameters.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Pointwise Topology

namespace Papers.arxiv_2602_12713

private abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℝ

section Helpers

private def symId (r : ℕ) : SymMat r := ⟨1, Matrix.isHermitian_one⟩

private lemma symId_mem (r : ℕ) : symId r ∈ posDefCone r := Matrix.PosDef.one

private lemma symId_smul_mem {r : ℕ} {t : ℝ} (ht : 0 < t) : t • symId r ∈ posDefCone r :=
  Matrix.PosDef.one.smul ht

private lemma contDiff_coe_det (r : ℕ) :
    ContDiff ℝ 2 (fun x : SymMat r ↦ (x : Mat r).det) := by
  refine ContDiff.matrix_det fun i j ↦ ?_
  let L : SymMat r →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ (x : Mat r) i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact L.toContinuousLinearMap.contDiff

private lemma contDiff_trace_mul {r : ℕ} (M : Mat r) :
    ContDiff ℝ 2 (fun x : SymMat r ↦ (M * (x : Mat r)).trace) := by
  let L : SymMat r →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ (M * (x : Mat r)).trace
      map_add' := fun x y ↦ by rw [Submodule.coe_add, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [Submodule.coe_smul_of_tower, mul_smul_comm, Matrix.trace_smul, smul_eq_mul] }
  exact L.toContinuousLinearMap.contDiff

private lemma contDiffOn_trace_mul_inv {r : ℕ} (M : Mat r) :
    ContDiffOn ℝ 2 (fun x : SymMat r ↦ (M * (x : Mat r)⁻¹).trace) (posDefCone r) := by
  have hcomp : ContDiffOn ℝ 2
      (fun x : SymMat r ↦ (M * (TauCeti.symmetricInv x : Mat r)).trace) (posDefCone r) :=
    (contDiff_trace_mul M).comp_contDiffOn (contDiffOn_symmetricInv r)
  refine hcomp.congr fun x _ ↦ ?_
  rw [TauCeti.coe_symmetricInv]

private lemma contDiffOn_mgigPDFReal {r : ℕ} (lam : ℝ) {a b : Mat r}
    (ha : a.PosDef) (hb : b.PosDef) :
    ContDiffOn ℝ 2 (ProbabilityTheory.mgigPDFReal lam a b) (posDefCone r) := by
  have hdet_pow : ContDiffOn ℝ 2
      (fun x : SymMat r ↦ (x : Mat r).det ^ (lam - ((r : ℝ) + 1) / 2)) (posDefCone r) :=
    (contDiff_coe_det r).contDiffOn.rpow_const_of_ne fun _ hx ↦ hx.det_pos.ne'
  have hexp : ContDiffOn ℝ 2
      (fun x : SymMat r ↦ Real.exp (-(a * (x : Mat r)).trace - (b * (x : Mat r)⁻¹).trace))
      (posDefCone r) :=
    (((contDiff_trace_mul a).contDiffOn.neg).sub (contDiffOn_trace_mul_inv b)).exp
  refine ((hdet_pow.mul hexp).div_const (ProbabilityTheory.mgigNormConst lam a b)).congr
    fun x hx ↦ ?_
  exact ProbabilityTheory.mgigPDFReal_of_posDef lam ha hb hx

private lemma trace_posDef_pos {r : ℕ} (hr : 0 < r) {d : Mat r} (hd : d.PosDef) :
    0 < d.trace := by
  rw [Matrix.trace]
  exact Finset.sum_pos (fun i _ ↦ hd.diag_pos) ⟨⟨0, hr⟩, Finset.mem_univ _⟩

private lemma det_smul_symId2 {t : ℝ} : ((t • symId 2 : SymMat 2) : Mat 2).det = t ^ 2 := by
  rw [Submodule.coe_smul_of_tower]
  change (t • (1 : Mat 2)).det = t ^ 2
  rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]

private lemma trace_mul_smul_symId2 (M : Mat 2) (t : ℝ) :
    (M * ((t • symId 2 : SymMat 2) : Mat 2)).trace = M.trace * t := by
  rw [Submodule.coe_smul_of_tower]
  change (M * (t • (1 : Mat 2))).trace = M.trace * t
  rw [mul_smul_comm, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, mul_comm]

private lemma trace_mul_inv_smul_symId2 (M : Mat 2) {t : ℝ} (ht : t ≠ 0) :
    (M * ((t • symId 2 : SymMat 2) : Mat 2)⁻¹).trace = M.trace / t := by
  rw [Submodule.coe_smul_of_tower]
  change (M * (t • (1 : Mat 2))⁻¹).trace = M.trace / t
  have hinv : (t • (1 : Mat 2))⁻¹ = t⁻¹ • (1 : Mat 2) := Matrix.inv_eq_left_inv <| by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ ht, one_smul, Matrix.one_mul]
  rw [hinv, mul_smul_comm, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, div_eq_mul_inv,
    mul_comm]

private lemma trace_smul_symId2 (t : ℝ) :
    ((t • symId 2 : SymMat 2) : Mat 2).trace = 2 * t := by
  simpa [Matrix.one_mul, Matrix.trace_one, Fintype.card_fin, mul_comm] using
    trace_mul_smul_symId2 (1 : Mat 2) t

private lemma trace_inv_smul_symId2 {t : ℝ} (ht : t ≠ 0) :
    ((t • symId 2 : SymMat 2) : Mat 2)⁻¹.trace = 2 / t := by
  simpa [Matrix.one_mul, Matrix.trace_one, Fintype.card_fin] using
    trace_mul_inv_smul_symId2 (1 : Mat 2) ht

private lemma cubic_log_eq_zero_contradiction {c₀ c₁ c₂ c₃ c₄ : ℝ}
    (hpos : 0 < c₃ ∨ c₄ ≠ 0)
    (h : ∀ t : ℝ, 0 < t → c₀ + c₁ * Real.log t + c₂ * t + c₃ / t + c₄ * t ^ 2 = 0) :
    False := by
  let φ : ℝ → ℝ := fun t ↦ c₀ + c₁ * Real.log t + c₂ * t + c₃ / t + c₄ * t ^ 2
  have hderiv : ∀ t : ℝ, 0 < t →
      2 * c₄ * t ^ 3 + c₂ * t ^ 2 + c₁ * t - c₃ = 0 := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ c₀ + c₁ * Real.log s) (0 + c₁ * t⁻¹) t :=
      (hasDerivAt_const t c₀).add ((Real.hasDerivAt_log ht.ne').const_mul c₁)
    have h2 : HasDerivAt (fun s : ℝ ↦ c₀ + c₁ * Real.log s + c₂ * s)
        (0 + c₁ * t⁻¹ + c₂ * 1) t :=
      h1.add ((hasDerivAt_id t).const_mul c₂)
    have h3 : HasDerivAt (fun s : ℝ ↦ c₀ + c₁ * Real.log s + c₂ * s + c₃ / s)
        (0 + c₁ * t⁻¹ + c₂ * 1 + c₃ * (-(t ^ 2)⁻¹)) t := by
      have h3' := h2.add ((hasDerivAt_inv ht.ne').const_mul c₃)
      exact h3'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        simp [div_eq_mul_inv])
    have h4 : HasDerivAt φ
        (0 + c₁ * t⁻¹ + c₂ * 1 + c₃ * (-(t ^ 2)⁻¹) + c₄ * ((2 : ℕ) * t ^ 1)) t :=
      h3.add ((hasDerivAt_pow 2 t).const_mul c₄)
    have hzero : HasDerivAt φ 0 t :=
      (hasDerivAt_const t 0).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ h s hs)
    have hd := h4.unique hzero
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
    calc
      2 * c₄ * t ^ 3 + c₂ * t ^ 2 + c₁ * t - c₃
          = t ^ 2 * (0 + c₁ * t⁻¹ + c₂ * 1 + c₃ * (-(t ^ 2)⁻¹) +
              c₄ * ((2 : ℕ) * t ^ 1)) := by
            push_cast
            field_simp [ht.ne', ht2]
            ring
      _ = t ^ 2 * 0 := by rw [hd]
      _ = 0 := mul_zero _
  have h1 := hderiv 1 (by norm_num)
  have h2 := hderiv 2 (by norm_num)
  have h3 := hderiv 3 (by norm_num)
  have h4 := hderiv 4 (by norm_num)
  norm_num at h1 h2 h3 h4
  rcases hpos with hc3 | hc4
  · exact hc3.ne' (by linarith)
  · exact hc4 (by linarith)

private lemma eqOn_cone_of_withDensity_eq {r : ℕ} {f g : SymMat r → ℝ}
    (hf_cont : ContinuousOn f (posDefCone r)) (hg_cont : ContinuousOn g (posDefCone r))
    (hf_nn : ∀ x ∈ posDefCone r, 0 ≤ f x) (hg_nn : ∀ x ∈ posDefCone r, 0 ≤ g x)
    (heq :
      ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).withDensity
          (fun x ↦ ENNReal.ofReal (f x)) =
      ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).withDensity
          (fun x ↦ ENNReal.ofReal (g x))) :
    Set.EqOn f g (posDefCone r) := by
  have hcone_meas : MeasurableSet (posDefCone r) := TauCeti.measurableSet_posDefMatrix r
  have hae_enn := (withDensity_eq_iff_of_sigmaFinite
    (hf_cont.aemeasurable hcone_meas).ennreal_ofReal
    (hg_cont.aemeasurable hcone_meas).ennreal_ofReal).mp heq
  have hae_real : f =ᵐ[(TauCeti.symmetricLebesgue r).restrict (posDefCone r)] g := by
    filter_upwards [hae_enn, ae_restrict_mem hcone_meas] with x hx hxc
    exact (ENNReal.ofReal_eq_ofReal_iff (hf_nn x hxc) (hg_nn x hxc)).mp hx
  exact MeasureTheory.Measure.eqOn_open_of_ae_eq hae_real
    (TauCeti.isOpen_posDefMatrix r) hf_cont hg_cont

private lemma isProbabilityMeasure_of_integral_one {r : ℕ} {k : SymMat r → ℝ}
    (hk_pos : ∀ x ∈ posDefCone r, 0 < k x)
    (hk_int : IntegrableOn k (posDefCone r) (TauCeti.symmetricLebesgue r)) :
    let Z : ℝ := ∫ x in posDefCone r, k x ∂TauCeti.symmetricLebesgue r
    let f : SymMat r → ℝ := fun x ↦ k x / Z
    0 < Z ∧
      IsProbabilityMeasure
        (((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).withDensity
          (fun x ↦ ENNReal.ofReal (f x))) := by
  intro Z f
  have hcone_meas : MeasurableSet (posDefCone r) := TauCeti.measurableSet_posDefMatrix r
  have hZ_pos : 0 < Z := by
    dsimp only [Z]
    rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ hk_int]
    · have hsupp : Function.support k ∩ posDefCone r = posDefCone r := by
        ext x
        simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
        intro hx
        exact (hk_pos x hx).ne'
      rw [hsupp]
      exact (TauCeti.isOpen_posDefMatrix r).measure_pos (TauCeti.symmetricLebesgue r)
        ⟨symId r, symId_mem r⟩
    · filter_upwards [ae_restrict_mem hcone_meas] with x hx
      exact (hk_pos x hx).le
  refine ⟨hZ_pos, ⟨?_⟩⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hf_int : IntegrableOn f (posDefCone r) (TauCeti.symmetricLebesgue r) :=
    hk_int.div_const Z
  change ∫⁻ x in posDefCone r, ENNReal.ofReal (f x) ∂TauCeti.symmetricLebesgue r = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int ?_,
    integral_div, div_self hZ_pos.ne', ENNReal.ofReal_one]
  filter_upwards [ae_restrict_mem hcone_meas] with x hx
  exact (div_pos (hk_pos x hx) hZ_pos).le

end Helpers

/-! ### 1. Joint Non-Vacuity Witness -/

section JointWitness

private def mat2 (a b c d : ℝ) : Mat 2 :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

private def ybMatX : Mat 2 := mat2 2 1 1 2
private def ybMatY : Mat 2 := mat2 3 1 1 1
private def ybMatZ : Mat 2 := mat2 2 0 0 5

private lemma ybMatX_posDef : ybMatX.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ybMatX, mat2]
  · have hv0 : v 0 ^ 2 + v 1 ^ 2 > 0 := by
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := fun h1 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
        nlinarith [sq_pos_of_ne_zero h1]
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
    have hcalc : star v ⬝ᵥ (ybMatX *ᵥ v) = (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 := by
      simp [ybMatX, mat2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    linarith [sq_nonneg (v 0 + v 1)]

private lemma ybMatY_posDef : ybMatY.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ybMatY, mat2]
  · have hcalc : star v ⬝ᵥ (ybMatY *ᵥ v) = 2 * v 0 ^ 2 + (v 0 + v 1) ^ 2 := by
      simp [ybMatY, mat2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
      rw [hcalc, h0]
      nlinarith [sq_pos_of_ne_zero h1]
    · rw [hcalc]
      nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 0 + v 1)]

private lemma ybMatZ_posDef : ybMatZ.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ybMatZ, mat2]
  · have hcalc : star v ⬝ᵥ (ybMatZ *ᵥ v) = 2 * v 0 ^ 2 + 5 * v 1 ^ 2 := by
      simp [ybMatZ, mat2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
      rw [hcalc, h0]
      nlinarith [sq_pos_of_ne_zero h1]
    · rw [hcalc]
      nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]

/-- **Joint non-vacuity witness** on `r = 2`: simultaneously inhabits `direc_mgig`, `chara_mgig`,
`charac_mgig`, and a non-commuting `symPhi_yangBaxter` triple `(x₀, y₀, z₀)` with
`x₀ * y₀ ≠ y₀ * x₀`. -/
theorem mgig_characterization_and_yb_joint_witness :
    let a : SymMat 2 := (2 : ℝ) • (⟨1, Matrix.isHermitian_one⟩ : SymMat 2)
    let b : SymMat 2 := ⟨1, Matrix.isHermitian_one⟩
    let P : Measure (SymMat 2 × SymMat 2) :=
      (ProbabilityTheory.mgigMeasure 1
          ((1 : ℝ) • (a : Matrix (Fin 2) (Fin 2) ℝ)) b).prod
        (ProbabilityTheory.mgigMeasure 1
          ((2 : ℝ) • (b : Matrix (Fin 2) (Fin 2) ℝ)) a)
    let X : SymMat 2 × SymMat 2 → SymMat 2 := Prod.fst
    let Y : SymMat 2 × SymMat 2 → SymMat 2 := Prod.snd
    let U : SymMat 2 × SymMat 2 → SymMat 2 := fun ω ↦ (symPhi 1 2 (X ω) (Y ω)).1
    let V : SymMat 2 × SymMat 2 → SymMat 2 := fun ω ↦ (symPhi 1 2 (X ω) (Y ω)).2
    let x₀ : SymMat 2 :=
      ⟨Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2,
        by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    let y₀ : SymMat 2 :=
      ⟨Matrix.of fun i j ↦ match i, j with | 0, 0 => 3 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 1,
        by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    let z₀ : SymMat 2 :=
      ⟨Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 5,
        by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    IsProbabilityMeasure P ∧
      ProbabilityTheory.IndepFun X Y P ∧
      ProbabilityTheory.IndepFun U V P ∧
      ((x₀ : Matrix (Fin 2) (Fin 2) ℝ) * (y₀ : Matrix (Fin 2) (Fin 2) ℝ) ≠
        (y₀ : Matrix (Fin 2) (Fin 2) ℝ) * (x₀ : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      symYbF12 1 2 (symYbF13 1 3 (symYbF23 2 3 (x₀, y₀, z₀))) =
        symYbF23 2 3 (symYbF13 1 3 (symYbF12 1 2 (x₀, y₀, z₀))) ∧
      (∃ (lam : ℝ) (a' b' : SymMat 2), a' ∈ posDefCone 2 ∧ b' ∈ posDefCone 2 ∧
        P.map X =
          ProbabilityTheory.mgigMeasure lam ((1 : ℝ) • (a' : Matrix (Fin 2) (Fin 2) ℝ)) b' ∧
        P.map Y =
          ProbabilityTheory.mgigMeasure lam ((2 : ℝ) • (b' : Matrix (Fin 2) (Fin 2) ℝ)) a' ∧
        P.map U =
          ProbabilityTheory.mgigMeasure lam ((1 : ℝ) • (b' : Matrix (Fin 2) (Fin 2) ℝ)) a' ∧
        P.map V =
          ProbabilityTheory.mgigMeasure lam ((2 : ℝ) • (a' : Matrix (Fin 2) (Fin 2) ℝ)) b') ∧
      (∃ (lam : ℝ) (a' b' : SymMat 2), a' ∈ posDefCone 2 ∧ b' ∈ posDefCone 2 ∧
        P.map X =
          ProbabilityTheory.mgigMeasure lam ((1 : ℝ) • (a' : Matrix (Fin 2) (Fin 2) ℝ)) b' ∧
        P.map (TauCeti.symmetricInv ∘ Y) =
          ProbabilityTheory.mgigMeasure (-lam) a'
            ((2 : ℝ) • (b' : Matrix (Fin 2) (Fin 2) ℝ)) ∧
        P.map U =
          ProbabilityTheory.mgigMeasure lam ((1 : ℝ) • (b' : Matrix (Fin 2) (Fin 2) ℝ)) a' ∧
        P.map (TauCeti.symmetricInv ∘ V) =
          ProbabilityTheory.mgigMeasure (-lam) b'
            ((2 : ℝ) • (a' : Matrix (Fin 2) (Fin 2) ℝ))) := by
  intro a b P X Y U V x₀ y₀ z₀
  have ha : a ∈ posDefCone 2 := symId_smul_mem (r := 2) two_pos
  have hb : b ∈ posDefCone 2 := symId_mem 2
  have h1a : ((1 : ℝ) • (a : Mat 2)).PosDef := ha.smul zero_lt_one
  have h2b : ((2 : ℝ) • (b : Mat 2)).PosDef := hb.smul two_pos
  have hP₁ :
      IsProbabilityMeasure (ProbabilityTheory.mgigMeasure 1 ((1 : ℝ) • (a : Mat 2)) b) :=
    ProbabilityTheory.isProbabilityMeasure_mgigMeasure 1 h1a hb
  have hP₂ :
      IsProbabilityMeasure (ProbabilityTheory.mgigMeasure 1 ((2 : ℝ) • (b : Mat 2)) a) :=
    ProbabilityTheory.isProbabilityMeasure_mgigMeasure 1 h2b ha
  have hP_prob : IsProbabilityMeasure P := by infer_instance
  have hXY_indep : ProbabilityTheory.IndepFun X Y P :=
    ProbabilityTheory.indepFun_prod measurable_id measurable_id
  have hX_law : P.map X = ProbabilityTheory.mgigMeasure 1 ((1 : ℝ) • (a : Mat 2)) b := by
    simp [P, X]
  have hY_law : P.map Y = ProbabilityTheory.mgigMeasure 1 ((2 : ℝ) • (b : Mat 2)) a := by
    dsimp only [P, Y]
    rw [Measure.map_snd_prod, hP₁.measure_univ, one_smul]
  obtain ⟨hUV_indep, hU_law, hV_law⟩ :=
    direc_mgig ha hb zero_lt_one two_pos measurable_fst measurable_snd rfl rfl
      hXY_indep hX_law hY_law
  have hnoncomm :
      (x₀ : Mat 2) * (y₀ : Mat 2) ≠ (y₀ : Mat 2) * (x₀ : Mat 2) := by
    intro heq
    have h01 := congrArg (fun M : Mat 2 ↦ M 0 1) heq
    norm_num [x₀, y₀, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hyb := symPhi_yangBaxter (α := 1) (β := 2) (γ := 3) (x := x₀) (y := y₀) (z := z₀)
    ybMatX_posDef ybMatY_posDef ybMatZ_posDef (by norm_num) (by norm_num) (by norm_num)
  have hX_dens : P.map X =
      ((TauCeti.symmetricLebesgue 2).restrict (posDefCone 2)).withDensity
        (fun x ↦ ENNReal.ofReal
          (ProbabilityTheory.mgigPDFReal 1 ((1 : ℝ) • (a : Mat 2)) b x)) := by
    rw [hX_law, ProbabilityTheory.mgigMeasure_eq_withDensity_restrict_posDef 1 h1a hb]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact ProbabilityTheory.mgigPDF_eq_ofReal 1 _ _ x
  have hY_dens : P.map Y =
      ((TauCeti.symmetricLebesgue 2).restrict (posDefCone 2)).withDensity
        (fun y ↦ ENNReal.ofReal
          (ProbabilityTheory.mgigPDFReal 1 ((2 : ℝ) • (b : Mat 2)) a y)) := by
    rw [hY_law, ProbabilityTheory.mgigMeasure_eq_withDensity_restrict_posDef 1 h2b ha]
    refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
    exact ProbabilityTheory.mgigPDF_eq_ofReal 1 _ _ y
  have hchara := chara_mgig (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (1 : ℝ) ≠ 2) measurable_fst measurable_snd rfl rfl
    (contDiffOn_mgigPDFReal 1 h1a hb) (contDiffOn_mgigPDFReal 1 h2b ha)
    (fun _ hx ↦ (ProbabilityTheory.mgigPDFReal_pos_iff 1 h1a hb).mpr hx)
    (fun _ hy ↦ (ProbabilityTheory.mgigPDFReal_pos_iff 1 h2b ha).mpr hy)
    hXY_indep hX_dens hY_dens hUV_indep
  have hX_pos : ∀ᵐ ω ∂P, X ω ∈ posDefCone 2 := by
    have hae := ProbabilityTheory.ae_posDef_mgigMeasure 1 ((1 : ℝ) • (a : Mat 2)) b
    rw [← hX_law] at hae
    exact ae_of_ae_map measurable_fst.aemeasurable hae
  have hY_pos : ∀ᵐ ω ∂P, Y ω ∈ posDefCone 2 := by
    have hae := ProbabilityTheory.ae_posDef_mgigMeasure 1 ((2 : ℝ) • (b : Mat 2)) a
    rw [← hY_law] at hae
    exact ae_of_ae_map measurable_snd.aemeasurable hae
  obtain ⟨_, _, _, h_laws⟩ :=
    chara_iff_charac zero_le_one (by norm_num : (0 : ℝ) ≤ 2) measurable_fst measurable_snd
      hX_pos hY_pos rfl rfl rfl rfl
  refine ⟨hP_prob, hXY_indep, hUV_indep, hnoncomm, hyb, hchara, ?_⟩
  obtain ⟨lam, a', b', ha', hb', hl1, hl2, hl3, hl4⟩ := hchara
  exact ⟨lam, a', b', ha', hb', (h_laws lam a' b').mp ⟨hl1, hl2, hl3, hl4⟩⟩

end JointWitness

/-! ### 2. Erratum 1 Counterexample (`\label{chara}` without `IndepFun U V P`) -/

section Erratum1Counterexample

private def tiltedQuadKernel (x : SymMat 2) : ℝ :=
  (x : Mat 2).det ^ (-(3 : ℝ) / 2) *
    Real.exp (-((x : Mat 2).trace) ^ 2 - (x : Mat 2).trace - (x : Mat 2)⁻¹.trace)

private lemma tiltedQuadKernel_pos {x : SymMat 2} (hx : x ∈ posDefCone 2) :
    0 < tiltedQuadKernel x :=
  mul_pos (Real.rpow_pos_of_pos hx.det_pos _) (Real.exp_pos _)

private lemma tiltedQuadKernel_contDiffOn :
    ContDiffOn ℝ 2 tiltedQuadKernel (posDefCone 2) := by
  have hdet : ContDiffOn ℝ 2 (fun x : SymMat 2 ↦ (x : Mat 2).det ^ (-(3 : ℝ) / 2))
      (posDefCone 2) :=
    (contDiff_coe_det 2).contDiffOn.rpow_const_of_ne fun _ hx ↦ hx.det_pos.ne'
  have htr : ContDiff ℝ 2 (fun x : SymMat 2 ↦ (x : Mat 2).trace) := by
    simpa [Matrix.one_mul] using contDiff_trace_mul (1 : Mat 2)
  have htrinv : ContDiffOn ℝ 2 (fun x : SymMat 2 ↦ (x : Mat 2)⁻¹.trace) (posDefCone 2) := by
    simpa [Matrix.one_mul] using contDiffOn_trace_mul_inv (1 : Mat 2)
  have hexp : ContDiffOn ℝ 2
      (fun x : SymMat 2 ↦
        Real.exp (-((x : Mat 2).trace) ^ 2 - (x : Mat 2).trace - (x : Mat 2)⁻¹.trace))
      (posDefCone 2) :=
    ((((htr.contDiffOn.pow 2).neg).sub htr.contDiffOn).sub htrinv).exp
  exact hdet.mul hexp

private lemma tiltedQuadKernel_integrableOn :
    IntegrableOn tiltedQuadKernel (posDefCone 2) (TauCeti.symmetricLebesgue 2) := by
  have hcone_meas : MeasurableSet (posDefCone 2) := TauCeti.measurableSet_posDefMatrix 2
  have hker := ProbabilityTheory.integrableOn_mgigKernel_posDef (r := 2) 0
    Matrix.PosDef.one Matrix.PosDef.one
  refine hker.mono'
    (tiltedQuadKernel_contDiffOn.continuousOn.aemeasurable hcone_meas).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hcone_meas] with x hx
  rw [ProbabilityTheory.mgigKernel_of_posDef 0 (1 : Mat 2) 1 hx,
    Real.norm_of_nonneg (tiltedQuadKernel_pos hx).le]
  dsimp only [tiltedQuadKernel]
  rw [show (0 : ℝ) - ((2 : ℕ) + 1 : ℝ) / 2 = -(3 : ℝ) / 2 by norm_num]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (Real.rpow_nonneg hx.det_pos.le _)
  simp only [Matrix.one_mul]
  nlinarith [sq_nonneg (x : Mat 2).trace]

/-- Counterexample showing that the `symPhi` characterization fails without the hypothesis that `U`
and `V` are independent: using `α = 1`, `β = 2`, `r = 2`, and i.i.d. `X, Y` with smooth strictly
positive density proportional to `det(x)^(-3/2) * exp(-tr(x)^2 - tr(x) - tr(x⁻¹))`, all
remaining characterization hypotheses hold, yet `X` does not follow any `MGIG(lam, 1 • a, b)` law
with `a, b ∈ posDefCone 2`. -/
theorem chara_without_UV_indep_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y U V : Ω → SymMat 2) (fX fY : SymMat 2 → ℝ),
      Measurable X ∧ Measurable Y ∧
      (U = fun ω ↦ (symPhi 1 2 (X ω) (Y ω)).1) ∧
      (V = fun ω ↦ (symPhi 1 2 (X ω) (Y ω)).2) ∧
      ContDiffOn ℝ 2 fX (posDefCone 2) ∧ ContDiffOn ℝ 2 fY (posDefCone 2) ∧
      (∀ x ∈ posDefCone 2, 0 < fX x) ∧ (∀ y ∈ posDefCone 2, 0 < fY y) ∧
      ProbabilityTheory.IndepFun X Y P ∧
      P.map X = ((TauCeti.symmetricLebesgue 2).restrict (posDefCone 2)).withDensity
        (fun x ↦ ENNReal.ofReal (fX x)) ∧
      P.map Y = ((TauCeti.symmetricLebesgue 2).restrict (posDefCone 2)).withDensity
        (fun y ↦ ENNReal.ofReal (fY y)) ∧
      ¬ ∃ (lam : ℝ) (a b : SymMat 2), a ∈ posDefCone 2 ∧ b ∈ posDefCone 2 ∧
        P.map X =
          ProbabilityTheory.mgigMeasure lam ((1 : ℝ) • (a : Matrix (Fin 2) (Fin 2) ℝ)) b := by
  let Z : ℝ := ∫ x in posDefCone 2, tiltedQuadKernel x ∂TauCeti.symmetricLebesgue 2
  let f : SymMat 2 → ℝ := fun x ↦ tiltedQuadKernel x / Z
  obtain ⟨hZ_pos, hν_prob⟩ := isProbabilityMeasure_of_integral_one
    (fun _ hx ↦ tiltedQuadKernel_pos hx) tiltedQuadKernel_integrableOn
  let ν : Measure (SymMat 2) :=
    ((TauCeti.symmetricLebesgue 2).restrict (posDefCone 2)).withDensity
      (fun x ↦ ENNReal.ofReal (f x))
  let _ : IsProbabilityMeasure ν := hν_prob
  let P : Measure (SymMat 2 × SymMat 2) := ν.prod ν
  let hP_prob : IsProbabilityMeasure P := inferInstance
  refine ⟨SymMat 2 × SymMat 2, inferInstance, P, hP_prob,
    Prod.fst, Prod.snd,
    fun ω ↦ (symPhi 1 2 ω.1 ω.2).1, fun ω ↦ (symPhi 1 2 ω.1 ω.2).2,
    f, f,
    measurable_fst, measurable_snd, rfl, rfl,
    tiltedQuadKernel_contDiffOn.div_const Z, tiltedQuadKernel_contDiffOn.div_const Z,
    fun _ hx ↦ div_pos (tiltedQuadKernel_pos hx) hZ_pos,
    fun _ hy ↦ div_pos (tiltedQuadKernel_pos hy) hZ_pos,
    ProbabilityTheory.indepFun_prod measurable_id measurable_id,
    by simp [P, ν], by simp [P, ν], ?_⟩
  rintro ⟨lam, a, b, ha, hb, heq⟩
  have hmap_fst : P.map (Prod.fst : SymMat 2 × SymMat 2 → SymMat 2) = ν := by simp [P]
  rw [hmap_fst, ProbabilityTheory.mgigMeasure_eq_withDensity_restrict_posDef lam
    (ha.smul zero_lt_one) hb] at heq
  have heq' :
      ((TauCeti.symmetricLebesgue 2).restrict (posDefCone 2)).withDensity
          (fun x ↦ ENNReal.ofReal (f x)) =
      ((TauCeti.symmetricLebesgue 2).restrict (posDefCone 2)).withDensity
          (fun x ↦ ENNReal.ofReal
            (ProbabilityTheory.mgigPDFReal lam ((1 : ℝ) • (a : Mat 2)) b x)) := by
    calc
      ((TauCeti.symmetricLebesgue 2).restrict (posDefCone 2)).withDensity
            (fun x ↦ ENNReal.ofReal (f x))
          = ν := rfl
      _ = ((TauCeti.symmetricLebesgue 2).restrict (posDefCone 2)).withDensity
            (ProbabilityTheory.mgigPDF lam ((1 : ℝ) • (a : Mat 2)) b) := heq
      _ = ((TauCeti.symmetricLebesgue 2).restrict (posDefCone 2)).withDensity
            (fun x ↦ ENNReal.ofReal
              (ProbabilityTheory.mgigPDFReal lam ((1 : ℝ) • (a : Mat 2)) b x)) := by
          refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
          exact ProbabilityTheory.mgigPDF_eq_ofReal lam _ _ x
  have hEqOn := eqOn_cone_of_withDensity_eq
    (tiltedQuadKernel_contDiffOn.continuousOn.div_const Z)
    (contDiffOn_mgigPDFReal lam (ha.smul zero_lt_one) hb).continuousOn
    (fun _ hx ↦ (div_pos (tiltedQuadKernel_pos hx) hZ_pos).le)
    (fun _ hx ↦ (ProbabilityTheory.mgigPDFReal_pos_iff lam (ha.smul zero_lt_one) hb).mpr hx |>.le)
    heq'
  have hlog : ∀ t : ℝ, 0 < t →
      (Real.log (ProbabilityTheory.mgigNormConst lam ((1 : ℝ) • (a : Mat 2)) b) - Real.log Z) +
        ((-3 - 2 * (lam - (2 + 1) / 2)) * Real.log t) +
        (((1 : ℝ) • (a : Mat 2)).trace - 2) * t +
        ((b : Mat 2).trace - 2) / t +
        (-4 : ℝ) * t ^ 2 = 0 := by
    intro t ht
    have hpt := congrArg Real.log (hEqOn (symId_smul_mem ht))
    have hnorm_pos := ProbabilityTheory.mgigNormConst_pos lam
      (ha.smul (zero_lt_one : (0 : ℝ) < 1)) hb
    have hL : f (t • symId 2) =
        t ^ (-(3 : ℝ)) * Real.exp (-4 * t ^ 2 - 2 * t - 2 / t) / Z := by
      dsimp only [f, tiltedQuadKernel]
      rw [det_smul_symId2, trace_smul_symId2, trace_inv_smul_symId2 ht.ne',
        ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
      norm_num
      ring_nf
    have hR : ProbabilityTheory.mgigPDFReal lam ((1 : ℝ) • (a : Mat 2)) b (t • symId 2) =
        (t ^ (2 * (lam - (2 + 1) / 2)) *
          Real.exp (-(((1 : ℝ) • (a : Mat 2)).trace * t) - (b : Mat 2).trace / t)) /
          ProbabilityTheory.mgigNormConst lam ((1 : ℝ) • (a : Mat 2)) b := by
      rw [ProbabilityTheory.mgigPDFReal_of_posDef lam (ha.smul zero_lt_one) hb
          (symId_smul_mem ht),
        det_smul_symId2, trace_mul_smul_symId2, trace_mul_inv_smul_symId2 _ ht.ne',
        ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
      congr 2
    change Real.log (f (t • symId 2)) = _ at hpt
    rw [hL, hR,
      Real.log_div (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)).ne' hZ_pos.ne',
      Real.log_mul (Real.rpow_pos_of_pos ht _).ne' (Real.exp_pos _).ne',
      Real.log_rpow ht, Real.log_exp,
      Real.log_div (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)).ne' hnorm_pos.ne',
      Real.log_mul (Real.rpow_pos_of_pos ht _).ne' (Real.exp_pos _).ne',
      Real.log_rpow ht, Real.log_exp] at hpt
    dsimp only [Z]
    ring_nf at hpt ⊢
    linarith
  exact cubic_log_eq_zero_contradiction (Or.inr (by norm_num)) hlog

end Erratum1Counterexample

/-! ### 3. Erratum 2 Counterexample (`\label{charac}` at `α = 1, β = 0`) -/

section Erratum2Counterexample

private def wishartKernel (y : SymMat 2) : ℝ :=
  (y : Mat 2).det ^ ((1 : ℝ) / 2) * Real.exp (-((1 : Mat 2) * (y : Mat 2)).trace)

private lemma wishartKernel_pos {y : SymMat 2} (hy : y ∈ posDefCone 2) : 0 < wishartKernel y :=
  mul_pos (Real.rpow_pos_of_pos hy.det_pos _) (Real.exp_pos _)

private lemma wishartKernel_contDiffOn : ContDiffOn ℝ 2 wishartKernel (posDefCone 2) := by
  have hdet : ContDiffOn ℝ 2 (fun y : SymMat 2 ↦ (y : Mat 2).det ^ ((1 : ℝ) / 2))
      (posDefCone 2) :=
    (contDiff_coe_det 2).contDiffOn.rpow_const_of_ne fun _ hy ↦ hy.det_pos.ne'
  exact hdet.mul ((contDiff_trace_mul (1 : Mat 2)).contDiffOn.neg.exp)

private lemma wishartKernel_integrableOn :
    IntegrableOn wishartKernel (posDefCone 2) (TauCeti.symmetricLebesgue 2) := by
  have h := Matrix.PosDef.integrableOn_posDef_det_rpow_mul_exp_neg_trace_mul
    (Matrix.PosDef.one : (1 : Mat 2).PosDef) (a := 2) (by norm_num)
  refine h.congr_fun (fun y _ ↦ ?_) (TauCeti.measurableSet_posDefMatrix 2)
  dsimp only [wishartKernel]
  norm_num

private lemma symProjCLM_eq_symProj_local {r : ℕ} (M : Mat r) :
    selfAdjointPartL ℝ (Mat r) M = symProj M := by
  refine Subtype.ext ?_
  have h : (selfAdjointPartL ℝ (Mat r) M : Mat r) = (⅟2 : ℝ) • (M + star M) :=
    selfAdjointPart_apply_coe ℝ M
  rw [h, symProj_def, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, invOf_eq_inv]

private lemma measurable_symPsi_local (α β : ℝ) :
    Measurable (fun p : SymMat 2 × SymMat 2 ↦ symPsi α β p.1 p.2) := by
  have hx := measurable_subtype_coe.comp
    (measurable_fst : Measurable (Prod.fst : SymMat 2 × SymMat 2 → SymMat 2))
  have hy := measurable_subtype_coe.comp
    (measurable_snd : Measurable (Prod.snd : SymMat 2 × SymMat 2 → SymMat 2))
  have hadd : ∀ {A B : SymMat 2 × SymMat 2 → Mat 2},
      Measurable A → Measurable B → Measurable fun p ↦ A p + B p := fun hA hB ↦
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).add
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hB))
  have hmid := (hadd (hx.const_smul α) hy).inv.mul (hadd (hx.const_smul β) hy)
  have h1 : Measurable (fun p : SymMat 2 × SymMat 2 ↦
      (psiMap α β (p.1 : Mat 2) (p.2 : Mat 2)).1) := by
    simp only [psiMap_fst]; exact hmid.mul hy.inv
  have h2 : Measurable (fun p : SymMat 2 × SymMat 2 ↦
      (psiMap α β (p.1 : Mat 2) (p.2 : Mat 2)).2) := by
    simp only [psiMap_snd]; exact hmid.mul hx.inv
  have hfun : (fun p : SymMat 2 × SymMat 2 ↦ symPsi α β p.1 p.2) = fun p ↦
      (selfAdjointPartL ℝ (Mat 2) (psiMap α β (p.1 : Mat 2) (p.2 : Mat 2)).1,
       selfAdjointPartL ℝ (Mat 2) (psiMap α β (p.1 : Mat 2) (p.2 : Mat 2)).2) := by
    funext p
    simp only [symPsi_def, symProjCLM_eq_symProj_local]
    rfl
  rw [hfun]
  exact ((selfAdjointPartL ℝ (Mat 2)).continuous.measurable.comp h1).prodMk
    ((selfAdjointPartL ℝ (Mat 2)).continuous.measurable.comp h2)

private lemma my_matsumoto_yor_invariant (fX fY : SymMat 2 → ℝ)
    (hfX_cont : ContinuousOn fX (posDefCone 2)) (hfY_cont : ContinuousOn fY (posDefCone 2))
    (hfX_pos : ∀ x ∈ posDefCone 2, 0 < fX x) (hfY_pos : ∀ y ∈ posDefCone 2, 0 < fY y)
    (hinv_dens : ∀ u ∈ posDefCone 2, ∀ v ∈ posDefCone 2,
      fX (symPsi 1 0 u v).1 * fY (symPsi 1 0 u v).2 *
        (((symPsi 1 0 u v).2 : Mat 2).det / (v : Mat 2).det) ^ 3 = fX u * fY v) :
    let μ := (TauCeti.symmetricLebesgue 2).restrict (posDefCone 2)
    let P := (μ.withDensity (fun x ↦ ENNReal.ofReal (fX x))).prod
      (μ.withDensity (fun y ↦ ENNReal.ofReal (fY y)))
    P.map (fun ω : SymMat 2 × SymMat 2 ↦ symPsi 1 0 ω.1 ω.2) = P := by
  classical
  intro μ P
  set Λ := (TauCeti.symmetricLebesgue 2).prod (TauCeti.symmetricLebesgue 2)
  set S : Set (SymMat 2 × SymMat 2) := posDefCone 2 ×ˢ posDefCone 2
  set Ψ : SymMat 2 × SymMat 2 → SymMat 2 × SymMat 2 := fun p ↦ symPsi 1 0 p.1 p.2
  have hS_open : IsOpen S := (TauCeti.isOpen_posDefMatrix 2).prod (TauCeti.isOpen_posDefMatrix 2)
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hcone_meas : MeasurableSet (posDefCone 2) := TauCeti.measurableSet_posDefMatrix 2
  have hP_repr : P = (Λ.restrict S).withDensity
      (fun p : SymMat 2 × SymMat 2 ↦ ENNReal.ofReal (fX p.1 * fY p.2)) := by
    dsimp only [P, μ]
    rw [prod_withDensity₀ ((hfX_cont.aemeasurable hcone_meas).ennreal_ofReal)
        ((hfY_cont.aemeasurable hcone_meas).ennreal_ofReal),
      Measure.prod_restrict]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hS_meas] with p hp
    exact (ENNReal.ofReal_mul (hfX_pos _ hp.1).le).symm
  have hbij : Set.BijOn Ψ S S :=
    Set.InvOn.bijOn
      ⟨fun p hp ↦ symPsi_involutive hp.1 hp.2 zero_le_one le_rfl,
       fun p hp ↦ symPsi_involutive hp.1 hp.2 zero_le_one le_rfl⟩
      (fun p hp ↦ symPsi_mem_posDefCone hp.1 hp.2 zero_le_one le_rfl)
      (fun p hp ↦ symPsi_mem_posDefCone hp.1 hp.2 zero_le_one le_rfl)
  have hderiv : ∀ p ∈ S, HasFDerivWithinAt Ψ (fderiv ℝ Ψ p) S p := fun p hp ↦
    (((contDiffOn_symPsi (r := 2) (β := 0) zero_le_one).differentiableOn
      (by norm_num)).differentiableAt (hS_open.mem_nhds hp)).hasFDerivAt.hasFDerivWithinAt
  have hjac := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar Λ
    hS_meas.nullMeasurableSet hderiv hbij.injOn
  rw [hbij.image_eq] at hjac
  have hpsi_meas : Measurable Ψ := measurable_symPsi_local 1 0
  let J : SymMat 2 × SymMat 2 → ℝ := fun q ↦ |(fderiv ℝ Ψ q).det|
  have hJ_cont : ContinuousOn J S :=
    continuous_abs.comp_continuousOn (ContinuousLinearMap.continuous_det.comp_continuousOn
      ((contDiffOn_symPsi (r := 2) (β := 0) zero_le_one).continuousOn_fderiv_of_isOpen hS_open
        (by norm_num : (1 : WithTop ℕ∞) ≤ 2)))
  have hJ_meas : Measurable (S.piecewise J 0) :=
    hJ_cont.measurable_piecewise continuous_zero.continuousOn hS_meas
  let rhsPiece : SymMat 2 × SymMat 2 → ℝ := fun q ↦
    (posDefCone 2).piecewise fX 0 q.1 * (posDefCone 2).piecewise fY 0 q.2
  have hrhs_meas : Measurable rhsPiece :=
    ((hfX_cont.measurable_piecewise continuous_zero.continuousOn hcone_meas).comp
      measurable_fst).mul
      ((hfY_cont.measurable_piecewise continuous_zero.continuousOn hcone_meas).comp
      measurable_snd)
  have hjac_piece :
      ((Λ.restrict S).withDensity (fun x ↦ ENNReal.ofReal (S.piecewise J 0 x))).map Ψ =
        Λ.restrict S := by
    have hcongr :
        (Λ.restrict S).withDensity (fun x ↦ ENNReal.ofReal (S.piecewise J 0 x)) =
          (Λ.restrict S).withDensity (fun x ↦ ENNReal.ofReal (J x)) := by
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem hS_meas] with q hq
      rw [Set.piecewise_eq_of_mem _ _ _ hq]
    rw [hcongr]
    exact hjac
  rw [hP_repr]
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply hpsi_meas hE, withDensity_apply _ (hpsi_meas hE),
    withDensity_apply _ hE, ← lintegral_indicator (hpsi_meas hE), ← lintegral_indicator hE]
  have h1 :
      ∫⁻ p in S, Set.indicator (Ψ ⁻¹' E) (fun p ↦ ENNReal.ofReal (fX p.1 * fY p.2)) p ∂Λ =
      ∫⁻ p in S,
        ((fun x ↦ ENNReal.ofReal (S.piecewise J 0 x)) *
          (Set.indicator E (fun q ↦ ENNReal.ofReal (rhsPiece q)) ∘ Ψ)) p ∂Λ := by
    refine setLIntegral_congr_fun hS_meas fun p hp ↦ ?_
    dsimp only [Pi.mul_apply, Function.comp_apply]
    rw [Set.piecewise_eq_of_mem _ _ _ hp]
    by_cases hmem : Ψ p ∈ E
    · have hinv : Ψ (Ψ p) = p := symPsi_involutive hp.1 hp.2 zero_le_one le_rfl
      have hψp := symPsi_mem_posDefCone hp.1 hp.2 zero_le_one le_rfl
      have hJp : J p =
          (((Ψ p).2 : Mat 2).det / (p.2 : Mat 2).det) ^ (2 + 1) :=
        abs_det_fderiv_symPsi hp zero_le_one le_rfl
      have hJψp : J (Ψ p) =
          ((p.2 : Mat 2).det / ((Ψ p).2 : Mat 2).det) ^ (2 + 1) := by
        have := abs_det_fderiv_symPsi hψp zero_le_one le_rfl
        simpa [J, Ψ, hinv] using this
      have hJ_prod : J (Ψ p) * J p = 1 := by
        rw [hJψp, hJp, ← mul_pow, div_mul_div_cancel₀ hψp.2.det_pos.ne',
          div_self hp.2.det_pos.ne', one_pow]
      have hrhs_val : rhsPiece (Ψ p) = fX (Ψ p).1 * fY (Ψ p).2 := by
        dsimp only [rhsPiece]
        rw [Set.piecewise_eq_of_mem _ _ _ hψp.1, Set.piecewise_eq_of_mem _ _ _ hψp.2]
      have hdens := hinv_dens (Ψ p).1 hψp.1 (Ψ p).2 hψp.2
      change fX (Ψ (Ψ p)).1 * fY (Ψ (Ψ p)).2 *
          (((Ψ (Ψ p)).2 : Mat 2).det / ((Ψ p).2 : Mat 2).det) ^ 3 =
        fX (Ψ p).1 * fY (Ψ p).2 at hdens
      rw [hinv] at hdens
      have hrhs_nn : 0 ≤ rhsPiece (Ψ p) := by
        rw [hrhs_val]
        exact mul_nonneg (hfX_pos _ hψp.1).le (hfY_pos _ hψp.2).le
      simp only [Set.mem_preimage, hmem, Set.indicator_of_mem]
      rw [mul_comm (ENNReal.ofReal (J p)), ← ENNReal.ofReal_mul hrhs_nn, hrhs_val, ← hdens,
        mul_assoc, ← hJψp, hJ_prod, mul_one]
    · simp [hmem]
  have hE_ind_meas : Measurable (Set.indicator E (fun q ↦ ENNReal.ofReal (rhsPiece q))) :=
    (hrhs_meas.ennreal_ofReal).indicator hE
  rw [h1, ← lintegral_withDensity_eq_lintegral_mul (Λ.restrict S) hJ_meas.ennreal_ofReal
    (hE_ind_meas.comp hpsi_meas)]
  change ∫⁻ p, Set.indicator E (fun q ↦ ENNReal.ofReal (rhsPiece q)) (Ψ p)
      ∂((Λ.restrict S).withDensity (fun x ↦ ENNReal.ofReal (S.piecewise J 0 x))) = _
  rw [← lintegral_map hE_ind_meas hpsi_meas, hjac_piece]
  refine setLIntegral_congr_fun hS_meas fun q hq ↦ ?_
  by_cases hqE : q ∈ E
  · simp [hqE, rhsPiece, hq.1, hq.2]
  · simp [hqE]

/-- Counterexample showing that the `symPsi` characterization fails when `β = 0` (`α, β ≥ 0`
distinct): for `α = 1`, `β = 0`, `r = 2`, taking independent `X ~ MGIG(-2, I, I)` and
`Y ~ Wishart(2, I)` yields independent `(U, V) = symPsi 1 0 (X, Y)` by matrix Matsumoto–Yor
invariance, yet `0 • b ∉ posDefCone 2` and `P.map Y` is not `mgigMeasure κ c d` for any
`κ ∈ ℝ` and any `c, d ∈ posDefCone 2`. -/
theorem charac_zero_beta_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y U V : Ω → SymMat 2) (fX fY : SymMat 2 → ℝ),
      Measurable X ∧ Measurable Y ∧
      (U = fun ω ↦ (symPsi 1 0 (X ω) (Y ω)).1) ∧
      (V = fun ω ↦ (symPsi 1 0 (X ω) (Y ω)).2) ∧
      ContDiffOn ℝ 2 fX (posDefCone 2) ∧ ContDiffOn ℝ 2 fY (posDefCone 2) ∧
      (∀ x ∈ posDefCone 2, 0 < fX x) ∧ (∀ y ∈ posDefCone 2, 0 < fY y) ∧
      ProbabilityTheory.IndepFun X Y P ∧
      P.map X = ((TauCeti.symmetricLebesgue 2).restrict (posDefCone 2)).withDensity
        (fun x ↦ ENNReal.ofReal (fX x)) ∧
      P.map Y = ((TauCeti.symmetricLebesgue 2).restrict (posDefCone 2)).withDensity
        (fun y ↦ ENNReal.ofReal (fY y)) ∧
      ProbabilityTheory.IndepFun U V P ∧
      (¬ ∃ (lam : ℝ) (a b : SymMat 2), a ∈ posDefCone 2 ∧ b ∈ posDefCone 2 ∧
        P.map X =
          ProbabilityTheory.mgigMeasure lam ((1 : ℝ) • (a : Matrix (Fin 2) (Fin 2) ℝ)) b ∧
        P.map Y =
          ProbabilityTheory.mgigMeasure (-lam) a ((0 : ℝ) • (b : Matrix (Fin 2) (Fin 2) ℝ)) ∧
        P.map U =
          ProbabilityTheory.mgigMeasure lam ((1 : ℝ) • (b : Matrix (Fin 2) (Fin 2) ℝ)) a ∧
        P.map V =
          ProbabilityTheory.mgigMeasure (-lam) b ((0 : ℝ) • (a : Matrix (Fin 2) (Fin 2) ℝ))) ∧
      (∀ (κ : ℝ) (c d : SymMat 2), c ∈ posDefCone 2 → d ∈ posDefCone 2 →
        P.map Y ≠ ProbabilityTheory.mgigMeasure κ c d) := by
  let fX : SymMat 2 → ℝ := ProbabilityTheory.mgigPDFReal (-2) (1 : Mat 2) 1
  let ZY : ℝ := ∫ y in posDefCone 2, wishartKernel y ∂TauCeti.symmetricLebesgue 2
  let fY : SymMat 2 → ℝ := fun y ↦ wishartKernel y / ZY
  obtain ⟨hZY_pos, hμY_prob⟩ := isProbabilityMeasure_of_integral_one
    (fun _ hy ↦ wishartKernel_pos hy) wishartKernel_integrableOn
  let μ := (TauCeti.symmetricLebesgue 2).restrict (posDefCone 2)
  let μX : Measure (SymMat 2) := μ.withDensity (fun x ↦ ENNReal.ofReal (fX x))
  let μY : Measure (SymMat 2) := μ.withDensity (fun y ↦ ENNReal.ofReal (fY y))
  have hμX_eq : μX = ProbabilityTheory.mgigMeasure (-2) (1 : Mat 2) 1 := by
    rw [ProbabilityTheory.mgigMeasure_eq_withDensity_restrict_posDef (-2)
      Matrix.PosDef.one Matrix.PosDef.one]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact (ProbabilityTheory.mgigPDF_eq_ofReal (-2) (1 : Mat 2) 1 x).symm
  let _ : IsProbabilityMeasure μX := by
    rw [hμX_eq]
    exact ProbabilityTheory.isProbabilityMeasure_mgigMeasure (-2)
      Matrix.PosDef.one Matrix.PosDef.one
  let _ : IsProbabilityMeasure μY := hμY_prob
  let P : Measure (SymMat 2 × SymMat 2) := μX.prod μY
  let hP_prob : IsProbabilityMeasure P := inferInstance
  have hfX_cd := contDiffOn_mgigPDFReal (r := 2) (-2) Matrix.PosDef.one Matrix.PosDef.one
  have hfX_pos : ∀ x ∈ posDefCone 2, 0 < fX x := fun _ hx ↦
    (ProbabilityTheory.mgigPDFReal_pos_iff (-2) Matrix.PosDef.one Matrix.PosDef.one).mpr hx
  have hfY_cd : ContDiffOn ℝ 2 fY (posDefCone 2) := wishartKernel_contDiffOn.div_const ZY
  have hfY_pos : ∀ y ∈ posDefCone 2, 0 < fY y := fun _ hy ↦ div_pos (wishartKernel_pos hy) hZY_pos
  have hinv_dens : ∀ u ∈ posDefCone 2, ∀ v ∈ posDefCone 2,
      fX (symPsi 1 0 u v).1 * fY (symPsi 1 0 u v).2 *
        (((symPsi 1 0 u v).2 : Mat 2).det / (v : Mat 2).det) ^ 3 = fX u * fY v := by
    intro u hu v hv
    have hψ := symPsi_mem_posDefCone hu hv zero_le_one le_rfl
    set x := (symPsi 1 0 u v).1
    set y := (symPsi 1 0 u v).2
    have hdet : (x : Mat 2).det * (v : Mat 2).det = (y : Mat 2).det * (u : Mat 2).det := by
      dsimp only [x, y]
      rw [coe_symPsi_fst hu hv zero_le_one le_rfl, coe_symPsi_snd hu hv zero_le_one le_rfl]
      exact det_psiMap_mul hu hv
    have htr := trace_psiMap_conservation hu hv zero_le_one le_rfl (1 : Mat 2) 1
    rw [← coe_symPsi_fst hu hv zero_le_one le_rfl, ← coe_symPsi_snd hu hv zero_le_one le_rfl]
      at htr
    have hdet_rpow :
        (x : Mat 2).det ^ ((-2 : ℝ) - ((2 : ℝ) + 1) / 2) * (y : Mat 2).det ^ ((1 : ℝ) / 2) *
          ((y : Mat 2).det / (v : Mat 2).det) ^ 3 =
        (u : Mat 2).det ^ ((-2 : ℝ) - ((2 : ℝ) + 1) / 2) * (v : Mat 2).det ^ ((1 : ℝ) / 2) := by
      have hx_eq : (x : Mat 2).det = (y : Mat 2).det * (u : Mat 2).det / (v : Mat 2).det :=
        eq_div_of_mul_eq hv.det_pos.ne' hdet
      rw [hx_eq, Real.div_rpow (mul_nonneg hψ.2.det_pos.le hu.det_pos.le) hv.det_pos.le,
        Real.mul_rpow hψ.2.det_pos.le hu.det_pos.le,
        div_pow, ← Real.rpow_natCast (y : Mat 2).det 3, ← Real.rpow_natCast (v : Mat 2).det 3]
      have hy_pow :
          (y : Mat 2).det ^ ((-2 : ℝ) - ((2 : ℝ) + 1) / 2) * (y : Mat 2).det ^ ((1 : ℝ) / 2) *
            (y : Mat 2).det ^ (3 : ℝ) = 1 := by
        rw [← Real.rpow_add hψ.2.det_pos, ← Real.rpow_add hψ.2.det_pos]
        norm_num
      have hv_pow :
          ((v : Mat 2).det ^ ((-2 : ℝ) - ((2 : ℝ) + 1) / 2) * (v : Mat 2).det ^ (3 : ℝ))⁻¹ =
            (v : Mat 2).det ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hv.det_pos, ← Real.rpow_neg hv.det_pos.le]
        norm_num
      calc
        ((y : Mat 2).det ^ ((-2 : ℝ) - ((2 : ℝ) + 1) / 2) *
              (u : Mat 2).det ^ ((-2 : ℝ) - ((2 : ℝ) + 1) / 2)) /
            (v : Mat 2).det ^ ((-2 : ℝ) - ((2 : ℝ) + 1) / 2) *
            (y : Mat 2).det ^ ((1 : ℝ) / 2) *
            ((y : Mat 2).det ^ (3 : ℝ) / (v : Mat 2).det ^ (3 : ℝ))
            = (u : Mat 2).det ^ ((-2 : ℝ) - ((2 : ℝ) + 1) / 2) *
                ((y : Mat 2).det ^ ((-2 : ℝ) - ((2 : ℝ) + 1) / 2) *
                  (y : Mat 2).det ^ ((1 : ℝ) / 2) * (y : Mat 2).det ^ (3 : ℝ)) *
                ((v : Mat 2).det ^ ((-2 : ℝ) - ((2 : ℝ) + 1) / 2) *
                  (v : Mat 2).det ^ (3 : ℝ))⁻¹ := by ring
        _ = (u : Mat 2).det ^ ((-2 : ℝ) - ((2 : ℝ) + 1) / 2) * (v : Mat 2).det ^ ((1 : ℝ) / 2) := by
            rw [hy_pow, hv_pow, mul_one]
    have hexp_eq :
        Real.exp (-((1 : Mat 2) * (x : Mat 2)).trace - ((1 : Mat 2) * (x : Mat 2)⁻¹).trace) *
            Real.exp (-((1 : Mat 2) * (y : Mat 2)).trace) =
          Real.exp (-((1 : Mat 2) * (u : Mat 2)).trace - ((1 : Mat 2) * (u : Mat 2)⁻¹).trace) *
            Real.exp (-((1 : Mat 2) * (v : Mat 2)).trace) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      linarith
    dsimp only [fX, fY, wishartKernel]
    rw [ProbabilityTheory.mgigPDFReal_of_posDef (-2) Matrix.PosDef.one Matrix.PosDef.one hψ.1,
      ProbabilityTheory.mgigPDFReal_of_posDef (-2) Matrix.PosDef.one Matrix.PosDef.one hu]
    calc
      (((x : Mat 2).det ^ ((-2 : ℝ) - ((2 : ℝ) + 1) / 2) *
            Real.exp (-((1 : Mat 2) * (x : Mat 2)).trace - ((1 : Mat 2) * (x : Mat 2)⁻¹).trace)) /
          ProbabilityTheory.mgigNormConst (-2) (1 : Mat 2) 1) *
          ((y : Mat 2).det ^ ((1 : ℝ) / 2) *
            Real.exp (-((1 : Mat 2) * (y : Mat 2)).trace) / ZY) *
          ((y : Mat 2).det / (v : Mat 2).det) ^ 3
          = (((x : Mat 2).det ^ ((-2 : ℝ) - ((2 : ℝ) + 1) / 2) * (y : Mat 2).det ^ ((1 : ℝ) / 2) *
              ((y : Mat 2).det / (v : Mat 2).det) ^ 3) *
            (Real.exp (-((1 : Mat 2) * (x : Mat 2)).trace - ((1 : Mat 2) * (x : Mat 2)⁻¹).trace) *
              Real.exp (-((1 : Mat 2) * (y : Mat 2)).trace))) /
            (ProbabilityTheory.mgigNormConst (-2) (1 : Mat 2) 1 * ZY) := by ring
      _ = (((u : Mat 2).det ^ ((-2 : ℝ) - ((2 : ℝ) + 1) / 2) * (v : Mat 2).det ^ ((1 : ℝ) / 2)) *
            (Real.exp (-((1 : Mat 2) * (u : Mat 2)).trace - ((1 : Mat 2) * (u : Mat 2)⁻¹).trace) *
              Real.exp (-((1 : Mat 2) * (v : Mat 2)).trace))) /
            (ProbabilityTheory.mgigNormConst (-2) (1 : Mat 2) 1 * ZY) := by
          rw [hdet_rpow, hexp_eq]
      _ = (((u : Mat 2).det ^ ((-2 : ℝ) - ((2 : ℝ) + 1) / 2) *
            Real.exp (-((1 : Mat 2) * (u : Mat 2)).trace - ((1 : Mat 2) * (u : Mat 2)⁻¹).trace)) /
          ProbabilityTheory.mgigNormConst (-2) (1 : Mat 2) 1) *
          ((v : Mat 2).det ^ ((1 : ℝ) / 2) *
            Real.exp (-((1 : Mat 2) * (v : Mat 2)).trace) / ZY) := by ring
  have hP_inv := my_matsumoto_yor_invariant fX fY hfX_cd.continuousOn hfY_cd.continuousOn
    hfX_pos hfY_pos hinv_dens
  change P.map (fun ω : SymMat 2 × SymMat 2 ↦ symPsi 1 0 ω.1 ω.2) = P at hP_inv
  have hUV_meas : Measurable (fun ω : SymMat 2 × SymMat 2 ↦ symPsi 1 0 ω.1 ω.2) :=
    measurable_symPsi_local 1 0
  have hU_meas : Measurable (fun ω : SymMat 2 × SymMat 2 ↦ (symPsi 1 0 ω.1 ω.2).1) :=
    measurable_fst.comp hUV_meas
  have hV_meas : Measurable (fun ω : SymMat 2 × SymMat 2 ↦ (symPsi 1 0 ω.1 ω.2).2) :=
    measurable_snd.comp hUV_meas
  have hU_law : P.map (fun ω : SymMat 2 × SymMat 2 ↦ (symPsi 1 0 ω.1 ω.2).1) = μX := by
    rw [show (fun ω : SymMat 2 × SymMat 2 ↦ (symPsi 1 0 ω.1 ω.2).1) =
        Prod.fst ∘ fun ω ↦ symPsi 1 0 ω.1 ω.2 from rfl,
      ← Measure.map_map measurable_fst hUV_meas, hP_inv]
    simp [P]
  have hV_law : P.map (fun ω : SymMat 2 × SymMat 2 ↦ (symPsi 1 0 ω.1 ω.2).2) = μY := by
    rw [show (fun ω : SymMat 2 × SymMat 2 ↦ (symPsi 1 0 ω.1 ω.2).2) =
        Prod.snd ∘ fun ω ↦ symPsi 1 0 ω.1 ω.2 from rfl,
      ← Measure.map_map measurable_snd hUV_meas, hP_inv]
    simp [P]
  have hUV_indep : ProbabilityTheory.IndepFun
      (fun ω : SymMat 2 × SymMat 2 ↦ (symPsi 1 0 ω.1 ω.2).1)
      (fun ω : SymMat 2 × SymMat 2 ↦ (symPsi 1 0 ω.1 ω.2).2) P := by
    rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      hU_meas.aemeasurable hV_meas.aemeasurable, hU_law, hV_law]
    exact hP_inv
  have hY_not_mgig : ∀ (κ : ℝ) (c d : SymMat 2), c ∈ posDefCone 2 → d ∈ posDefCone 2 →
      P.map (Prod.snd : SymMat 2 × SymMat 2 → SymMat 2) ≠
        ProbabilityTheory.mgigMeasure κ c d := by
    intro κ c d hc hd heq
    have hmap_snd : P.map (Prod.snd : SymMat 2 × SymMat 2 → SymMat 2) = μY := by simp [P]
    rw [hmap_snd, ProbabilityTheory.mgigMeasure_eq_withDensity_restrict_posDef κ hc hd] at heq
    have heq' :
        μY = μ.withDensity (fun y ↦ ENNReal.ofReal (ProbabilityTheory.mgigPDFReal κ c d y)) := by
      rw [heq]
      refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
      exact ProbabilityTheory.mgigPDF_eq_ofReal κ c d y
    have hEqOn := eqOn_cone_of_withDensity_eq hfY_cd.continuousOn
      (contDiffOn_mgigPDFReal κ hc hd).continuousOn
      (fun _ hy ↦ (hfY_pos _ hy).le)
      (fun _ hy ↦ (ProbabilityTheory.mgigPDFReal_pos_iff κ hc hd).mpr hy |>.le)
      heq'
    have hlog : ∀ t : ℝ, 0 < t →
        (Real.log (ProbabilityTheory.mgigNormConst κ (c : Mat 2) (d : Mat 2)) - Real.log ZY) +
          (1 - 2 * (κ - (2 + 1) / 2)) * Real.log t +
          ((c : Mat 2).trace - 2) * t +
          (d : Mat 2).trace / t +
          (0 : ℝ) * t ^ 2 = 0 := by
      intro t ht
      have hpt := congrArg Real.log (hEqOn (symId_smul_mem ht))
      have hnorm_pos := ProbabilityTheory.mgigNormConst_pos κ hc hd
      have hL : fY (t • symId 2) = t ^ (1 : ℝ) * Real.exp (-2 * t) / ZY := by
        dsimp only [fY, wishartKernel]
        rw [det_smul_symId2, Matrix.one_mul, trace_smul_symId2,
          ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
        norm_num
      have hR : ProbabilityTheory.mgigPDFReal κ c d (t • symId 2) =
          (t ^ (2 * (κ - (2 + 1) / 2)) *
            Real.exp (-((c : Mat 2).trace * t) - (d : Mat 2).trace / t)) /
            ProbabilityTheory.mgigNormConst κ (c : Mat 2) (d : Mat 2) := by
        rw [ProbabilityTheory.mgigPDFReal_of_posDef κ hc hd (symId_smul_mem ht),
          det_smul_symId2, trace_mul_smul_symId2, trace_mul_inv_smul_symId2 _ ht.ne',
          ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
        congr 2
      rw [hL, hR,
        Real.log_div (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)).ne' hZY_pos.ne',
        Real.log_mul (Real.rpow_pos_of_pos ht _).ne' (Real.exp_pos _).ne',
        Real.log_rpow ht, Real.log_exp,
        Real.log_div (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)).ne' hnorm_pos.ne',
        Real.log_mul (Real.rpow_pos_of_pos ht _).ne' (Real.exp_pos _).ne',
        Real.log_rpow ht, Real.log_exp] at hpt
      linarith
    exact cubic_log_eq_zero_contradiction (Or.inl (trace_posDef_pos two_pos hd)) hlog
  refine ⟨SymMat 2 × SymMat 2, inferInstance, P, hP_prob,
    Prod.fst, Prod.snd,
    fun ω ↦ (symPsi 1 0 ω.1 ω.2).1, fun ω ↦ (symPsi 1 0 ω.1 ω.2).2,
    fX, fY,
    measurable_fst, measurable_snd, rfl, rfl,
    hfX_cd, hfY_cd, hfX_pos, hfY_pos,
    ProbabilityTheory.indepFun_prod measurable_id measurable_id,
    by simp [P, μX, μ], by simp [P, μY, μ], hUV_indep, ?_, hY_not_mgig⟩
  rintro ⟨lam, a, b, _, _, _, hY_eq, _, _⟩
  have hnot_pd : ¬ ((0 : ℝ) • (b : Mat 2)).PosDef := by
    rw [zero_smul]
    intro h0
    have := h0.det_pos
    simp at this
  rw [ProbabilityTheory.mgigMeasure_of_not_valid (-lam) fun h ↦ hnot_pd h.2] at hY_eq
  have huniv := congrArg (· Set.univ) hY_eq
  rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ,
    FunLike.coe_zero, Pi.zero_apply] at huniv
  exact one_ne_zero huniv

end Erratum2Counterexample

end Papers.arxiv_2602_12713
