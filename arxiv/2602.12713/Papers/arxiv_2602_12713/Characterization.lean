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
public import Papers.arxiv_2602_12713.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_2602_12713.DensityMarginal
import Papers.arxiv_2602_12713.JacobianAndDirect
import Papers.arxiv_2602_12713.MatrixFunctionalEq.IdentifyCAndSolve
import Papers.arxiv_2602_12713.RadialTilting
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Characterization of Matrix-Variate GIG Distributions

This module formalizes the remaining main results of Sections 1 and 2 of Letac, Piccioni, and
Wesołowski (`arXiv:2602.12713`), proved under standard Lean axioms:

1. **Partial-fraction representation (`symPsi_partial_fractions`, Remark `\label{UV1}`)**: for
   `α > 0`, `β ≥ 0`, and `x, y ∈ posDefCone r`, expresses `(symPsi α β x y).1` and
   `(symPsi α β x y).2` as symmetric linear combinations of `x⁻¹`, `y⁻¹`, and `(α x + y)⁻¹`.
2. **Theorem 2.1 (`charac_mgig`)**: for distinct `α, β > 0` and independent
   `posDefCone r`-valued random symmetric matrices `X, Y` with `C^2` strictly positive densities,
   if `(U, V) = symPsi α β (X, Y)` has independent components, then there exist `λ ∈ ℝ` and
   `a, b ∈ posDefCone r` such that `X ~ MGIG(λ, α a, b)`, `Y ~ MGIG(-λ, a, β b)`,
   `U ~ MGIG(λ, α b, a)`, and `V ~ MGIG(-λ, b, β a)`.
3. **Theorem 1.2 (`chara_mgig`)**: via the conjugation equivalence
   `chara_iff_charac`, deduces the `symPhi α β` characterization (under the repaired hypothesis
   `IndepFun U V P` omitted in the preprint prose) for distinct `α, β > 0`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Pointwise Topology

namespace Papers.arxiv_2602_12713

/-! ### Partial-Fraction Representation -/

/-- Partial-fraction representation of `symPsi α β` on `posDefCone r × posDefCone r` for
`α > 0` and `β ≥ 0`. -/
theorem symPsi_partial_fractions {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    {x y : SymMat r} (hx : x ∈ posDefCone r) (hy : y ∈ posDefCone r) :
    (symPsi α β x y).1 = (β / α) • TauCeti.symmetricInv y +
      (1 - β / α) • TauCeti.symmetricInv (α • x + y) ∧
    (symPsi α β x y).2 = TauCeti.symmetricInv x +
      (β - α) • TauCeti.symmetricInv (α • x + y) := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [coe_symPsi_fst hx hy hα.le hβ, Submodule.coe_add, Submodule.coe_smul_of_tower,
      Submodule.coe_smul_of_tower, TauCeti.coe_symmetricInv, TauCeti.coe_symmetricInv,
      Submodule.coe_add, Submodule.coe_smul_of_tower]
    exact psiMap_fst_eq_alt hα.ne' (isUnit_smul_add hx hy hα.le) hy.isUnit
  · rw [coe_symPsi_snd hx hy hα.le hβ, Submodule.coe_add, Submodule.coe_smul_of_tower,
      TauCeti.coe_symmetricInv, TauCeti.coe_symmetricInv, Submodule.coe_add,
      Submodule.coe_smul_of_tower]
    exact psiMap_snd_eq_alt (isUnit_smul_add hx hy hα.le) hx.isUnit

/-! ### Integrability and Positive-Definite Support Helpers -/

section Helpers

private lemma integrableOn_of_map_withDensity_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {Z : Ω → SymMat r} {f : SymMat r → ℝ}
    (hf_cont : ContinuousOn f (posDefCone r)) (hf_pos : ∀ x ∈ posDefCone r, 0 < f x)
    (hZ_law : P.map Z =
      ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).withDensity
        (fun x ↦ ENNReal.ofReal (f x))) :
    IntegrableOn f (posDefCone r) (TauCeti.symmetricLebesgue r) := by
  have hcone_meas : MeasurableSet (posDefCone r) := TauCeti.measurableSet_posDefMatrix r
  refine ⟨(hf_cont.aemeasurable hcone_meas).aestronglyMeasurable, ?_⟩
  have hmass : (P.map Z) Set.univ = 1 := by
    by_cases hZm : AEMeasurable Z P
    · rw [Measure.map_apply_of_aemeasurable hZm MeasurableSet.univ, Set.preimage_univ, measure_univ]
    · have hne : P ≠ 0 := IsProbabilityMeasure.ne_zero P
      rw [Measure.map_of_not_aemeasurable_of_ne_zero hZm hne,
        Measure.dirac_apply_of_mem (Set.mem_univ _)]
  have huniv := congrArg (· Set.univ) hZ_law
  rw [hmass, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  change ∫⁻ x in posDefCone r, ‖f x‖ₑ ∂TauCeti.symmetricLebesgue r < ⊤
  have hcongr :
      ∫⁻ x in posDefCone r, ‖f x‖ₑ ∂TauCeti.symmetricLebesgue r =
      ∫⁻ x in posDefCone r, ENNReal.ofReal (f x) ∂TauCeti.symmetricLebesgue r :=
    setLIntegral_congr_fun hcone_meas fun x hx ↦ Real.eNorm_eq_ofReal (hf_pos x hx).le
  rw [hcongr, ← huniv]
  exact ENNReal.one_lt_top

private lemma ae_mem_posDefCone_of_map_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {r : ℕ} {Z : Ω → SymMat r} (hZ_meas : Measurable Z) {f : SymMat r → ℝ}
    (hZ_law : P.map Z =
      ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).withDensity
        (fun x ↦ ENNReal.ofReal (f x))) :
    ∀ᵐ ω ∂P, Z ω ∈ posDefCone r := by
  rw [ae_iff]
  have hcone_meas : MeasurableSet (posDefCone r) := TauCeti.measurableSet_posDefMatrix r
  have hpre : {ω | ¬ Z ω ∈ posDefCone r} = Z ⁻¹' (posDefCone r)ᶜ := rfl
  rw [hpre, ← Measure.map_apply hZ_meas hcone_meas.compl, hZ_law,
    withDensity_apply _ hcone_meas.compl]
  have hnull : ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)) (posDefCone r)ᶜ = 0 := by
    rw [Measure.restrict_apply hcone_meas.compl, compl_inter_self, measure_empty]
  exact setLIntegral_measure_zero _ _ hnull

private lemma smul_symMat_coe_trace {r : ℕ} (c : ℝ) (M x : SymMat r) :
    (((c • M : SymMat r) : Matrix (Fin r) (Fin r) ℝ) *
      (x : Matrix (Fin r) (Fin r) ℝ)).trace =
      c * ((M : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)).trace := by
  rw [Submodule.coe_smul_of_tower, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]

private lemma smul_symMat_coe_trace_inv {r : ℕ} (c : ℝ) (M x : SymMat r) :
    (((c • M : SymMat r) : Matrix (Fin r) (Fin r) ℝ) *
      (x : Matrix (Fin r) (Fin r) ℝ)⁻¹).trace =
      c * ((M : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)⁻¹).trace := by
  rw [Submodule.coe_smul_of_tower, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]

private lemma posDef_of_smul_posDef {r : ℕ} {α : ℝ} (hα : 0 < α) {M : SymMat r}
    (hM : ((α • M : SymMat r) : Matrix (Fin r) (Fin r) ℝ).PosDef) :
    (M : Matrix (Fin r) (Fin r) ℝ).PosDef := by
  have heq : (M : Matrix (Fin r) (Fin r) ℝ) =
      α⁻¹ • ((α • M : SymMat r) : Matrix (Fin r) (Fin r) ℝ) := by
    rw [Submodule.coe_smul_of_tower, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
  rw [heq]
  exact hM.smul (inv_pos.mpr hα)

private lemma exp_log_det_rpow {r : ℕ} {x : SymMat r} (hx : x ∈ posDefCone r) (p : ℝ) :
    Real.exp (p * Real.log (x : Matrix (Fin r) (Fin r) ℝ).det) =
      (x : Matrix (Fin r) (Fin r) ℝ).det ^ p := by
  rw [mul_comm, ← Real.rpow_def_of_pos hx.det_pos]

private lemma contDiff_det_symMat (r : ℕ) :
    ContDiff ℝ 2 (fun x : SymMat r ↦ (x : Matrix (Fin r) (Fin r) ℝ).det) := by
  refine ContDiff.matrix_det fun i j ↦ ?_
  let L : SymMat r →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ (x : Matrix (Fin r) (Fin r) ℝ) i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact L.toContinuousLinearMap.contDiff

end Helpers

/-! ### Theorem 2.1 -/

/-- Characterization of matrix-variate GIG distributions under `symPsi α β`: let `α, β > 0`
be distinct, let `X, Y` be independent `posDefCone r`-valued random symmetric matrices with `C^2`
strictly positive densities on `posDefCone r`, and let `(U, V) = symPsi α β (X, Y)`. If `U` and `V`
are independent, then there exist `lam ∈ ℝ` and `a, b ∈ posDefCone r` such that
`X ~ MGIG(lam, α • a, b)`, `Y ~ MGIG(-lam, a, β • b)`, `U ~ MGIG(lam, α • b, a)`, and
`V ~ MGIG(-lam, b, β • a)`. -/
theorem charac_mgig
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β)
    {X Y U V : Ω → SymMat r} (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hU_def : U = fun ω ↦ (symPsi α β (X ω) (Y ω)).1)
    (hV_def : V = fun ω ↦ (symPsi α β (X ω) (Y ω)).2)
    {fX fY : SymMat r → ℝ}
    (hfX_cd : ContDiffOn ℝ 2 fX (posDefCone r)) (hfY_cd : ContDiffOn ℝ 2 fY (posDefCone r))
    (hfX_pos : ∀ x ∈ posDefCone r, 0 < fX x) (hfY_pos : ∀ y ∈ posDefCone r, 0 < fY y)
    (hXY_indep : ProbabilityTheory.IndepFun X Y P)
    (hX_law : P.map X =
      ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).withDensity
        (fun x ↦ ENNReal.ofReal (fX x)))
    (hY_law : P.map Y =
      ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).withDensity
        (fun y ↦ ENNReal.ofReal (fY y)))
    (hUV_indep : ProbabilityTheory.IndepFun U V P) :
    ∃ (lam : ℝ) (a b : SymMat r),
      a ∈ posDefCone r ∧ b ∈ posDefCone r ∧
      P.map X = ProbabilityTheory.mgigMeasure lam (α • (a : Matrix (Fin r) (Fin r) ℝ)) b ∧
      P.map Y = ProbabilityTheory.mgigMeasure (-lam) a (β • (b : Matrix (Fin r) (Fin r) ℝ)) ∧
      P.map U = ProbabilityTheory.mgigMeasure lam (α • (b : Matrix (Fin r) (Fin r) ℝ)) a ∧
      P.map V = ProbabilityTheory.mgigMeasure (-lam) b (β • (a : Matrix (Fin r) (Fin r) ℝ)) := by
  obtain ⟨fU, fV, hfU_cd, hfV_cd, hfU_pos, hfV_pos, hU_law, hV_law, hgs⟩ :=
    exists_smooth_pos_densities_UV hα.le hβ.le hX_meas hY_meas hU_def hV_def
      hfX_cd hfY_cd hfX_pos hfY_pos hXY_indep hX_law hY_law hUV_indep
  have hfX_int := integrableOn_of_map_withDensity_pos hfX_cd.continuousOn hfX_pos hX_law
  have hfY_int := integrableOn_of_map_withDensity_pos hfY_cd.continuousOn hfY_pos hY_law
  have hfU_int := integrableOn_of_map_withDensity_pos hfU_cd.continuousOn hfU_pos hU_law
  have hfV_int := integrableOn_of_map_withDensity_pos hfV_cd.continuousOn hfV_pos hV_law
  obtain ⟨a_fn, b_fn, l_fn, cU, cV, cX, cY, ha_cd, hb_cd, hl_cd, hcU_cd, hcV_cd, hcX_cd, hcY_cd,
      hhu, hhv, hhx, hhy⟩ :=
    radial_gig_log_density_decomposition hα hβ hαβ hfX_cd hfY_cd hfU_cd hfV_cd
      hfX_pos hfY_pos hfU_pos hfV_pos hfX_int hfY_int hgs
  obtain ⟨lam, A, B, γU, γV, γX, γY, hgU, hgV, hgX, hgY⟩ :=
    solve_matrix_gig_functional_eqs hα hβ hαβ hgs ha_cd hb_cd hl_cd
      hcU_cd hcV_cd hcX_cd hcY_cd hhu hhv hhx hhy
  have hfU_eq : ∀ x ∈ posDefCone r, fU x =
      Real.exp γU * (x : Matrix (Fin r) (Fin r) ℝ).det ^ (lam - ((r : ℝ) + 1) / 2) *
        Real.exp (-(((α • B : SymMat r) : Matrix (Fin r) (Fin r) ℝ) *
            (x : Matrix (Fin r) (Fin r) ℝ)).trace -
          ((A : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)⁻¹).trace) := by
    intro x hx
    have hlog := hgU x hx
    rw [logDensityG1_def] at hlog
    rw [← Real.exp_log (hfU_pos x hx), hlog, ← exp_log_det_rpow hx,
      smul_symMat_coe_trace, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hfV_eq : ∀ x ∈ posDefCone r, fV x =
      Real.exp γV * (x : Matrix (Fin r) (Fin r) ℝ).det ^ (-lam - ((r : ℝ) + 1) / 2) *
        Real.exp (-((B : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)).trace -
          (((β • A : SymMat r) : Matrix (Fin r) (Fin r) ℝ) *
            (x : Matrix (Fin r) (Fin r) ℝ)⁻¹).trace) := by
    intro x hx
    have hlog := hgV x hx
    rw [logDensityG2_def] at hlog
    have hlog_fV : Real.log (fV x) =
        (-lam - ((r : ℝ) + 1) / 2) * Real.log (x : Matrix (Fin r) (Fin r) ℝ).det -
          ((B : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)).trace -
          β * ((A : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)⁻¹).trace + γV := by
      linarith
    rw [← Real.exp_log (hfV_pos x hx), hlog_fV, ← exp_log_det_rpow hx,
      smul_symMat_coe_trace_inv, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hfX_eq : ∀ x ∈ posDefCone r, fX x =
      Real.exp γX * (x : Matrix (Fin r) (Fin r) ℝ).det ^ (lam - ((r : ℝ) + 1) / 2) *
        Real.exp (-(((α • A : SymMat r) : Matrix (Fin r) (Fin r) ℝ) *
            (x : Matrix (Fin r) (Fin r) ℝ)).trace -
          ((B : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)⁻¹).trace) := by
    intro x hx
    have hlog := hgX x hx
    rw [logDensityG1_def] at hlog
    rw [← Real.exp_log (hfX_pos x hx), hlog, ← exp_log_det_rpow hx,
      smul_symMat_coe_trace, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hfY_eq : ∀ x ∈ posDefCone r, fY x =
      Real.exp γY * (x : Matrix (Fin r) (Fin r) ℝ).det ^ (-lam - ((r : ℝ) + 1) / 2) *
        Real.exp (-((A : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)).trace -
          (((β • B : SymMat r) : Matrix (Fin r) (Fin r) ℝ) *
            (x : Matrix (Fin r) (Fin r) ℝ)⁻¹).trace) := by
    intro x hx
    have hlog := hgY x hx
    rw [logDensityG2_def] at hlog
    have hlog_fY : Real.log (fY x) =
        (-lam - ((r : ℝ) + 1) / 2) * Real.log (x : Matrix (Fin r) (Fin r) ℝ).det -
          ((A : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)).trace -
          β * ((B : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)⁻¹).trace + γY := by
      linarith
    rw [← Real.exp_log (hfY_pos x hx), hlog_fY, ← exp_log_det_rpow hx,
      smul_symMat_coe_trace_inv, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hcone_meas : MeasurableSet (posDefCone r) := TauCeti.measurableSet_posDefMatrix r
  have hAB_pos : (A : Matrix (Fin r) (Fin r) ℝ).PosDef ∧
      (B : Matrix (Fin r) (Fin r) ℝ).PosDef := by
    by_cases hlam : 0 ≤ lam
    · have hfX_int' := hfX_int.congr_fun hfX_eq hcone_meas
      have hfU_int' := hfU_int.congr_fun hfU_eq hcone_meas
      have hαA := posDef_of_integrableOn_mgigForm hlam (Real.exp_pos γX) hfX_int'
      have hαB := posDef_of_integrableOn_mgigForm hlam (Real.exp_pos γU) hfU_int'
      exact ⟨posDef_of_smul_posDef hα hαA, posDef_of_smul_posDef hα hαB⟩
    · have hmlam : 0 ≤ -lam := by linarith
      have hfY_int' := hfY_int.congr_fun hfY_eq hcone_meas
      have hfV_int' := hfV_int.congr_fun hfV_eq hcone_meas
      exact ⟨posDef_of_integrableOn_mgigForm hmlam (Real.exp_pos γY) hfY_int',
        posDef_of_integrableOn_mgigForm hmlam (Real.exp_pos γV) hfV_int'⟩
  obtain ⟨hA_pd, hB_pd⟩ := hAB_pos
  have hX_law' : P.map X =
      ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).withDensity
        (fun x : SymMat r ↦ ENNReal.ofReal
          (Real.exp γX * (x : Matrix (Fin r) (Fin r) ℝ).det ^ (lam - ((r : ℝ) + 1) / 2) *
            Real.exp (-((α • (A : Matrix (Fin r) (Fin r) ℝ)) *
                (x : Matrix (Fin r) (Fin r) ℝ)).trace -
              ((B : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)⁻¹).trace))) := by
    rw [hX_law]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hcone_meas] with x hx
    rw [hfX_eq x hx, Submodule.coe_smul_of_tower]
  have hY_law' : P.map Y =
      ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).withDensity
        (fun x : SymMat r ↦ ENNReal.ofReal
          (Real.exp γY * (x : Matrix (Fin r) (Fin r) ℝ).det ^ (-lam - ((r : ℝ) + 1) / 2) *
            Real.exp (-((A : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)).trace -
              ((β • (B : Matrix (Fin r) (Fin r) ℝ)) *
                (x : Matrix (Fin r) (Fin r) ℝ)⁻¹).trace))) := by
    rw [hY_law]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hcone_meas] with x hx
    rw [hfY_eq x hx, Submodule.coe_smul_of_tower]
  have hU_law' : P.map U =
      ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).withDensity
        (fun x : SymMat r ↦ ENNReal.ofReal
          (Real.exp γU * (x : Matrix (Fin r) (Fin r) ℝ).det ^ (lam - ((r : ℝ) + 1) / 2) *
            Real.exp (-((α • (B : Matrix (Fin r) (Fin r) ℝ)) *
                (x : Matrix (Fin r) (Fin r) ℝ)).trace -
              ((A : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)⁻¹).trace))) := by
    rw [hU_law]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hcone_meas] with x hx
    rw [hfU_eq x hx, Submodule.coe_smul_of_tower]
  have hV_law' : P.map V =
      ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).withDensity
        (fun x : SymMat r ↦ ENNReal.ofReal
          (Real.exp γV * (x : Matrix (Fin r) (Fin r) ℝ).det ^ (-lam - ((r : ℝ) + 1) / 2) *
            Real.exp (-((B : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)).trace -
              ((β • (A : Matrix (Fin r) (Fin r) ℝ)) *
                (x : Matrix (Fin r) (Fin r) ℝ)⁻¹).trace))) := by
    rw [hV_law]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hcone_meas] with x hx
    rw [hfV_eq x hx, Submodule.coe_smul_of_tower]
  refine ⟨lam, A, B, hA_pd, hB_pd,
    eq_mgigMeasure_of_density_eq (Real.exp_pos γX) (hA_pd.smul hα) hB_pd hX_law',
    eq_mgigMeasure_of_density_eq (Real.exp_pos γY) hA_pd (hB_pd.smul hβ) hY_law',
    eq_mgigMeasure_of_density_eq (Real.exp_pos γU) (hB_pd.smul hα) hA_pd hU_law',
    eq_mgigMeasure_of_density_eq (Real.exp_pos γV) hB_pd (hA_pd.smul hβ) hV_law'⟩

/-! ### Theorem 1.2 -/

section Theorem12

private lemma map_symmetricInv_withDensity {r : ℕ} {f : SymMat r → ℝ}
    (hf_cont : ContinuousOn f (posDefCone r)) (hf_pos : ∀ y ∈ posDefCone r, 0 < f y) :
    (((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).withDensity
        (fun y ↦ ENNReal.ofReal (f y))).map TauCeti.symmetricInv =
      ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).withDensity
        (fun z ↦ ENNReal.ofReal
          (f (TauCeti.symmetricInv z) *
            (z : Matrix (Fin r) (Fin r) ℝ).det ^ (-((r : ℝ) + 1)))) := by
  classical
  set Λ := TauCeti.symmetricLebesgue r
  set C := posDefCone r
  set μ := Λ.restrict C
  have hC_meas : MeasurableSet C := TauCeti.measurableSet_posDefMatrix r
  have hf_piece_meas : Measurable (fun y : SymMat r ↦ ENNReal.ofReal (C.piecewise f 0 y)) :=
    (hf_cont.measurable_piecewise continuous_zero.continuousOn hC_meas).ennreal_ofReal
  have hf_lhs : μ.withDensity (fun y ↦ ENNReal.ofReal (f y)) =
      μ.withDensity (fun y ↦ ENNReal.ofReal (C.piecewise f 0 y)) := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hC_meas] with y hy
    rw [Set.piecewise_eq_of_mem _ _ _ hy]
  let fInv : SymMat r → ℝ := fun z ↦
    C.piecewise f 0 (TauCeti.symmetricInv z) *
      (z : Matrix (Fin r) (Fin r) ℝ).det ^ (-((r : ℝ) + 1))
  have hf_rhs : μ.withDensity (fun z ↦ ENNReal.ofReal
        (f (TauCeti.symmetricInv z) * (z : Matrix (Fin r) (Fin r) ℝ).det ^ (-((r : ℝ) + 1)))) =
      μ.withDensity (fun z ↦ ENNReal.ofReal (fInv z)) := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hC_meas] with z hz
    have hzinv : TauCeti.symmetricInv z ∈ C := symmetricInv_mem_posDefCone hz
    dsimp only [fInv]
    rw [Set.piecewise_eq_of_mem _ _ _ hzinv]
  rw [hf_lhs, hf_rhs]
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply TauCeti.measurable_symmetricInv hE,
    withDensity_apply _ (TauCeti.measurable_symmetricInv hE),
    withDensity_apply _ hE, ← lintegral_indicator (TauCeti.measurable_symmetricInv hE),
    ← lintegral_indicator hE]
  let wDet : SymMat r → ℝ≥0∞ := fun B ↦
    ENNReal.ofReal ((B : Matrix (Fin r) (Fin r) ℝ).det ^ (-((r : ℝ) + 1)))
  let gInd : SymMat r → ℝ≥0∞ :=
    E.indicator (fun z ↦ ENNReal.ofReal (C.piecewise f 0 (TauCeti.symmetricInv z)))
  have h1 :
      ∫⁻ z, E.indicator (fun z ↦ ENNReal.ofReal (fInv z)) z ∂μ =
      ∫⁻ z, (wDet * gInd) z ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hC_meas] with z hz
    dsimp only [Pi.mul_apply, fInv, wDet, gInd]
    by_cases hzE : z ∈ E
    · have hzinv : TauCeti.symmetricInv z ∈ C := symmetricInv_mem_posDefCone hz
      have hpos1 : 0 ≤ C.piecewise f 0 (TauCeti.symmetricInv z) := by
        rw [Set.piecewise_eq_of_mem _ _ _ hzinv]
        exact (hf_pos _ hzinv).le
      have hpos2 : 0 ≤ (z : Matrix (Fin r) (Fin r) ℝ).det ^ (-((r : ℝ) + 1)) :=
        Real.rpow_nonneg hz.det_pos.le _
      simp only [Set.indicator_of_mem hzE]
      rw [mul_comm, ← ENNReal.ofReal_mul hpos2, mul_comm]
    · simp [hzE]
  have hdet_meas : Measurable wDet :=
    (continuous_subtype_val.matrix_det.measurable.pow_const _).ennreal_ofReal
  have hind_meas : Measurable gInd :=
    (hf_piece_meas.comp TauCeti.measurable_symmetricInv).indicator hE
  rw [h1, ← lintegral_withDensity_eq_lintegral_mul μ hdet_meas hind_meas]
  change _ = (∫⁻ a, gInd a
      ∂(((TauCeti.symmetricLebesgue r).restrict
          {A : SymMat r | (A : Matrix (Fin r) (Fin r) ℝ).PosDef}).withDensity wDet))
  rw [← TauCeti.map_symmetricInv_symmetricLebesgue r,
    lintegral_map hind_meas TauCeti.measurable_symmetricInv]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem hC_meas] with y hy
  dsimp only [gInd]
  by_cases hyE : TauCeti.symmetricInv y ∈ E
  · simp [Set.mem_preimage, hyE, hy, TauCeti.symmetricInv_symmetricInv hy.det_pos.ne']
  · simp [Set.mem_preimage, hyE]

/-- Characterization of matrix-variate GIG distributions under `symPhi α β`: let `α, β > 0`
be distinct, let `X, Y` be independent `posDefCone r`-valued random symmetric matrices with `C^2`
strictly positive densities on `posDefCone r`, and let `(U, V) = symPhi α β (X, Y)`. If `U` and `V`
are independent, then there exist `lam ∈ ℝ` and `a, b ∈ posDefCone r` such that
`X ~ MGIG(lam, α • a, b)`, `Y ~ MGIG(lam, β • b, a)`, `U ~ MGIG(lam, α • b, a)`, and
`V ~ MGIG(lam, β • a, b)`. -/
theorem chara_mgig
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β)
    {X Y U V : Ω → SymMat r} (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hU_def : U = fun ω ↦ (symPhi α β (X ω) (Y ω)).1)
    (hV_def : V = fun ω ↦ (symPhi α β (X ω) (Y ω)).2)
    {fX fY : SymMat r → ℝ}
    (hfX_cd : ContDiffOn ℝ 2 fX (posDefCone r)) (hfY_cd : ContDiffOn ℝ 2 fY (posDefCone r))
    (hfX_pos : ∀ x ∈ posDefCone r, 0 < fX x) (hfY_pos : ∀ y ∈ posDefCone r, 0 < fY y)
    (hXY_indep : ProbabilityTheory.IndepFun X Y P)
    (hX_law : P.map X =
      ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).withDensity
        (fun x ↦ ENNReal.ofReal (fX x)))
    (hY_law : P.map Y =
      ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).withDensity
        (fun y ↦ ENNReal.ofReal (fY y)))
    (hUV_indep : ProbabilityTheory.IndepFun U V P) :
    ∃ (lam : ℝ) (a b : SymMat r),
      a ∈ posDefCone r ∧ b ∈ posDefCone r ∧
      P.map X = ProbabilityTheory.mgigMeasure lam (α • (a : Matrix (Fin r) (Fin r) ℝ)) b ∧
      P.map Y = ProbabilityTheory.mgigMeasure lam (β • (b : Matrix (Fin r) (Fin r) ℝ)) a ∧
      P.map U = ProbabilityTheory.mgigMeasure lam (α • (b : Matrix (Fin r) (Fin r) ℝ)) a ∧
      P.map V = ProbabilityTheory.mgigMeasure lam (β • (a : Matrix (Fin r) (Fin r) ℝ)) b := by
  let Y' : Ω → SymMat r := TauCeti.symmetricInv ∘ Y
  let V' : Ω → SymMat r := TauCeti.symmetricInv ∘ V
  let U' : Ω → SymMat r := fun ω ↦ (symPsi α β (X ω) (Y' ω)).1
  let V'' : Ω → SymMat r := fun ω ↦ (symPsi α β (X ω) (Y' ω)).2
  let fY' : SymMat r → ℝ := fun z ↦
    fY (TauCeti.symmetricInv z) * (z : Matrix (Fin r) (Fin r) ℝ).det ^ (-((r : ℝ) + 1))
  have hfY'_cd : ContDiffOn ℝ 2 fY' (posDefCone r) := by
    let fY'_alt : SymMat r → ℝ := fun z ↦
      fY (TauCeti.symmetricInv z) * (((z : Matrix (Fin r) (Fin r) ℝ).det) ^ (r + 1))⁻¹
    have halt : ContDiffOn ℝ 2 fY'_alt (posDefCone r) :=
      (hfY_cd.comp (contDiffOn_symmetricInv r) fun _ hz ↦ symmetricInv_mem_posDefCone hz).mul
        (((contDiff_det_symMat r).contDiffOn.pow (r + 1)).inv
          fun _ hz ↦ pow_ne_zero _ hz.det_pos.ne')
    refine halt.congr fun z hz ↦ ?_
    dsimp only [fY', fY'_alt]
    rw [show -((r : ℝ) + 1) = -((r + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hz.det_pos.le, Real.rpow_natCast]
  have hfY'_pos : ∀ z ∈ posDefCone r, 0 < fY' z := fun z hz ↦
    mul_pos (hfY_pos _ (symmetricInv_mem_posDefCone hz)) (Real.rpow_pos_of_pos hz.det_pos _)
  have hY'_law : P.map Y' =
      ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).withDensity
        (fun z ↦ ENNReal.ofReal (fY' z)) := by
    dsimp only [Y']
    rw [← Measure.map_map TauCeti.measurable_symmetricInv hY_meas, hY_law]
    exact map_symmetricInv_withDensity hfY_cd.continuousOn hfY_pos
  have hX_pos := ae_mem_posDefCone_of_map_withDensity hX_meas hX_law
  have hY_pos := ae_mem_posDefCone_of_map_withDensity hY_meas hY_law
  obtain ⟨hUV'_ae, hXY_iff, hUV_iff, h_laws⟩ :=
    chara_iff_charac hα.le hβ.le hX_meas hY_meas hX_pos hY_pos hU_def hV_def rfl rfl
  have hU'_ae : U =ᵐ[P] U' := hUV'_ae.mono fun ω hω ↦ congrArg Prod.fst hω
  have hV''_ae : V' =ᵐ[P] V'' := hUV'_ae.mono fun ω hω ↦ congrArg Prod.snd hω
  have hXY'_indep : ProbabilityTheory.IndepFun X Y' P := hXY_iff.mp hXY_indep
  have hU'V''_indep : ProbabilityTheory.IndepFun U' V'' P :=
    (hUV_iff.mp hUV_indep).congr hU'_ae hV''_ae
  obtain ⟨lam, a, b, ha, hb, hmX, hmY', hmU', hmV''⟩ :=
    charac_mgig hα hβ hαβ hX_meas (TauCeti.measurable_symmetricInv.comp hY_meas) rfl rfl
      hfX_cd hfY'_cd hfX_pos hfY'_pos hXY'_indep hX_law hY'_law hU'V''_indep
  have hmU : P.map U =
      ProbabilityTheory.mgigMeasure lam (α • (b : Matrix (Fin r) (Fin r) ℝ)) a := by
    rwa [Measure.map_congr hU'_ae]
  have hmV' : P.map V' =
      ProbabilityTheory.mgigMeasure (-lam) b (β • (a : Matrix (Fin r) (Fin r) ℝ)) := by
    rwa [Measure.map_congr hV''_ae]
  obtain ⟨hX_eq, hY_eq, hU_eq, hV_eq⟩ := (h_laws lam a b).mpr ⟨hmX, hmY', hmU, hmV'⟩
  exact ⟨lam, a, b, ha, hb, hX_eq, hY_eq, hU_eq, hV_eq⟩

end Theorem12

end Papers.arxiv_2602_12713
