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
public import Papers.arxiv_2602_12713.JacobianAndDirect

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Congruence

/-!
# Marginal Smooth Positive Densities and MGIG Density Identification

This module provides the measure-theoretic bridges used in Section 2 of Letac, Piccioni, and
Wesołowski (`arXiv:2602.12713`, Theorems 1.2 and 2.1), proved under standard Lean axioms:

1. **Marginal `C^2` positive densities (`exists_smooth_pos_densities_UV`)**: if `(X, Y)` are
   independent symmetric positive-definite random matrices with `C^2` strictly positive densities
   `fX, fY` on `posDefCone r`, and `(U, V) = symPsi α β (X, Y)` (`0 ≤ α, 0 ≤ β`) has independent
   components, then `U` and `V` admit `C^2` strictly positive densities `fU, fV` on
   `posDefCone r` satisfying the log-density functional equation `\eqref{gs}`.
2. **Integrability implies positive definiteness (`posDef_of_integrableOn_mgigForm`)**: if an
   `MGIG`-type density kernel with `0 ≤ lam` is integrable on `posDefCone r` against
   `TauCeti.symmetricLebesgue r`, then its linear-trace matrix parameter `M` is positive definite.
3. **Law identification (`eq_mgigMeasure_of_density_eq`)**: a probability law on `SymMat r`
   presented by an `MGIG`-type density on `posDefCone r` with positive-definite parameters `A, B`
   coincides with `ProbabilityTheory.mgigMeasure κ A B`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Pointwise Topology

namespace Papers.arxiv_2602_12713

/-! ### Part 1: Marginal `C^2` Positive Densities for Independent `(U, V)` -/

section MarginalSmoothness

private def symProjCLM (r : ℕ) : Matrix (Fin r) (Fin r) ℝ →L[ℝ] SymMat r :=
  selfAdjointPartL ℝ (Matrix (Fin r) (Fin r) ℝ)

private lemma symProjCLM_eq_symProj {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) :
    symProjCLM r M = symProj M := by
  refine Subtype.ext ?_
  have h : (symProjCLM r M : Matrix (Fin r) (Fin r) ℝ) = (⅟2 : ℝ) • (M + star M) :=
    selfAdjointPart_apply_coe ℝ M
  rw [h, symProj_def, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, invOf_eq_inv]

private lemma measurable_matrix_add {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {A B : Ω → Matrix (Fin r) (Fin r) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω ↦ A ω + B ω) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).add
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hB))

private lemma measurable_symPsi_comp {Ω : Type*} [MeasurableSpace Ω] {r : ℕ} (α β : ℝ)
    {X Y : Ω → SymMat r} (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun ω ↦ symPsi α β (X ω) (Y ω)) := by
  have hx := measurable_subtype_coe.comp hX
  have hy := measurable_subtype_coe.comp hY
  have hmid := (measurable_matrix_add (hx.const_smul α) hy).inv.mul
    (measurable_matrix_add (hx.const_smul β) hy)
  have h1 : Measurable (fun ω ↦
      (psiMap α β (X ω : Matrix (Fin r) (Fin r) ℝ) (Y ω : Matrix (Fin r) (Fin r) ℝ)).1) := by
    simp only [psiMap_fst]; exact hmid.mul hy.inv
  have h2 : Measurable (fun ω ↦
      (psiMap α β (X ω : Matrix (Fin r) (Fin r) ℝ) (Y ω : Matrix (Fin r) (Fin r) ℝ)).2) := by
    simp only [psiMap_snd]; exact hmid.mul hx.inv
  have hfun : (fun ω ↦ symPsi α β (X ω) (Y ω)) = fun ω ↦
      (symProjCLM r
        (psiMap α β (X ω : Matrix (Fin r) (Fin r) ℝ) (Y ω : Matrix (Fin r) (Fin r) ℝ)).1,
       symProjCLM r
        (psiMap α β (X ω : Matrix (Fin r) (Fin r) ℝ) (Y ω : Matrix (Fin r) (Fin r) ℝ)).2) := by
    funext ω; simp [symPsi_def, symProjCLM_eq_symProj]
  rw [hfun]
  exact ((symProjCLM r).continuous.measurable.comp h1).prodMk
    ((symProjCLM r).continuous.measurable.comp h2)

private lemma measurable_symPsi {r : ℕ} (α β : ℝ) :
    Measurable (fun p : SymMat r × SymMat r ↦ symPsi α β p.1 p.2) :=
  measurable_symPsi_comp α β measurable_fst measurable_snd

private lemma continuousOn_abs_det_fderiv_symPsi {r : ℕ} {α β : ℝ} (hα : 0 ≤ α) :
    ContinuousOn
      (fun q : SymMat r × SymMat r ↦
        |(fderiv ℝ (fun z : SymMat r × SymMat r ↦ symPsi α β z.1 z.2) q).det|)
      (posDefCone r ×ˢ posDefCone r) := by
  have hopen : IsOpen (posDefCone r ×ˢ posDefCone r) :=
    (TauCeti.isOpen_posDefMatrix r).prod (TauCeti.isOpen_posDefMatrix r)
  exact continuous_abs.comp_continuousOn (ContinuousLinearMap.continuous_det.comp_continuousOn
    ((contDiffOn_symPsi (r := r) (β := β) hα).continuousOn_fderiv_of_isOpen hopen
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2)))

private lemma contDiff_coe_det (r : ℕ) :
    ContDiff ℝ 2 (fun x : SymMat r ↦ (x : Matrix (Fin r) (Fin r) ℝ).det) := by
  refine ContDiff.matrix_det fun i j ↦ ?_
  let L : SymMat r →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ (x : Matrix (Fin r) (Fin r) ℝ) i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact L.toContinuousLinearMap.contDiff

private def psiPullbackDensity {r : ℕ} (α β : ℝ) (fX fY : SymMat r → ℝ)
    (q : SymMat r × SymMat r) : ℝ :=
  fX (symPsi α β q.1 q.2).1 * fY (symPsi α β q.1 q.2).2 *
    (((symPsi α β q.1 q.2).2 : Matrix (Fin r) (Fin r) ℝ).det /
      (q.2 : Matrix (Fin r) (Fin r) ℝ).det) ^ (r + 1)

private lemma contDiffOn_psiPullbackDensity {r : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {fX fY : SymMat r → ℝ}
    (hfX_cd : ContDiffOn ℝ 2 fX (posDefCone r)) (hfY_cd : ContDiffOn ℝ 2 fY (posDefCone r)) :
    ContDiffOn ℝ 2 (psiPullbackDensity α β fX fY) (posDefCone r ×ˢ posDefCone r) := by
  have hpsi_cd : ContDiffOn ℝ 2 (fun q : SymMat r × SymMat r ↦ symPsi α β q.1 q.2)
      (posDefCone r ×ˢ posDefCone r) := contDiffOn_symPsi hα
  have hpsi1 : ContDiffOn ℝ 2 (fun q : SymMat r × SymMat r ↦ (symPsi α β q.1 q.2).1)
      (posDefCone r ×ˢ posDefCone r) := contDiff_fst.comp_contDiffOn hpsi_cd
  have hpsi2 : ContDiffOn ℝ 2 (fun q : SymMat r × SymMat r ↦ (symPsi α β q.1 q.2).2)
      (posDefCone r ×ˢ posDefCone r) := contDiff_snd.comp_contDiffOn hpsi_cd
  have hfX_comp : ContDiffOn ℝ 2 (fun q : SymMat r × SymMat r ↦ fX (symPsi α β q.1 q.2).1)
      (posDefCone r ×ˢ posDefCone r) :=
    hfX_cd.comp hpsi1 fun _ hq ↦ (symPsi_mem_posDefCone hq.1 hq.2 hα hβ).1
  have hfY_comp : ContDiffOn ℝ 2 (fun q : SymMat r × SymMat r ↦ fY (symPsi α β q.1 q.2).2)
      (posDefCone r ×ˢ posDefCone r) :=
    hfY_cd.comp hpsi2 fun _ hq ↦ (symPsi_mem_posDefCone hq.1 hq.2 hα hβ).2
  have hdet_v : ContDiffOn ℝ 2
      (fun q : SymMat r × SymMat r ↦ ((symPsi α β q.1 q.2).2 : Matrix (Fin r) (Fin r) ℝ).det)
      (posDefCone r ×ˢ posDefCone r) :=
    (contDiff_coe_det r).comp_contDiffOn hpsi2
  have hdet_y : ContDiffOn ℝ 2
      (fun q : SymMat r × SymMat r ↦ (q.2 : Matrix (Fin r) (Fin r) ℝ).det)
      (posDefCone r ×ˢ posDefCone r) :=
    ((contDiff_coe_det r).comp contDiff_snd).contDiffOn
  exact (hfX_comp.mul hfY_comp).mul
    ((hdet_v.div hdet_y fun _ hq ↦ hq.2.det_pos.ne').pow (r + 1))

private lemma psiPullbackDensity_pos {r : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {fX fY : SymMat r → ℝ}
    (hfX_pos : ∀ x ∈ posDefCone r, 0 < fX x) (hfY_pos : ∀ y ∈ posDefCone r, 0 < fY y)
    {q : SymMat r × SymMat r} (hq : q ∈ posDefCone r ×ˢ posDefCone r) :
    0 < psiPullbackDensity α β fX fY q := by
  have hψ := symPsi_mem_posDefCone hq.1 hq.2 hα hβ
  exact mul_pos (mul_pos (hfX_pos _ hψ.1) (hfY_pos _ hψ.2))
    (pow_pos (div_pos hψ.2.det_pos hq.2.det_pos) _)

private lemma map_symPsi_prod_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {r : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {X Y U V : Ω → SymMat r} (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hU_def : U = fun ω ↦ (symPsi α β (X ω) (Y ω)).1)
    (hV_def : V = fun ω ↦ (symPsi α β (X ω) (Y ω)).2)
    {fX fY : SymMat r → ℝ}
    (hfX_cont : ContinuousOn fX (posDefCone r)) (hfY_cont : ContinuousOn fY (posDefCone r))
    (hfX_pos : ∀ x ∈ posDefCone r, 0 < fX x) (hfY_pos : ∀ y ∈ posDefCone r, 0 < fY y)
    (hXY_indep : ProbabilityTheory.IndepFun X Y P)
    (hX_law : P.map X =
      ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).withDensity
        (fun x ↦ ENNReal.ofReal (fX x)))
    (hY_law : P.map Y =
      ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).withDensity
        (fun y ↦ ENNReal.ofReal (fY y))) :
    P.map (fun ω ↦ (U ω, V ω)) =
      (((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).prod
        ((TauCeti.symmetricLebesgue r).restrict (posDefCone r))).withDensity
          (fun q : SymMat r × SymMat r ↦ ENNReal.ofReal (psiPullbackDensity α β fX fY q)) := by
  classical
  set Λ := (TauCeti.symmetricLebesgue r).prod (TauCeti.symmetricLebesgue r)
  set S : Set (SymMat r × SymMat r) := posDefCone r ×ˢ posDefCone r
  set Ψ : SymMat r × SymMat r → SymMat r × SymMat r := fun q ↦ symPsi α β q.1 q.2
  have hS_open : IsOpen S := (TauCeti.isOpen_posDefMatrix r).prod (TauCeti.isOpen_posDefMatrix r)
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hcone_meas : MeasurableSet (posDefCone r) := TauCeti.measurableSet_posDefMatrix r
  have hXY_prod : P.map (fun ω ↦ (X ω, Y ω)) =
      (Λ.restrict S).withDensity
        (fun p : SymMat r × SymMat r ↦ ENNReal.ofReal (fX p.1 * fY p.2)) := by
    rw [hXY_indep.map_prod_eq_prod_map_map hX_meas.aemeasurable hY_meas.aemeasurable,
      hX_law, hY_law,
      prod_withDensity₀ ((hfX_cont.aemeasurable hcone_meas).ennreal_ofReal)
        ((hfY_cont.aemeasurable hcone_meas).ennreal_ofReal)]
    have hprod_res :
        ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).prod
          ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)) =
        ((TauCeti.symmetricLebesgue r).prod (TauCeti.symmetricLebesgue r)).restrict
          (posDefCone r ×ˢ posDefCone r) :=
      Measure.prod_restrict (posDefCone r) (posDefCone r)
    rw [hprod_res]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hS_meas] with p hp
    exact (ENNReal.ofReal_mul (hfX_pos _ hp.1).le).symm
  have hUV_eq : (fun ω ↦ (U ω, V ω)) = Ψ ∘ fun ω ↦ (X ω, Y ω) :=
    funext fun ω ↦ Prod.ext (congrFun hU_def ω) (congrFun hV_def ω)
  have hpsi_meas : Measurable Ψ := measurable_symPsi α β
  rw [hUV_eq, ← Measure.map_map hpsi_meas (hX_meas.prodMk hY_meas), hXY_prod]
  have hbij : Set.BijOn Ψ S S :=
    Set.InvOn.bijOn
      ⟨fun p hp ↦ symPsi_involutive hp.1 hp.2 hα hβ,
       fun p hp ↦ symPsi_involutive hp.1 hp.2 hα hβ⟩
      (fun p hp ↦ symPsi_mem_posDefCone hp.1 hp.2 hα hβ)
      (fun p hp ↦ symPsi_mem_posDefCone hp.1 hp.2 hα hβ)
  have hderiv : ∀ p ∈ S, HasFDerivWithinAt Ψ (fderiv ℝ Ψ p) S p := fun p hp ↦
    (((contDiffOn_symPsi (r := r) hα).differentiableOn (by norm_num)).differentiableAt
      (hS_open.mem_nhds hp)).hasFDerivAt.hasFDerivWithinAt
  have hjac := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar Λ
    hS_meas.nullMeasurableSet hderiv hbij.injOn
  rw [hbij.image_eq] at hjac
  let J : SymMat r × SymMat r → ℝ := fun q ↦ |(fderiv ℝ Ψ q).det|
  have hJ_meas : Measurable (S.piecewise J 0) :=
    (continuousOn_abs_det_fderiv_symPsi hα).measurable_piecewise
      continuous_zero.continuousOn hS_meas
  let rhsPiece : SymMat r × SymMat r → ℝ := fun q ↦
    (posDefCone r).piecewise fX 0 (Ψ q).1 * (posDefCone r).piecewise fY 0 (Ψ q).2 *
      S.piecewise J 0 q
  have hrhs_meas : Measurable rhsPiece :=
    (((hfX_cont.measurable_piecewise continuous_zero.continuousOn hcone_meas).comp
      (measurable_fst.comp hpsi_meas)).mul
      ((hfY_cont.measurable_piecewise continuous_zero.continuousOn hcone_meas).comp
      (measurable_snd.comp hpsi_meas))).mul hJ_meas
  have hrhs_on_S : ∀ q ∈ S, rhsPiece q = psiPullbackDensity α β fX fY q := by
    intro q hq
    have hψq := symPsi_mem_posDefCone hq.1 hq.2 hα hβ
    dsimp only [rhsPiece, psiPullbackDensity, J]
    rw [Set.piecewise_eq_of_mem _ _ _ hψq.1, Set.piecewise_eq_of_mem _ _ _ hψq.2,
      Set.piecewise_eq_of_mem _ _ _ hq, abs_det_fderiv_symPsi hq hα hβ]
  have hjac_piece :
      ((Λ.restrict S).withDensity (fun x ↦ ENNReal.ofReal (S.piecewise J 0 x))).map Ψ =
        Λ.restrict S := by
    have hcongr :
        (Λ.restrict S).withDensity (fun x ↦ ENNReal.ofReal (S.piecewise J 0 x)) =
          (Λ.restrict S).withDensity (fun x ↦ ENNReal.ofReal (J x)) := by
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem hS_meas] with q hq
      rw [Set.piecewise_eq_of_mem _ _ _ hq]
    rw [hcongr]; exact hjac
  have hpush_piece :
      ((Λ.restrict S).withDensity (fun p ↦ ENNReal.ofReal (fX p.1 * fY p.2))).map Ψ =
      (Λ.restrict S).withDensity (fun q ↦ ENNReal.ofReal (rhsPiece q)) := by
    refine Measure.ext fun E hE ↦ ?_
    rw [Measure.map_apply hpsi_meas hE, withDensity_apply _ (hpsi_meas hE), withDensity_apply _ hE,
      ← lintegral_indicator (hpsi_meas hE), ← lintegral_indicator hE]
    have h1 :
        ∫⁻ p in S, Set.indicator (Ψ ⁻¹' E) (fun p ↦ ENNReal.ofReal (fX p.1 * fY p.2)) p ∂Λ =
        ∫⁻ p in S,
          ((fun x ↦ ENNReal.ofReal (S.piecewise J 0 x)) *
            (Set.indicator E (fun q ↦ ENNReal.ofReal (rhsPiece q)) ∘ Ψ)) p ∂Λ := by
      refine setLIntegral_congr_fun hS_meas fun p hp ↦ ?_
      dsimp only [Pi.mul_apply, Function.comp_apply]
      rw [Set.piecewise_eq_of_mem _ _ _ hp]
      by_cases hmem : Ψ p ∈ E
      · have hinv : Ψ (Ψ p) = p := symPsi_involutive hp.1 hp.2 hα hβ
        have hψp := symPsi_mem_posDefCone hp.1 hp.2 hα hβ
        have hJp : J p =
            (((Ψ p).2 : Matrix (Fin r) (Fin r) ℝ).det /
              (p.2 : Matrix (Fin r) (Fin r) ℝ).det) ^ (r + 1) := abs_det_fderiv_symPsi hp hα hβ
        have hJψp : J (Ψ p) =
            ((p.2 : Matrix (Fin r) (Fin r) ℝ).det /
              ((Ψ p).2 : Matrix (Fin r) (Fin r) ℝ).det) ^ (r + 1) := by
          have := abs_det_fderiv_symPsi hψp hα hβ
          simpa [J, Ψ, hinv] using this
        have hJ_prod : J (Ψ p) * J p = 1 := by
          rw [hJψp, hJp, ← mul_pow, div_mul_div_cancel₀ hψp.2.det_pos.ne',
            div_self hp.2.det_pos.ne', one_pow]
        have hrhs_nn : 0 ≤ rhsPiece (Ψ p) := by
          rw [hrhs_on_S _ hψp]
          exact (psiPullbackDensity_pos hα hβ hfX_pos hfY_pos hψp).le
        have hinv' : symPsi α β (symPsi α β p.1 p.2).1 (symPsi α β p.1 p.2).2 = p := hinv
        simp only [Set.mem_preimage, hmem, Set.indicator_of_mem]
        rw [mul_comm (ENNReal.ofReal (J p)), ← ENNReal.ofReal_mul hrhs_nn,
          hrhs_on_S _ hψp]
        dsimp only [psiPullbackDensity]
        rw [hinv', mul_assoc, ← hJψp, hJ_prod, mul_one]
      · simp [hmem]
    have hE_ind_meas : Measurable (Set.indicator E (fun q ↦ ENNReal.ofReal (rhsPiece q))) :=
      (hrhs_meas.ennreal_ofReal).indicator hE
    rw [h1, ← lintegral_withDensity_eq_lintegral_mul (Λ.restrict S) hJ_meas.ennreal_ofReal
      (hE_ind_meas.comp hpsi_meas)]
    change ∫⁻ p, Set.indicator E (fun q ↦ ENNReal.ofReal (rhsPiece q)) (Ψ p)
        ∂((Λ.restrict S).withDensity (fun x ↦ ENNReal.ofReal (S.piecewise J 0 x))) =
      ∫⁻ q, Set.indicator E (fun q ↦ ENNReal.ofReal (rhsPiece q)) q ∂(Λ.restrict S)
    rw [← lintegral_map hE_ind_meas hpsi_meas, hjac_piece]
  rw [hpush_piece]
  have hprod_res :
      ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).prod
        ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)) =
      ((TauCeti.symmetricLebesgue r).prod (TauCeti.symmetricLebesgue r)).restrict
        (posDefCone r ×ˢ posDefCone r) :=
    Measure.prod_restrict (posDefCone r) (posDefCone r)
  rw [hprod_res]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem hS_meas] with q hq
  rw [hrhs_on_S q hq]

private lemma marginal_fst_withDensity_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {G : α × β → ℝ≥0∞}
    (hG : AEMeasurable G (μ.prod ν)) :
    ((μ.prod ν).withDensity G).map Prod.fst = μ.withDensity (fun u ↦ ∫⁻ v, G (u, v) ∂ν) := by
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply measurable_fst hE, withDensity_apply _ (measurable_fst hE),
    withDensity_apply _ hE, ← lintegral_indicator (measurable_fst hE),
    ← lintegral_indicator hE, lintegral_prod _ (hG.indicator (measurable_fst hE))]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ∈ E <;> simp [hu]

private lemma marginal_snd_withDensity_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {G : α × β → ℝ≥0∞}
    (hG : AEMeasurable G (μ.prod ν)) :
    ((μ.prod ν).withDensity G).map Prod.snd = ν.withDensity (fun v ↦ ∫⁻ u, G (u, v) ∂μ) := by
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply measurable_snd hE, withDensity_apply _ (measurable_snd hE),
    withDensity_apply _ hE, ← lintegral_indicator (measurable_snd hE),
    ← lintegral_indicator hE, lintegral_prod_symm _ (hG.indicator (measurable_snd hE))]
  refine lintegral_congr fun v ↦ ?_
  by_cases hv : v ∈ E <;> simp [hv]

private lemma posDefCone_restrict_measure_pos (r : ℕ) :
    0 < ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)) Set.univ := by
  rw [Measure.restrict_apply_univ]
  exact (TauCeti.isOpen_posDefMatrix r).measure_pos (TauCeti.symmetricLebesgue r)
    ⟨⟨1, Matrix.isHermitian_one⟩, Matrix.PosDef.one⟩

private lemma lintegral_pos_of_pos_on_posDefCone {r : ℕ} {h : SymMat r → ℝ}
    (hh_cont : ContinuousOn h (posDefCone r)) (hh_pos : ∀ x ∈ posDefCone r, 0 < h x) :
    0 < ∫⁻ x, ENNReal.ofReal (h x) ∂((TauCeti.symmetricLebesgue r).restrict (posDefCone r)) := by
  rw [pos_iff_ne_zero]
  intro hzero
  have hae := (lintegral_eq_zero_iff'
    ((hh_cont.aemeasurable (TauCeti.measurableSet_posDefMatrix r)).ennreal_ofReal)).mp hzero
  have hnull : ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)) (posDefCone r) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with x hx hmem
    exact (ENNReal.ofReal_pos.mpr (hh_pos x hmem)).ne' hx
  rw [Measure.restrict_apply_self] at hnull
  have hpos := posDefCone_restrict_measure_pos r
  rw [Measure.restrict_apply_univ] at hpos
  exact hpos.ne' hnull

/-- **Existence of `C^2` positive marginal densities for independent `(U, V) = symPsi α β (X, Y)`**:
if `X` and `Y` are independent with `C^2` strictly positive densities `fX, fY` on `posDefCone r`,
and `(U, V) = symPsi α β (X, Y)` (`0 ≤ α, 0 ≤ β`) has independent components, then `U` and `V` admit
`C^2` strictly positive densities `fU, fV` on `posDefCone r` satisfying the additive log-density
functional equation. -/
theorem exists_smooth_pos_densities_UV
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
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
    ∃ fU fV : SymMat r → ℝ,
      ContDiffOn ℝ 2 fU (posDefCone r) ∧
      ContDiffOn ℝ 2 fV (posDefCone r) ∧
      (∀ u ∈ posDefCone r, 0 < fU u) ∧
      (∀ v ∈ posDefCone r, 0 < fV v) ∧
      P.map U = ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).withDensity
        (fun u ↦ ENNReal.ofReal (fU u)) ∧
      P.map V = ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).withDensity
        (fun v ↦ ENNReal.ofReal (fV v)) ∧
      (∀ x ∈ posDefCone r, ∀ y ∈ posDefCone r,
        logDensityG1 fU (symPsi α β x y).1 + logDensityG2 r fV (symPsi α β x y).2 =
          logDensityG1 fX x + logDensityG2 r fY y) := by
  set μ : Measure (SymMat r) := (TauCeti.symmetricLebesgue r).restrict (posDefCone r)
  have hcone_meas : MeasurableSet (posDefCone r) := TauCeti.measurableSet_posDefMatrix r
  have hS_meas : MeasurableSet (posDefCone r ×ˢ posDefCone r) := hcone_meas.prod hcone_meas
  let g : SymMat r × SymMat r → ℝ := psiPullbackDensity α β fX fY
  have hg_cd : ContDiffOn ℝ 2 g (posDefCone r ×ˢ posDefCone r) :=
    contDiffOn_psiPullbackDensity hα hβ hfX_cd hfY_cd
  have hg_pos : ∀ q ∈ posDefCone r ×ˢ posDefCone r, 0 < g q :=
    fun q hq ↦ psiPullbackDensity_pos hα hβ hfX_pos hfY_pos hq
  have hg_aem : AEMeasurable g (μ.prod μ) := by
    rw [show μ.prod μ = ((TauCeti.symmetricLebesgue r).prod
        (TauCeti.symmetricLebesgue r)).restrict (posDefCone r ×ˢ posDefCone r) from
      Measure.prod_restrict _ _]
    exact hg_cd.continuousOn.aemeasurable hS_meas
  have hG_aem : AEMeasurable (fun q : SymMat r × SymMat r ↦ ENNReal.ofReal (g q)) (μ.prod μ) :=
    hg_aem.ennreal_ofReal
  have hUV_joint : P.map (fun ω ↦ (U ω, V ω)) =
      (μ.prod μ).withDensity (fun q : SymMat r × SymMat r ↦ ENNReal.ofReal (g q)) :=
    map_symPsi_prod_law hα hβ hX_meas hY_meas hU_def hV_def
      hfX_cd.continuousOn hfY_cd.continuousOn hfX_pos hfY_pos hXY_indep hX_law hY_law
  have hUV_eq : (fun ω ↦ (U ω, V ω)) =
      (fun q : SymMat r × SymMat r ↦ symPsi α β q.1 q.2) ∘ fun ω ↦ (X ω, Y ω) :=
    funext fun ω ↦ Prod.ext (congrFun hU_def ω) (congrFun hV_def ω)
  have hUV_pair_meas : Measurable (fun ω ↦ (U ω, V ω)) := by
    rw [show (fun ω ↦ (U ω, V ω)) = fun ω ↦ symPsi α β (X ω) (Y ω) from hUV_eq]
    exact measurable_symPsi_comp α β hX_meas hY_meas
  have hU_meas : Measurable U := measurable_fst.comp hUV_pair_meas
  have hV_meas : Measurable V := measurable_snd.comp hUV_pair_meas
  let mU : SymMat r → ℝ≥0∞ := fun u ↦ ∫⁻ v, ENNReal.ofReal (g (u, v)) ∂μ
  let mV : SymMat r → ℝ≥0∞ := fun v ↦ ∫⁻ u, ENNReal.ofReal (g (u, v)) ∂μ
  have hmU_aem : AEMeasurable mU μ := hG_aem.lintegral_prod_right'
  have hmV_aem : AEMeasurable mV μ := hG_aem.lintegral_prod_left'
  have hU_marg : P.map U = μ.withDensity mU := by
    rw [show U = Prod.fst ∘ fun ω ↦ (U ω, V ω) from rfl,
      ← Measure.map_map measurable_fst hUV_pair_meas, hUV_joint]
    exact marginal_fst_withDensity_prod hG_aem
  have hV_marg : P.map V = μ.withDensity mV := by
    rw [show V = Prod.snd ∘ fun ω ↦ (U ω, V ω) from rfl,
      ← Measure.map_map measurable_snd hUV_pair_meas, hUV_joint]
    exact marginal_snd_withDensity_prod hG_aem
  have hprod_eq :
      (μ.prod μ).withDensity (fun q : SymMat r × SymMat r ↦ mU q.1 * mV q.2) =
      (μ.prod μ).withDensity (fun q : SymMat r × SymMat r ↦ ENNReal.ofReal (g q)) := by
    rw [← prod_withDensity₀ hmU_aem hmV_aem, ← hU_marg, ← hV_marg,
      ← hUV_indep.map_prod_eq_prod_map_map hU_meas.aemeasurable hV_meas.aemeasurable, hUV_joint]
  have hae_prod : (fun q : SymMat r × SymMat r ↦ ENNReal.ofReal (g q)) =ᵐ[μ.prod μ]
      (fun q : SymMat r × SymMat r ↦ mU q.1 * mV q.2) :=
    (withDensity_eq_iff_of_sigmaFinite hG_aem
      ((hmU_aem.comp_fst).mul (hmV_aem.comp_snd))).mp hprod_eq.symm
  have hae_uv : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, ENNReal.ofReal (g (u, v)) = mU u * mV v :=
    Measure.ae_ae_of_ae_prod hae_prod
  have hae_vu : ∀ᵐ v ∂μ, ∀ᵐ u ∂μ, ENNReal.ofReal (g (u, v)) = mU u * mV v := by
    have hae_swap : ∀ᵐ q ∂μ.prod μ, ENNReal.ofReal (g (q.2, q.1)) = mU q.2 * mV q.1 :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae_prod
    exact Measure.ae_ae_of_ae_prod hae_swap
  have hmU_int_ne_top : ∫⁻ u, mU u ∂μ ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply mU MeasurableSet.univ, ← hU_marg,
      Measure.map_apply hU_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
    exact ENNReal.one_ne_top
  have hmV_int_ne_top : ∫⁻ v, mV v ∂μ ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply mV MeasurableSet.univ, ← hV_marg,
      Measure.map_apply hV_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
    exact ENNReal.one_ne_top
  have hmU_lt_top : ∀ᵐ u ∂μ, mU u < ⊤ := ae_lt_top' hmU_aem hmU_int_ne_top
  have hmV_lt_top : ∀ᵐ v ∂μ, mV v < ⊤ := ae_lt_top' hmV_aem hmV_int_ne_top
  have hμ_ne : NeZero μ :=
    ⟨fun h0 ↦ (posDefCone_restrict_measure_pos r).ne' (congrArg (· Set.univ) h0)⟩
  obtain ⟨v₀, hv₀_cone, hv₀_top, hv₀_ae⟩ :=
    ((ae_restrict_mem hcone_meas).and (hmV_lt_top.and hae_vu)).exists
  obtain ⟨u₀, hu₀_cone, hu₀_top, hu₀_ae⟩ :=
    ((ae_restrict_mem hcone_meas).and (hmU_lt_top.and hae_uv)).exists
  have hv₀_pos : 0 < mV v₀ := lintegral_pos_of_pos_on_posDefCone
    (hg_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hu ↦ ⟨hu, hv₀_cone⟩)
    fun u hu ↦ hg_pos (u, v₀) ⟨hu, hv₀_cone⟩
  have hu₀_pos : 0 < mU u₀ := lintegral_pos_of_pos_on_posDefCone
    (hg_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hv ↦ ⟨hu₀_cone, hv⟩)
    fun v hv ↦ hg_pos (u₀, v) ⟨hu₀_cone, hv⟩
  let cV : ℝ := (mV v₀).toReal
  let cU : ℝ := (mU u₀).toReal
  have hcV_pos : 0 < cV := ENNReal.toReal_pos hv₀_pos.ne' hv₀_top.ne
  have hcU_pos : 0 < cU := ENNReal.toReal_pos hu₀_pos.ne' hu₀_top.ne
  let fU : SymMat r → ℝ := fun u ↦ g (u, v₀) / cV
  let fV : SymMat r → ℝ := fun v ↦ g (u₀, v) / cU
  have hfU_cd : ContDiffOn ℝ 2 fU (posDefCone r) :=
    (hg_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun _ hu ↦ ⟨hu, hv₀_cone⟩).div_const cV
  have hfV_cd : ContDiffOn ℝ 2 fV (posDefCone r) :=
    (hg_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun _ hv ↦ ⟨hu₀_cone, hv⟩).div_const cU
  have hfU_pos : ∀ u ∈ posDefCone r, 0 < fU u :=
    fun u hu ↦ div_pos (hg_pos (u, v₀) ⟨hu, hv₀_cone⟩) hcV_pos
  have hfV_pos : ∀ v ∈ posDefCone r, 0 < fV v :=
    fun v hv ↦ div_pos (hg_pos (u₀, v) ⟨hu₀_cone, hv⟩) hcU_pos
  have hfU_law : P.map U = μ.withDensity (fun u ↦ ENNReal.ofReal (fU u)) := by
    rw [hU_marg]
    refine withDensity_congr_ae ?_
    filter_upwards [hv₀_ae] with u hu
    dsimp only [fU, cV]
    rw [ENNReal.ofReal_div_of_pos hcV_pos, hu, ENNReal.ofReal_toReal hv₀_top.ne,
      ENNReal.mul_div_cancel_right hv₀_pos.ne' hv₀_top.ne]
  have hfV_law : P.map V = μ.withDensity (fun v ↦ ENNReal.ofReal (fV v)) := by
    rw [hV_marg]
    refine withDensity_congr_ae ?_
    filter_upwards [hu₀_ae] with v hv
    dsimp only [fV, cU]
    rw [ENNReal.ofReal_div_of_pos hcU_pos, hv, mul_comm, ENNReal.ofReal_toReal hu₀_top.ne,
      ENNReal.mul_div_cancel_right hu₀_pos.ne' hu₀_top.ne]
  refine ⟨fU, fV, hfU_cd, hfV_cd, hfU_pos, hfV_pos, hfU_law, hfV_law, ?_⟩
  exact log_density_functional_eq_of_indep hα hβ rfl hX_meas hY_meas hU_def hV_def
    hfX_cd.continuousOn hfY_cd.continuousOn hfU_cd.continuousOn hfV_cd.continuousOn
    hfX_pos hfY_pos hfU_pos hfV_pos hXY_indep hX_law hY_law hUV_indep hfU_law hfV_law

end MarginalSmoothness

/-! ### Part 2: Integrability Implies `PosDef` and MGIG Law Identification -/

section MGIGIntegrability

private lemma entry_abs_le_norm {r : ℕ} (A : SymMat r) (i j : Fin r) :
    |(A : Matrix (Fin r) (Fin r) ℝ) i j| ≤ ‖A‖ := by
  let _ : NormedAddCommGroup (Matrix (Fin r) (Fin r) ℝ) := Matrix.frobeniusNormedAddCommGroup
  rw [← Real.norm_eq_abs]
  exact Matrix.norm_apply_le_frobenius_norm (A : Matrix (Fin r) (Fin r) ℝ) i j

private lemma posDef_of_dist_one_le {r : ℕ} {w : SymMat r}
    (hw : dist w ⟨1, Matrix.isHermitian_one⟩ ≤ 1 / (4 * ((r : ℝ) + 1))) :
    (w : Matrix (Fin r) (Fin r) ℝ).PosDef := by
  let I₁ : SymMat r := ⟨1, Matrix.isHermitian_one⟩
  have hδ_pos : 0 < 1 / (4 * ((r : ℝ) + 1)) := by positivity
  have hentry : ∀ i j : Fin r,
      |(w : Matrix (Fin r) (Fin r) ℝ) i j - (1 : Matrix (Fin r) (Fin r) ℝ) i j| ≤
        1 / (4 * ((r : ℝ) + 1)) := fun i j ↦ by
    have h1 := entry_abs_le_norm (w - I₁) i j
    rw [dist_eq_norm] at hw
    exact h1.trans hw
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (selfAdjoint.isHermitian_coe w) fun x hx ↦ ?_
  have hsum_sq_pos : 0 < ∑ i : Fin r, x i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hquad_split :
      star x ⬝ᵥ ((w : Matrix (Fin r) (Fin r) ℝ) *ᵥ x) =
        ∑ i : Fin r, x i ^ 2 +
          ∑ i : Fin r, ∑ j : Fin r,
            x i * ((w : Matrix (Fin r) (Fin r) ℝ) i j -
              (1 : Matrix (Fin r) (Fin r) ℝ) i j) * x j := by
    calc star x ⬝ᵥ ((w : Matrix (Fin r) (Fin r) ℝ) *ᵥ x)
        = star x ⬝ᵥ ((1 : Matrix (Fin r) (Fin r) ℝ) *ᵥ x) +
            star x ⬝ᵥ (((w : Matrix (Fin r) (Fin r) ℝ) - 1) *ᵥ x) := by
          rw [← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel]
      _ = ∑ i : Fin r, x i ^ 2 +
            ∑ i : Fin r, ∑ j : Fin r,
              x i * ((w : Matrix (Fin r) (Fin r) ℝ) i j -
                (1 : Matrix (Fin r) (Fin r) ℝ) i j) * x j := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Finset.mul_sum, sq,
            mul_assoc]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Matrix.one_apply]
  have herr_bound :
      |∑ i : Fin r, ∑ j : Fin r,
          x i * ((w : Matrix (Fin r) (Fin r) ℝ) i j - (1 : Matrix (Fin r) (Fin r) ℝ) i j) * x j| ≤
        (1 / 4) * ∑ i : Fin r, x i ^ 2 := by
    calc
      |∑ i : Fin r, ∑ j : Fin r,
          x i * ((w : Matrix (Fin r) (Fin r) ℝ) i j - (1 : Matrix (Fin r) (Fin r) ℝ) i j) * x j|
          ≤ ∑ i : Fin r, ∑ j : Fin r,
              |x i * ((w : Matrix (Fin r) (Fin r) ℝ) i j -
                (1 : Matrix (Fin r) (Fin r) ℝ) i j) * x j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin r, ∑ j : Fin r,
            (1 / (4 * ((r : ℝ) + 1))) * ((x i ^ 2 + x j ^ 2) / 2) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul, mul_comm |x i|, mul_assoc]
          refine mul_le_mul (hentry i j) ?_ (by positivity) hδ_pos.le
          have h2ab := two_mul_le_add_sq |x i| |x j|
          rw [sq_abs, sq_abs] at h2ab
          linarith
      _ = (1 / (4 * ((r : ℝ) + 1)) * (r : ℝ)) * ∑ i : Fin r, x i ^ 2 := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ (1 / 4) * ∑ i : Fin r, x i ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ hsum_sq_pos.le
          have hr_lt : (r : ℝ) ≤ (r : ℝ) + 1 := by linarith
          have hden : 0 < 4 * ((r : ℝ) + 1) := by positivity
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
          linarith
  have habs := abs_le.mp herr_bound
  rw [hquad_split]
  linarith

private lemma diag_entry_bounds_of_dist_one_le {r : ℕ} {w : SymMat r}
    (hw : dist w ⟨1, Matrix.isHermitian_one⟩ ≤ 1 / (4 * ((r : ℝ) + 1))) (i : Fin r) :
    3 / 4 ≤ (w : Matrix (Fin r) (Fin r) ℝ) i i ∧ (w : Matrix (Fin r) (Fin r) ℝ) i i ≤ 5 / 4 := by
  let I₁ : SymMat r := ⟨1, Matrix.isHermitian_one⟩
  have h1 := entry_abs_le_norm (w - I₁) i i
  rw [dist_eq_norm] at hw
  have h2 : |(w : Matrix (Fin r) (Fin r) ℝ) i i - 1| ≤ 1 / 4 := by
    have hδ : 1 / (4 * ((r : ℝ) + 1)) ≤ 1 / 4 := by
      have hden : (4 : ℝ) ≤ 4 * ((r : ℝ) + 1) := by
        have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        linarith
      exact one_div_le_one_div_of_le (by norm_num) hden
    have hsub : ((w - I₁ : SymMat r) : Matrix (Fin r) (Fin r) ℝ) i i =
        (w : Matrix (Fin r) (Fin r) ℝ) i i - 1 := by simp [I₁]
    rw [← hsub]
    exact h1.trans (hw.trans hδ)
  have h3 := abs_le.mp h2
  exact ⟨by linarith, by linarith⟩

/-- **Integrability implies positive definiteness**: if
`C * (det x) ^ (lam - (r + 1) / 2) * exp (-tr(M * x) - tr(N * x⁻¹))` with `C > 0` and `0 ≤ lam` is
integrable on `posDefCone r` with respect to `TauCeti.symmetricLebesgue r`, then `M` is positive
definite. -/
theorem posDef_of_integrableOn_mgigForm {r : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {M N : SymMat r} {C : ℝ} (hC : 0 < C)
    (hint : IntegrableOn
      (fun x : SymMat r ↦
        C * (x : Matrix (Fin r) (Fin r) ℝ).det ^ (lam - ((r : ℝ) + 1) / 2) *
          Real.exp (-((M : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)).trace -
            ((N : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)⁻¹).trace))
      (posDefCone r) (TauCeti.symmetricLebesgue r)) :
    (M : Matrix (Fin r) (Fin r) ℝ).PosDef := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Subsingleton.elim (M : Matrix (Fin 0) (Fin 0) ℝ) 1 ▸ Matrix.PosDef.one
  · by_contra hM_not
    have hM_herm : (M : Matrix (Fin r) (Fin r) ℝ).IsHermitian := selfAdjoint.isHermitian_coe M
    have hnot_all : ¬ ∀ i : Fin r, 0 < hM_herm.eigenvalues i :=
      fun hall ↦ hM_not (hM_herm.posDef_iff_eigenvalues_pos.mpr hall)
    obtain ⟨i₀, hi₀⟩ := not_forall.mp hnot_all
    have hi₀_le : hM_herm.eigenvalues i₀ ≤ 0 := not_lt.mp hi₀
    set U : Matrix (Fin r) (Fin r) ℝ := (hM_herm.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
    have hUU : U * Uᵀ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.mul_star_self_of_mem hM_herm.eigenvectorUnitary.2
    have hUtU : Uᵀ * U = 1 := mul_eq_one_comm.mp hUU
    have hU_isUnit : IsUnit U := ⟨⟨U, Uᵀ, hUU, hUtU⟩, rfl⟩
    have hU_det_ne : U.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det U).mp hU_isUnit).ne_zero
    have hM_diag : Uᵀ * (M : Matrix (Fin r) (Fin r) ℝ) * U =
        Matrix.diagonal hM_herm.eigenvalues := by
      have hspec := hM_herm.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply] at hspec
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Function.comp_def] using hspec
    set Λ : Measure (SymMat r) := TauCeti.symmetricLebesgue r
    have hcone_meas : MeasurableSet (posDefCone r) := TauCeti.measurableSet_posDefMatrix r
    let I₁ : SymMat r := ⟨1, Matrix.isHermitian_one⟩
    let δ : ℝ := 1 / (4 * ((r : ℝ) + 1))
    let W : Set (SymMat r) := Metric.closedBall I₁ δ
    have hW_compact : IsCompact W := isCompact_closedBall I₁ δ
    have hW_meas : MeasurableSet W := Metric.isClosed_closedBall.measurableSet
    have hW_cone : W ⊆ posDefCone r := fun _ hw ↦ posDef_of_dist_one_le hw
    have hW_pos : 0 < Λ W := by
      refine lt_of_lt_of_le ?_ (measure_mono Metric.ball_subset_closedBall)
      exact Metric.isOpen_ball.measure_pos Λ
        ⟨I₁, Metric.mem_ball_self (show (0 : ℝ) < δ by dsimp only [δ]; positivity)⟩
    have hW_lt_top : Λ W < ⊤ := hW_compact.measure_lt_top
    let d : ℕ → Fin r → ℝ := fun k i ↦ if i = i₀ then (2 : ℝ) ^ k else 1
    let D : ℕ → Matrix (Fin r) (Fin r) ℝ := fun k ↦ Matrix.diagonal (d k)
    have hD_det : ∀ k : ℕ, (D k).det = (2 : ℝ) ^ k := fun k ↦ by
      simp [D, d, Matrix.det_diagonal, Finset.prod_ite_eq']
    have hUD_isUnit : ∀ k : ℕ, IsUnit (U * D k) := fun k ↦ by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, hD_det]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero hU_det_ne (pow_ne_zero _ (by norm_num)))
    let Ck : ℕ → Matrix.GeneralLinearGroup (Fin r) ℝ := fun k ↦ (hUD_isUnit k).unit
    have hCk_coe : ∀ k : ℕ, (Ck k : Matrix (Fin r) (Fin r) ℝ) = U * D k := fun _ ↦ rfl
    have hCk_det : ∀ k : ℕ,
        |(Ck k : Matrix (Fin r) (Fin r) ℝ).det| = |U.det| * (2 : ℝ) ^ k := fun k ↦ by
      rw [hCk_coe, Matrix.det_mul, hD_det, abs_mul,
        abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) k)]
    have hconj_coord : ∀ (k : ℕ) (w : SymMat r),
        (Uᵀ * ((Matrix.GeneralLinearGroup.symmetricCongruence (Ck k) w : SymMat r) :
          Matrix (Fin r) (Fin r) ℝ) * U) i₀ i₀ =
        (2 : ℝ) ^ (2 * k) * (w : Matrix (Fin r) (Fin r) ℝ) i₀ i₀ := by
      intro k w
      rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply, hCk_coe,
        Matrix.transpose_mul, Matrix.diagonal_transpose]
      have hassoc : Uᵀ * (U * D k * (w : Matrix (Fin r) (Fin r) ℝ) * (D k * Uᵀ)) * U =
          (Uᵀ * U) * (D k * (w : Matrix (Fin r) (Fin r) ℝ) * D k) * (Uᵀ * U) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, hUtU, Matrix.one_mul, Matrix.mul_one]
      simp only [D, d, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
      rw [pow_mul', sq]
      ring
    let S : ℕ → Set (SymMat r) := fun k ↦ Matrix.GeneralLinearGroup.symmetricCongruence (Ck k) '' W
    have hS_sub : ∀ k : ℕ, S k ⊆ posDefCone r := by
      rintro k _ ⟨w, hw, rfl⟩
      exact (Matrix.GeneralLinearGroup.posDef_symmetricCongruence_iff (Ck k) w).mpr (hW_cone hw)
    have hS_meas : ∀ k : ℕ, MeasurableSet (S k) := fun k ↦
      (hW_compact.image
        (Matrix.GeneralLinearGroup.symmetricCongruence (Ck k)).continuous).isClosed.measurableSet
    have hS_disj : Pairwise fun k m ↦ Disjoint (S k) (S m) := by
      intro k m hkm
      wlog hlt : k < m generalizing k m
      · exact (this hkm.symm (lt_of_le_of_ne (not_lt.mp hlt) hkm.symm)).symm
      rw [Set.disjoint_left]
      rintro x ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
      have hcoord := congrArg
        (fun z : SymMat r ↦ (Uᵀ * (z : Matrix (Fin r) (Fin r) ℝ) * U) i₀ i₀) heq
      rw [hconj_coord m w₂, hconj_coord k w₁] at hcoord
      have hb₁ := (diag_entry_bounds_of_dist_one_le hw₁ i₀).2
      have hb₂ := (diag_entry_bounds_of_dist_one_le hw₂ i₀).1
      have hpow_le : (2 : ℝ) ^ (2 * (k + 1)) ≤ (2 : ℝ) ^ (2 * m) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpow_k_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * k) := pow_pos (by norm_num) _
      have hstep1 : (2 : ℝ) ^ (2 * k) * (w₁ : Matrix (Fin r) (Fin r) ℝ) i₀ i₀ ≤
          (2 : ℝ) ^ (2 * k) * (5 / 4) :=
        mul_le_mul_of_nonneg_left hb₁ hpow_k_pos.le
      have hstep2 : (2 : ℝ) ^ (2 * k) * (5 / 4) < (2 : ℝ) ^ (2 * (k + 1)) * (3 / 4) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
        norm_num
        linarith
      have hstep3 : (2 : ℝ) ^ (2 * (k + 1)) * (3 / 4) ≤
          (2 : ℝ) ^ (2 * m) * (w₂ : Matrix (Fin r) (Fin r) ℝ) i₀ i₀ :=
        mul_le_mul hpow_le hb₂ (by norm_num) (pow_nonneg (by norm_num) _)
      linarith
    let φ : SymMat r → ℝ := fun x ↦
      C * (x : Matrix (Fin r) (Fin r) ℝ).det ^ (lam - ((r : ℝ) + 1) / 2) *
        Real.exp (-((M : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)).trace -
          ((N : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)⁻¹).trace)
    let N' : Matrix (Fin r) (Fin r) ℝ := Uᵀ * (N : Matrix (Fin r) (Fin r) ℝ) * U
    have hinv_cont : ContinuousOn (TauCeti.symmetricInv (p := r)) W :=
      (contDiffOn_symmetricInv r).continuousOn.mono hW_cone
    obtain ⟨Binv, hBinv⟩ :=
      (hW_compact.image_of_continuousOn hinv_cont).isBounded.exists_norm_le
    let Binv₀ : ℝ := max Binv 0
    let B₁ : ℝ := ∑ i : Fin r, |hM_herm.eigenvalues i| * (5 / 4)
    let B₂ : ℝ := ∑ i : Fin r, ∑ j : Fin r, |N' i j| * Binv₀
    have htrM_bound : ∀ (k : ℕ) (w : SymMat r), w ∈ W →
        ((M : Matrix (Fin r) (Fin r) ℝ) *
          ((Matrix.GeneralLinearGroup.symmetricCongruence (Ck k) w : SymMat r) :
            Matrix (Fin r) (Fin r) ℝ)).trace ≤ B₁ := by
      intro k w hw
      rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply, hCk_coe,
        Matrix.transpose_mul, Matrix.diagonal_transpose]
      have hcyc : ((M : Matrix (Fin r) (Fin r) ℝ) *
          (U * D k * (w : Matrix (Fin r) (Fin r) ℝ) * (D k * Uᵀ))).trace =
          (Matrix.diagonal hM_herm.eigenvalues *
            (D k * (w : Matrix (Fin r) (Fin r) ℝ) * D k)).trace := by
        calc ((M : Matrix (Fin r) (Fin r) ℝ) *
              (U * D k * (w : Matrix (Fin r) (Fin r) ℝ) * (D k * Uᵀ))).trace
            = (((M : Matrix (Fin r) (Fin r) ℝ) * U) *
                (D k * (w : Matrix (Fin r) (Fin r) ℝ) * D k) * Uᵀ).trace := by
              congr 1; simp only [Matrix.mul_assoc]
          _ = (Uᵀ * (((M : Matrix (Fin r) (Fin r) ℝ) * U) *
                (D k * (w : Matrix (Fin r) (Fin r) ℝ) * D k))).trace := by
              rw [Matrix.trace_mul_comm]
          _ = ((Uᵀ * (M : Matrix (Fin r) (Fin r) ℝ) * U) *
                (D k * (w : Matrix (Fin r) (Fin r) ℝ) * D k)).trace := by
              congr 1; simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal hM_herm.eigenvalues *
                (D k * (w : Matrix (Fin r) (Fin r) ℝ) * D k)).trace := by
              rw [hM_diag]
      rw [hcyc]
      have htr_sum : (Matrix.diagonal hM_herm.eigenvalues *
          (D k * (w : Matrix (Fin r) (Fin r) ℝ) * D k)).trace =
          ∑ i : Fin r, hM_herm.eigenvalues i *
            (d k i * (w : Matrix (Fin r) (Fin r) ℝ) i i * d k i) := by
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, D, Matrix.diagonal_apply]
      rw [htr_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hterm0 : hM_herm.eigenvalues i₀ *
          (d k i₀ * (w : Matrix (Fin r) (Fin r) ℝ) i₀ i₀ * d k i₀) ≤ 0 := by
        have hw0 := (diag_entry_bounds_of_dist_one_le hw i₀).1
        have hpos : 0 ≤ d k i₀ * (w : Matrix (Fin r) (Fin r) ℝ) i₀ i₀ * d k i₀ := by
          dsimp only [d]; simp only [↓reduceIte]; positivity
        exact mul_nonpos_of_nonpos_of_nonneg hi₀_le hpos
      have hrest : ∑ i ∈ Finset.univ.erase i₀,
          hM_herm.eigenvalues i * (d k i * (w : Matrix (Fin r) (Fin r) ℝ) i i * d k i) ≤ B₁ := by
        calc ∑ i ∈ Finset.univ.erase i₀,
              hM_herm.eigenvalues i * (d k i * (w : Matrix (Fin r) (Fin r) ℝ) i i * d k i)
            ≤ ∑ i ∈ Finset.univ.erase i₀, |hM_herm.eigenvalues i| * (5 / 4) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
              have hdi : d k i = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hne
              rw [hdi, one_mul, mul_one]
              have hwi := diag_entry_bounds_of_dist_one_le hw i
              exact mul_le_mul (le_abs_self _) hwi.2 (by linarith) (abs_nonneg _)
          _ ≤ B₁ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ ↦ by positivity
      linarith
    have htrN_bound : ∀ (k : ℕ) (w : SymMat r), w ∈ W →
        ((N : Matrix (Fin r) (Fin r) ℝ) *
          ((Matrix.GeneralLinearGroup.symmetricCongruence (Ck k) w : SymMat r) :
            Matrix (Fin r) (Fin r) ℝ)⁻¹).trace ≤ B₂ := by
      intro k w hw
      let dinv : Fin r → ℝ := fun i ↦ (d k i)⁻¹
      let Dinv : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal dinv
      have hmulDinv : D k * Dinv = 1 := by
        ext i j
        simp only [Dinv, D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with hij
        · subst hij; exact mul_inv_cancel₀ (by dsimp only [d]; split_ifs <;> positivity)
        · rfl
      have hw_inv : (w : Matrix (Fin r) (Fin r) ℝ) * (w : Matrix (Fin r) (Fin r) ℝ)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (hW_cone hw).det_pos.ne'.isUnit
      have hinv_eq :
          ((Matrix.GeneralLinearGroup.symmetricCongruence (Ck k) w : SymMat r) :
            Matrix (Fin r) (Fin r) ℝ)⁻¹ =
          U * Dinv * (w : Matrix (Fin r) (Fin r) ℝ)⁻¹ * Dinv * Uᵀ := by
        rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply, hCk_coe,
          Matrix.transpose_mul, Matrix.diagonal_transpose]
        refine Matrix.inv_eq_right_inv ?_
        calc (U * D k * (w : Matrix (Fin r) (Fin r) ℝ) * (D k * Uᵀ)) *
              (U * Dinv * (w : Matrix (Fin r) (Fin r) ℝ)⁻¹ * Dinv * Uᵀ)
            = U * D k * (w : Matrix (Fin r) (Fin r) ℝ) * D k * (Uᵀ * U) *
                Dinv * (w : Matrix (Fin r) (Fin r) ℝ)⁻¹ * Dinv * Uᵀ := by
              simp only [Matrix.mul_assoc]
          _ = U * D k * (w : Matrix (Fin r) (Fin r) ℝ) * (D k * Dinv) *
                (w : Matrix (Fin r) (Fin r) ℝ)⁻¹ * Dinv * Uᵀ := by
              rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * (D k * Dinv) * Uᵀ := by
              rw [hmulDinv, Matrix.mul_one, Matrix.mul_assoc _ (w : Matrix (Fin r) (Fin r) ℝ),
                hw_inv, Matrix.mul_one, Matrix.mul_assoc U (D k), hmulDinv]
          _ = 1 := by rw [hmulDinv, Matrix.mul_one, hUU]
      rw [hinv_eq]
      have hcyc : ((N : Matrix (Fin r) (Fin r) ℝ) *
          (U * Dinv * (w : Matrix (Fin r) (Fin r) ℝ)⁻¹ * Dinv * Uᵀ)).trace =
          (N' * (Dinv * (w : Matrix (Fin r) (Fin r) ℝ)⁻¹ * Dinv)).trace := by
        calc ((N : Matrix (Fin r) (Fin r) ℝ) *
              (U * Dinv * (w : Matrix (Fin r) (Fin r) ℝ)⁻¹ * Dinv * Uᵀ)).trace
            = (((N : Matrix (Fin r) (Fin r) ℝ) * U) *
                (Dinv * (w : Matrix (Fin r) (Fin r) ℝ)⁻¹ * Dinv) * Uᵀ).trace := by
              congr 1; simp only [Matrix.mul_assoc]
          _ = (Uᵀ * (((N : Matrix (Fin r) (Fin r) ℝ) * U) *
                (Dinv * (w : Matrix (Fin r) (Fin r) ℝ)⁻¹ * Dinv))).trace := by
              rw [Matrix.trace_mul_comm]
          _ = (N' * (Dinv * (w : Matrix (Fin r) (Fin r) ℝ)⁻¹ * Dinv)).trace := by
              congr 1; simp only [N', Matrix.mul_assoc]
      rw [hcyc]
      have htr_sum : (N' * (Dinv * (w : Matrix (Fin r) (Fin r) ℝ)⁻¹ * Dinv)).trace =
          ∑ i : Fin r, ∑ j : Fin r,
            N' i j * (dinv j * (w : Matrix (Fin r) (Fin r) ℝ)⁻¹ j i * dinv i) := by
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Dinv, Matrix.diagonal_apply]
      rw [htr_sum]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have hdinv_bound : ∀ l : Fin r, |dinv l| ≤ 1 := fun l ↦ by
        dsimp only [dinv, d]
        split_ifs
        · rw [abs_of_pos (by positivity)]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        · simp
      have hwinv_entry : |(w : Matrix (Fin r) (Fin r) ℝ)⁻¹ j i| ≤ Binv₀ := by
        rw [← TauCeti.coe_symmetricInv w]
        exact (entry_abs_le_norm (TauCeti.symmetricInv w) j i).trans
          ((hBinv _ (Set.mem_image_of_mem _ hw)).trans (le_max_left _ _))
      calc N' i j * (dinv j * (w : Matrix (Fin r) (Fin r) ℝ)⁻¹ j i * dinv i)
          ≤ |N' i j * (dinv j * (w : Matrix (Fin r) (Fin r) ℝ)⁻¹ j i * dinv i)| := le_abs_self _
        _ = |N' i j| * (|dinv j| * |(w : Matrix (Fin r) (Fin r) ℝ)⁻¹ j i| * |dinv i|) := by
            rw [abs_mul, abs_mul, abs_mul]
        _ ≤ |N' i j| * (1 * Binv₀ * 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact mul_le_mul (mul_le_mul (hdinv_bound j) hwinv_entry (abs_nonneg _) zero_le_one)
              (hdinv_bound i) (abs_nonneg _) (by positivity)
        _ = |N' i j| * Binv₀ := by ring
    let p : ℝ := lam - ((r : ℝ) + 1) / 2
    let ψ : SymMat r → ℝ := fun w ↦ (w : Matrix (Fin r) (Fin r) ℝ).det ^ p
    have hψ_cont : ContinuousOn ψ W := by
      have hdet_cont : Continuous (fun w : SymMat r ↦ (w : Matrix (Fin r) (Fin r) ℝ).det) :=
        continuous_subtype_val.matrix_det
      exact hdet_cont.continuousOn.rpow_const fun w hw ↦ Or.inl (hW_cone hw).det_pos.ne'
    have hψ_int : IntegrableOn ψ W Λ := hψ_cont.integrableOn_compact hW_compact
    have hψ_int_pos : 0 < ∫ w in W, ψ w ∂Λ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ hψ_int]
      · have hsupp : Function.support ψ ∩ W = W := by
          ext w
          simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
          intro hw
          exact (Real.rpow_pos_of_pos (hW_cone hw).det_pos _).ne'
        rw [hsupp]
        exact hW_pos
      · filter_upwards [ae_restrict_mem hW_meas] with w hw
        exact Real.rpow_nonneg (hW_cone hw).det_pos.le _
    let δ₀ : ℝ := C * |U.det| ^ (r + 1) * (U.det ^ 2) ^ p *
      Real.exp (-B₁ - B₂) * ∫ w in W, ψ w ∂Λ
    have hδ₀_pos : 0 < δ₀ := by
      have hU2_pos : 0 < U.det ^ 2 := sq_pos_of_ne_zero hU_det_ne
      have hUabs_pos : 0 < |U.det| := abs_pos.mpr hU_det_ne
      exact mul_pos (mul_pos (mul_pos (mul_pos hC (pow_pos hUabs_pos _))
        (Real.rpow_pos_of_pos hU2_pos _)) (Real.exp_pos _)) hψ_int_pos
    have hSk_ge : ∀ k : ℕ, δ₀ ≤ ∫ x in S k, φ x ∂Λ := by
      intro k
      have hpre : (Matrix.GeneralLinearGroup.symmetricCongruence (Ck k)) ⁻¹' S k = W :=
        Set.preimage_image_eq _ (Matrix.GeneralLinearGroup.symmetricCongruence (Ck k)).injective
      have hsub_cone : S k ∩ posDefCone r = S k := Set.inter_eq_left.mpr (hS_sub k)
      have hW_sub_cone : W ∩ posDefCone r = W := Set.inter_eq_left.mpr hW_cone
      have hchg : ∫ x in S k, φ x ∂Λ =
          |(Ck k : Matrix (Fin r) (Fin r) ℝ).det| ^ (r + 1) *
            ∫ w in W, φ (Matrix.GeneralLinearGroup.symmetricCongruence (Ck k) w) ∂Λ := by
        have h1 := Matrix.GeneralLinearGroup.integral_posDef_symmetricCongruence (Ck k)
          (fun x : SymMat r ↦ (S k).indicator φ x)
        have hcone_meas' : MeasurableSet {A : SymMat r | (A : Matrix (Fin r) (Fin r) ℝ).PosDef} :=
          hcone_meas
        have hL_ind :
            ∫ A in {A : SymMat r | (A : Matrix (Fin r) (Fin r) ℝ).PosDef},
              (S k).indicator φ A ∂Λ =
            ∫ x in S k, φ x ∂Λ := by
          rw [← integral_indicator hcone_meas', ← integral_indicator (hS_meas k)]
          congr 1
          funext x
          by_cases hx : x ∈ S k
          · have hxc : x ∈ {A : SymMat r | (A : Matrix (Fin r) (Fin r) ℝ).PosDef} := hS_sub k hx
            simp [hx, hxc]
          · simp [hx]
        have hR_ind :
            ∫ A in {A : SymMat r | (A : Matrix (Fin r) (Fin r) ℝ).PosDef},
              (S k).indicator φ (Matrix.GeneralLinearGroup.symmetricCongruence (Ck k) A) ∂Λ =
            ∫ w in W, φ (Matrix.GeneralLinearGroup.symmetricCongruence (Ck k) w) ∂Λ := by
          rw [← integral_indicator hcone_meas', ← integral_indicator hW_meas]
          congr 1
          funext w
          by_cases hw : w ∈ W
          · have hwc : w ∈ {A : SymMat r | (A : Matrix (Fin r) (Fin r) ℝ).PosDef} := hW_cone hw
            have hwS : Matrix.GeneralLinearGroup.symmetricCongruence (Ck k) w ∈ S k := ⟨w, hw, rfl⟩
            simp [hw, hwc, hwS]
          · have hwS : Matrix.GeneralLinearGroup.symmetricCongruence (Ck k) w ∉ S k := by
              rintro ⟨w', hw', heq⟩
              exact hw ((Matrix.GeneralLinearGroup.symmetricCongruence (Ck k)).injective heq ▸ hw')
            simp [hw, hwS]
        change ∫ A in {A : SymMat r | (A : Matrix (Fin r) (Fin r) ℝ).PosDef},
            (S k).indicator φ (Matrix.GeneralLinearGroup.symmetricCongruence (Ck k) A) ∂Λ =
          (|(Ck k : Matrix (Fin r) (Fin r) ℝ).det| ^ (r + 1))⁻¹ •
            ∫ A in {A : SymMat r | (A : Matrix (Fin r) (Fin r) ℝ).PosDef},
              (S k).indicator φ A ∂Λ at h1
        rw [hL_ind, hR_ind] at h1
        rw [h1, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀
          (pow_ne_zero _ (abs_ne_zero.mpr (Matrix.GeneralLinearGroup.det_ne_zero (Ck k)))),
          one_mul]
      rw [hchg, hCk_det, mul_pow]
      have hpt : ∀ w ∈ W,
          C * (U.det ^ 2) ^ p * Real.exp (-B₁ - B₂) * ψ w ≤
            ((2 : ℝ) ^ k) ^ (r + 1) *
              φ (Matrix.GeneralLinearGroup.symmetricCongruence (Ck k) w) := by
        intro w hw
        dsimp only [φ, ψ]
        rw [Matrix.GeneralLinearGroup.det_symmetricCongruence_apply, hCk_coe,
          Matrix.det_mul, hD_det, mul_pow,
          Real.mul_rpow (mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _))
            (hW_cone hw).det_pos.le,
          Real.mul_rpow (sq_nonneg _) (pow_nonneg (by norm_num) _)]
        have hpow_fac : ((2 : ℝ) ^ k) ^ (r + 1) * (((2 : ℝ) ^ k) ^ 2) ^ p =
            (2 : ℝ) ^ (2 * (k : ℝ) * lam) := by
          have h2pos : (0 : ℝ) < 2 := by norm_num
          rw [← Real.rpow_natCast ((2 : ℝ) ^ k) (r + 1),
            ← Real.rpow_natCast ((2 : ℝ) ^ k) 2,
            ← Real.rpow_natCast (2 : ℝ) k,
            ← Real.rpow_mul h2pos.le, ← Real.rpow_mul h2pos.le, ← Real.rpow_mul h2pos.le,
            ← Real.rpow_add h2pos]
          congr 1
          dsimp only [p]
          push_cast
          ring
        have hpow_ge_one : 1 ≤ (2 : ℝ) ^ (2 * (k : ℝ) * lam) :=
          Real.one_le_rpow (by norm_num) (by positivity)
        have hexp_ge : Real.exp (-B₁ - B₂) ≤
            Real.exp (-((M : Matrix (Fin r) (Fin r) ℝ) *
              ((Matrix.GeneralLinearGroup.symmetricCongruence (Ck k) w : SymMat r) :
                Matrix (Fin r) (Fin r) ℝ)).trace -
              ((N : Matrix (Fin r) (Fin r) ℝ) *
              ((Matrix.GeneralLinearGroup.symmetricCongruence (Ck k) w : SymMat r) :
                Matrix (Fin r) (Fin r) ℝ)⁻¹).trace) :=
          Real.exp_le_exp.mpr (by linarith [htrM_bound k w hw, htrN_bound k w hw])
        have hdet_nonneg : 0 ≤ (U.det ^ 2) ^ p * (w : Matrix (Fin r) (Fin r) ℝ).det ^ p :=
          mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (Real.rpow_nonneg (hW_cone hw).det_pos.le _)
        calc C * (U.det ^ 2) ^ p * Real.exp (-B₁ - B₂) *
              (w : Matrix (Fin r) (Fin r) ℝ).det ^ p
            = C * 1 * ((U.det ^ 2) ^ p * (w : Matrix (Fin r) (Fin r) ℝ).det ^ p) *
                Real.exp (-B₁ - B₂) := by ring
          _ ≤ C * (2 : ℝ) ^ (2 * (k : ℝ) * lam) *
                ((U.det ^ 2) ^ p * (w : Matrix (Fin r) (Fin r) ℝ).det ^ p) *
                Real.exp (-((M : Matrix (Fin r) (Fin r) ℝ) *
                  ((Matrix.GeneralLinearGroup.symmetricCongruence (Ck k) w : SymMat r) :
                    Matrix (Fin r) (Fin r) ℝ)).trace -
                  ((N : Matrix (Fin r) (Fin r) ℝ) *
                  ((Matrix.GeneralLinearGroup.symmetricCongruence (Ck k) w : SymMat r) :
                    Matrix (Fin r) (Fin r) ℝ)⁻¹).trace) := by
              refine mul_le_mul ?_ hexp_ge (Real.exp_nonneg _) (by positivity)
              refine mul_le_mul_of_nonneg_right ?_ hdet_nonneg
              exact mul_le_mul_of_nonneg_left hpow_ge_one (by positivity)
          _ = ((2 : ℝ) ^ k) ^ (r + 1) *
                (C * ((U.det ^ 2) ^ p * (((2 : ℝ) ^ k) ^ 2) ^ p *
                  (w : Matrix (Fin r) (Fin r) ℝ).det ^ p) *
                  Real.exp (-((M : Matrix (Fin r) (Fin r) ℝ) *
                    ((Matrix.GeneralLinearGroup.symmetricCongruence (Ck k) w : SymMat r) :
                      Matrix (Fin r) (Fin r) ℝ)).trace -
                    ((N : Matrix (Fin r) (Fin r) ℝ) *
                    ((Matrix.GeneralLinearGroup.symmetricCongruence (Ck k) w : SymMat r) :
                      Matrix (Fin r) (Fin r) ℝ)⁻¹).trace)) := by
              rw [← hpow_fac]
              ring
      have hint_W_comp : IntegrableOn
          (fun w ↦ φ (Matrix.GeneralLinearGroup.symmetricCongruence (Ck k) w)) W Λ := by
        have hφ_cont : ContinuousOn φ (posDefCone r) := by
          have hcoe : Continuous (fun x : SymMat r ↦ (x : Matrix (Fin r) (Fin r) ℝ)) :=
            continuous_subtype_val
          have hdet_rpow : ContinuousOn
              (fun x : SymMat r ↦ (x : Matrix (Fin r) (Fin r) ℝ).det ^ p) (posDefCone r) :=
            hcoe.matrix_det.continuousOn.rpow_const fun x hx ↦ Or.inl hx.det_pos.ne'
          have hinv_cont' : ContinuousOn
              (fun x : SymMat r ↦ (x : Matrix (Fin r) (Fin r) ℝ)⁻¹) (posDefCone r) := by
            have hinv_eq :
                (fun x : SymMat r ↦ (x : Matrix (Fin r) (Fin r) ℝ)⁻¹) =
                fun x : SymMat r ↦ (TauCeti.symmetricInv x : Matrix (Fin r) (Fin r) ℝ) := by
              funext x; exact (TauCeti.coe_symmetricInv x).symm
            rw [hinv_eq]
            exact hcoe.comp_continuousOn (contDiffOn_symmetricInv r).continuousOn
          have htrM : Continuous (fun x : SymMat r ↦
              ((M : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)).trace) :=
            (continuous_const.mul hcoe).matrix_trace
          have htrN : ContinuousOn (fun x : SymMat r ↦
              ((N : Matrix (Fin r) (Fin r) ℝ) * (x : Matrix (Fin r) (Fin r) ℝ)⁻¹).trace)
              (posDefCone r) :=
            ((continuous_const.mul continuous_id).matrix_trace).comp_continuousOn hinv_cont'
          exact (continuousOn_const.mul hdet_rpow).mul
            (Real.continuous_exp.comp_continuousOn (htrM.continuousOn.neg.sub htrN))
        have hcont_comp : ContinuousOn
            (fun w ↦ φ (Matrix.GeneralLinearGroup.symmetricCongruence (Ck k) w)) W :=
          hφ_cont.comp
            (Matrix.GeneralLinearGroup.symmetricCongruence (Ck k)).continuous.continuousOn
            fun w hw ↦ (Matrix.GeneralLinearGroup.posDef_symmetricCongruence_iff (Ck k) w).mpr
              (hW_cone hw)
        exact hcont_comp.integrableOn_compact hW_compact
      have hψ_mul : IntegrableOn
          (fun w ↦ C * (U.det ^ 2) ^ p * Real.exp (-B₁ - B₂) * ψ w) W Λ :=
        hψ_int.const_mul _
      have hmono := setIntegral_mono_on hψ_mul (hint_W_comp.const_mul _) hW_meas hpt
      rw [integral_const_mul, integral_const_mul] at hmono
      have hmono' := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ |U.det| ^ (r + 1))
      calc δ₀ = |U.det| ^ (r + 1) *
              (C * (U.det ^ 2) ^ p * Real.exp (-B₁ - B₂) * ∫ w in W, ψ w ∂Λ) := by
              dsimp only [δ₀]; ring
        _ ≤ |U.det| ^ (r + 1) * (((2 : ℝ) ^ k) ^ (r + 1) *
              ∫ w in W, φ (Matrix.GeneralLinearGroup.symmetricCongruence (Ck k) w) ∂Λ) := hmono'
        _ = |U.det| ^ (r + 1) * ((2 : ℝ) ^ k) ^ (r + 1) *
              ∫ w in W, φ (Matrix.GeneralLinearGroup.symmetricCongruence (Ck k) w) ∂Λ :=
            (mul_assoc _ _ _).symm
    have hsum : Summable (fun k : ℕ ↦ ∫ x in S k, φ x ∂Λ) :=
      (hasSum_integral_iUnion hS_meas hS_disj
        (hint.mono_set (Set.iUnion_subset hS_sub))).summable
    have htend : Tendsto (fun k : ℕ ↦ ∫ x in S k, φ x ∂Λ) atTop (𝓝 0) :=
      hsum.tendsto_atTop_zero
    have hev : ∀ᶠ k : ℕ in atTop, ∫ x in S k, φ x ∂Λ < δ₀ :=
      htend.eventually (gt_mem_nhds hδ₀_pos)
    obtain ⟨k, hk⟩ := hev.exists
    linarith [hSk_ge k]

/-- **MGIG distribution identification**: if the law of `Z` on `SymMat r` has density
`c * (det x) ^ (κ - (r + 1) / 2) * exp (-tr(A * x) - tr(B * x⁻¹))` on `posDefCone r` with respect
to `TauCeti.symmetricLebesgue r`, where `0 < c`, `A.PosDef`, and `B.PosDef`, then
`P.map Z = ProbabilityTheory.mgigMeasure κ A B`. -/
theorem eq_mgigMeasure_of_density_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ} {κ c : ℝ} {A B : Matrix (Fin r) (Fin r) ℝ} {Z : Ω → SymMat r}
    (hc : 0 < c) (hA : A.PosDef) (hB : B.PosDef)
    (hZ_law : P.map Z =
      ((TauCeti.symmetricLebesgue r).restrict (posDefCone r)).withDensity
        (fun x : SymMat r ↦ ENNReal.ofReal
          (c * (x : Matrix (Fin r) (Fin r) ℝ).det ^ (κ - ((r : ℝ) + 1) / 2) *
            Real.exp (-(A * (x : Matrix (Fin r) (Fin r) ℝ)).trace -
              (B * (x : Matrix (Fin r) (Fin r) ℝ)⁻¹).trace)))) :
    P.map Z = ProbabilityTheory.mgigMeasure κ A B := by
  set Λ : Measure (SymMat r) := TauCeti.symmetricLebesgue r
  set S : Set (SymMat r) := posDefCone r
  have hS : MeasurableSet S := TauCeti.measurableSet_posDefMatrix r
  have hZ_ker : P.map Z = (Λ.restrict S).withDensity
      (fun x : SymMat r ↦ ENNReal.ofReal
        (c * ProbabilityTheory.mgigKernel κ A B (x : Matrix (Fin r) (Fin r) ℝ))) := by
    rw [hZ_law]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [ProbabilityTheory.mgigKernel_of_posDef κ A B hx, mul_assoc]
  have hmass_rhs :
      ((Λ.restrict S).withDensity
        (fun x : SymMat r ↦ ENNReal.ofReal
          (c * ProbabilityTheory.mgigKernel κ A B (x : Matrix (Fin r) (Fin r) ℝ)))) Set.univ =
      ENNReal.ofReal (c * ProbabilityTheory.mgigNormConst κ A B) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change ∫⁻ x in {X : SymMat r | (X : Matrix (Fin r) (Fin r) ℝ).PosDef},
        ENNReal.ofReal (c * ProbabilityTheory.mgigKernel κ A B x) ∂(TauCeti.symmetricLebesgue r) =
      ENNReal.ofReal (c * ProbabilityTheory.mgigNormConst κ A B)
    rw [← ofReal_integral_eq_lintegral_ofReal
        ((ProbabilityTheory.integrableOn_mgigKernel_posDef κ hA hB).const_mul c)
        (ae_of_all _ fun x ↦ mul_nonneg hc.le (ProbabilityTheory.mgigKernel_nonneg κ A B _)),
      integral_const_mul, ProbabilityTheory.mgigNormConst_def]
  have hmass_lhs : (P.map Z) Set.univ = 1 := by
    by_cases hZm : AEMeasurable Z P
    · rw [Measure.map_apply_of_aemeasurable hZm MeasurableSet.univ, Set.preimage_univ, measure_univ]
    · have hne : P ≠ 0 := IsProbabilityMeasure.ne_zero P
      rw [Measure.map_of_not_aemeasurable_of_ne_zero hZm hne,
        Measure.dirac_apply_of_mem (Set.mem_univ _)]
  have heq_univ := congrArg (· Set.univ) hZ_ker
  rw [hmass_lhs, hmass_rhs, ← ENNReal.ofReal_one,
    ENNReal.ofReal_eq_ofReal_iff zero_le_one
      (mul_nonneg hc.le (ProbabilityTheory.mgigNormConst_pos κ hA hB).le)] at heq_univ
  have hc_eq : c = (ProbabilityTheory.mgigNormConst κ A B)⁻¹ :=
    eq_inv_of_mul_eq_one_left heq_univ.symm
  rw [hZ_ker, ProbabilityTheory.mgigMeasure_eq_withDensity_restrict_posDef κ hA hB]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem hS] with x _
  rw [hc_eq, ProbabilityTheory.mgigPDF_eq_ofReal,
    ProbabilityTheory.mgigPDFReal_eq_div_of_valid κ hA hB x, div_eq_inv_mul]

end MGIGIntegrability

end Papers.arxiv_2602_12713
