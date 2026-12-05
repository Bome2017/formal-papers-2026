module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Bernoulli cylinder frame
   operators: filtration, Haar structure, and self-similarity", arXiv:2604.04257,
   https://arxiv.org/abs/2604.04257. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear
public import PaperLib.Analysis.OperatorSpace.CompletelyPositive
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2604_04257.LimitOperator
public import TauCeti.Analysis.InnerProductSpace.UltraweakTopology

import Mathlib.Analysis.Normed.Ring.Units

/-!
# Self-Similar Fixed-Point Identity and Potential Expansion (`arxiv-2604.04257`)

Formalization of Section 6 of `arXiv:2604.04257` under standard Lean axioms for Bernoulli Cantor
parameters `0 < p < 1`: the first-level branch isometries `U_0, U_2` on `CantorL2 p` and their
adjoints, orthogonal range decomposition, cylinder indicator transport, and Cuntz relations; the
self-similar affine contraction `Ψ(T) = P_φ + p U_0 T U_0^* + (1 - p) U_2 T U_2^*`, finite frame
recursion `K_{m + 1} = Ψ(K_m)`, and unique fixed-point characterization of `K_∞`; the unitary
branch equivalence `W : L²(μ_p) ⊕ L²(μ_p) ≃ₗᵢ L²(μ_p)` and the `2 × 2` block operator form of
`W^* K_∞ W`; and the normal completely positive linear part
`Φ(T) = p U_0 T U_0^* + (1 - p) U_2 T U_2^*` with exact norm `‖Φ‖ = max p (1 - p) < 1`,
operator-norm potential series `K_∞ = ∑_{n=0}^∞ Φ^n(P_φ)`, and Neumann resolvent formula
`K_∞ = (I - Φ)⁻¹(P_φ)`.

## Main declarations

* `Papers.arxiv_2604_04257.cantorBranchIsometryLeft`,
  `Papers.arxiv_2604_04257.cantorBranchIsometryRight`,
  `Papers.arxiv_2604_04257.cantorBranchOpLeft`,
  `Papers.arxiv_2604_04257.cantorBranchOpRight`: first-level branch isometries `U_0, U_2` on
  `CantorL2 p`, adjoint formulas, multiplication projections, orthogonal direct-sum splitting, and
  cylinder indicator transport.
* `Papers.arxiv_2604_04257.cantorBranchOp`,
  `Papers.arxiv_2604_04257.cantorBranchOp_adjoint_comp_cantorBranchOp`,
  `Papers.arxiv_2604_04257.sum_cantorBranchOp_comp_adjoint`: two-branch Cuntz family.
* `Papers.arxiv_2604_04257.cantorLinearSelfSimilarOp`,
  `Papers.arxiv_2604_04257.cantorLinearSelfSimilarCLM`,
  `Papers.arxiv_2604_04257.cantorSelfSimilarMap`,
  `Papers.arxiv_2604_04257.cantorFrameOp_succ_eq_cantorSelfSimilarMap`,
  `Papers.arxiv_2604_04257.cantorLimitOp_eq_cantorSelfSimilarMap`,
  `Papers.arxiv_2604_04257.norm_cantorSelfSimilarMap_sub`,
  `Papers.arxiv_2604_04257.contractingWith_cantorSelfSimilarMap`,
  `Papers.arxiv_2604_04257.cantorSelfSimilarMap_fixedPoint_iff`: affine contraction `Ψ` and
  unique fixed-point characterization of `K_∞`.
* `Papers.arxiv_2604_04257.cantorBranchUnitary`,
  `Papers.arxiv_2604_04257.cantorRootSplitVec`,
  `Papers.arxiv_2604_04257.cantorRootSplitProj`,
  `Papers.arxiv_2604_04257.cantorBranchUnitary_conj_cantorLimitOp`,
  `Papers.arxiv_2604_04257.cantorBranchUnitary_conj_cantorLimitOp_eq_diag_add_proj`:
  unitary `W`, root-split unit vector `b = (√p φ, √(1 - p) φ)`, rank-one projection `P_b`, and
  `2 × 2` block operator decomposition of `W^* K_∞ W`.
* `Papers.arxiv_2604_04257.cantorLinearSelfSimilarCP`,
  `Papers.arxiv_2604_04257.continuous_ultraweak_cantorLinearSelfSimilarCLM`,
  `Papers.arxiv_2604_04257.norm_cantorLinearSelfSimilarCLM`,
  `Papers.arxiv_2604_04257.hasSum_pow_cantorLinearSelfSimilarCLM_rootProj`,
  `Papers.arxiv_2604_04257.inverse_one_sub_cantorLinearSelfSimilarCLM_rootProj`: normal
  completely positive map `Φ`, operator norm `max p (1 - p)`, norm-convergent potential expansion,
  and Neumann inverse identity.

## Source correspondence

* Source: `cantor.tex` (`arXiv:2604.04257`), Section 6:
  `lem:6-1` (`eq:6-1`--`eq:6-4`), `rem:6-2`, `thm:6-3`, `cor:6-4` (`eq:6-5-1`), and
  `cor:6-6` (`eq:6-6`--`eq:6-8`).

## Formalization Notes

None.
-/

public section

open MeasureTheory InnerProductSpace Filter
open scoped ENNReal NNReal InnerProductSpace CStarAlgebra ComplexOrder Topology lp

namespace Papers.arxiv_2604_04257

section BranchIsometries

private noncomputable def branchParam (p : ℝ) (b : Bool) : ℝ := if b then 1 - p else p

private lemma branchParam_false (p : ℝ) : branchParam p false = p := by rfl
private lemma branchParam_true (p : ℝ) : branchParam p true = 1 - p := by rfl

private lemma branchParam_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) :
    0 < branchParam p b := by cases b <;> simp [branchParam, hp0, sub_pos.mpr hp1]

private noncomputable def cantorBranchRaw (p : ℝ) (b : Bool) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((Real.sqrt (branchParam p b))⁻¹ : ℂ) *
    (cantorCylinder [b]).indicator (fun _ ↦ (1 : ℂ)) x * f (cantorInv b x)

private lemma lintegral_restrict_cantorCylinder_branch {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (b : Bool) (F : ℝ → ℝ≥0∞) :
    ∫⁻ x in cantorCylinder [b], F x ∂(bernoulliCantorMeasure p) =
      ENNReal.ofReal (branchParam p b) *
        ∫⁻ y, F (cantorContraction b y) ∂(bernoulliCantorMeasure p) := by
  cases b
  · exact lintegral_restrict_cantorCylinder_false hp0 hp1 F
  · exact lintegral_restrict_cantorCylinder_true hp0 hp1 F

private lemma setIntegral_cantorCylinder_branch {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (b : Bool) (F : ℝ → ℂ) :
    ∫ x in cantorCylinder [b], F x ∂(bernoulliCantorMeasure p) =
      (branchParam p b) • ∫ y, F (cantorContraction b y) ∂(bernoulliCantorMeasure p) := by
  cases b
  · exact setIntegral_cantorCylinder_false hp0 hp1 F
  · exact setIntegral_cantorCylinder_true hp0 hp1 F

private lemma cantorBranchRaw_congr_ae {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool)
    {f₁ f₂ : ℝ → ℂ} (h : f₁ =ᵐ[bernoulliCantorMeasure p] f₂) :
    cantorBranchRaw p b f₁ =ᵐ[bernoulliCantorMeasure p] cantorBranchRaw p b f₂ := by
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {x : ℝ | ¬ cantorBranchRaw p b f₁ x = cantorBranchRaw p b f₂ x} ⊆
      (cantorInv b ⁻¹' N) ∩ cantorCylinder [b] := fun x hx ↦ by
    by_cases hxb : x ∈ cantorCylinder [b]
    · exact ⟨hN_sub fun hfeq ↦ hx (by dsimp only [cantorBranchRaw]; rw [hfeq]), hxb⟩
    · refine False.elim (hx ?_)
      dsimp only [cantorBranchRaw]
      rw [Set.indicator_of_notMem hxb, mul_zero, zero_mul, zero_mul]
  refine measure_mono_null hsub ?_
  have hpre_meas : MeasurableSet (cantorInv b ⁻¹' N) := hN_meas.preimage (measurable_cantorInv b)
  rw [← Measure.restrict_apply hpre_meas]
  have hres : (bernoulliCantorMeasure p).restrict (cantorCylinder [b]) =
      ENNReal.ofReal (branchParam p b) •
        (bernoulliCantorMeasure p).map (cantorContraction b) := by
    cases b
    · exact bernoulliCantorMeasure_restrict_false hp0 hp1
    · exact bernoulliCantorMeasure_restrict_true hp0 hp1
  rw [hres, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_cantorContraction b) hpre_meas]
  have hpre_eq : cantorContraction b ⁻¹' (cantorInv b ⁻¹' N) = N := by
    ext y; simp [cantorInv_cantorContraction]
  rw [hpre_eq, hN_null, mul_zero]

private lemma aestronglyMeasurable_cantorBranchRaw {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (b : Bool) (f : CantorL2 p) :
    AEStronglyMeasurable (cantorBranchRaw p b f) (bernoulliCantorMeasure p) := by
  have hf := MeasureTheory.Lp.aestronglyMeasurable f
  have hsm : StronglyMeasurable (cantorBranchRaw p b (hf.mk f)) :=
    (stronglyMeasurable_const.mul
      (stronglyMeasurable_const.indicator (measurableSet_cantorCylinder [b]))).mul
      (hf.stronglyMeasurable_mk.comp_measurable (measurable_cantorInv b))
  exact hsm.aestronglyMeasurable.congr (cantorBranchRaw_congr_ae hp0 hp1 b hf.ae_eq_mk).symm

private lemma eLpNorm_cantorBranchRaw {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool)
    (f : CantorL2 p) :
    eLpNorm (cantorBranchRaw p b f) 2 (bernoulliCantorMeasure p) =
      eLpNorm (f : ℝ → ℂ) 2 (bernoulliCantorMeasure p) := by
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h20 h2top
      (aestronglyMeasurable_cantorBranchRaw hp0.le hp1.le b f),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal h20 h2top (MeasureTheory.Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat]; congr 1
  let θ : ℝ := branchParam p b
  have hθ : 0 < θ := branchParam_pos hp0 hp1 b
  let F : ℝ → ℝ≥0∞ := fun x ↦ ‖((Real.sqrt θ)⁻¹ : ℂ) * f (cantorInv b x)‖ₑ ^ (2 : ℝ)
  have hpt : (fun x ↦ ‖cantorBranchRaw p b f x‖ₑ ^ (2 : ℝ)) =
      (cantorCylinder [b]).indicator F := by
    ext x; dsimp only [cantorBranchRaw, F, θ]
    by_cases hxb : x ∈ cantorCylinder [b]
    · rw [Set.indicator_of_mem hxb, Set.indicator_of_mem hxb, mul_one]
    · rw [Set.indicator_of_notMem hxb, Set.indicator_of_notMem hxb, mul_zero, zero_mul,
        eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
  rw [hpt, lintegral_indicator (measurableSet_cantorCylinder [b]),
    lintegral_restrict_cantorCylinder_branch hp0.le hp1.le b F]
  have hF_comp : (fun y ↦ F (cantorContraction b y)) =
      fun y ↦ ENNReal.ofReal θ⁻¹ * ‖(f : ℝ → ℂ) y‖ₑ ^ (2 : ℝ) := by
    ext y; simp only [F, cantorInv_cantorContraction, eNorm_mul]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]; congr 1
    have hnorm : ‖((Real.sqrt θ)⁻¹ : ℂ)‖ₑ = ENNReal.ofReal (Real.sqrt θ)⁻¹ := by
      rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [hnorm, show (ENNReal.ofReal (Real.sqrt θ)⁻¹) ^ (2 : ℝ) =
        (ENNReal.ofReal (Real.sqrt θ)⁻¹) ^ (2 : ℕ) by norm_cast,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hθ.le]
  rw [hF_comp, lintegral_const_mul'' _
    (((MeasureTheory.Lp.aestronglyMeasurable f).eNorm).pow_const _), ← mul_assoc,
    ← ENNReal.ofReal_mul hθ.le, mul_inv_cancel₀ hθ.ne', ENNReal.ofReal_one, one_mul]

private lemma memLp_cantorBranchRaw {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool)
    (f : CantorL2 p) : MemLp (cantorBranchRaw p b f) 2 (bernoulliCantorMeasure p) :=
  memLp_iff.mpr
    ((eLpNorm_cantorBranchRaw hp0 hp1 b f).trans_lt (MeasureTheory.Lp.eLpNorm_lt_top f))

private noncomputable def cantorBranchIsometryAux {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (b : Bool) : CantorL2 p →ₗᵢ[ℂ] CantorL2 p where
  toFun f := (memLp_cantorBranchRaw hp0 hp1 b f).toLp (cantorBranchRaw p b f)
  map_add' f₁ f₂ := MeasureTheory.Lp.ext <| by
    filter_upwards [MeasureTheory.MemLp.coeFn_toLp (memLp_cantorBranchRaw hp0 hp1 b (f₁ + f₂)),
      MeasureTheory.Lp.coeFn_add
        ((memLp_cantorBranchRaw hp0 hp1 b f₁).toLp (cantorBranchRaw p b f₁))
        ((memLp_cantorBranchRaw hp0 hp1 b f₂).toLp (cantorBranchRaw p b f₂)),
      MeasureTheory.MemLp.coeFn_toLp (memLp_cantorBranchRaw hp0 hp1 b f₁),
      MeasureTheory.MemLp.coeFn_toLp (memLp_cantorBranchRaw hp0 hp1 b f₂),
      cantorBranchRaw_congr_ae hp0.le hp1.le b (MeasureTheory.Lp.coeFn_add f₁ f₂)]
      with x h0 hsum h1 h2 hadd
    rw [h0, hadd, hsum, Pi.add_apply, h1, h2]; simp [cantorBranchRaw, mul_add]
  map_smul' c f := MeasureTheory.Lp.ext <| by
    filter_upwards [MeasureTheory.MemLp.coeFn_toLp (memLp_cantorBranchRaw hp0 hp1 b (c • f)),
      MeasureTheory.Lp.coeFn_smul c
        ((memLp_cantorBranchRaw hp0 hp1 b f).toLp (cantorBranchRaw p b f)),
      MeasureTheory.MemLp.coeFn_toLp (memLp_cantorBranchRaw hp0 hp1 b f),
      cantorBranchRaw_congr_ae hp0.le hp1.le b (MeasureTheory.Lp.coeFn_smul c f)]
      with x h0 hsm h1 hc
    rw [RingHom.id_apply, h0, hc, hsm, Pi.smul_apply, smul_eq_mul, h1]
    simp only [cantorBranchRaw, Pi.smul_apply, smul_eq_mul]; ring
  norm_map' f := by
    change ‖(memLp_cantorBranchRaw hp0 hp1 b f).toLp (cantorBranchRaw p b f)‖ = ‖f‖
    rw [MeasureTheory.Lp.norm_def, MeasureTheory.Lp.norm_def]; congr 1
    exact (eLpNorm_congr_ae
      (MeasureTheory.MemLp.coeFn_toLp (memLp_cantorBranchRaw hp0 hp1 b f))).trans
      (eLpNorm_cantorBranchRaw hp0 hp1 b f)

/-- Linear isometry `U_0 : L²(μ_p) →ₗᵢ[ℂ] L²(μ_p)` associated with the left Cantor branch `C_0`
for `0 < p < 1`. -/
noncomputable def cantorBranchIsometryLeft {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    CantorL2 p →ₗᵢ[ℂ] CantorL2 p := cantorBranchIsometryAux hp0 hp1 false

/-- Linear isometry `U_2 : L²(μ_p) →ₗᵢ[ℂ] L²(μ_p)` associated with the right Cantor branch `C_2`
for `0 < p < 1`. -/
noncomputable def cantorBranchIsometryRight {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    CantorL2 p →ₗᵢ[ℂ] CantorL2 p := cantorBranchIsometryAux hp0 hp1 true

/-- Left-branch bounded operator `U_0 : L²(μ_p) →L[ℂ] L²(μ_p)`, equal to
`cantorBranchIsometryLeft` on `0 < p < 1` and `0` outside `(0, 1)`. -/
noncomputable def cantorBranchOpLeft (p : ℝ) : CantorL2 p →L[ℂ] CantorL2 p :=
  if h : 0 < p ∧ p < 1 then (cantorBranchIsometryLeft h.1 h.2).toContinuousLinearMap else 0

/-- Right-branch bounded operator `U_2 : L²(μ_p) →L[ℂ] L²(μ_p)`, equal to
`cantorBranchIsometryRight` on `0 < p < 1` and `0` outside `(0, 1)`. -/
noncomputable def cantorBranchOpRight (p : ℝ) : CantorL2 p →L[ℂ] CantorL2 p :=
  if h : 0 < p ∧ p < 1 then (cantorBranchIsometryRight h.1 h.2).toContinuousLinearMap else 0

lemma cantorBranchOpLeft_def (p : ℝ) : cantorBranchOpLeft p =
    if h : 0 < p ∧ p < 1 then (cantorBranchIsometryLeft h.1 h.2).toContinuousLinearMap
    else 0 := by rfl

lemma cantorBranchOpRight_def (p : ℝ) : cantorBranchOpRight p =
    if h : 0 < p ∧ p < 1 then (cantorBranchIsometryRight h.1 h.2).toContinuousLinearMap
    else 0 := by rfl

@[simp] theorem cantorBranchIsometryLeft_toContinuousLinearMap {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) : (cantorBranchIsometryLeft hp0 hp1).toContinuousLinearMap =
      cantorBranchOpLeft p := by
  rw [cantorBranchOpLeft_def, dite_eq_left_of_eq_true (eq_true ⟨hp0, hp1⟩)]

@[simp] theorem cantorBranchIsometryRight_toContinuousLinearMap {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) : (cantorBranchIsometryRight hp0 hp1).toContinuousLinearMap =
      cantorBranchOpRight p := by
  rw [cantorBranchOpRight_def, dite_eq_left_of_eq_true (eq_true ⟨hp0, hp1⟩)]

@[simp] theorem cantorBranchIsometryLeft_apply {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : CantorL2 p) : cantorBranchIsometryLeft hp0 hp1 f = cantorBranchOpLeft p f := by
  rw [← cantorBranchIsometryLeft_toContinuousLinearMap hp0 hp1]; rfl

@[simp] theorem cantorBranchIsometryRight_apply {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : CantorL2 p) : cantorBranchIsometryRight hp0 hp1 f = cantorBranchOpRight p f := by
  rw [← cantorBranchIsometryRight_toContinuousLinearMap hp0 hp1]; rfl

/-- Almost-everywhere evaluation formula `(U_0 f)(x) = p^{-1/2} 1_{C_0}(x) f(S_0⁻¹(x))` for
`0 < p < 1`. -/
theorem cantorBranchOpLeft_apply_ae {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : CantorL2 p) :
    (cantorBranchOpLeft p f : ℝ → ℂ) =ᵐ[bernoulliCantorMeasure p]
      fun x ↦ ((Real.sqrt p)⁻¹ : ℂ) * (cantorCylinder [false]).indicator (fun _ ↦ (1 : ℂ)) x *
        (f : ℝ → ℂ) (cantorInv false x) :=
  cantorBranchIsometryLeft_apply hp0 hp1 f ▸
    MeasureTheory.MemLp.coeFn_toLp (memLp_cantorBranchRaw hp0 hp1 false f)

/-- Almost-everywhere evaluation formula `(U_2 f)(x) = (1 - p)^{-1/2} 1_{C_2}(x) f(S_2⁻¹(x))`
for `0 < p < 1`. -/
theorem cantorBranchOpRight_apply_ae {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : CantorL2 p) :
    (cantorBranchOpRight p f : ℝ → ℂ) =ᵐ[bernoulliCantorMeasure p]
      fun x ↦ ((Real.sqrt (1 - p))⁻¹ : ℂ) *
        (cantorCylinder [true]).indicator (fun _ ↦ (1 : ℂ)) x *
        (f : ℝ → ℂ) (cantorInv true x) :=
  cantorBranchIsometryRight_apply hp0 hp1 f ▸
    MeasureTheory.MemLp.coeFn_toLp (memLp_cantorBranchRaw hp0 hp1 true f)

/-- `cantorBranchOpLeft p` preserves norms on `CantorL2 p` for `0 < p < 1`. -/
theorem norm_cantorBranchOpLeft_apply {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : CantorL2 p) :
    ‖cantorBranchOpLeft p f‖ = ‖f‖ := by
  rw [← cantorBranchIsometryLeft_apply hp0 hp1 f, (cantorBranchIsometryLeft hp0 hp1).norm_map]

/-- `cantorBranchOpRight p` preserves norms on `CantorL2 p` for `0 < p < 1`. -/
theorem norm_cantorBranchOpRight_apply {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : CantorL2 p) :
    ‖cantorBranchOpRight p f‖ = ‖f‖ := by
  rw [← cantorBranchIsometryRight_apply hp0 hp1 f, (cantorBranchIsometryRight hp0 hp1).norm_map]

/-- `cantorBranchOpLeft p` is an isometry for `0 < p < 1`. -/
theorem isometry_cantorBranchOpLeft {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Isometry (cantorBranchOpLeft p) :=
  cantorBranchIsometryLeft_toContinuousLinearMap hp0 hp1 ▸
    (cantorBranchIsometryLeft hp0 hp1).isometry

/-- `cantorBranchOpRight p` is an isometry for `0 < p < 1`. -/
theorem isometry_cantorBranchOpRight {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Isometry (cantorBranchOpRight p) :=
  cantorBranchIsometryRight_toContinuousLinearMap hp0 hp1 ▸
    (cantorBranchIsometryRight hp0 hp1).isometry

/-- Operator norm `‖U_0‖ = 1` for `0 < p < 1`. -/
theorem norm_cantorBranchOpLeft {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ‖cantorBranchOpLeft p‖ = 1 :=
  cantorBranchIsometryLeft_toContinuousLinearMap hp0 hp1 ▸
    (cantorBranchIsometryLeft hp0 hp1).norm_toContinuousLinearMap

/-- Operator norm `‖U_2‖ = 1` for `0 < p < 1`. -/
theorem norm_cantorBranchOpRight {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ‖cantorBranchOpRight p‖ = 1 :=
  cantorBranchIsometryRight_toContinuousLinearMap hp0 hp1 ▸
    (cantorBranchIsometryRight hp0 hp1).norm_toContinuousLinearMap

/-- Vectors in the ranges of `cantorBranchOpLeft p` and `cantorBranchOpRight p` are orthogonal
for `0 < p < 1`. -/
theorem inner_cantorBranchOpLeft_cantorBranchOpRight {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f g : CantorL2 p) : ⟪cantorBranchOpLeft p f, cantorBranchOpRight p g⟫_ℂ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hzero : (fun x ↦ ⟪(cantorBranchOpLeft p f : ℝ → ℂ) x,
      (cantorBranchOpRight p g : ℝ → ℂ) x⟫_ℂ) =ᵐ[bernoulliCantorMeasure p] fun _ ↦ (0 : ℂ) := by
    filter_upwards [cantorBranchOpLeft_apply_ae hp0 hp1 f,
      cantorBranchOpRight_apply_ae hp0 hp1 g] with x hL hR
    rw [hL, hR]
    by_cases hx0 : x ∈ cantorCylinder [false]
    · have hx1 : x ∉ cantorCylinder [true] := fun h ↦
        (disjoint_cantorCylinder_children []).le_bot ⟨hx0, h⟩
      rw [Set.indicator_of_notMem hx1, mul_zero, zero_mul, inner_zero_right]
    · rw [Set.indicator_of_notMem hx0, mul_zero, zero_mul, inner_zero_left]
  rw [integral_congr_ae hzero, integral_zero]

/-- Symmetry form of range orthogonality `⟪U_2 f, U_0 g⟫ = 0` for `0 < p < 1`. -/
theorem inner_cantorBranchOpRight_cantorBranchOpLeft {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f g : CantorL2 p) : ⟪cantorBranchOpRight p f, cantorBranchOpLeft p g⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_cantorBranchOpLeft_cantorBranchOpRight hp0 hp1 g f, map_zero]

/-- The ranges of `cantorBranchOpLeft p` and `cantorBranchOpRight p` are orthogonal submodules
of `CantorL2 p` for `0 < p < 1`. -/
theorem isOrtho_range_cantorBranchOpLeft_cantorBranchOpRight {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    Submodule.IsOrtho (cantorBranchOpLeft p).range (cantorBranchOpRight p).range := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
  exact inner_cantorBranchOpLeft_cantorBranchOpRight hp0 hp1 f g

private noncomputable def cantorBranchPullbackRaw (p : ℝ) (b : Bool) (g : ℝ → ℂ) (y : ℝ) : ℂ :=
  (Real.sqrt (branchParam p b) : ℂ) * g (cantorContraction b y)

private lemma cantorBranchPullbackRaw_congr_ae {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool)
    {g₁ g₂ : ℝ → ℂ} (h : g₁ =ᵐ[bernoulliCantorMeasure p] g₂) :
    cantorBranchPullbackRaw p b g₁ =ᵐ[bernoulliCantorMeasure p]
      cantorBranchPullbackRaw p b g₂ := by
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {y : ℝ | ¬ cantorBranchPullbackRaw p b g₁ y = cantorBranchPullbackRaw p b g₂ y} ⊆
      cantorContraction b ⁻¹' N := fun y hy ↦ hN_sub fun hgeq ↦
    hy (by simp [cantorBranchPullbackRaw, hgeq])
  refine measure_mono_null hsub ?_
  have hss := congrArg (fun m ↦ m N) (bernoulliCantorMeasure_selfSimilar hp0.le hp1.le)
  simp only [hN_null, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_cantorContraction false) hN_meas,
    Measure.map_apply (measurable_cantorContraction true) hN_meas] at hss
  have hzero := add_eq_zero.mp hss.symm
  cases b
  · exact (mul_eq_zero.mp hzero.1).resolve_left (ENNReal.ofReal_pos.mpr hp0).ne'
  · exact (mul_eq_zero.mp hzero.2).resolve_left (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp1)).ne'

private lemma memLp_cantorBranchPullbackRaw {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool)
    (g : CantorL2 p) : MemLp (cantorBranchPullbackRaw p b g) 2 (bernoulliCantorMeasure p) := by
  have hg := MeasureTheory.Lp.aestronglyMeasurable g
  have hasm : AEStronglyMeasurable (cantorBranchPullbackRaw p b g) (bernoulliCantorMeasure p) :=
    (stronglyMeasurable_const.mul
      (hg.stronglyMeasurable_mk.comp_measurable
        (measurable_cantorContraction b))).aestronglyMeasurable.congr
      (cantorBranchPullbackRaw_congr_ae hp0 hp1 b hg.ae_eq_mk).symm
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal h20 h2top hasm]
  simp only [ENNReal.toReal_ofNat]
  let θ : ℝ := branchParam p b
  have hθ : 0 < θ := branchParam_pos hp0 hp1 b
  have hpt : (fun y ↦ ‖cantorBranchPullbackRaw p b g y‖ₑ ^ (2 : ℝ)) =
      fun y ↦ ENNReal.ofReal θ * ‖(g : ℝ → ℂ) (cantorContraction b y)‖ₑ ^ (2 : ℝ) := by
    ext y; simp only [cantorBranchPullbackRaw, θ, eNorm_mul]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]; congr 1
    have hnorm : ‖(Real.sqrt θ : ℂ)‖ₑ = ENNReal.ofReal (Real.sqrt θ) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [hnorm, show (ENNReal.ofReal (Real.sqrt θ)) ^ (2 : ℝ) =
        (ENNReal.ofReal (Real.sqrt θ)) ^ (2 : ℕ) by norm_cast,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hθ.le]
  have hle : ∫⁻ y, ‖cantorBranchPullbackRaw p b g y‖ₑ ^ (2 : ℝ) ∂(bernoulliCantorMeasure p) ≤
      ∫⁻ x, ‖(g : ℝ → ℂ) x‖ₑ ^ (2 : ℝ) ∂(bernoulliCantorMeasure p) := by
    have h1 : (fun y ↦ (g : ℝ → ℂ) (cantorContraction b y)) =ᵐ[bernoulliCantorMeasure p]
        fun y ↦ hg.mk g (cantorContraction b y) := by
      filter_upwards [cantorBranchPullbackRaw_congr_ae hp0 hp1 b hg.ae_eq_mk] with y hy
      exact mul_left_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr hθ).ne') hy
    have hcomp_meas : AEMeasurable (fun y ↦ ‖(g : ℝ → ℂ) (cantorContraction b y)‖ₑ ^ (2 : ℝ))
        (bernoulliCantorMeasure p) :=
      (((hg.stronglyMeasurable_mk.comp_measurable
        (measurable_cantorContraction b)).aestronglyMeasurable.congr h1.symm).eNorm).pow_const _
    rw [hpt, lintegral_const_mul'' _ hcomp_meas,
      ← lintegral_restrict_cantorCylinder_branch hp0.le hp1.le b
        (fun x ↦ ‖(g : ℝ → ℂ) x‖ₑ ^ (2 : ℝ))]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have hg_lt : ∫⁻ x, ‖(g : ℝ → ℂ) x‖ₑ ^ (2 : ℝ) ∂(bernoulliCantorMeasure p) < ⊤ := by
    have he := MeasureTheory.Lp.eLpNorm_lt_top g
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h20 h2top hg] at he
    simp only [ENNReal.toReal_ofNat] at he
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp he
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (hle.trans_lt hg_lt).ne

private lemma cantorBranchIsometryAux_adjoint_apply_ae {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (b : Bool) (g : CantorL2 p) :
    ((cantorBranchIsometryAux hp0 hp1 b).toContinuousLinearMap.adjoint g : ℝ → ℂ)
      =ᵐ[bernoulliCantorMeasure p] cantorBranchPullbackRaw p b g := by
  let U := (cantorBranchIsometryAux hp0 hp1 b).toContinuousLinearMap
  let hLp : CantorL2 p :=
    (memLp_cantorBranchPullbackRaw hp0 hp1 b g).toLp (cantorBranchPullbackRaw p b g)
  have heq : U.adjoint g = hLp := ext_inner_left ℂ fun f ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, MeasureTheory.L2.inner_def,
      MeasureTheory.L2.inner_def]
    let θ : ℝ := branchParam p b
    have hθ : 0 < θ := branchParam_pos hp0 hp1 b
    have hlhs : (fun x ↦ ⟪(U f : ℝ → ℂ) x, (g : ℝ → ℂ) x⟫_ℂ) =ᵐ[bernoulliCantorMeasure p]
        (cantorCylinder [b]).indicator
          (fun x ↦ ⟪((Real.sqrt θ)⁻¹ : ℂ) * (f : ℝ → ℂ) (cantorInv b x), (g : ℝ → ℂ) x⟫_ℂ) := by
      filter_upwards [MeasureTheory.MemLp.coeFn_toLp (memLp_cantorBranchRaw hp0 hp1 b f)]
        with x hx
      rw [show U f = (memLp_cantorBranchRaw hp0 hp1 b f).toLp (cantorBranchRaw p b f) from rfl,
        hx]
      dsimp only [cantorBranchRaw, θ]
      by_cases hxb : x ∈ cantorCylinder [b]
      · rw [Set.indicator_of_mem hxb, Set.indicator_of_mem hxb, mul_one]
      · rw [Set.indicator_of_notMem hxb, Set.indicator_of_notMem hxb, mul_zero, zero_mul,
          inner_zero_left]
    have hrhs : (fun y ↦ ⟪(f : ℝ → ℂ) y, (hLp : ℝ → ℂ) y⟫_ℂ) =ᵐ[bernoulliCantorMeasure p]
        fun y ↦ ⟪(f : ℝ → ℂ) y, (Real.sqrt θ : ℂ) * (g : ℝ → ℂ) (cantorContraction b y)⟫_ℂ := by
      filter_upwards [MeasureTheory.MemLp.coeFn_toLp (memLp_cantorBranchPullbackRaw hp0 hp1 b g)]
        with y hy; rw [hy]; rfl
    rw [integral_congr_ae hlhs, integral_indicator (measurableSet_cantorCylinder [b]),
      setIntegral_cantorCylinder_branch hp0.le hp1.le b, integral_congr_ae hrhs, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [θ, cantorInv_cantorContraction, RCLike.inner_apply, map_mul, map_inv₀,
      Complex.conj_ofReal, Complex.real_smul]
    have hsqrt : (θ : ℂ) * ((Real.sqrt θ : ℂ)⁻¹) = (Real.sqrt θ : ℂ) := by
      have hne : (Real.sqrt θ : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hθ).ne'
      exact mul_right_cancel₀ hne (by
        rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
        exact_mod_cast (Real.mul_self_sqrt hθ.le).symm)
    rw [show (θ : ℂ) * ((g : ℝ → ℂ) (cantorContraction b y) *
          ((Real.sqrt θ : ℂ)⁻¹ * starRingEnd ℂ ((f : ℝ → ℂ) y))) =
        ((θ : ℂ) * (Real.sqrt θ : ℂ)⁻¹) * (g : ℝ → ℂ) (cantorContraction b y) *
          starRingEnd ℂ ((f : ℝ → ℂ) y) by ring, hsqrt]
  rw [heq]
  exact MeasureTheory.MemLp.coeFn_toLp (memLp_cantorBranchPullbackRaw hp0 hp1 b g)

/-- Almost-everywhere adjoint formula `(U_0^* g)(y) = √p g(S_0(y))` for `0 < p < 1`. -/
theorem cantorBranchOpLeft_adjoint_apply_ae {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : CantorL2 p) :
    ((cantorBranchOpLeft p).adjoint g : ℝ → ℂ) =ᵐ[bernoulliCantorMeasure p]
      fun y ↦ (Real.sqrt p : ℂ) * (g : ℝ → ℂ) (cantorContraction false y) := by
  rw [← cantorBranchIsometryLeft_toContinuousLinearMap hp0 hp1]
  exact cantorBranchIsometryAux_adjoint_apply_ae hp0 hp1 false g

/-- Almost-everywhere adjoint formula `(U_2^* g)(y) = √(1 - p) g(S_2(y))` for `0 < p < 1`. -/
theorem cantorBranchOpRight_adjoint_apply_ae {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : CantorL2 p) :
    ((cantorBranchOpRight p).adjoint g : ℝ → ℂ) =ᵐ[bernoulliCantorMeasure p]
      fun y ↦ (Real.sqrt (1 - p) : ℂ) * (g : ℝ → ℂ) (cantorContraction true y) := by
  rw [← cantorBranchIsometryRight_toContinuousLinearMap hp0 hp1]
  exact cantorBranchIsometryAux_adjoint_apply_ae hp0 hp1 true g

/-- Isometric identity `U_0^* U_0 = I` on `CantorL2 p` for `0 < p < 1`. -/
theorem cantorBranchOpLeft_adjoint_comp_self {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (cantorBranchOpLeft p).adjoint ∘L cantorBranchOpLeft p = 1 :=
  (ContinuousLinearMap.isometry_iff_adjoint_comp_self _).mp (isometry_cantorBranchOpLeft hp0 hp1)

/-- Isometric identity `U_2^* U_2 = I` on `CantorL2 p` for `0 < p < 1`. -/
theorem cantorBranchOpRight_adjoint_comp_self {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (cantorBranchOpRight p).adjoint ∘L cantorBranchOpRight p = 1 :=
  (ContinuousLinearMap.isometry_iff_adjoint_comp_self _).mp (isometry_cantorBranchOpRight hp0 hp1)

/-- Cross-branch annihilation `U_0^* U_2 = 0` on `CantorL2 p` for `0 < p < 1`. -/
theorem cantorBranchOpLeft_adjoint_comp_cantorBranchOpRight {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) : (cantorBranchOpLeft p).adjoint ∘L cantorBranchOpRight p = 0 :=
  ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, zero_apply,
      inner_zero_right, inner_cantorBranchOpLeft_cantorBranchOpRight hp0 hp1 g f]

/-- Cross-branch annihilation `U_2^* U_0 = 0` on `CantorL2 p` for `0 < p < 1`. -/
theorem cantorBranchOpRight_adjoint_comp_cantorBranchOpLeft {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) : (cantorBranchOpRight p).adjoint ∘L cantorBranchOpLeft p = 0 :=
  ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, zero_apply,
      inner_zero_right, inner_cantorBranchOpRight_cantorBranchOpLeft hp0 hp1 g f]

private lemma cantorBranchIsometryAux_comp_adjoint {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (b : Bool) :
    (cantorBranchIsometryAux hp0 hp1 b).toContinuousLinearMap ∘L
        (cantorBranchIsometryAux hp0 hp1 b).toContinuousLinearMap.adjoint =
      cantorIndicatorMul p (cantorCylinder [b]) (measurableSet_cantorCylinder [b]) := by
  let U := (cantorBranchIsometryAux hp0 hp1 b).toContinuousLinearMap
  refine ContinuousLinearMap.ext fun g ↦ MeasureTheory.Lp.ext ?_
  filter_upwards [MeasureTheory.MemLp.coeFn_toLp (memLp_cantorBranchRaw hp0 hp1 b (U.adjoint g)),
    cantorBranchRaw_congr_ae hp0.le hp1.le b
      (cantorBranchIsometryAux_adjoint_apply_ae hp0 hp1 b g),
    cantorIndicatorMul_apply_ae p (measurableSet_cantorCylinder [b]) g] with x h1 h2 hmul
  rw [ContinuousLinearMap.comp_apply]
  change (U (U.adjoint g) : ℝ → ℂ) x = _
  rw [show U (U.adjoint g) =
    (memLp_cantorBranchRaw hp0 hp1 b (U.adjoint g)).toLp (cantorBranchRaw p b (U.adjoint g)) from
    rfl, h1, h2, hmul]
  simp only [cantorBranchRaw, cantorBranchPullbackRaw, cantorContraction_cantorInv]
  have hne : (Real.sqrt (branchParam p b) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (branchParam_pos hp0 hp1 b)).ne'
  rw [show (Real.sqrt (branchParam p b) : ℂ)⁻¹ *
      (cantorCylinder [b]).indicator (fun _ ↦ (1 : ℂ)) x *
      ((Real.sqrt (branchParam p b) : ℂ) * (g : ℝ → ℂ) x) =
      ((Real.sqrt (branchParam p b) : ℂ)⁻¹ * (Real.sqrt (branchParam p b) : ℂ)) *
      ((cantorCylinder [b]).indicator (fun _ ↦ (1 : ℂ)) x * (g : ℝ → ℂ) x) by ring,
    inv_mul_cancel₀ hne, one_mul]

/-- Range projection identity `U_0 U_0^* = M_{1_{C_0}}` on `CantorL2 p` for `0 < p < 1`. -/
theorem cantorBranchOpLeft_comp_adjoint {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    cantorBranchOpLeft p ∘L (cantorBranchOpLeft p).adjoint =
      cantorIndicatorMul p (cantorCylinder [false]) (measurableSet_cantorCylinder [false]) := by
  rw [← cantorBranchIsometryLeft_toContinuousLinearMap hp0 hp1]
  exact cantorBranchIsometryAux_comp_adjoint hp0 hp1 false

/-- Range projection identity `U_2 U_2^* = M_{1_{C_2}}` on `CantorL2 p` for `0 < p < 1`. -/
theorem cantorBranchOpRight_comp_adjoint {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    cantorBranchOpRight p ∘L (cantorBranchOpRight p).adjoint =
      cantorIndicatorMul p (cantorCylinder [true]) (measurableSet_cantorCylinder [true]) := by
  rw [← cantorBranchIsometryRight_toContinuousLinearMap hp0 hp1]
  exact cantorBranchIsometryAux_comp_adjoint hp0 hp1 true

/-- Resolution of the identity `U_0 U_0^* + U_2 U_2^* = I` on `CantorL2 p` for `0 < p < 1`. -/
theorem cantorBranchOpLeft_comp_adjoint_add_cantorBranchOpRight_comp_adjoint {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    cantorBranchOpLeft p ∘L (cantorBranchOpLeft p).adjoint +
        cantorBranchOpRight p ∘L (cantorBranchOpRight p).adjoint = 1 := by
  rw [cantorBranchOpLeft_comp_adjoint hp0 hp1, cantorBranchOpRight_comp_adjoint hp0 hp1]
  refine ContinuousLinearMap.ext fun g ↦ MeasureTheory.Lp.ext ?_
  filter_upwards [MeasureTheory.Lp.coeFn_add
      (cantorIndicatorMul p (cantorCylinder [false]) (measurableSet_cantorCylinder [false]) g)
      (cantorIndicatorMul p (cantorCylinder [true]) (measurableSet_cantorCylinder [true]) g),
    cantorIndicatorMul_apply_ae p (measurableSet_cantorCylinder [false]) g,
    cantorIndicatorMul_apply_ae p (measurableSet_cantorCylinder [true]) g,
    ae_iff.mpr (bernoulliCantorMeasure_compl_cantorSet p)] with x hadd h0 h1 hxC
  rw [add_apply, hadd, Pi.add_apply, h0, h1, one_apply_eq_self]
  have hxC' : x ∈ cantorCylinder [false] ∪ cantorCylinder [true] := by
    have h := cantorCylinder_eq_union_children []
    simp only [cantorCylinder_nil, List.nil_append] at h
    rwa [← h]
  rcases hxC' with hx0 | hx1
  · have hn1 : x ∉ cantorCylinder [true] := fun h ↦
      (disjoint_cantorCylinder_children []).le_bot ⟨hx0, h⟩
    rw [Set.indicator_of_mem hx0, Set.indicator_of_notMem hn1, one_mul, zero_mul, add_zero]
  · have hn0 : x ∉ cantorCylinder [false] := fun h ↦
      (disjoint_cantorCylinder_children []).le_bot ⟨h, hx1⟩
    rw [Set.indicator_of_notMem hn0, Set.indicator_of_mem hx1, zero_mul, one_mul, zero_add]

/-- Complementary direct-sum decomposition `L²(μ_p) = U_0 L²(μ_p) ⊕ U_2 L²(μ_p)` for
`0 < p < 1`. -/
theorem isCompl_range_cantorBranchOpLeft_cantorBranchOpRight {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    IsCompl (cantorBranchOpLeft p).range (cantorBranchOpRight p).range := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff]
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hx0, hx1⟩ ↦ inner_self_eq_zero.mp
      ((isOrtho_range_cantorBranchOpLeft_cantorBranchOpRight hp0 hp1).inner_eq hx0 hx1),
      fun hx ↦ by subst hx; exact ⟨zero_mem _, zero_mem _⟩⟩
  · rw [codisjoint_iff, eq_top_iff]
    intro f _
    have hsum := DFunLike.congr_fun
      (cantorBranchOpLeft_comp_adjoint_add_cantorBranchOpRight_comp_adjoint hp0 hp1) f
    rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      one_apply_eq_self] at hsum
    rw [← hsum]
    exact Submodule.add_mem_sup ⟨(cantorBranchOpLeft p).adjoint f, rfl⟩
      ⟨(cantorBranchOpRight p).adjoint f, rfl⟩

private lemma cantorIndicator_cons_branch {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool)
    (w : List Bool) :
    cantorIndicator p (b :: w) =
      (Real.sqrt (branchParam p b) : ℂ) •
        (cantorBranchIsometryAux hp0 hp1 b).toContinuousLinearMap (cantorIndicator p w) := by
  let U := (cantorBranchIsometryAux hp0 hp1 b).toContinuousLinearMap
  apply MeasureTheory.Lp.ext
  filter_upwards [cantorIndicator_coeFn_ae p (b :: w),
    MeasureTheory.Lp.coeFn_smul (Real.sqrt (branchParam p b) : ℂ) (U (cantorIndicator p w)),
    MeasureTheory.MemLp.coeFn_toLp (memLp_cantorBranchRaw hp0 hp1 b (cantorIndicator p w)),
    cantorBranchRaw_congr_ae hp0.le hp1.le b (cantorIndicator_coeFn_ae p w)]
    with x hlhs hsm h1 h2
  rw [hlhs, hsm, Pi.smul_apply, smul_eq_mul,
    show U (cantorIndicator p w) =
      (memLp_cantorBranchRaw hp0 hp1 b (cantorIndicator p w)).toLp
        (cantorBranchRaw p b (cantorIndicator p w)) from rfl,
    h1, h2]
  dsimp only [cantorBranchRaw]
  have hne : (Real.sqrt (branchParam p b) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (branchParam_pos hp0 hp1 b)).ne'
  by_cases hxw : x ∈ cantorCylinder (b :: w)
  · have hxb : x ∈ cantorCylinder [b] := cantorCylinder_subset_of_prefix ⟨w, rfl⟩ hxw
    have hinv : cantorInv b x ∈ cantorCylinder w :=
      (cantorInv_mem_cantorCylinder_iff b w x).mpr hxw
    rw [Set.indicator_of_mem hxw, Set.indicator_of_mem hxb, Set.indicator_of_mem hinv,
      mul_one, mul_one, mul_inv_cancel₀ hne]
  · rw [Set.indicator_of_notMem hxw]
    by_cases hxb : x ∈ cantorCylinder [b]
    · have hinv : cantorInv b x ∉ cantorCylinder w := fun h ↦
        hxw ((cantorInv_mem_cantorCylinder_iff b w x).mp h)
      rw [Set.indicator_of_notMem hinv, mul_zero, mul_zero]
    · rw [Set.indicator_of_notMem hxb, mul_zero, zero_mul, mul_zero]

/-- Left-branch cylinder indicator transport `1_{C_{0w}} = √p U_0 1_{C_w}` for `0 < p < 1`. -/
theorem cantorIndicator_cons_false {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (w : List Bool) :
    cantorIndicator p (false :: w) =
      (Real.sqrt p : ℂ) • cantorBranchOpLeft p (cantorIndicator p w) := by
  rw [← cantorBranchIsometryLeft_toContinuousLinearMap hp0 hp1]
  exact cantorIndicator_cons_branch hp0 hp1 false w

/-- Right-branch cylinder indicator transport `1_{C_{2w}} = √(1 - p) U_2 1_{C_w}` for
`0 < p < 1`. -/
theorem cantorIndicator_cons_true {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (w : List Bool) :
    cantorIndicator p (true :: w) =
      (Real.sqrt (1 - p) : ℂ) • cantorBranchOpRight p (cantorIndicator p w) := by
  rw [← cantorBranchIsometryRight_toContinuousLinearMap hp0 hp1]
  exact cantorIndicator_cons_branch hp0 hp1 true w

/-- Action of `cantorBranchOpLeft p` on `cantorIndicator p w` for `0 < p < 1`. -/
theorem cantorBranchOpLeft_cantorIndicator {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (w : List Bool) :
    cantorBranchOpLeft p (cantorIndicator p w) =
      ((Real.sqrt p)⁻¹ : ℂ) • cantorIndicator p (false :: w) := by
  rw [cantorIndicator_cons_false hp0 hp1 w, smul_smul]
  have hne : (Real.sqrt p : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp0).ne'
  rw [inv_mul_cancel₀ hne, one_smul]

/-- Action of `cantorBranchOpRight p` on `cantorIndicator p w` for `0 < p < 1`. -/
theorem cantorBranchOpRight_cantorIndicator {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (w : List Bool) :
    cantorBranchOpRight p (cantorIndicator p w) =
      ((Real.sqrt (1 - p))⁻¹ : ℂ) • cantorIndicator p (true :: w) := by
  rw [cantorIndicator_cons_true hp0 hp1 w, smul_smul]
  have hne : (Real.sqrt (1 - p) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (sub_pos.mpr hp1)).ne'
  rw [inv_mul_cancel₀ hne, one_smul]

end BranchIsometries

section CuntzRelations

/-- Two-branch operator family `b ↦ U_b` indexed by `Bool`, sending `false ↦ U_0` and
`true ↦ U_2`. -/
noncomputable def cantorBranchOp (p : ℝ) : Bool → (CantorL2 p →L[ℂ] CantorL2 p)
  | false => cantorBranchOpLeft p
  | true => cantorBranchOpRight p

lemma cantorBranchOp_def (p : ℝ) (b : Bool) :
    cantorBranchOp p b = if b then cantorBranchOpRight p else cantorBranchOpLeft p := by
  cases b <;> rfl

@[simp]
lemma cantorBranchOp_false (p : ℝ) : cantorBranchOp p false = cantorBranchOpLeft p := by rfl

@[simp]
lemma cantorBranchOp_true (p : ℝ) : cantorBranchOp p true = cantorBranchOpRight p := by rfl

/-- Cuntz orthogonality and isometry relations `U_i^* U_j = δ_{ij} I` for `0 < p < 1`. -/
theorem cantorBranchOp_adjoint_comp_cantorBranchOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (i j : Bool) :
    (cantorBranchOp p i).adjoint ∘L cantorBranchOp p j = if i = j then 1 else 0 := by
  cases i <;> cases j
  · simp [cantorBranchOpLeft_adjoint_comp_self hp0 hp1]
  · simp [cantorBranchOpLeft_adjoint_comp_cantorBranchOpRight hp0 hp1]
  · simp [cantorBranchOpRight_adjoint_comp_cantorBranchOpLeft hp0 hp1]
  · simp [cantorBranchOpRight_adjoint_comp_self hp0 hp1]

/-- Cuntz completeness relation `∑_{b ∈ Bool} U_b U_b^* = I` on `CantorL2 p` for `0 < p < 1`. -/
theorem sum_cantorBranchOp_comp_adjoint {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∑ b : Bool, cantorBranchOp p b ∘L (cantorBranchOp p b).adjoint) = 1 := by
  rw [Fintype.sum_bool, cantorBranchOp_true, cantorBranchOp_false, add_comm]
  exact cantorBranchOpLeft_comp_adjoint_add_cantorBranchOpRight_comp_adjoint hp0 hp1

end CuntzRelations

section SelfSimilarFixedPoint

/-- Linear self-similarity map `T ↦ p U_0 T U_0^* + (1 - p) U_2 T U_2^*` on bounded operators on
`CantorL2 p`. -/
noncomputable def cantorLinearSelfSimilarOp (p : ℝ)
    (T : CantorL2 p →L[ℂ] CantorL2 p) : CantorL2 p →L[ℂ] CantorL2 p :=
  (p : ℂ) • (cantorBranchOpLeft p ∘L T ∘L (cantorBranchOpLeft p).adjoint) +
    ((1 - p : ℝ) : ℂ) • (cantorBranchOpRight p ∘L T ∘L (cantorBranchOpRight p).adjoint)

lemma cantorLinearSelfSimilarOp_def (p : ℝ) (T : CantorL2 p →L[ℂ] CantorL2 p) :
    cantorLinearSelfSimilarOp p T =
      (p : ℂ) • (cantorBranchOpLeft p ∘L T ∘L (cantorBranchOpLeft p).adjoint) +
        ((1 - p : ℝ) : ℂ) •
          (cantorBranchOpRight p ∘L T ∘L (cantorBranchOpRight p).adjoint) := by rfl

private lemma norm_cantorLinearSelfSimilarOp_le_raw (p : ℝ)
    (T : CantorL2 p →L[ℂ] CantorL2 p) :
    ‖cantorLinearSelfSimilarOp p T‖ ≤
      (|p| * ‖cantorBranchOpLeft p‖ * ‖(cantorBranchOpLeft p).adjoint‖ +
        |1 - p| * ‖cantorBranchOpRight p‖ * ‖(cantorBranchOpRight p).adjoint‖) * ‖T‖ := by
  rw [cantorLinearSelfSimilarOp_def]
  have h3 (U : CantorL2 p →L[ℂ] CantorL2 p) : ‖U ∘L T ∘L U.adjoint‖ ≤ ‖U‖ * (‖T‖ * ‖U.adjoint‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
  calc _ ≤ ‖(p : ℂ) • (cantorBranchOpLeft p ∘L T ∘L (cantorBranchOpLeft p).adjoint)‖ +
          ‖((1 - p : ℝ) : ℂ) • (cantorBranchOpRight p ∘L T ∘L (cantorBranchOpRight p).adjoint)‖ :=
        norm_add_le _ _
    _ = |p| * ‖cantorBranchOpLeft p ∘L T ∘L (cantorBranchOpLeft p).adjoint‖ +
          |1 - p| * ‖cantorBranchOpRight p ∘L T ∘L (cantorBranchOpRight p).adjoint‖ := by
        simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |p| * (‖cantorBranchOpLeft p‖ * (‖T‖ * ‖(cantorBranchOpLeft p).adjoint‖)) +
          |1 - p| * (‖cantorBranchOpRight p‖ * (‖T‖ * ‖(cantorBranchOpRight p).adjoint‖)) := by
        gcongr <;> exact h3 _
    _ = _ := by ring

/-- Continuous `ℂ`-linear operator `Φ : B(L²(μ_p)) →L[ℂ] B(L²(μ_p))` given by
`Φ(T) = p U_0 T U_0^* + (1 - p) U_2 T U_2^*`. -/
noncomputable def cantorLinearSelfSimilarCLM (p : ℝ) :
    (CantorL2 p →L[ℂ] CantorL2 p) →L[ℂ] (CantorL2 p →L[ℂ] CantorL2 p) :=
  LinearMap.mkContinuous
    { toFun := cantorLinearSelfSimilarOp p
      map_add' := fun T S ↦ by
        simp only [cantorLinearSelfSimilarOp_def, ContinuousLinearMap.add_comp,
          ContinuousLinearMap.comp_add, smul_add]; abel
      map_smul' := fun c T ↦ by
        simp only [RingHom.id_apply, cantorLinearSelfSimilarOp_def, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_smul, smul_add, smul_comm (p : ℂ) c,
          smul_comm ((1 - p : ℝ) : ℂ) c] }
    (|p| * ‖cantorBranchOpLeft p‖ * ‖(cantorBranchOpLeft p).adjoint‖ +
      |1 - p| * ‖cantorBranchOpRight p‖ * ‖(cantorBranchOpRight p).adjoint‖)
    (norm_cantorLinearSelfSimilarOp_le_raw p)

@[simp]
theorem cantorLinearSelfSimilarCLM_apply (p : ℝ) (T : CantorL2 p →L[ℂ] CantorL2 p) :
    cantorLinearSelfSimilarCLM p T = cantorLinearSelfSimilarOp p T := by rfl

/-- Self-similar affine map `Ψ(T) = P_φ + p U_0 T U_0^* + (1 - p) U_2 T U_2^*` on bounded
operators on `CantorL2 p`. -/
noncomputable def cantorSelfSimilarMap (p : ℝ)
    (T : CantorL2 p →L[ℂ] CantorL2 p) : CantorL2 p →L[ℂ] CantorL2 p :=
  rootProj p + cantorLinearSelfSimilarCLM p T

lemma cantorSelfSimilarMap_def (p : ℝ) (T : CantorL2 p →L[ℂ] CantorL2 p) :
    cantorSelfSimilarMap p T = rootProj p + cantorLinearSelfSimilarCLM p T := by rfl

theorem cantorSelfSimilarMap_eq (p : ℝ) (T : CantorL2 p →L[ℂ] CantorL2 p) :
    cantorSelfSimilarMap p T =
      rootProj p +
        (p : ℂ) • (cantorBranchOpLeft p ∘L T ∘L (cantorBranchOpLeft p).adjoint) +
        ((1 - p : ℝ) : ℂ) •
          (cantorBranchOpRight p ∘L T ∘L (cantorBranchOpRight p).adjoint) := by
  rw [cantorSelfSimilarMap_def, cantorLinearSelfSimilarCLM_apply, cantorLinearSelfSimilarOp_def,
    add_assoc]

/-- Norm-continuity of the affine map `cantorSelfSimilarMap p`. -/
theorem continuous_cantorSelfSimilarMap (p : ℝ) : Continuous (cantorSelfSimilarMap p) :=
  continuous_const.add (cantorLinearSelfSimilarCLM p).continuous

private lemma conj_rankOne_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (U : E →L[ℂ] F) (x y : E) :
    U ∘L InnerProductSpace.rankOne ℂ x y ∘L U.adjoint =
      InnerProductSpace.rankOne ℂ (U x) (U y) :=
  ContinuousLinearMap.ext fun _ ↦ by
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply, map_smul,
      ContinuousLinearMap.adjoint_inner_right]

private lemma rankOne_smul_real_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (r : ℝ) (x : E) :
    InnerProductSpace.rankOne ℂ ((r : ℂ) • x) ((r : ℂ) • x) =
      ((r * r : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ x x := by
  refine ContinuousLinearMap.ext fun _ ↦ ?_
  simp only [InnerProductSpace.rankOne_apply, inner_smul_left, smul_apply, Complex.conj_ofReal,
    smul_smul]; push_cast; ring_nf

private lemma conj_finset_sum {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (U : E →L[ℂ] E) (s : Finset ι) (F : ι → E →L[ℂ] E) :
    U ∘L (∑ i ∈ s, F i) ∘L U.adjoint = ∑ i ∈ s, (U ∘L F i ∘L U.adjoint) :=
  ContinuousLinearMap.ext fun _ ↦ by
    simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum]

private lemma sum_cantorWordsUpTo_succ_cons {M : Type*} [AddCommMonoid M] (m : ℕ)
    (g : List Bool → M) :
    ∑ u ∈ cantorWordsUpTo (m + 1), g u =
      g [] + (∑ w ∈ cantorWordsUpTo m, g (false :: w)) +
        (∑ w ∈ cantorWordsUpTo m, g (true :: w)) := by
  let s0 : Finset (List Bool) := {[]}
  let sf : Finset (List Bool) := (cantorWordsUpTo m).image (false :: ·)
  let st : Finset (List Bool) := (cantorWordsUpTo m).image (true :: ·)
  have hpart : cantorWordsUpTo (m + 1) = (s0 ∪ sf) ∪ st := by
    ext u; simp only [s0, sf, st, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      mem_cantorWordsUpTo]
    cases u with | nil => simp | cons b _ => cases b <;> simp
  have hd0f : Disjoint s0 sf := by
    rw [Finset.disjoint_left]; rintro _ h0 hf
    rw [Finset.mem_singleton] at h0; rcases Finset.mem_image.mp hf with ⟨_, _, hw⟩
    subst h0; simp at hw
  have hd0ft : Disjoint (s0 ∪ sf) st := by
    rw [Finset.disjoint_left]; rintro _ h0f ht
    rcases Finset.mem_image.mp ht with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp h0f with h0 | hf
    · simp [s0] at h0
    · rcases Finset.mem_image.mp hf with ⟨_, _, hv⟩; simp at hv
  rw [hpart, Finset.sum_union hd0ft, Finset.sum_union hd0f, Finset.sum_singleton,
    Finset.sum_image (fun _ _ _ _ h ↦ List.cons.inj h |>.2),
    Finset.sum_image (fun _ _ _ _ h ↦ List.cons.inj h |>.2)]

/-- Finite-level self-similar recursion `K_{m + 1} = Ψ(K_m)` for `0 < p < 1` and `m ≥ 0`. -/
theorem cantorFrameOp_succ_eq_cantorSelfSimilarMap {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    cantorFrameOp p (m + 1) = cantorSelfSimilarMap p (cantorFrameOp p m) := by
  rw [cantorFrameOp_eq_sum_rankOne, sum_cantorWordsUpTo_succ_cons, cantorIndicator_nil,
    ← rootProj_def, cantorSelfSimilarMap_eq, cantorFrameOp_eq_sum_rankOne]
  congr 1
  · congr 1
    rw [conj_finset_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [cantorIndicator_cons_false hp0 hp1 w, rankOne_smul_real_self, Real.mul_self_sqrt hp0.le,
      conj_rankOne_eq]
  · rw [conj_finset_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [cantorIndicator_cons_true hp0 hp1 w, rankOne_smul_real_self,
      Real.mul_self_sqrt (sub_nonneg.mpr hp1.le), conj_rankOne_eq]

/-- Iteration formula `K_m = Ψ^[m](P_φ)` for `0 < p < 1` and `m ≥ 0`. -/
theorem cantorFrameOp_eq_iterate_cantorSelfSimilarMap {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) :
    cantorFrameOp p m = (cantorSelfSimilarMap p)^[m] (rootProj p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← ih, cantorFrameOp_succ_eq_cantorSelfSimilarMap hp0 hp1 m]

/-- Fixed-point identity `K_∞ = Ψ(K_∞)` for the limit cylinder frame operator (`0 < p < 1`). -/
theorem cantorLimitOp_eq_cantorSelfSimilarMap {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    cantorLimitOp p = cantorSelfSimilarMap p (cantorLimitOp p) := by
  have h1 : Tendsto (fun m ↦ cantorFrameOp p (m + 1)) atTop (nhds (cantorLimitOp p)) :=
    (tendsto_cantorFrameOp_cantorLimitOp hp0 hp1).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun m ↦ cantorSelfSimilarMap p (cantorFrameOp p m)) atTop
      (nhds (cantorSelfSimilarMap p (cantorLimitOp p))) :=
    ((continuous_cantorSelfSimilarMap p).tendsto (cantorLimitOp p)).comp
      (tendsto_cantorFrameOp_cantorLimitOp hp0 hp1)
  exact tendsto_nhds_unique h1 (funext (cantorFrameOp_succ_eq_cantorSelfSimilarMap hp0 hp1) ▸ h2)

/-- Expanded self-similar fixed-point equation
`K_∞ = P_φ + p U_0 K_∞ U_0^* + (1 - p) U_2 K_∞ U_2^*` for `0 < p < 1`. -/
theorem cantorLimitOp_selfSimilar {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    cantorLimitOp p =
      rootProj p +
        (p : ℂ) • (cantorBranchOpLeft p ∘L cantorLimitOp p ∘L (cantorBranchOpLeft p).adjoint) +
        ((1 - p : ℝ) : ℂ) •
          (cantorBranchOpRight p ∘L cantorLimitOp p ∘L (cantorBranchOpRight p).adjoint) := by
  rw [← cantorSelfSimilarMap_eq, ← cantorLimitOp_eq_cantorSelfSimilarMap hp0 hp1]

private lemma norm_conj_of_adjoint_comp_self {p : ℝ} {U : CantorL2 p →L[ℂ] CantorL2 p}
    (hU : ‖U‖ = 1) (hadj : U.adjoint ∘L U = 1) (T : CantorL2 p →L[ℂ] CantorL2 p) :
    ‖U ∘L T ∘L U.adjoint‖ = ‖T‖ := by
  have hUadj : ‖U.adjoint‖ = 1 := by rw [ContinuousLinearMap.adjoint.norm_map, hU]
  have hcomp_le (A B C : CantorL2 p →L[ℂ] CantorL2 p) : ‖A ∘L B ∘L C‖ ≤ ‖A‖ * (‖B‖ * ‖C‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
  apply le_antisymm
  · simpa [hU, hUadj] using hcomp_le U T U.adjoint
  · have hrec : U.adjoint ∘L (U ∘L T ∘L U.adjoint) ∘L U = T := by
      calc U.adjoint ∘L (U ∘L T ∘L U.adjoint) ∘L U
          = (U.adjoint ∘L U) ∘L T ∘L (U.adjoint ∘L U) := by
              simp only [ContinuousLinearMap.comp_assoc]
        _ = T := by
            rw [hadj, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
              ContinuousLinearMap.comp_id]
    have hle := hcomp_le U.adjoint (U ∘L T ∘L U.adjoint) U
    rwa [hrec, hU, hUadj, one_mul, mul_one] at hle

/-- Conjugation by `cantorBranchOpLeft p` preserves operator norm (`‖U_0 T U_0^*‖ = ‖T‖`)
for `0 < p < 1`. -/
theorem norm_cantorBranchOpLeft_conj {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (T : CantorL2 p →L[ℂ] CantorL2 p) :
    ‖cantorBranchOpLeft p ∘L T ∘L (cantorBranchOpLeft p).adjoint‖ = ‖T‖ :=
  norm_conj_of_adjoint_comp_self (norm_cantorBranchOpLeft hp0 hp1)
    (cantorBranchOpLeft_adjoint_comp_self hp0 hp1) T

/-- Conjugation by `cantorBranchOpRight p` preserves operator norm (`‖U_2 T U_2^*‖ = ‖T‖`)
for `0 < p < 1`. -/
theorem norm_cantorBranchOpRight_conj {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (T : CantorL2 p →L[ℂ] CantorL2 p) :
    ‖cantorBranchOpRight p ∘L T ∘L (cantorBranchOpRight p).adjoint‖ = ‖T‖ :=
  norm_conj_of_adjoint_comp_self (norm_cantorBranchOpRight hp0 hp1)
    (cantorBranchOpRight_adjoint_comp_self hp0 hp1) T

private lemma branch_sandwich {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b i : Bool)
    (A : CantorL2 p →L[ℂ] CantorL2 p) :
    (cantorBranchOp p b).adjoint ∘L
        ((cantorBranchOp p i ∘L A ∘L (cantorBranchOp p i).adjoint) ∘L cantorBranchOp p b) =
      if b = i then A else 0 := by
  calc _ = ((cantorBranchOp p b).adjoint ∘L cantorBranchOp p i) ∘L A ∘L
          ((cantorBranchOp p i).adjoint ∘L cantorBranchOp p b) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = if b = i then A else 0 := by
        rw [cantorBranchOp_adjoint_comp_cantorBranchOp hp0 hp1 b i,
          cantorBranchOp_adjoint_comp_cantorBranchOp hp0 hp1 i b]
        by_cases h : b = i <;> simp [h, eq_comm, ContinuousLinearMap.one_def]

private lemma cantorBranchOp_adjoint_comp_cantorLinearSelfSimilarCLM_comp {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) (A : CantorL2 p →L[ℂ] CantorL2 p) :
    (cantorBranchOp p b).adjoint ∘L cantorLinearSelfSimilarCLM p A ∘L cantorBranchOp p b =
      (branchParam p b : ℂ) • A := by
  rw [cantorLinearSelfSimilarCLM_apply, cantorLinearSelfSimilarOp_def,
    ← cantorBranchOp_false p, ← cantorBranchOp_true p, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    branch_sandwich hp0 hp1 b false A, branch_sandwich hp0 hp1 b true A]
  cases b <;> simp [branchParam]

/-- Exact operator norm scaling `‖Φ(A)‖ = max p (1 - p) * ‖A‖` for every bounded operator `A`
on `CantorL2 p` (`0 < p < 1`). -/
theorem norm_cantorLinearSelfSimilarCLM_apply {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (A : CantorL2 p →L[ℂ] CantorL2 p) :
    ‖cantorLinearSelfSimilarCLM p A‖ = cantorMaxBranchParam p * ‖A‖ := by
  let α : ℝ := cantorMaxBranchParam p
  have hα0 : 0 ≤ α := cantorMaxBranchParam_nonneg p
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hα0 (norm_nonneg A)) fun f ↦ ?_
    rw [cantorLinearSelfSimilarCLM_apply, cantorLinearSelfSimilarOp_def, add_apply, smul_apply,
      smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    let v0 : CantorL2 p := (p : ℂ) • cantorBranchOpLeft p (A ((cantorBranchOpLeft p).adjoint f))
    let v2 : CantorL2 p :=
      ((1 - p : ℝ) : ℂ) • cantorBranchOpRight p (A ((cantorBranchOpRight p).adjoint f))
    change ‖v0 + v2‖ ≤ α * ‖A‖ * ‖f‖
    have horth : ⟪v0, v2⟫_ℂ = 0 := by
      dsimp only [v0, v2]
      rw [inner_smul_left, inner_smul_right,
        inner_cantorBranchOpLeft_cantorBranchOpRight hp0 hp1, mul_zero, mul_zero]
    have hpyth : ‖v0 + v2‖ ^ 2 = ‖v0‖ ^ 2 + ‖v2‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := ℂ), horth]; simp
    have hv0 : ‖v0‖ ≤ α * ‖A‖ * ‖(cantorBranchOpLeft p).adjoint f‖ := by
      dsimp only [v0]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hp0.le,
        norm_cantorBranchOpLeft_apply hp0 hp1, mul_assoc]
      exact mul_le_mul (le_cantorMaxBranchParam_left p) (A.le_opNorm _) (norm_nonneg _) hα0
    have hv2 : ‖v2‖ ≤ α * ‖A‖ * ‖(cantorBranchOpRight p).adjoint f‖ := by
      dsimp only [v2]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hp1.le),
        norm_cantorBranchOpRight_apply hp0 hp1, mul_assoc]
      exact mul_le_mul (le_cantorMaxBranchParam_right p) (A.le_opNorm _) (norm_nonneg _) hα0
    have hparseval : ‖(cantorBranchOpLeft p).adjoint f‖ ^ 2 +
        ‖(cantorBranchOpRight p).adjoint f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
        norm_sq_eq_re_inner (𝕜 := ℂ), ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_left, ← map_add RCLike.re, ← inner_add_right]
      have hsum := DFunLike.congr_fun
        (cantorBranchOpLeft_comp_adjoint_add_cantorBranchOpRight_comp_adjoint hp0 hp1) f
      simpa only [add_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self] using
        congrArg (fun g ↦ RCLike.re ⟪f, g⟫_ℂ) hsum
    have hsq : ‖v0 + v2‖ ^ 2 ≤ (α * ‖A‖ * ‖f‖) ^ 2 := by
      calc ‖v0 + v2‖ ^ 2
          = ‖v0‖ ^ 2 + ‖v2‖ ^ 2 := hpyth
        _ ≤ (α * ‖A‖ * ‖(cantorBranchOpLeft p).adjoint f‖) ^ 2 +
              (α * ‖A‖ * ‖(cantorBranchOpRight p).adjoint f‖) ^ 2 :=
            add_le_add (sq_le_sq' (by linarith [norm_nonneg v0]) hv0)
              (sq_le_sq' (by linarith [norm_nonneg v2]) hv2)
        _ = (α * ‖A‖) ^ 2 * (‖(cantorBranchOpLeft p).adjoint f‖ ^ 2 +
              ‖(cantorBranchOpRight p).adjoint f‖ ^ 2) := by ring
        _ = (α * ‖A‖ * ‖f‖) ^ 2 := by rw [hparseval]; ring
    have hrhs0 : 0 ≤ α * ‖A‖ * ‖f‖ := by positivity
    nlinarith [norm_nonneg (v0 + v2)]
  · have hbranch (b : Bool) : branchParam p b * ‖A‖ ≤ ‖cantorLinearSelfSimilarCLM p A‖ := by
      have hUb : ‖cantorBranchOp p b‖ = 1 := by
        cases b
        · exact norm_cantorBranchOpLeft hp0 hp1
        · exact norm_cantorBranchOpRight hp0 hp1
      have hUb_adj : ‖(cantorBranchOp p b).adjoint‖ = 1 := by
        rw [ContinuousLinearMap.adjoint.norm_map, hUb]
      have hpos : 0 ≤ branchParam p b := (branchParam_pos hp0 hp1 b).le
      calc branchParam p b * ‖A‖
          = ‖(branchParam p b : ℂ) • A‖ := by
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos]
        _ = ‖(cantorBranchOp p b).adjoint ∘L cantorLinearSelfSimilarCLM p A ∘L
              cantorBranchOp p b‖ := by
              rw [cantorBranchOp_adjoint_comp_cantorLinearSelfSimilarCLM_comp hp0 hp1 b A]
        _ ≤ ‖(cantorBranchOp p b).adjoint‖ *
              (‖cantorLinearSelfSimilarCLM p A‖ * ‖cantorBranchOp p b‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ = ‖cantorLinearSelfSimilarCLM p A‖ := by rw [hUb, hUb_adj]; ring
    rw [cantorMaxBranchParam_def, max_mul_of_nonneg _ _ (norm_nonneg A)]
    exact max_le (hbranch false) (hbranch true)

/-- Exact difference identity `‖Ψ(T) - Ψ(S)‖ = max p (1 - p) * ‖T - S‖` for `0 < p < 1`. -/
theorem norm_cantorSelfSimilarMap_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (T S : CantorL2 p →L[ℂ] CantorL2 p) :
    ‖cantorSelfSimilarMap p T - cantorSelfSimilarMap p S‖ =
      cantorMaxBranchParam p * ‖T - S‖ := by
  have hsub : cantorSelfSimilarMap p T - cantorSelfSimilarMap p S =
      cantorLinearSelfSimilarCLM p (T - S) := by
    rw [cantorSelfSimilarMap_def, cantorSelfSimilarMap_def, add_sub_add_left_eq_sub, ← map_sub]
  rw [hsub, norm_cantorLinearSelfSimilarCLM_apply hp0 hp1]

/-- `cantorSelfSimilarMap p` is Lipschitz with constant `cantorMaxBranchParam p` for
`0 < p < 1`. -/
theorem lipschitzWith_cantorSelfSimilarMap {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    LipschitzWith ⟨cantorMaxBranchParam p, cantorMaxBranchParam_nonneg p⟩
      (cantorSelfSimilarMap p) := by
  refine LipschitzWith.of_dist_le_mul fun T S ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, norm_cantorSelfSimilarMap_sub hp0 hp1]
  rfl

/-- `cantorSelfSimilarMap p` is a strict Banach contraction on `B(L²(μ_p))` with constant
`α = max p (1 - p) < 1` for `0 < p < 1`. -/
theorem contractingWith_cantorSelfSimilarMap {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ContractingWith ⟨cantorMaxBranchParam p, cantorMaxBranchParam_nonneg p⟩
      (cantorSelfSimilarMap p) :=
  ⟨by exact_mod_cast cantorMaxBranchParam_lt_one hp0 hp1,
    lipschitzWith_cantorSelfSimilarMap hp0 hp1⟩

/-- Uniqueness of the self-similar fixed point: for `0 < p < 1`, a bounded operator `T` on
`CantorL2 p` satisfies `Ψ(T) = T` if and only if `T = cantorLimitOp p`. -/
theorem cantorSelfSimilarMap_fixedPoint_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (T : CantorL2 p →L[ℂ] CantorL2 p) :
    cantorSelfSimilarMap p T = T ↔ T = cantorLimitOp p := by
  constructor
  · intro hT
    exact (contractingWith_cantorSelfSimilarMap hp0 hp1).fixedPoint_unique' hT
      (cantorLimitOp_eq_cantorSelfSimilarMap hp0 hp1).symm
  · rintro rfl
    exact (cantorLimitOp_eq_cantorSelfSimilarMap hp0 hp1).symm

end SelfSimilarFixedPoint

section BlockForm

/-- Unitary equivalence `W : L²(μ_p) ⊕ L²(μ_p) ≃ₗᵢ[ℂ] L²(μ_p)` defined by
`W(f, g) = U_0 f + U_2 g` for `0 < p < 1`. -/
noncomputable def cantorBranchUnitary {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    WithLp 2 (CantorL2 p × CantorL2 p) ≃ₗᵢ[ℂ] CantorL2 p :=
  LinearEquiv.isometryOfInner
    { toFun := fun x ↦ cantorBranchOpLeft p x.fst + cantorBranchOpRight p x.snd
      invFun := fun y ↦
        WithLp.toLp 2 ((cantorBranchOpLeft p).adjoint y, (cantorBranchOpRight p).adjoint y)
      map_add' := fun x y ↦ by simp only [WithLp.add_fst, WithLp.add_snd, map_add]; abel
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, WithLp.smul_fst, WithLp.smul_snd, map_smul, smul_add]
      left_inv := fun x ↦ by
        refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
        · simp only [WithLp.ofLp_fst, map_add]
          have h00 := DFunLike.congr_fun (cantorBranchOpLeft_adjoint_comp_self hp0 hp1) x.fst
          have h02 := DFunLike.congr_fun
            (cantorBranchOpLeft_adjoint_comp_cantorBranchOpRight hp0 hp1) x.snd
          simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self, zero_apply] at h00 h02
          rw [h00, h02, add_zero]
        · simp only [WithLp.ofLp_snd, map_add]
          have h20 := DFunLike.congr_fun
            (cantorBranchOpRight_adjoint_comp_cantorBranchOpLeft hp0 hp1) x.fst
          have h22 := DFunLike.congr_fun (cantorBranchOpRight_adjoint_comp_self hp0 hp1) x.snd
          simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self, zero_apply] at h20 h22
          rw [h20, h22, zero_add]
      right_inv := fun y ↦ by
        simp only [WithLp.toLp_fst, WithLp.toLp_snd]
        have hsum := DFunLike.congr_fun
          (cantorBranchOpLeft_comp_adjoint_add_cantorBranchOpRight_comp_adjoint hp0 hp1) y
        simpa only [add_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self] using hsum }
    (fun x y ↦ by
      dsimp
      rw [inner_add_left, inner_add_right, inner_add_right,
        inner_cantorBranchOpLeft_cantorBranchOpRight hp0 hp1,
        inner_cantorBranchOpRight_cantorBranchOpLeft hp0 hp1, add_zero, zero_add,
        ← cantorBranchIsometryLeft_apply hp0 hp1, ← cantorBranchIsometryLeft_apply hp0 hp1,
        ← cantorBranchIsometryRight_apply hp0 hp1, ← cantorBranchIsometryRight_apply hp0 hp1,
        (cantorBranchIsometryLeft hp0 hp1).inner_map_map,
        (cantorBranchIsometryRight hp0 hp1).inner_map_map])

@[simp] theorem cantorBranchUnitary_apply {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (x : WithLp 2 (CantorL2 p × CantorL2 p)) :
    cantorBranchUnitary hp0 hp1 x =
      cantorBranchOpLeft p x.fst + cantorBranchOpRight p x.snd := by rfl

@[simp] theorem cantorBranchUnitary_symm_apply {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (y : CantorL2 p) : (cantorBranchUnitary hp0 hp1).symm y =
      WithLp.toLp 2 ((cantorBranchOpLeft p).adjoint y,
        (cantorBranchOpRight p).adjoint y) := by rfl

theorem adjoint_cantorBranchUnitary {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (cantorBranchUnitary hp0 hp1 :
        WithLp 2 (CantorL2 p × CantorL2 p) →L[ℂ] CantorL2 p).adjoint =
      ((cantorBranchUnitary hp0 hp1).symm :
        CantorL2 p →L[ℂ] WithLp 2 (CantorL2 p × CantorL2 p)) :=
  LinearIsometryEquiv.adjoint_eq_symm (cantorBranchUnitary hp0 hp1)

/-- Root-split vector `b = (√p φ, √(1 - p) φ)` in `L²(μ_p) ⊕ L²(μ_p)`. -/
noncomputable def cantorRootSplitVec (p : ℝ) : WithLp 2 (CantorL2 p × CantorL2 p) :=
  WithLp.toLp 2 ((Real.sqrt p : ℂ) • rootVector p, (Real.sqrt (1 - p) : ℂ) • rootVector p)

lemma cantorRootSplitVec_def (p : ℝ) :
    cantorRootSplitVec p =
      WithLp.toLp 2 ((Real.sqrt p : ℂ) • rootVector p,
        (Real.sqrt (1 - p) : ℂ) • rootVector p) := by rfl

@[simp] lemma cantorRootSplitVec_fst (p : ℝ) :
    (cantorRootSplitVec p).fst = (Real.sqrt p : ℂ) • rootVector p := by rfl

@[simp] lemma cantorRootSplitVec_snd (p : ℝ) :
    (cantorRootSplitVec p).snd = (Real.sqrt (1 - p) : ℂ) • rootVector p := by rfl

/-- `cantorRootSplitVec p` is a unit vector in `WithLp 2 (CantorL2 p × CantorL2 p)` for
`0 ≤ p ≤ 1`. -/
theorem norm_cantorRootSplitVec {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖cantorRootSplitVec p‖ = 1 := by
  have hsq : ‖cantorRootSplitVec p‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, cantorRootSplitVec_fst, cantorRootSplitVec_snd,
      inner_self_eq_norm_sq_to_K, norm_smul, norm_rootVector, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Real.sq_sqrt hp0, Real.sq_sqrt (sub_nonneg.mpr hp1),
      ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one, RCLike.re_to_complex,
      Complex.one_re]
  nlinarith [norm_nonneg (cantorRootSplitVec p)]

/-- `cantorRootSplitVec p` is nonzero for `0 ≤ p ≤ 1`. -/
theorem cantorRootSplitVec_ne_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    cantorRootSplitVec p ≠ 0 := fun h0 ↦ by
  have hn := norm_cantorRootSplitVec hp0 hp1
  rw [h0, norm_zero] at hn; norm_num at hn

/-- `W b = φ`: the unitary `cantorBranchUnitary` sends `cantorRootSplitVec p` to `rootVector p`
(`0 < p < 1`). -/
theorem cantorBranchUnitary_cantorRootSplitVec {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    cantorBranchUnitary hp0 hp1 (cantorRootSplitVec p) = rootVector p := by
  rw [cantorBranchUnitary_apply, cantorRootSplitVec_fst, cantorRootSplitVec_snd, map_smul,
    map_smul, rootVector_def, ← cantorIndicator_cons_false hp0 hp1 [],
    ← cantorIndicator_cons_true hp0 hp1 []]
  exact (cantorIndicator_eq_add_children p []).symm

/-- `W^* φ = b` (`0 < p < 1`). -/
theorem cantorBranchUnitary_symm_rootVector {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (cantorBranchUnitary hp0 hp1).symm (rootVector p) = cantorRootSplitVec p :=
  (cantorBranchUnitary hp0 hp1).symm_apply_eq.mpr
    (cantorBranchUnitary_cantorRootSplitVec hp0 hp1).symm

/-- Rank-one projection `P_b = |b⟩⟨b|` onto `cantorRootSplitVec p` on `L²(μ_p) ⊕ L²(μ_p)`. -/
noncomputable def cantorRootSplitProj (p : ℝ) :
    WithLp 2 (CantorL2 p × CantorL2 p) →L[ℂ] WithLp 2 (CantorL2 p × CantorL2 p) :=
  InnerProductSpace.rankOne ℂ (cantorRootSplitVec p) (cantorRootSplitVec p)

lemma cantorRootSplitProj_def (p : ℝ) :
    cantorRootSplitProj p =
      InnerProductSpace.rankOne ℂ (cantorRootSplitVec p) (cantorRootSplitVec p) := by rfl

@[simp]
lemma cantorRootSplitProj_apply (p : ℝ) (x : WithLp 2 (CantorL2 p × CantorL2 p)) :
    cantorRootSplitProj p x = ⟪cantorRootSplitVec p, x⟫_ℂ • cantorRootSplitVec p := by
  rw [cantorRootSplitProj_def, InnerProductSpace.rankOne_apply]

/-- `cantorRootSplitProj p` is a star projection for `0 ≤ p ≤ 1`. -/
theorem isStarProjection_cantorRootSplitProj {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsStarProjection (cantorRootSplitProj p) :=
  cantorRootSplitProj_def p ▸
    InnerProductSpace.isStarProjection_rankOne_self (norm_cantorRootSplitVec hp0 hp1)

/-- Explicit `2 × 2` block representation of `P_b = cantorRootSplitProj p` for `0 ≤ p ≤ 1`. -/
theorem cantorRootSplitProj_eq_blockOp {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    cantorRootSplitProj p =
      ContinuousLinearMap.blockOp ((p : ℂ) • rootProj p)
        ((Real.sqrt (p * (1 - p)) : ℂ) • rootProj p)
        ((Real.sqrt (p * (1 - p)) : ℂ) • rootProj p)
        (((1 - p : ℝ) : ℂ) • rootProj p) := by
  have hpp : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hp0
  have hqq : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr hp1)
  have hpq : (Real.sqrt p : ℂ) * (Real.sqrt (1 - p) : ℂ) = (Real.sqrt (p * (1 - p)) : ℂ) := by
    exact_mod_cast (Real.sqrt_mul hp0 (1 - p)).symm
  refine ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simp only [WithLp.ofLp_fst, cantorRootSplitProj_apply, ContinuousLinearMap.blockOp_apply,
      WithLp.prod_inner_apply, WithLp.ofLp_snd, cantorRootSplitVec_fst, cantorRootSplitVec_snd,
      inner_smul_left, Complex.conj_ofReal, smul_apply, rootProj_apply, add_smul, WithLp.add_fst,
      WithLp.smul_fst, smul_smul]
    rw [show (Real.sqrt p : ℂ) * ⟪rootVector p, x.fst⟫_ℂ * (Real.sqrt p : ℂ) =
        ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) * ⟪rootVector p, x.fst⟫_ℂ by ring,
      show (Real.sqrt (1 - p) : ℂ) * ⟪rootVector p, x.snd⟫_ℂ * (Real.sqrt p : ℂ) =
        ((Real.sqrt p : ℂ) * (Real.sqrt (1 - p) : ℂ)) * ⟪rootVector p, x.snd⟫_ℂ by ring,
      hpp, hpq]
  · simp only [WithLp.ofLp_snd, cantorRootSplitProj_apply, ContinuousLinearMap.blockOp_apply,
      WithLp.prod_inner_apply, WithLp.ofLp_fst, cantorRootSplitVec_fst, cantorRootSplitVec_snd,
      inner_smul_left, Complex.conj_ofReal, smul_apply, rootProj_apply, add_smul, WithLp.add_snd,
      WithLp.smul_snd, smul_smul]
    rw [show (Real.sqrt p : ℂ) * ⟪rootVector p, x.fst⟫_ℂ * (Real.sqrt (1 - p) : ℂ) =
        ((Real.sqrt p : ℂ) * (Real.sqrt (1 - p) : ℂ)) * ⟪rootVector p, x.fst⟫_ℂ by ring,
      show (Real.sqrt (1 - p) : ℂ) * ⟪rootVector p, x.snd⟫_ℂ * (Real.sqrt (1 - p) : ℂ) =
        ((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) * ⟪rootVector p, x.snd⟫_ℂ by ring,
      hpq, hqq]

/-- Unitary conjugation `W^* P_φ W = P_b` for `0 < p < 1`. -/
theorem cantorBranchUnitary_conj_rootProj {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (cantorBranchUnitary hp0 hp1 :
        WithLp 2 (CantorL2 p × CantorL2 p) →L[ℂ] CantorL2 p).adjoint ∘L rootProj p ∘L
      (cantorBranchUnitary hp0 hp1 :
        WithLp 2 (CantorL2 p × CantorL2 p) →L[ℂ] CantorL2 p) =
      cantorRootSplitProj p := by
  let W : WithLp 2 (CantorL2 p × CantorL2 p) →L[ℂ] CantorL2 p := cantorBranchUnitary hp0 hp1
  have hadj2 : W = W.adjoint.adjoint := (ContinuousLinearMap.adjoint_adjoint W).symm
  change W.adjoint ∘L rootProj p ∘L W = cantorRootSplitProj p
  nth_rw 2 [hadj2]
  rw [rootProj_def, conj_rankOne_eq]
  change InnerProductSpace.rankOne ℂ (W.adjoint (rootVector p)) (W.adjoint (rootVector p)) =
    cantorRootSplitProj p
  rw [show W.adjoint = ((cantorBranchUnitary hp0 hp1).symm :
    CantorL2 p →L[ℂ] WithLp 2 (CantorL2 p × CantorL2 p)) from
    adjoint_cantorBranchUnitary hp0 hp1]
  change InnerProductSpace.rankOne ℂ ((cantorBranchUnitary hp0 hp1).symm (rootVector p))
      ((cantorBranchUnitary hp0 hp1).symm (rootVector p)) = cantorRootSplitProj p
  rw [cantorBranchUnitary_symm_rootVector hp0 hp1, cantorRootSplitProj_def]

/-- Unitary conjugation of `Φ(T)` into diagonal `2 × 2` block form:
`W^* Φ(T) W = diag(p T, (1 - p) T)` for `0 < p < 1`. -/
theorem cantorBranchUnitary_conj_cantorLinearSelfSimilarCLM {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (T : CantorL2 p →L[ℂ] CantorL2 p) :
    (cantorBranchUnitary hp0 hp1 :
        WithLp 2 (CantorL2 p × CantorL2 p) →L[ℂ] CantorL2 p).adjoint ∘L
        cantorLinearSelfSimilarCLM p T ∘L
      (cantorBranchUnitary hp0 hp1 :
        WithLp 2 (CantorL2 p × CantorL2 p) →L[ℂ] CantorL2 p) =
      ContinuousLinearMap.blockOp ((p : ℂ) • T) 0 0 (((1 - p : ℝ) : ℂ) • T) := by
  rw [adjoint_cantorBranchUnitary hp0 hp1]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change (cantorBranchUnitary hp0 hp1).symm
      (cantorLinearSelfSimilarCLM p T (cantorBranchUnitary hp0 hp1 x)) = _
  refine (cantorBranchUnitary hp0 hp1).symm_apply_eq.mpr ?_
  have h00 := DFunLike.congr_fun (cantorBranchOpLeft_adjoint_comp_self hp0 hp1) x.fst
  have h02 := DFunLike.congr_fun
    (cantorBranchOpLeft_adjoint_comp_cantorBranchOpRight hp0 hp1) x.snd
  have h20 := DFunLike.congr_fun
    (cantorBranchOpRight_adjoint_comp_cantorBranchOpLeft hp0 hp1) x.fst
  have h22 := DFunLike.congr_fun (cantorBranchOpRight_adjoint_comp_self hp0 hp1) x.snd
  simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self, zero_apply] at h00 h02 h20 h22
  simp only [cantorBranchUnitary_apply, cantorLinearSelfSimilarCLM_apply,
    cantorLinearSelfSimilarOp_def, add_apply, smul_apply, ContinuousLinearMap.comp_apply, map_add,
    h00, h02, h20, h22, map_zero, smul_zero, add_zero, zero_add, ← map_smul,
    ContinuousLinearMap.blockOp_apply, zero_apply, WithLp.toLp_fst, WithLp.toLp_snd]

/-- Rank-one perturbation block decomposition `W^* K_∞ W = diag(p K_∞, (1 - p) K_∞) + P_b`
for `0 < p < 1`. -/
theorem cantorBranchUnitary_conj_cantorLimitOp_eq_diag_add_proj {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    (cantorBranchUnitary hp0 hp1 :
        WithLp 2 (CantorL2 p × CantorL2 p) →L[ℂ] CantorL2 p).adjoint ∘L cantorLimitOp p ∘L
      (cantorBranchUnitary hp0 hp1 :
        WithLp 2 (CantorL2 p × CantorL2 p) →L[ℂ] CantorL2 p) =
      ContinuousLinearMap.blockOp ((p : ℂ) • cantorLimitOp p) 0 0
          (((1 - p : ℝ) : ℂ) • cantorLimitOp p) +
        cantorRootSplitProj p := by
  conv_lhs => rw [cantorLimitOp_eq_cantorSelfSimilarMap hp0 hp1, cantorSelfSimilarMap_def]
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    cantorBranchUnitary_conj_rootProj hp0 hp1,
    cantorBranchUnitary_conj_cantorLinearSelfSimilarCLM hp0 hp1, add_comm]

/-- Explicit `2 × 2` block form of `W^* K_∞ W` with diagonal blocks
`p K_∞ + p P_φ`, `(1 - p) K_∞ + (1 - p) P_φ` and off-diagonal blocks `√(p (1 - p)) P_φ`
for `0 < p < 1`. -/
theorem cantorBranchUnitary_conj_cantorLimitOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (cantorBranchUnitary hp0 hp1 :
        WithLp 2 (CantorL2 p × CantorL2 p) →L[ℂ] CantorL2 p).adjoint ∘L cantorLimitOp p ∘L
      (cantorBranchUnitary hp0 hp1 :
        WithLp 2 (CantorL2 p × CantorL2 p) →L[ℂ] CantorL2 p) =
      ContinuousLinearMap.blockOp
        ((p : ℂ) • cantorLimitOp p + (p : ℂ) • rootProj p)
        ((Real.sqrt (p * (1 - p)) : ℂ) • rootProj p)
        ((Real.sqrt (p * (1 - p)) : ℂ) • rootProj p)
        (((1 - p : ℝ) : ℂ) • cantorLimitOp p + ((1 - p : ℝ) : ℂ) • rootProj p) := by
  rw [cantorBranchUnitary_conj_cantorLimitOp_eq_diag_add_proj hp0 hp1,
    cantorRootSplitProj_eq_blockOp hp0.le hp1.le, ← ContinuousLinearMap.blockOp_add]
  simp only [zero_add]

end BlockForm

section CompletelyPositiveAndPotential

private lemma smul_sqrt_conj {p : ℝ} {r : ℝ} (hr : 0 ≤ r)
    (U T : CantorL2 p →L[ℂ] CantorL2 p) :
    ((Real.sqrt r : ℂ) • U) ∘L T ∘L ((Real.sqrt r : ℂ) • U).adjoint =
      (r : ℂ) • (U ∘L T ∘L U.adjoint) := by
  rw [map_smulₛₗ, Complex.conj_ofReal, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul, smul_smul,
    show (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) by exact_mod_cast Real.mul_self_sqrt hr]

/-- Kraus decomposition `Φ(T) = V_0 T V_0^* + V_2 T V_2^*` with `V_0 = √p U_0` and
`V_2 = √(1 - p) U_2` for `0 ≤ p ≤ 1`. -/
theorem cantorLinearSelfSimilarCLM_eq_kraus {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (T : CantorL2 p →L[ℂ] CantorL2 p) :
    cantorLinearSelfSimilarCLM p T =
      let V0 : CantorL2 p →L[ℂ] CantorL2 p := (Real.sqrt p : ℂ) • cantorBranchOpLeft p
      let V2 : CantorL2 p →L[ℂ] CantorL2 p := (Real.sqrt (1 - p) : ℂ) • cantorBranchOpRight p
      (V0 ∘L T ∘L V0.adjoint) + (V2 ∘L T ∘L V2.adjoint) := by
  dsimp only
  rw [cantorLinearSelfSimilarCLM_apply, cantorLinearSelfSimilarOp_def,
    smul_sqrt_conj hp0, smul_sqrt_conj (sub_nonneg.mpr hp1)]

/-- The linear self-similarity map `Φ` bundled as a `CompletelyPositiveMap` on
`CantorL2 p →L[ℂ] CantorL2 p` for `0 < p < 1`. -/
noncomputable def cantorLinearSelfSimilarCP {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (CantorL2 p →L[ℂ] CantorL2 p) →CP (CantorL2 p →L[ℂ] CantorL2 p) where
  toLinearMap := (cantorLinearSelfSimilarCLM p).toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    let V0 : CantorL2 p →L[ℂ] CantorL2 p := (Real.sqrt p : ℂ) • cantorBranchOpLeft p
    let V2 : CantorL2 p →L[ℂ] CantorL2 p := (Real.sqrt (1 - p) : ℂ) • cantorBranchOpRight p
    let φ0 := CompletelyPositiveMap.conj V0.adjoint
    let φ2 := CompletelyPositiveMap.conj V2.adjoint
    have hmap : M.map (cantorLinearSelfSimilarCLM p).toLinearMap = M.map φ0 + M.map φ2 := by
      refine CStarMatrix.ext fun i j ↦ ?_
      change cantorLinearSelfSimilarCLM p (M i j) = φ0 (M i j) + φ2 (M i j)
      rw [cantorLinearSelfSimilarCLM_eq_kraus hp0.le hp1.le (M i j)]
      dsimp only [φ0, φ2]
      rw [CompletelyPositiveMap.conj_apply, CompletelyPositiveMap.conj_apply,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]
      rfl
    rw [hmap]
    exact add_nonneg (φ0.map_cstarMatrix_nonneg' k M hM) (φ2.map_cstarMatrix_nonneg' k M hM)

@[simp]
theorem cantorLinearSelfSimilarCP_apply {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (T : CantorL2 p →L[ℂ] CantorL2 p) :
    cantorLinearSelfSimilarCP hp0 hp1 T = cantorLinearSelfSimilarCLM p T := by rfl

@[simp]
theorem cantorLinearSelfSimilarCP_toContinuousLinearMap {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (cantorLinearSelfSimilarCP hp0 hp1).toContinuousLinearMap =
      cantorLinearSelfSimilarCLM p :=
  ContinuousLinearMap.ext fun _ ↦ rfl

/-- Ultraweak continuity (normality) of the linear self-similarity map `Φ` on
`B(L²(μ_p))`. -/
theorem continuous_ultraweak_cantorLinearSelfSimilarCLM (p : ℝ) :
    Continuous
      (fun A : TauCeti.ContinuousLinearMapUltraweak ℂ (CantorL2 p) (CantorL2 p) ↦
        TauCeti.ContinuousLinearMapUltraweak.ofCLM (cantorLinearSelfSimilarCLM p A.toCLM)) := by
  refine TauCeti.ContinuousLinearMapUltraweak.continuous_of_continuous_inner_ampliation_apply
    fun ξ η ↦ ?_
  let U0 := cantorBranchOpLeft p
  let U2 := cantorBranchOpRight p
  have heq : (fun A : TauCeti.ContinuousLinearMapUltraweak ℂ (CantorL2 p) (CantorL2 p) ↦
        ⟪η, lp.ampliation ℕ 2 (cantorLinearSelfSimilarCLM p A.toCLM) ξ⟫_ℂ) =
      fun A ↦
        (p : ℂ) * ⟪lp.ampliation ℕ 2 U0.adjoint η,
            lp.ampliation ℕ 2 A.toCLM (lp.ampliation ℕ 2 U0.adjoint ξ)⟫_ℂ +
          ((1 - p : ℝ) : ℂ) * ⟪lp.ampliation ℕ 2 U2.adjoint η,
            lp.ampliation ℕ 2 A.toCLM (lp.ampliation ℕ 2 U2.adjoint ξ)⟫_ℂ := by
    ext A
    rw [cantorLinearSelfSimilarCLM_apply, cantorLinearSelfSimilarOp_def, map_add, map_smul,
      map_smul, add_apply, smul_apply, smul_apply, inner_add_right, inner_smul_right,
      inner_smul_right, lp.ampliation_comp, lp.ampliation_comp, lp.ampliation_comp,
      lp.ampliation_comp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left (lp.ampliation ℕ 2 U0),
      ← ContinuousLinearMap.adjoint_inner_left (lp.ampliation ℕ 2 U2),
      lp.adjoint_ampliation, lp.adjoint_ampliation]
  rw [heq]
  exact ((continuous_const.mul
    (TauCeti.ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply _ _)).add
    (continuous_const.mul
      (TauCeti.ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply _ _)))

/-- Exact operator norm `‖Φ‖ = max p (1 - p)` on `B(L²(μ_p))` for `0 < p < 1`. -/
theorem norm_cantorLinearSelfSimilarCLM {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ‖cantorLinearSelfSimilarCLM p‖ = cantorMaxBranchParam p := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (cantorMaxBranchParam_nonneg p) fun T ↦ ?_
    rw [norm_cantorLinearSelfSimilarCLM_apply hp0 hp1 T]
  · have hle := (cantorLinearSelfSimilarCLM p).le_opNorm (1 : CantorL2 p →L[ℂ] CantorL2 p)
    rwa [norm_cantorLinearSelfSimilarCLM_apply hp0 hp1 1, norm_one, mul_one, mul_one] at hle

/-- Strict contractivity `‖Φ‖ < 1` of `cantorLinearSelfSimilarCLM p` for `0 < p < 1`. -/
theorem norm_cantorLinearSelfSimilarCLM_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ‖cantorLinearSelfSimilarCLM p‖ < 1 := by
  rw [norm_cantorLinearSelfSimilarCLM hp0 hp1]
  exact cantorMaxBranchParam_lt_one hp0 hp1

/-- `cantorLinearSelfSimilarCP hp0 hp1` is a contractive completely positive map on
`B(L²(μ_p))` (`0 < p < 1`). -/
theorem isContractive_cantorLinearSelfSimilarCP {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (cantorLinearSelfSimilarCP hp0 hp1).IsContractive := by
  rw [CompletelyPositiveMap.isContractive_iff]
  intro T
  rw [cantorLinearSelfSimilarCP_apply, norm_cantorLinearSelfSimilarCLM_apply hp0 hp1 T]
  exact mul_le_of_le_one_left (norm_nonneg T) (cantorMaxBranchParam_lt_one hp0 hp1).le

/-- Finite partial-sum potential expansion `K_m = ∑_{n=0}^m Φ^n(P_φ)` for `0 < p < 1`. -/
theorem cantorFrameOp_eq_sum_pow_cantorLinearSelfSimilarCLM {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) :
    cantorFrameOp p m =
      ∑ n ∈ Finset.range (m + 1), ((cantorLinearSelfSimilarCLM p) ^ n) (rootProj p) := by
  have hzero : ((cantorLinearSelfSimilarCLM p) ^ 0) (rootProj p) = rootProj p := rfl
  induction m with
  | zero =>
    rw [cantorFrameOp_zero_eq_rootProj, Finset.range_one, Finset.sum_singleton, hzero]
  | succ m ih =>
    rw [cantorFrameOp_succ_eq_cantorSelfSimilarMap hp0 hp1 m, cantorSelfSimilarMap_def, ih,
      map_sum, Finset.sum_range_succ' _ (m + 1), hzero, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [pow_succ' (cantorLinearSelfSimilarCLM p) n, mul_apply_eq_comp]

/-- Geometric Neumann series `HasSum (fun n ↦ Φ^n) ((I - Φ)⁻¹)` in the Banach algebra of
continuous linear maps on `B(L²(μ_p))` (`0 < p < 1`). -/
theorem hasSum_pow_cantorLinearSelfSimilarCLM {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasSum (fun n : ℕ ↦ (cantorLinearSelfSimilarCLM p) ^ n)
      (Ring.inverse (1 - cantorLinearSelfSimilarCLM p)) :=
  hasSum_geom_series_inverse (cantorLinearSelfSimilarCLM p)
    (norm_cantorLinearSelfSimilarCLM_lt_one hp0 hp1)

/-- Operator-norm convergent potential expansion `K_∞ = ∑_{n=0}^∞ Φ^n(P_φ)` (`0 < p < 1`). -/
theorem hasSum_pow_cantorLinearSelfSimilarCLM_rootProj {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasSum (fun n : ℕ ↦ ((cantorLinearSelfSimilarCLM p) ^ n) (rootProj p))
      (cantorLimitOp p) := by
  have hsum : HasSum (fun n : ℕ ↦ ((cantorLinearSelfSimilarCLM p) ^ n) (rootProj p))
      (Ring.inverse (1 - cantorLinearSelfSimilarCLM p) (rootProj p)) :=
    (ContinuousLinearMap.apply ℂ (CantorL2 p →L[ℂ] CantorL2 p) (rootProj p)).hasSum
      (hasSum_pow_cantorLinearSelfSimilarCLM hp0 hp1)
  have htend1 :=
    (hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun m ↦
      (cantorFrameOp_eq_sum_pow_cantorLinearSelfSimilarCLM hp0 hp1 m).symm
  have heq := tendsto_nhds_unique htend1 (tendsto_cantorFrameOp_cantorLimitOp hp0 hp1)
  rwa [heq] at hsum

/-- `tsum` potential expansion `K_∞ = ∑' n, Φ^n(P_φ)` for `0 < p < 1`. -/
theorem cantorLimitOp_eq_tsum_pow_cantorLinearSelfSimilarCLM {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    cantorLimitOp p = ∑' n : ℕ, ((cantorLinearSelfSimilarCLM p) ^ n) (rootProj p) :=
  (hasSum_pow_cantorLinearSelfSimilarCLM_rootProj hp0 hp1).tsum_eq.symm

/-- `I - Φ` is an invertible bounded linear operator on `B(L²(μ_p))` for `0 < p < 1`. -/
theorem isUnit_one_sub_cantorLinearSelfSimilarCLM {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsUnit (1 - cantorLinearSelfSimilarCLM p) :=
  ⟨Units.oneSub (cantorLinearSelfSimilarCLM p)
    (norm_cantorLinearSelfSimilarCLM_lt_one hp0 hp1), rfl⟩

/-- Linear fixed-point equation `(I - Φ)(K_∞) = P_φ` for `0 < p < 1`. -/
theorem one_sub_cantorLinearSelfSimilarCLM_cantorLimitOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - cantorLinearSelfSimilarCLM p) (cantorLimitOp p) = rootProj p := by
  rw [sub_apply, one_apply_eq_self]
  have hfp := cantorLimitOp_eq_cantorSelfSimilarMap hp0 hp1
  rw [cantorSelfSimilarMap_def] at hfp
  exact sub_eq_of_eq_add hfp

/-- Neumann resolvent identity `(I - Φ)⁻¹(P_φ) = K_∞` via `Ring.inverse` (`0 < p < 1`). -/
theorem inverse_one_sub_cantorLinearSelfSimilarCLM_rootProj {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    Ring.inverse (1 - cantorLinearSelfSimilarCLM p) (rootProj p) = cantorLimitOp p := by
  have h1 : HasSum (fun n : ℕ ↦ ((cantorLinearSelfSimilarCLM p) ^ n) (rootProj p))
      (Ring.inverse (1 - cantorLinearSelfSimilarCLM p) (rootProj p)) :=
    (ContinuousLinearMap.apply ℂ (CantorL2 p →L[ℂ] CantorL2 p) (rootProj p)).hasSum
      (hasSum_pow_cantorLinearSelfSimilarCLM hp0 hp1)
  exact h1.unique (hasSum_pow_cantorLinearSelfSimilarCLM_rootProj hp0 hp1)

/-- Neumann resolvent identity `K_∞ = (I - Φ)⁻¹(P_φ)` via `Units.oneSub` (`0 < p < 1`). -/
theorem cantorLimitOp_eq_units_oneSub_inv_rootProj {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    cantorLimitOp p =
      (↑(Units.oneSub (cantorLinearSelfSimilarCLM p)
        (norm_cantorLinearSelfSimilarCLM_lt_one hp0 hp1))⁻¹ :
        (CantorL2 p →L[ℂ] CantorL2 p) →L[ℂ] (CantorL2 p →L[ℂ] CantorL2 p)) (rootProj p) := by
  rw [← NormedRing.inverse_one_sub, inverse_one_sub_cantorLinearSelfSimilarCLM_rootProj hp0 hp1]

end CompletelyPositiveAndPotential

end Papers.arxiv_2604_04257
