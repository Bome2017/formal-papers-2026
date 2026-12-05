module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Gabrielov, Dm. Novikov, T. Novikov, B.
   Shapiro, "From 12 to 6: Sharpening the Three-Charge Bound in Maxwell's Problem",
   arXiv:2607.28785, https://arxiv.org/abs/2607.28785. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28785.Defs
public import Papers.arxiv_2607_28785.FourContacts
public import Papers.arxiv_2607_28785.GenericityProofs
public import Papers.arxiv_2607_28785.LocalMultiplicity
public import Papers.arxiv_2607_28785.OvalFourContacts
public import Papers.arxiv_2607_28785.SaddleSeparation
public import Papers.arxiv_2607_28785.TorusBound

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Connected.Basic
import TauCeti.Analysis.Analytic.Inverse

/-!
# Coordinate Equivalence, Rolle--Khovanskii Reductions, and the Generic Planar Bound `6`

This module formalizes the reduction of the normalized planar three-charge equilibrium problem to
the `(f, g)` positive quadrant, the two Rolle--Khovanskii reductions, and the generic planar
equilibrium bound `≤ 6` under standard Lean axioms:

1. **Unconditional positive-quadrant contact bound and noncritical generic density**:
   `positive_quadrant_contact_card_le_four_generic` (`N₄ ≤ 4`, deduced from
   `positive_quadrant_contact_mult_le_four`) and `genericity_dense_noncritical` (Euclidean density
   of generic admissible parameters with `saddleVal θ true true ≠ 0`).
2. **Defining curves `γ₁`, `γ₂` and the second Rolle--Khovanskii step (`N₂ ≤ N₄ ≤ 4`)**:
   `gamma1Pos`, `gamma2Pos`, `XiForm`, periodic Hamiltonian parametrization of every connected
   component of `contactCurveQuad θ true true`, `second_rolle_step_card_le`, and
   `gamma2_contact_card_le_four`.
3. **Two unbounded branches of `γ₂` and the first Rolle--Khovanskii step (`N ≤ 2 + N₂ ≤ 6`)**:
   smooth graph decomposition of `gamma2Pos θ` when `saddleVal θ true true ≠ 0`,
   `first_rolle_step_card_le`, and `generic_planar_fg_bound`.
4. **Planar coordinate bijection and equilibrium bound `≤ 6`**:
   `isEquilibrium_iff_sum_eq_zero`, `normPos`, `normCharge`, `fgOfPoint`, `pointOfFG`,
   `equilibriumEquivGammaInter`, `generic_planar_equilibrium_bound`, and
   `generic_planar_nondeg_equilibrium_bound`.

## Source correspondence

* Section 2 (`\label{sec:reduction}`, `\eqref{eq:fg}`--`\eqref{eq:second-rolle}`,
  `\eqref{eq:new-N4}`--`\eqref{eq:generic-six}`): `fgOfPoint`, `pointOfFG`,
  `equilibriumEquivGammaInter`, `first_rolle_step_card_le`, `second_rolle_step_card_le`,
  `positive_quadrant_contact_card_le_four_generic`, `generic_planar_fg_bound`,
  `generic_planar_equilibrium_bound`, `generic_planar_nondeg_equilibrium_bound`.

## Formalization Notes

None.
-/

public section

open Filter MvPolynomial Set
open scoped NNReal Topology

namespace Papers.arxiv_2607_28785

/-! ### 1. Unconditional positive-quadrant contact bound `N₄ ≤ 4` and noncritical density -/

private theorem map_RPoly_hom {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (θ : ChargeParams K) : (RPoly θ).map φ = RPoly (θ.map φ) := by
  rw [RPoly_def, RPoly_def]
  simp only [map_sub, map_mul, map_neg, map_X, map_sigmaPoly, map_xi3Poly, map_piPoly, map_xi2Poly]
  rw [← pderiv_map, ← pderiv_map, map_QPoly]

private theorem eval_map_ofReal_mvPoly2 (P : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    MvPolynomial.eval (fun i : Fin 2 ↦ ((![z.1, z.2] i : ℝ) : ℂ)) (P.map (algebraMap ℝ ℂ)) =
      ((MvPolynomial.eval ![z.1, z.2] P : ℝ) : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

private theorem eval_QPoly_toComplex_eq_ofReal (θ : ChargeParams ℝ) (z : ℝ × ℝ) :
    MvPolynomial.eval (fun i : Fin 2 ↦ ((![z.1, z.2] i : ℝ) : ℂ)) (QPoly θ.toComplex) =
      ((QEval θ z : ℝ) : ℂ) := by
  rw [ChargeParams.toComplex_def, ← map_QPoly, eval_map_ofReal_mvPoly2, ← QEval_def]

private theorem eval_RPoly_toComplex_eq_ofReal (θ : ChargeParams ℝ) (z : ℝ × ℝ) :
    MvPolynomial.eval (fun i : Fin 2 ↦ ((![z.1, z.2] i : ℝ) : ℂ)) (RPoly θ.toComplex) =
      ((REval θ z : ℝ) : ℂ) := by
  rw [ChargeParams.toComplex_def, ← map_RPoly_hom, eval_map_ofReal_mvPoly2, ← REval_def]

/-- Unconditional positive-quadrant contact cardinality bound: for admissible real parameters `θ`
with `θ.toComplex ∈ genericParams`, any finite set `S_pos` of points in `quadrant true true` where
`QEval θ` and `REval θ` vanish has cardinality at most `4`. -/
theorem positive_quadrant_contact_card_le_four_generic {θ : ChargeParams ℝ}
    (hθ : IsAdmissible θ) (hgen : θ.toComplex ∈ genericParams) (S_pos : Finset (ℝ × ℝ))
    (hS_pos : ∀ z ∈ S_pos, z ∈ quadrant true true ∧ QEval θ z = 0 ∧ REval θ z = 0) :
    S_pos.card ≤ 4 := by
  let emb : ℝ × ℝ → (Fin 2 → ℂ) := fun z i ↦ ((![z.1, z.2] i : ℝ) : ℂ)
  have hS_C : ∀ z ∈ S_pos, z ∈ quadrant true true ∧
      MvPolynomial.eval (emb z) (QPoly θ.toComplex) = 0 ∧
      MvPolynomial.eval (emb z) (RPoly θ.toComplex) = 0 := fun z hz ↦ by
    rcases hS_pos z hz with ⟨hq, hQ, hR⟩
    exact ⟨hq, by rw [eval_QPoly_toComplex_eq_ofReal, hQ, Complex.ofReal_zero],
      by rw [eval_RPoly_toComplex_eq_ofReal, hR, Complex.ofReal_zero]⟩
  have hres_ne := resRHat_ne_zero_of_mem_genericParams hgen
  have hfin_RHat := genericity_G1_RHat hgen
  have h1_le : ∀ z ∈ S_pos, 1 ≤ localMult (QPoly θ.toComplex) (RPoly θ.toComplex) (emb z) := by
    intro z hz
    rcases hS_C z hz with ⟨hq, hQC, hRC⟩
    have hp0 : emb z 0 ≠ 0 :=
      by simpa [emb] using Complex.ofReal_ne_zero.mpr (fst_ne_zero_of_mem_quadrant hq)
    have hp1 : emb z 1 ≠ 0 :=
      by simpa [emb] using Complex.ofReal_ne_zero.mpr (snd_ne_zero_of_mem_quadrant hq)
    have := finiteDimensional_localQuotient_of_torus hres_ne hfin_RHat hp0
    have hfin_R : FiniteDimensional ℂ
        (localQuotient (QPoly θ.toComplex) (RPoly θ.toComplex) (emb z)) :=
      Module.Finite.equiv (localQuotientRPolyEquivRHatPoly θ.toComplex hp0 hp1).symm.toLinearEquiv
    exact localMult_pos_of_isIsolatedCommonZero ⟨hQC, hRC, hfin_R⟩
  exact (Finset.card_eq_sum_ones S_pos).trans_le
    ((Finset.sum_le_sum h1_le).trans
      (positive_quadrant_contact_mult_le_four hθ hgen S_pos hS_C))

private theorem continuous_eval_toComplex_mvPoly5 (P : MvPolynomial (Fin 5) ℂ) :
    Continuous (fun θ : ChargeParams ℝ ↦ MvPolynomial.eval θ.toComplex.toVec P) := by
  have hcoord : ∀ i : Fin 5, Continuous (fun θ : ChargeParams ℝ ↦ θ.toComplex.toVec i) := fun i ↦ by
    have heq : (fun θ : ChargeParams ℝ ↦ θ.toComplex.toVec i) =
        fun θ : ChargeParams ℝ ↦ ((θ.toVec i : ℝ) : ℂ) := by ext θ; fin_cases i <;> rfl
    rw [heq]
    exact Complex.continuous_ofReal.comp
      ((continuous_apply i).comp ChargeParams.homeomorphFin5.continuous)
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (hcoord i)

/-- Euclidean density of noncritical generic admissible parameters: every admissible real parameter
tuple lies in the closure of admissible generic parameters satisfying
`saddleVal θ true true ≠ 0`. -/
theorem genericity_dense_noncritical (θ₀ : ChargeParams ℝ) (hθ₀ : IsAdmissible θ₀) :
    θ₀ ∈ closure {θ : ChargeParams ℝ |
      IsAdmissible θ ∧ θ.toComplex ∈ genericParams ∧ saddleVal θ true true ≠ 0} := by
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨V, hVU, hV_open, hθ₀V⟩ := mem_nhds_iff.mp hU
  obtain ⟨θ₁, hθ₁V, hθ₁_adm, hθ₁_gen⟩ :=
    mem_closure_iff_nhds.mp (genericity_dense θ₀ hθ₀) V (hV_open.mem_nhds hθ₀V)
  by_cases hsad : saddleVal θ₁ true true ≠ 0
  · exact ⟨θ₁, hVU hθ₁V, hθ₁_adm, hθ₁_gen, hsad⟩
  · push Not at hsad
    let θScale : ℝ → ChargeParams ℝ := fun lam ↦ ⟨θ₁.a, θ₁.b, θ₁.zeta1, lam * θ₁.zeta2, θ₁.alpha⟩
    have hcont : Continuous θScale :=
      continuous_induced_rng.mpr (continuous_pi fun i ↦ by
        fin_cases i <;> dsimp [θScale] <;> fun_prop)
    have hscale1 : θScale 1 = θ₁ := by ext <;> simp [θScale]
    have hgen_open : IsOpen {θ : ChargeParams ℝ | θ.toComplex ∈ genericParams} := by
      have heq : {θ : ChargeParams ℝ | θ.toComplex ∈ genericParams} =
          (fun θ : ChargeParams ℝ ↦ MvPolynomial.eval θ.toComplex.toVec witnessPoly) ⁻¹' {0}ᶜ := by
        ext θ; simp [mem_genericParams_iff]
      exact heq ▸ isOpen_compl_singleton.preimage (continuous_eval_toComplex_mvPoly5 witnessPoly)
    have hV_nhds := hcont.continuousAt.preimage_mem_nhds (hV_open.mem_nhds (hscale1.symm ▸ hθ₁V))
    have hG_nhds :=
      hcont.continuousAt.preimage_mem_nhds (hgen_open.mem_nhds (hscale1.symm ▸ hθ₁_gen))
    have hmem_Ioi := Filter.inter_mem
      (nhdsWithin_le_nhds (Filter.inter_mem hV_nhds hG_nhds)) (self_mem_nhdsWithin (s := Set.Ioi 1))
    have : (𝓝[>] (1 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨lam, ⟨hlamV, hlamG⟩, hlam_gt1⟩ := Filter.nonempty_of_mem hmem_Ioi
    have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt1
    refine ⟨θScale lam, hVU hlamV,
      ⟨hθ₁_adm.1, hθ₁_adm.2.1, mul_pos hlam_pos hθ₁_adm.2.2.1, hθ₁_adm.2.2.2⟩, hlamG, ?_⟩
    dsimp only [θScale]
    rw [saddleVal_scale_zeta2 hθ₁_adm hlam_pos true true, hsad, zero_add]
    exact (div_pos (Real.log_pos hlam_gt1) (by linarith [hθ₁_adm.2.2.2])).ne'

/-! ### 2. Defining curves `γ₁`, `γ₂`, `XiForm`, and the second Rolle--Khovanskii step -/

/-- Positive-quadrant curve `γ₁ = {z ∈ ℝ_{>0}² | f^(1 / (α + 1)) * (ξ₂(g) / ξ₁(f, g)) = 1}`. -/
def gamma1Pos (θ : ChargeParams ℝ) : Set (ℝ × ℝ) :=
  {z ∈ quadrant true true |
    z.1 ^ (1 / (θ.alpha + 1)) * (xi2Eval θ z.2 / xi1Eval θ z.1 z.2) = 1}

@[simp, grind =]
theorem mem_gamma1Pos_iff {θ : ChargeParams ℝ} {z : ℝ × ℝ} :
    z ∈ gamma1Pos θ ↔
      z ∈ quadrant true true ∧
        z.1 ^ (1 / (θ.alpha + 1)) * (xi2Eval θ z.2 / xi1Eval θ z.1 z.2) = 1 := Iff.rfl

/-- Positive-quadrant curve
`γ₂ = {z ∈ ℝ_{>0}² | g^(-(1 / (α + 1))) * ξ₂(g) = f^(-(1 / (α + 1))) * ξ₃(f)}`. -/
def gamma2Pos (θ : ChargeParams ℝ) : Set (ℝ × ℝ) :=
  {z ∈ quadrant true true |
    z.2 ^ (-(1 / (θ.alpha + 1))) * xi2Eval θ z.2 =
      z.1 ^ (-(1 / (θ.alpha + 1))) * xi3Eval θ z.1}

@[simp, grind =]
theorem mem_gamma2Pos_iff {θ : ChargeParams ℝ} {z : ℝ × ℝ} :
    z ∈ gamma2Pos θ ↔
      z ∈ quadrant true true ∧
        z.2 ^ (-(1 / (θ.alpha + 1))) * xi2Eval θ z.2 =
          z.1 ^ (-(1 / (θ.alpha + 1))) * xi3Eval θ z.1 := Iff.rfl

/-- Logarithmic defining function
`XiForm θ (f, g) = (1 / (α + 1)) * log f + log ξ₂(g) - log ξ₁(f, g)` for `γ₁` on `ℝ_{>0}²`. -/
noncomputable def XiForm (θ : ChargeParams ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 / (θ.alpha + 1)) * Real.log z.1 + Real.log (xi2Eval θ z.2) - Real.log (xi1Eval θ z.1 z.2)

theorem XiForm_def (θ : ChargeParams ℝ) (z : ℝ × ℝ) :
    XiForm θ z = (1 / (θ.alpha + 1)) * Real.log z.1 + Real.log (xi2Eval θ z.2) -
      Real.log (xi1Eval θ z.1 z.2) := by unfold XiForm; rfl

/-- On `quadrant true true`, `gamma1Pos θ` is the zero locus of `XiForm θ`. -/
theorem mem_gamma1Pos_iff_XiForm_eq_zero {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    {z : ℝ × ℝ} :
    z ∈ gamma1Pos θ ↔ z ∈ quadrant true true ∧ XiForm θ z = 0 := by
  rw [mem_gamma1Pos_iff]
  refine and_congr_right fun hz ↦ ?_
  have hf : 0 < z.1 := mem_quadrantInterval_true.mp hz.1
  have hxi1 : 0 < xi1Eval θ z.1 z.2 := xi1Eval_pos hθ (Or.inl hf.ne')
  have hxi2 : 0 < xi2Eval θ z.2 := xi2Eval_pos hθ z.2
  have hexp : Real.exp (XiForm θ z) =
      z.1 ^ (1 / (θ.alpha + 1)) * (xi2Eval θ z.2 / xi1Eval θ z.1 z.2) := by
    rw [XiForm_def, Real.exp_sub, Real.exp_add, Real.exp_log hxi2, Real.exp_log hxi1,
      mul_comm (1 / (θ.alpha + 1)) (Real.log z.1), ← Real.rpow_def_of_pos hf, mul_div_assoc]
  rw [← hexp, Real.exp_eq_one_iff]

/-- On `quadrant true true`, `gamma2Pos θ` is the zero locus of `PhiForm θ`. -/
theorem mem_gamma2Pos_iff_PhiForm_eq_zero {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    {z : ℝ × ℝ} :
    z ∈ gamma2Pos θ ↔ z ∈ quadrant true true ∧ PhiForm θ z = 0 := by
  rw [mem_gamma2Pos_iff]
  refine and_congr_right fun hz ↦ ?_
  have hf : 0 < z.1 := mem_quadrantInterval_true.mp hz.1
  have hg : 0 < z.2 := mem_quadrantInterval_true.mp hz.2
  have hxi2 : 0 < xi2Eval θ z.2 := xi2Eval_pos hθ z.2
  have hxi3 : 0 < xi3Eval θ z.1 := xi3Eval_pos hθ z.1
  have hexp_u : Real.exp (uFunc θ z.1) = z.1 ^ (-(1 / (θ.alpha + 1))) * xi3Eval θ z.1 := by
    rw [uFunc_def, abs_of_pos hf, Real.exp_add, Real.exp_log hxi3, one_div,
      mul_comm (-(θ.alpha + 1)⁻¹) (Real.log z.1), ← Real.rpow_def_of_pos hf]
  have hexp_s : Real.exp (-sFunc θ z.2) = z.2 ^ (-(1 / (θ.alpha + 1))) * xi2Eval θ z.2 := by
    have hneg : -sFunc θ z.2 = -(θ.alpha + 1)⁻¹ * Real.log |z.2| + Real.log (xi2Eval θ z.2) := by
      rw [sFunc_def]; ring
    rw [hneg, abs_of_pos hg, Real.exp_add, Real.exp_log hxi2, one_div,
      mul_comm (-(θ.alpha + 1)⁻¹) (Real.log z.2), ← Real.rpow_def_of_pos hg]
  rw [← hexp_s, ← hexp_u, Real.exp_injective.eq_iff, PhiForm_def, Phi_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem analyticAt_eval_mvPoly2' (P : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    AnalyticAt ℝ (fun w : ℝ × ℝ ↦ MvPolynomial.eval ![w.1, w.2] P) z := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    fin_cases i
    · exact hp.mul analyticAt_fst
    · exact hp.mul analyticAt_snd

private theorem QGrad_ne_zero_iff' {θ : ChargeParams ℝ} {z : ℝ × ℝ} :
    QGrad θ z ≠ 0 ↔
      MvPolynomial.eval ![z.1, z.2] (pderiv 0 (QPoly θ)) ≠ 0 ∨
        MvPolynomial.eval ![z.1, z.2] (pderiv 1 (QPoly θ)) ≠ 0 := by
  rw [QGrad_def, ne_eq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, not_and_or]

private theorem hamVecField_ne_zero_of_QGrad_ne_zero' {θ : ChargeParams ℝ} {z : ℝ × ℝ}
    (h : QGrad θ z ≠ 0) : hamVecField θ z ≠ 0 := by
  rw [hamVecField_def, ne_eq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero, not_and_or]
  exact (QGrad_ne_zero_iff'.mp h).symm

private theorem ham_flow_unique' {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) {s₁ s₂ : Bool}
    {α β : ℝ → ℝ × ℝ} {t₀ : ℝ}
    (hα : ∀ t, HasDerivAt α (hamVecField θ (α t)) t)
    (hαK : ∀ t, α t ∈ contactCurveQuad θ s₁ s₂)
    (hβ : ∀ t, HasDerivAt β (hamVecField θ (β t)) t)
    (hβK : ∀ t, β t ∈ contactCurveQuad θ s₁ s₂)
    (heq : α t₀ = β t₀) : α = β := by
  obtain ⟨R, hsub⟩ := (isCompact_contactCurveQuad hθ s₁ s₂).isBounded.subset_closedBall (0 : ℝ × ℝ)
  let B := Metric.closedBall (0 : ℝ × ℝ) R
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R).exists_bound_of_continuousOn
    ((contDiff_hamVecField θ).continuous_fderiv (by simp)).continuousOn
  let K_lip : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hlip : LipschitzOnWith K_lip (hamVecField θ) B := by
    refine (convex_closedBall (0 : ℝ × ℝ) R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ (contDiff_hamVecField θ).differentiable (by simp) x) fun x hx ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hC x hx).trans (le_max_left _ _)
  exact ODE_solution_unique_univ (s := fun _ ↦ B) (fun _ ↦ hlip)
    (fun t ↦ ⟨hα t, hsub (hαK t)⟩) (fun t ↦ ⟨hβ t, hsub (hβK t)⟩) heq

private theorem image_Ioo_mem_nhds_of_hasDerivAt_ne_zero' {u : ℝ → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hd : HasDerivAt u c 0) (hcont : Continuous u) {ε : ℝ} (hε : 0 < ε) :
    u '' Set.Ioo (-ε) ε ∈ 𝓝 (u 0) := by
  let v : ℝ → ℝ := fun t ↦ c * u t
  have hdv : HasDerivAt v (c * c) 0 := hd.const_mul c
  have hv_cont : Continuous v := continuous_const.mul hcont
  have hcc : 0 < c * c := mul_self_pos.mpr hc
  have hevR := hdv.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hcc)
  have hevL := hdv.tendsto_slope_zero_left.eventually (Ioi_mem_nhds hcc)
  have hR_nhds : Set.Ioo (0 : ℝ) ε ∈ 𝓝[>] (0 : ℝ) :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hε))
  have hL_nhds : Set.Ioo (-ε) (0 : ℝ) ∈ 𝓝[<] (0 : ℝ) :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr hε))) self_mem_nhdsWithin
  obtain ⟨xR, ⟨hxR0, hxRε⟩, hxR_pos⟩ := ((Filter.eventually_mem_set.mpr hR_nhds).and hevR).exists
  obtain ⟨xL, ⟨hxLε, hxL0⟩, hxL_pos⟩ := ((Filter.eventually_mem_set.mpr hL_nhds).and hevL).exists
  simp only [zero_add, smul_eq_mul] at hxR_pos hxL_pos
  have hvR : v 0 < v xR := by
    have h := mul_pos hxR0 hxR_pos; rw [← mul_assoc, mul_inv_cancel₀ hxR0.ne', one_mul] at h
    linarith
  have hvL : v xL < v 0 := by
    have h := mul_neg_of_neg_of_pos hxL0 hxL_pos
    rw [← mul_assoc, mul_inv_cancel₀ hxL0.ne, one_mul] at h; linarith
  have hnhds : (fun y ↦ c * y) ⁻¹' Set.Ioo (v xL) (v xR) ∈ 𝓝 (u 0) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (Ioo_mem_nhds hvL hvR)
  refine Filter.mem_of_superset hnhds fun y hy ↦ ?_
  have hy_mem : c * y ∈ Set.uIcc (v xL) (v xR) :=
    (Set.uIcc_of_le (hvL.trans hvR).le).symm ▸ ⟨hy.1.le, hy.2.le⟩
  obtain ⟨t, ht, hty⟩ := intermediate_value_uIcc (a := xL) (b := xR) hv_cont.continuousOn hy_mem
  rw [Set.uIcc_of_le (hxL0.trans hxR0).le] at ht
  exact ⟨t, ⟨lt_of_lt_of_le hxLε ht.1, lt_of_le_of_lt ht.2 hxRε⟩, mul_left_cancel₀ hc hty⟩

private theorem local_level_curve_open_nhds' {F : ℝ × ℝ → ℝ} {K : Set (ℝ × ℝ)} {z₀ : ℝ × ℝ}
    (hF_an : AnalyticAt ℝ F z₀) (hF0 : F z₀ = 0)
    (hF_der : deriv (fun y ↦ F (z₀.1, y)) z₀.2 ≠ 0)
    {α : ℝ → ℝ × ℝ} (hα0 : α 0 = z₀) (hα_cont : Continuous α)
    (hFK : ∀ w ∈ K, F w = 0) (hαK : ∀ t, α t ∈ K)
    {c : ℝ} (hc : c ≠ 0) (hd1 : HasDerivAt (fun t ↦ (α t).1) c 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ z₀ ∈ U ∧ U ∩ K ⊆ α '' Set.Ioo (-ε) ε := by
  obtain ⟨ψ, _, _, _, hev_iff⟩ := hF_an.exists_analyticAt_eventually_eq_zero_iff hF0 hF_der
  obtain ⟨V, hV_iff, hV_open, hz₀V⟩ := mem_nhds_iff.mp hev_iff
  obtain ⟨δ₁, hδ₁, hballV⟩ := Metric.mem_nhds_iff.mp
    (hα_cont.continuousAt.preimage_mem_nhds (hV_open.mem_nhds (hα0.symm ▸ hz₀V)))
  obtain ⟨W, hW_sub, hW_open, hW0⟩ := mem_nhds_iff.mp
    (image_Ioo_mem_nhds_of_hasDerivAt_ne_zero' hc hd1 (continuous_fst.comp hα_cont)
      (lt_min hε hδ₁))
  rw [hα0] at hW0
  refine ⟨V ∩ Prod.fst ⁻¹' W, hV_open.inter (hW_open.preimage continuous_fst), ⟨hz₀V, hW0⟩, ?_⟩
  rintro w ⟨⟨hwV, hwW⟩, hwK⟩
  obtain ⟨t, ht, htw⟩ := hW_sub hwW
  dsimp only at htw
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ₁ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨(neg_le_neg (min_le_right ε δ₁)).trans_lt ht.1, ht.2.trans_le (min_le_right ε δ₁)⟩
  have hαt_eq : ψ (α t).1 = (α t).2 := (hV_iff (hballV ht_ball)).mp (hFK (α t) (hαK t))
  have hw_eq : ψ w.1 = w.2 := (hV_iff hwV).mp (hFK w hwK)
  exact ⟨t, ⟨(neg_le_neg (min_le_left ε δ₁)).trans_lt ht.1, ht.2.trans_le (min_le_left ε δ₁)⟩,
    Prod.ext htw (by rw [← hαt_eq, htw, hw_eq])⟩

private theorem local_ham_flow_open_nhds' {θ : ChargeParams ℝ} {s₁ s₂ : Bool}
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ contactCurveQuad θ s₁ s₂) (hgrad : QGrad θ z₀ ≠ 0)
    {α : ℝ → ℝ × ℝ} (hα0 : α 0 = z₀) (hα : ∀ t, HasDerivAt α (hamVecField θ (α t)) t)
    (hαK : ∀ t, α t ∈ contactCurveQuad θ s₁ s₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ z₀ ∈ U ∧
      U ∩ contactCurveQuad θ s₁ s₂ ⊆ α '' Set.Ioo (-ε) ε := by
  have hQ_an : ∀ z : ℝ × ℝ, AnalyticAt ℝ (QEval θ) z := fun z ↦ by
    rw [funext (QEval_def θ)]; exact analyticAt_eval_mvPoly2' (QPoly θ) z
  have hα_cont : Continuous α := continuous_iff_continuousAt.mpr fun t ↦ (hα t).continuousAt
  rcases QGrad_ne_zero_iff'.mp hgrad with hQf | hQg
  · have hQS_der : deriv (fun f ↦ QEval θ (f, z₀.2)) z₀.1 ≠ 0 := by
      have hp : HasDerivAt (fun f : ℝ ↦ (f, z₀.2)) (1, 0) z₀.1 :=
        (hasDerivAt_id z₀.1).prodMk (hasDerivAt_const z₀.1 z₀.2)
      rw [funext fun f ↦ QEval_def θ (f, z₀.2), (hasDerivAt_eval_mvPoly2 (QPoly θ) hp).deriv]
      simpa using hQf
    have hd2 : HasDerivAt (fun t ↦ (α t).2)
        (MvPolynomial.eval ![z₀.1, z₀.2] (pderiv 0 (QPoly θ))) 0 := by
      have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := α 0)).comp_hasDerivAt 0 (hα 0)
      rwa [hα0, hamVecField_def] at hd
    obtain ⟨U₀, hU₀_open, hz₀U₀, hU₀_sub⟩ :=
      local_level_curve_open_nhds' (F := fun w ↦ QEval θ (w.2, w.1))
        (K := {w : ℝ × ℝ | (w.2, w.1) ∈ contactCurveQuad θ s₁ s₂})
        (z₀ := (z₀.2, z₀.1)) (α := fun t ↦ ((α t).2, (α t).1))
        ((hQ_an z₀).comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl)
        (mem_contactCurveQuad_iff.mp hz₀).2 hQS_der (by simp [hα0])
        ((continuous_snd.comp hα_cont).prodMk (continuous_fst.comp hα_cont))
        (fun w hw ↦ (mem_contactCurveQuad_iff.mp hw).2) hαK hQf hd2 hε
    refine ⟨Prod.swap ⁻¹' U₀, hU₀_open.preimage continuous_swap, hz₀U₀, fun w ⟨hwU, hwK⟩ ↦ ?_⟩
    obtain ⟨t, ht, htw⟩ := hU₀_sub ⟨hwU, hwK⟩
    exact ⟨t, ht, Prod.ext (congr_arg Prod.snd htw) (congr_arg Prod.fst htw)⟩
  · have hQ_der : deriv (fun g ↦ QEval θ (z₀.1, g)) z₀.2 ≠ 0 := by
      have hp : HasDerivAt (fun g : ℝ ↦ (z₀.1, g)) (0, 1) z₀.2 :=
        (hasDerivAt_const z₀.2 z₀.1).prodMk (hasDerivAt_id z₀.2)
      rw [funext fun g ↦ QEval_def θ (z₀.1, g), (hasDerivAt_eval_mvPoly2 (QPoly θ) hp).deriv]
      simpa using hQg
    have hd1 : HasDerivAt (fun t ↦ (α t).1)
        (-MvPolynomial.eval ![z₀.1, z₀.2] (pderiv 1 (QPoly θ))) 0 := by
      have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := α 0)).comp_hasDerivAt 0 (hα 0)
      rwa [hα0, hamVecField_def] at hd
    exact local_level_curve_open_nhds' (hQ_an z₀) (mem_contactCurveQuad_iff.mp hz₀).2 hQ_der
      hα0 hα_cont (fun w hw ↦ (mem_contactCurveQuad_iff.mp hw).2) hαK
      (neg_ne_zero.mpr hQg) hd1 hε

private theorem periodic_range_eq_image_Ico' {α : Type*} {f : ℝ → α} {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic f T) :
    Set.range f = f '' Set.Ico 0 T := by
  refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
  rintro _ ⟨t, rfl⟩
  let k : ℤ := Int.floor (t / T)
  let s : ℝ := t - k * T
  have hk_le : (k : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
  have hk_lt : t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
  refine ⟨s, ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩, ?_⟩
  exact ((show s + k * T = t by dsimp [s]; ring) ▸ hper.int_mul k s).symm

private theorem exists_periodic_component_param {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    {s₁ s₂ : Bool} (hreg : ∀ z ∈ contactCurveQuad θ s₁ s₂, QGrad θ z ≠ 0)
    {p : ℝ × ℝ} (hpK : p ∈ contactCurveQuad θ s₁ s₂) :
    ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ γ 0 = p ∧
      (∀ t, HasDerivAt γ (hamVecField θ (γ t)) t) ∧
      (∀ t, γ t ∈ contactCurveQuad θ s₁ s₂) ∧
      Function.Periodic γ T ∧ Set.InjOn γ (Set.Ico 0 T) ∧
      Set.range γ = connectedComponentIn (contactCurveQuad θ s₁ s₂) p := by
  let K := contactCurveQuad θ s₁ s₂
  obtain ⟨γ, hγ0, hγ, hγK, _⟩ := exists_global_ham_flow hθ hpK
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt
  have hγ_shift (c t : ℝ) : HasDerivAt (fun s ↦ γ (s + c)) (hamVecField θ (γ (t + c))) t := by
    simpa [Function.comp_def] using (hγ (t + c)).scomp t ((hasDerivAt_id t).add_const c)
  have hchart : ∀ z : K, ∃ (α : ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)), α 0 = z.1 ∧
      (∀ t, HasDerivAt α (hamVecField θ (α t)) t) ∧ (∀ t, α t ∈ K) ∧
      IsOpen U ∧ z.1 ∈ U ∧ U ∩ K ⊆ α '' Set.Ioo (-(1 / 3 : ℝ)) (1 / 3) := fun z ↦ by
    obtain ⟨α, hα0, hα, hαK, _⟩ := exists_global_ham_flow hθ z.2
    obtain ⟨U, hU_open, hzU, hU_sub⟩ := local_ham_flow_open_nhds' z.2 (hreg z.1 z.2)
      hα0 hα hαK (by norm_num : (0 : ℝ) < 1 / 3)
    exact ⟨α, U, hα0, hα, hαK, hU_open, hzU, hU_sub⟩
  choose α U hα0 hα hαK hU_open hzU hU_sub using hchart
  obtain ⟨F, hF_cov⟩ := (isCompact_contactCurveQuad hθ s₁ s₂).elim_finite_subcover U
    (fun z ↦ hU_open z) (fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hzU ⟨w, hw⟩⟩)
  have hex_idx : ∀ n : ℕ, ∃ z : F, γ n ∈ U z.1 := fun n ↦ by
    obtain ⟨z, hzF, hzn⟩ := Set.mem_iUnion₂.mp (hF_cov (hγK n)); exact ⟨⟨z, hzF⟩, hzn⟩
  choose idx hidx using hex_idx
  obtain ⟨m₀, n₀, hne_mn, heq_idx⟩ := Finite.exists_ne_map_eq_of_infinite idx
  have hex_lt : ∃ m n : ℕ, m < n ∧ ∃ z : K, γ m ∈ U z ∧ γ n ∈ U z := by
    rcases lt_trichotomy m₀ n₀ with hlt | rfl | hgt
    · exact ⟨m₀, n₀, hlt, (idx m₀).1, hidx m₀, congr_arg Subtype.val heq_idx ▸ hidx n₀⟩
    · exact absurd rfl hne_mn
    · exact ⟨n₀, m₀, hgt, (idx m₀).1, congr_arg Subtype.val heq_idx ▸ hidx n₀, hidx m₀⟩
  obtain ⟨m, n, hmn, z, hγm_U, hγn_U⟩ := hex_lt
  obtain ⟨τ₁, hτ₁, hα_τ₁⟩ := hU_sub z ⟨hγm_U, hγK m⟩
  obtain ⟨τ₂, hτ₂, hα_τ₂⟩ := hU_sub z ⟨hγn_U, hγK n⟩
  have hshift_eq : (fun t ↦ γ (t + m)) = fun t ↦ α z (t + τ₁) :=
    ham_flow_unique' hθ (t₀ := 0) (hγ_shift m) (fun t ↦ hγK (t + m))
      (fun t ↦ by
        simpa [Function.comp_def] using (hα z (t + τ₁)).scomp t ((hasDerivAt_id t).add_const _))
      (fun t ↦ hαK z (t + τ₁)) (by simpa using hα_τ₁.symm)
  let t_hit : ℝ := (τ₂ - τ₁) + m
  have hγ_hit : γ t_hit = γ n := by
    have hval := congr_fun hshift_eq (τ₂ - τ₁); dsimp [t_hit]; rw [hval, sub_add_cancel, hα_τ₂]
  let T₁ : ℝ := (n : ℝ) - t_hit
  have hmn_real : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
  have hT₁_pos : 0 < T₁ := by dsimp [T₁, t_hit]; linarith [hτ₁.1, hτ₁.2, hτ₂.1, hτ₂.2]
  have hper₁ : ∀ t, γ (t + T₁) = γ t :=
    congr_fun <| ham_flow_unique' hθ (t₀ := t_hit) (hγ_shift T₁) (fun t ↦ hγK (t + T₁)) hγ hγK
      (by rw [show t_hit + T₁ = (n : ℝ) by dsimp [T₁]; ring, hγ_hit])
  have hv0_ne := hamVecField_ne_zero_of_QGrad_ne_zero' (hreg p hpK)
  have hslope0 : Tendsto (fun τ : ℝ ↦ τ⁻¹ • (γ (0 + τ) - γ 0)) (𝓝[≠] 0)
      (𝓝 (hamVecField θ p)) := hγ0 ▸ (hγ 0).tendsto_slope_zero
  obtain ⟨δ₀, hδ₀, hball_ne⟩ := Metric.mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hslope0.eventually (isOpen_ne.mem_nhds hv0_ne)))
  let δ := min (δ₀ / 2) T₁
  have hS_comp : IsCompact {τ ∈ Set.Icc δ T₁ | γ τ = p} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (isClosed_eq hγ_cont continuous_const))
      (fun _ h ↦ h.1)
  obtain ⟨T, ⟨⟨hδT, hTT₁⟩, hγT⟩, hT_min⟩ :=
    hS_comp.exists_isMinOn ⟨T₁, ⟨min_le_right _ _, le_rfl⟩, by simpa [hγ0] using hper₁ 0⟩
      continuous_id.continuousOn
  have hT_pos : 0 < T := (lt_min (half_pos hδ₀) hT₁_pos).trans_le hδT
  have hper : Function.Periodic γ T :=
    congr_fun <| ham_flow_unique' hθ (t₀ := 0) (hγ_shift T) (fun t ↦ hγK (t + T)) hγ hγK
      (by simpa [hγ0] using hγT)
  have hno_ret : ∀ τ ∈ Set.Ioo 0 T, γ τ ≠ p := fun τ hτ hγτ ↦ by
    rcases lt_or_ge τ δ with hltδ | hgeδ
    · have hτ_ball : τ ∈ Metric.ball (0 : ℝ) δ₀ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hτ.1]
        linarith [min_le_left (δ₀ / 2) T₁]
      have hne_slope := hball_ne hτ_ball hτ.1.ne'
      simp [zero_add, hγτ, hγ0] at hne_slope
    · exact absurd (hT_min ⟨⟨hgeδ, hτ.2.le.trans hTT₁⟩, hγτ⟩) (not_le.mpr hτ.2)
  have hlt_imp {a b : ℝ} (ha : a ∈ Set.Ico 0 T) (hb : b ∈ Set.Ico 0 T) (hab : a < b) :
      γ a ≠ γ b := fun heq_ab ↦ by
    have hret := congr_fun (ham_flow_unique' hθ (t₀ := 0) (hγ_shift b) (fun s ↦ hγK (s + b))
      (hγ_shift a) (fun s ↦ hγK (s + a)) (by simpa using heq_ab.symm)) (-a)
    rw [show -a + b = b - a by ring, neg_add_cancel, hγ0] at hret
    exact hno_ret (b - a) ⟨sub_pos.mpr hab, by linarith [ha.1, hb.2]⟩ hret
  have hinj : Set.InjOn γ (Set.Ico 0 T) := fun t₁ ht₁ t₂ ht₂ heq12 ↦ by
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact absurd heq12 (hlt_imp ht₁ ht₂ hlt)
    · rfl
    · exact absurd heq12.symm (hlt_imp ht₂ ht₁ hgt)
  have hrange_Icc : Set.range γ = γ '' Set.Icc 0 T :=
    Set.Subset.antisymm ((periodic_range_eq_image_Ico' hT_pos hper).trans_subset
      (Set.image_mono Set.Ico_subset_Icc_self)) (Set.image_subset_range _ _)
  have hR_closed : IsClosed (Set.range γ) := (hrange_Icc ▸ isCompact_Icc.image hγ_cont).isClosed
  have hR_sub_O : Set.range γ ⊆ connectedComponentIn K p :=
    (isConnected_range hγ_cont).isPreconnected.subset_connectedComponentIn
      ⟨0, hγ0⟩ (Set.range_subset_iff.mpr hγK)
  have hO_sub_R : connectedComponentIn K p ⊆ Set.range γ := fun q hqO ↦ by
    by_contra hq_not
    let Ut : ℝ → Set (ℝ × ℝ) := fun t ↦ U ⟨γ t, hγK t⟩
    have hcov : connectedComponentIn K p ⊆ (⋃ t : ℝ, Ut t) ∪ (Set.range γ)ᶜ := fun x _ ↦ by
      by_cases hxR : x ∈ Set.range γ
      · obtain ⟨t, rfl⟩ := hxR; exact Or.inl (Set.mem_iUnion.mpr ⟨t, hzU ⟨γ t, hγK t⟩⟩)
      · exact Or.inr hxR
    obtain ⟨x, hxO, hxW, hx_not⟩ :=
      (isConnected_connectedComponentIn_iff.mpr hpK).isPreconnected
        (⋃ t : ℝ, Ut t) (Set.range γ)ᶜ (isOpen_iUnion fun t ↦ hU_open ⟨γ t, hγK t⟩)
        hR_closed.isOpen_compl hcov
        ⟨p, mem_connectedComponentIn hpK,
          Set.mem_iUnion.mpr ⟨0, hγ0 ▸ hzU ⟨γ 0, hγK 0⟩⟩⟩ ⟨q, hqO, hq_not⟩
    obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp hxW
    obtain ⟨s, _, hs⟩ := hU_sub ⟨γ t, hγK t⟩ ⟨hxt, connectedComponentIn_subset K p hxO⟩
    have heq_α := ham_flow_unique' hθ (t₀ := 0) (hα ⟨γ t, hγK t⟩) (hαK ⟨γ t, hγK t⟩)
      (hγ_shift t) (fun τ ↦ hγK (τ + t)) (by simp [hα0])
    exact hx_not ⟨s + t, (congr_fun heq_α s).symm.trans hs⟩
  exact ⟨γ, T, hT_pos, hγ0, hγ, hγK, hper, hinj, Set.Subset.antisymm hR_sub_O hO_sub_R⟩

private theorem differentiable_PhiForm_comp_ham {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    {s₁ s₂ : Bool} {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (hamVecField θ (γ t)) t)
    (hq : ∀ t, γ t ∈ quadrant s₁ s₂) :
    Differentiable ℝ (fun s ↦ PhiForm θ (γ s)) := fun t ↦ by
  have hu := (analyticOnNhd_uFunc hθ s₁ _ (hq t).1).differentiableAt.hasDerivAt
  have hs := (analyticOnNhd_sFunc hθ s₂ _ (hq t).2).differentiableAt.hasDerivAt
  have hγ1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t)
  have hγ2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t)
  exact ((hu.comp t hγ1).add (hs.comp t hγ2)).differentiableAt

private theorem card_le_contacts_on_periodic_oval {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    {γ : ℝ → ℝ × ℝ} {T : ℝ} (hT : 0 < T)
    (hγ : ∀ t, HasDerivAt γ (hamVecField θ (γ t)) t)
    (hγK : ∀ t, γ t ∈ contactCurveQuad θ true true)
    (hper : Function.Periodic γ T) (hinj : Set.InjOn γ (Set.Ico 0 T))
    (W₁ : Finset (ℝ × ℝ)) (hpW₁ : γ 0 ∈ W₁)
    (hW₁ : ∀ z ∈ W₁, z ∈ Set.range γ ∧ PhiForm θ z = 0) :
    ∃ S₁ : Finset (ℝ × ℝ),
      (∀ z ∈ S₁, z ∈ Set.range γ ∧ REval θ z = 0) ∧ W₁.card ≤ S₁.card := by
  classical
  have hrange := periodic_range_eq_image_Ico' hT hper
  have hex_τ : ∀ z : ℝ × ℝ, z ∈ W₁ → ∃ t ∈ Set.Ico 0 T, γ t = z := fun z hz ↦ by
    have hmem := (hW₁ z hz).1; rwa [hrange] at hmem
  let τ : ℝ × ℝ → ℝ := fun z ↦ if hz : z ∈ W₁ then Classical.choose (hex_τ z hz) else 0
  have hτ_spec : ∀ z ∈ W₁, τ z ∈ Set.Ico 0 T ∧ γ (τ z) = z := fun z hz ↦ by
    simp only [τ, hz, ↓reduceDIte]; exact Classical.choose_spec (hex_τ z hz)
  have hτ_inj : Set.InjOn τ (↑W₁ : Set (ℝ × ℝ)) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    rw [← (hτ_spec z₁ hz₁).2, ← (hτ_spec z₂ hz₂).2, heq]
  let A : Finset ℝ := W₁.image τ
  have hA_card : A.card = W₁.card := Finset.card_image_of_injOn hτ_inj
  have hr : 0 < A.card := hA_card ▸ Finset.card_pos.mpr ⟨γ 0, hpW₁⟩
  set r := A.card
  let e : Fin r ↪o ℝ := A.orderEmbOfFin rfl
  have he_mem : ∀ i : Fin r, e i ∈ Set.Ico 0 T ∧ PhiForm θ (γ (e i)) = 0 := fun i ↦ by
    obtain ⟨z, hzW, hez⟩ := Finset.mem_image.mp (A.orderEmbOfFin_mem rfl i)
    exact hez ▸ ⟨(hτ_spec z hzW).1, (hτ_spec z hzW).2.symm ▸ (hW₁ z hzW).2⟩
  have himg_eq : Finset.univ.image e = A := Finset.eq_of_subset_of_card_le
    (fun _ hx ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact A.orderEmbOfFin_mem rfl i)
    (by rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin])
  have h0A : (0 : ℝ) ∈ A :=
    hinj (hτ_spec (γ 0) hpW₁).1 ⟨le_rfl, hT⟩ (hτ_spec (γ 0) hpW₁).2 ▸
      Finset.mem_image_of_mem τ hpW₁
  obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp (himg_eq.symm ▸ h0A)
  have he0 : e ⟨0, hr⟩ = 0 :=
    le_antisymm (hi₀ ▸ e.monotone (Nat.zero_le i₀.1)) (he_mem ⟨0, hr⟩).1.1
  let s : ℕ → ℝ := fun k ↦ if hk : k < r then e ⟨k, hk⟩ else T
  have hs_fin : ∀ j : Fin r, s j.1 = e j := fun j ↦ by simp [s, j.2]
  have hs_lt : ∀ j : Fin r, s j.1 < s (j.1 + 1) := fun j ↦ by
    rw [hs_fin j]; dsimp only [s]
    split_ifs with hj1
    · exact e.strictMono (Nat.lt_succ_self j.1)
    · exact (he_mem j).1.2
  have hs_phi : ∀ j : Fin r,
      PhiForm θ (γ (s j.1)) = 0 ∧ PhiForm θ (γ (s (j.1 + 1))) = 0 := fun j ↦ by
    rw [hs_fin j]
    refine ⟨(he_mem j).2, ?_⟩
    dsimp only [s]
    split_ifs with hj1
    · exact (he_mem ⟨j.1 + 1, hj1⟩).2
    · rw [← zero_add T, hper 0]; exact he0 ▸ (he_mem ⟨0, hr⟩).2
  have hdiff_phi :=
    differentiable_PhiForm_comp_ham hθ hγ (fun t ↦ (mem_contactCurveQuad_iff.mp (hγK t)).1)
  have hex_u : ∀ j : Fin r,
      ∃ u ∈ Set.Ioo (s j.1) (s (j.1 + 1)), deriv (fun t ↦ PhiForm θ (γ t)) u = 0 := fun j ↦
    exists_deriv_eq_zero (hs_lt j) hdiff_phi.continuous.continuousOn
      ((hs_phi j).1.trans (hs_phi j).2.symm)
  choose u hu_mem hu_der using hex_u
  have hu_Ico : ∀ j : Fin r, u j ∈ Set.Ico 0 T := fun j ↦ by
    have h1 : 0 ≤ u j := ((hs_fin j ▸ (he_mem j).1.1)).trans (hu_mem j).1.le
    have h2 : s (j.1 + 1) ≤ T := by
      dsimp only [s]; split_ifs with hj1
      · exact (he_mem ⟨j.1 + 1, hj1⟩).1.2.le
      · exact le_rfl
    exact ⟨h1, (hu_mem j).2.trans_le h2⟩
  have hu_strict : StrictMono u := fun i j hij ↦ by
    have hi1 : i.1 + 1 ≤ j.1 := hij
    have hi1_lt : i.1 + 1 < r := lt_of_le_of_lt hi1 j.2
    have hsi_le : s (i.1 + 1) ≤ s j.1 := by
      rw [hs_fin j]; simp only [s, hi1_lt, ↓reduceDIte]; exact e.monotone hi1
    exact ((hu_mem i).2.trans_le hsi_le).trans (hu_mem j).1
  let fPt : Fin r → ℝ × ℝ := fun j ↦ γ (u j)
  have hfPt_inj : Function.Injective fPt := fun i j hij ↦
    hu_strict.injective (hinj (hu_Ico i) (hu_Ico j) hij)
  refine ⟨Finset.univ.image fPt, fun z hzS ↦ ?_, ?_⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzS
    exact ⟨⟨u j, rfl⟩, by
      dsimp only [fPt]
      rw [R_on_ham_flow hθ hγ (fun t ↦ (mem_contactCurveQuad_iff.mp (hγK t)).1) (u j),
        hu_der j, mul_zero]⟩
  · rw [Finset.card_image_of_injective _ hfPt_inj, Finset.card_fin, ← hA_card]

/-- **Second Rolle--Khovanskii Step (`N₂ ≤ N₄`)**:
For admissible real parameters `θ` with `θ.toComplex ∈ genericParams`, for every finite set `W` of
points in `gamma2Pos θ ∩ contactCurveQuad θ true true`, there exists a finite set `S_pos` of points
in `contactCurveQuad θ true true` where `REval θ` vanishes with `W.card ≤ S_pos.card`. -/
theorem second_rolle_step_card_le {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    (hgen : θ.toComplex ∈ genericParams) (W : Finset (ℝ × ℝ))
    (hW : ∀ z ∈ W, z ∈ gamma2Pos θ ∧ z ∈ contactCurveQuad θ true true) :
    ∃ S_pos : Finset (ℝ × ℝ),
      (∀ z ∈ S_pos, z ∈ contactCurveQuad θ true true ∧ REval θ z = 0) ∧
      W.card ≤ S_pos.card := by
  classical
  let K := contactCurveQuad θ true true
  have hreg : ∀ z ∈ K, QGrad θ z ≠ 0 := fun z hz ↦
    genericity_G2 hθ hgen
      ⟨fst_ne_zero_of_mem_quadrant (mem_contactCurveQuad_iff.mp hz).1,
        snd_ne_zero_of_mem_quadrant (mem_contactCurveQuad_iff.mp hz).1⟩
      (mem_contactCurveQuad_iff.mp hz).2
  suffices ∀ (n : ℕ) (W' : Finset (ℝ × ℝ)), W'.card = n →
      (∀ z ∈ W', z ∈ K ∧ PhiForm θ z = 0) →
      ∃ S : Finset (ℝ × ℝ),
        (∀ z ∈ S, (∃ q ∈ W', z ∈ connectedComponentIn K q) ∧ REval θ z = 0) ∧
        W'.card ≤ S.card by
    have hW' : ∀ z ∈ W, z ∈ K ∧ PhiForm θ z = 0 := fun z hz ↦
      ⟨(hW z hz).2, ((mem_gamma2Pos_iff_PhiForm_eq_zero hθ).mp (hW z hz).1).2⟩
    obtain ⟨S, hS, hle⟩ := this W.card W rfl hW'
    refine ⟨S, fun z hz ↦ ?_, hle⟩
    obtain ⟨⟨q, _, hzq⟩, hR⟩ := hS z hz
    exact ⟨connectedComponentIn_subset K q hzq, hR⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W' hcard hW'
    rcases W'.eq_empty_or_nonempty with rfl | ⟨p, hpW'⟩
    · exact ⟨∅, by simp, le_rfl⟩
    have hpK : p ∈ K := (hW' p hpW').1
    obtain ⟨γ, T, hT, hγ0, hγ, hγK, hper, hinj, hrange_comp⟩ :=
      exists_periodic_component_param hθ hreg hpK
    let O := connectedComponentIn K p
    let W₁ := W'.filter (fun z ↦ z ∈ O)
    let W₂ := W'.filter (fun z ↦ z ∉ O)
    have hpO : p ∈ O := mem_connectedComponentIn hpK
    have hW₂_lt : W₂.card < n :=
      hcard ▸ Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨p, hpW', by simp [hpO]⟩)
    have hW₁_range : ∀ z ∈ W₁, z ∈ Set.range γ ∧ PhiForm θ z = 0 := fun z hz ↦ by
      obtain ⟨hzW, hzO⟩ := Finset.mem_filter.mp hz
      exact ⟨by rwa [hrange_comp], (hW' z hzW).2⟩
    obtain ⟨S₁, hS₁, hle₁⟩ := card_le_contacts_on_periodic_oval hθ hT hγ hγK hper hinj W₁
      (hγ0.symm ▸ Finset.mem_filter.mpr ⟨hpW', hpO⟩) hW₁_range
    obtain ⟨S₂, hS₂, hle₂⟩ :=
      ih W₂.card hW₂_lt W₂ rfl fun z hz ↦ hW' z (Finset.mem_of_mem_filter z hz)
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
      have hzO : z ∈ O := by have hzr := (hS₁ z hz1).1; rwa [hrange_comp] at hzr
      obtain ⟨⟨q, hqW₂, hzq⟩, _⟩ := hS₂ z hz2
      obtain ⟨hqW', hq_notO⟩ := Finset.mem_filter.mp hqW₂
      have heq_comp : connectedComponentIn K q = O :=
        (connectedComponentIn_eq hzq).trans (connectedComponentIn_eq hzO).symm
      exact hq_notO (heq_comp ▸ mem_connectedComponentIn (hW' q hqW').1)
    refine ⟨S₁ ∪ S₂, fun z hz ↦ ?_, ?_⟩
    · rcases Finset.mem_union.mp hz with hz1 | hz2
      · have hzO : z ∈ O := by have hzr := (hS₁ z hz1).1; rwa [hrange_comp] at hzr
        exact ⟨⟨p, hpW', hzO⟩, (hS₁ z hz1).2⟩
      · obtain ⟨⟨q, hqW₂, hzq⟩, hR⟩ := hS₂ z hz2
        exact ⟨⟨q, Finset.mem_of_mem_filter q hqW₂, hzq⟩, hR⟩
    · rw [(Finset.card_filter_add_card_filter_not (fun z ↦ z ∈ O)).symm,
        Finset.card_union_of_disjoint hdisj]
      exact add_le_add hle₁ hle₂

/-- For admissible generic real parameters `θ`, `gamma2Pos θ ∩ contactCurveQuad θ true true` has at
most `4` points (`N₂ ≤ 4`). -/
theorem gamma2_contact_card_le_four {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    (hgen : θ.toComplex ∈ genericParams) (W : Finset (ℝ × ℝ))
    (hW : ∀ z ∈ W, z ∈ gamma2Pos θ ∧ z ∈ contactCurveQuad θ true true) :
    W.card ≤ 4 := by
  obtain ⟨S_pos, hS_pos, hle⟩ := second_rolle_step_card_le hθ hgen W hW
  refine hle.trans (positive_quadrant_contact_card_le_four_generic hθ hgen S_pos fun z hz ↦ ?_)
  obtain ⟨hzK, hR⟩ := hS_pos z hz
  obtain ⟨hzq, hQ⟩ := mem_contactCurveQuad_iff.mp hzK
  exact ⟨hzq, hQ, hR⟩

/-! ### 3. Two unbounded branches of `γ₂` and the first Rolle--Khovanskii step -/

private theorem hasDerivAt_XiForm_comp {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    {c : ℝ → ℝ × ℝ} {t : ℝ} {v : ℝ × ℝ} (hc : HasDerivAt c v t)
    (hq : c t ∈ quadrant true true) :
    HasDerivAt (fun τ ↦ XiForm θ (c τ))
      ((1 / (θ.alpha + 1)) * (v.1 / (c t).1) +
        (MvPolynomial.eval ![(c t).1, (c t).2] (pderiv 0 (xi2Poly θ)) * v.1 +
          MvPolynomial.eval ![(c t).1, (c t).2] (pderiv 1 (xi2Poly θ)) * v.2) /
          xi2Eval θ (c t).2 -
        (MvPolynomial.eval ![(c t).1, (c t).2] (pderiv 0 (xi1Poly θ)) * v.1 +
          MvPolynomial.eval ![(c t).1, (c t).2] (pderiv 1 (xi1Poly θ)) * v.2) /
          xi1Eval θ (c t).1 (c t).2) t := by
  have hf : 0 < (c t).1 := mem_quadrantInterval_true.mp hq.1
  have hxi1 : 0 < xi1Eval θ (c t).1 (c t).2 := xi1Eval_pos hθ (Or.inl hf.ne')
  have hxi2 : 0 < xi2Eval θ (c t).2 := xi2Eval_pos hθ (c t).2
  have hc1 : HasDerivAt (fun τ ↦ (c τ).1) v.1 t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := c t)).comp_hasDerivAt t hc
  have hlog1 := (hc1.log hf.ne').const_mul (1 / (θ.alpha + 1))
  have hd_xi2 : HasDerivAt (fun τ ↦ xi2Eval θ (c τ).2)
      (MvPolynomial.eval ![(c t).1, (c t).2] (pderiv 0 (xi2Poly θ)) * v.1 +
        MvPolynomial.eval ![(c t).1, (c t).2] (pderiv 1 (xi2Poly θ)) * v.2) t := by
    rw [funext fun τ ↦ (eval_xi2Poly θ (c τ).1 (c τ).2).symm]
    exact hasDerivAt_eval_mvPoly2 (xi2Poly θ) hc
  have hd_xi1 : HasDerivAt (fun τ ↦ xi1Eval θ (c τ).1 (c τ).2)
      (MvPolynomial.eval ![(c t).1, (c t).2] (pderiv 0 (xi1Poly θ)) * v.1 +
        MvPolynomial.eval ![(c t).1, (c t).2] (pderiv 1 (xi1Poly θ)) * v.2) t := by
    rw [funext fun τ ↦ (eval_xi1Poly θ (c τ).1 (c τ).2).symm]
    exact hasDerivAt_eval_mvPoly2 (xi1Poly θ) hc
  exact ((hlog1.add (hd_xi2.log hxi2.ne')).sub (hd_xi1.log hxi1.ne')).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ (XiForm_def θ (c τ)).symm)

private theorem pderiv_zero_xi2Poly_eq_zero (θ : ChargeParams ℝ) :
    pderiv 0 (xi2Poly θ) = 0 := by
  rw [xi2Poly_def]; simp [pderiv_X]

private theorem QEval_eq_zero_of_deriv_XiForm_eq_zero {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    {c : ℝ → ℝ × ℝ} {t : ℝ} {v : ℝ × ℝ} (hc : HasDerivAt c v t)
    (hq : c t ∈ quadrant true true) (hv_ne : v.1 ≠ 0 ∨ v.2 ≠ 0)
    (hphi_der : PForm θ (c t).1 * v.1 + SForm θ (c t).2 * v.2 = 0)
    (hxi_der : deriv (fun τ ↦ XiForm θ (c τ)) t = 0) :
    QEval θ (c t) = 0 := by
  set f := (c t).1
  set g := (c t).2
  have hf : 0 < f := mem_quadrantInterval_true.mp hq.1
  have hg : 0 < g := mem_quadrantInterval_true.mp hq.2
  have hα : 0 < θ.alpha + 1 := by linarith [hθ.2.2.2]
  have hxi1 : 0 < xi1Eval θ f g := xi1Eval_pos hθ (Or.inl hf.ne')
  have hxi2 : 0 < xi2Eval θ g := xi2Eval_pos hθ g
  have hxi3 : 0 < xi3Eval θ f := xi3Eval_pos hθ f
  have hrel : g * xi2Eval θ g * piEval θ f * v.1 = f * xi3Eval θ f * sigmaEval θ g * v.2 := by
    have hp := hphi_der
    rw [PForm_eq_piEval hθ f hf.ne', SForm_eq_sigmaEval hθ g hg.ne'] at hp
    have hα_ne := hα.ne'; have hf_ne := hf.ne'; have hg_ne := hg.ne'
    have hxi2_ne := hxi2.ne'; have hxi3_ne := hxi3.ne'
    have hp_clear :
        (piEval θ f * v.1 * (g * xi2Eval θ g) - sigmaEval θ g * v.2 * (f * xi3Eval θ f)) /
          ((θ.alpha + 1) * f * xi3Eval θ f * g * xi2Eval θ g) = 0 := by
      convert hp using 1; field_simp; ring
    linarith [(div_eq_zero_iff.mp hp_clear).resolve_right (by positivity)]
  have hd_eq := (hasDerivAt_XiForm_comp hθ hc hq).deriv
  rw [hxi_der, pderiv_zero_xi2Poly_eq_zero, map_zero, zero_mul, zero_add] at hd_eq
  set xi1_f := MvPolynomial.eval ![f, g] (pderiv 0 (xi1Poly θ))
  set xi1_g := MvPolynomial.eval ![f, g] (pderiv 1 (xi1Poly θ))
  set xi2_g := MvPolynomial.eval ![f, g] (pderiv 1 (xi2Poly θ))
  have hxi_clear :
      (xi1Eval θ f g - (θ.alpha + 1) * f * xi1_f) * xi2Eval θ g * v.1 +
        (θ.alpha + 1) * f * (xi2_g * xi1Eval θ f g - xi2Eval θ g * xi1_g) * v.2 = 0 := by
    have hα_ne := hα.ne'; have hf_ne := hf.ne'
    have hxi1_ne := hxi1.ne'; have hxi2_ne := hxi2.ne'
    have hdiv :
        ((xi1Eval θ f g - (θ.alpha + 1) * f * xi1_f) * xi2Eval θ g * v.1 +
          (θ.alpha + 1) * f * (xi2_g * xi1Eval θ f g - xi2Eval θ g * xi1_g) * v.2) /
          ((θ.alpha + 1) * f * xi1Eval θ f g * xi2Eval θ g) = 0 := by
      convert hd_eq.symm using 1
      change _ = 1 / (θ.alpha + 1) * (v.1 / f) + xi2_g * v.2 / xi2Eval θ g -
        (xi1_f * v.1 + xi1_g * v.2) / xi1Eval θ f g
      field_simp; ring
    exact (div_eq_zero_iff.mp hdiv).resolve_right (by positivity)
  have hQ_exp : QEval θ (c t) =
      (xi1Eval θ f g - (θ.alpha + 1) * f * xi1_f) * (-sigmaEval θ g) * xi3Eval θ f -
        (θ.alpha + 1) * (xi2_g * xi1Eval θ f g - xi2Eval θ g * xi1_g) * g * piEval θ f := by
    rw [QEval_def, QPoly_def]; simp [f, g, xi1_f, xi1_g, xi2_g]
  rcases hv_ne with hv1 | hv2
  · have hmul : QEval θ (c t) * xi2Eval θ g * v.1 = 0 := by
      rw [hQ_exp]
      linear_combination
        (-sigmaEval θ g * xi3Eval θ f) * hxi_clear -
          (θ.alpha + 1) * (xi2_g * xi1Eval θ f g - xi2Eval θ g * xi1_g) * hrel
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hv1)).resolve_right hxi2.ne'
  · have hmul : QEval θ (c t) * f * v.2 = 0 := by
      rw [hQ_exp]
      linear_combination
        -(g * piEval θ f) * hxi_clear +
          (xi1Eval θ f g - (θ.alpha + 1) * f * xi1_f) * hrel
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hv2)).resolve_right hf.ne'

private theorem continuousAt_of_strictMonoOn_inv {I : Set ℝ} (hI_open : IsOpen I)
    {F : ℝ → ℝ} (hmono : StrictMonoOn F I) {g H : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hmem : ∀ t > 0, g t ∈ I ∧ F (g t) = H t) (hH : ContinuousAt H t₀) :
    ContinuousAt g t₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hI_open (g t₀) (hmem t₀ ht₀).1
  let δ := min (r / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (half_pos hε)
  have hdr : δ ≤ r / 2 := min_le_left _ _
  have hδε : δ ≤ ε / 2 := min_le_right _ _
  have hL_in : g t₀ - δ ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
  have hR_in : g t₀ + δ ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
  have hFL : F (g t₀ - δ) < H t₀ := (hmem t₀ ht₀).2 ▸ hmono hL_in (hmem t₀ ht₀).1 (by linarith)
  have hFR : H t₀ < F (g t₀ + δ) := (hmem t₀ ht₀).2 ▸ hmono (hmem t₀ ht₀).1 hR_in (by linarith)
  obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hH.preimage_mem_nhds (Ioo_mem_nhds hFL hFR)) (Ioi_mem_nhds ht₀))
  refine ⟨η, hη, fun t ht ↦ ?_⟩
  obtain ⟨⟨hHt_gt, hHt_lt⟩, ht_pos⟩ := hη_sub ht
  obtain ⟨hgt_I, hFgt⟩ := hmem t ht_pos
  rw [← hFgt] at hHt_gt hHt_lt
  have hgt_gt : g t₀ - δ < g t := by
    by_contra hle; exact absurd (hmono.monotoneOn hgt_I hL_in (not_lt.mp hle)) (not_le.mpr hHt_gt)
  have hgt_lt : g t < g t₀ + δ := by
    by_contra hge; exact absurd (hmono.monotoneOn hR_in hgt_I (not_lt.mp hge)) (not_le.mpr hHt_lt)
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private theorem oneHill_two_branches {φ φ' ψ ψ' : ℝ → ℝ} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hφ_der : ∀ x > 0, HasDerivAt φ (φ' x) x) (hφ_mono : StrictMonoOn φ (Set.Ioo 0 x₀))
    (hφ_anti : StrictAntiOn φ (Set.Ioi x₀)) (hφ'_ne : ∀ x > 0, x ≠ x₀ → φ' x ≠ 0)
    (hψ_der : ∀ t > 0, HasDerivAt ψ (ψ' t) t) (hψ_lt : ∀ t > 0, ψ t < φ x₀)
    (hexL : ∀ y, ∃ xL ∈ Set.Ioo 0 x₀, φ xL < y) (hexR : ∀ y, ∃ xR ∈ Set.Ioi x₀, φ xR < y) :
    ∃ b₁ b₂ : ℝ → ℝ,
      (∀ t > 0, b₁ t ∈ Set.Ioo 0 x₀ ∧ φ (b₁ t) = ψ t ∧ HasDerivAt b₁ (ψ' t / φ' (b₁ t)) t) ∧
      (∀ t > 0, b₂ t ∈ Set.Ioi x₀ ∧ φ (b₂ t) = ψ t ∧ HasDerivAt b₂ (ψ' t / φ' (b₂ t)) t) ∧
      (∀ t > 0, ∀ x > 0, φ x = ψ t → (x < x₀ → x = b₁ t) ∧ (¬ x < x₀ → x = b₂ t)) := by
  have hφ_cont : ContinuousOn φ (Set.Ioi 0) :=
    fun x hx ↦ (hφ_der x hx).continuousAt.continuousWithinAt
  have h1 : ∀ t > 0, ∃ x ∈ Set.Ioo 0 x₀, φ x = ψ t := fun t ht ↦ by
    obtain ⟨xL, ⟨hxL0, hxLx₀⟩, hxL_lt⟩ := hexL (ψ t)
    obtain ⟨x, ⟨hx_ge, hx_le⟩, hφx⟩ := intermediate_value_Icc hxLx₀.le
      (hφ_cont.mono fun u hu ↦ hxL0.trans_le hu.1) ⟨hxL_lt.le, (hψ_lt t ht).le⟩
    exact ⟨x, ⟨hxL0.trans_le hx_ge,
      lt_of_le_of_ne hx_le (by rintro rfl; exact (hψ_lt t ht).ne' hφx)⟩, hφx⟩
  have h2 : ∀ t > 0, ∃ x ∈ Set.Ioi x₀, φ x = ψ t := fun t ht ↦ by
    obtain ⟨xR, hxRx₀, hxR_lt⟩ := hexR (ψ t)
    obtain ⟨x, ⟨hx_ge, _⟩, hφx⟩ := intermediate_value_Icc' hxRx₀.le
      (hφ_cont.mono fun u hu ↦ hx₀.trans_le hu.1) ⟨hxR_lt.le, (hψ_lt t ht).le⟩
    exact ⟨x, lt_of_le_of_ne hx_ge (by rintro rfl; exact (hψ_lt t ht).ne' hφx), hφx⟩
  let b₁ : ℝ → ℝ := fun t ↦ if ht : 0 < t then Classical.choose (h1 t ht) else x₀
  let b₂ : ℝ → ℝ := fun t ↦ if ht : 0 < t then Classical.choose (h2 t ht) else x₀
  have hb₁ : ∀ t > 0, b₁ t ∈ Set.Ioo 0 x₀ ∧ φ (b₁ t) = ψ t := fun t ht ↦ by
    simp only [b₁, ht, ↓reduceDIte]; exact Classical.choose_spec (h1 t ht)
  have hb₂ : ∀ t > 0, b₂ t ∈ Set.Ioi x₀ ∧ φ (b₂ t) = ψ t := fun t ht ↦ by
    simp only [b₂, ht, ↓reduceDIte]; exact Classical.choose_spec (h2 t ht)
  have hb₁_der : ∀ t > 0, HasDerivAt b₁ (ψ' t / φ' (b₁ t)) t := fun t ht ↦ by
    have hcont := continuousAt_of_strictMonoOn_inv isOpen_Ioo hφ_mono ht hb₁
      (hψ_der t ht).continuousAt
    exact HasDerivAt.of_comp_left hcont (hφ_der (b₁ t) (hb₁ t ht).1.1) (hψ_der t ht)
      (hφ'_ne (b₁ t) (hb₁ t ht).1.1 (hb₁ t ht).1.2.ne)
      (Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ (hb₁ s hs).2)
  have hb₂_der : ∀ t > 0, HasDerivAt b₂ (ψ' t / φ' (b₂ t)) t := fun t ht ↦ by
    have hcont := continuousAt_of_strictMonoOn_inv isOpen_Ioi hφ_anti.neg ht
      (fun s hs ↦ ⟨(hb₂ s hs).1, neg_inj.mpr (hb₂ s hs).2⟩) (hψ_der t ht).neg.continuousAt
    exact HasDerivAt.of_comp_left hcont (hφ_der (b₂ t) (hx₀.trans (hb₂ t ht).1)) (hψ_der t ht)
      (hφ'_ne (b₂ t) (hx₀.trans (hb₂ t ht).1) (hb₂ t ht).1.ne')
      (Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ (hb₂ s hs).2)
  refine ⟨b₁, b₂,
    fun t ht ↦ ⟨(hb₁ t ht).1, (hb₁ t ht).2, hb₁_der t ht⟩,
    fun t ht ↦ ⟨(hb₂ t ht).1, (hb₂ t ht).2, hb₂_der t ht⟩,
    fun t ht x hx hφx ↦ ⟨fun hlt ↦ hφ_mono.injOn ⟨hx, hlt⟩ (hb₁ t ht).1
      (hφx.trans (hb₁ t ht).2.symm), fun hge ↦ ?_⟩⟩
  have hgt : x₀ < x := lt_of_le_of_ne (not_lt.mp hge) (by rintro rfl; exact (hψ_lt t ht).ne' hφx)
  exact hφ_anti.injOn hgt (hb₂ t ht).1 (hφx.trans (hb₂ t ht).2.symm)

private theorem card_le_succ_deriv_zeros_Ioi {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    {c : ℝ → ℝ × ℝ} (hc_inj : Set.InjOn c (Set.Ioi 0))
    (hc_gamma2 : ∀ t > 0, c t ∈ gamma2Pos θ)
    (hc_diff : ∀ t > 0, DifferentiableAt ℝ (fun τ ↦ XiForm θ (c τ)) t)
    (hc_crit : ∀ t > 0, deriv (fun τ ↦ XiForm θ (c τ)) t = 0 → QEval θ (c t) = 0)
    (S₀ : Finset (ℝ × ℝ)) (hS₀ : ∀ z ∈ S₀, z ∈ c '' Set.Ioi 0 ∧ z ∈ gamma1Pos θ) :
    ∃ W₀ : Finset (ℝ × ℝ),
      (∀ z ∈ W₀, z ∈ c '' Set.Ioi 0 ∧ z ∈ gamma2Pos θ ∧ z ∈ contactCurveQuad θ true true) ∧
      S₀.card ≤ 1 + W₀.card := by
  classical
  by_cases hle1 : S₀.card ≤ 1
  · exact ⟨∅, by simp, by omega⟩
  push Not at hle1
  have hex_τ : ∀ z : ℝ × ℝ, z ∈ S₀ → ∃ t ∈ Set.Ioi 0, c t = z := fun z hz ↦ (hS₀ z hz).1
  let τ : ℝ × ℝ → ℝ := fun z ↦ if hz : z ∈ S₀ then Classical.choose (hex_τ z hz) else 0
  have hτ_spec : ∀ z ∈ S₀, 0 < τ z ∧ c (τ z) = z := fun z hz ↦ by
    simp only [τ, hz, ↓reduceDIte]; exact Classical.choose_spec (hex_τ z hz)
  have hτ_inj : Set.InjOn τ (↑S₀ : Set (ℝ × ℝ)) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    rw [← (hτ_spec z₁ hz₁).2, ← (hτ_spec z₂ hz₂).2, heq]
  let A : Finset ℝ := S₀.image τ
  have hA_card : A.card = S₀.card := Finset.card_image_of_injOn hτ_inj
  set m := A.card
  have hm2 : 2 ≤ m := hA_card ▸ hle1
  let e : Fin m ↪o ℝ := A.orderEmbOfFin rfl
  have he_mem : ∀ i : Fin m, 0 < e i ∧ XiForm θ (c (e i)) = 0 := fun i ↦ by
    obtain ⟨z, hzS, hez⟩ := Finset.mem_image.mp (A.orderEmbOfFin_mem rfl i)
    exact hez ▸ ⟨(hτ_spec z hzS).1,
      (hτ_spec z hzS).2.symm ▸ ((mem_gamma1Pos_iff_XiForm_eq_zero hθ).mp (hS₀ z hzS).2).2⟩
  have hex_mid : ∀ j : Fin (m - 1),
      ∃ u ∈ Set.Ioo (e ⟨j.1, by omega⟩) (e ⟨j.1 + 1, by omega⟩),
        deriv (fun t ↦ XiForm θ (c t)) u = 0 := fun j ↦ by
    have hab : e ⟨j.1, by omega⟩ < e ⟨j.1 + 1, by omega⟩ := e.strictMono (Nat.lt_succ_self j.1)
    have ha_pos : 0 < e ⟨j.1, by omega⟩ := (he_mem ⟨j.1, by omega⟩).1
    exact exists_deriv_eq_zero hab
      (fun t ht ↦ (hc_diff t (ha_pos.trans_le ht.1)).continuousAt.continuousWithinAt)
      ((he_mem ⟨j.1, by omega⟩).2.trans (he_mem ⟨j.1 + 1, by omega⟩).2.symm)
  choose u hu_mem hu_der using hex_mid
  have hu_pos : ∀ j : Fin (m - 1), 0 < u j :=
    fun j ↦ ((he_mem ⟨j.1, by omega⟩).1).trans (hu_mem j).1
  have hu_strict : StrictMono u := fun x y hxy ↦
    ((hu_mem x).2.trans_le (e.monotone hxy)).trans (hu_mem y).1
  let fPt : Fin (m - 1) → ℝ × ℝ := fun j ↦ c (u j)
  have hfPt_inj : Function.Injective fPt := fun i j hij ↦
    hu_strict.injective (hc_inj (hu_pos i) (hu_pos j) hij)
  refine ⟨Finset.univ.image fPt, fun z hzW ↦ ?_, ?_⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzW
    have hj_pos := hu_pos j
    have hj_g2 := hc_gamma2 (u j) hj_pos
    exact ⟨⟨u j, hj_pos, rfl⟩, hj_g2, mem_contactCurveQuad_iff.mpr
      ⟨(mem_gamma2Pos_iff.mp hj_g2).1, hc_crit (u j) hj_pos (hu_der j)⟩⟩
  · rw [Finset.card_image_of_injective _ hfPt_inj, Finset.card_fin, ← hA_card]; omega

private theorem first_rolle_of_two_branches {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    (c₁ c₂ : ℝ → ℝ × ℝ) (P : ℝ × ℝ → Prop)
    (hbr₁ : Set.InjOn c₁ (Set.Ioi 0) ∧ (∀ t > 0, c₁ t ∈ gamma2Pos θ) ∧
      (∀ t > 0, DifferentiableAt ℝ (fun τ ↦ XiForm θ (c₁ τ)) t) ∧
      (∀ t > 0, deriv (fun τ ↦ XiForm θ (c₁ τ)) t = 0 → QEval θ (c₁ t) = 0))
    (hbr₂ : Set.InjOn c₂ (Set.Ioi 0) ∧ (∀ t > 0, c₂ t ∈ gamma2Pos θ) ∧
      (∀ t > 0, DifferentiableAt ℝ (fun τ ↦ XiForm θ (c₂ τ)) t) ∧
      (∀ t > 0, deriv (fun τ ↦ XiForm θ (c₂ τ)) t = 0 → QEval θ (c₂ t) = 0))
    (hP₁ : ∀ t > 0, P (c₁ t)) (hP₂ : ∀ t > 0, ¬ P (c₂ t))
    (hcov : ∀ z ∈ gamma2Pos θ, (P z → z ∈ c₁ '' Set.Ioi 0) ∧ (¬ P z → z ∈ c₂ '' Set.Ioi 0))
    (S : Finset (ℝ × ℝ)) (hS : ∀ z ∈ S, z ∈ gamma1Pos θ ∧ z ∈ gamma2Pos θ) :
    ∃ W : Finset (ℝ × ℝ),
      (∀ z ∈ W, z ∈ gamma2Pos θ ∧ z ∈ contactCurveQuad θ true true) ∧ S.card ≤ 2 + W.card := by
  classical
  let S₁ := S.filter P
  let S₂ := S.filter (fun z ↦ ¬ P z)
  obtain ⟨W₁, hW₁, hle₁⟩ := card_le_succ_deriv_zeros_Ioi hθ hbr₁.1 hbr₁.2.1 hbr₁.2.2.1 hbr₁.2.2.2
    S₁ fun z hz ↦ by
      obtain ⟨hzS, hPz⟩ := Finset.mem_filter.mp hz
      exact ⟨(hcov z (hS z hzS).2).1 hPz, (hS z hzS).1⟩
  obtain ⟨W₂, hW₂, hle₂⟩ := card_le_succ_deriv_zeros_Ioi hθ hbr₂.1 hbr₂.2.1 hbr₂.2.2.1 hbr₂.2.2.2
    S₂ fun z hz ↦ by
      obtain ⟨hzS, hnPz⟩ := Finset.mem_filter.mp hz
      exact ⟨(hcov z (hS z hzS).2).2 hnPz, (hS z hzS).1⟩
  have hdisj : Disjoint W₁ W₂ := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
    obtain ⟨⟨t₁, ht₁, rfl⟩, _⟩ := hW₁ z hz1
    obtain ⟨⟨t₂, ht₂, heq⟩, _⟩ := hW₂ (c₁ t₁) hz2
    exact hP₂ t₂ ht₂ (heq ▸ hP₁ t₁ ht₁)
  refine ⟨W₁ ∪ W₂, fun z hz ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp hz with hz1 | hz2
    · exact (hW₁ z hz1).2
    · exact (hW₂ z hz2).2
  · have hpart : S.card = S₁.card + S₂.card := (Finset.card_filter_add_card_filter_not P).symm
    rw [hpart, Finset.card_union_of_disjoint hdisj]; omega

private theorem hasDerivAt_uFunc_pos {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    {f : ℝ} (hf : 0 < f) : HasDerivAt (uFunc θ) (PForm θ f) f :=
  deriv_uFunc_eq hθ true f (mem_quadrantInterval_true.mpr hf) ▸
    (analyticOnNhd_uFunc hθ true f (mem_quadrantInterval_true.mpr hf)).differentiableAt.hasDerivAt

private theorem hasDerivAt_sFunc_pos {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    {g : ℝ} (hg : 0 < g) : HasDerivAt (sFunc θ) (SForm θ g) g :=
  deriv_sFunc_eq hθ true g (mem_quadrantInterval_true.mpr hg) ▸
    (analyticOnNhd_sFunc hθ true g (mem_quadrantInterval_true.mpr hg)).differentiableAt.hasDerivAt

private theorem SForm_ne_zero_of_ne_saddleG {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    {g : ℝ} (hg : 0 < g) (hne : g ≠ saddleG θ true) : SForm θ g ≠ 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (SForm_pos_of_lt hθ true g (mem_quadrantInterval_true.mpr hg) hlt).ne'
  · exact (SForm_neg_of_gt hθ true g (mem_quadrantInterval_true.mpr hg) hgt).ne

private theorem PForm_ne_zero_of_ne_saddleF {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    {f : ℝ} (hf : 0 < f) (hne : f ≠ saddleF θ true) : PForm θ f ≠ 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (PForm_neg_of_lt hθ true f (mem_quadrantInterval_true.mpr hf) hlt).ne
  · exact (PForm_pos_of_gt hθ true f (mem_quadrantInterval_true.mpr hf) hgt).ne'

private theorem graph_branch_props {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    {c v : ℝ → ℝ × ℝ} (hc_inj : Set.InjOn c (Set.Ioi 0))
    (hc_quad : ∀ t > 0, c t ∈ quadrant true true)
    (hc_phi : ∀ t > 0, PhiForm θ (c t) = 0)
    (hc_der : ∀ t > 0, HasDerivAt c (v t) t)
    (hv_ne : ∀ t > 0, (v t).1 ≠ 0 ∨ (v t).2 ≠ 0) :
    Set.InjOn c (Set.Ioi 0) ∧ (∀ t > 0, c t ∈ gamma2Pos θ) ∧
      (∀ t > 0, DifferentiableAt ℝ (fun τ ↦ XiForm θ (c τ)) t) ∧
      (∀ t > 0, deriv (fun τ ↦ XiForm θ (c τ)) t = 0 → QEval θ (c t) = 0) := by
  refine ⟨hc_inj,
    fun t ht ↦ (mem_gamma2Pos_iff_PhiForm_eq_zero hθ).mpr ⟨hc_quad t ht, hc_phi t ht⟩,
    fun t ht ↦ (hasDerivAt_XiForm_comp hθ (hc_der t ht) (hc_quad t ht)).differentiableAt,
    fun t ht hxi ↦ ?_⟩
  have hq := hc_quad t ht
  have hc1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := c t)).comp_hasDerivAt t (hc_der t ht)
  have hc2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := c t)).comp_hasDerivAt t (hc_der t ht)
  have hu := (hasDerivAt_uFunc_pos hθ (mem_quadrantInterval_true.mp hq.1)).comp t hc1
  have hs := (hasDerivAt_sFunc_pos hθ (mem_quadrantInterval_true.mp hq.2)).comp t hc2
  have hphi_chain : HasDerivAt (fun τ ↦ PhiForm θ (c τ))
      (PForm θ (c t).1 * (v t).1 + SForm θ (c t).2 * (v t).2) t :=
    (hu.add hs).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
      simp only [Function.comp_def, Pi.add_apply, PhiForm_def, Phi_def])
  have hphi_zero : HasDerivAt (fun τ ↦ PhiForm θ (c τ)) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds ht) fun s hs_pos ↦ hc_phi s hs_pos)
  exact QEval_eq_zero_of_deriv_XiForm_eq_zero hθ (hc_der t ht) hq (hv_ne t ht)
    (hphi_chain.unique hphi_zero) hxi

/-- **First Rolle--Khovanskii Step (`N ≤ 2 + N₂`)**:
For admissible real parameters `θ` with `saddleVal θ true true ≠ 0`, for every finite set `S` of
points in `gamma1Pos θ ∩ gamma2Pos θ`, there exists a finite set `W` of points in
`gamma2Pos θ ∩ contactCurveQuad θ true true` with `S.card ≤ 2 + W.card`. -/
theorem first_rolle_step_card_le {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    (hsad : saddleVal θ true true ≠ 0) (S : Finset (ℝ × ℝ))
    (hS : ∀ z ∈ S, z ∈ gamma1Pos θ ∧ z ∈ gamma2Pos θ) :
    ∃ W : Finset (ℝ × ℝ),
      (∀ z ∈ W, z ∈ gamma2Pos θ ∧ z ∈ contactCurveQuad θ true true) ∧ S.card ≤ 2 + W.card := by
  rcases lt_or_gt_of_ne hsad with hneg | hpos
  · let f₀ := saddleF θ true
    have hf₀ : 0 < f₀ := mem_quadrantInterval_true.mp (saddleF_mem_quadrantInterval hθ true)
    obtain ⟨f₁, f₂, hf₁, hf₂, huniq⟩ := oneHill_two_branches hf₀
      (φ := fun x ↦ -uFunc θ x) (φ' := fun x ↦ -PForm θ x) (ψ := sFunc θ) (ψ' := SForm θ)
      (fun x hx ↦ (hasDerivAt_uFunc_pos hθ hx).neg)
      (StrictAntiOn.neg ((strictAntiOn_uFunc hθ true).mono fun x hx ↦
        ⟨mem_quadrantInterval_true.mpr hx.1, hx.2.le⟩))
      (StrictMonoOn.neg ((strictMonoOn_uFunc hθ true).mono fun x hx ↦
        ⟨mem_quadrantInterval_true.mpr (hf₀.trans hx), hx.le⟩))
      (fun x hx hne ↦ neg_ne_zero.mpr (PForm_ne_zero_of_ne_saddleF hθ hx hne))
      (fun g hg ↦ hasDerivAt_sFunc_pos hθ hg)
      (fun g hg ↦ by
        have := sFunc_le_saddleG hθ true (mem_quadrantInterval_true.mpr hg)
        rw [saddleVal_def, Phi_def] at hneg; linarith)
      (fun y ↦ by
        obtain ⟨x, hx1, hx2, hx3⟩ := exists_lt_saddleF_gt hθ true (-y)
        exact ⟨x, ⟨mem_quadrantInterval_true.mp hx1, hx2⟩, by linarith⟩)
      (fun y ↦ by
        obtain ⟨x, _, hx2, hx3⟩ := exists_gt_saddleF_gt hθ true (-y)
        exact ⟨x, hx2, by linarith⟩)
    have hbr (fb : ℝ → ℝ) (hpos_fb : ∀ g > 0, 0 < fb g)
        (heq_fb : ∀ g > 0, -uFunc θ (fb g) = sFunc θ g)
        (hder_fb : ∀ g > 0, HasDerivAt fb (SForm θ g / (-PForm θ (fb g))) g) :=
      graph_branch_props hθ (c := fun g ↦ (fb g, g))
        (v := fun g ↦ (SForm θ g / (-PForm θ (fb g)), 1))
        (fun _ _ _ _ h ↦ congr_arg Prod.snd h)
        (fun g hg ↦ ⟨mem_quadrantInterval_true.mpr (hpos_fb g hg),
          mem_quadrantInterval_true.mpr hg⟩)
        (fun g hg ↦ by rw [PhiForm_def, Phi_def]; linarith [heq_fb g hg])
        (fun g hg ↦ (hder_fb g hg).prodMk (hasDerivAt_id g)) (fun _ _ ↦ Or.inr one_ne_zero)
    exact first_rolle_of_two_branches hθ (fun g ↦ (f₁ g, g)) (fun g ↦ (f₂ g, g))
      (fun z ↦ z.1 < f₀)
      (hbr f₁ (fun g hg ↦ (hf₁ g hg).1.1) (fun g hg ↦ (hf₁ g hg).2.1) (fun g hg ↦ (hf₁ g hg).2.2))
      (hbr f₂ (fun g hg ↦ hf₀.trans (hf₂ g hg).1) (fun g hg ↦ (hf₂ g hg).2.1)
        (fun g hg ↦ (hf₂ g hg).2.2))
      (fun g hg ↦ (hf₁ g hg).1.2) (fun g hg ↦ not_lt.mpr (hf₂ g hg).1.le)
      (fun z hz ↦ by
        obtain ⟨hzq, hphi⟩ := (mem_gamma2Pos_iff_PhiForm_eq_zero hθ).mp hz
        have hg_pos := mem_quadrantInterval_true.mp hzq.2
        obtain ⟨hL, hR⟩ := huniq z.2 hg_pos z.1 (mem_quadrantInterval_true.mp hzq.1)
          (by rw [PhiForm_def, Phi_def] at hphi; linarith)
        exact ⟨fun hlt ↦ ⟨z.2, hg_pos, Prod.ext (hL hlt).symm rfl⟩,
          fun hge ↦ ⟨z.2, hg_pos, Prod.ext (hR hge).symm rfl⟩⟩) S hS
  · let g₀ := saddleG θ true
    have hg₀ : 0 < g₀ := mem_quadrantInterval_true.mp (saddleG_mem_quadrantInterval hθ true)
    obtain ⟨g₁, g₂, hg₁, hg₂, huniq⟩ := oneHill_two_branches hg₀
      (φ := sFunc θ) (φ' := SForm θ) (ψ := fun f ↦ -uFunc θ f) (ψ' := fun f ↦ -PForm θ f)
      (fun g hg ↦ hasDerivAt_sFunc_pos hθ hg)
      ((strictMonoOn_sFunc hθ true).mono fun x hx ↦ ⟨mem_quadrantInterval_true.mpr hx.1, hx.2.le⟩)
      ((strictAntiOn_sFunc hθ true).mono fun x hx ↦
        ⟨mem_quadrantInterval_true.mpr (hg₀.trans hx), hx.le⟩)
      (fun x hx hne ↦ SForm_ne_zero_of_ne_saddleG hθ hx hne)
      (fun f hf ↦ (hasDerivAt_uFunc_pos hθ hf).neg)
      (fun f hf ↦ by
        have := uFunc_saddleF_le hθ true (mem_quadrantInterval_true.mpr hf)
        rw [saddleVal_def, Phi_def] at hpos; linarith)
      (fun y ↦ by
        obtain ⟨x, hx1, hx2, hx3⟩ := exists_lt_saddleG_lt hθ true y
        exact ⟨x, ⟨mem_quadrantInterval_true.mp hx1, hx2⟩, hx3⟩)
      (fun y ↦ by
        obtain ⟨x, _, hx2, hx3⟩ := exists_gt_saddleG_lt hθ true y
        exact ⟨x, hx2, hx3⟩)
    have hbr (gb : ℝ → ℝ) (hpos_gb : ∀ f > 0, 0 < gb f)
        (heq_gb : ∀ f > 0, sFunc θ (gb f) = -uFunc θ f)
        (hder_gb : ∀ f > 0, HasDerivAt gb (-PForm θ f / SForm θ (gb f)) f) :=
      graph_branch_props hθ (c := fun f ↦ (f, gb f))
        (v := fun f ↦ (1, -PForm θ f / SForm θ (gb f)))
        (fun _ _ _ _ h ↦ congr_arg Prod.fst h)
        (fun f hf ↦ ⟨mem_quadrantInterval_true.mpr hf,
          mem_quadrantInterval_true.mpr (hpos_gb f hf)⟩)
        (fun f hf ↦ by rw [PhiForm_def, Phi_def]; linarith [heq_gb f hf])
        (fun f hf ↦ (hasDerivAt_id f).prodMk (hder_gb f hf)) (fun _ _ ↦ Or.inl one_ne_zero)
    exact first_rolle_of_two_branches hθ (fun f ↦ (f, g₁ f)) (fun f ↦ (f, g₂ f))
      (fun z ↦ z.2 < g₀)
      (hbr g₁ (fun f hf ↦ (hg₁ f hf).1.1) (fun f hf ↦ (hg₁ f hf).2.1) (fun f hf ↦ (hg₁ f hf).2.2))
      (hbr g₂ (fun f hf ↦ hg₀.trans (hg₂ f hf).1) (fun f hf ↦ (hg₂ f hf).2.1)
        (fun f hf ↦ (hg₂ f hf).2.2))
      (fun f hf ↦ (hg₁ f hf).1.2) (fun f hf ↦ not_lt.mpr (hg₂ f hf).1.le)
      (fun z hz ↦ by
        obtain ⟨hzq, hphi⟩ := (mem_gamma2Pos_iff_PhiForm_eq_zero hθ).mp hz
        have hf_pos := mem_quadrantInterval_true.mp hzq.1
        obtain ⟨hL, hR⟩ := huniq z.1 hf_pos z.2 (mem_quadrantInterval_true.mp hzq.2)
          (by rw [PhiForm_def, Phi_def] at hphi; linarith)
        exact ⟨fun hlt ↦ ⟨z.1, hf_pos, Prod.ext rfl (hL hlt).symm⟩,
          fun hge ↦ ⟨z.1, hf_pos, Prod.ext rfl (hR hge).symm⟩⟩) S hS

/-- **Generic Positive-Quadrant Intersection Bound (`N ≤ 6`)**:
For admissible generic real parameters `θ` with `saddleVal θ true true ≠ 0`, any finite subset `S`
of `gamma1Pos θ ∩ gamma2Pos θ` has cardinality at most `6`. -/
theorem generic_planar_fg_bound {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    (hgen : θ.toComplex ∈ genericParams) (hsad : saddleVal θ true true ≠ 0)
    (S : Finset (ℝ × ℝ)) (hS : ∀ z ∈ S, z ∈ gamma1Pos θ ∧ z ∈ gamma2Pos θ) :
    S.card ≤ 6 := by
  obtain ⟨W, hW, hle1⟩ := first_rolle_step_card_le hθ hsad S hS
  have hle2 := gamma2_contact_card_le_four hθ hgen W hW
  omega

/-! ### 4. Gradient of `potential`, `(f, g)` coordinate bijection, and planar bound `≤ 6` -/

private theorem gradient_potential_eq_sum {n : ℕ} (pos : Fin 3 → EuclideanSpace ℝ (Fin n))
    (charge : Fin 3 → ℝ) (α : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ chargeDomain pos) :
    gradient (potential pos charge α) x =
      ∑ i : Fin 3, (-2 * α * charge i * (‖x - pos i‖ ^ 2) ^ (-α - 1)) • (x - pos i) := by
  have hterm : ∀ i : Fin 3,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ charge i * (‖y - pos i‖ ^ 2) ^ (-α))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          ((-2 * α * charge i * (‖x - pos i‖ ^ 2) ^ (-α - 1)) • (x - pos i))) x := by
    intro i
    have hne : x - pos i ≠ 0 := sub_ne_zero.mpr (hx i)
    have hρ_pos : 0 < ‖x - pos i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hd_sub : HasFDerivAt (fun y ↦ y - pos i) (ContinuousLinearMap.id ℝ _) x :=
      (hasFDerivAt_id x).sub_const (pos i)
    have hd_sq := hd_sub.norm_sq
    have hd_rpow : HasDerivAt (fun r : ℝ ↦ r ^ (-α))
        ((-α) * (‖x - pos i‖ ^ 2) ^ (-α - 1)) (‖x - pos i‖ ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inl hρ_pos.ne')
    have hd_mul := (hd_rpow.comp_hasFDerivAt x hd_sq).const_mul (charge i)
    refine hd_mul.congr_fderiv ?_
    ext w
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
      real_inner_smul_left, smul_eq_mul]
    ring
  have hpot_eq : potential pos charge α = fun y ↦
      charge 0 * (‖y - pos 0‖ ^ 2) ^ (-α) + charge 1 * (‖y - pos 1‖ ^ 2) ^ (-α) +
        charge 2 * (‖y - pos 2‖ ^ 2) ^ (-α) := by
    ext y; rw [potential_def, Fin.sum_univ_three]
  have hsum : HasFDerivAt (potential pos charge α)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (∑ i : Fin 3, (-2 * α * charge i * (‖x - pos i‖ ^ 2) ^ (-α - 1)) • (x - pos i))) x := by
    rw [hpot_eq, Fin.sum_univ_three, map_add, map_add]
    exact ((hterm 0).add (hterm 1)).add (hterm 2)
  exact (hasGradientAt_iff_hasFDerivAt.mpr hsum).gradient

/-- For `α ≠ 0`, a point `x` is an equilibrium of `potential pos charge α` iff
`x ∈ chargeDomain pos` and `∑ i, (charge i * (‖x - pos i‖ ^ 2) ^ (-α - 1)) • (x - pos i) = 0`. -/
theorem isEquilibrium_iff_sum_eq_zero {n : ℕ} (pos : Fin 3 → EuclideanSpace ℝ (Fin n))
    (charge : Fin 3 → ℝ) {α : ℝ} (hα : α ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    IsEquilibrium pos charge α x ↔
      x ∈ chargeDomain pos ∧
        ∑ i : Fin 3, (charge i * (‖x - pos i‖ ^ 2) ^ (-α - 1)) • (x - pos i) = 0 := by
  rw [isEquilibrium_iff]
  refine and_congr_right fun hx ↦ ?_
  rw [gradient_potential_eq_sum pos charge α hx]
  have hfactor :
      ∑ i : Fin 3, (-2 * α * charge i * (‖x - pos i‖ ^ 2) ^ (-α - 1)) • (x - pos i) =
        (-2 * α) • ∑ i : Fin 3, (charge i * (‖x - pos i‖ ^ 2) ^ (-α - 1)) • (x - pos i) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]; congr 1; ring
  rw [hfactor, smul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (mul_ne_zero (by norm_num) hα), fun h ↦ Or.inr h⟩

private theorem norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Distance-ratio coordinate map
`fgOfPoint θ x = ((ρ₁ / ρ₂)^(α + 1), (ρ₁ / ρ₃)^(α + 1))` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fgOfPoint (θ : ChargeParams ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  ((‖x - normPos θ 0‖ ^ 2 / ‖x - normPos θ 1‖ ^ 2) ^ (θ.alpha + 1),
   (‖x - normPos θ 0‖ ^ 2 / ‖x - normPos θ 2‖ ^ 2) ^ (θ.alpha + 1))

theorem fgOfPoint_def (θ : ChargeParams ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fgOfPoint θ x =
      ((‖x - normPos θ 0‖ ^ 2 / ‖x - normPos θ 1‖ ^ 2) ^ (θ.alpha + 1),
       (‖x - normPos θ 0‖ ^ 2 / ‖x - normPos θ 2‖ ^ 2) ^ (θ.alpha + 1)) := by
  unfold fgOfPoint; rfl

/-- Rational inverse coordinate map reconstructing `x ∈ EuclideanSpace ℝ (Fin 2)` from
`(f, g) ∈ ℝ × ℝ`. -/
noncomputable def pointOfFG (θ : ChargeParams ℝ) (z : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(θ.zeta2 * z.1 + θ.a * z.2) / (θ.zeta1 + θ.zeta2 * z.1 + z.2),
    (θ.b * z.2) / (θ.zeta1 + θ.zeta2 * z.1 + z.2)]

theorem pointOfFG_def (θ : ChargeParams ℝ) (z : ℝ × ℝ) :
    pointOfFG θ z = WithLp.toLp 2
      ![(θ.zeta2 * z.1 + θ.a * z.2) / (θ.zeta1 + θ.zeta2 * z.1 + z.2),
        (θ.b * z.2) / (θ.zeta1 + θ.zeta2 * z.1 + z.2)] := by
  unfold pointOfFG; rfl

private theorem norm_sq_pointOfFG_sub (θ : ChargeParams ℝ) (z : ℝ × ℝ)
    (hD : θ.zeta1 + θ.zeta2 * z.1 + z.2 ≠ 0) :
    ‖pointOfFG θ z - normPos θ 0‖ ^ 2 =
        xi1Eval θ z.1 z.2 / (θ.zeta1 + θ.zeta2 * z.1 + z.2) ^ 2 ∧
      ‖pointOfFG θ z - normPos θ 1‖ ^ 2 =
        xi2Eval θ z.2 / (θ.zeta1 + θ.zeta2 * z.1 + z.2) ^ 2 ∧
      ‖pointOfFG θ z - normPos θ 2‖ ^ 2 =
        xi3Eval θ z.1 / (θ.zeta1 + θ.zeta2 * z.1 + z.2) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [norm_sq_fin2, pointOfFG_def, normPos_zero, normPos_one, normPos_two,
      WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
      xi1Eval_def, xi2Eval_def, xi3Eval_def] <;>
    (field_simp; ring)

private theorem rpow_neg_add_one_eq_mul {ρ₀ ρ : ℝ} (hρ₀ : 0 < ρ₀) (hρ : 0 < ρ) (α : ℝ) :
    ρ ^ (-α - 1) = (ρ₀ / ρ) ^ (α + 1) * ρ₀ ^ (-α - 1) := by
  rw [show -α - 1 = -(α + 1) by ring, Real.div_rpow hρ₀.le hρ.le, Real.rpow_neg hρ₀.le,
    Real.rpow_neg hρ.le, div_eq_mul_inv, mul_right_comm,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hρ₀ _).ne', one_mul]

/-- Every planar equilibrium `x` of `(normPos θ, normCharge θ, θ.alpha)` maps into
`gamma1Pos θ ∩ gamma2Pos θ` under `fgOfPoint θ` and satisfies `pointOfFG θ (fgOfPoint θ x) = x`. -/
theorem fgOfPoint_mem_and_leftInv {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : IsEquilibrium (normPos θ) (normCharge θ) θ.alpha x) :
    (fgOfPoint θ x ∈ gamma1Pos θ ∧ fgOfPoint θ x ∈ gamma2Pos θ) ∧
      pointOfFG θ (fgOfPoint θ x) = x := by
  obtain ⟨hx_dom, hsum⟩ := (isEquilibrium_iff_sum_eq_zero _ _ hθ.2.2.2.ne' x).mp hx
  set ρ₀ := ‖x - normPos θ 0‖ ^ 2
  set ρ₁ := ‖x - normPos θ 1‖ ^ 2
  set ρ₂ := ‖x - normPos θ 2‖ ^ 2
  have hρ₀ : 0 < ρ₀ := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx_dom 0)))
  have hρ₁ : 0 < ρ₁ := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx_dom 1)))
  have hρ₂ : 0 < ρ₂ := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx_dom 2)))
  let f := (ρ₀ / ρ₁) ^ (θ.alpha + 1)
  let g := (ρ₀ / ρ₂) ^ (θ.alpha + 1)
  have hf_def : f = (ρ₀ / ρ₁) ^ (θ.alpha + 1) := rfl
  have hg_def : g = (ρ₀ / ρ₂) ^ (θ.alpha + 1) := rfl
  have hf_pos : 0 < f := Real.rpow_pos_of_pos (div_pos hρ₀ hρ₁) _
  have hg_pos : 0 < g := Real.rpow_pos_of_pos (div_pos hρ₀ hρ₂) _
  have hfg_eq : fgOfPoint θ x = (f, g) := by rw [fgOfPoint_def]
  have hr₁ : ρ₁ ^ (-θ.alpha - 1) = f * ρ₀ ^ (-θ.alpha - 1) :=
    rpow_neg_add_one_eq_mul hρ₀ hρ₁ θ.alpha
  have hr₂ : ρ₂ ^ (-θ.alpha - 1) = g * ρ₀ ^ (-θ.alpha - 1) :=
    rpow_neg_add_one_eq_mul hρ₀ hρ₂ θ.alpha
  have hc0 : (∑ i : Fin 3,
      (normCharge θ i * (‖x - normPos θ i‖ ^ 2) ^ (-θ.alpha - 1)) • (x - normPos θ i)).ofLp 0 =
      0 := by rw [hsum]; rfl
  have hc1 : (∑ i : Fin 3,
      (normCharge θ i * (‖x - normPos θ i‖ ^ 2) ^ (-θ.alpha - 1)) • (x - normPos θ i)).ofLp 1 =
      0 := by rw [hsum]; rfl
  simp only [Fin.sum_univ_three, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    WithLp.ofLp_sub, Pi.sub_apply, normPos_zero, normPos_one, normPos_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, normCharge_zero, normCharge_one, normCharge_two,
    smul_eq_mul] at hc0 hc1
  change θ.zeta1 * ρ₀ ^ (-θ.alpha - 1) * (x.ofLp 0 - 0) +
    θ.zeta2 * ρ₁ ^ (-θ.alpha - 1) * (x.ofLp 0 - 1) +
    1 * ρ₂ ^ (-θ.alpha - 1) * (x.ofLp 0 - θ.a) = 0 at hc0
  change θ.zeta1 * ρ₀ ^ (-θ.alpha - 1) * (x.ofLp 1 - 0) +
    θ.zeta2 * ρ₁ ^ (-θ.alpha - 1) * (x.ofLp 1 - 0) +
    1 * ρ₂ ^ (-θ.alpha - 1) * (x.ofLp 1 - θ.b) = 0 at hc1
  rw [hr₁, hr₂] at hc0 hc1
  have hρ₀_pow_ne : ρ₀ ^ (-θ.alpha - 1) ≠ 0 := (Real.rpow_pos_of_pos hρ₀ _).ne'
  set D := θ.zeta1 + θ.zeta2 * f + g
  have hD_pos : 0 < D := by have := hθ.2.1; have := hθ.2.2.1; dsimp [D]; positivity
  have hlin0 : D * x.ofLp 0 - (θ.zeta2 * f + θ.a * g) = 0 := by
    have hmul : ρ₀ ^ (-θ.alpha - 1) * (D * x.ofLp 0 - (θ.zeta2 * f + θ.a * g)) = 0 := by
      dsimp [D]; linarith
    exact (mul_eq_zero.mp hmul).resolve_left hρ₀_pow_ne
  have hlin1 : D * x.ofLp 1 - θ.b * g = 0 := by
    have hmul : ρ₀ ^ (-θ.alpha - 1) * (D * x.ofLp 1 - θ.b * g) = 0 := by dsimp [D]; linarith
    exact (mul_eq_zero.mp hmul).resolve_left hρ₀_pow_ne
  have hx_eq : pointOfFG θ (f, g) = x := by
    ext i; fin_cases i <;> rw [pointOfFG_def]
    · exact div_eq_iff hD_pos.ne' |>.mpr (by dsimp [D] at hlin0 ⊢; linarith)
    · exact div_eq_iff hD_pos.ne' |>.mpr (by dsimp [D] at hlin1 ⊢; linarith)
  obtain ⟨hsq0, hsq1, hsq2⟩ := norm_sq_pointOfFG_sub θ (f, g) hD_pos.ne'
  rw [hx_eq] at hsq0 hsq1 hsq2
  have hα1_pos : 0 < θ.alpha + 1 := by linarith [hθ.2.2.2]
  have hxi1_pos : 0 < xi1Eval θ f g := xi1Eval_pos hθ (Or.inl hf_pos.ne')
  have hxi2_pos : 0 < xi2Eval θ g := xi2Eval_pos hθ g
  have hxi3_pos : 0 < xi3Eval θ f := xi3Eval_pos hθ f
  have hdiv01 : ρ₀ / ρ₁ = xi1Eval θ f g / xi2Eval θ g := by
    change ‖x - normPos θ 0‖ ^ 2 / ‖x - normPos θ 1‖ ^ 2 = _
    rw [hsq0, hsq1, div_div_div_cancel_right₀ (pow_ne_zero 2 hD_pos.ne')]
  have hdiv02 : ρ₀ / ρ₂ = xi1Eval θ f g / xi3Eval θ f := by
    change ‖x - normPos θ 0‖ ^ 2 / ‖x - normPos θ 2‖ ^ 2 = _
    rw [hsq0, hsq2, div_div_div_cancel_right₀ (pow_ne_zero 2 hD_pos.ne')]
  have hf_rpow : f ^ (1 / (θ.alpha + 1)) = xi1Eval θ f g / xi2Eval θ g := by
    conv_lhs => rw [hf_def, hdiv01]
    rw [← Real.rpow_mul (div_nonneg hxi1_pos.le hxi2_pos.le),
      mul_one_div_cancel hα1_pos.ne', Real.rpow_one]
  have hg_rpow : g ^ (1 / (θ.alpha + 1)) = xi1Eval θ f g / xi3Eval θ f := by
    conv_lhs => rw [hg_def, hdiv02]
    rw [← Real.rpow_mul (div_nonneg hxi1_pos.le hxi3_pos.le),
      mul_one_div_cancel hα1_pos.ne', Real.rpow_one]
  have hq_fg : (f, g) ∈ quadrant true true :=
    ⟨mem_quadrantInterval_true.mpr hf_pos, mem_quadrantInterval_true.mpr hg_pos⟩
  rw [hfg_eq]
  refine ⟨⟨⟨hq_fg, ?_⟩, ⟨hq_fg, ?_⟩⟩, hx_eq⟩
  · dsimp only; rw [hf_rpow]; have := hxi1_pos.ne'; have := hxi2_pos.ne'; field_simp
  · dsimp only
    rw [Real.rpow_neg hg_pos.le, Real.rpow_neg hf_pos.le, hg_rpow, hf_rpow]
    have := hxi1_pos.ne'; have := hxi2_pos.ne'; have := hxi3_pos.ne'; field_simp

/-- Every point `z ∈ gamma1Pos θ ∩ gamma2Pos θ` reconstructs an equilibrium `pointOfFG θ z` of
`(normPos θ, normCharge θ, θ.alpha)` satisfying `fgOfPoint θ (pointOfFG θ z) = z`. -/
theorem isEquilibrium_pointOfFG_and_rightInv {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    {z : ℝ × ℝ} (hz1 : z ∈ gamma1Pos θ) (hz2 : z ∈ gamma2Pos θ) :
    IsEquilibrium (normPos θ) (normCharge θ) θ.alpha (pointOfFG θ z) ∧
      fgOfPoint θ (pointOfFG θ z) = z := by
  obtain ⟨hq, hg1_eq⟩ := mem_gamma1Pos_iff.mp hz1
  obtain ⟨_, hg2_eq⟩ := mem_gamma2Pos_iff.mp hz2
  set f := z.1
  set g := z.2
  have hf_pos : 0 < f := mem_quadrantInterval_true.mp hq.1
  have hg_pos : 0 < g := mem_quadrantInterval_true.mp hq.2
  have hα1_pos : 0 < θ.alpha + 1 := by linarith [hθ.2.2.2]
  have hxi1_pos : 0 < xi1Eval θ f g := xi1Eval_pos hθ (Or.inl hf_pos.ne')
  have hxi2_pos : 0 < xi2Eval θ g := xi2Eval_pos hθ g
  have hxi3_pos : 0 < xi3Eval θ f := xi3Eval_pos hθ f
  set D := θ.zeta1 + θ.zeta2 * f + g
  have hD_pos : 0 < D := by have := hθ.2.1; have := hθ.2.2.1; dsimp [D]; positivity
  set x := pointOfFG θ z
  obtain ⟨hsq0, hsq1, hsq2⟩ := norm_sq_pointOfFG_sub θ z hD_pos.ne'
  have hρ₀_pos : 0 < ‖x - normPos θ 0‖ ^ 2 := by rw [hsq0]; positivity
  have hρ₁_pos : 0 < ‖x - normPos θ 1‖ ^ 2 := by rw [hsq1]; positivity
  have hρ₂_pos : 0 < ‖x - normPos θ 2‖ ^ 2 := by rw [hsq2]; positivity
  have hx_dom : x ∈ chargeDomain (normPos θ) := fun i ↦ by
    fin_cases i
    · exact fun heq ↦ hρ₀_pos.ne' (by simp [heq])
    · exact fun heq ↦ hρ₁_pos.ne' (by simp [heq])
    · exact fun heq ↦ hρ₂_pos.ne' (by simp [heq])
  have hf_ratio : xi1Eval θ f g / xi2Eval θ g = f ^ (1 / (θ.alpha + 1)) := by
    have h1 := hxi1_pos.ne'; have h2 := hxi2_pos.ne'
    have := hg1_eq
    change f ^ (1 / (θ.alpha + 1)) * (xi2Eval θ g / xi1Eval θ f g) = 1 at this
    exact div_eq_iff h2 |>.mpr (by field_simp at this; linarith)
  have hg_ratio : xi1Eval θ f g / xi3Eval θ f = g ^ (1 / (θ.alpha + 1)) := by
    have h2 := hxi2_pos.ne'; have h3 := hxi3_pos.ne'
    have hf_pow_pos : 0 < f ^ (1 / (θ.alpha + 1)) := Real.rpow_pos_of_pos hf_pos _
    have hg_pow_pos : 0 < g ^ (1 / (θ.alpha + 1)) := Real.rpow_pos_of_pos hg_pos _
    have hg2' : xi2Eval θ g / g ^ (1 / (θ.alpha + 1)) =
        xi3Eval θ f / f ^ (1 / (θ.alpha + 1)) := by
      have := hg2_eq
      change g ^ (-(1 / (θ.alpha + 1))) * xi2Eval θ g =
        f ^ (-(1 / (θ.alpha + 1))) * xi3Eval θ f at this
      rw [Real.rpow_neg hg_pos.le, Real.rpow_neg hf_pos.le] at this
      field_simp [hf_pow_pos.ne', hg_pow_pos.ne'] at this ⊢; linarith
    have hxi1_eq : xi1Eval θ f g = f ^ (1 / (θ.alpha + 1)) * xi2Eval θ g := by
      have := (div_eq_iff h2).mp hf_ratio; linarith
    rw [hxi1_eq]; field_simp [hf_pow_pos.ne', hg_pow_pos.ne', h3] at hg2' ⊢; linarith
  have hfg_inv : fgOfPoint θ x = z := by
    rw [fgOfPoint_def, hsq0, hsq1, hsq2,
      div_div_div_cancel_right₀ (pow_ne_zero 2 hD_pos.ne'),
      div_div_div_cancel_right₀ (pow_ne_zero 2 hD_pos.ne')]
    change ((xi1Eval θ f g / xi2Eval θ g) ^ (θ.alpha + 1),
      (xi1Eval θ f g / xi3Eval θ f) ^ (θ.alpha + 1)) = z
    rw [hf_ratio, hg_ratio, ← Real.rpow_mul hf_pos.le, ← Real.rpow_mul hg_pos.le,
      one_div_mul_cancel hα1_pos.ne', Real.rpow_one, Real.rpow_one]
  refine ⟨(isEquilibrium_iff_sum_eq_zero _ _ hθ.2.2.2.ne' x).mpr ⟨hx_dom, ?_⟩, hfg_inv⟩
  have hr₁ : (‖x - normPos θ 1‖ ^ 2) ^ (-θ.alpha - 1) =
      f * (‖x - normPos θ 0‖ ^ 2) ^ (-θ.alpha - 1) := by
    rw [rpow_neg_add_one_eq_mul hρ₀_pos hρ₁_pos θ.alpha]
    have hfst := congr_arg Prod.fst hfg_inv; rw [fgOfPoint_def] at hfst; dsimp only at hfst
    rw [hfst]
  have hr₂ : (‖x - normPos θ 2‖ ^ 2) ^ (-θ.alpha - 1) =
      g * (‖x - normPos θ 0‖ ^ 2) ^ (-θ.alpha - 1) := by
    rw [rpow_neg_add_one_eq_mul hρ₀_pos hρ₂_pos θ.alpha]
    have hsnd := congr_arg Prod.snd hfg_inv; rw [fgOfPoint_def] at hsnd; dsimp only at hsnd
    rw [hsnd]
  have hD_ne : D ≠ 0 := hD_pos.ne'
  ext i
  simp only [Fin.sum_univ_three, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, WithLp.ofLp_sub, Pi.sub_apply,
    normCharge_zero, normCharge_one, normCharge_two, smul_eq_mul, hr₁, hr₂]
  fin_cases i
  · dsimp only [x]; rw [pointOfFG_def, normPos_zero, normPos_one, normPos_two]
    change θ.zeta1 * (‖x - normPos θ 0‖ ^ 2) ^ (-θ.alpha - 1) *
        ((θ.zeta2 * f + θ.a * g) / D - 0) +
      θ.zeta2 * (f * (‖x - normPos θ 0‖ ^ 2) ^ (-θ.alpha - 1)) *
        ((θ.zeta2 * f + θ.a * g) / D - 1) +
      1 * (g * (‖x - normPos θ 0‖ ^ 2) ^ (-θ.alpha - 1)) *
        ((θ.zeta2 * f + θ.a * g) / D - θ.a) = 0
    field_simp; dsimp [D]; ring
  · dsimp only [x]; rw [pointOfFG_def, normPos_zero, normPos_one, normPos_two]
    change θ.zeta1 * (‖x - normPos θ 0‖ ^ 2) ^ (-θ.alpha - 1) * (θ.b * g / D - 0) +
      θ.zeta2 * (f * (‖x - normPos θ 0‖ ^ 2) ^ (-θ.alpha - 1)) * (θ.b * g / D - 0) +
      1 * (g * (‖x - normPos θ 0‖ ^ 2) ^ (-θ.alpha - 1)) * (θ.b * g / D - θ.b) = 0
    field_simp; dsimp [D]; ring

/-- Exact bijection between planar equilibria of `(normPos θ, normCharge θ, θ.alpha)` and
positive-quadrant intersections `gamma1Pos θ ∩ gamma2Pos θ`. -/
noncomputable def equilibriumEquivGammaInter {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) :
    {x : EuclideanSpace ℝ (Fin 2) //
      IsEquilibrium (normPos θ) (normCharge θ) θ.alpha x} ≃
    {z : ℝ × ℝ // z ∈ gamma1Pos θ ∧ z ∈ gamma2Pos θ} where
  toFun x := ⟨fgOfPoint θ x.1, (fgOfPoint_mem_and_leftInv hθ x.2).1⟩
  invFun z := ⟨pointOfFG θ z.1, (isEquilibrium_pointOfFG_and_rightInv hθ z.2.1 z.2.2).1⟩
  left_inv x := Subtype.ext (fgOfPoint_mem_and_leftInv hθ x.2).2
  right_inv z := Subtype.ext (isEquilibrium_pointOfFG_and_rightInv hθ z.2.1 z.2.2).2

/-- `fgOfPoint θ` is injective on the set of planar equilibria of
`(normPos θ, normCharge θ, θ.alpha)`. -/
theorem fgOfPoint_injOn_equilibria {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) :
    Set.InjOn (fgOfPoint θ)
      {x : EuclideanSpace ℝ (Fin 2) |
        IsEquilibrium (normPos θ) (normCharge θ) θ.alpha x} := fun x₁ hx₁ x₂ hx₂ heq ↦ by
  rw [← (fgOfPoint_mem_and_leftInv hθ hx₁).2, ← (fgOfPoint_mem_and_leftInv hθ hx₂).2, heq]

/-- **Generic Planar Equilibrium Bound (`N ≤ 6`)**:
For every admissible generic real parameter tuple `θ` with `saddleVal θ true true ≠ 0`, any finite
set `S` of planar equilibria of `(normPos θ, normCharge θ, θ.alpha)` has cardinality at most
`6`. -/
theorem generic_planar_equilibrium_bound {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    (hgen : θ.toComplex ∈ genericParams) (hsad : saddleVal θ true true ≠ 0)
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hS : ∀ x ∈ S, IsEquilibrium (normPos θ) (normCharge θ) θ.alpha x) :
    S.card ≤ 6 := by
  classical
  have hinj : Set.InjOn (fgOfPoint θ) (↑S : Set (EuclideanSpace ℝ (Fin 2))) :=
    (fgOfPoint_injOn_equilibria hθ).mono fun x hx ↦ hS x hx
  rw [← Finset.card_image_of_injOn hinj]
  refine generic_planar_fg_bound hθ hgen hsad (S.image (fgOfPoint θ)) fun z hz ↦ ?_
  obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hz
  exact (fgOfPoint_mem_and_leftInv hθ (hS x hxS)).1

/-- Specialization of `generic_planar_equilibrium_bound` to nondegenerate planar equilibria. -/
theorem generic_planar_nondeg_equilibrium_bound {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    (hgen : θ.toComplex ∈ genericParams) (hsad : saddleVal θ true true ≠ 0)
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hS : ∀ x ∈ S, IsNondegEquilibrium (normPos θ) (normCharge θ) θ.alpha x) :
    S.card ≤ 6 :=
  generic_planar_equilibrium_bound hθ hgen hsad S fun x hx ↦ (hS x hx).1

end Papers.arxiv_2607_28785

end
