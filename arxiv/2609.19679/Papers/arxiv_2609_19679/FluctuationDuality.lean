module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Y. Zhong, "Contact Large Deviations of
   Stochastic Vector Bundles", arXiv:2609.19679 (v1), https://arxiv.org/abs/2609.19679. Original
   paper copyright (c) 2026 D. Y. Zhong, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19679.Defs
public import Papers.arxiv_2609_19679.ContactFoundations
public import Papers.arxiv_2609_19679.PotentialConstruction
public import Papers.arxiv_2609_19679.PathMeasureAction

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Time-Reversal Involution, Fluctuation Duality, and Geometric Essence

Formalization of Section 4.4 (time-reversal involution, Hamiltonian symmetry,
eigenvalue correspondence, Gallavotti--Cohen fluctuation duality, and reversible degeneracy) and
Section 5 (contact-action integral, Legendrian pullback
characterization, exact repairs and verified counterexamples for the tilted contact rate,
variational convexity, and contact pullback under time reversal), together with explicit joint
non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

- **Time-reversal involution & GC duality**: `timeReversalInvolution_involutive`,
  `timeReversalInvolution_eq_fiberNeg_of_const`,
  `statTiltedPotential_comp_timeReversalInvolution`, `dualEigenfunction`,
  `gradient_dualEigenfunction`, `reversedTiltedHJBOperator_dualEigenfunction`,
  `eigenvalue_duality_of_simple`, `normalizedSCGF_gc_duality`, `reversible_degeneracy_case`.
- **Section 5 geometric correspondences & verified counterexamples**:
  `constraintAction_eq_neg_integral_pullback`,
  `constraintAction_quadContactPotential_eq_pathAction`, `hjPullbackForm_eq_zero_iff`,
  `hjPullbackForm_legendrian_equivalence`, `eq_mu_as_contact_rate_and_convexity_counterexample`,
  `convexOn_tiltedHJBOperator_sup`, `convexOn_infSup_tiltedHJBOperator`,
  `pullback_timeReversalInvolution_contactOneForm`, `not_pullback_timeReversalInvolution_eq_rev`.
- **Joint non-vacuity witnesses**: `stationaryRank1Witness`, `stationaryRank1Witness_properties`,
  `irreversibleDensity`, `irreversibleDrift`, `irreversibleTensor`, `irreversibleWitness`,
  `eigenvalue_duality_fin1_witness`.

## Source correspondence

- `CLDT-theory-2026-09-14-ver-2.4.tex` (`arXiv:2609.19679v1`):
  - Section 4.4 (time-reversal involution): `timeReversalInvolution_involutive`,
    `timeReversalInvolution_eq_fiberNeg_of_const`.
  - Proposition 4.23: `statTiltedPotential_comp_timeReversalInvolution`.
  - Corollary 4.24: `dualEigenfunction`, `gradient_dualEigenfunction`,
    `reversedTiltedHJBOperator_dualEigenfunction`, `eigenvalue_duality_of_simple`.
  - Theorem 4.25: `normalizedSCGF_gc_duality`, `irreversibleWitness`.
  - Corollary 4.27: `reversible_degeneracy_case`.
  - Section 5 (contact-action integral & Legendrian pullback):
    `constraintAction_eq_neg_integral_pullback`,
    `constraintAction_quadContactPotential_eq_pathAction`, `hjPullbackForm_eq_zero_iff`,
    `hjPullbackForm_legendrian_equivalence`.
  - Eqs. (5.5)–(5.6): `eq_mu_as_contact_rate_and_convexity_counterexample`,
    `convexOn_tiltedHJBOperator_sup`, `convexOn_infSup_tiltedHJBOperator`.
  - Eq. (5.8): `pullback_timeReversalInvolution_contactOneForm`,
    `not_pullback_timeReversalInvolution_eq_rev`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_19679

open MeasureTheory Filter Topology Set Real InnerProductSpace
open scoped Gradient Interval Matrix

section Helpers

private lemma inner_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) (u w : EuclideanSpace ℝ ι) :
    ⟪u, B.toEuclideanLin w⟫_ℝ = ⟪w, B.toEuclideanLin u⟫_ℝ := by
  have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hB)
  rw [real_inner_comm, hs w u, real_inner_comm]

private lemma grad_log_div_eq_logDensityGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ρ₀ : ℝ} {ρ : E → ℝ} {y : E}
    (hρ₀ : 0 < ρ₀) (hρ_pos : 0 < ρ y) (hρ_diff : DifferentiableAt ℝ ρ y) :
    gradient (fun z ↦ Real.log (ρ z / ρ₀)) y = logDensityGrad ρ y := by
  have hev : (fun z ↦ Real.log (ρ z / ρ₀)) =ᶠ[𝓝 y] fun z ↦ Real.log (ρ z) - Real.log ρ₀ := by
    filter_upwards [hρ_diff.continuousAt.eventually (Ioi_mem_nhds hρ_pos)] with z hz
    exact Real.log_div hz.ne' hρ₀.ne'
  rw [logDensityGrad_apply, gradient, gradient, hev.fderiv_eq, fderiv_sub_const]

private lemma bounded_log_div_of_bounds {E : Type*} {ρ₀ ρ_min ρ_max : ℝ} {ρ : E → ℝ}
    (hρ₀ : 0 < ρ₀) (hmin_pos : 0 < ρ_min) (hρ_bdd : ∀ y, ρ_min ≤ ρ y ∧ ρ y ≤ ρ_max) :
    ∃ C : ℝ, ∀ y, |Real.log (ρ y / ρ₀)| ≤ C := by
  refine ⟨max |Real.log (ρ_min / ρ₀)| |Real.log (ρ_max / ρ₀)|, fun y ↦ ?_⟩
  have h1 : Real.log (ρ_min / ρ₀) ≤ Real.log (ρ y / ρ₀) :=
    Real.log_le_log (div_pos hmin_pos hρ₀) (div_le_div_of_nonneg_right (hρ_bdd y).1 hρ₀.le)
  have h2 : Real.log (ρ y / ρ₀) ≤ Real.log (ρ_max / ρ₀) :=
    Real.log_le_log (div_pos (lt_of_lt_of_le hmin_pos (hρ_bdd y).1) hρ₀)
      (div_le_div_of_nonneg_right (hρ_bdd y).2 hρ₀.le)
  exact abs_le.mpr
    ⟨by linarith [neg_abs_le (Real.log (ρ_min / ρ₀)),
        le_max_left |Real.log (ρ_min / ρ₀)| |Real.log (ρ_max / ρ₀)|],
      by linarith [le_abs_self (Real.log (ρ_max / ρ₀)),
        le_max_right |Real.log (ρ_min / ρ₀)| |Real.log (ρ_max / ρ₀)|]⟩

private lemma grad_add_at {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    gradient (fun u ↦ f u + g u) x = gradient f x + gradient g x := by
  rw [gradient, gradient, gradient, (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv, map_add]

private lemma grad_sub_at {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    gradient (fun u ↦ f u - g u) x = gradient f x - gradient g x := by
  rw [gradient, gradient, gradient, (hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv, map_sub]

private lemma grad_smul_at {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {c : ℝ} {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    gradient (fun u ↦ c * f u) x = c • gradient f x := by
  rw [gradient, gradient, (hf.hasFDerivAt.const_mul c).fderiv, map_smul]

private lemma grad_neg_at {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    gradient (fun u ↦ -f u) x = -gradient f x := by
  rw [gradient, gradient, hf.hasFDerivAt.fun_neg.fderiv, map_neg]

private lemma grad_const_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℝ) (x : E) : gradient (fun _ : E ↦ c) x = 0 := by
  simp [gradient]

private lemma vec1_fun_eq {P : Type*} (v : Fin 1 → P) : v = ![v 0] :=
  funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl

private lemma vec1_const {P : Type*} (x : P) : (fun _ : Fin 1 ↦ x) = ![x] :=
  funext fun i ↦ by fin_cases i; rfl

private abbrev p2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
private abbrev e2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1

private lemma contDiff_fin2_euclideanSpace {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f₀ f₁ : P → ℝ} (h₀ : ContDiff ℝ (⊤ : ℕ∞) f₀) (h₁ : ContDiff ℝ (⊤ : ℕ∞) f₁) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p ↦ WithLp.toLp 2 ![f₀ p, f₁ p]) := by
  have heq : (fun p ↦ WithLp.toLp 2 ![f₀ p, f₁ p]) =
      fun p ↦ f₀ p • e2 0 + f₁ p • e2 1 := by
    funext p; ext i; fin_cases i <;> simp [e2]
  rw [heq]
  exact (h₀.smul contDiff_const).add (h₁.smul contDiff_const)

private def constFin1Standing : StandingAssumptions (Fin 1) where
  γ₀ := 1
  hγ₀ := zero_lt_one
  ρ₀ := 1
  hρ₀ := zero_lt_one
  v := fun _ _ ↦ 0
  hv_smooth := contDiff_const
  flow := fun _ _ y ↦ y
  hflow_id := fun _ _ ↦ rfl
  hflow_comp := fun _ _ _ _ ↦ rfl
  hflow_ode := fun s _ y ↦ hasDerivAt_const s y
  hflow_smooth := contDiff_snd.comp contDiff_snd
  ρ := fun _ ↦ Real.exp 1
  hρ_smooth := contDiff_const
  hρ_pos := fun _ ↦ Real.exp_pos 1
  hliouville := fun _ y ↦ by simp [spatialDivergence_def]
  A := fun _ _ ↦ 1
  hA_smooth := fun _ _ ↦ contDiff_const
  hA_psd := fun _ _ ↦ Matrix.PosDef.one.posSemidef
  rankA := 1
  hA_rank := fun _ _ ↦ by simp
  hA_deg := fun t _ ↦ by
    have hc : (zeroOrderPotential (Y := EuclideanSpace ℝ (Fin 1)) 1 1 (fun _ ↦ Real.exp 1)
        (fun _ z ↦ z) t) = fun _ ↦ (1 : ℝ) := funext fun _ ↦ by simp [Real.log_exp]
    rw [hc, grad_const_eq_zero, map_zero]
  hA_transport := fun t y ↦ by
    have hd : driftJacobian (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) t y = 0 := by
      ext i j; simp [driftJacobian_apply]
    have hred : reducedJacobian (zeroOrderPotential 1 1 (fun _ ↦ Real.exp 1) fun _ z ↦ z)
        (fun _ _ ↦ 0) t y = 0 := by rw [reducedJacobian_def, hd, mul_zero, zero_mul]
    have hR : rotationalCompensator (zeroOrderPotential 1 1 (fun _ ↦ Real.exp 1) fun _ z ↦ z)
        (fun _ _ ↦ 0) (fun _ _ ↦ 1) t y = 0 := by rw [rotationalCompensator_def, hd]; simp
    ext i j
    simp [matrixMaterialDeriv_apply, materialDeriv_apply, grad_const_eq_zero, hred, hR]

private lemma sInf_sSup_ereal_eq_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : (E → ℝ) → E → ℝ) (W₀ : E → ℝ) (y₀ : E) (c : ℝ) (hW₀ : ContDiff ℝ 1 W₀)
    (hval : ∀ y, Φ W₀ y = c) (hmin : ∀ W : E → ℝ, c ≤ Φ W y₀) :
    sInf ((fun W : E → ℝ ↦ sSup (Set.range fun y ↦ (Φ W y : EReal))) ''
      {W | ContDiff ℝ 1 W}) = (c : EReal) := by
  refine le_antisymm (sInf_le ⟨W₀, hW₀, le_antisymm (sSup_le ?_)
    (le_sSup ⟨y₀, by simp [hval]⟩)⟩) (le_sInf ?_)
  · rintro _ ⟨y, rfl⟩; simp [hval]
  · rintro _ ⟨W, _, rfl⟩
    exact le_trans (EReal.coe_le_coe_iff.mpr (hmin W)) (le_sSup ⟨y₀, rfl⟩)

private lemma sInf_sSup_real_eq_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : (E → ℝ) → E → ℝ) (W₀ : E → ℝ) (y₀ : E) (c : ℝ) (hW₀ : ContDiff ℝ 1 W₀)
    (hval : ∀ y, Φ W₀ y = c) (hmin : ∀ W : E → ℝ, c ≤ Φ W y₀) :
    sInf ((fun W : E → ℝ ↦ sSup (Set.range (Φ W))) ''
      {W | ContDiff ℝ 1 W ∧ BddAbove (Set.range (Φ W))}) = c := by
  have hmem0 : W₀ ∈ {W : E → ℝ | ContDiff ℝ 1 W ∧ BddAbove (Set.range (Φ W))} :=
    ⟨hW₀, ⟨c, fun _ ⟨y, hy⟩ ↦ by rw [← hy, hval]⟩⟩
  have hsup0 : sSup (Set.range (Φ W₀)) = c :=
    le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦ by rw [← hy, hval])
      (le_csSup hmem0.2 ⟨y₀, by simp [hval]⟩)
  have hlb : ∀ r ∈ (fun W : E → ℝ ↦ sSup (Set.range (Φ W))) ''
      {W | ContDiff ℝ 1 W ∧ BddAbove (Set.range (Φ W))}, c ≤ r := by
    rintro _ ⟨W, ⟨_, hb⟩, rfl⟩
    exact (hmin W).trans (le_csSup hb ⟨y₀, rfl⟩)
  exact le_antisymm (csInf_le ⟨c, hlb⟩ ⟨W₀, hmem0, hsup0⟩)
    (le_csInf ⟨_, ⟨W₀, hmem0, rfl⟩⟩ hlb)

private lemma quad_convex_comb {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (u w : EuclideanSpace ℝ ι) :
    ⟪a • u + b • w, B.toEuclideanLin (a • u + b • w)⟫_ℝ ≤
      a * ⟪u, B.toEuclideanLin u⟫_ℝ + b * ⟪w, B.toEuclideanLin w⟫_ℝ := by
  have hnn : 0 ≤ ⟪u - w, B.toEuclideanLin (u - w)⟫_ℝ := posSemidef_toEuclideanLin_nonneg hB _
  have hsym := inner_symm_apply hB.isHermitian.isSymm u w
  rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    hsym]
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym] at hnn
  have hba : b = 1 - a := by linarith
  have hab_nn : 0 ≤ a * (1 - a) := mul_nonneg ha (hba ▸ hb)
  rw [hba]
  nlinarith [hab_nn, hnn]

end Helpers

/-! ### Section 4.4: Time-Reversal Involution and Gallavotti--Cohen Duality -/

section FluctuationDuality

/-- The time-reversal involution $J(t, y, \phi) = (t, y, -\phi - \nabla \ln \rho(y))$ is an
involution (Section 4.4). -/
theorem timeReversalInvolution_involutive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (ρ : E → ℝ) (p : ℝ × E × E) :
    timeReversalInvolution ρ (timeReversalInvolution ρ p) = p := by
  rcases p with ⟨t, y, φ⟩
  simp only [timeReversalInvolution_apply]
  ext <;> simp

/-- When $\rho$ is spatially uniform ($\rho \equiv c$), the log-density gradient vanishes and
$J(t, y, \phi) = (t, y, -\phi)$ reduces to pure fibre negation (Section 4.4). -/
theorem timeReversalInvolution_eq_fiberNeg_of_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ρ : E → ℝ} {c : ℝ} (hρ : ∀ z, ρ z = c)
    (t : ℝ) (y φ : E) :
    logDensityGrad ρ y = 0 ∧ timeReversalInvolution ρ (t, y, φ) = (t, y, -φ) := by
  have hg : logDensityGrad ρ y = 0 := by
    rw [logDensityGrad_apply, show (fun z ↦ Real.log (ρ z)) = fun _ ↦ Real.log c from
      funext fun z ↦ by rw [hρ z], grad_const_eq_zero]
  exact ⟨hg, by rw [timeReversalInvolution_apply, hg, sub_zero]⟩

/-- **Time-reversal symmetry of the tilted contact potential** (Proposition 4.23):
assuming only symmetry of $A(y)$ and the Liouville relation
$\langle v(y), \nabla \ln \rho(y)\rangle = -\nabla \cdot v(y)$ (without requiring $A g = 0$),
$H_q^{\mathrm{stat}} \circ J = H^{\mathrm{rev}}_{q+1}$. -/
theorem statTiltedPotential_comp_timeReversalInvolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (q t : ℝ) (y φ : EuclideanSpace ℝ ι)
    (hAsym : (A y).IsSymm)
    (hliouville : ⟪v y, logDensityGrad ρ y⟫_ℝ = -spatialDivergence v y) :
    statTiltedPotential γ₀ ρ₀ ρ v A q y (timeReversalInvolution ρ (t, y, φ)).2.2 =
      reversedTiltedPotential γ₀ ρ₀ ρ v A (q + 1) y φ := by
  set g := logDensityGrad ρ y
  have hsym := inner_symm_apply hAsym φ g
  have hgf : ⟪g, (A y).toEuclideanLin φ⟫_ℝ = ⟪(A y).toEuclideanLin g, φ⟫_ℝ := by
    rw [← hsym, real_inner_comm]
  have hquad : ⟪-(φ + g), (A y).toEuclideanLin (-(φ + g))⟫_ℝ =
      ⟪φ, (A y).toEuclideanLin φ⟫_ℝ + 2 * ⟪(A y).toEuclideanLin g, φ⟫_ℝ +
        ⟪g, (A y).toEuclideanLin g⟫_ℝ := by
    rw [map_neg, inner_neg_left, inner_neg_right, neg_neg, map_add, inner_add_left,
      inner_add_right, inner_add_right, hsym, hgf]
    ring
  rw [timeReversalInvolution_apply]
  dsimp only
  rw [statTiltedPotential_apply, reversedTiltedPotential_apply, reversedContactPotential_apply,
    reversedDrift_apply, entropyProdRate_def,
    show -φ - g = -(φ + g) by abel, inner_neg_right, inner_add_right, hliouville, hquad,
    inner_add_left, inner_neg_left]
  ring

/-- The **dual eigenfunction** $\widehat{W}_q(y) = -W_q(y) - \ln(\rho(y)/\rho_0)$
(Corollary 4.24). -/
def dualEigenfunction {E : Type*}
    (ρ₀ : ℝ) (ρ W : E → ℝ) (y : E) : ℝ :=
  -W y - Real.log (ρ y / ρ₀)

@[simp]
theorem dualEigenfunction_apply {E : Type*}
    (ρ₀ : ℝ) (ρ W : E → ℝ) (y : E) :
    dualEigenfunction ρ₀ ρ W y = -W y - Real.log (ρ y / ρ₀) := by
  rfl

/-- Gradient of `dualEigenfunction ρ₀ ρ W`:
$\nabla \widehat{W}_q(y) = -\nabla W_q(y) - \nabla \ln \rho(y)$. -/
theorem gradient_dualEigenfunction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ρ₀ : ℝ} {ρ W : E → ℝ} {y : E} (hρ₀ : 0 < ρ₀)
    (hρ_pos : 0 < ρ y) (hρ_diff : DifferentiableAt ℝ ρ y) (hW_diff : DifferentiableAt ℝ W y) :
    gradient (dualEigenfunction ρ₀ ρ W) y = -gradient W y - logDensityGrad ρ y := by
  have hev : (fun z ↦ Real.log (ρ z / ρ₀)) =ᶠ[𝓝 y] fun z ↦ Real.log (ρ z) - Real.log ρ₀ := by
    filter_upwards [hρ_diff.continuousAt.eventually (Ioi_mem_nhds hρ_pos)] with z hz
    exact Real.log_div hz.ne' hρ₀.ne'
  have hlog : DifferentiableAt ℝ (fun z ↦ Real.log (ρ z / ρ₀)) y :=
    (((hρ_diff.hasFDerivAt.log hρ_pos.ne').sub_const
      (Real.log ρ₀)).congr_of_eventuallyEq hev).differentiableAt
  rw [show dualEigenfunction ρ₀ ρ W = fun z ↦ (-W z) - Real.log (ρ z / ρ₀) from
      funext fun z ↦ dualEigenfunction_apply ρ₀ ρ W z,
    grad_sub_at (f := fun z ↦ -W z) hW_diff.neg hlog, grad_neg_at hW_diff,
    grad_log_div_eq_logDensityGrad hρ₀ hρ_pos hρ_diff]

/-- Pointwise intertwining of the forward and reversed tilted HJB operators on
`dualEigenfunction` (Corollary 4.24). -/
theorem reversedTiltedHJBOperator_dualEigenfunction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (q : ℝ) (W_q : EuclideanSpace ℝ ι → ℝ)
    {y : EuclideanSpace ℝ ι} (hρ₀ : 0 < ρ₀) (hρ_pos : 0 < ρ y)
    (hρ_diff : DifferentiableAt ℝ ρ y) (hW_diff : DifferentiableAt ℝ W_q y)
    (hAsym : (A y).IsSymm)
    (hliouville : ⟪v y, logDensityGrad ρ y⟫_ℝ = -spatialDivergence v y) :
    reversedTiltedHJBOperator γ₀ ρ₀ ρ v A (q + 1) (dualEigenfunction ρ₀ ρ W_q) y =
      tiltedHJBOperator γ₀ ρ₀ ρ v A q W_q y := by
  rw [reversedTiltedHJBOperator_apply, tiltedHJBOperator_apply,
    gradient_dualEigenfunction hρ₀ hρ_pos hρ_diff hW_diff,
    ← statTiltedPotential_comp_timeReversalInvolution γ₀ ρ₀ ρ v A q 0 y
      (-gradient W_q y - logDensityGrad ρ y) hAsym hliouville]
  simp [timeReversalInvolution_apply]

/-- **Eigenvalue correspondence under simplicity** (Corollary 4.24):
$\mu_{\mathrm{fwd}}(q) = \mu_{\mathrm{rev}}(q + 1)$. -/
theorem eigenvalue_duality_of_simple {ι : Type*} [Fintype ι] [DecidableEq ι]
    {γ₀ ρ₀ : ℝ} {ρ : EuclideanSpace ℝ ι → ℝ}
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {q : ℝ} {W_q : EuclideanSpace ℝ ι → ℝ}
    {μ_fwd μ_rev : ℝ → ℝ}
    (hρ₀ : 0 < ρ₀) (hρ_diff : ContDiff ℝ 1 ρ)
    (hρ_bdd : ∃ ρ_min ρ_max : ℝ, 0 < ρ_min ∧ ∀ y, ρ_min ≤ ρ y ∧ ρ y ≤ ρ_max)
    (hAsym : ∀ y, (A y).IsSymm)
    (hliouville : ∀ y, ⟪v y, logDensityGrad ρ y⟫_ℝ = -spatialDivergence v y)
    (hW_diff : ContDiff ℝ 1 W_q)
    (hW_bdd : ∃ C : ℝ, ∀ y, |W_q y| ≤ C)
    (hfwd : ∀ y, tiltedHJBOperator γ₀ ρ₀ ρ v A q W_q y = μ_fwd q)
    (hrev_simple : ∀ (W : EuclideanSpace ℝ ι → ℝ) (c : ℝ), ContDiff ℝ 1 W →
      (∃ C : ℝ, ∀ y, |W y| ≤ C) →
      (∀ y, reversedTiltedHJBOperator γ₀ ρ₀ ρ v A (q + 1) W y = c) →
      c = μ_rev (q + 1)) :
    μ_fwd q = μ_rev (q + 1) := by
  rcases hρ_bdd with ⟨ρ_min, ρ_max, hmin_pos, hρ_bounds⟩
  rcases hW_bdd with ⟨CW, hW_bounds⟩
  rcases bounded_log_div_of_bounds hρ₀ hmin_pos hρ_bounds with ⟨CL, hL_bounds⟩
  have hρ_pos : ∀ y, 0 < ρ y := fun y ↦ lt_of_lt_of_le hmin_pos (hρ_bounds y).1
  have hdual_cd : ContDiff ℝ 1 (dualEigenfunction ρ₀ ρ W_q) := by
    rw [show dualEigenfunction ρ₀ ρ W_q = fun y ↦ -W_q y - Real.log (ρ y / ρ₀) from
      funext fun y ↦ dualEigenfunction_apply ρ₀ ρ W_q y]
    exact hW_diff.neg.sub ((hρ_diff.div_const ρ₀).log fun y ↦ (div_pos (hρ_pos y) hρ₀).ne')
  have hdual_bdd : ∃ C : ℝ, ∀ y, |dualEigenfunction ρ₀ ρ W_q y| ≤ C :=
    ⟨CW + CL, fun y ↦ by
      rw [dualEigenfunction_apply,
        show -W_q y - Real.log (ρ y / ρ₀) = -(W_q y + Real.log (ρ y / ρ₀)) by ring, abs_neg]
      exact (abs_add_le _ _).trans (add_le_add (hW_bounds y) (hL_bounds y))⟩
  refine hrev_simple (dualEigenfunction ρ₀ ρ W_q) (μ_fwd q) hdual_cd hdual_bdd fun y ↦ ?_
  rw [reversedTiltedHJBOperator_dualEigenfunction γ₀ ρ₀ ρ v A q W_q hρ₀ (hρ_pos y)
    (hρ_diff.differentiable one_ne_zero y) (hW_diff.differentiable one_ne_zero y)
    (hAsym y) (hliouville y), hfwd y]

/-- **Contact Gallavotti--Cohen-type fluctuation duality** (Theorem 4.25):
if $\mu_{\mathrm{fwd}}(q) = \mu_{\mathrm{rev}}(q + 1)$ for all $q$,
then $\lambda_{\mathrm{fwd}}(q) = \lambda_{\mathrm{rev}}(q + 1) + \lambda_{\mathrm{fwd}}(-1)$. -/
theorem normalizedSCGF_gc_duality (μ_fwd μ_rev : ℝ → ℝ)
    (hdual : ∀ q, μ_fwd q = μ_rev (q + 1)) (q : ℝ) :
    normalizedSCGF μ_fwd q = normalizedSCGF μ_rev (q + 1) + normalizedSCGF μ_fwd (-1) := by
  have hm1 := hdual (-1)
  norm_num at hm1
  simp only [normalizedSCGF_apply, hdual q, hm1]
  ring

private lemma coboundary_entropyProd_eq_log {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : EuclideanSpace ℝ ι → ℝ} {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {t : ℝ} {y₀ y : EuclideanSpace ℝ ι}
    {γ : ℝ → EuclideanSpace ℝ ι} (hρ_cd : ContDiff ℝ 1 ρ) (hρ_pos : ∀ z, 0 < ρ z)
    (hdiv_cont : Continuous (spatialDivergence v)) (hAsym : ∀ z, (A z).IsSymm)
    (hdeg : ∀ z, (A z).toEuclideanLin (logDensityGrad ρ z) = 0)
    (hliouville : ∀ z, ⟪v z, logDensityGrad ρ z⟫_ℝ = -spatialDivergence v z)
    (ht : 0 ≤ t) (hγ : IsAdmissiblePathOn (fun _ ↦ v) (fun _ ↦ A) 0 t y₀ y γ) :
    ∫ s in (0 : ℝ)..t, entropyProdRate ρ v A (γ s) = Real.log (ρ y₀ / ρ y) := by
  have ha : ∀ z, entropyProdRate ρ v A z = spatialDivergence v z := fun z ↦ by
    rw [entropyProdRate_def, hdeg z, inner_zero_right, mul_zero, zero_sub, neg_neg]
  rw [isAdmissiblePathOn_iff] at hγ
  rcases hγ with ⟨hcd, hy0, hyt, hmem⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hy0.symm.trans hyt, div_self (hρ_pos y).ne']
  · have hlog_cd : ContDiff ℝ 1 (fun z ↦ -Real.log (ρ z)) :=
      (hρ_cd.log fun z ↦ (hρ_pos z).ne').neg
    have hγ_cont : ContinuousOn γ (Icc 0 t) := by simpa [uIcc_of_le ht] using hcd.continuousOn
    have hint : IntervalIntegrable (fun s ↦ entropyProdRate ρ v A (γ s)) volume 0 t := by
      rw [show (fun s ↦ entropyProdRate ρ v A (γ s)) = fun s ↦ spatialDivergence v (γ s) from
        funext fun s ↦ ha (γ s)]
      exact (hdiv_cont.comp_continuousOn hγ_cont).intervalIntegrable_of_Icc ht
    have hderiv : ∀ s ∈ Ioo 0 t,
        HasDerivAt (fun τ ↦ -Real.log (ρ (γ τ))) (entropyProdRate ρ v A (γ s)) s := by
      intro s hs
      have hγs := (hcd.contDiffAt (by
        rw [uIcc_of_le ht]; exact Icc_mem_nhds hs.1 hs.2)).differentiableAt one_ne_zero
      have hls : HasDerivAt (fun τ ↦ -Real.log (ρ (γ τ)))
          (-⟪logDensityGrad ρ (γ s), deriv γ s⟫_ℝ) s := by
        have hd_log := (hρ_cd.differentiable one_ne_zero (γ s)).log (hρ_pos (γ s)).ne'
        have hd := (hd_log.hasFDerivAt.comp_hasDerivAt s hγs.hasDerivAt).neg
        rwa [← inner_gradient_left, ← logDensityGrad_apply] at hd
      obtain ⟨u, hu⟩ := hmem s (Ioo_subset_Icc_self hs)
      have hdu : deriv γ s = (A (γ s)).toEuclideanLin u + v (γ s) := eq_add_of_sub_eq hu.symm
      have hgv : ⟪logDensityGrad ρ (γ s), v (γ s)⟫_ℝ = ⟪v (γ s), logDensityGrad ρ (γ s)⟫_ℝ :=
        real_inner_comm _ _
      have hdot : ⟪logDensityGrad ρ (γ s), deriv γ s⟫_ℝ = -spatialDivergence v (γ s) := by
        rw [hdu, inner_add_right, inner_symm_apply (hAsym (γ s)), hdeg (γ s), inner_zero_right,
          zero_add, hgv, hliouville (γ s)]
      rwa [hdot, neg_neg, ← ha (γ s)] at hls
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (hlog_cd.continuous.comp_continuousOn hγ_cont) hderiv hint
    dsimp only [Function.comp_def] at hftc
    rw [hftc, hy0, hyt, Real.log_div (hρ_pos y₀).ne' (hρ_pos y).ne']
    ring

private lemma scgf_limit_zero_of_coboundary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : EuclideanSpace ℝ ι → ℝ} {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω}
    {Γ : ℝ → Ω → ℝ → EuclideanSpace ℝ ι} {y₀ y : ℝ → Ω → EuclideanSpace ℝ ι}
    {ρ_min ρ_max : ℝ} (q : ℝ) (hρ_cd : ContDiff ℝ 1 ρ) (hmin_pos : 0 < ρ_min)
    (hρ_bounds : ∀ z, ρ_min ≤ ρ z ∧ ρ z ≤ ρ_max) (hdiv_cont : Continuous (spatialDivergence v))
    (hAsym : ∀ z, (A z).IsSymm) (hdeg : ∀ z, (A z).toEuclideanLin (logDensityGrad ρ z) = 0)
    (hliouville : ∀ z, ⟪v z, logDensityGrad ρ z⟫_ℝ = -spatialDivergence v z)
    (hprob : ∀ᶠ t in atTop, IsProbabilityMeasure (P t))
    (ht0 : ∀ᶠ (t : ℝ) in atTop, 0 ≤ t)
    (hmeas : ∀ᶠ t in atTop,
      AEStronglyMeasurable (fun ω ↦ ∫ s in (0 : ℝ)..t, entropyProdRate ρ v A (Γ t ω s)) (P t))
    (hadm : ∀ᶠ t in atTop,
      ∀ᵐ ω ∂(P t), IsAdmissiblePathOn (fun _ ↦ v) (fun _ ↦ A) 0 t (y₀ t ω) (y t ω) (Γ t ω)) :
    Tendsto (fun t ↦ (1 / t) * Real.log (∫ ω,
      Real.exp (q * ∫ s in (0 : ℝ)..t, entropyProdRate ρ v A (Γ t ω s)) ∂(P t)))
      atTop (𝓝 0) := by
  have hρ_pos : ∀ z, 0 < ρ z := fun z ↦ lt_of_lt_of_le hmin_pos (hρ_bounds z).1
  have hmax_pos : 0 < ρ_max := lt_of_lt_of_le hmin_pos ((hρ_bounds 0).1.trans (hρ_bounds 0).2)
  let B : ℝ := Real.log (ρ_max / ρ_min)
  have hbound : ∀ a b : EuclideanSpace ℝ ι, |Real.log (ρ a / ρ b)| ≤ B := fun a b ↦ by
    have h1 : ρ_min / ρ_max ≤ ρ a / ρ b := calc
      ρ_min / ρ_max ≤ ρ_min / ρ b :=
        div_le_div_of_nonneg_left hmin_pos.le (hρ_pos b) (hρ_bounds b).2
      _ ≤ ρ a / ρ b := div_le_div_of_nonneg_right (hρ_bounds a).1 (hρ_pos b).le
    have h2 : ρ a / ρ b ≤ ρ_max / ρ_min := calc
      ρ a / ρ b ≤ ρ_max / ρ b := div_le_div_of_nonneg_right (hρ_bounds a).2 (hρ_pos b).le
      _ ≤ ρ_max / ρ_min := div_le_div_of_nonneg_left hmax_pos.le hmin_pos (hρ_bounds b).1
    have hlo : -B ≤ Real.log (ρ a / ρ b) := by
      rw [show -B = Real.log (ρ_min / ρ_max) by
        dsimp [B]; rw [← Real.log_inv (ρ_max / ρ_min), inv_div] ]
      exact Real.log_le_log (div_pos hmin_pos hmax_pos) h1
    exact abs_le.mpr ⟨hlo, Real.log_le_log (div_pos (hρ_pos a) (hρ_pos b)) h2⟩
  have htop : ∀ᶠ t in atTop,
      -(|q| * B / t) ≤ (1 / t) * Real.log (∫ ω,
        Real.exp (q * ∫ s in (0 : ℝ)..t, entropyProdRate ρ v A (Γ t ω s)) ∂(P t)) ∧
      (1 / t) * Real.log (∫ ω,
        Real.exp (q * ∫ s in (0 : ℝ)..t, entropyProdRate ρ v A (Γ t ω s)) ∂(P t)) ≤
        |q| * B / t := by
    filter_upwards [hprob, ht0, hmeas, hadm, eventually_gt_atTop (0 : ℝ)] with
      t ht_prob ht_nn ht_meas ht_adm ht_pos
    have hle_ae : ∀ᵐ ω ∂(P t),
        Real.exp (-(|q| * B)) ≤
          Real.exp (q * ∫ s in (0 : ℝ)..t, entropyProdRate ρ v A (Γ t ω s)) ∧
        Real.exp (q * ∫ s in (0 : ℝ)..t, entropyProdRate ρ v A (Γ t ω s)) ≤
          Real.exp (|q| * B) := by
      filter_upwards [ht_adm] with ω hω
      have hv := coboundary_entropyProd_eq_log hρ_cd hρ_pos hdiv_cont hAsym hdeg hliouville
        ht_nn hω
      have habs : |q * ∫ s in (0 : ℝ)..t, entropyProdRate ρ v A (Γ t ω s)| ≤ |q| * B := by
        rw [hv, abs_mul]; exact mul_le_mul_of_nonneg_left (hbound _ _) (abs_nonneg q)
      rcases abs_le.mp habs with ⟨h1, h2⟩
      exact ⟨Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2⟩
    have hf_int : Integrable
        (fun ω ↦ Real.exp (q * ∫ s in (0 : ℝ)..t, entropyProdRate ρ v A (Γ t ω s))) (P t) :=
      Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable (ht_meas.const_mul q))
        (Real.exp (|q| * B)) (hle_ae.mono fun _ h ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact h.2)
    have hlo : Real.exp (-(|q| * B)) ≤
        ∫ ω, Real.exp (q * ∫ s in (0 : ℝ)..t, entropyProdRate ρ v A (Γ t ω s)) ∂(P t) := by
      calc Real.exp (-(|q| * B)) = ∫ _ : Ω, Real.exp (-(|q| * B)) ∂(P t) := by
            simp [integral_const]
        _ ≤ _ := integral_mono_ae (integrable_const _) hf_int (hle_ae.mono fun _ h ↦ h.1)
    have hhi : ∫ ω, Real.exp (q * ∫ s in (0 : ℝ)..t, entropyProdRate ρ v A (Γ t ω s)) ∂(P t) ≤
        Real.exp (|q| * B) := by
      calc _ ≤ ∫ _ : Ω, Real.exp (|q| * B) ∂(P t) :=
            integral_mono_ae hf_int (integrable_const _) (hle_ae.mono fun _ h ↦ h.2)
        _ = Real.exp (|q| * B) := by simp [integral_const]
    have hlog_lo : -(|q| * B) ≤ Real.log (∫ ω,
        Real.exp (q * ∫ s in (0 : ℝ)..t, entropyProdRate ρ v A (Γ t ω s)) ∂(P t)) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlo
    have hlog_hi : Real.log (∫ ω,
        Real.exp (q * ∫ s in (0 : ℝ)..t, entropyProdRate ρ v A (Γ t ω s)) ∂(P t)) ≤ |q| * B := by
      simpa [Real.log_exp] using Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hlo) hhi
    have hinv_nn : 0 ≤ (1 / t) := (div_pos one_pos ht_pos).le
    exact
      ⟨by simpa [div_eq_mul_inv, mul_comm, mul_neg] using mul_le_mul_of_nonneg_left hlog_lo hinv_nn,
        by simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_left hlog_hi hinv_nn⟩
  have hlim_hi : Tendsto (fun t : ℝ ↦ |q| * B / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlim_hi.neg) hlim_hi
    (htop.mono fun _ h ↦ h.1) (htop.mono fun _ h ↦ h.2)

private lemma hjb_deg_quad_kill {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hAsym : A.IsSymm) {g : EuclideanSpace ℝ ι}
    (hdeg : A.toEuclideanLin g = 0) (c : ℝ) (φ : EuclideanSpace ℝ ι) :
    ⟪φ + c • g, A.toEuclideanLin (φ + c • g)⟫_ℝ = ⟪φ, A.toEuclideanLin φ⟫_ℝ := by
  rw [map_add, map_smul, hdeg, smul_zero, add_zero, inner_add_left,
    real_inner_smul_left, inner_symm_apply hAsym g φ, hdeg, inner_zero_right, mul_zero, add_zero]

/-- **Reversible degeneracy case ($A g = 0$) and detailed balance** (Corollary 4.27). -/
theorem reversible_degeneracy_case {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ) :
    (∀ y, (A y).toEuclideanLin (logDensityGrad ρ y) = 0 →
      entropyProdRate ρ v A y = -(-spatialDivergence v y) ∧ reversedDrift ρ v A y = -v y) ∧
    (∀ {t : ℝ} {y₀ y : EuclideanSpace ℝ ι} {γ : ℝ → EuclideanSpace ℝ ι},
      ContDiff ℝ 1 ρ → (∀ z, 0 < ρ z) → Continuous (spatialDivergence v) →
      (∀ z, (A z).IsSymm) → (∀ z, (A z).toEuclideanLin (logDensityGrad ρ z) = 0) →
      (∀ z, ⟪v z, logDensityGrad ρ z⟫_ℝ = -spatialDivergence v z) → 0 ≤ t →
      IsAdmissiblePathOn (fun _ ↦ v) (fun _ ↦ A) 0 t y₀ y γ →
      ∫ s in (0 : ℝ)..t, entropyProdRate ρ v A (γ s) = Real.log (ρ y₀ / ρ y)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω}
      {Γ : ℝ → Ω → ℝ → EuclideanSpace ℝ ι} {y₀ y : ℝ → Ω → EuclideanSpace ℝ ι}
      {ρ_min ρ_max : ℝ} (q : ℝ),
      ContDiff ℝ 1 ρ → 0 < ρ_min → (∀ z, ρ_min ≤ ρ z ∧ ρ z ≤ ρ_max) →
      Continuous (spatialDivergence v) → (∀ z, (A z).IsSymm) →
      (∀ z, (A z).toEuclideanLin (logDensityGrad ρ z) = 0) →
      (∀ z, ⟪v z, logDensityGrad ρ z⟫_ℝ = -spatialDivergence v z) →
      (∀ᶠ t in atTop, IsProbabilityMeasure (P t)) →
      (∀ᶠ (t : ℝ) in atTop, 0 ≤ t) →
      (∀ᶠ t in atTop,
        AEStronglyMeasurable (fun ω ↦ ∫ s in (0 : ℝ)..t, entropyProdRate ρ v A (Γ t ω s))
          (P t)) →
      (∀ᶠ t in atTop,
        ∀ᵐ ω ∂(P t), IsAdmissiblePathOn (fun _ ↦ v) (fun _ ↦ A) 0 t (y₀ t ω) (y t ω)
          (Γ t ω)) →
      Tendsto (fun t ↦ (1 / t) * Real.log (∫ ω,
        Real.exp (q * ∫ s in (0 : ℝ)..t, entropyProdRate ρ v A (Γ t ω s)) ∂(P t)))
        atTop (𝓝 0)) ∧
    (∀ {γ₀ ρ₀ : ℝ} {μ_fwd μ_rev : ℝ → ℝ} {W₀ W₀_rev : EuclideanSpace ℝ ι → ℝ}
      {ρ_min ρ_max : ℝ} (q : ℝ),
      0 < ρ₀ → ContDiff ℝ 1 ρ → 0 < ρ_min → (∀ z, ρ_min ≤ ρ z ∧ ρ z ≤ ρ_max) →
      (∀ z, (A z).IsSymm) → (∀ z, (A z).toEuclideanLin (logDensityGrad ρ z) = 0) →
      (∀ z, ⟪v z, logDensityGrad ρ z⟫_ℝ = -spatialDivergence v z) →
      ContDiff ℝ 1 W₀ → (∃ C : ℝ, ∀ z, |W₀ z| ≤ C) →
      (∀ z, tiltedHJBOperator γ₀ ρ₀ ρ v A 0 W₀ z = μ_fwd 0) →
      (∀ (W : EuclideanSpace ℝ ι → ℝ) (c : ℝ), ContDiff ℝ 1 W →
        (∃ C : ℝ, ∀ z, |W z| ≤ C) →
        (∀ z, tiltedHJBOperator γ₀ ρ₀ ρ v A q W z = c) → c = μ_fwd q) →
      ContDiff ℝ 1 W₀_rev → (∃ C : ℝ, ∀ z, |W₀_rev z| ≤ C) →
      (∀ z, reversedTiltedHJBOperator γ₀ ρ₀ ρ v A 0 W₀_rev z = μ_rev 0) →
      (∀ (W : EuclideanSpace ℝ ι → ℝ) (c : ℝ), ContDiff ℝ 1 W →
        (∃ C : ℝ, ∀ z, |W z| ≤ C) →
        (∀ z, reversedTiltedHJBOperator γ₀ ρ₀ ρ v A q W z = c) → c = μ_rev q) →
      normalizedSCGF μ_fwd q = 0 ∧ normalizedSCGF μ_rev q = 0) ∧
    (∀ y, v y = (1 / 2 : ℝ) • (A y).toEuclideanLin (logDensityGrad ρ y) →
      ⟪v y, logDensityGrad ρ y⟫_ℝ = -spatialDivergence v y →
      entropyProdRate ρ v A y = 0 ∧ reversedDrift ρ v A y = v y) := by
  have ha : ∀ y, (A y).toEuclideanLin (logDensityGrad ρ y) = 0 →
      entropyProdRate ρ v A y = -(-spatialDivergence v y) ∧ reversedDrift ρ v A y = -v y :=
    fun y hdeg ↦ ⟨by rw [entropyProdRate_def, hdeg, inner_zero_right, mul_zero, zero_sub],
      by rw [reversedDrift_apply, hdeg, add_zero]⟩
  refine ⟨ha, fun h1 h2 h3 h4 h5 h6 h7 h8 ↦
      coboundary_entropyProd_eq_log h1 h2 h3 h4 h5 h6 h7 h8,
    fun q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ↦
      scgf_limit_zero_of_coboundary q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11, ?_, ?_⟩
  · intro γ₀ ρ₀ μ_fwd μ_rev W₀ W₀_rev ρ_min ρ_max q hρ₀ hρ_cd hmin_pos hρ_bounds hAsym hdeg
      hliouville hW₀_cd hW₀_bdd hW₀_eig hfwd_simple hW₀r_cd hW₀r_bdd hW₀r_eig hrev_simple
    have hρ_pos : ∀ z, 0 < ρ z := fun z ↦ lt_of_lt_of_le hmin_pos (hρ_bounds z).1
    rcases bounded_log_div_of_bounds hρ₀ hmin_pos hρ_bounds with ⟨CL, hL_bounds⟩
    have hlog_cd : ContDiff ℝ 1 (fun z ↦ Real.log (ρ z / ρ₀)) :=
      (hρ_cd.div_const ρ₀).log fun z ↦ (div_pos (hρ_pos z) hρ₀).ne'
    have hgrad_shift : ∀ (W : EuclideanSpace ℝ ι → ℝ) (c : ℝ) (z : EuclideanSpace ℝ ι),
        DifferentiableAt ℝ W z →
        gradient (fun u ↦ W u + c * Real.log (ρ u / ρ₀)) z =
          gradient W z + c • logDensityGrad ρ z := fun W c z hW ↦ by
      have hlg := hlog_cd.differentiable one_ne_zero z
      rw [grad_add_at hW (hlg.const_mul c), grad_smul_at hlg,
        grad_log_div_eq_logDensityGrad hρ₀ (hρ_pos z) (hρ_cd.differentiable one_ne_zero z)]
    have mk_shift : ∀ (W : EuclideanSpace ℝ ι → ℝ) (c : ℝ), ContDiff ℝ 1 W →
        (∃ C : ℝ, ∀ z, |W z| ≤ C) →
        ContDiff ℝ 1 (fun z ↦ W z + c * Real.log (ρ z / ρ₀)) ∧
          (∃ C : ℝ, ∀ z, |W z + c * Real.log (ρ z / ρ₀)| ≤ C) := by
      intro W c hW ⟨CW, hCW⟩
      refine ⟨hW.add (contDiff_const.mul hlog_cd), ⟨CW + |c| * CL, fun z ↦ ?_⟩⟩
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      exact add_le_add (hCW z) (mul_le_mul_of_nonneg_left (hL_bounds z) (abs_nonneg c))
    obtain ⟨hWq_cd, hWq_bdd⟩ := mk_shift W₀ q hW₀_cd hW₀_bdd
    obtain ⟨hWqr_cd, hWqr_bdd⟩ := mk_shift W₀_rev (-q) hW₀r_cd hW₀r_bdd
    have hfwd_eq : μ_fwd q = μ_fwd 0 := (hfwd_simple _ (μ_fwd 0) hWq_cd hWq_bdd fun z ↦ by
      rw [tiltedHJBOperator_apply, statTiltedPotential_apply,
        hgrad_shift W₀ q z (hW₀_cd.differentiable one_ne_zero z), inner_add_right,
        real_inner_smul_right, hliouville z, hjb_deg_quad_kill (hAsym z) (hdeg z),
        (ha z (hdeg z)).1]
      have h0 := hW₀_eig z
      rw [tiltedHJBOperator_apply, statTiltedPotential_apply, zero_mul, add_zero] at h0
      linarith).symm
    have hrev_eq : μ_rev q = μ_rev 0 := (hrev_simple _ (μ_rev 0) hWqr_cd hWqr_bdd fun z ↦ by
      rw [reversedTiltedHJBOperator_apply, reversedTiltedPotential_apply,
        reversedContactPotential_apply, (ha z (hdeg z)).2, (ha z (hdeg z)).1,
        hgrad_shift W₀_rev (-q) z (hW₀r_cd.differentiable one_ne_zero z), inner_add_right,
        real_inner_smul_right, inner_neg_left, inner_neg_left, hliouville z,
        hjb_deg_quad_kill (hAsym z) (hdeg z)]
      have h0 := hW₀r_eig z
      rw [reversedTiltedHJBOperator_apply, reversedTiltedPotential_apply,
        reversedContactPotential_apply, (ha z (hdeg z)).2, zero_mul, add_zero,
        inner_neg_left] at h0
      linarith).symm
    exact ⟨by simp [normalizedSCGF_apply, hfwd_eq], by simp [normalizedSCGF_apply, hrev_eq]⟩
  · intro y hv_db hliouville
    have he : entropyProdRate ρ v A y = 0 := by
      rw [entropyProdRate_def, ← hliouville, hv_db, real_inner_smul_left,
        real_inner_comm ((A y).toEuclideanLin (logDensityGrad ρ y)) (logDensityGrad ρ y)]
      ring
    exact ⟨he, by rw [reversedDrift_apply, hv_db]; module⟩

end FluctuationDuality

/-! ### Section 5: Geometric Essence and Verified Counterexamples -/

section GeometricEssence

/-- **Rate function as contact-form integral** (Section 5): along any $C^1$ curve
$(\gamma, \phi)$ on $[0, t]$ ($t \ge 0$), `constraintAction H 0 t γ φ` equals minus the integral
of the pullback of `contactOneForm H` along $s \mapsto (s, \gamma(s), \phi(s))$. -/
theorem constraintAction_eq_neg_integral_pullback {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H : ℝ → E → E → ℝ) {t : ℝ} (ht : 0 ≤ t) {γ φ : ℝ → E}
    (hγ : ContDiffOn ℝ 1 γ (uIcc 0 t)) (hφ : ContDiffOn ℝ 1 φ (uIcc 0 t)) :
    constraintAction H 0 t γ φ =
      -∫ s in (0 : ℝ)..t, (contactOneForm H (s, γ s, φ s)).compContinuousLinearMap
        (fderiv ℝ (fun τ ↦ (τ, γ τ, φ τ)) s) ![1] := by
  rw [constraintAction_def, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_ae ?_
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact .of_forall fun s hs ↦ by simp at hs
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with s hne hs
    rw [uIoc_of_le ht_pos.le] at hs
    have hnhds : uIcc 0 t ∈ 𝓝 s := by
      rw [uIcc_of_le ht_pos.le]; exact Icc_mem_nhds hs.1 (lt_of_le_of_ne hs.2 hne)
    rw [pullback_contactOneForm_curve H ((hγ.contDiffAt hnhds).differentiableAt one_ne_zero)
      ((hφ.contDiffAt hnhds).differentiableAt one_ne_zero), neg_neg]

/-- On admissible paths with Legendrian momentum $\phi = A^+(\dot\gamma - v)$, `charVelocity`
recovers $\dot\gamma$, `constraintAction` equals `pathAction`, and for $C^1$ $\phi$ on $[0, t]$,
`pathAction` equals minus the pullback integral of `contactOneForm` (Section 5). -/
theorem constraintAction_quadContactPotential_eq_pathAction {ι : Type*} [Fintype ι]
    [DecidableEq ι] (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ) {t : ℝ} (ht : 0 ≤ t)
    {y₀ y : EuclideanSpace ℝ ι} {γ φ : ℝ → EuclideanSpace ℝ ι}
    (hγ : IsAdmissiblePathOn v A 0 t y₀ y γ)
    (hAsym : ∀ s ∈ Icc 0 t, (A s (γ s)).IsSymm)
    (hφ_eq : ∀ s ∈ Icc 0 t,
      φ s = (A s (γ s)).hermitianPseudoInverse.toEuclideanLin (deriv γ s - v s (γ s))) :
    (∀ s ∈ Icc 0 t, charVelocity v A s (γ s) (φ s) = deriv γ s) ∧
      constraintAction (quadContactPotential H₀ v A) 0 t γ φ = pathAction H₀ v A 0 t γ ∧
      (ContDiffOn ℝ 1 φ (uIcc 0 t) →
        pathAction H₀ v A 0 t γ =
          -∫ s in (0 : ℝ)..t,
            (contactOneForm (quadContactPotential H₀ v A)
              (s, γ s, φ s)).compContinuousLinearMap
              (fderiv ℝ (fun τ ↦ (τ, γ τ, φ τ)) s) ![1]) := by
  rw [isAdmissiblePathOn_iff] at hγ
  rcases hγ with ⟨hcd, _, _, hmem⟩
  have hchar : ∀ s ∈ Icc 0 t, charVelocity v A s (γ s) (φ s) = deriv γ s := fun s hs ↦ by
    rw [hφ_eq s hs]
    exact charVelocity_pseudoInverse_eq_of_mem_range v A (hAsym s hs) (hmem s hs)
  have hact : constraintAction (quadContactPotential H₀ v A) 0 t γ φ =
      pathAction H₀ v A 0 t γ := by
    rw [constraintAction_def, pathAction_def]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_cc : s ∈ Icc 0 t := by simpa [uIcc_of_le ht] using hs
    rw [hφ_eq s hs_cc]
    exact constraintLagrangian_quadContactPotential_pseudoInverse H₀ v A (hAsym s hs_cc)
  exact ⟨hchar, hact, fun hφ_cd ↦
    hact.symm.trans (constraintAction_eq_neg_integral_pullback
      (quadContactPotential H₀ v A) ht hcd hφ_cd)⟩

private lemma hjPullbackForm_apply_singleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (H : ℝ → E → E → ℝ)
    {S : ℝ → E → ℝ} {q : ℝ × E} (hS : ContDiffAt ℝ 2 (Function.uncurry S) q)
    (v : ℝ × E) :
    hjPullbackForm H S q ![v] =
      H q.1 q.2 (gradient (S q.1) q.2) * v.1 - ⟪gradient (S q.1) q.2, v.2⟫_ℝ := by
  have hS_d := (hS.of_le (by norm_num)).differentiableAt one_ne_zero
  have hdt : fderiv ℝ (Function.uncurry S) q (1, (0 : E)) = deriv (fun s ↦ S s q.2) q.1 :=
    (hS_d.hasFDerivAt.comp_hasDerivAt q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv.symm
  have hdx : fderiv ℝ (Function.uncurry S) q (0, v.2) = ⟪gradient (S q.1) q.2, v.2⟫_ℝ := by
    have hp : HasFDerivAt (fun x : E ↦ (q.1, x)) (ContinuousLinearMap.inr ℝ ℝ E) q.2 :=
      (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
    have hg : gradient (S q.1) q.2 = (toDual ℝ E).symm
        ((fderiv ℝ (Function.uncurry S) q).comp (ContinuousLinearMap.inr ℝ ℝ E)) :=
      (hasGradientAt_iff_hasFDerivAt.mpr (by simpa [Function.comp_def,
        LinearIsometryEquiv.apply_symm_apply] using hS_d.hasFDerivAt.comp q.2 hp)).gradient
    rw [hg, toDual_symm_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  have hfS : fderiv ℝ (Function.uncurry S) q v =
      deriv (fun s ↦ S s q.2) q.1 * v.1 + ⟪gradient (S q.1) q.2, v.2⟫_ℝ := by
    conv_lhs => rw [show v = v.1 • (1, (0 : E)) + (0, v.2) by ext <;> simp]
    simp only [map_add, map_smul, smul_eq_mul, hdt, hdx]
    ring
  rw [hjPullbackForm_eq H hS]
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ← vec1_const, TauCeti.differentialOneForm_apply, fderiv_fst, ContinuousLinearMap.coe_fst',
    hfS]
  ring

/-- **Exact vanishing criterion for the Legendrian pullback**
(clarifying Section 5): `hjPullbackForm H S q = 0` holds iff **both**
$H(t, y, \nabla S) = 0$ **and** $\nabla_y S(t, y) = 0$. -/
theorem hjPullbackForm_eq_zero_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (H : ℝ → E → E → ℝ)
    {S : ℝ → E → ℝ} {q : ℝ × E} (hS : ContDiffAt ℝ 2 (Function.uncurry S) q) :
    hjPullbackForm H S q = 0 ↔
      H q.1 q.2 (gradient (S q.1) q.2) = 0 ∧ gradient (S q.1) q.2 = 0 := by
  constructor
  · intro hz
    have h1 : hjPullbackForm H S q ![(1, 0)] = 0 := by rw [hz]; rfl
    rw [hjPullbackForm_apply_singleton H hS] at h1
    simp only [mul_one, inner_zero_right, sub_zero] at h1
    have h2 : hjPullbackForm H S q ![(0, gradient (S q.1) q.2)] = 0 := by rw [hz]; rfl
    rw [hjPullbackForm_apply_singleton H hS] at h2
    simp only [mul_zero, zero_sub, neg_eq_zero, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
      norm_eq_zero] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨hH0, hgrad0⟩
    ext v
    rw [vec1_fun_eq v, hjPullbackForm_apply_singleton H hS, hH0, hgrad0]
    simp

/-- **Legendrian equivalence for the Hamilton--Jacobi equation** (Section 5):
combines `hjPullbackForm H S q + dS(q) = 0 ↔ ∂_t S + H = 0` with `hjPullbackForm_eq_zero_iff` and
the time-direction evaluation `hjPullbackForm H S q ![(1, 0)] = H(t, y, ∇S)`. -/
theorem hjPullbackForm_legendrian_equivalence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (H : ℝ → E → E → ℝ)
    {S : ℝ → E → ℝ} {q : ℝ × E} (hS : ContDiffAt ℝ 2 (Function.uncurry S) q) :
    (hjPullbackForm H S q + TauCeti.differentialOneForm ℝ (Function.uncurry S) q = 0 ↔
        deriv (fun s ↦ S s q.2) q.1 + H q.1 q.2 (gradient (S q.1) q.2) = 0) ∧
      (hjPullbackForm H S q = 0 ↔
        H q.1 q.2 (gradient (S q.1) q.2) = 0 ∧ gradient (S q.1) q.2 = 0) ∧
      hjPullbackForm H S q ![(1, 0)] = H q.1 q.2 (gradient (S q.1) q.2) := by
  refine ⟨?_, hjPullbackForm_eq_zero_iff H hS, ?_⟩
  · rw [add_eq_zero_iff_eq_neg]
    exact hjPullbackForm_eq_neg_differentialOneForm_iff H hS
  · rw [hjPullbackForm_apply_singleton H hS]; simp

/-- **Counterexample to Eqs. (5.5)–(5.6)**:
on the `StandingAssumptions (Fin 1)` system with $\gamma_0 = 1, \rho_0 = 1, \rho \equiv e,
v \equiv 0, A \equiv 1, W_q \equiv 0$, $\mathcal{H}_q[W_q] \equiv 1 = \mu(q)$ and
$\inf_W \sup_y \mathcal{H}_q[W] = 1$, whereas $\varepsilon_q|_{\phi=\nabla W_q} = -1 \neq 1$ and
$\inf_W \sup_y \varepsilon_q|_{\phi=\nabla W} = -1 \neq 1$. -/
theorem eq_mu_as_contact_rate_and_convexity_counterexample :
    let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ Real.exp 1
    let v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
    let A : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let W_q : EuclideanSpace ℝ (Fin 1) → ℝ := 0
    let Hq : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun q ↦ tiltedContactPotential
        (quadContactPotential (fun _ z ↦ statZeroOrderPotential 1 1 ρ z)
          (fun _ z ↦ v z) (fun _ z ↦ A z)) (entropyProdRate ρ v A) q
    (∃ st : StandingAssumptions (Fin 1), st.γ₀ = 1 ∧ st.ρ₀ = 1 ∧ st.ρ = ρ ∧
        st.v = (fun _ ↦ v) ∧ st.A = (fun _ ↦ A)) ∧
      (∀ q y, tiltedHJBOperator 1 1 ρ v A q W_q y = 1) ∧
      (∀ q, sInf ((fun W : EuclideanSpace ℝ (Fin 1) → ℝ ↦ sSup (Set.range fun y ↦
        (tiltedHJBOperator 1 1 ρ v A q W y : EReal))) '' {W | ContDiff ℝ 1 W}) = (1 : EReal)) ∧
      (∀ q, sInf ((fun W : EuclideanSpace ℝ (Fin 1) → ℝ ↦
        sSup (Set.range (tiltedHJBOperator 1 1 ρ v A q W))) ''
        {W | ContDiff ℝ 1 W ∧ BddAbove (Set.range (tiltedHJBOperator 1 1 ρ v A q W))}) = 1) ∧
      (∀ q t y, constraintOp (Hq q) t y (gradient W_q y) = -1 ∧ (-1 : ℝ) ≠ 1) ∧
      (∀ q t, sInf ((fun W : EuclideanSpace ℝ (Fin 1) → ℝ ↦ sSup (Set.range fun y ↦
        (constraintOp (Hq q) t y (gradient W y) : EReal))) '' {W | ContDiff ℝ 1 W}) =
          (-1 : EReal) ∧ (-1 : EReal) ≠ (1 : EReal)) ∧
      (∀ q t, sInf ((fun W : EuclideanSpace ℝ (Fin 1) → ℝ ↦ sSup (Set.range fun y ↦
        constraintOp (Hq q) t y (gradient W y))) ''
        {W | ContDiff ℝ 1 W ∧ BddAbove (Set.range fun y ↦
          constraintOp (Hq q) t y (gradient W y))}) = -1 ∧ (-1 : ℝ) ≠ 1) ∧
      deriv (fun s ↦ (fun τ (z : EuclideanSpace ℝ (Fin 1)) ↦ W_q z - 1 * τ) s 0) 0 = -1 := by
  intro ρ v A W_q Hq
  have he0 : ∀ z, entropyProdRate ρ v A z = 0 := fun z ↦ by
    have hg : logDensityGrad ρ z = 0 := by
      rw [logDensityGrad_apply, show (fun u ↦ Real.log (ρ u)) = fun _ ↦ (1 : ℝ) from
        funext fun _ ↦ Real.log_exp 1, grad_const_eq_zero]
    rw [entropyProdRate_def, hg, inner_zero_left, mul_zero, zero_sub,
      show v = (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) from rfl,
      spatialDivergence_def]
    simp
  have hstat1 : ∀ z, statZeroOrderPotential 1 1 ρ z = 1 := fun z ↦ by simp [ρ, Real.log_exp]
  have hH_val : ∀ q (W : EuclideanSpace ℝ (Fin 1) → ℝ) y,
      tiltedHJBOperator 1 1 ρ v A q W y = 1 + (1 / 2 : ℝ) * ‖gradient W y‖ ^ 2 := fun q W y ↦ by
    rw [tiltedHJBOperator_apply, statTiltedPotential_apply, hstat1 y, he0 y, mul_zero, add_zero]
    simp [v, A]
  have hcon_val : ∀ q t (W : EuclideanSpace ℝ (Fin 1) → ℝ) y,
      constraintOp (Hq q) t y (gradient W y) = (1 / 2 : ℝ) * ‖gradient W y‖ ^ 2 - 1 := by
    intro q t W y
    have heq_fn : (fun φ' ↦ Hq q t y φ') =
        fun φ' ↦ quadContactPotential (fun _ z ↦ statZeroOrderPotential 1 1 ρ z)
          (fun _ z ↦ v z) (fun _ z ↦ A z) t y φ' + q * entropyProdRate ρ v A y :=
      funext fun φ' ↦ tiltedContactPotential_apply ..
    have hgrad_con : gradient (fun φ' ↦ Hq q t y φ') (gradient W y) =
        charVelocity (fun _ z ↦ v z) (fun _ z ↦ A z) t y (gradient W y) := by
      rw [heq_fn,
        grad_add_at (hasGradientAt_quadContactPotential _ _ _ (by simp [A])).differentiableAt
          (differentiableAt_const _),
        grad_const_eq_zero, add_zero, gradient_quadContactPotential _ _ _ (by simp [A])]
    have hpt : Hq q t y (gradient W y) =
        quadContactPotential (fun _ z ↦ statZeroOrderPotential 1 1 ρ z)
          (fun _ z ↦ v z) (fun _ z ↦ A z) t y (gradient W y) + q * entropyProdRate ρ v A y :=
      tiltedContactPotential_apply ..
    rw [constraintOp_def, hgrad_con, charVelocity_apply, hpt, quadContactPotential_apply,
      hstat1 y, he0 y]
    simp [v, A]
    ring
  have hW0_cd : ContDiff ℝ 1 W_q := contDiff_const
  have hW0_grad : ∀ y, gradient W_q y = 0 := fun y ↦ grad_const_eq_zero 0 y
  refine ⟨⟨constFin1Standing, rfl, rfl, rfl, rfl, rfl⟩,
    fun q y ↦ by rw [hH_val, hW0_grad]; simp,
    fun q ↦ sInf_sSup_ereal_eq_const (fun W y ↦ tiltedHJBOperator 1 1 ρ v A q W y) W_q 0 1
      hW0_cd (fun y ↦ by rw [hH_val, hW0_grad]; simp)
      (fun W ↦ by rw [hH_val]; linarith [sq_nonneg ‖gradient W 0‖]),
    fun q ↦ sInf_sSup_real_eq_const (fun W y ↦ tiltedHJBOperator 1 1 ρ v A q W y) W_q 0 1
      hW0_cd (fun y ↦ by rw [hH_val, hW0_grad]; simp)
      (fun W ↦ by rw [hH_val]; linarith [sq_nonneg ‖gradient W 0‖]),
    fun q t y ↦ ⟨by rw [hcon_val, hW0_grad]; simp, by norm_num⟩,
    fun q t ↦ ⟨sInf_sSup_ereal_eq_const (fun W y ↦ constraintOp (Hq q) t y (gradient W y)) W_q 0
      (-1) hW0_cd (fun y ↦ by rw [hcon_val, hW0_grad]; simp)
      (fun W ↦ by rw [hcon_val]; linarith [sq_nonneg ‖gradient W 0‖]),
      ne_of_lt (by rw [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_lt_coe_iff]; norm_num)⟩,
    fun q t ↦ ⟨sInf_sSup_real_eq_const (fun W y ↦ constraintOp (Hq q) t y (gradient W y)) W_q 0
      (-1) hW0_cd (fun y ↦ by rw [hcon_val, hW0_grad]; simp)
      (fun W ↦ by rw [hcon_val]; linarith [sq_nonneg ‖gradient W 0‖]), by norm_num⟩,
    ?_⟩
  exact (((hasDerivAt_const 0 (W_q 0)).sub ((hasDerivAt_id 0).const_mul (1 : ℝ))).congr_deriv
    (by ring)).deriv

/-- **Pointwise supremum convexity repair for Eq. (5.6)**: for any fixed
$W$, $q \mapsto \sup_y \mathcal{H}_q[W](y)$ is convex on $s$ where $\mathcal{H}_q[W]$ is bounded
above. -/
theorem convexOn_tiltedHJBOperator_sup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (W : EuclideanSpace ℝ ι → ℝ)
    {s : Set ℝ} (hs : Convex ℝ s)
    (hbdd : ∀ q ∈ s, BddAbove (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W))) :
    ConvexOn ℝ s (fun q ↦ sSup (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W))) := by
  refine ⟨hs, fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ csSup_le (Set.range_nonempty _) ?_⟩
  rintro _ ⟨y, rfl⟩
  have haff : tiltedHJBOperator γ₀ ρ₀ ρ v A (a • q₁ + b • q₂) W y =
      a * tiltedHJBOperator γ₀ ρ₀ ρ v A q₁ W y +
        b * tiltedHJBOperator γ₀ ρ₀ ρ v A q₂ W y := by
    simp only [tiltedHJBOperator_apply, statTiltedPotential_apply, smul_eq_mul]
    calc _ = (a + b) * (statZeroOrderPotential γ₀ ρ₀ ρ y + ⟪v y, gradient W y⟫_ℝ +
          (1 / 2 : ℝ) * ⟪gradient W y, (A y).toEuclideanLin (gradient W y)⟫_ℝ) +
        (a * q₁ + b * q₂) * entropyProdRate ρ v A y := by rw [hab, one_mul]
      _ = _ := by ring
  rw [haff, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_csSup (hbdd q₁ hq₁) ⟨y, rfl⟩) ha)
    (mul_le_mul_of_nonneg_left (le_csSup (hbdd q₂ hq₂) ⟨y, rfl⟩) hb)

/-- **Full variational inf-sup convexity repair for Eq. (5.6)**: when
$A(y)$ is positive semidefinite everywhere, $q \mapsto \inf_{W \in C^1,\,\mathrm{bddAbove}}
\sup_y \mathcal{H}_q[W](y)$ is convex. -/
theorem convexOn_infSup_tiltedHJBOperator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (hA_psd : ∀ y, (A y).PosSemidef)
    {s : Set ℝ} (hs : Convex ℝ s)
    (hne : ∀ q ∈ s, ∃ W : EuclideanSpace ℝ ι → ℝ,
      ContDiff ℝ 1 W ∧ BddAbove (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W)))
    (hbdd_below : ∀ q ∈ s, BddBelow ((fun W ↦
      sSup (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W))) ''
        {W | ContDiff ℝ 1 W ∧ BddAbove (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W))})) :
    ConvexOn ℝ s (fun q ↦ sInf ((fun W ↦
      sSup (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W))) ''
        {W | ContDiff ℝ 1 W ∧ BddAbove (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W))})) := by
  refine ⟨hs, fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_⟩
  let S : ℝ → Set (EuclideanSpace ℝ ι → ℝ) := fun q ↦
    {W | ContDiff ℝ 1 W ∧ BddAbove (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W))}
  let F : ℝ → (EuclideanSpace ℝ ι → ℝ) → ℝ := fun q W ↦
    sSup (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A q W))
  have hS_ne : ∀ q ∈ s, (F q '' S q).Nonempty := fun q hq ↦
    let ⟨W, hW⟩ := hne q hq; ⟨F q W, W, hW, rfl⟩
  have hq_mem : a • q₁ + b • q₂ ∈ s := hs hq₁ hq₂ ha hb hab
  have hpair : ∀ W₁ ∈ S q₁, ∀ W₂ ∈ S q₂,
      sInf (F (a • q₁ + b • q₂) '' S (a • q₁ + b • q₂)) ≤ a * F q₁ W₁ + b * F q₂ W₂ := by
    intro W₁ hW₁ W₂ hW₂
    let W : EuclideanSpace ℝ ι → ℝ := fun y ↦ a * W₁ y + b * W₂ y
    have hpt : ∀ y, tiltedHJBOperator γ₀ ρ₀ ρ v A (a • q₁ + b • q₂) W y ≤
        a * tiltedHJBOperator γ₀ ρ₀ ρ v A q₁ W₁ y +
          b * tiltedHJBOperator γ₀ ρ₀ ρ v A q₂ W₂ y := fun y ↦ by
      have hgW : gradient W y = a • gradient W₁ y + b • gradient W₂ y := by
        rw [show W = fun z ↦ a * W₁ z + b * W₂ z from rfl,
          grad_add_at ((hW₁.1.differentiable one_ne_zero y).const_mul a)
            ((hW₂.1.differentiable one_ne_zero y).const_mul b),
          grad_smul_at (hW₁.1.differentiable one_ne_zero y),
          grad_smul_at (hW₂.1.differentiable one_ne_zero y)]
      have hqc := quad_convex_comb (hA_psd y) ha hb hab (gradient W₁ y) (gradient W₂ y)
      rw [tiltedHJBOperator_apply, tiltedHJBOperator_apply, tiltedHJBOperator_apply,
        statTiltedPotential_apply, statTiltedPotential_apply, statTiltedPotential_apply, hgW,
        inner_add_right, real_inner_smul_right, real_inner_smul_right, smul_eq_mul, smul_eq_mul]
      have hstat : (a + b) * statZeroOrderPotential γ₀ ρ₀ ρ y =
          statZeroOrderPotential γ₀ ρ₀ ρ y := by rw [hab, one_mul]
      nlinarith
    have hW_bdd : BddAbove (Set.range (tiltedHJBOperator γ₀ ρ₀ ρ v A (a • q₁ + b • q₂) W)) :=
      ⟨a * F q₁ W₁ + b * F q₂ W₂, fun _ ⟨y, hy⟩ ↦ hy ▸ (hpt y).trans (add_le_add
        (mul_le_mul_of_nonneg_left (le_csSup hW₁.2 ⟨y, rfl⟩) ha)
        (mul_le_mul_of_nonneg_left (le_csSup hW₂.2 ⟨y, rfl⟩) hb))⟩
    have hsup_le : F (a • q₁ + b • q₂) W ≤ a * F q₁ W₁ + b * F q₂ W₂ :=
      csSup_le (Set.range_nonempty _) (fun _ ⟨y, hy⟩ ↦ hy ▸ (hpt y).trans (add_le_add
        (mul_le_mul_of_nonneg_left (le_csSup hW₁.2 ⟨y, rfl⟩) ha)
        (mul_le_mul_of_nonneg_left (le_csSup hW₂.2 ⟨y, rfl⟩) hb)))
    exact (csInf_le (hbdd_below _ hq_mem)
      ⟨W, ⟨(contDiff_const.mul hW₁.1).add (contDiff_const.mul hW₂.1), hW_bdd⟩, rfl⟩).trans hsup_le
  have hfix₁ : ∀ W₁ ∈ S q₁,
      sInf (F (a • q₁ + b • q₂) '' S (a • q₁ + b • q₂)) - a * F q₁ W₁ ≤
        b * sInf (F q₂ '' S q₂) := fun W₁ hW₁ ↦ by
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · obtain ⟨W₂, hW₂⟩ := hne q₂ hq₂; linarith [hpair W₁ hW₁ W₂ hW₂]
    · rw [← div_le_iff₀' hb_pos]
      refine le_csInf (hS_ne q₂ hq₂) ?_
      rintro _ ⟨W₂, hW₂, rfl⟩
      rw [div_le_iff₀' hb_pos]
      linarith [hpair W₁ hW₁ W₂ hW₂]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain ⟨W₁, hW₁⟩ := hne q₁ hq₁; simpa [smul_eq_mul] using hfix₁ W₁ hW₁
  · have hstep : sInf (F (a • q₁ + b • q₂) '' S (a • q₁ + b • q₂)) - b * sInf (F q₂ '' S q₂) ≤
        a * sInf (F q₁ '' S q₁) := by
      rw [← div_le_iff₀' ha_pos]
      refine le_csInf (hS_ne q₁ hq₁) ?_
      rintro _ ⟨W₁, hW₁, rfl⟩
      rw [div_le_iff₀' ha_pos]
      linarith [hfix₁ W₁ hW₁]
    simpa [smul_eq_mul] using show sInf (F (a • q₁ + b • q₂) '' S (a • q₁ + b • q₂)) ≤
      a * sInf (F q₁ '' S q₁) + b * sInf (F q₂ '' S q₂) by linarith

/-- **Exact pullback of the contact 1-form under $J$** (Eq. (5.8)):
$(J^*\Theta)(v_t, v_y, v_\phi) = (H^{\mathrm{rev}}(y, \phi) + e(y))\,v_t +
\langle \phi + \nabla \ln \rho(y), v_y\rangle$, whereas
$\Theta^{\mathrm{rev}}(v_t, v_y, v_\phi) =
H^{\mathrm{rev}}(y, \phi)\,v_t - \langle \phi, v_y\rangle$. -/
theorem pullback_timeReversalInvolution_contactOneForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (t : ℝ) (y φ : EuclideanSpace ℝ ι)
    (v_t : ℝ) (v_y v_φ : EuclideanSpace ℝ ι)
    (hAsym : (A y).IsSymm)
    (hliouville : ⟪v y, logDensityGrad ρ y⟫_ℝ = -spatialDivergence v y)
    (hlogGrad : DifferentiableAt ℝ (logDensityGrad ρ) y) :
    let Hstat : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ :=
      fun _ z ψ ↦ statZeroOrderPotential γ₀ ρ₀ ρ z + ⟪v z, ψ⟫_ℝ +
        (1 / 2 : ℝ) * ⟪ψ, (A z).toEuclideanLin ψ⟫_ℝ
    let Hrev : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ :=
      fun _ z ψ ↦ reversedContactPotential γ₀ ρ₀ ρ v A z ψ
    (contactOneForm Hstat (timeReversalInvolution ρ (t, y, φ))).compContinuousLinearMap
        (fderiv ℝ (timeReversalInvolution ρ) (t, y, φ)) ![(v_t, v_y, v_φ)] =
      (reversedContactPotential γ₀ ρ₀ ρ v A y φ + entropyProdRate ρ v A y) * v_t +
        ⟪φ + logDensityGrad ρ y, v_y⟫_ℝ ∧
    contactOneForm Hrev (t, y, φ) ![(v_t, v_y, v_φ)] =
      reversedContactPotential γ₀ ρ₀ ρ v A y φ * v_t - ⟪φ, v_y⟫_ℝ := by
  intro Hstat Hrev
  let E := EuclideanSpace ℝ ι
  let hd1 : HasFDerivAt (fun p : ℝ × E × E ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ (E × E))
      (t, y, φ) := hasFDerivAt_fst
  let hd21 : HasFDerivAt (fun p : ℝ × E × E ↦ p.2.1)
      ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))) (t, y, φ) :=
    hasFDerivAt_fst.comp (t, y, φ) hasFDerivAt_snd
  let hd22 : HasFDerivAt (fun p : ℝ × E × E ↦ -p.2.2 - logDensityGrad ρ p.2.1)
      (-(ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E)) -
        (fderiv ℝ (logDensityGrad ρ) y).comp
          ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))))
      (t, y, φ) :=
    (hasFDerivAt_snd.comp (t, y, φ) hasFDerivAt_snd).neg.sub
      (hlogGrad.hasFDerivAt.comp (t, y, φ) hd21)
  have hJ_eq : timeReversalInvolution ρ = fun p : ℝ × E × E ↦
      (p.1, p.2.1, -p.2.2 - logDensityGrad ρ p.2.1) :=
    funext fun p ↦ timeReversalInvolution_apply ρ p.1 p.2.1 p.2.2
  have hJ_fd : fderiv ℝ (timeReversalInvolution ρ) (t, y, φ) =
      (ContinuousLinearMap.fst ℝ ℝ (E × E)).prod
        (((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))).prod
          (-(ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E)) -
            (fderiv ℝ (logDensityGrad ρ) y).comp
              ((ContinuousLinearMap.fst ℝ E E).comp
                (ContinuousLinearMap.snd ℝ ℝ (E × E))))) := by
    rw [hJ_eq]; exact (hd1.prodMk (hd21.prodMk hd22)).fderiv
  have hH_eq : Hstat (timeReversalInvolution ρ (t, y, φ)).1
      (timeReversalInvolution ρ (t, y, φ)).2.1 (timeReversalInvolution ρ (t, y, φ)).2.2 =
      reversedContactPotential γ₀ ρ₀ ρ v A y φ + entropyProdRate ρ v A y := by
    have hs :=
      statTiltedPotential_comp_timeReversalInvolution γ₀ ρ₀ ρ v A 0 t y φ hAsym hliouville
    rw [statTiltedPotential_apply, zero_mul, add_zero, reversedTiltedPotential_apply, zero_add,
      one_mul] at hs
    simpa [Hstat, timeReversalInvolution_apply] using hs
  refine ⟨?_, by simp [Hrev]⟩
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, contactOneForm_apply,
    Function.comp_apply, Matrix.cons_val_zero, hH_eq, hJ_fd]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', timeReversalInvolution_apply]
  rw [show -φ - logDensityGrad ρ y = -(φ + logDensityGrad ρ y) by abel, inner_neg_left]
  ring

/-- **Disproof of Eq. (5.8)** ($J^*\Theta \neq \Theta^{\mathrm{rev}}$ and
$J^*\Theta \neq -\Theta^{\mathrm{rev}}$) on a `StandingAssumptions (Fin 1)` system. -/
theorem not_pullback_timeReversalInvolution_eq_rev :
    ∃ (st : StandingAssumptions (Fin 1))
      (p₀ : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      let Hstat : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
        fun _ z ψ ↦ statZeroOrderPotential st.γ₀ st.ρ₀ st.ρ z + ⟪st.v 0 z, ψ⟫_ℝ +
          (1 / 2 : ℝ) * ⟪ψ, (st.A 0 z).toEuclideanLin ψ⟫_ℝ
      let Hrev : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
        fun _ z ψ ↦ reversedContactPotential st.γ₀ st.ρ₀ st.ρ (st.v 0) (st.A 0) z ψ
      (contactOneForm Hstat (timeReversalInvolution st.ρ p₀)).compContinuousLinearMap
          (fderiv ℝ (timeReversalInvolution st.ρ) p₀) ≠ contactOneForm Hrev p₀ ∧
        (contactOneForm Hstat (timeReversalInvolution st.ρ p₀)).compContinuousLinearMap
          (fderiv ℝ (timeReversalInvolution st.ρ) p₀) ≠ -contactOneForm Hrev p₀ := by
  let st := constFin1Standing
  let φ₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  refine ⟨st, (0, 0, φ₀), ?_⟩
  intro Hstat Hrev
  have hlog : logDensityGrad st.ρ = 0 := funext fun z ↦
    (timeReversalInvolution_eq_fiberNeg_of_const (c := Real.exp 1) (fun _ ↦ rfl) 0 z 0).1
  have hdiff : DifferentiableAt ℝ (logDensityGrad st.ρ) 0 := by
    rw [hlog]; exact differentiableAt_const 0
  have hliouv : ⟪st.v 0 0, logDensityGrad st.ρ 0⟫_ℝ = -spatialDivergence (st.v 0) 0 := by
    simp [st, constFin1Standing, spatialDivergence_def]
  have hp1 := pullback_timeReversalInvolution_contactOneForm st.γ₀ st.ρ₀ st.ρ (st.v 0) (st.A 0)
    0 0 φ₀ 0 φ₀ 0 (by simp [st, constFin1Standing]) hliouv hdiff
  have hp2 := pullback_timeReversalInvolution_contactOneForm st.γ₀ st.ρ₀ st.ρ (st.v 0) (st.A 0)
    0 0 φ₀ 1 0 0 (by simp [st, constFin1Standing]) hliouv hdiff
  have hφ₀_n : ‖φ₀‖ = 1 := by simp [φ₀, PiLp.norm_single]
  have hrev_val : reversedContactPotential st.γ₀ st.ρ₀ st.ρ (st.v 0) (st.A 0) 0 φ₀ = 3 / 2 := by
    rw [reversedContactPotential_apply, statZeroOrderPotential_apply, reversedDrift_apply,
      hlog, Pi.zero_apply, map_zero, add_zero]
    simp only [st, constFin1Standing, one_div, div_one, Real.log_exp, mul_one, neg_zero,
      inner_zero_left, add_zero, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq, hφ₀_n]
    norm_num
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hv := congrArg (fun ω ↦ ω ![(0, φ₀, 0)]) heq
    rw [hp1.1, hp1.2, hlog] at hv
    simp only [mul_zero, zero_add, Pi.zero_apply, add_zero, zero_sub,
      real_inner_self_eq_norm_sq, hφ₀_n] at hv
    norm_num at hv
  · have hv := congrArg (fun ω ↦ ω ![(1, 0, 0)]) heq
    rw [hp2.1, ContinuousAlternatingMap.neg_apply, hp2.2, hrev_val] at hv
    have he0 : entropyProdRate st.ρ (st.v 0) (st.A 0) 0 = 0 := by
      simp [st, constFin1Standing, entropyProdRate_def, spatialDivergence_def]
    rw [he0] at hv
    simp only [add_zero, mul_one, inner_zero_right, sub_zero] at hv
    norm_num at hv

end GeometricEssence

/-! ### Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private def sr1V : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ y ↦ WithLp.toLp 2 ![1, -y 1]

private def sr1Flow : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun s t y ↦ WithLp.toLp 2 ![y 0 + (s - t), Real.exp (-(s - t)) * y 1]

private def sr1Rho : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.exp (y 0)

private def sr1A : ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ y ↦ Matrix.diagonal ![0, Real.exp (-2 * y 0)]

private lemma sr1_h0_eq (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    zeroOrderPotential 1 1 sr1Rho (fun τ z ↦ sr1Flow 0 τ z) t y = y 0 - t := by
  simp [zeroOrderPotential_apply, sr1Rho, sr1Flow, Real.log_exp, sub_eq_add_neg]

private lemma sr1_grad_h0 (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    gradient (zeroOrderPotential 1 1 sr1Rho (fun τ z ↦ sr1Flow 0 τ z) t) y = e2 0 := by
  have heq : zeroOrderPotential 1 1 sr1Rho (fun τ z ↦ sr1Flow 0 τ z) t =
      fun z ↦ ⟪e2 0, z⟫_ℝ - t := funext fun z ↦ by
    rw [sr1_h0_eq, EuclideanSpace.inner_single_left]; simp
  rw [heq]
  exact (hasGradientAt_iff_hasFDerivAt.mpr
    ((innerSL ℝ (e2 0)).hasFDerivAt.sub_const t |>.congr_fderiv (by ext h; simp))).gradient

private lemma sr1_v_hasFDerivAt (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (sr1V t) ((-p2 1).smulRight (e2 1)) y := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := (-p2 1).smulRight (e2 1)
  have hv_eq : sr1V t = fun z ↦ e2 0 + L z := funext fun z ↦ by
    ext i; fin_cases i <;> simp [sr1V, L, p2, e2]
  rw [hv_eq]
  have hd := (hasFDerivAt_const (e2 0) y).add L.hasFDerivAt
  rwa [zero_add] at hd

private lemma sr1_driftJacobian (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    driftJacobian sr1V t y = Matrix.diagonal ![0, -1] := by
  ext i j
  rw [driftJacobian_apply, (sr1_v_hasFDerivAt t y).fderiv]
  fin_cases i <;> fin_cases j <;> simp [p2, e2]

/-- Explicit rank-1 stationary witness inhabiting the full `StandingAssumptions (Fin 2)` bundle
with $\nabla H^{(0)} \neq 0$, $\sigma = 1 \neq 0$, and $A g = 0$. -/
def stationaryRank1Witness : StandingAssumptions (Fin 2) where
  γ₀ := 1
  hγ₀ := zero_lt_one
  ρ₀ := 1
  hρ₀ := zero_lt_one
  v := sr1V
  hv_smooth := ContDiff.comp (contDiff_fin2_euclideanSpace contDiff_const (p2 1).contDiff.neg)
    contDiff_snd
  flow := sr1Flow
  hflow_id := fun t y ↦ by ext i; fin_cases i <;> simp [sr1Flow]
  hflow_comp := fun r s t y ↦ by
    ext i; fin_cases i
    · simp [sr1Flow]; ring
    · simp only [sr1Flow, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.mk_one, Fin.isValue]
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  hflow_ode := fun s t y ↦ by
    have h0 : HasDerivAt (fun τ ↦ y 0 + (τ - t)) 1 s :=
      ((hasDerivAt_const s (y 0)).add ((hasDerivAt_id s).sub_const t)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun τ ↦ Real.exp (-(τ - t)) * y 1) (-(Real.exp (-(s - t)) * y 1)) s :=
      ((((hasDerivAt_id s).sub_const t).neg.exp).mul_const (y 1)).congr_deriv
        (by dsimp; rw [show -(s - t) = t - s by ring]; ring)
    have hlin : sr1Flow = fun τ u z ↦
        (z 0 + (τ - u)) • e2 0 + (Real.exp (-(τ - u)) * z 1) • e2 1 := by
      funext τ u z; ext i; fin_cases i <;> simp [sr1Flow, e2]
    rw [hlin]
    convert (h0.smul_const (e2 0)).add (h1.smul_const (e2 1)) using 1
    ext i; fin_cases i <;> simp [sr1V, e2]
  hflow_smooth :=
    contDiff_fin2_euclideanSpace
      (((p2 0).contDiff.comp (contDiff_snd.comp contDiff_snd)).add
        (contDiff_fst.sub (contDiff_fst.comp contDiff_snd)))
      (((contDiff_fst.sub (contDiff_fst.comp contDiff_snd)).neg.exp).mul
        ((p2 1).contDiff.comp (contDiff_snd.comp contDiff_snd)))
  ρ := sr1Rho
  hρ_smooth := (p2 0).contDiff.exp
  hρ_pos := fun y ↦ Real.exp_pos (y 0)
  hliouville := fun t y ↦ by
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ sr1Rho z • sr1V t z
    have hF_eq : F = fun z ↦ Real.exp (z 0) • e2 0 + (-(Real.exp (z 0) * z 1)) • e2 1 := by
      funext z; ext i; fin_cases i <;> simp [F, sr1Rho, sr1V, e2]
    have hd0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (z 0))
        (Real.exp (y 0) • p2 0) y := by
      simpa [smul_eq_mul] using ((p2 0).hasFDerivAt (x := y)).exp
    have hd1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -(Real.exp (z 0) * z 1))
        (-((y 1 • (Real.exp (y 0) • p2 0)) + Real.exp (y 0) • p2 1)) y :=
      (hd0.mul (p2 1).hasFDerivAt).neg.congr_fderiv (by ext h; simp; ring)
    have hF_deriv : HasFDerivAt F
        ((Real.exp (y 0) • p2 0).smulRight (e2 0) +
          (-((y 1 • (Real.exp (y 0) • p2 0)) + Real.exp (y 0) • p2 1)).smulRight (e2 1)) y := by
      rw [hF_eq]; exact (hd0.smul_const _).add (hd1.smul_const _)
    change spatialDivergence F y = 0
    rw [spatialDivergence_def, hF_deriv.fderiv, Fin.sum_univ_two]
    simp [p2, e2]
  A := sr1A
  hA_smooth := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp
    · simp only [sr1A, Matrix.diagonal_apply_eq]; exact contDiff_const
    · have h01 : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ sr1A p.1 p.2 0 1) = fun _ ↦ 0 :=
        funext fun _ ↦ by simp [sr1A]
      rw [h01]; exact contDiff_const
    · have h10 : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ sr1A p.1 p.2 1 0) = fun _ ↦ 0 :=
        funext fun _ ↦ by simp [sr1A]
      rw [h10]; exact contDiff_const
    · simp only [sr1A, Matrix.diagonal_apply_eq]
      change ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-2 * p2 0 p.2)
      exact ((contDiff_const (c := (-2 : ℝ))).mul ((p2 0).contDiff.comp contDiff_snd)).exp
  hA_psd := fun _ y ↦ Matrix.PosSemidef.diagonal fun i ↦ by
    fin_cases i <;> simp [(Real.exp_pos _).le]
  rankA := 1
  hA_rank := fun _ y ↦ by
    rw [sr1A, Matrix.rank_diagonal]
    refine Fintype.card_eq_one_iff.mpr ⟨⟨1, by simp⟩, fun ⟨i, hi⟩ ↦ Subtype.ext ?_⟩
    fin_cases i
    · simp at hi
    · rfl
  hA_deg := fun t y ↦ by
    rw [sr1_grad_h0]
    ext i; fin_cases i <;> simp [sr1A, e2, Matrix.toLpLin_apply]
  hA_transport := fun t y ↦ by
    let H₀ := zeroOrderPotential 1 1 sr1Rho (fun τ z ↦ sr1Flow 0 τ z)
    have hP : levelSetProjector H₀ t y = Matrix.diagonal ![0, 1] := by
      rw [levelSetProjector_def, sr1_grad_h0]
      have hnorm : ‖e2 0‖ = 1 := by simp [e2, PiLp.norm_single]
      split_ifs with h
      · simp [hnorm] at h
      · rw [hnorm]; ext i j; fin_cases i <;> fin_cases j <;> simp [e2]
    have hR : rotationalCompensator H₀ sr1V sr1A t y = 0 := by
      rw [rotationalCompensator_def, hP, sr1_driftJacobian]
      ext i j; fin_cases i <;> fin_cases j <;> simp [sr1A]
    have hred : reducedJacobian H₀ sr1V t y = Matrix.diagonal ![0, -1] := by
      rw [reducedJacobian_def, hP, sr1_driftJacobian]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hd_exp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-(2 * z 0)))
        ((-2 * Real.exp (-(2 * y 0))) • p2 0) y := by
      have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-(2 * z 0))) =
          fun z ↦ Real.exp (-2 * p2 0 z) := funext fun z ↦ by simp [p2]
      rw [heq]
      refine (((p2 0).hasFDerivAt (x := y)).const_mul (-2 : ℝ)).exp.congr_fderiv ?_
      ext h; simp [p2]; ring
    dsimp only
    rw [hred, hR]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixMaterialDeriv_apply, materialDeriv_apply, sr1A, sr1V, hd_exp.fderiv, p2]
    ring

/-- Verification of non-degeneracy, contraction, degeneracy, and entropy production on
`stationaryRank1Witness`. -/
theorem stationaryRank1Witness_properties (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    let st := stationaryRank1Witness
    let H₀ := zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ z ↦ st.flow 0 τ z)
    gradient (H₀ t) y ≠ 0 ∧
      contractionRate st.v t y = 1 ∧ contractionRate st.v t y ≠ 0 ∧
      (st.A 0 y).toEuclideanLin (logDensityGrad st.ρ y) = 0 ∧
      entropyProdRate st.ρ (st.v 0) (st.A 0) y = -1 := by
  intro st H₀
  have hdiv : ∀ s, spatialDivergence (st.v s) y = -1 := fun s ↦ by
    change spatialDivergence (sr1V s) y = -1
    rw [spatialDivergence_def, (sr1_v_hasFDerivAt s y).fderiv, Fin.sum_univ_two]
    simp [p2, e2]
  have hlog_grad : logDensityGrad st.ρ y = e2 0 := by
    have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.log (st.ρ z)) =
        fun z ↦ ⟪e2 0, z⟫_ℝ := funext fun z ↦ by
      change Real.log (sr1Rho z) = _
      rw [sr1Rho, Real.log_exp, EuclideanSpace.inner_single_left]; simp
    rw [logDensityGrad_apply, heq]
    exact (hasGradientAt_iff_hasFDerivAt.mpr
      ((innerSL ℝ (e2 0)).hasFDerivAt.congr_fderiv (by ext h; simp))).gradient
  have hdeg : (st.A 0 y).toEuclideanLin (logDensityGrad st.ρ y) = 0 := by
    rw [hlog_grad]
    ext i; fin_cases i <;> simp [st, stationaryRank1Witness, sr1A, e2, Matrix.toLpLin_apply]
  have he0 : e2 0 ≠ 0 := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; simp [e2] at this
  exact ⟨by
      rw [show H₀ = zeroOrderPotential 1 1 sr1Rho (fun τ z ↦ sr1Flow 0 τ z) from rfl,
        sr1_grad_h0]
      exact he0,
    by rw [contractionRate_apply, hdiv]; norm_num,
    by rw [contractionRate_apply, hdiv]; norm_num, hdeg,
    by rw [entropyProdRate_def, hdeg, inner_zero_right, mul_zero, zero_sub, hdiv 0]; norm_num⟩

/-- Gaussian invariant density $\rho(y) = \exp(-\|y\|^2 / 2)$ on `EuclideanSpace ℝ (Fin 2)`. -/
def irreversibleDensity (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-((1 / 2 : ℝ) * ‖y‖ ^ 2))

@[simp]
theorem irreversibleDensity_apply (y : EuclideanSpace ℝ (Fin 2)) :
    irreversibleDensity y = Real.exp (-((1 / 2 : ℝ) * ‖y‖ ^ 2)) := by
  rfl

/-- Rotational divergence-free drift $v(y) = (y_1, -y_0)$ on `EuclideanSpace ℝ (Fin 2)`. -/
def irreversibleDrift (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![y 1, -y 0]

@[simp]
theorem irreversibleDrift_apply (y : EuclideanSpace ℝ (Fin 2)) :
    irreversibleDrift y = WithLp.toLp 2 ![y 1, -y 0] := by
  rfl

/-- Identity fluctuation tensor $A(y) = I_2$ on `EuclideanSpace ℝ (Fin 2)`. -/
def irreversibleTensor (_ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ := 1

@[simp]
theorem irreversibleTensor_apply (y : EuclideanSpace ℝ (Fin 2)) :
    irreversibleTensor y = 1 := by
  rfl

/-- **Irreversible witness on `EuclideanSpace ℝ (Fin 2)`**: satisfies $\nabla\cdot(\rho v) = 0$,
$A g \neq 0$ off $0$, $e(y) = \frac{1}{2}\|y\|^2$, Proposition 4.23 without $A g = 0$, and
$v^{\mathrm{rev}}(y) \neq -v(y)$ for $y \neq 0$. -/
theorem irreversibleWitness :
    ContDiff ℝ (⊤ : ℕ∞) irreversibleDensity ∧
      ContDiff ℝ (⊤ : ℕ∞) irreversibleDrift ∧
      (∀ i j, ContDiff ℝ (⊤ : ℕ∞) fun y ↦ irreversibleTensor y i j) ∧
      (∀ y, 0 < irreversibleDensity y) ∧
      (∀ y, (irreversibleTensor y).PosDef) ∧
      (∀ y, spatialDivergence (fun z ↦ irreversibleDensity z • irreversibleDrift z) y = 0) ∧
      (∀ y, y ≠ 0 → (irreversibleTensor y).toEuclideanLin
        (logDensityGrad irreversibleDensity y) ≠ 0) ∧
      (∀ y, entropyProdRate irreversibleDensity irreversibleDrift irreversibleTensor y =
        (1 / 2 : ℝ) * ‖y‖ ^ 2) ∧
      (∀ γ₀ ρ₀ q t y φ,
        statTiltedPotential γ₀ ρ₀ irreversibleDensity irreversibleDrift irreversibleTensor q y
          (timeReversalInvolution irreversibleDensity (t, y, φ)).2.2 =
        reversedTiltedPotential γ₀ ρ₀ irreversibleDensity irreversibleDrift irreversibleTensor
          (q + 1) y φ) ∧
      (∀ y, y ≠ 0 →
        reversedDrift irreversibleDensity irreversibleDrift irreversibleTensor y ≠
          -irreversibleDrift y) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (p2 1).smulRight (e2 0) + (-p2 0).smulRight (e2 1)
  have hv_eq : irreversibleDrift = L := funext fun z ↦ by
    ext i; fin_cases i <;> simp [irreversibleDrift, L, p2, e2]
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) irreversibleDensity :=
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).neg).exp
  have hv_cd : ContDiff ℝ (⊤ : ℕ∞) irreversibleDrift := by rw [hv_eq]; exact L.contDiff
  have hlog : ∀ y, logDensityGrad irreversibleDensity y = -y := fun y ↦ by
    have heq : (fun z ↦ Real.log (irreversibleDensity z)) = fun z ↦ (-1 : ℝ) / 2 * ‖z‖ ^ 2 + 0 :=
      funext fun z ↦ by rw [irreversibleDensity_apply, Real.log_exp]; ring
    rw [logDensityGrad_apply, heq, TauCeti.gradient_mul_norm_sq_add (-1) 0 y, neg_one_smul]
  have hdiv_v : ∀ y, spatialDivergence irreversibleDrift y = 0 := fun y ↦ by
    rw [spatialDivergence_def, hv_eq, L.fderiv, Fin.sum_univ_two]
    simp [L, p2, e2]
  have hliouv_id : ∀ y, ⟪irreversibleDrift y, logDensityGrad irreversibleDensity y⟫_ℝ =
      -spatialDivergence irreversibleDrift y := fun y ↦ by
    rw [hlog, hdiv_v, neg_zero, inner_neg_right, PiLp.inner_apply]
    simp only [irreversibleDrift_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hliouv :
      ∀ y, spatialDivergence (fun z ↦ irreversibleDensity z • irreversibleDrift z) y = 0 :=
    fun y ↦ (liouville_iff_inner_grad_log_eq_contractionRate (v := fun _ ↦ irreversibleDrift)
      (t := 0) (hρ_cd.differentiable (by simp) y) (Real.exp_pos _)
      (hv_cd.differentiable (by simp) y)).mpr (by simpa [contractionRate_apply] using hliouv_id y)
  refine ⟨hρ_cd, hv_cd, fun _ _ ↦ contDiff_const, fun _ ↦ Real.exp_pos _,
    fun _ ↦ Matrix.PosDef.one, hliouv, fun y hy ↦ ?_, fun y ↦ ?_, fun γ₀ ρ₀ q t y φ ↦ ?_,
    fun y hy hrev ↦ ?_⟩
  · rw [irreversibleTensor_apply, hlog]
    simp [Matrix.toLpLin_one, LinearMap.id_apply, hy]
  · rw [entropyProdRate_def, hlog, hdiv_v]
    simp [irreversibleTensor_apply]
  · exact statTiltedPotential_comp_timeReversalInvolution γ₀ ρ₀ irreversibleDensity
      irreversibleDrift irreversibleTensor q t y φ Matrix.isSymm_one (hliouv_id y)
  · rw [reversedDrift_apply, irreversibleTensor_apply, hlog] at hrev
    simp only [Matrix.toLpLin_one, LinearMap.id_apply] at hrev
    exact hy (neg_eq_zero.mp (add_left_cancel (a := -irreversibleDrift y) (by simpa using hrev)))

/-- Joint non-vacuity check for `eigenvalue_duality_of_simple` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem eigenvalue_duality_fin1_witness (q : ℝ) :
    let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
    let A : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let W_q : EuclideanSpace ℝ (Fin 1) → ℝ := 0
    let μ : ℝ → ℝ := fun _ ↦ 0
    (0 : ℝ) < 1 ∧ ContDiff ℝ 1 ρ ∧
      (∃ ρ_min ρ_max : ℝ, 0 < ρ_min ∧ ∀ y, ρ_min ≤ ρ y ∧ ρ y ≤ ρ_max) ∧
      (∀ y, (A y).IsSymm) ∧
      (∀ y, ⟪v y, logDensityGrad ρ y⟫_ℝ = -spatialDivergence v y) ∧
      ContDiff ℝ 1 W_q ∧ (∃ C : ℝ, ∀ y, |W_q y| ≤ C) ∧
      (∀ y, tiltedHJBOperator 1 1 ρ v A q W_q y = μ q) ∧
      (∀ (W : EuclideanSpace ℝ (Fin 1) → ℝ) (c : ℝ), ContDiff ℝ 1 W →
        (∃ C : ℝ, ∀ y, |W y| ≤ C) →
        (∀ y, reversedTiltedHJBOperator 1 1 ρ v A (q + 1) W y = c) → c = μ (q + 1)) ∧
      μ q = μ (q + 1) := by
  intro ρ v A W_q μ
  have hg0 : ∀ y, logDensityGrad ρ y = 0 := fun y ↦
    (timeReversalInvolution_eq_fiberNeg_of_const (c := 1) (fun _ ↦ rfl) 0 y 0).1
  have he0 : ∀ y, entropyProdRate ρ v A y = 0 := fun y ↦ by
    rw [entropyProdRate_def, hg0, inner_zero_left, mul_zero, zero_sub,
      show v = (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) from rfl,
      spatialDivergence_def]; simp
  have hrev_simp : ∀ (W : EuclideanSpace ℝ (Fin 1) → ℝ) (c : ℝ), ContDiff ℝ 1 W →
      (∃ C : ℝ, ∀ y, |W y| ≤ C) →
      (∀ y, reversedTiltedHJBOperator 1 1 ρ v A (q + 1) W y = c) → c = 0 := by
    intro W c hW_cd ⟨C, hC⟩ hW_eq
    have hgrad_sq : ∀ y, (1 / 2 : ℝ) * ‖gradient W y‖ ^ 2 = c := fun y ↦ by
      have hy := hW_eq y
      simp only [reversedTiltedHJBOperator_apply, reversedTiltedPotential_apply,
        reversedContactPotential_apply, reversedDrift_apply, hg0, he0, map_zero, add_zero,
        mul_zero] at hy
      simpa [v, A, ρ, real_inner_self_eq_norm_sq] using hy
    rcases eq_or_lt_of_le (show 0 ≤ c by linarith [hgrad_sq 0, sq_nonneg ‖gradient W 0‖]) with
      rfl | hc_pos
    · rfl
    · exfalso
      let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
      let φ : ℝ → ℝ := fun x ↦ W (x • e0)
      have hφ_cd : ContDiff ℝ 1 φ := hW_cd.comp (contDiff_id.smul contDiff_const)
      have hφ_deriv : ∀ x, HasDerivAt φ ⟪gradient W (x • e0), e0⟫_ℝ x := fun x ↦ by
        have hlin : HasDerivAt (fun τ : ℝ ↦ τ • e0) e0 x := by
          simpa using (hasDerivAt_id x).smul_const e0
        have hcomp :=
          (hW_cd.differentiable one_ne_zero (x • e0)).hasFDerivAt.comp_hasDerivAt x hlin
        rwa [← inner_gradient_left] at hcomp
      have hnorm1 : ∀ g : EuclideanSpace ℝ (Fin 1), ‖g‖ ^ 2 = ⟪g, e0⟫_ℝ ^ 2 := fun g ↦ by
        have he0_g : ⟪g, e0⟫_ℝ = g 0 := by
          rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, he0_g, Real.norm_eq_abs, sq_abs]
      have hderiv_sq : ∀ x, deriv φ x ^ 2 = 2 * c := fun x ↦ by
        rw [(hφ_deriv x).deriv]; linarith [hgrad_sq (x • e0), hnorm1 (gradient W (x • e0))]
      have hderiv_ne : ∀ x, deriv φ x ≠ 0 := fun x hz ↦ by
        have h := hderiv_sq x; rw [hz] at h; linarith
      have hderiv_cont : Continuous (deriv φ) := hφ_cd.continuous_deriv le_rfl
      let m := Real.sqrt (2 * c)
      have hm_pos : 0 < m := Real.sqrt_pos.mpr (by linarith)
      let X : ℝ := (2 * |C| + 1) / m
      have hbound : |φ X - φ 0| ≤ 2 * |C| := by
        calc |φ X - φ 0| ≤ |φ X| + |φ 0| := abs_sub _ _
          _ ≤ |C| + |C| :=
            add_le_add ((hC _).trans (le_abs_self C)) ((hC _).trans (le_abs_self C))
          _ = 2 * |C| := by ring
      have hsgn : (∀ x, 0 < deriv φ x) ∨ (∀ x, deriv φ x < 0) := by
        have hcon := isPreconnected_univ.image (deriv φ) hderiv_cont.continuousOn
        rcases lt_or_gt_of_ne (hderiv_ne 0) with h0 | h0
        · right; intro x; by_contra hx
          have hmem : (0 : ℝ) ∈ deriv φ '' univ :=
            hcon.Icc_subset ⟨0, trivial, rfl⟩ ⟨x, trivial, rfl⟩ ⟨h0.le, not_lt.mp hx⟩
          obtain ⟨ξ, _, hξ⟩ := hmem; exact hderiv_ne ξ hξ
        · left; intro x; by_contra hx
          have hmem : (0 : ℝ) ∈ deriv φ '' univ :=
            hcon.Icc_subset ⟨x, trivial, rfl⟩ ⟨0, trivial, rfl⟩ ⟨not_lt.mp hx, h0.le⟩
          obtain ⟨ξ, _, hξ⟩ := hmem; exact hderiv_ne ξ hξ
      have hlin_gap : ∀ c' : ℝ, (∀ x, deriv φ x = c') → φ X - φ 0 = c' * X := fun c' hc' ↦ by
        have hd0 : ∀ x, HasDerivAt (fun τ ↦ φ τ - c' * τ) 0 x := fun x ↦ by
          have := ((hφ_deriv x).congr_deriv ((hφ_deriv x).deriv.symm.trans (hc' x))).fun_sub
            ((hasDerivAt_id x).const_mul c')
          simpa using this
        have hce := is_const_of_deriv_eq_zero (fun x ↦ (hd0 x).differentiableAt)
          (fun x ↦ (hd0 x).deriv) X 0
        linarith
      rcases hsgn with hpos | hneg
      · have hdiff := hlin_gap m fun x ↦ by rw [← Real.sqrt_sq (hpos x).le, hderiv_sq x]
        have hval : φ X - φ 0 = 2 * |C| + 1 := by
          rw [hdiff]; dsimp only [X]; field_simp [hm_pos.ne']
        rw [hval, abs_of_pos (by positivity)] at hbound; linarith
      · have hdiff := hlin_gap (-m) fun x ↦ by
          have hs : (-deriv φ x) ^ 2 = 2 * c := by rw [neg_sq, hderiv_sq x]
          have hsq := Real.sqrt_sq (neg_pos.mpr (hneg x)).le; rw [hs] at hsq; linarith
        have hval : φ X - φ 0 = -(2 * |C| + 1) := by
          rw [hdiff]; dsimp only [X]; field_simp [hm_pos.ne']
        rw [hval, abs_neg, abs_of_pos (by positivity)] at hbound; linarith
  refine ⟨zero_lt_one, contDiff_const, ⟨1, 1, zero_lt_one, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩,
    fun _ ↦ Matrix.isSymm_one, fun y ↦ by simp [v, spatialDivergence_def],
    contDiff_const, ⟨0, fun _ ↦ by simp [W_q]⟩, fun y ↦ ?_, hrev_simp, by rfl⟩
  simp [tiltedHJBOperator_apply, statTiltedPotential_apply, W_q, v, A, ρ, he0, μ]

end NonVacuityWitnesses

end Papers.arxiv_2609_19679
