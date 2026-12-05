module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Ge Chen, Yong Liu, Juncheng Wei, Wen
   Yang, "On Sirakov's equal-frequency uniqueness conjecture", arXiv:2607.28279,
   https://arxiv.org/abs/2607.28279. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.28279/README.md.
-/

public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Energy
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.Density

import PaperLib.Analysis.SemilinearEllipticSplitting.KwongSobolevTools
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Foundations, Symmetries, Weak Solutions, and Common-Potential Normalisation

Whole-space $H^1(\mathbb{R}^N) = W^{1,2}(\mathbb{R}^N)$ canonical carriers, spatial translation
isometries, $L^4(\mathbb{R}^N)$ Sobolev embeddings for $N \in \{2, 3\}$, radial and positivity
predicates (including radial profile representation via orthogonal-group Haar averaging), weak
solution predicates for the coupled cubic nonlinear Schrödinger system and scalar cubic NLS, the
energy functional $\mathcal{E}(u, v)$, and the common-potential normalisation.

## Main declarations

* `ofW1pTop`, `translateH1`: identification
  $H^1(\mathbb{R}^N) \simeq_{\ell i} H_0^1(\mathbb{R}^N)$ and translations $u \mapsto u(\cdot - y)$.
* `memLp_four_of_mem_H1`, `integrable_quad_mul_of_mem_H1`: $L^4$ Sobolev
  embedding and quartic-product integrability on $\mathbb{R}^N$ for $N \in \{2, 3\}$.
* `IsRadialW1p`, `isRadialW1p_iff_exists_radialProfile`: orthogonal
  invariance on $H^1(\mathbb{R}^N)$ and equivalence with an a.e. radial profile $f(\|x\|)$.
* `IsPosW1p`: almost-everywhere strict positivity on $H^1(\mathbb{R}^N)$.
* `IsWeakCubicSystemSol`, `IsWeakCubicNLS`, `energyFunctional`:
  weak formulations for the coupled cubic system and scalar cubic NLS, and $\mathcal{E}(u, v)$.
* `normDet`, `normScale₁`, `normScale₂`, `normDelta`,
  `normEps`, `normTheta₁`, `normTheta₂`, `commonPotP`,
  `commonPotV`, `IsWeakCommonPotSol`, `lemma3_1_params`,
  `lemma3_1`: common-potential parameters, normalised system, and equivalence.

## Source correspondence

From `Weak-coupling_uniqueness-revised5.tex` (`arXiv:2607.28279`):

* `\label{1-1}` — `IsWeakCubicSystemSol`, `energyFunctional`.
* `\label{1-5}` — `IsWeakCubicNLS`.
* `\label{3-1}` — `normDet`, `normScale₁`, `normScale₂`,
  `normDelta`, `normEps`, `normTheta₁`, `normTheta₂`,
  `normDet_def`, `normScale₁_def`, `normScale₂_def`,
  `normDelta_def`, `normEps_def`, `normTheta₁_def`,
  `normTheta₂_def`, `normDet_swap`, `normScale₁_swap`,
  `normScale₂_swap`, `normDelta_swap`, `normEps_swap`,
  `normTheta₁_swap`, `normTheta₂_swap`.
* `\label{3-2}`, `\label{3-3}` — `lemma3_1_params`.
* `\label{3-4}`, `\label{3-5}` — `commonPotP`, `commonPotV`,
  `IsWeakCommonPotSol`.
* `\label{lemma3-1}` — `lemma3_1_params`, `normScale₁_pos`,
  `normScale₂_pos`, `lemma3_1`.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_28279

open Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti
open scoped ENNReal InnerProductSpace

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H¹(" Ω ")" => W1p volume Ω 2
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Whole-space Sobolev carriers, translations, and $L^4$ integrability -/

section WholeSpaceCarriers

private lemma ae_eq_top_iff {N : ℕ} {α : Type*} {f g : ℝ^[N] → α} :
    (f =ᵐ[(volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N])] g) ↔ (f =ᵐ[volume] g) := by
  rw [Opens.coe_top, Measure.restrict_univ]
private lemma integrable_restrict_top_iff {N : ℕ} {f : ℝ^[N] → ℝ} :
    Integrable f ((volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N])) ↔
      Integrable f volume := by
  rw [Opens.coe_top, Measure.restrict_univ]
private lemma setIntegral_top_eq {N : ℕ} (f : ℝ^[N] → ℝ) :
    (∫ x in (⊤Ω[N] : Set ℝ^[N]), f x) = ∫ x : ℝ^[N], f x := by
  rw [Opens.coe_top, setIntegral_univ]

/-- Canonical linear isometric identification $H^1(\mathbb{R}^N) \simeq_{\ell i}
H_0^1(\mathbb{R}^N)$. -/
def ofW1pTop {N : ℕ} : H¹(⊤Ω[N]) ≃ₗᵢ[ℝ] H₀¹(⊤Ω[N]) where
  toFun u := ⟨u, W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top u⟩
  invFun u := u.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl
/-- Definitional equality for `ofW1pTop`. -/
theorem ofW1pTop_def {N : ℕ} (u : H¹(⊤Ω[N])) :
    ofW1pTop u = ⟨u, W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top u⟩ := by rfl
/-- Coercing `ofW1pTop u` back to $W^{1,2}(\mathbb{R}^N)$ recovers `u`. -/
@[grind =] theorem ofW1pTop_coe {N : ℕ} (u : H¹(⊤Ω[N])) :
    (ofW1pTop u : H¹(⊤Ω[N])) = u := by rfl
/-- The inverse of `ofW1pTop` is the subtype coercion $W_0^{1,2}(\mathbb{R}^N) \to
W^{1,2}(\mathbb{R}^N)$. -/
@[grind =] theorem ofW1pTop_symm_apply {N : ℕ} (u : H₀¹(⊤Ω[N])) :
    ofW1pTop.symm u = (u : H¹(⊤Ω[N])) := by rfl
private lemma ofW1pTop_coe_w1p0 {N : ℕ} (u : H₀¹(⊤Ω[N])) :
    ofW1pTop (u : H¹(⊤Ω[N])) = u := Subtype.ext rfl

/-- Whole-space spatial translation linear isometry $T_y : H^1(\mathbb{R}^N) \simeq_{\ell i}
H^1(\mathbb{R}^N)$ sending $u$ to $x \mapsto u(x - y)$. -/
def translateH1 {N : ℕ} (y : ℝ^[N]) : H¹(⊤Ω[N]) ≃ₗᵢ[ℝ] H¹(⊤Ω[N]) :=
  ofW1pTop.trans ((W1p0.translateUniv y).trans ofW1pTop.symm)
theorem translateH1_def {N : ℕ} (y : ℝ^[N]) :
    translateH1 y = ofW1pTop.trans ((W1p0.translateUniv y).trans ofW1pTop.symm) := by rfl
private lemma translateH1_apply_eq {N : ℕ} (y : ℝ^[N]) (u : H¹(⊤Ω[N])) :
    translateH1 y u = (W1p0.translateUniv y (ofW1pTop u) : H¹(⊤Ω[N])) := by rfl

/-- Almost-everywhere value formula $(T_y u)(x) = u(x - y)$ on $\mathbb{R}^N$. -/
theorem value_translateH1_ae {N : ℕ} (y : ℝ^[N]) (u : H¹(⊤Ω[N])) :
    (W1p.value (translateH1 y u) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ W1p.value u (x - y) := by
  simpa only [translateH1_apply_eq, ofW1pTop_coe] using
    W1p0.value_translateUniv_ae y (ofW1pTop u)
/-- Almost-everywhere weak-gradient formula $\nabla (T_y u)(x) = \nabla u(x - y)$ on
$\mathbb{R}^N$. -/
theorem gradient_translateH1_ae {N : ℕ} (y : ℝ^[N]) (u : H¹(⊤Ω[N])) :
    (W1p.gradient (translateH1 y u) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ W1p.gradient u (x - y) := by
  simpa only [translateH1_apply_eq, ofW1pTop_coe] using
    W1p0.gradient_translateUniv_ae y (ofW1pTop u)
@[simp] theorem translateH1_zero {N : ℕ} :
    translateH1 (0 : ℝ^[N]) = LinearIsometryEquiv.refl ℝ H¹(⊤Ω[N]) :=
  LinearIsometryEquiv.ext fun u ↦
    congrArg Subtype.val (DFunLike.congr_fun (W1p0.translateUniv_zero (N := N)) (ofW1pTop u))
/-- Group law $T_{y_1}(T_{y_2} u) = T_{y_1 + y_2} u$ on $H^1(\mathbb{R}^N)$. -/
theorem translateH1_add {N : ℕ} (y₁ y₂ : ℝ^[N]) (u : H¹(⊤Ω[N])) :
    translateH1 y₁ (translateH1 y₂ u) = translateH1 (y₁ + y₂) u := by
  simp only [translateH1_apply_eq, ofW1pTop_coe_w1p0, W1p0.translateUniv_translateUniv]
@[simp] theorem translateH1_symm {N : ℕ} (y : ℝ^[N]) :
    (translateH1 y).symm = translateH1 (-y) :=
  LinearIsometryEquiv.ext fun u ↦
    congrArg Subtype.val (DFunLike.congr_fun (W1p0.translateUniv_symm y) (ofW1pTop u))
/-- Spatial translation commutes with real scalar multiplication on $H^1(\mathbb{R}^N)$. -/
theorem translateH1_smul {N : ℕ} (y : ℝ^[N]) (c : ℝ) (u : H¹(⊤Ω[N])) :
    translateH1 y (c • u) = c • translateH1 y u := map_smul (translateH1 y) c u

private lemma norm_translateH1 {N : ℕ} (y : ℝ^[N]) (u : H¹(⊤Ω[N])) :
    ‖translateH1 y u‖ = ‖u‖ :=
  (translateH1 y).norm_map u

private lemma kwong_four_data {N : ℕ} (hN : N = 2 ∨ N = 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H₀¹(⊤Ω[N]),
      MemLp (W1p.value (u : H¹(⊤Ω[N]))) (ENNReal.ofReal 4) volume ∧
      Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ (4 : ℝ)) volume ∧
      (∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ (4 : ℝ)) ≤ (C * ‖u‖) ^ (4 : ℝ) :=
  kwong_memLp_of_le_sobolevCritical (by omega) (q := 4) (by norm_num) fun h3 ↦ by
    have hN3 : N = 3 := by omega
    subst hN3; rw [sobolevCriticalExp_def]; norm_num

/-- Sobolev embedding $H^1(\mathbb{R}^N) \hookrightarrow L^4(\mathbb{R}^N)$ for $N \in \{2, 3\}$.
-/
theorem memLp_four_of_mem_H1 {N : ℕ} (hN : N = 2 ∨ N = 3) (u : H¹(⊤Ω[N])) :
    MemLp (W1p.value u : ℝ^[N] → ℝ) 4 volume := by
  obtain ⟨_, _, hC⟩ := kwong_four_data hN
  simpa only [ofW1pTop_coe, show ENNReal.ofReal (4 : ℝ) = (4 : ℝ≥0∞) by norm_num] using
    (hC (ofW1pTop u)).1

private lemma abs_quad_mul_le_sum_pow_four (a b c d : ℝ) :
    ‖a * b * c * d‖ ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
  rw [Real.norm_eq_abs]
  have hab : 2 * |a * b| ≤ a ^ 2 + b ^ 2 := by
    rw [abs_mul]; nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]
  have hcd : 2 * |c * d| ≤ c ^ 2 + d ^ 2 := by
    rw [abs_mul]; nlinarith [sq_abs c, sq_abs d, sq_nonneg (|c| - |d|)]
  have h4 : 4 * |a * b * c * d| ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    rw [show a * b * c * d = (a * b) * (c * d) by ring, abs_mul]
    nlinarith [abs_nonneg (a * b), abs_nonneg (c * d)]
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2),
    sq_nonneg (a ^ 2 + b ^ 2 - (c ^ 2 + d ^ 2))]

/-- For $N \in \{2, 3\}$, any four functions in $H^1(\mathbb{R}^N)$ have an integrable pointwise
product on $\mathbb{R}^N$. -/
theorem integrable_quad_mul_of_mem_H1 {N : ℕ} (hN : N = 2 ∨ N = 3) (a b c d : H¹(⊤Ω[N])) :
    Integrable (fun x : ℝ^[N] ↦
      W1p.value a x * W1p.value b x * W1p.value c x * W1p.value d x) volume := by
  obtain ⟨_, _, hC⟩ := kwong_four_data hN
  have hint4 : ∀ u : H¹(⊤Ω[N]), Integrable (fun x : ℝ^[N] ↦ W1p.value u x ^ 4) volume :=
    fun u ↦ (hC (ofW1pTop u)).2.1.congr (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [ofW1pTop_coe, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show |W1p.value u x| ^ 4 = (|W1p.value u x| ^ 2) ^ 2 by ring, sq_abs]; ring)
  have hdom := (((hint4 a).add (hint4 b)).add (hint4 c)).add (hint4 d)
  have hL : ∀ u : H¹(⊤Ω[N]), AEStronglyMeasurable (W1p.value u : ℝ^[N] → ℝ) volume := fun u ↦
    (Lp.aestronglyMeasurable (W1p.value u)).mono_measure
      (by rw [Opens.coe_top, Measure.restrict_univ])
  exact hdom.mono' ((((hL a).mul (hL b)).mul (hL c)).mul (hL d))
    (Eventually.of_forall fun x ↦ abs_quad_mul_le_sum_pow_four _ _ _ _)

end WholeSpaceCarriers

/-! ### Radial $H^1(\mathbb{R}^N)$ functions and radial profile representation -/

section RadialW1p

/-- A function $u \in H^1(\mathbb{R}^N)$ is radial if precomposition with every linear isometry
equivalence $Q : \mathbb{R}^N \simeq_{\ell i} \mathbb{R}^N$ leaves $u$ invariant. -/
def IsRadialW1p {N : ℕ} (u : H¹(⊤Ω[N])) : Prop :=
  ∀ Q : ℝ^[N] ≃ₗᵢ[ℝ] ℝ^[N],
    W1p.compAffineIsometryEquivL (U := ⊤) (V := ⊤) Q.toAffineIsometryEquiv (by simp) u = u
theorem isRadialW1p_def {N : ℕ} (u : H¹(⊤Ω[N])) :
    IsRadialW1p u = ∀ Q : ℝ^[N] ≃ₗᵢ[ℝ] ℝ^[N],
      W1p.compAffineIsometryEquivL (U := ⊤) (V := ⊤) Q.toAffineIsometryEquiv (by simp) u = u := by
  rfl
/-- Characterization of `IsRadialW1p` by a.e. orthogonal invariance of `value`. -/
theorem isRadialW1p_iff_value_ae {N : ℕ} (u : H¹(⊤Ω[N])) :
    IsRadialW1p u ↔ ∀ Q : ℝ^[N] ≃ₗᵢ[ℝ] ℝ^[N],
      (fun x ↦ W1p.value u (Q x)) =ᵐ[volume] W1p.value u := by
  refine ⟨fun hu Q ↦ ?_, fun h Q ↦ W1p.ext_value (Lp.ext (ae_eq_top_iff.mpr ?_))⟩
  · have hval := ae_eq_top_iff.mp (W1p.value_compAffineIsometryEquivL_ae (U := ⊤) (V := ⊤)
      (p := 2) Q.toAffineIsometryEquiv (by simp) u)
    rw [hu Q] at hval; exact hval.symm
  · exact (ae_eq_top_iff.mp (W1p.value_compAffineIsometryEquivL_ae (U := ⊤) (V := ⊤)
      (p := 2) Q.toAffineIsometryEquiv (by simp) u)).trans (h Q)
@[simp] theorem isRadialW1p_zero {N : ℕ} : IsRadialW1p (0 : H¹(⊤Ω[N])) := fun Q ↦
  ContinuousLinearMap.map_zero (W1p.compAffineIsometryEquivL (U := ⊤) (V := ⊤) (p := 2)
    Q.toAffineIsometryEquiv (by simp))
/-- Radiality in $H^1(\mathbb{R}^N)$ is preserved under addition. -/
theorem IsRadialW1p.add {N : ℕ} {u v : H¹(⊤Ω[N])}
    (hu : IsRadialW1p u) (hv : IsRadialW1p v) : IsRadialW1p (u + v) :=
  fun Q ↦ by rw [map_add, hu Q, hv Q]
/-- Radiality in $H^1(\mathbb{R}^N)$ is preserved under negation. -/
theorem IsRadialW1p.neg {N : ℕ} {u : H¹(⊤Ω[N])} (hu : IsRadialW1p u) : IsRadialW1p (-u) :=
  fun Q ↦ by rw [map_neg, hu Q]
/-- Radiality in $H^1(\mathbb{R}^N)$ is preserved under subtraction. -/
theorem IsRadialW1p.sub {N : ℕ} {u v : H¹(⊤Ω[N])}
    (hu : IsRadialW1p u) (hv : IsRadialW1p v) : IsRadialW1p (u - v) :=
  fun Q ↦ by rw [map_sub, hu Q, hv Q]
/-- Radiality in $H^1(\mathbb{R}^N)$ is preserved under scalar multiplication. -/
theorem IsRadialW1p.smul {N : ℕ} {u : H¹(⊤Ω[N])} (c : ℝ) (hu : IsRadialW1p u) :
    IsRadialW1p (c • u) := fun Q ↦ by rw [map_smul, hu Q]

private abbrev OrthGroup (N : ℕ) := Matrix.unitaryGroup (Fin N) ℝ
private abbrev orthEquiv {N : ℕ} : OrthGroup N →* (ℝ^[N] ≃ₗᵢ[ℝ] ℝ^[N]) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv
private local instance instMeasurableSpaceOrthGroup (N : ℕ) :
    MeasurableSpace (OrthGroup N) := borel (OrthGroup N)
private local instance instBorelSpaceOrthGroup (N : ℕ) : BorelSpace (OrthGroup N) := ⟨rfl⟩
private def haarOrth (N : ℕ) : Measure (OrthGroup N) :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
private local instance instIsProbabilityMeasureHaarOrth (N : ℕ) :
    IsProbabilityMeasure (haarOrth N) := ⟨Measure.haarMeasure_self⟩
private local instance instIsMulLeftInvariantHaarOrth (N : ℕ) :
    (haarOrth N).IsMulLeftInvariant := Measure.isMulLeftInvariant_haarMeasure _
private def radialAvgVal {N : ℕ} (u : H¹(⊤Ω[N])) (x : ℝ^[N]) : ℝ :=
  ∫ U : OrthGroup N, W1p.value u (orthEquiv U⁻¹ x) ∂haarOrth N
private lemma radialAvgVal_invariant {N : ℕ} (u : H¹(⊤Ω[N]))
    (Q : ℝ^[N] ≃ₗᵢ[ℝ] ℝ^[N]) (x : ℝ^[N]) : radialAvgVal u (Q x) = radialAvgVal u x := by
  obtain ⟨V, rfl⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective Q
  have hrew : ∀ U : OrthGroup N, W1p.value u (orthEquiv U⁻¹ (orthEquiv V x)) =
      W1p.value u (orthEquiv (V⁻¹ * U)⁻¹ x) := fun U ↦ by
    rw [← Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, mul_inv_rev, inv_inv]
  change ∫ U : OrthGroup N, W1p.value u (orthEquiv U⁻¹ (orthEquiv V x)) ∂haarOrth N =
    ∫ U : OrthGroup N, W1p.value u (orthEquiv U⁻¹ x) ∂haarOrth N
  simp_rw [hrew]
  exact MeasureTheory.integral_mul_left_eq_self
    (fun U : OrthGroup N ↦ W1p.value u (orthEquiv U⁻¹ x)) V⁻¹
private lemma continuous_orth_act {N : ℕ} :
    Continuous (fun p : OrthGroup N × ℝ^[N] ↦ orthEquiv p.1⁻¹ p.2) :=
  ((Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv (ι := Fin N) (𝕜 := ℝ)).comp
    continuous_inv |>.comp continuous_fst).clm_apply continuous_snd

/-- For $N \ge 1$, an $H^1(\mathbb{R}^N)$ function is radial if and only if its value
agrees almost everywhere with a radial profile $x \mapsto f(\|x\|)$. -/
theorem isRadialW1p_iff_exists_radialProfile {N : ℕ} (hN : 1 ≤ N) (u : H¹(⊤Ω[N])) :
    IsRadialW1p u ↔ ∃ f : ℝ → ℝ, (W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ f ‖x‖ := by
  constructor
  · intro hu
    let e₀ : ℝ^[N] := EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    refine ⟨fun r ↦ radialAvgVal u (r • e₀), ?_⟩
    have hu_meas : Measurable (W1p.value u : ℝ^[N] → ℝ) :=
      (Lp.stronglyMeasurable (W1p.value u)).measurable
    have hmeas_eq : MeasurableSet
        {p : OrthGroup N × ℝ^[N] | W1p.value u (orthEquiv p.1⁻¹ p.2) = W1p.value u p.2} :=
      measurableSet_eq_fun (hu_meas.comp continuous_orth_act.measurable)
        (hu_meas.comp measurable_snd)
    have hswap : ∀ᵐ x ∂(volume : Measure ℝ^[N]), ∀ᵐ U ∂haarOrth N,
        W1p.value u (orthEquiv U⁻¹ x) = W1p.value u x :=
      (Measure.ae_ae_comm hmeas_eq).mp (Eventually.of_forall fun U ↦
        (isRadialW1p_iff_value_ae u).mp hu (orthEquiv U⁻¹))
    filter_upwards [hswap] with x hx
    have havg_eq : radialAvgVal u x = W1p.value u x := by
      change (∫ U : OrthGroup N, W1p.value u (orthEquiv U⁻¹ x) ∂haarOrth N) = W1p.value u x
      rw [integral_congr_ae hx, integral_const, probReal_univ, one_smul]
    have hnorm : ‖‖x‖ • e₀‖ = ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), he₀, mul_one]
    have hrefl := radialAvgVal_invariant u (Submodule.reflection (ℝ ∙ (‖x‖ • e₀ - x))ᗮ)
      (‖x‖ • e₀)
    rw [Submodule.reflection_sub hnorm] at hrefl
    exact havg_eq.symm.trans hrefl
  · rintro ⟨f, hf⟩
    refine (isRadialW1p_iff_value_ae u).mpr fun Q ↦ ?_
    filter_upwards [Q.measurePreserving.quasiMeasurePreserving.ae hf, hf] with x hx1 hx2
    rw [hx1, Q.norm_map, ← hx2]

end RadialW1p

/-! ### Positivity predicate on $H^1(\mathbb{R}^N)$ -/

section PositivityW1p

/-- Almost-everywhere strict positivity of $u \in H^1(\mathbb{R}^N)$. -/
def IsPosW1p {N : ℕ} (u : H¹(⊤Ω[N])) : Prop := ∀ᵐ x : ℝ^[N], 0 < W1p.value u x
theorem isPosW1p_def {N : ℕ} (u : H¹(⊤Ω[N])) :
    IsPosW1p u = ∀ᵐ x : ℝ^[N], 0 < W1p.value u x := by rfl
@[simp, grind =] theorem isPosW1p_iff {N : ℕ} {u : H¹(⊤Ω[N])} :
    IsPosW1p u ↔ ∀ᵐ x : ℝ^[N], 0 < W1p.value u x := by rfl
/-- Every a.e.-positive element of $H^1(\mathbb{R}^N)$ is nonzero. -/
theorem IsPosW1p.ne_zero {N : ℕ} {u : H¹(⊤Ω[N])} (hu : IsPosW1p u) : u ≠ 0 := by
  intro h0; subst h0
  have hz : (W1p.value (0 : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] 0 := by
    rw [W1p.value_zero]; exact ae_eq_top_iff.mp (Lp.coeFn_zero ℝ 2 _)
  obtain ⟨x, hpos, hzero⟩ := ((isPosW1p_iff.mp hu).and hz).exists
  have hx0 : W1p.value (0 : H¹(⊤Ω[N])) x = 0 := hzero; linarith
/-- Every a.e.-positive element of $H^1(\mathbb{R}^N)$ is almost everywhere nonnegative. -/
theorem IsPosW1p.ae_nonneg {N : ℕ} {u : H¹(⊤Ω[N])} (hu : IsPosW1p u) :
    ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value u x := (isPosW1p_iff.mp hu).mono fun _ hx ↦ hx.le
/-- Scaling an a.e.-positive element of $H^1(\mathbb{R}^N)$ by a positive constant preserves
positivity. -/
theorem IsPosW1p.smul_pos {N : ℕ} {u : H¹(⊤Ω[N])} (hu : IsPosW1p u) {c : ℝ} (hc : 0 < c) :
    IsPosW1p (c • u) := by
  filter_upwards [ae_eq_top_iff.mp (W1p.value_smul_ae c u), isPosW1p_iff.mp hu] with x hxs hxp
  rw [hxs, Pi.smul_apply, smul_eq_mul]; exact mul_pos hc hxp
/-- Spatial translation preserves almost-everywhere positivity on $H^1(\mathbb{R}^N)$. -/
theorem IsPosW1p.translateH1 {N : ℕ} {u : H¹(⊤Ω[N])} (hu : IsPosW1p u) (y : ℝ^[N]) :
    IsPosW1p (Papers.arxiv_2607_28279.translateH1 y u) := by
  have htr := (measurePreserving_sub_right (volume : Measure ℝ^[N]) y).quasiMeasurePreserving.ae
    (isPosW1p_iff.mp hu)
  filter_upwards [value_translateH1_ae y u, htr] with x hxv hxp; rwa [hxv]

end PositivityW1p

/-! ### Weak solutions and energy functional -/

section WeakSolutions

/-- Weak $H^1(\mathbb{R}^N)$ solution of the equal-frequency cubic Schrödinger system
$-\Delta u + u = \mu_1 u^3 + \beta u v^2$, $-\Delta v + v = \mu_2 v^3 + \beta u^2 v$. -/
def IsWeakCubicSystemSol {N : ℕ} (μ₁ μ₂ β : ℝ) (u v : H¹(⊤Ω[N])) : Prop :=
  ∀ φ : H¹(⊤Ω[N]),
    Integrable (fun x ↦ (μ₁ * W1p.value u x ^ 3 + β * W1p.value u x * W1p.value v x ^ 2) *
      W1p.value φ x) volume ∧
    Integrable (fun x ↦ (μ₂ * W1p.value v x ^ 3 + β * W1p.value u x ^ 2 * W1p.value v x) *
      W1p.value φ x) volume ∧
    ⟪W1p.gradient u, W1p.gradient φ⟫_ℝ + ⟪W1p.value u, W1p.value φ⟫_ℝ =
      ∫ x, (μ₁ * W1p.value u x ^ 3 + β * W1p.value u x * W1p.value v x ^ 2) *
        W1p.value φ x ∧
    ⟪W1p.gradient v, W1p.gradient φ⟫_ℝ + ⟪W1p.value v, W1p.value φ⟫_ℝ =
      ∫ x, (μ₂ * W1p.value v x ^ 3 + β * W1p.value u x ^ 2 * W1p.value v x) * W1p.value φ x
theorem isWeakCubicSystemSol_def {N : ℕ} (μ₁ μ₂ β : ℝ) (u v : H¹(⊤Ω[N])) :
    IsWeakCubicSystemSol μ₁ μ₂ β u v = ∀ φ : H¹(⊤Ω[N]),
      Integrable (fun x ↦ (μ₁ * W1p.value u x ^ 3 + β * W1p.value u x * W1p.value v x ^ 2) *
        W1p.value φ x) volume ∧
      Integrable (fun x ↦ (μ₂ * W1p.value v x ^ 3 + β * W1p.value u x ^ 2 * W1p.value v x) *
        W1p.value φ x) volume ∧
      ⟪W1p.gradient u, W1p.gradient φ⟫_ℝ + ⟪W1p.value u, W1p.value φ⟫_ℝ =
        ∫ x, (μ₁ * W1p.value u x ^ 3 + β * W1p.value u x * W1p.value v x ^ 2) *
          W1p.value φ x ∧
      ⟪W1p.gradient v, W1p.gradient φ⟫_ℝ + ⟪W1p.value v, W1p.value φ⟫_ℝ =
        ∫ x, (μ₂ * W1p.value v x ^ 3 + β * W1p.value u x ^ 2 * W1p.value v x) *
          W1p.value φ x := by rfl
@[simp, grind =] theorem isWeakCubicSystemSol_iff {N : ℕ} {μ₁ μ₂ β : ℝ} {u v : H¹(⊤Ω[N])} :
    IsWeakCubicSystemSol μ₁ μ₂ β u v ↔ ∀ φ : H¹(⊤Ω[N]),
      Integrable (fun x ↦ (μ₁ * W1p.value u x ^ 3 + β * W1p.value u x * W1p.value v x ^ 2) *
        W1p.value φ x) volume ∧
      Integrable (fun x ↦ (μ₂ * W1p.value v x ^ 3 + β * W1p.value u x ^ 2 * W1p.value v x) *
        W1p.value φ x) volume ∧
      ⟪W1p.gradient u, W1p.gradient φ⟫_ℝ + ⟪W1p.value u, W1p.value φ⟫_ℝ =
        ∫ x, (μ₁ * W1p.value u x ^ 3 + β * W1p.value u x * W1p.value v x ^ 2) *
          W1p.value φ x ∧
      ⟪W1p.gradient v, W1p.gradient φ⟫_ℝ + ⟪W1p.value v, W1p.value φ⟫_ℝ =
        ∫ x, (μ₂ * W1p.value v x ^ 3 + β * W1p.value u x ^ 2 * W1p.value v x) *
          W1p.value φ x := by rfl

private lemma integrable_cubic_rhs_of_dim {N : ℕ} (hN : N = 2 ∨ N = 3) (μ β : ℝ)
    (a b φ : H¹(⊤Ω[N])) :
    Integrable (fun x ↦
      (μ * W1p.value a x ^ 3 + β * W1p.value a x * W1p.value b x ^ 2) * W1p.value φ x) volume :=
  (((integrable_quad_mul_of_mem_H1 hN a a a φ).const_mul μ).add
    ((integrable_quad_mul_of_mem_H1 hN a b b φ).const_mul β)).congr
    (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)

/-- For $N \in \{2, 3\}$, the integrability clauses in `IsWeakCubicSystemSol` hold
automatically by the $H^1(\mathbb{R}^N) \hookrightarrow L^4(\mathbb{R}^N)$ embedding. -/
theorem isWeakCubicSystemSol_iff_of_dim {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ β : ℝ}
    {u v : H¹(⊤Ω[N])} :
    IsWeakCubicSystemSol μ₁ μ₂ β u v ↔ ∀ φ : H¹(⊤Ω[N]),
      ⟪W1p.gradient u, W1p.gradient φ⟫_ℝ + ⟪W1p.value u, W1p.value φ⟫_ℝ =
        ∫ x, (μ₁ * W1p.value u x ^ 3 + β * W1p.value u x * W1p.value v x ^ 2) *
          W1p.value φ x ∧
      ⟪W1p.gradient v, W1p.gradient φ⟫_ℝ + ⟪W1p.value v, W1p.value φ⟫_ℝ =
        ∫ x, (μ₂ * W1p.value v x ^ 3 + β * W1p.value u x ^ 2 * W1p.value v x) *
          W1p.value φ x := by
  refine ⟨fun h φ ↦ ⟨(isWeakCubicSystemSol_iff.mp h φ).2.2.1,
      (isWeakCubicSystemSol_iff.mp h φ).2.2.2⟩, fun h φ ↦ ?_⟩
  refine ⟨integrable_cubic_rhs_of_dim hN μ₁ β u v φ, ?_, (h φ).1, (h φ).2⟩
  exact (integrable_cubic_rhs_of_dim hN μ₂ β v u φ).congr
    (Eventually.of_forall fun _ ↦ by dsimp only; ring)

private lemma inner_l2_eq_of_ae_sub {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (y : ℝ^[N])
    (f₁ g₁ f₂ g₂ : Lp F 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])))
    (hf : (f₁ : ℝ^[N] → F) =ᵐ[volume] fun x ↦ f₂ (x - y))
    (hg : (g₁ : ℝ^[N] → F) =ᵐ[volume] fun x ↦ g₂ (x - y)) : ⟪f₁, g₁⟫_ℝ = ⟪f₂, g₂⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, setIntegral_top_eq, setIntegral_top_eq]
  have hae : (fun x ↦ ⟪f₁ x, g₁ x⟫_ℝ) =ᵐ[volume] fun x ↦ ⟪f₂ (x - y), g₂ (x - y)⟫_ℝ :=
    hf.mp (hg.mono fun x hxg hxf ↦ by change ⟪f₁ x, g₁ x⟫_ℝ = _; rw [hxf, hxg])
  rw [integral_congr_ae hae]
  exact (measurePreserving_sub_right volume y).integral_comp
    (Homeomorph.subRight y).measurableEmbedding (fun x ↦ ⟪f₂ x, g₂ x⟫_ℝ)

private lemma weak_eq_translateH1 {N : ℕ} (y : ℝ^[N]) (u φ : H¹(⊤Ω[N]))
    (f₁ f₂ : ℝ^[N] → ℝ) (hf : f₁ =ᵐ[volume] fun x ↦ f₂ (x - y))
    (hi : Integrable
      (fun x ↦ f₂ x * W1p.value (Papers.arxiv_2607_28279.translateH1 (-y) φ) x) volume)
    (he : ⟪W1p.gradient u, W1p.gradient (Papers.arxiv_2607_28279.translateH1 (-y) φ)⟫_ℝ +
        ⟪W1p.value u, W1p.value (Papers.arxiv_2607_28279.translateH1 (-y) φ)⟫_ℝ =
      ∫ x, f₂ x * W1p.value (Papers.arxiv_2607_28279.translateH1 (-y) φ) x) :
    Integrable (fun x ↦ f₁ x * W1p.value φ x) volume ∧
    ⟪W1p.gradient (Papers.arxiv_2607_28279.translateH1 y u), W1p.gradient φ⟫_ℝ +
        ⟪W1p.value (Papers.arxiv_2607_28279.translateH1 y u), W1p.value φ⟫_ℝ =
      ∫ x, f₁ x * W1p.value φ x := by
  let ψ := Papers.arxiv_2607_28279.translateH1 (-y) φ
  have heq : φ = Papers.arxiv_2607_28279.translateH1 y ψ := by
    dsimp only [ψ]
    rw [translateH1_add, add_neg_cancel, translateH1_zero]
    rfl
  have hφv : (W1p.value φ : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ W1p.value ψ (x - y) := by
    conv_lhs => rw [heq]
    exact value_translateH1_ae y ψ
  have hφg : (W1p.gradient φ : ℝ^[N] → ℝ^[N]) =ᵐ[volume] fun x ↦ W1p.gradient ψ (x - y) := by
    conv_lhs => rw [heq]
    exact gradient_translateH1_ae y ψ
  have hae : (fun x ↦ f₁ x * W1p.value φ x) =ᵐ[volume]
      (fun x ↦ f₂ x * W1p.value ψ x) ∘ fun x ↦ x - y :=
    hf.mp (hφv.mono fun _ h1 h2 ↦ by dsimp only [Function.comp_apply]; rw [h1, h2])
  refine ⟨((measurePreserving_sub_right volume y).integrable_comp_of_integrable hi).congr
    hae.symm, ?_⟩
  rw [inner_l2_eq_of_ae_sub y _ _ _ _ (gradient_translateH1_ae y u) hφg,
    inner_l2_eq_of_ae_sub y _ _ _ _ (value_translateH1_ae y u) hφv, integral_congr_ae hae]
  exact he.trans ((measurePreserving_sub_right volume y).integral_comp
    (Homeomorph.subRight y).measurableEmbedding
    (fun x ↦ f₂ x * W1p.value ψ x)).symm

/-- Simultaneous spatial translation invariance of `IsWeakCubicSystemSol`. -/
theorem IsWeakCubicSystemSol.translateH1 {N : ℕ} {μ₁ μ₂ β : ℝ} {u v : H¹(⊤Ω[N])}
    (h : IsWeakCubicSystemSol μ₁ μ₂ β u v) (y : ℝ^[N]) :
    IsWeakCubicSystemSol μ₁ μ₂ β
      (Papers.arxiv_2607_28279.translateH1 y u)
      (Papers.arxiv_2607_28279.translateH1 y v) := by
  intro φ
  let ψ : H¹(⊤Ω[N]) := Papers.arxiv_2607_28279.translateH1 (-y) φ
  have hψ := h ψ
  let tu := Papers.arxiv_2607_28279.translateH1 y u
  let tv := Papers.arxiv_2607_28279.translateH1 y v
  have hae1 : (fun x ↦ μ₁ * W1p.value tu x ^ 3 + β * W1p.value tu x * W1p.value tv x ^ 2)
      =ᵐ[volume] fun x ↦ μ₁ * W1p.value u (x - y) ^ 3 +
        β * W1p.value u (x - y) * W1p.value v (x - y) ^ 2 := by
    filter_upwards [value_translateH1_ae y u, value_translateH1_ae y v] with x hxu hxv
    rw [hxu, hxv]
  have hae2 : (fun x ↦ μ₂ * W1p.value tv x ^ 3 + β * W1p.value tu x ^ 2 * W1p.value tv x)
      =ᵐ[volume] fun x ↦ μ₂ * W1p.value v (x - y) ^ 3 +
        β * W1p.value u (x - y) ^ 2 * W1p.value v (x - y) := by
    filter_upwards [value_translateH1_ae y u, value_translateH1_ae y v] with x hxu hxv
    rw [hxu, hxv]
  have h1 := weak_eq_translateH1 y u φ _ (fun x ↦ μ₁ * W1p.value u x ^ 3 +
    β * W1p.value u x * W1p.value v x ^ 2) hae1 hψ.1 hψ.2.2.1
  have h2 := weak_eq_translateH1 y v φ _ (fun x ↦ μ₂ * W1p.value v x ^ 3 +
    β * W1p.value u x ^ 2 * W1p.value v x) hae2 hψ.2.1 hψ.2.2.2
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

/-- Component-swapping symmetry of `IsWeakCubicSystemSol`. -/
theorem IsWeakCubicSystemSol.swap {N : ℕ} {μ₁ μ₂ β : ℝ} {u v : H¹(⊤Ω[N])}
    (h : IsWeakCubicSystemSol μ₁ μ₂ β u v) : IsWeakCubicSystemSol μ₂ μ₁ β v u := by
  intro φ; obtain ⟨hi1, hi2, he1, he2⟩ := isWeakCubicSystemSol_iff.mp h φ
  have h1 : (fun x ↦ (μ₂ * W1p.value v x ^ 3 + β * W1p.value v x * W1p.value u x ^ 2) *
        W1p.value φ x) =
      fun x ↦ (μ₂ * W1p.value v x ^ 3 + β * W1p.value u x ^ 2 * W1p.value v x) *
        W1p.value φ x := funext fun _ ↦ by ring
  have h2 : (fun x ↦ (μ₁ * W1p.value u x ^ 3 + β * W1p.value v x ^ 2 * W1p.value u x) *
        W1p.value φ x) =
      fun x ↦ (μ₁ * W1p.value u x ^ 3 + β * W1p.value u x * W1p.value v x ^ 2) *
        W1p.value φ x := funext fun _ ↦ by ring
  rw [h1, h2]; exact ⟨hi2, hi1, he2, he1⟩

private lemma energyFormH1_eq_of_weak_pot {N : ℕ} (z φ : H¹(⊤Ω[N])) {V rhs : ℝ^[N] → ℝ}
    (hV : Integrable (fun x ↦ V x * W1p.value z x * W1p.value φ x) volume)
    (hR : Integrable (fun x ↦ rhs x * W1p.value φ x) volume)
    (heq : ⟪W1p.gradient z, W1p.gradient φ⟫_ℝ + (∫ x, V x * W1p.value z x * W1p.value φ x) =
      ∫ x, rhs x * W1p.value φ x) :
    PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 z φ =
      ∫ x in ⊤Ω[N], (rhs x - V x * W1p.value z x) * W1p.value φ x := by
  rw [PDE.energyFormH1_one_zero_zero_eq_inner, setIntegral_top_eq]
  have hsub := integral_sub hR hV
  have heq_sub : (∫ x, (rhs x - V x * W1p.value z x) * W1p.value φ x) =
      (∫ x, rhs x * W1p.value φ x) - ∫ x, V x * W1p.value z x * W1p.value φ x := by
    rw [← hsub]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  rw [heq_sub]; linarith

/-- Bridge from `IsWeakCubicSystemSol` to `TauCeti.PDE.energyFormH1`. -/
theorem IsWeakCubicSystemSol.energyFormH1_eq {N : ℕ} {μ₁ μ₂ β : ℝ} {u v : H¹(⊤Ω[N])}
    (h : IsWeakCubicSystemSol μ₁ μ₂ β u v) (φ : H₀¹(⊤Ω[N])) :
    PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 u (φ : H¹(⊤Ω[N])) =
      ∫ x in ⊤Ω[N], (μ₁ * W1p.value u x ^ 3 + β * W1p.value u x * W1p.value v x ^ 2 -
        W1p.value u x) * W1p.value (φ : H¹(⊤Ω[N])) x ∧
    PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 v (φ : H¹(⊤Ω[N])) =
      ∫ x in ⊤Ω[N], (μ₂ * W1p.value v x ^ 3 + β * W1p.value u x ^ 2 * W1p.value v x -
        W1p.value v x) * W1p.value (φ : H¹(⊤Ω[N])) x := by
  obtain ⟨hi1, hi2, he1, he2⟩ := isWeakCubicSystemSol_iff.mp h (φ : H¹(⊤Ω[N]))
  have hlin : ∀ z : H¹(⊤Ω[N]), Integrable (fun x ↦
      (1 : ℝ) * W1p.value z x * W1p.value (φ : H¹(⊤Ω[N])) x) volume := fun z ↦
    (((Lp.memLp (W1p.value z)).integrable_mul (Lp.memLp (W1p.value (φ : H¹(⊤Ω[N]))))).mono_measure
      (by rw [Opens.coe_top, Measure.restrict_univ])).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
  have hint : ∀ z : H¹(⊤Ω[N]), (∫ x, (1 : ℝ) * W1p.value z x * W1p.value (φ : H¹(⊤Ω[N])) x) =
      ⟪W1p.value z, W1p.value (φ : H¹(⊤Ω[N]))⟫_ℝ := fun z ↦ by
    rw [W1p.inner_value_eq_setIntegral, setIntegral_top_eq]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have h1 := energyFormH1_eq_of_weak_pot u (φ : H¹(⊤Ω[N])) (hlin u) hi1 (by rw [hint u]; exact he1)
  have h2 := energyFormH1_eq_of_weak_pot v (φ : H¹(⊤Ω[N])) (hlin v) hi2 (by rw [hint v]; exact he2)
  simp only [one_mul] at h1 h2; exact ⟨h1, h2⟩

/-- Weak $H^1(\mathbb{R}^N)$ solution of the scalar cubic equation $-\Delta w + w = w^3$. -/
def IsWeakCubicNLS {N : ℕ} (w : H¹(⊤Ω[N])) : Prop :=
  ∀ φ : H¹(⊤Ω[N]),
    Integrable (fun x ↦ W1p.value w x ^ 3 * W1p.value φ x) volume ∧
    ⟪W1p.gradient w, W1p.gradient φ⟫_ℝ + ⟪W1p.value w, W1p.value φ⟫_ℝ =
      ∫ x, W1p.value w x ^ 3 * W1p.value φ x
theorem isWeakCubicNLS_def {N : ℕ} (w : H¹(⊤Ω[N])) :
    IsWeakCubicNLS w = ∀ φ : H¹(⊤Ω[N]),
      Integrable (fun x ↦ W1p.value w x ^ 3 * W1p.value φ x) volume ∧
      ⟪W1p.gradient w, W1p.gradient φ⟫_ℝ + ⟪W1p.value w, W1p.value φ⟫_ℝ =
        ∫ x, W1p.value w x ^ 3 * W1p.value φ x := by rfl
@[simp, grind =] theorem isWeakCubicNLS_iff {N : ℕ} {w : H¹(⊤Ω[N])} :
    IsWeakCubicNLS w ↔ ∀ φ : H¹(⊤Ω[N]),
      Integrable (fun x ↦ W1p.value w x ^ 3 * W1p.value φ x) volume ∧
      ⟪W1p.gradient w, W1p.gradient φ⟫_ℝ + ⟪W1p.value w, W1p.value φ⟫_ℝ =
        ∫ x, W1p.value w x ^ 3 * W1p.value φ x := by rfl

/-- Spatial translation invariance of `IsWeakCubicNLS`. -/
theorem IsWeakCubicNLS.translateH1 {N : ℕ} {w : H¹(⊤Ω[N])} (h : IsWeakCubicNLS w)
    (y : ℝ^[N]) : IsWeakCubicNLS (Papers.arxiv_2607_28279.translateH1 y w) := fun φ ↦ by
  obtain ⟨hi, he⟩ := isWeakCubicNLS_iff.mp h (Papers.arxiv_2607_28279.translateH1 (-y) φ)
  exact weak_eq_translateH1 y w φ
    (fun x ↦ W1p.value (Papers.arxiv_2607_28279.translateH1 y w) x ^ 3)
    (fun x ↦ W1p.value w x ^ 3)
    ((value_translateH1_ae y w).mono fun _ hx ↦ by dsimp only; rw [hx]) hi he

/-- For an almost-everywhere nonnegative function $w \in H^1(\mathbb{R}^N)$, solving $-\Delta w +
w = w^3$ weakly in the sense of `IsWeakCubicNLS` is equivalent to
`TauCeti.IsAutonomousLimitSol 4 1 (ofW1pTop w)`. -/
theorem isWeakCubicNLS_iff_isAutonomousLimitSol {N : ℕ} {w : H¹(⊤Ω[N])}
    (hw : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value w x) :
    IsWeakCubicNLS w ↔ IsAutonomousLimitSol 4 1 (ofW1pTop w) := by
  have h0 : Integrable (fun _ : ℝ^[N] ↦ (0 : ℝ)) volume := integrable_zero _ _ _
  have hmul : ∀ φ : H¹(⊤Ω[N]), (fun x ↦ |W1p.value w x| ^ ((4 : ℝ) - 2) *
        W1p.value w x * W1p.value φ x) =ᵐ[volume] fun x ↦ W1p.value w x ^ 3 * W1p.value φ x :=
    fun φ ↦ hw.mono fun _ hx ↦ by
      dsimp only
      rw [abs_of_nonneg hx, show (4 : ℝ) - 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have htest : ∀ φ : H¹(⊤Ω[N]),
      (Integrable (fun x ↦ W1p.value w x ^ 3 * W1p.value φ x) volume ∧
      ⟪W1p.gradient w, W1p.gradient φ⟫_ℝ + ⟪W1p.value w, W1p.value φ⟫_ℝ =
        ∫ x, W1p.value w x ^ 3 * W1p.value φ x) ↔
      (Integrable (fun x ↦ (0 : ℝ^[N] → ℝ) x * W1p.value w x * W1p.value φ x)
        (volume.restrict ⊤Ω[N]) ∧
      Integrable (fun x ↦ |W1p.value w x| ^ ((4 : ℝ) - 2) * W1p.value w x * W1p.value φ x)
        (volume.restrict ⊤Ω[N]) ∧
      ⟪W1p.gradient w, W1p.gradient φ⟫_ℝ + (1 : ℝ) * ⟪W1p.value w, W1p.value φ⟫_ℝ +
          (∫ x in ⊤Ω[N], (0 : ℝ^[N] → ℝ) x * W1p.value w x * W1p.value φ x) =
        ∫ x in ⊤Ω[N], |W1p.value w x| ^ ((4 : ℝ) - 2) * W1p.value w x * W1p.value φ x) :=
    fun φ ↦ by
      rw [integrable_restrict_top_iff, integrable_restrict_top_iff, setIntegral_top_eq,
        setIntegral_top_eq, one_mul, integrable_congr (hmul φ), integral_congr_ae (hmul φ)]
      simp only [Pi.zero_apply, zero_mul, h0, true_and, integral_zero, add_zero]
  rw [isAutonomousLimitSol_iff, isWeakSchrodingerSol_iff]
  constructor
  · intro h v
    exact (htest (v : H¹(⊤Ω[N]))).mp (h (v : H¹(⊤Ω[N])))
  · intro h φ
    exact (htest φ).mpr (h (ofW1pTop φ))

/-- Energy functional $\mathcal{E}(u, v) = \frac{1}{2} \int_{\mathbb{R}^N} (|\nabla u|^2 + u^2
+ |\nabla v|^2 + v^2)\,dx - \frac{1}{4} \int_{\mathbb{R}^N} (\mu_1 u^4 + 2 \beta u^2 v^2 +
\mu_2 v^4)\,dx$. -/
def energyFunctional {N : ℕ} (μ₁ μ₂ β : ℝ) (u v : H¹(⊤Ω[N])) : ℝ :=
  (1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) - (1 / 4 : ℝ) * ∫ x,
    (μ₁ * W1p.value u x ^ 4 + 2 * β * W1p.value u x ^ 2 * W1p.value v x ^ 2 +
      μ₂ * W1p.value v x ^ 4)
/-- Definitional equality for `energyFunctional`. -/
theorem energyFunctional_def {N : ℕ} (μ₁ μ₂ β : ℝ) (u v : H¹(⊤Ω[N])) :
    energyFunctional μ₁ μ₂ β u v = (1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) -
      (1 / 4 : ℝ) * ∫ x, (μ₁ * W1p.value u x ^ 4 +
        2 * β * W1p.value u x ^ 2 * W1p.value v x ^ 2 + μ₂ * W1p.value v x ^ 4) := by rfl

private lemma integrable_and_norm_sq_eq_integral {N : ℕ} (u : H¹(⊤Ω[N])) :
    Integrable (fun x : ℝ^[N] ↦ ‖W1p.gradient u x‖ ^ 2 + W1p.value u x ^ 2) volume ∧
    ‖u‖ ^ 2 = ∫ x : ℝ^[N], (‖W1p.gradient u x‖ ^ 2 + W1p.value u x ^ 2) := by
  have hg : Integrable (fun x : ℝ^[N] ↦ ‖W1p.gradient u x‖ ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.gradient u)).norm.integrable_sq
  have hv : Integrable (fun x : ℝ^[N] ↦ W1p.value u x ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using (Lp.memLp (W1p.value u)).integrable_sq
  refine ⟨hg.add hv, ?_⟩
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    ← W1p.integral_value_sq_eq_norm_value_sq, ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
    setIntegral_top_eq, setIntegral_top_eq, add_comm, ← integral_add hg hv]

/-- Integral expansion of `energyFunctional`. -/
theorem energyFunctional_eq_integral {N : ℕ} (μ₁ μ₂ β : ℝ) (u v : H¹(⊤Ω[N])) :
    energyFunctional μ₁ μ₂ β u v =
      (1 / 2 : ℝ) * (∫ x, (‖W1p.gradient u x‖ ^ 2 + W1p.value u x ^ 2 +
          ‖W1p.gradient v x‖ ^ 2 + W1p.value v x ^ 2)) -
        (1 / 4 : ℝ) * ∫ x, (μ₁ * W1p.value u x ^ 4 +
          2 * β * W1p.value u x ^ 2 * W1p.value v x ^ 2 + μ₂ * W1p.value v x ^ 4) := by
  have hadd := integral_add (integrable_and_norm_sq_eq_integral u).1
    (integrable_and_norm_sq_eq_integral v).1
  have heq : (∫ x, (‖W1p.gradient u x‖ ^ 2 + W1p.value u x ^ 2 +
        (‖W1p.gradient v x‖ ^ 2 + W1p.value v x ^ 2))) =
      ∫ x, (‖W1p.gradient u x‖ ^ 2 + W1p.value u x ^ 2 +
        ‖W1p.gradient v x‖ ^ 2 + W1p.value v x ^ 2) :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  rw [energyFunctional_def, (integrable_and_norm_sq_eq_integral u).2,
    (integrable_and_norm_sq_eq_integral v).2, ← hadd, heq]

/-- Simultaneous spatial translation invariance of `energyFunctional`. -/
theorem energyFunctional_translateH1 {N : ℕ} (μ₁ μ₂ β : ℝ) (y : ℝ^[N]) (u v : H¹(⊤Ω[N])) :
    energyFunctional μ₁ μ₂ β (translateH1 y u) (translateH1 y v) =
      energyFunctional μ₁ μ₂ β u v := by
  rw [energyFunctional_def, energyFunctional_def]
  refine congrArg₂ (· - ·) (congrArg _ (congrArg₂ (· + ·)
    (congrArg (· ^ 2) (norm_translateH1 y u)) (congrArg (· ^ 2) (norm_translateH1 y v))))
    (congrArg _ ?_)
  have hae : (fun x ↦ μ₁ * W1p.value (translateH1 y u) x ^ 4 +
        2 * β * W1p.value (translateH1 y u) x ^ 2 * W1p.value (translateH1 y v) x ^ 2 +
        μ₂ * W1p.value (translateH1 y v) x ^ 4) =ᵐ[volume]
      fun x ↦ μ₁ * W1p.value u (x - y) ^ 4 +
        2 * β * W1p.value u (x - y) ^ 2 * W1p.value v (x - y) ^ 2 +
        μ₂ * W1p.value v (x - y) ^ 4 := by
    filter_upwards [value_translateH1_ae y u, value_translateH1_ae y v] with x hxu hxv
    rw [hxu, hxv]
  rw [integral_congr_ae hae]
  exact (measurePreserving_sub_right volume y).integral_comp
    (Homeomorph.subRight y).measurableEmbedding
    (fun x ↦ μ₁ * W1p.value u x ^ 4 +
      2 * β * W1p.value u x ^ 2 * W1p.value v x ^ 2 + μ₂ * W1p.value v x ^ 4)

/-- Symmetry of `energyFunctional` under swapping components and parameters. -/
theorem energyFunctional_swap {N : ℕ} (μ₁ μ₂ β : ℝ) (u v : H¹(⊤Ω[N])) :
    energyFunctional μ₂ μ₁ β v u = energyFunctional μ₁ μ₂ β u v := by
  rw [energyFunctional_def, energyFunctional_def, add_comm (‖v‖ ^ 2)]
  congr 2; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)

end WeakSolutions

/-! ### Common-potential normalisation and equivalence -/

section CommonPotentialNormalisation

/-- Determinant $D := \mu_1 \mu_2 - \beta^2$ of the cubic coupling matrix. -/
def normDet (μ₁ μ₂ β : ℝ) : ℝ := μ₁ * μ₂ - β ^ 2
/-- Definitional equality for `normDet`. -/
theorem normDet_def (μ₁ μ₂ β : ℝ) : normDet μ₁ μ₂ β = μ₁ * μ₂ - β ^ 2 := by rfl
/-- First normalisation scale $\lambda_1 := \sqrt{(\mu_2 - \beta) / D}$. -/
def normScale₁ (μ₁ μ₂ β : ℝ) : ℝ := Real.sqrt ((μ₂ - β) / normDet μ₁ μ₂ β)
/-- Definitional equality for `normScale₁`. -/
theorem normScale₁_def (μ₁ μ₂ β : ℝ) :
    normScale₁ μ₁ μ₂ β = Real.sqrt ((μ₂ - β) / normDet μ₁ μ₂ β) := by rfl
/-- Second normalisation scale $\lambda_2 := \sqrt{(\mu_1 - \beta) / D}$. -/
def normScale₂ (μ₁ μ₂ β : ℝ) : ℝ := Real.sqrt ((μ₁ - β) / normDet μ₁ μ₂ β)
/-- Definitional equality for `normScale₂`. -/
theorem normScale₂_def (μ₁ μ₂ β : ℝ) :
    normScale₂ μ₁ μ₂ β = Real.sqrt ((μ₁ - β) / normDet μ₁ μ₂ β) := by rfl
/-- Normalised cubic coefficient $\delta := (\mu_1 - \beta)(\mu_2 - \beta) / D$. -/
def normDelta (μ₁ μ₂ β : ℝ) : ℝ := (μ₁ - β) * (μ₂ - β) / normDet μ₁ μ₂ β
/-- Definitional equality for `normDelta`. -/
theorem normDelta_def (μ₁ μ₂ β : ℝ) :
    normDelta μ₁ μ₂ β = (μ₁ - β) * (μ₂ - β) / normDet μ₁ μ₂ β := by rfl
/-- Normalised potential coupling $\varepsilon := \beta (\mu_1 + \mu_2 - 2\beta) / D$. -/
def normEps (μ₁ μ₂ β : ℝ) : ℝ := β * (μ₁ + μ₂ - 2 * β) / normDet μ₁ μ₂ β
/-- Definitional equality for `normEps`. -/
theorem normEps_def (μ₁ μ₂ β : ℝ) :
    normEps μ₁ μ₂ β = β * (μ₁ + μ₂ - 2 * β) / normDet μ₁ μ₂ β := by rfl
/-- First convex weight $\theta_1 := (\mu_2 - \beta) / (\mu_1 + \mu_2 - 2\beta)$. -/
def normTheta₁ (μ₁ μ₂ β : ℝ) : ℝ := (μ₂ - β) / (μ₁ + μ₂ - 2 * β)
/-- Definitional equality for `normTheta₁`. -/
theorem normTheta₁_def (μ₁ μ₂ β : ℝ) :
    normTheta₁ μ₁ μ₂ β = (μ₂ - β) / (μ₁ + μ₂ - 2 * β) := by rfl
/-- Second convex weight $\theta_2 := (\mu_1 - \beta) / (\mu_1 + \mu_2 - 2\beta)$. -/
def normTheta₂ (μ₁ μ₂ β : ℝ) : ℝ := (μ₁ - β) / (μ₁ + μ₂ - 2 * β)
/-- Definitional equality for `normTheta₂`. -/
theorem normTheta₂_def (μ₁ μ₂ β : ℝ) :
    normTheta₂ μ₁ μ₂ β = (μ₁ - β) / (μ₁ + μ₂ - 2 * β) := by rfl

/-- Symmetry of `normDet` under exchanging $\mu_1$ and $\mu_2$. -/
theorem normDet_swap (μ₁ μ₂ β : ℝ) : normDet μ₂ μ₁ β = normDet μ₁ μ₂ β := by
  rw [normDet_def, normDet_def]; ring
/-- Exchanging $\mu_1$ and $\mu_2$ swaps `normScale₁` with `normScale₂`. -/
theorem normScale₁_swap (μ₁ μ₂ β : ℝ) : normScale₁ μ₂ μ₁ β = normScale₂ μ₁ μ₂ β := by
  rw [normScale₁_def, normScale₂_def, normDet_swap]
/-- Exchanging $\mu_1$ and $\mu_2$ swaps `normScale₂` with `normScale₁`. -/
theorem normScale₂_swap (μ₁ μ₂ β : ℝ) : normScale₂ μ₂ μ₁ β = normScale₁ μ₁ μ₂ β := by
  rw [normScale₂_def, normScale₁_def, normDet_swap]
/-- Symmetry of `normDelta` under exchanging $\mu_1$ and $\mu_2$. -/
theorem normDelta_swap (μ₁ μ₂ β : ℝ) : normDelta μ₂ μ₁ β = normDelta μ₁ μ₂ β := by
  rw [normDelta_def, normDelta_def, normDet_swap]; ring
/-- Symmetry of `normEps` under exchanging $\mu_1$ and $\mu_2$. -/
theorem normEps_swap (μ₁ μ₂ β : ℝ) : normEps μ₂ μ₁ β = normEps μ₁ μ₂ β := by
  rw [normEps_def, normEps_def, normDet_swap]; ring
/-- Exchanging $\mu_1$ and $\mu_2$ swaps `normTheta₁` with `normTheta₂`. -/
theorem normTheta₁_swap (μ₁ μ₂ β : ℝ) : normTheta₁ μ₂ μ₁ β = normTheta₂ μ₁ μ₂ β := by
  rw [normTheta₁_def, normTheta₂_def, add_comm μ₂ μ₁]
/-- Exchanging $\mu_1$ and $\mu_2$ swaps `normTheta₂` with `normTheta₁`. -/
theorem normTheta₂_swap (μ₁ μ₂ β : ℝ) : normTheta₂ μ₂ μ₁ β = normTheta₁ μ₁ μ₂ β := by
  rw [normTheta₂_def, normTheta₁_def, add_comm μ₂ μ₁]

/-- Weighted quadratic density $P(x) := \theta_1 y_1(x)^2 + \theta_2 y_2(x)^2$. -/
def commonPotP {N : ℕ} (θ₁ θ₂ : ℝ) (y₁ y₂ : H¹(⊤Ω[N])) (x : ℝ^[N]) : ℝ :=
  θ₁ * W1p.value y₁ x ^ 2 + θ₂ * W1p.value y₂ x ^ 2
/-- Definitional equality for `commonPotP`. -/
theorem commonPotP_def {N : ℕ} (θ₁ θ₂ : ℝ) (y₁ y₂ : H¹(⊤Ω[N])) :
    commonPotP θ₁ θ₂ y₁ y₂ = fun x ↦ θ₁ * W1p.value y₁ x ^ 2 + θ₂ * W1p.value y₂ x ^ 2 := by
  rfl
/-- Pointwise evaluation of `commonPotP`. -/
@[simp, grind =] theorem commonPotP_apply {N : ℕ} (θ₁ θ₂ : ℝ) (y₁ y₂ : H¹(⊤Ω[N]))
    (x : ℝ^[N]) :
    commonPotP θ₁ θ₂ y₁ y₂ x = θ₁ * W1p.value y₁ x ^ 2 + θ₂ * W1p.value y₂ x ^ 2 := by rfl
/-- Symmetry of `commonPotP` under exchanging components and weights. -/
theorem commonPotP_swap {N : ℕ} (θ₁ θ₂ : ℝ) (y₁ y₂ : H¹(⊤Ω[N])) (x : ℝ^[N]) :
    commonPotP θ₂ θ₁ y₂ y₁ x = commonPotP θ₁ θ₂ y₁ y₂ x := by
  rw [commonPotP_apply, commonPotP_apply, add_comm]

/-- Self-consistent common potential $\mathcal{V}(x) := 1 - \varepsilon P(x)$. -/
def commonPotV {N : ℕ} (ε θ₁ θ₂ : ℝ) (y₁ y₂ : H¹(⊤Ω[N])) (x : ℝ^[N]) : ℝ :=
  1 - ε * commonPotP θ₁ θ₂ y₁ y₂ x
/-- Definitional equality for `commonPotV`. -/
theorem commonPotV_def {N : ℕ} (ε θ₁ θ₂ : ℝ) (y₁ y₂ : H¹(⊤Ω[N])) :
    commonPotV ε θ₁ θ₂ y₁ y₂ = fun x ↦ 1 - ε * commonPotP θ₁ θ₂ y₁ y₂ x := by rfl
/-- Pointwise evaluation of `commonPotV`. -/
@[simp, grind =] theorem commonPotV_apply {N : ℕ} (ε θ₁ θ₂ : ℝ) (y₁ y₂ : H¹(⊤Ω[N]))
    (x : ℝ^[N]) :
    commonPotV ε θ₁ θ₂ y₁ y₂ x = 1 - ε * commonPotP θ₁ θ₂ y₁ y₂ x := by rfl
/-- Symmetry of `commonPotV` under exchanging components and weights. -/
theorem commonPotV_swap {N : ℕ} (ε θ₁ θ₂ : ℝ) (y₁ y₂ : H¹(⊤Ω[N])) (x : ℝ^[N]) :
    commonPotV ε θ₂ θ₁ y₂ y₁ x = commonPotV ε θ₁ θ₂ y₁ y₂ x := by
  rw [commonPotV_apply, commonPotV_apply, commonPotP_swap]

/-- Weak $H^1(\mathbb{R}^N)$ solution of the normalised common-potential system
$-\Delta y_i + \mathcal{V} y_i = \delta y_i^3$ ($i \in \{1, 2\}$) in $\mathbb{R}^N$. -/
def IsWeakCommonPotSol {N : ℕ} (δ ε θ₁ θ₂ : ℝ) (y₁ y₂ : H¹(⊤Ω[N])) : Prop :=
  ∀ φ : H¹(⊤Ω[N]),
    Integrable (fun x ↦ commonPotV ε θ₁ θ₂ y₁ y₂ x * W1p.value y₁ x * W1p.value φ x) volume ∧
    Integrable (fun x ↦ δ * W1p.value y₁ x ^ 3 * W1p.value φ x) volume ∧
    Integrable (fun x ↦ commonPotV ε θ₁ θ₂ y₁ y₂ x * W1p.value y₂ x * W1p.value φ x) volume ∧
    Integrable (fun x ↦ δ * W1p.value y₂ x ^ 3 * W1p.value φ x) volume ∧
    ⟪W1p.gradient y₁, W1p.gradient φ⟫_ℝ +
        (∫ x, commonPotV ε θ₁ θ₂ y₁ y₂ x * W1p.value y₁ x * W1p.value φ x) =
      ∫ x, δ * W1p.value y₁ x ^ 3 * W1p.value φ x ∧
    ⟪W1p.gradient y₂, W1p.gradient φ⟫_ℝ +
        (∫ x, commonPotV ε θ₁ θ₂ y₁ y₂ x * W1p.value y₂ x * W1p.value φ x) =
      ∫ x, δ * W1p.value y₂ x ^ 3 * W1p.value φ x
theorem isWeakCommonPotSol_def {N : ℕ} (δ ε θ₁ θ₂ : ℝ) (y₁ y₂ : H¹(⊤Ω[N])) :
    IsWeakCommonPotSol δ ε θ₁ θ₂ y₁ y₂ = ∀ φ : H¹(⊤Ω[N]),
      Integrable (fun x ↦ commonPotV ε θ₁ θ₂ y₁ y₂ x * W1p.value y₁ x * W1p.value φ x) volume ∧
      Integrable (fun x ↦ δ * W1p.value y₁ x ^ 3 * W1p.value φ x) volume ∧
      Integrable (fun x ↦ commonPotV ε θ₁ θ₂ y₁ y₂ x * W1p.value y₂ x * W1p.value φ x) volume ∧
      Integrable (fun x ↦ δ * W1p.value y₂ x ^ 3 * W1p.value φ x) volume ∧
      ⟪W1p.gradient y₁, W1p.gradient φ⟫_ℝ +
          (∫ x, commonPotV ε θ₁ θ₂ y₁ y₂ x * W1p.value y₁ x * W1p.value φ x) =
        ∫ x, δ * W1p.value y₁ x ^ 3 * W1p.value φ x ∧
      ⟪W1p.gradient y₂, W1p.gradient φ⟫_ℝ +
          (∫ x, commonPotV ε θ₁ θ₂ y₁ y₂ x * W1p.value y₂ x * W1p.value φ x) =
        ∫ x, δ * W1p.value y₂ x ^ 3 * W1p.value φ x := by rfl
@[simp, grind =] theorem isWeakCommonPotSol_iff {N : ℕ} {δ ε θ₁ θ₂ : ℝ}
    {y₁ y₂ : H¹(⊤Ω[N])} :
    IsWeakCommonPotSol δ ε θ₁ θ₂ y₁ y₂ ↔ ∀ φ : H¹(⊤Ω[N]),
      Integrable (fun x ↦ commonPotV ε θ₁ θ₂ y₁ y₂ x * W1p.value y₁ x * W1p.value φ x) volume ∧
      Integrable (fun x ↦ δ * W1p.value y₁ x ^ 3 * W1p.value φ x) volume ∧
      Integrable (fun x ↦ commonPotV ε θ₁ θ₂ y₁ y₂ x * W1p.value y₂ x * W1p.value φ x) volume ∧
      Integrable (fun x ↦ δ * W1p.value y₂ x ^ 3 * W1p.value φ x) volume ∧
      ⟪W1p.gradient y₁, W1p.gradient φ⟫_ℝ +
          (∫ x, commonPotV ε θ₁ θ₂ y₁ y₂ x * W1p.value y₁ x * W1p.value φ x) =
        ∫ x, δ * W1p.value y₁ x ^ 3 * W1p.value φ x ∧
      ⟪W1p.gradient y₂, W1p.gradient φ⟫_ℝ +
          (∫ x, commonPotV ε θ₁ θ₂ y₁ y₂ x * W1p.value y₂ x * W1p.value φ x) =
        ∫ x, δ * W1p.value y₂ x ^ 3 * W1p.value φ x := by rfl

private lemma integrable_commonPotV_mul_of_dim {N : ℕ} (hN : N = 2 ∨ N = 3)
    (ε θ₁ θ₂ : ℝ) (y₁ y₂ z φ : H¹(⊤Ω[N])) :
    Integrable (fun x ↦ commonPotV ε θ₁ θ₂ y₁ y₂ x * W1p.value z x * W1p.value φ x) volume := by
  have hzφ : Integrable (fun x ↦ W1p.value z x * W1p.value φ x) volume :=
    (((Lp.memLp (W1p.value z)).integrable_mul (Lp.memLp (W1p.value φ))).mono_measure
      (by rw [Opens.coe_top, Measure.restrict_univ])).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply])
  have h1 := (integrable_quad_mul_of_mem_H1 hN y₁ y₁ z φ).const_mul (ε * θ₁)
  have h2 := (integrable_quad_mul_of_mem_H1 hN y₂ y₂ z φ).const_mul (ε * θ₂)
  refine (hzφ.sub (h1.add h2)).congr (Eventually.of_forall fun _ ↦ ?_)
  dsimp only [Pi.sub_apply, Pi.add_apply]; rw [commonPotV_apply, commonPotP_apply]; ring

private lemma integrable_delta_cube_of_dim {N : ℕ} (hN : N = 2 ∨ N = 3)
    (δ : ℝ) (z φ : H¹(⊤Ω[N])) :
    Integrable (fun x ↦ δ * W1p.value z x ^ 3 * W1p.value φ x) volume :=
  ((integrable_quad_mul_of_mem_H1 hN z z z φ).const_mul δ).congr
    (Eventually.of_forall fun _ ↦ by dsimp only; ring)

/-- For $N \in \{2, 3\}$, the integrability clauses in `IsWeakCommonPotSol` hold
automatically. -/
theorem isWeakCommonPotSol_iff_of_dim {N : ℕ} (hN : N = 2 ∨ N = 3) {δ ε θ₁ θ₂ : ℝ}
    {y₁ y₂ : H¹(⊤Ω[N])} :
    IsWeakCommonPotSol δ ε θ₁ θ₂ y₁ y₂ ↔ ∀ φ : H¹(⊤Ω[N]),
      ⟪W1p.gradient y₁, W1p.gradient φ⟫_ℝ +
          (∫ x, commonPotV ε θ₁ θ₂ y₁ y₂ x * W1p.value y₁ x * W1p.value φ x) =
        ∫ x, δ * W1p.value y₁ x ^ 3 * W1p.value φ x ∧
      ⟪W1p.gradient y₂, W1p.gradient φ⟫_ℝ +
          (∫ x, commonPotV ε θ₁ θ₂ y₁ y₂ x * W1p.value y₂ x * W1p.value φ x) =
        ∫ x, δ * W1p.value y₂ x ^ 3 * W1p.value φ x :=
  ⟨fun h φ ↦ ⟨(isWeakCommonPotSol_iff.mp h φ).2.2.2.2.1,
      (isWeakCommonPotSol_iff.mp h φ).2.2.2.2.2⟩,
    fun h φ ↦ ⟨integrable_commonPotV_mul_of_dim hN ε θ₁ θ₂ y₁ y₂ y₁ φ,
      integrable_delta_cube_of_dim hN δ y₁ φ,
      integrable_commonPotV_mul_of_dim hN ε θ₁ θ₂ y₁ y₂ y₂ φ,
      integrable_delta_cube_of_dim hN δ y₂ φ, (h φ).1, (h φ).2⟩⟩

/-- Component-swapping symmetry of `IsWeakCommonPotSol`. -/
theorem IsWeakCommonPotSol.swap {N : ℕ} {δ ε θ₁ θ₂ : ℝ} {y₁ y₂ : H¹(⊤Ω[N])}
    (h : IsWeakCommonPotSol δ ε θ₁ θ₂ y₁ y₂) : IsWeakCommonPotSol δ ε θ₂ θ₁ y₂ y₁ := by
  intro φ; obtain ⟨hi1, hi2, hi3, hi4, he1, he2⟩ := isWeakCommonPotSol_iff.mp h φ
  simp_rw [commonPotV_swap]; exact ⟨hi3, hi4, hi1, hi2, he2, he1⟩

/-- Bridge from `IsWeakCommonPotSol` to `TauCeti.PDE.energyFormH1`. -/
theorem IsWeakCommonPotSol.energyFormH1_eq {N : ℕ} {δ ε θ₁ θ₂ : ℝ} {y₁ y₂ : H¹(⊤Ω[N])}
    (h : IsWeakCommonPotSol δ ε θ₁ θ₂ y₁ y₂) (φ : H₀¹(⊤Ω[N])) :
    PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 y₁ (φ : H¹(⊤Ω[N])) =
      ∫ x in ⊤Ω[N], (δ * W1p.value y₁ x ^ 3 - commonPotV ε θ₁ θ₂ y₁ y₂ x * W1p.value y₁ x) *
        W1p.value (φ : H¹(⊤Ω[N])) x ∧
    PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 y₂ (φ : H¹(⊤Ω[N])) =
      ∫ x in ⊤Ω[N], (δ * W1p.value y₂ x ^ 3 - commonPotV ε θ₁ θ₂ y₁ y₂ x * W1p.value y₂ x) *
        W1p.value (φ : H¹(⊤Ω[N])) x := by
  obtain ⟨hi1, hi2, hi3, hi4, he1, he2⟩ := isWeakCommonPotSol_iff.mp h (φ : H¹(⊤Ω[N]))
  exact ⟨energyFormH1_eq_of_weak_pot y₁ (φ : H¹(⊤Ω[N])) hi1 hi2 he1,
    energyFormH1_eq_of_weak_pot y₂ (φ : H¹(⊤Ω[N])) hi3 hi4 he2⟩

/-- In the weak-coupling regime $0 < \beta < \min\{\mu_1, \mu_2\}$, all common-potential
parameters satisfy $D > 0$, $0 < \delta < 1$, $\varepsilon = 1 - \delta > 0$,
$\theta_1, \theta_2 > 0$, $\theta_1 + \theta_2 = 1$, together with $\varepsilon \theta_i = \beta
\lambda_i^2$ and $\delta + \varepsilon \theta_i = \mu_i \lambda_i^2$ for $i = 1, 2$. -/
theorem lemma3_1_params {μ₁ μ₂ β : ℝ} (hβ : 0 < β) (hmin : β < min μ₁ μ₂) :
    0 < normDet μ₁ μ₂ β ∧ 0 < normDelta μ₁ μ₂ β ∧ normDelta μ₁ μ₂ β < 1 ∧
    normEps μ₁ μ₂ β = 1 - normDelta μ₁ μ₂ β ∧ 0 < normEps μ₁ μ₂ β ∧
    0 < normTheta₁ μ₁ μ₂ β ∧ 0 < normTheta₂ μ₁ μ₂ β ∧
    normTheta₁ μ₁ μ₂ β + normTheta₂ μ₁ μ₂ β = 1 ∧
    normEps μ₁ μ₂ β * normTheta₁ μ₁ μ₂ β = β * normScale₁ μ₁ μ₂ β ^ 2 ∧
    normEps μ₁ μ₂ β * normTheta₂ μ₁ μ₂ β = β * normScale₂ μ₁ μ₂ β ^ 2 ∧
    normDelta μ₁ μ₂ β + normEps μ₁ μ₂ β * normTheta₁ μ₁ μ₂ β = μ₁ * normScale₁ μ₁ μ₂ β ^ 2 ∧
    normDelta μ₁ μ₂ β + normEps μ₁ μ₂ β * normTheta₂ μ₁ μ₂ β =
      μ₂ * normScale₂ μ₁ μ₂ β ^ 2 := by
  have h1 : β < μ₁ := lt_of_lt_of_le hmin (min_le_left _ _)
  have h2 : β < μ₂ := lt_of_lt_of_le hmin (min_le_right _ _)
  have hsum : 0 < μ₁ + μ₂ - 2 * β := by linarith
  have hD : 0 < normDet μ₁ μ₂ β := by
    rw [normDet_def]; linarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2), mul_pos hβ hsum]
  have hδ : 0 < normDelta μ₁ μ₂ β := by
    rw [normDelta_def]; exact div_pos (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)) hD
  have hε_eq : normEps μ₁ μ₂ β = 1 - normDelta μ₁ μ₂ β := by
    rw [normEps_def, normDelta_def, one_sub_div hD.ne', normDet_def]; congr 1; ring
  have hε : 0 < normEps μ₁ μ₂ β := by
    rw [normEps_def]; exact div_pos (mul_pos hβ hsum) hD
  have hθ₁ : 0 < normTheta₁ μ₁ μ₂ β := by
    rw [normTheta₁_def]; exact div_pos (sub_pos.mpr h2) hsum
  have hθ₂ : 0 < normTheta₂ μ₁ μ₂ β := by
    rw [normTheta₂_def]; exact div_pos (sub_pos.mpr h1) hsum
  have hθsum : normTheta₁ μ₁ μ₂ β + normTheta₂ μ₁ μ₂ β = 1 := by
    rw [normTheta₁_def, normTheta₂_def, ← add_div,
      show (μ₂ - β) + (μ₁ - β) = μ₁ + μ₂ - 2 * β by ring, div_self hsum.ne']
  have hs1 : normScale₁ μ₁ μ₂ β ^ 2 = (μ₂ - β) / normDet μ₁ μ₂ β := by
    rw [normScale₁_def, Real.sq_sqrt (div_nonneg (sub_pos.mpr h2).le hD.le)]
  have hs2 : normScale₂ μ₁ μ₂ β ^ 2 = (μ₁ - β) / normDet μ₁ μ₂ β := by
    rw [normScale₂_def, Real.sq_sqrt (div_nonneg (sub_pos.mpr h1).le hD.le)]
  have he1 : normEps μ₁ μ₂ β * normTheta₁ μ₁ μ₂ β = β * ((μ₂ - β) / normDet μ₁ μ₂ β) := by
    rw [normEps_def, normTheta₁_def, div_mul_div_comm, mul_assoc β,
      mul_comm (μ₁ + μ₂ - 2 * β), ← mul_assoc, mul_div_mul_right _ _ hsum.ne', mul_div_assoc']
  have he2 : normEps μ₁ μ₂ β * normTheta₂ μ₁ μ₂ β = β * ((μ₁ - β) / normDet μ₁ μ₂ β) := by
    rw [normEps_def, normTheta₂_def, div_mul_div_comm, mul_assoc β,
      mul_comm (μ₁ + μ₂ - 2 * β), ← mul_assoc, mul_div_mul_right _ _ hsum.ne', mul_div_assoc']
  refine ⟨hD, hδ, by linarith, hε_eq, hε, hθ₁, hθ₂, hθsum,
    he1.trans (by rw [hs1]), he2.trans (by rw [hs2]), ?_, ?_⟩
  · rw [he1, normDelta_def, mul_div_assoc', ← add_div, hs1, mul_div_assoc']; congr 1; ring
  · rw [he2, normDelta_def, mul_div_assoc', ← add_div, hs2, mul_div_assoc']; congr 1; ring

/-- Strict positivity of the first normalisation scale $\lambda_1$ in the weak-coupling regime
$0 < \beta < \min\{\mu_1, \mu_2\}$. -/
theorem normScale₁_pos {μ₁ μ₂ β : ℝ} (hβ : 0 < β) (hmin : β < min μ₁ μ₂) :
    0 < normScale₁ μ₁ μ₂ β := by
  have h2 : β < μ₂ := lt_of_lt_of_le hmin (min_le_right _ _)
  rw [normScale₁_def]
  exact Real.sqrt_pos.mpr (div_pos (sub_pos.mpr h2) (lemma3_1_params hβ hmin).1)

/-- Strict positivity of the second normalisation scale $\lambda_2$ in the weak-coupling regime
$0 < \beta < \min\{\mu_1, \mu_2\}$. -/
theorem normScale₂_pos {μ₁ μ₂ β : ℝ} (hβ : 0 < β) (hmin : β < min μ₁ μ₂) :
    0 < normScale₂ μ₁ μ₂ β := by
  rw [← normScale₁_swap]; exact normScale₁_pos hβ (by rwa [min_comm])

private lemma lemma3_1_ptwise_alg {μ β lam₁ lam₂ del eps th₁ th₂ a b p : ℝ}
    (h₁ : del + eps * th₁ = μ * lam₁ ^ 2) (h₂ : eps * th₂ = β * lam₂ ^ 2) :
    (μ * (lam₁ * a) ^ 3 + β * (lam₁ * a) * (lam₂ * b) ^ 2) * p =
      lam₁ * ((del * a ^ 3 + eps * (th₁ * a ^ 2 + th₂ * b ^ 2) * a) * p) := by
  calc (μ * (lam₁ * a) ^ 3 + β * (lam₁ * a) * (lam₂ * b) ^ 2) * p
      = lam₁ * (((μ * lam₁ ^ 2) * a ^ 3 + (β * lam₂ ^ 2) * a * b ^ 2) * p) := by ring
    _ = lam₁ * ((del * a ^ 3 + eps * (th₁ * a ^ 2 + th₂ * b ^ 2) * a) * p) := by
        rw [← h₁, ← h₂]; ring

private lemma lemma3_1_eq_iff {N : ℕ} (hN : N = 2 ∨ N = 3)
    {μ β lam₁ lam₂ del eps th₁ th₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (h₁ : del + eps * th₁ = μ * lam₁ ^ 2) (h₂ : eps * th₂ = β * lam₂ ^ 2)
    (u v φ : H¹(⊤Ω[N])) :
    (⟪W1p.gradient u, W1p.gradient φ⟫_ℝ + ⟪W1p.value u, W1p.value φ⟫_ℝ =
      ∫ x, (μ * W1p.value u x ^ 3 + β * W1p.value u x * W1p.value v x ^ 2) * W1p.value φ x) ↔
    (⟪W1p.gradient (lam₁⁻¹ • u), W1p.gradient φ⟫_ℝ +
        (∫ x, commonPotV eps th₁ th₂ (lam₁⁻¹ • u) (lam₂⁻¹ • v) x *
          W1p.value (lam₁⁻¹ • u) x * W1p.value φ x) =
      ∫ x, del * W1p.value (lam₁⁻¹ • u) x ^ 3 * W1p.value φ x) := by
  let y₁ : H¹(⊤Ω[N]) := lam₁⁻¹ • u
  let y₂ : H¹(⊤Ω[N]) := lam₂⁻¹ • v
  have hu_eq : u = lam₁ • y₁ := by simp only [y₁, smul_smul, mul_inv_cancel₀ hlam₁.ne', one_smul]
  have hv_eq : v = lam₂ • y₂ := by simp only [y₂, smul_smul, mul_inv_cancel₀ hlam₂.ne', one_smul]
  have hsc : ∀ (c : ℝ) (z : H¹(⊤Ω[N])),
      (W1p.value (c • z) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ c * W1p.value z x := fun c z ↦
    (ae_eq_top_iff.mp (W1p.value_smul_ae c z)).mono fun _ hx ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul] using hx
  have hu_ae : (W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ lam₁ * W1p.value y₁ x := by
    have h := hsc lam₁ y₁; rwa [← hu_eq] at h
  have hv_ae : (W1p.value v : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ lam₂ * W1p.value y₂ x := by
    have h := hsc lam₂ y₂; rwa [← hv_eq] at h
  have hgrad_smul : W1p.gradient u = lam₁ • W1p.gradient y₁ := by rw [hu_eq, W1p.gradient_smul]
  have hval_smul : W1p.value u = lam₁ • W1p.value y₁ := by rw [hu_eq, W1p.value_smul]
  have hLHS : ⟪W1p.gradient u, W1p.gradient φ⟫_ℝ + ⟪W1p.value u, W1p.value φ⟫_ℝ =
      lam₁ * (⟪W1p.gradient y₁, W1p.gradient φ⟫_ℝ + ⟪W1p.value y₁, W1p.value φ⟫_ℝ) := by
    rw [hgrad_smul, hval_smul, inner_smul_left, inner_smul_left, RCLike.conj_to_real]; ring
  have hRHS : (∫ x, (μ * W1p.value u x ^ 3 + β * W1p.value u x * W1p.value v x ^ 2) *
        W1p.value φ x) =
      lam₁ * (∫ x, (del * W1p.value y₁ x ^ 3 +
        eps * commonPotP th₁ th₂ y₁ y₂ x * W1p.value y₁ x) * W1p.value φ x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hu_ae.mp (hv_ae.mono fun x hxv hxu ↦ ?_))
    dsimp only; rw [hxu, hxv, commonPotP_apply]; exact lemma3_1_ptwise_alg h₁ h₂
  have hint_P : Integrable (fun x ↦ eps * commonPotP th₁ th₂ y₁ y₂ x *
      W1p.value y₁ x * W1p.value φ x) volume :=
    (((integrable_quad_mul_of_mem_H1 hN y₁ y₁ y₁ φ).const_mul (eps * th₁)).add
      ((integrable_quad_mul_of_mem_H1 hN y₂ y₂ y₁ φ).const_mul (eps * th₂))).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; rw [commonPotP_apply]; ring)
  have hint_yφ : Integrable (fun x ↦ W1p.value y₁ x * W1p.value φ x) volume :=
    (((Lp.memLp (W1p.value y₁)).integrable_mul (Lp.memLp (W1p.value φ))).mono_measure
      (by rw [Opens.coe_top, Measure.restrict_univ])).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply])
  have hV_split : (∫ x, commonPotV eps th₁ th₂ y₁ y₂ x * W1p.value y₁ x * W1p.value φ x) =
      ⟪W1p.value y₁, W1p.value φ⟫_ℝ -
        ∫ x, eps * commonPotP th₁ th₂ y₁ y₂ x * W1p.value y₁ x * W1p.value φ x := by
    calc (∫ x, commonPotV eps th₁ th₂ y₁ y₂ x * W1p.value y₁ x * W1p.value φ x)
        = ∫ x, (W1p.value y₁ x * W1p.value φ x -
            eps * commonPotP th₁ th₂ y₁ y₂ x * W1p.value y₁ x * W1p.value φ x) :=
          integral_congr_ae (Eventually.of_forall fun _ ↦ by
            dsimp only; rw [commonPotV_apply]; ring)
      _ = (∫ x, W1p.value y₁ x * W1p.value φ x) -
            ∫ x, eps * commonPotP th₁ th₂ y₁ y₂ x * W1p.value y₁ x * W1p.value φ x :=
          integral_sub hint_yφ hint_P
      _ = ⟪W1p.value y₁, W1p.value φ⟫_ℝ -
            ∫ x, eps * commonPotP th₁ th₂ y₁ y₂ x * W1p.value y₁ x * W1p.value φ x := by
          rw [W1p.inner_value_eq_setIntegral, setIntegral_top_eq]
  have hRHS_split : (∫ x, (del * W1p.value y₁ x ^ 3 +
        eps * commonPotP th₁ th₂ y₁ y₂ x * W1p.value y₁ x) * W1p.value φ x) =
      (∫ x, del * W1p.value y₁ x ^ 3 * W1p.value φ x) +
        ∫ x, eps * commonPotP th₁ th₂ y₁ y₂ x * W1p.value y₁ x * W1p.value φ x := by
    calc (∫ x, (del * W1p.value y₁ x ^ 3 +
          eps * commonPotP th₁ th₂ y₁ y₂ x * W1p.value y₁ x) * W1p.value φ x)
        = ∫ x, (del * W1p.value y₁ x ^ 3 * W1p.value φ x +
            eps * commonPotP th₁ th₂ y₁ y₂ x * W1p.value y₁ x * W1p.value φ x) :=
          integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
      _ = _ := integral_add (integrable_delta_cube_of_dim hN del y₁ φ) hint_P
  change (⟪W1p.gradient u, W1p.gradient φ⟫_ℝ + ⟪W1p.value u, W1p.value φ⟫_ℝ =
      ∫ x, (μ * W1p.value u x ^ 3 + β * W1p.value u x * W1p.value v x ^ 2) * W1p.value φ x) ↔
    (⟪W1p.gradient y₁, W1p.gradient φ⟫_ℝ +
        (∫ x, commonPotV eps th₁ th₂ y₁ y₂ x * W1p.value y₁ x * W1p.value φ x) =
      ∫ x, del * W1p.value y₁ x ^ 3 * W1p.value φ x)
  rw [hLHS, hRHS, hRHS_split, hV_split]
  exact ⟨fun heq ↦ by have := mul_left_cancel₀ hlam₁.ne' heq; linarith,
    fun heq ↦ by congr 1; linarith⟩

/-- **Common-potential equivalence**: for $N \in \{2, 3\}$ and
$0 < \beta < \min\{\mu_1, \mu_2\}$, $(u, v)$ is a weak solution of the cubic Schrödinger system
`IsWeakCubicSystemSol` if and only if $(y_1, y_2) = (\lambda_1^{-1} u, \lambda_2^{-1} v)$ is a weak
solution of the common-potential system `IsWeakCommonPotSol`. -/
theorem lemma3_1 {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ β : ℝ}
    (hβ : 0 < β) (hmin : β < min μ₁ μ₂) {u v : H¹(⊤Ω[N])} :
    IsWeakCubicSystemSol μ₁ μ₂ β u v ↔
      IsWeakCommonPotSol (normDelta μ₁ μ₂ β) (normEps μ₁ μ₂ β)
        (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β)
        ((normScale₁ μ₁ μ₂ β)⁻¹ • u) ((normScale₂ μ₁ μ₂ β)⁻¹ • v) := by
  obtain ⟨_, _, _, _, _, _, _, _, hεθ₁, hεθ₂, hδ₁, hδ₂⟩ := lemma3_1_params hβ hmin
  have hlam₁ := normScale₁_pos hβ hmin
  have hlam₂ := normScale₂_pos hβ hmin
  rw [isWeakCubicSystemSol_iff_of_dim hN, isWeakCommonPotSol_iff_of_dim hN]
  refine forall_congr' fun φ ↦ ?_
  have h1 := lemma3_1_eq_iff hN hlam₁ hlam₂ hδ₁ hεθ₂ u v φ
  have h2 := lemma3_1_eq_iff hN hlam₂ hlam₁ hδ₂ hεθ₁ v u φ
  have hswap_V : (∫ x, commonPotV (normEps μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β) (normTheta₁ μ₁ μ₂ β)
        ((normScale₂ μ₁ μ₂ β)⁻¹ • v) ((normScale₁ μ₁ μ₂ β)⁻¹ • u) x *
        W1p.value ((normScale₂ μ₁ μ₂ β)⁻¹ • v) x * W1p.value φ x) =
      ∫ x, commonPotV (normEps μ₁ μ₂ β) (normTheta₁ μ₁ μ₂ β) (normTheta₂ μ₁ μ₂ β)
        ((normScale₁ μ₁ μ₂ β)⁻¹ • u) ((normScale₂ μ₁ μ₂ β)⁻¹ • v) x *
        W1p.value ((normScale₂ μ₁ μ₂ β)⁻¹ • v) x * W1p.value φ x :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [commonPotV_swap])
  have hswap_rhs : (∫ x, (μ₂ * W1p.value v x ^ 3 +
        β * W1p.value v x * W1p.value u x ^ 2) * W1p.value φ x) =
      ∫ x, (μ₂ * W1p.value v x ^ 3 +
        β * W1p.value u x ^ 2 * W1p.value v x) * W1p.value φ x :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  rw [hswap_V, hswap_rhs] at h2
  exact and_congr h1 h2

end CommonPotentialNormalisation

end Papers.arxiv_2607_28279
