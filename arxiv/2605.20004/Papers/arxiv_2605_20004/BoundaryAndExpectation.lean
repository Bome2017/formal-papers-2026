module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cătălin I. Cârstea, "A note on several
   inverse problems with generally random coefficients", arXiv:2605.20004,
   https://arxiv.org/abs/2605.20004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.Analysis.Normed.Module.Dual.Complexification

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Boundary Trace Spaces, Weak Operator Expectations, and Borel Law Recovery

Boundary trace quotients, Taylor complexification, bounded $L^\infty(\Omega)$ multiplication on
$L^2(\Omega)$, weak operator expectations via the closed graph and Banach--Steinhaus theorems,
countable dense determination of bounded bilinear forms, and Borel law recovery under injective
measurable maps in Lean with standard axioms for Cătălin I. Cârstea, *"A note on several inverse
problems with generally random coefficients"* (`arXiv:2605.20004`).

## Main declarations

* **Boundary trace space and complexification**: `BoundaryTraceSpace`,
  `instSecondCountableBoundaryTraceSpace`, `instSeparableBoundaryTraceSpace`, `boundaryTraceL`,
  `boundaryTraceToFrontierL2`, `boundaryTraceToFrontierL2_injective`, `constBoundaryTrace`,
  `constBoundaryTrace_ne_zero`, `ComplexBoundaryTraceSpace`, `sesquilinearPairing`,
  `eq_of_forall_sesquilinearPairing_self_eq`, `sesquilinearPairing_eq_of_eq`.
* **$L^2(\Omega)$ carrier and $L^\infty(\Omega)$ multiplication**: `L2Space`, `mulL2`,
  `coeFn_mulL2`, `inner_mulL2_left`, `norm_mulL2_le`.
* **Weak operator expectations**: `HasWeakOpExpectation`, `weakOpExpectation`,
  `weakOpExpectation_apply`, `sesquilinearPairing_weakOpExpectation`,
  `HasWeakHilbertExpectation`, `weakHilbertExpectation`, `inner_weakHilbertExpectation`.
* **Countable dense determination and Borel law recovery**: `eq_of_forall_apply_dense_seq`,
  `sesquilinearPairing_eq_of_forall_apply_dense_seq`, `law_eq_of_injective_measurable`,
  `law_eq_of_injective_measurable_single`.

## Source correspondence

* `\label{sec:Schrodinger-setup}`: `BoundaryTraceSpace`, `boundaryTraceL`,
  `boundaryTraceToFrontierL2`, `constBoundaryTrace`, `ComplexBoundaryTraceSpace`,
  `sesquilinearPairing`, `L2Space`, `mulL2`, `HasWeakOpExpectation`, `weakOpExpectation`,
  `HasWeakHilbertExpectation`, `weakHilbertExpectation`.
* `\label{lem:countable-DN-representation}`: `eq_of_forall_apply_dense_seq`,
  `sesquilinearPairing_eq_of_forall_apply_dense_seq`.
* `\label{prop:injective-observable-law-coeff}`: `law_eq_of_injective_measurable`,
  `law_eq_of_injective_measurable_single`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter MeasureTheory Metric Set TopologicalSpace Topology
open TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Canonical Boundary Trace Space and Complexification -/

section BoundaryTrace
variable {n : ℕ}

/-- The canonical real boundary trace space $H_\mathbb{R} = W^{1,2}(\Omega) / W_0^{1,2}(\Omega)$
equipped with the quotient Banach norm. -/
abbrev BoundaryTraceSpace (Ω : Opens (EuclideanSpace ℝ (Fin n))) : Type :=
  W1p volume Ω 2 ⧸ (w1p0Submodule volume Ω 2).toSubmodule

/-- $W_0^{1,2}(\Omega)$ is norm-closed in $W^{1,2}(\Omega)$, making `BoundaryTraceSpace Ω` a
separated real Banach space. -/
scoped instance instIsClosedW1p0Submodule (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    IsClosed (((w1p0Submodule volume Ω 2).toSubmodule : Submodule ℝ (W1p volume Ω 2)) :
      Set (W1p volume Ω 2)) := (w1p0Submodule volume Ω 2).isClosed

/-- `BoundaryTraceSpace Ω` is second-countable, as an open linear quotient of $W^{1,2}(\Omega)$. -/
scoped instance instSecondCountableBoundaryTraceSpace (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    SecondCountableTopology (BoundaryTraceSpace Ω) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (Sobolev1JetLp volume Ω 2) := inferInstance
  have : SecondCountableTopology (W1p volume Ω 2) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact (w1p0Submodule volume Ω 2).toSubmodule.isOpenQuotientMap_mkQ.secondCountableTopology

/-- `BoundaryTraceSpace Ω` is separable for every open set $\Omega \subseteq \mathbb{R}^n$. -/
scoped instance instSeparableBoundaryTraceSpace (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    SeparableSpace (BoundaryTraceSpace Ω) := inferInstance

/-- Canonical continuous linear quotient map from $W^{1,2}(\Omega)$ to `BoundaryTraceSpace Ω`. -/
def boundaryTraceL (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p volume Ω 2 →L[ℝ] BoundaryTraceSpace Ω := (w1p0Submodule volume Ω 2).toSubmodule.mkQL

theorem boundaryTraceL_apply {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p volume Ω 2) :
    boundaryTraceL Ω u = Submodule.Quotient.mk u := by rfl

/-- The quotient boundary trace map `boundaryTraceL Ω` is surjective. -/
theorem boundaryTraceL_surjective (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    Function.Surjective (boundaryTraceL Ω) := Submodule.mkQ_surjective _

@[simp, grind =]
theorem boundaryTraceL_eq_zero_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p volume Ω 2) :
    boundaryTraceL Ω u = 0 ↔ u ∈ w1p0Submodule volume Ω 2 := by
  rw [boundaryTraceL_apply, Submodule.Quotient.mk_eq_zero, ClosedSubmodule.mem_toSubmodule_iff]

theorem boundaryTraceL_eq_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u v : W1p volume Ω 2) :
    boundaryTraceL Ω u = boundaryTraceL Ω v ↔ u - v ∈ w1p0Submodule volume Ω 2 := by
  rw [← sub_eq_zero, ← map_sub, boundaryTraceL_eq_zero_iff]

private lemma dim_pos_of_isBoundedLipschitzDomain {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsBoundedLipschitzDomain S) : 0 < n := by
  rcases isBoundedLipschitzDomain_iff.mp hS with ⟨_, _, _, hL⟩
  exact (hasLipschitzBoundary_iff.mp hL).1

/-- Continuous linear injection of `BoundaryTraceSpace Ω` into $L^2(\partial\Omega)$ on a bounded
Lipschitz domain $\Omega \subset \mathbb{R}^n$. -/
def boundaryTraceToFrontierL2 {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    BoundaryTraceSpace Ω →L[ℝ]
      Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  let hn := dim_pos_of_isBoundedLipschitzDomain hΩ
  (w1p0Submodule volume Ω 2).toSubmodule.liftQL (frontierTraceEuclidL hn hΩ) fun u hu ↦ by
    rw [LinearMap.mem_ker]
    exact (mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hn hΩ u).mp hu

private lemma boundaryTraceToFrontierL2_boundaryTraceL_of_pos {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hn : 0 < n) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p volume Ω 2) :
    boundaryTraceToFrontierL2 hΩ (boundaryTraceL Ω u) = frontierTraceEuclidL hn hΩ u := by
  simp [boundaryTraceToFrontierL2, boundaryTraceL]

@[simp, grind =]
theorem boundaryTraceToFrontierL2_boundaryTraceL {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (u : W1p volume Ω 2) :
    boundaryTraceToFrontierL2 hΩ (boundaryTraceL Ω u) =
      frontierTraceEuclidL (Nat.succ_pos d) hΩ u :=
  boundaryTraceToFrontierL2_boundaryTraceL_of_pos (Nat.succ_pos d) hΩ u

/-- On a bounded Lipschitz domain $\Omega$, `boundaryTraceToFrontierL2 hΩ` is injective. -/
theorem boundaryTraceToFrontierL2_injective {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    Function.Injective (boundaryTraceToFrontierL2 hΩ) := by
  have hn := dim_pos_of_isBoundedLipschitzDomain hΩ
  rintro f₁ f₂ h
  rcases boundaryTraceL_surjective Ω f₁ with ⟨u₁, rfl⟩
  rcases boundaryTraceL_surjective Ω f₂ with ⟨u₂, rfl⟩
  rw [boundaryTraceToFrontierL2_boundaryTraceL_of_pos hn hΩ,
    boundaryTraceToFrontierL2_boundaryTraceL_of_pos hn hΩ] at h
  rwa [boundaryTraceL_eq_iff,
    mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hn hΩ, map_sub, sub_eq_zero]

/-- Constant boundary trace $c \in W^{1,2}(\Omega) / W_0^{1,2}(\Omega)$ on a bounded open set. -/
def constBoundaryTrace {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (↑Ω : Set (EuclideanSpace ℝ (Fin n)))) (c : ℝ) : BoundaryTraceSpace Ω :=
  let _ : Fact ((volume : Measure (EuclideanSpace ℝ (Fin n))) Ω < (⊤ : ℝ≥0∞)) := ⟨hΩ.measure_lt_top⟩
  boundaryTraceL Ω (W1p.const c)

private lemma constBoundaryTrace_eq_constW1p {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (↑Ω : Set (EuclideanSpace ℝ (Fin n)))) (c : ℝ) :
    constBoundaryTrace hΩ c = boundaryTraceL Ω (constW1p hΩ.measure_lt_top c) := by
  let _ : Fact ((volume : Measure (EuclideanSpace ℝ (Fin n))) Ω < (⊤ : ℝ≥0∞)) := ⟨hΩ.measure_lt_top⟩
  unfold constBoundaryTrace; congr 1; apply W1p.ext_value; rw [W1p.value_const]
  exact Lp.ext ((Lp.coeFn_const 2 _ c).trans (value_constW1p_ae hΩ.measure_lt_top c).symm)

/-- Scalar homogeneity of `constBoundaryTrace`. -/
theorem constBoundaryTrace_smul {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (↑Ω : Set (EuclideanSpace ℝ (Fin n)))) (a c : ℝ) :
    constBoundaryTrace hΩ (a * c) = a • constBoundaryTrace hΩ c := by
  rw [constBoundaryTrace_eq_constW1p, constBoundaryTrace_eq_constW1p, ← map_smul]
  congr 1; apply W1p.ext_value
  rw [← W1p.valueL_apply, ← W1p.valueL_apply, map_smul, W1p.valueL_apply, W1p.valueL_apply]
  refine Lp.ext ?_
  filter_upwards [value_constW1p_ae (Ω := Ω) hΩ.measure_lt_top (a * c),
    Lp.coeFn_smul a (W1p.value (constW1p (Ω := Ω) hΩ.measure_lt_top c)),
    value_constW1p_ae (Ω := Ω) hΩ.measure_lt_top c] with x h1 h2 h3
  simp [h1, h2, h3]

@[simp]
theorem constBoundaryTrace_zero {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (↑Ω : Set (EuclideanSpace ℝ (Fin n)))) : constBoundaryTrace hΩ 0 = 0 := by
  simpa using constBoundaryTrace_smul hΩ 0 1

/-- Every nonzero constant $c \ne 0$ defines a nonzero element of `BoundaryTraceSpace Ω` on a
nonempty bounded Lipschitz domain $\Omega \subset \mathbb{R}^n$. -/
theorem constBoundaryTrace_ne_zero {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hne : (↑Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {hΩb : IsBounded (↑Ω : Set (EuclideanSpace ℝ (Fin n)))} {c : ℝ} (hc : c ≠ 0) :
    constBoundaryTrace hΩb c ≠ 0 := by
  intro h0
  have hmul : c • constBoundaryTrace hΩb 1 = 0 := by
    have hsm := (constBoundaryTrace_smul hΩb c 1).symm; rwa [mul_one, h0] at hsm
  have h1 : constBoundaryTrace hΩb 1 = 0 := (smul_eq_zero.mp hmul).resolve_left hc
  rw [constBoundaryTrace_eq_constW1p, boundaryTraceL_eq_zero_iff] at h1
  exact const_one_not_mem_w1p0Submodule_of_isBoundedLipschitzDomain
    (dim_pos_of_isBoundedLipschitzDomain hΩ) hΩ hne hΩb.measure_lt_top h1

/-- Taylor complexification $H_\mathbb{C} = H^{1/2}(\partial\Omega; \mathbb{C})$ of the canonical
real boundary trace space. -/
abbrev ComplexBoundaryTraceSpace (Ω : Opens (EuclideanSpace ℝ (Fin n))) : Type :=
  Complexification (BoundaryTraceSpace Ω)
end BoundaryTrace

section SesquilinearPairing

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Canonical sesquilinear extension of a bounded real operator $T : X \to X^*$ to
$X_\mathbb{C} \times X_\mathbb{C} \to \mathbb{C}$, complex-linear in the first argument and
conjugate-linear in the second. -/
def sesquilinearPairing (T : X →L[ℝ] StrongDual ℝ X) (f g : Complexification X) : ℂ :=
  Complexification.strongDualEquiv X (T.complexify f) (Complexification.conj X g)

/-- Explicit real-and-imaginary decomposition of `sesquilinearPairing T f g`. -/
theorem sesquilinearPairing_def (T : X →L[ℝ] StrongDual ℝ X) (f g : Complexification X) :
    sesquilinearPairing T f g = ((T f.re g.re + T f.im g.im : ℝ) : ℂ) +
      Complex.I * ((T f.im g.re - T f.re g.im : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [sesquilinearPairing, Complexification.strongDualEquiv_apply, sub_eq_add_neg]

@[simp, grind =]
theorem sesquilinearPairing_ofReal (T : X →L[ℝ] StrongDual ℝ X) (f g : X) :
    sesquilinearPairing T (Complexification.ofReal f) (Complexification.ofReal g) = T f g := by
  simp [sesquilinearPairing_def]

/-- Recovery of the real operator evaluation $T f g$ from `sesquilinearPairing` on real vectors. -/
theorem apply_eq_re_sesquilinearPairing_ofReal (T : X →L[ℝ] StrongDual ℝ X) (f g : X) :
    T f g = (sesquilinearPairing T (Complexification.ofReal f) (Complexification.ofReal g)).re := by
  simp

/-- Additivity of `sesquilinearPairing` in the first vector argument. -/
theorem sesquilinearPairing_add_left (T : X →L[ℝ] StrongDual ℝ X) (f₁ f₂ g : Complexification X) :
    sesquilinearPairing T (f₁ + f₂) g = sesquilinearPairing T f₁ g + sesquilinearPairing T f₂ g :=
  by simp [sesquilinearPairing, map_add]

/-- Additivity of `sesquilinearPairing` in the second vector argument. -/
theorem sesquilinearPairing_add_right (T : X →L[ℝ] StrongDual ℝ X) (f g₁ g₂ : Complexification X) :
    sesquilinearPairing T f (g₁ + g₂) = sesquilinearPairing T f g₁ + sesquilinearPairing T f g₂ :=
  by simp [sesquilinearPairing, map_add]

/-- Complex linearity of `sesquilinearPairing` in the first vector argument. -/
theorem sesquilinearPairing_smul_left (T : X →L[ℝ] StrongDual ℝ X) (c : ℂ)
    (f g : Complexification X) :
    sesquilinearPairing T (c • f) g = c * sesquilinearPairing T f g := by
  simp [sesquilinearPairing, map_smul]

/-- Complex conjugate-linearity of `sesquilinearPairing` in the second vector argument. -/
theorem sesquilinearPairing_smul_right (T : X →L[ℝ] StrongDual ℝ X) (c : ℂ)
    (f g : Complexification X) :
    sesquilinearPairing T f (c • g) = star c * sesquilinearPairing T f g := by
  rw [sesquilinearPairing, map_smulₛₗ, map_smul]; rfl

/-- Additivity of `sesquilinearPairing` in the underlying real operator. -/
theorem sesquilinearPairing_add_op (T₁ T₂ : X →L[ℝ] StrongDual ℝ X) (f g : Complexification X) :
    sesquilinearPairing (T₁ + T₂) f g = sesquilinearPairing T₁ f g + sesquilinearPairing T₂ f g :=
  by simp only [sesquilinearPairing_def, add_apply, Complex.ofReal_add, Complex.ofReal_sub]; ring

/-- Subtraction compatibility of `sesquilinearPairing` in the underlying real operator. -/
theorem sesquilinearPairing_sub_op (T₁ T₂ : X →L[ℝ] StrongDual ℝ X) (f g : Complexification X) :
    sesquilinearPairing (T₁ - T₂) f g = sesquilinearPairing T₁ f g - sesquilinearPairing T₂ f g :=
  by simp only [sesquilinearPairing_def, sub_apply, Complex.ofReal_add, Complex.ofReal_sub]; ring

/-- Real scalar linearity of `sesquilinearPairing` in the underlying real operator. -/
theorem sesquilinearPairing_smul_op (r : ℝ) (T : X →L[ℝ] StrongDual ℝ X)
    (f g : Complexification X) :
    sesquilinearPairing (r • T) f g = (r : ℂ) * sesquilinearPairing T f g := by
  simp only [sesquilinearPairing_def, smul_apply, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul]; ring

/-- Equality of real operators implies equality of their sesquilinear extensions. -/
theorem sesquilinearPairing_eq_of_eq {T₁ T₂ : X →L[ℝ] StrongDual ℝ X} (h : T₁ = T₂) :
    sesquilinearPairing T₁ = sesquilinearPairing T₂ := congrArg sesquilinearPairing h

/-- **Complex polarization identity**: a bounded real operator $T : X \to X^*$ is uniquely
determined by its diagonal sesquilinear values $z \mapsto \langle T_\mathbb{C} z, z \rangle$. -/
theorem eq_of_forall_sesquilinearPairing_self_eq {T₁ T₂ : X →L[ℝ] StrongDual ℝ X}
    (h : ∀ z : Complexification X, sesquilinearPairing T₁ z z = sesquilinearPairing T₂ z z) :
    T₁ = T₂ := by
  ext f g
  have hfg := congrArg Complex.im (h ⟨f, g⟩)
  simp only [sesquilinearPairing_def, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.ofReal_re] at hfg
  have hsymm_diff : (T₁ - T₂) g f = (T₁ - T₂) f g := by simp only [sub_apply]; linarith
  have hreal : ∀ x : X, (T₁ - T₂) x x = 0 := fun x ↦ by
    have hx := congrArg Complex.re (h (Complexification.ofReal x))
    simp only [sesquilinearPairing_ofReal, Complex.ofReal_re] at hx; simp [hx]
  have hsum := hreal (f + g)
  simp only [map_add, add_apply, hreal f, hreal g, zero_add, add_zero, hsymm_diff] at hsum
  simpa [sub_eq_zero] using (by linarith : (T₁ - T₂) f g = 0)

@[simp]
theorem sesquilinearPairing_inj {T₁ T₂ : X →L[ℝ] StrongDual ℝ X} :
    sesquilinearPairing T₁ = sesquilinearPairing T₂ ↔ T₁ = T₂ :=
  ⟨fun h ↦ eq_of_forall_sesquilinearPairing_self_eq fun z ↦ congrFun (congrFun h z) z,
    sesquilinearPairing_eq_of_eq⟩

end SesquilinearPairing

/-! ### 2. $L^2(\Omega)$ Carrier and Bounded $L^\infty(\Omega)$ Multiplication -/

section L2Multiplication

/-- The real Hilbert space $L^2(\Omega)$ with respect to restricted Lebesgue measure. -/
abbrev L2Space {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) : Type :=
  Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- Pointwise multiplication by $k \in L^\infty(\Omega)$ as a bounded linear operator on
$L^2(\Omega)$. -/
def mulL2 {k : EuclideanSpace ℝ (Fin n) → ℝ} (hk : MemLp k ⊤ (volume.restrict ↑Ω)) :
    L2Space Ω →L[ℝ] L2Space Ω :=
  (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).holderL (volume.restrict ↑Ω) ⊤ 2 2 (hk.toLp k)

@[simp]
theorem coeFn_mulL2 {k : EuclideanSpace ℝ (Fin n) → ℝ} (hk : MemLp k ⊤ (volume.restrict ↑Ω))
    (f : L2Space Ω) : mulL2 hk f =ᵐ[volume.restrict ↑Ω] fun x ↦ k x * f x := by
  have h1 : mulL2 hk f =ᵐ[volume.restrict ↑Ω] fun x ↦ hk.toLp k x * f x := by
    simpa only [mulL2, holderL_apply_apply, lsmul_apply, smul_eq_mul] using
      (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).coeFn_holder (r := 2) (hk.toLp k) f
  filter_upwards [h1, hk.coeFn_toLp] with x hx hkx; rw [hx, hkx]

private lemma norm_mulL2_apply_le {k : EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : MemLp k ⊤ (volume.restrict ↑Ω)) (f : L2Space Ω) :
    ‖mulL2 hk f‖ ≤ (eLpNorm k ⊤ (volume.restrict ↑Ω)).toReal * ‖f‖ := by
  have hB : ‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 := opNorm_lsmul_le
  calc
    ‖mulL2 hk f‖ ≤ ‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * ‖hk.toLp k‖ * ‖f‖ :=
      norm_holder_apply_apply_le _ (hk.toLp k) f
    _ ≤ 1 * ‖hk.toLp k‖ * ‖f‖ := by gcongr
    _ = (eLpNorm k ⊤ (volume.restrict ↑Ω)).toReal * ‖f‖ := by rw [one_mul, Lp.norm_toLp k hk]

/-- Operator norm bound $\|\mathrm{mulL2}(k)\|_{L^2 \to L^2} \le \|k\|_{L^\infty(\Omega)}$. -/
theorem norm_mulL2_le {k : EuclideanSpace ℝ (Fin n) → ℝ} (hk : MemLp k ⊤ (volume.restrict ↑Ω)) :
    ‖mulL2 hk‖ ≤ (eLpNorm k ⊤ (volume.restrict ↑Ω)).toReal :=
  opNorm_le_bound _ ENNReal.toReal_nonneg (norm_mulL2_apply_le hk)

/-- Multiplication on $L^2(\Omega)$ depends only on the $\mathrm{a.e.}$ class of $k$. -/
theorem mulL2_congr_ae {k₁ k₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hk₁ : MemLp k₁ ⊤ (volume.restrict ↑Ω)) (hk₂ : MemLp k₂ ⊤ (volume.restrict ↑Ω))
    (h : k₁ =ᵐ[volume.restrict ↑Ω] k₂) : mulL2 hk₁ = mulL2 hk₂ := by
  ext1 f; apply Lp.ext
  filter_upwards [coeFn_mulL2 hk₁ f, coeFn_mulL2 hk₂ f, h] with x h₁ h₂ hx; rw [h₁, h₂, hx]

@[simp]
theorem mulL2_zero (hk : MemLp (0 : EuclideanSpace ℝ (Fin n) → ℝ) ⊤ (volume.restrict ↑Ω)) :
    mulL2 hk = 0 := by
  ext1 f; apply Lp.ext
  filter_upwards [coeFn_mulL2 hk f, Lp.coeFn_zero ℝ 2 _] with x hx h0
  rw [hx, Pi.zero_apply, zero_mul, zero_apply, h0, Pi.zero_apply]

/-- Additivity of `mulL2` in the $L^\infty(\Omega)$ multiplier. -/
theorem mulL2_add {k₁ k₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hk₁ : MemLp k₁ ⊤ (volume.restrict ↑Ω)) (hk₂ : MemLp k₂ ⊤ (volume.restrict ↑Ω))
    (hk : MemLp (k₁ + k₂) ⊤ (volume.restrict ↑Ω)) : mulL2 hk = mulL2 hk₁ + mulL2 hk₂ := by
  ext1 f; apply Lp.ext
  filter_upwards [coeFn_mulL2 hk f, Lp.coeFn_add (mulL2 hk₁ f) (mulL2 hk₂ f),
    coeFn_mulL2 hk₁ f, coeFn_mulL2 hk₂ f] with x h hsum h₁ h₂
  rw [h, add_apply, hsum, Pi.add_apply, Pi.add_apply, h₁, h₂, add_mul]

/-- Subtraction compatibility of `mulL2` in the $L^\infty(\Omega)$ multiplier. -/
theorem mulL2_sub {k₁ k₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hk₁ : MemLp k₁ ⊤ (volume.restrict ↑Ω)) (hk₂ : MemLp k₂ ⊤ (volume.restrict ↑Ω))
    (hk : MemLp (k₁ - k₂) ⊤ (volume.restrict ↑Ω)) : mulL2 hk = mulL2 hk₁ - mulL2 hk₂ := by
  ext1 f; apply Lp.ext
  filter_upwards [coeFn_mulL2 hk f, Lp.coeFn_sub (mulL2 hk₁ f) (mulL2 hk₂ f),
    coeFn_mulL2 hk₁ f, coeFn_mulL2 hk₂ f] with x h hsub h₁ h₂
  rw [h, sub_apply, hsub, Pi.sub_apply, Pi.sub_apply, h₁, h₂, sub_mul]

/-- Scalar linearity of `mulL2` in the $L^\infty(\Omega)$ multiplier. -/
theorem mulL2_smul {k : EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ)
    (hk : MemLp k ⊤ (volume.restrict ↑Ω)) (hck : MemLp (c • k) ⊤ (volume.restrict ↑Ω)) :
    mulL2 hck = c • mulL2 hk := by
  ext1 f; apply Lp.ext
  filter_upwards [coeFn_mulL2 hck f, Lp.coeFn_smul c (mulL2 hk f),
    coeFn_mulL2 hk f] with x h hsm hk'
  rw [h, smul_apply, hsm, Pi.smul_apply, Pi.smul_apply, hk', smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Integral representation of the $L^2(\Omega)$ inner product against `mulL2 hk f`. -/
theorem inner_mulL2_eq_integral {k : EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : MemLp k ⊤ (volume.restrict ↑Ω)) (f g : L2Space Ω) :
    ⟪mulL2 hk f, g⟫_ℝ = ∫ x in (↑Ω : Set (EuclideanSpace ℝ (Fin n))), k x * f x * g x := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_mulL2 hk f] with x hx
  simp only [RCLike.inner_apply, RCLike.conj_to_real, hx]; ring

/-- Pointwise multiplication by a real $L^\infty(\Omega)$ function is symmetric on $L^2(\Omega)$. -/
theorem inner_mulL2_left {k : EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : MemLp k ⊤ (volume.restrict ↑Ω)) (f g : L2Space Ω) :
    ⟪mulL2 hk f, g⟫_ℝ = ⟪f, mulL2 hk g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_mulL2 hk f, coeFn_mulL2 hk g] with x hxf hxg
  simp only [RCLike.inner_apply, RCLike.conj_to_real, hxf, hxg]; ring

end L2Multiplication

/-! ### 3. Weak Operator Expectations on Banach and Hilbert Spaces -/

section WeakOpExpectation

/-- Weak integrability predicate for a family of bounded operators $T_\omega : X \to X^*$ over a
measure space $(\mathcal{X}, \mu)$, requiring $\omega \mapsto (T_\omega f)(g) \in L^1(\mu)$ for all
$f, g \in X$. -/
def HasWeakOpExpectation {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳)
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (T : 𝒳 → X →L[ℝ] StrongDual ℝ X) : Prop :=
  ∀ f g : X, Integrable (fun ω ↦ T ω f g) μ

section BanachPred
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
  {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Sufficient condition for `HasWeakOpExpectation` from scalar $\mathrm{a.e.}$ measurability and
integrability of $\omega \mapsto \|T_\omega\|$. -/
theorem HasWeakOpExpectation.of_integrable_norm {T : 𝒳 → X →L[ℝ] StrongDual ℝ X}
    (hmeas : ∀ f g : X, AEStronglyMeasurable (fun ω ↦ T ω f g) μ)
    (hnorm : Integrable (fun ω ↦ ‖T ω‖) μ) : HasWeakOpExpectation μ T := fun f g ↦
  (hnorm.mul_const (‖f‖ * ‖g‖)).mono' (hmeas f g) <| Eventually.of_forall fun ω ↦
    ((T ω f).le_opNorm g).trans <|
      (mul_le_mul_of_nonneg_right ((T ω).le_opNorm f) (norm_nonneg g)).trans_eq (mul_assoc _ _ _)

/-- Closure of `HasWeakOpExpectation` under pointwise addition. -/
theorem HasWeakOpExpectation.add {T₁ T₂ : 𝒳 → X →L[ℝ] StrongDual ℝ X}
    (hT₁ : HasWeakOpExpectation μ T₁) (hT₂ : HasWeakOpExpectation μ T₂) :
    HasWeakOpExpectation μ (fun ω ↦ T₁ ω + T₂ ω) := fun f g ↦ (hT₁ f g).add (hT₂ f g)

/-- Closure of `HasWeakOpExpectation` under pointwise subtraction. -/
theorem HasWeakOpExpectation.sub {T₁ T₂ : 𝒳 → X →L[ℝ] StrongDual ℝ X}
    (hT₁ : HasWeakOpExpectation μ T₁) (hT₂ : HasWeakOpExpectation μ T₂) :
    HasWeakOpExpectation μ (fun ω ↦ T₁ ω - T₂ ω) := fun f g ↦ (hT₁ f g).sub (hT₂ f g)

/-- Closure of `HasWeakOpExpectation` under scalar multiplication. -/
theorem HasWeakOpExpectation.smul {T : 𝒳 → X →L[ℝ] StrongDual ℝ X} (c : ℝ)
    (hT : HasWeakOpExpectation μ T) : HasWeakOpExpectation μ (fun ω ↦ c • T ω) :=
  fun f g ↦ (hT f g).smul c
end BanachPred

section BanachOp
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private def integralFunctionalOfIntegrable (ℓ : 𝒳 → StrongDual ℝ X)
    (hℓ : ∀ x : X, Integrable (fun ω ↦ ℓ ω x) μ) : StrongDual ℝ X :=
  let φ : X →ₗ[ℝ] Lp ℝ 1 μ :=
    { toFun := fun x ↦ (memLp_one_iff_integrable.mpr (hℓ x)).toLp (fun ω ↦ ℓ ω x)
      map_add' := fun x y ↦ (MemLp.toLp_congr _ _
        (Eventually.of_forall fun ω ↦ map_add (ℓ ω) x y)).trans (MemLp.toLp_add _ _)
      map_smul' := fun c x ↦ (MemLp.toLp_congr _ _
        (Eventually.of_forall fun ω ↦ map_smul (ℓ ω) c x)).trans (MemLp.toLp_const_smul c _) }
  (L1.integralCLM (α := 𝒳) (E := ℝ) (μ := μ)).comp
    { toLinearMap := φ
      cont := φ.continuous_of_seq_closed_graph fun u x y hu hy ↦ by
        obtain ⟨ns, hns, hae_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
        have hae_seq : ∀ᵐ ω ∂μ, ∀ k : ℕ, (φ (u (ns k)) : 𝒳 → ℝ) ω = ℓ ω (u (ns k)) :=
          ae_all_iff.mpr fun k ↦ MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (hℓ (u (ns k))))
        apply Lp.ext
        filter_upwards [hae_lim, hae_seq,
          MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (hℓ x))] with ω hω_lim hω_seq hω_x
        have hpt : Tendsto (fun k ↦ ℓ ω (u (ns k))) atTop (𝓝 (ℓ ω x)) :=
          ((ℓ ω).continuous.tendsto x).comp (hu.comp hns.tendsto_atTop)
        exact (tendsto_nhds_unique hω_lim (hpt.congr fun k ↦ (hω_seq k).symm)).trans hω_x.symm }

private theorem integralFunctionalOfIntegrable_apply (ℓ : 𝒳 → StrongDual ℝ X)
    (hℓ : ∀ x : X, Integrable (fun ω ↦ ℓ ω x) μ) (x : X) :
    integralFunctionalOfIntegrable ℓ hℓ x = ∫ ω, ℓ ω x ∂μ := by
  change L1.integralCLM ((memLp_one_iff_integrable.mpr (hℓ x)).toLp (fun ω ↦ ℓ ω x)) = _
  rw [← L1.integral_eq, L1.integral_eq_integral]
  exact integral_congr_ae (MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (hℓ x)))

/-- Weak operator expectation $\overline{T} = \mathbb{E}[T_\omega] : X \to X^*$ on a real Banach
space $X$, constructed via the closed graph theorem and Banach--Steinhaus uniform boundedness. -/
def weakOpExpectation {T : 𝒳 → X →L[ℝ] StrongDual ℝ X} (hT : HasWeakOpExpectation μ T) :
    X →L[ℝ] StrongDual ℝ X :=
  let row : X → StrongDual ℝ X := fun f ↦ integralFunctionalOfIntegrable (fun ω ↦ T ω f) (hT f)
  let col : X → StrongDual ℝ X := fun g ↦
    integralFunctionalOfIntegrable (fun ω ↦ (T ω).flip g) (fun f ↦ hT f g)
  let rowLin : X →ₗ[ℝ] StrongDual ℝ X :=
    { toFun := row
      map_add' := fun f₁ f₂ ↦ by
        ext g; simp only [row, add_apply, integralFunctionalOfIntegrable_apply, map_add]
        exact integral_add (hT f₁ g) (hT f₂ g)
      map_smul' := fun c f ↦ by
        ext g; simp only [row, RingHom.id_apply, smul_apply, smul_eq_mul,
          integralFunctionalOfIntegrable_apply, map_smul]; exact integral_const_mul c _ }
  have hbound : ∃ C : ℝ, ∀ u : {x : X // ‖x‖ ≤ 1}, ‖row u.1‖ ≤ C :=
    banach_steinhaus (g := fun u : {x : X // ‖x‖ ≤ 1} ↦ row u.1) fun g ↦ ⟨‖col g‖, fun u ↦ by
      have hrc : row u.1 g = col g u.1 :=
        (integralFunctionalOfIntegrable_apply (fun ω ↦ T ω u.1) (hT u.1) g).trans
          (integralFunctionalOfIntegrable_apply (fun ω ↦ (T ω).flip g) (fun f ↦ hT f g) u.1).symm
      rw [hrc]; exact ((col g).le_opNorm u.1).trans
        ((mul_le_mul_of_nonneg_left u.2 (norm_nonneg _)).trans_eq (mul_one _))⟩
  LinearMap.mkContinuous rowLin (max hbound.choose 0) fun f ↦ by
    by_cases hf : f = 0
    · simp [hf]
    · have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
      let u : {x : X // ‖x‖ ≤ 1} := ⟨‖f‖⁻¹ • f, by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hfn.le, inv_mul_cancel₀ hfn.ne']⟩
      have hscale : rowLin f = ‖f‖ • row u.1 := by
        change rowLin f = ‖f‖ • rowLin (‖f‖⁻¹ • f)
        rw [← map_smul, smul_smul, mul_inv_cancel₀ hfn.ne', one_smul]
      rw [hscale, norm_smul, Real.norm_of_nonneg hfn.le, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hbound.choose_spec u).trans (le_max_left _ 0)) hfn.le

@[simp, grind =]
theorem weakOpExpectation_apply {T : 𝒳 → X →L[ℝ] StrongDual ℝ X}
    (hT : HasWeakOpExpectation μ T) (f g : X) :
    weakOpExpectation hT f g = ∫ ω, T ω f g ∂μ :=
  integralFunctionalOfIntegrable_apply (fun ω ↦ T ω f) (hT f) g

/-- Linearity of `weakOpExpectation` under addition of operator families. -/
theorem weakOpExpectation_add {T₁ T₂ : 𝒳 → X →L[ℝ] StrongDual ℝ X}
    (hT₁ : HasWeakOpExpectation μ T₁) (hT₂ : HasWeakOpExpectation μ T₂)
    (hT : HasWeakOpExpectation μ (fun ω ↦ T₁ ω + T₂ ω)) :
    weakOpExpectation hT = weakOpExpectation hT₁ + weakOpExpectation hT₂ := by
  ext f g; simp only [weakOpExpectation_apply, add_apply]; exact integral_add (hT₁ f g) (hT₂ f g)

/-- Linearity of `weakOpExpectation` under subtraction of operator families. -/
theorem weakOpExpectation_sub {T₁ T₂ : 𝒳 → X →L[ℝ] StrongDual ℝ X}
    (hT₁ : HasWeakOpExpectation μ T₁) (hT₂ : HasWeakOpExpectation μ T₂)
    (hT : HasWeakOpExpectation μ (fun ω ↦ T₁ ω - T₂ ω)) :
    weakOpExpectation hT = weakOpExpectation hT₁ - weakOpExpectation hT₂ := by
  ext f g; simp only [weakOpExpectation_apply, sub_apply]; exact integral_sub (hT₁ f g) (hT₂ f g)

/-- Scalar homogeneity of `weakOpExpectation`. -/
theorem weakOpExpectation_smul {T : 𝒳 → X →L[ℝ] StrongDual ℝ X} (c : ℝ)
    (hT : HasWeakOpExpectation μ T) (hcT : HasWeakOpExpectation μ (fun ω ↦ c • T ω)) :
    weakOpExpectation hcT = c • weakOpExpectation hT := by
  ext f g; simp only [weakOpExpectation_apply, smul_apply, smul_eq_mul]
  exact integral_const_mul c _

/-- Weak operator expectation preserves symmetry of bilinear forms. -/
theorem weakOpExpectation_symm {T : 𝒳 → X →L[ℝ] StrongDual ℝ X} (hT : HasWeakOpExpectation μ T)
    (hsym : ∀ f g : X, ∀ᵐ ω ∂μ, T ω f g = T ω g f) (f g : X) :
    weakOpExpectation hT f g = weakOpExpectation hT g f := by
  rw [weakOpExpectation_apply, weakOpExpectation_apply]; exact integral_congr_ae (hsym f g)

/-- Weak operator expectation preserves diagonal nonnegativity. -/
theorem weakOpExpectation_nonneg {T : 𝒳 → X →L[ℝ] StrongDual ℝ X} (hT : HasWeakOpExpectation μ T)
    {f : X} (hnn : ∀ᵐ ω ∂μ, 0 ≤ T ω f f) : 0 ≤ weakOpExpectation hT f f := by
  rw [weakOpExpectation_apply]; exact integral_nonneg_of_ae hnn

/-- `sesquilinearPairing` commutes with `weakOpExpectation` and complex Bochner integration. -/
theorem sesquilinearPairing_weakOpExpectation {T : 𝒳 → X →L[ℝ] StrongDual ℝ X}
    (hT : HasWeakOpExpectation μ T) (f g : Complexification X) :
    sesquilinearPairing (weakOpExpectation hT) f g = ∫ ω, sesquilinearPairing (T ω) f g ∂μ := by
  have hre : Integrable (fun ω ↦ ((T ω f.re g.re + T ω f.im g.im : ℝ) : ℂ)) μ :=
    ((hT f.re g.re).add (hT f.im g.im)).ofReal
  have him : Integrable (fun ω ↦ ((T ω f.im g.re - T ω f.re g.im : ℝ) : ℂ)) μ :=
    ((hT f.im g.re).sub (hT f.re g.im)).ofReal
  simp_rw [sesquilinearPairing_def, weakOpExpectation_apply]
  rw [integral_add hre (him.const_mul Complex.I), integral_const_mul]
  congr 1
  · rw [integral_complex_ofReal, integral_add (hT f.re g.re) (hT f.im g.im)]
  · rw [integral_complex_ofReal, integral_sub (hT f.im g.re) (hT f.re g.im)]
end BanachOp

/-- Weak integrability predicate for a family of bounded operators $G_\omega : H \to H$ on a real
Hilbert space $H$, requiring $\omega \mapsto \langle G_\omega f, g \rangle_H \in L^1(\mu)$ for all
$f, g \in H$. -/
def HasWeakHilbertExpectation {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : 𝒳 → H →L[ℝ] H) : Prop :=
  ∀ f g : H, Integrable (fun ω ↦ ⟪G ω f, g⟫_ℝ) μ

section HilbertExpectation
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}

private theorem HasWeakHilbertExpectation.hasWeakOpExpectation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : 𝒳 → H →L[ℝ] H} (hG : HasWeakHilbertExpectation μ G) :
    HasWeakOpExpectation μ (fun ω ↦ (innerSL ℝ).comp (G ω)) := hG

/-- Sufficient condition for `HasWeakHilbertExpectation` from scalar $\mathrm{a.e.}$ measurability
and operator-norm integrability. -/
theorem HasWeakHilbertExpectation.of_integrable_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : 𝒳 → H →L[ℝ] H}
    (hmeas : ∀ f g : H, AEStronglyMeasurable (fun ω ↦ ⟪G ω f, g⟫_ℝ) μ)
    (hnorm : Integrable (fun ω ↦ ‖G ω‖) μ) : HasWeakHilbertExpectation μ G := fun f g ↦
  (hnorm.mul_const (‖f‖ * ‖g‖)).mono' (hmeas f g) <| Eventually.of_forall fun ω ↦
    (norm_inner_le_norm (G ω f) g).trans <|
      (mul_le_mul_of_nonneg_right ((G ω).le_opNorm f) (norm_nonneg g)).trans_eq (mul_assoc _ _ _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Weak Hilbert operator expectation $\overline{G} = \mathbb{E}[G_\omega] : H \to H$, defined by
composing `weakOpExpectation` with `(InnerProductSpace.toDual ℝ H).symm`. -/
def weakHilbertExpectation {G : 𝒳 → H →L[ℝ] H} (hG : HasWeakHilbertExpectation μ G) : H →L[ℝ] H :=
  (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (weakOpExpectation hG.hasWeakOpExpectation)

@[simp, grind =]
theorem inner_weakHilbertExpectation {G : 𝒳 → H →L[ℝ] H}
    (hG : HasWeakHilbertExpectation μ G) (f g : H) :
    ⟪weakHilbertExpectation hG f, g⟫_ℝ = ∫ ω, ⟪G ω f, g⟫_ℝ ∂μ := by simp [weakHilbertExpectation]

/-- Weak Hilbert expectation preserves symmetry of operators. -/
theorem weakHilbertExpectation_symm {G : 𝒳 → H →L[ℝ] H} (hG : HasWeakHilbertExpectation μ G)
    (hsym : ∀ f g : H, ∀ᵐ ω ∂μ, ⟪G ω f, g⟫_ℝ = ⟪f, G ω g⟫_ℝ) (f g : H) :
    ⟪weakHilbertExpectation hG f, g⟫_ℝ = ⟪f, weakHilbertExpectation hG g⟫_ℝ := by
  rw [inner_weakHilbertExpectation, real_inner_comm (weakHilbertExpectation hG g) f,
    inner_weakHilbertExpectation]
  exact (integral_congr_ae (hsym f g)).trans
    (integral_congr_ae (Eventually.of_forall fun ω ↦ real_inner_comm (G ω g) f))

/-- Weak Hilbert expectation preserves quadratic-form nonnegativity. -/
theorem weakHilbertExpectation_nonneg {G : 𝒳 → H →L[ℝ] H} (hG : HasWeakHilbertExpectation μ G)
    {f : H} (hnn : ∀ᵐ ω ∂μ, 0 ≤ ⟪G ω f, f⟫_ℝ) : 0 ≤ ⟪weakHilbertExpectation hG f, f⟫_ℝ := by
  rw [inner_weakHilbertExpectation]; exact integral_nonneg_of_ae hnn
end HilbertExpectation
end WeakOpExpectation

/-! ### 4. Countable Dense Determination of Bounded Bilinear Forms -/

section DenseDetermination
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Two bounded real bilinear forms $B_1, B_2 : X \to X^*$ agreeing on all pairs $(f_i, f_j)$ from a
countable dense sequence $\{f_j\}_{j \in \mathbb{N}} \subset X$ are equal everywhere. -/
theorem eq_of_forall_apply_dense_seq {seq : ℕ → X} (hseq : DenseRange seq)
    {B₁ B₂ : X →L[ℝ] StrongDual ℝ X} (h : ∀ i j : ℕ, B₁ (seq i) (seq j) = B₂ (seq i) (seq j)) :
    B₁ = B₂ := by
  have hrow : ∀ i : ℕ, B₁ (seq i) = B₂ (seq i) := fun i ↦
    DFunLike.coe_injective (hseq.equalizer (B₁ (seq i)).continuous (B₂ (seq i)).continuous
      (funext (h i)))
  exact DFunLike.coe_injective (hseq.equalizer B₁.continuous B₂.continuous (funext hrow))

/-- Agreement of two real operators $B_1, B_2 : X \to X^*$ on all pairs from a dense sequence
implies equality of their complex sesquilinear extensions on $X_\mathbb{C}$. -/
theorem sesquilinearPairing_eq_of_forall_apply_dense_seq {seq : ℕ → X} (hseq : DenseRange seq)
    {B₁ B₂ : X →L[ℝ] StrongDual ℝ X} (h : ∀ i j : ℕ, B₁ (seq i) (seq j) = B₂ (seq i) (seq j)) :
    sesquilinearPairing B₁ = sesquilinearPairing B₂ :=
  sesquilinearPairing_eq_of_eq (eq_of_forall_apply_dense_seq hseq h)
end DenseDetermination

/-! ### 5. Standard Borel Law Recovery under Injective Measurable Maps -/

section BorelLawRecovery
variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]

/-- Let $X$ and $Y$ be standard Borel spaces and let $F : X \to Y$ be an injective Borel-measurable
map. If $x_1 : \Omega_1 \to X$ and $x_2 : \Omega_2 \to X$ are measurable maps with
$(F \circ x_1)_* P_1 = (F \circ x_2)_* P_2$, then $(x_1)_* P_1 = (x_2)_* P_2$. -/
theorem law_eq_of_injective_measurable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {F : X → Y} (hF : Measurable F)
    (hFinj : Function.Injective F) {x₁ : Ω₁ → X} {x₂ : Ω₂ → X}
    (hx₁ : Measurable x₁) (hx₂ : Measurable x₂)
    (hlaw : Measure.map (F ∘ x₁) P₁ = Measure.map (F ∘ x₂) P₂) :
    Measure.map x₁ P₁ = Measure.map x₂ P₂ := by
  let _ := upgradeStandardBorel Y
  exact (hF.measurableEmbedding hFinj).map_injective
    (by rwa [Measure.map_map hF hx₁, Measure.map_map hF hx₂])

/-- Specialization of `law_eq_of_injective_measurable` to two $X$-valued random variables defined on
a single measurable space $(\mathcal{X}, P)$. -/
theorem law_eq_of_injective_measurable_single {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
    {F : X → Y} (hF : Measurable F) (hFinj : Function.Injective F) {x₁ x₂ : 𝒳 → X}
    (hx₁ : Measurable x₁) (hx₂ : Measurable x₂)
    (hlaw : Measure.map (F ∘ x₁) P = Measure.map (F ∘ x₂) P) :
    Measure.map x₁ P = Measure.map x₂ P :=
  law_eq_of_injective_measurable hF hFinj hx₁ hx₂ hlaw
end BorelLawRecovery

end Papers.arxiv_2605_20004
