module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakesh K Jha, Akhil U Nair, Prasant
   Samantray, Sashideep Gutti, "Generation and purification of excited spacetimes using
   Schwarzian derivative", arXiv:2607.26693 (v1), https://arxiv.org/abs/2607.26693. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26693.SpacetimeGeometry
public import PaperLib.Analysis.ODE.SchwarzianRiccati
public import PaperLib.Analysis.SpecialFunctions.ComplexMellinGamma
public import PaperLib.Analysis.ODE.Riccati

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Virasoro Anomaly, Schwarzian Classifications, and Bogoliubov Thermal Spectrum

This module provides one-dimensional smooth interval diffeomorphism builders, the Virasoro
anomalous stress-energy transformation and its cocycle composition identity, Schwarzian
classifications for vacuum-preserving and constant-flux maps (including the Riccati reduction and
the missing factor of `1 / 2` counterexample and repair), and regularized Bogoliubov mode
overlaps yielding the Planck spectrum, Unruh temperature, and phase-conjugation repair.
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology

noncomputable section

namespace Papers.arxiv_2607_26693

/-! ### 1. Reusable 1D Smooth Interval Diffeomorphisms -/

section Diffeomorphisms

open scoped ContDiff Manifold

/-- Open right half-line `(r, ∞)` as an open subset of `ℝ`. -/
def openIntervalIoi (r : ℝ) : Opens ℝ := ⟨Set.Ioi r, isOpen_Ioi⟩

/-- Carrier set simplification for `openIntervalIoi`. -/
@[simp] theorem coe_openIntervalIoi (r : ℝ) : (openIntervalIoi r : Set ℝ) = Set.Ioi r := by rfl

/-- Membership criterion for `openIntervalIoi`. -/
@[simp] theorem mem_openIntervalIoi {r x : ℝ} : x ∈ openIntervalIoi r ↔ r < x := by rfl

/-- Open left half-line `(-∞, r)` as an open subset of `ℝ`. -/
def openIntervalIio (r : ℝ) : Opens ℝ := ⟨Set.Iio r, isOpen_Iio⟩

/-- Carrier set simplification for `openIntervalIio`. -/
@[simp] theorem coe_openIntervalIio (r : ℝ) : (openIntervalIio r : Set ℝ) = Set.Iio r := by rfl

/-- Membership criterion for `openIntervalIio`. -/
@[simp] theorem mem_openIntervalIio {r x : ℝ} : x ∈ openIntervalIio r ↔ x < r := by rfl

/-- Bounded open interval `(l, r)` as an open subset of `ℝ`. -/
def openIntervalIoo (l r : ℝ) : Opens ℝ := ⟨Set.Ioo l r, isOpen_Ioo⟩

/-- Carrier set simplification for `openIntervalIoo`. -/
@[simp] theorem coe_openIntervalIoo (l r : ℝ) :
    (openIntervalIoo l r : Set ℝ) = Set.Ioo l r := by rfl

/-- Membership criterion for `openIntervalIoo`. -/
@[simp] theorem mem_openIntervalIoo {l r x : ℝ} :
    x ∈ openIntervalIoo l r ↔ l < x ∧ x < r := by rfl

/-- Construct a smooth `1D` diffeomorphism `ℝ ≃ₘ J` onto `J : Opens ℝ` from a globally smooth
map `f : ℝ → ℝ` landing in `J` and a smooth inverse `g : ℝ → ℝ` on `J`. -/
def diffeomorphOpensOfContDiff (J : Opens ℝ) (f g : ℝ → ℝ) (hf_mem : ∀ x, f x ∈ J)
    (hleft : ∀ x, g (f x) = x) (hright : ∀ y ∈ J, f (g y) = y) (hf_smooth : ContDiff ℝ ∞ f)
    (hg_smooth : ∀ y ∈ J, ContDiffAt ℝ ∞ g y) : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ J where
  toFun x := ⟨f x, hf_mem x⟩
  invFun y := g (y : ℝ)
  left_inv := hleft
  right_inv y := Subtype.ext (hright (y : ℝ) y.2)
  contMDiff_toFun := by rw [← ContMDiff.subtypeVal_comp_iff]; exact hf_smooth.contMDiff
  contMDiff_invFun y := (contMDiffAt_subtype_iff (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (U := J)
    (f := g)).mpr (hg_smooth (y : ℝ) y.2).contMDiffAt

section
variable (J : Opens ℝ) (f g : ℝ → ℝ) (hf_mem : ∀ x, f x ∈ J) (hleft : ∀ x, g (f x) = x)
  (hright : ∀ y ∈ J, f (g y) = y) (hf_smooth : ContDiff ℝ ∞ f)
  (hg_smooth : ∀ y ∈ J, ContDiffAt ℝ ∞ g y)

/-- Defining ambient-valued formula for `diffeomorphOpensOfContDiff`. -/
theorem diffeomorphOpensOfContDiff_def :
    Subtype.val ∘ diffeomorphOpensOfContDiff J f g hf_mem hleft hright hf_smooth hg_smooth = f := by
  rfl

/-- Pointwise ambient evaluation of `diffeomorphOpensOfContDiff`. -/
@[simp] theorem coe_diffeomorphOpensOfContDiff_apply (x : ℝ) :
    (diffeomorphOpensOfContDiff J f g hf_mem hleft hright hf_smooth hg_smooth x : ℝ) = f x := by
  rfl

/-- Pointwise evaluation of `(diffeomorphOpensOfContDiff ...).symm`. -/
@[simp] theorem diffeomorphOpensOfContDiff_symm_apply (y : J) :
    (diffeomorphOpensOfContDiff J f g hf_mem hleft hright hf_smooth hg_smooth).symm y =
      g (y : ℝ) := by rfl

/-- Ambient real derivative of `diffeomorphOpensOfContDiff`. -/
theorem deriv_coe_diffeomorphOpensOfContDiff (x : ℝ) :
    deriv (fun s ↦ (diffeomorphOpensOfContDiff J f g hf_mem hleft hright
      hf_smooth hg_smooth s : ℝ)) x = deriv f x := by rfl
end

/-- Postcompose `Φ : ℝ ≃ₘ I₁` with a smooth inverse pair `(f, g)` between `I₁` and `I₂`. -/
def diffeomorphOpensComp {I₁ I₂ : Opens ℝ} (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I₁) (f g : ℝ → ℝ)
    (hf_mem : ∀ y ∈ I₁, f y ∈ I₂) (hg_mem : ∀ z ∈ I₂, g z ∈ I₁)
    (hleft : ∀ y ∈ I₁, g (f y) = y) (hright : ∀ z ∈ I₂, f (g z) = z)
    (hf_smooth : ∀ y ∈ I₁, ContDiffAt ℝ ∞ f y) (hg_smooth : ∀ z ∈ I₂, ContDiffAt ℝ ∞ g z) :
    ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I₂ where
  toFun x := ⟨f (Φ x : ℝ), hf_mem (Φ x : ℝ) (Φ x).2⟩
  invFun z := Φ.symm ⟨g (z : ℝ), hg_mem (z : ℝ) z.2⟩
  left_inv x := (congrArg Φ.symm (Subtype.ext (hleft _ (Φ x).2))).trans (Φ.symm_apply_apply x)
  right_inv z := Subtype.ext
    ((congrArg (fun w : I₁ ↦ f (w : ℝ)) (Φ.apply_symm_apply _)).trans (hright _ z.2))
  contMDiff_toFun := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (f ∘ (Subtype.val ∘ Φ))
    intro x
    exact (hf_smooth _ (Φ x).2).contMDiffAt.comp x
      (contMDiff_subtype_val.comp Φ.contMDiff).contMDiffAt
  contMDiff_invFun z := by
    refine Φ.symm.contMDiffAt.comp z ?_
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    exact (contMDiffAt_subtype_iff (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (U := I₂) (f := g)).mpr
      (hg_smooth _ z.2).contMDiffAt

section
variable {I₁ I₂ : Opens ℝ} (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ I₁) (f g : ℝ → ℝ)
  (hf_mem : ∀ y ∈ I₁, f y ∈ I₂) (hg_mem : ∀ z ∈ I₂, g z ∈ I₁)
  (hleft : ∀ y ∈ I₁, g (f y) = y) (hright : ∀ z ∈ I₂, f (g z) = z)
  (hf_smooth : ∀ y ∈ I₁, ContDiffAt ℝ ∞ f y) (hg_smooth : ∀ z ∈ I₂, ContDiffAt ℝ ∞ g z)

/-- Defining ambient-valued formula for `diffeomorphOpensComp`. -/
theorem diffeomorphOpensComp_def :
    Subtype.val ∘ diffeomorphOpensComp Φ f g hf_mem hg_mem hleft hright hf_smooth hg_smooth =
      fun x ↦ f (Φ x : ℝ) := by rfl

/-- Pointwise ambient evaluation of `diffeomorphOpensComp`. -/
@[simp] theorem coe_diffeomorphOpensComp_apply (x : ℝ) :
    (diffeomorphOpensComp Φ f g hf_mem hg_mem hleft hright hf_smooth hg_smooth x : ℝ) =
      f (Φ x : ℝ) := by rfl

/-- Pointwise evaluation of `(diffeomorphOpensComp ...).symm`. -/
@[simp] theorem diffeomorphOpensComp_symm_apply (z : I₂) :
    (diffeomorphOpensComp Φ f g hf_mem hg_mem hleft hright hf_smooth hg_smooth).symm z =
      Φ.symm ⟨g (z : ℝ), hg_mem (z : ℝ) z.2⟩ := by rfl

/-- Chain-rule formula for the ambient derivative of `diffeomorphOpensComp`. -/
theorem deriv_coe_diffeomorphOpensComp (x : ℝ) :
    deriv (fun s ↦ (diffeomorphOpensComp Φ f g hf_mem hg_mem hleft hright
      hf_smooth hg_smooth s : ℝ)) x = deriv f (Φ x : ℝ) * deriv (fun s ↦ (Φ s : ℝ)) x :=
  deriv_comp x ((hf_smooth (Φ x : ℝ) (Φ x).2).differentiableAt (by simp))
    (((contMDiff_subtype_val.comp Φ.contMDiff).contDiff.differentiable (by simp)) x)
end

/-- The identity diffeomorphism `ℝ ≃ₘ (⊤ : Opens ℝ)`. -/
def idUnivDiffeomorph : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ (⊤ : Opens ℝ) :=
  diffeomorphOpensOfContDiff (⊤ : Opens ℝ) id id (fun _ ↦ trivial) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) contDiff_id (fun _ _ ↦ contDiffAt_id)

/-- Defining ambient-valued formula for `idUnivDiffeomorph`. -/
theorem idUnivDiffeomorph_def : Subtype.val ∘ idUnivDiffeomorph = id := by rfl

/-- Pointwise ambient evaluation of `idUnivDiffeomorph`. -/
@[simp] theorem coe_idUnivDiffeomorph_apply (x : ℝ) : (idUnivDiffeomorph x : ℝ) = x := by rfl

/-- Pointwise evaluation of `idUnivDiffeomorph.symm`. -/
@[simp] theorem idUnivDiffeomorph_symm_apply (y : (⊤ : Opens ℝ)) :
    idUnivDiffeomorph.symm y = (y : ℝ) := by rfl

/-- Ambient real derivative of `idUnivDiffeomorph`. -/
theorem deriv_coe_idUnivDiffeomorph (x : ℝ) :
    deriv (fun s ↦ (idUnivDiffeomorph s : ℝ)) x = 1 := deriv_id x

/-- Smooth exponential diffeomorphism `x ↦ c * exp (a * x)` from `ℝ` onto `(0, ∞)`. -/
def expIoiDiffeomorph (a c : ℝ) (ha : a ≠ 0) (hc : 0 < c) :
    ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ openIntervalIoi 0 :=
  diffeomorphOpensOfContDiff (openIntervalIoi 0) (fun x ↦ c * Real.exp (a * x))
    (fun y ↦ a⁻¹ * Real.log (y / c)) (fun x ↦ mul_pos hc (Real.exp_pos (a * x)))
    (fun x ↦ by rw [mul_div_cancel_left₀ _ hc.ne', Real.log_exp, inv_mul_cancel_left₀ ha])
    (fun y (hy : 0 < y) ↦ by
      rw [mul_inv_cancel_left₀ ha, Real.exp_log (div_pos hy hc), mul_div_cancel₀ _ hc.ne'])
    (by fun_prop) (fun y (hy : 0 < y) ↦ by fun_prop (disch := exact (div_pos hy hc).ne'))

/-- Smooth exponential diffeomorphism `x ↦ -c * exp (a * x)` from `ℝ` onto `(-∞, 0)`. -/
def negExpIioDiffeomorph (a c : ℝ) (ha : a ≠ 0) (hc : 0 < c) :
    ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ openIntervalIio 0 :=
  diffeomorphOpensOfContDiff (openIntervalIio 0) (fun x ↦ -c * Real.exp (a * x))
    (fun y ↦ a⁻¹ * Real.log (-y / c))
    (fun x ↦ mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) (Real.exp_pos (a * x)))
    (fun x ↦ by
      rw [neg_mul, neg_neg, mul_div_cancel_left₀ _ hc.ne', Real.log_exp, inv_mul_cancel_left₀ ha])
    (fun y (hy : y < 0) ↦ by
      rw [mul_inv_cancel_left₀ ha, Real.exp_log (div_pos (neg_pos.mpr hy) hc),
        neg_mul, mul_div_cancel₀ _ hc.ne', neg_neg])
    (by fun_prop)
    (fun y (hy : y < 0) ↦ by fun_prop (disch := exact (div_pos (neg_pos.mpr hy) hc).ne'))

section
variable (a c : ℝ) (ha : a ≠ 0) (hc : 0 < c)

/-- Defining ambient-valued formula for `expIoiDiffeomorph`. -/
theorem expIoiDiffeomorph_def :
    Subtype.val ∘ expIoiDiffeomorph a c ha hc = fun x ↦ c * Real.exp (a * x) := by rfl

/-- Pointwise ambient evaluation of `expIoiDiffeomorph`. -/
@[simp] theorem coe_expIoiDiffeomorph_apply (x : ℝ) :
    (expIoiDiffeomorph a c ha hc x : ℝ) = c * Real.exp (a * x) := by rfl

/-- Pointwise evaluation of `expIoiDiffeomorph.symm`. -/
@[simp] theorem expIoiDiffeomorph_symm_apply (y : openIntervalIoi 0) :
    (expIoiDiffeomorph a c ha hc).symm y = a⁻¹ * Real.log ((y : ℝ) / c) := by rfl

/-- Ambient real derivative of `expIoiDiffeomorph`. -/
theorem deriv_coe_expIoiDiffeomorph (x : ℝ) :
    deriv (fun s ↦ (expIoiDiffeomorph a c ha hc s : ℝ)) x = c * a * Real.exp (a * x) :=
  ((((hasDerivAt_id' x).const_mul a).exp).const_mul c).congr_deriv (by ring) |>.deriv

/-- Defining ambient-valued formula for `negExpIioDiffeomorph`. -/
theorem negExpIioDiffeomorph_def :
    Subtype.val ∘ negExpIioDiffeomorph a c ha hc = fun x ↦ -c * Real.exp (a * x) := by rfl

/-- Pointwise ambient evaluation of `negExpIioDiffeomorph`. -/
@[simp] theorem coe_negExpIioDiffeomorph_apply (x : ℝ) :
    (negExpIioDiffeomorph a c ha hc x : ℝ) = -c * Real.exp (a * x) := by rfl

/-- Pointwise evaluation of `negExpIioDiffeomorph.symm`. -/
@[simp] theorem negExpIioDiffeomorph_symm_apply (y : openIntervalIio 0) :
    (negExpIioDiffeomorph a c ha hc).symm y = a⁻¹ * Real.log (-(y : ℝ) / c) := by rfl

/-- Ambient real derivative of `negExpIioDiffeomorph`. -/
theorem deriv_coe_negExpIioDiffeomorph (x : ℝ) :
    deriv (fun s ↦ (negExpIioDiffeomorph a c ha hc s : ℝ)) x = -(c * a * Real.exp (a * x)) :=
  ((((hasDerivAt_id' x).const_mul a).exp).const_mul (-c)).congr_deriv (by ring) |>.deriv
end

end Diffeomorphisms

/-! ### 2. Virasoro Anomaly and Stress-Energy Tensor Transformation -/

/-- Virasoro central charge `c = -ℏ / (2π)` for a two-dimensional massless scalar field. -/
def centralCharge (ℏ : ℝ) : ℝ := -ℏ / (2 * Real.pi)

/-- Defining formula for `centralCharge`. -/
theorem centralCharge_def : centralCharge = fun ℏ : ℝ ↦ -ℏ / (2 * Real.pi) := by rfl

/-- Pointwise evaluation of `centralCharge`. -/
@[simp] theorem centralCharge_apply (ℏ : ℝ) : centralCharge ℏ = -ℏ / (2 * Real.pi) := by rfl

/-- Anomalous conformal transformation law of a chiral stress-energy component `T_{UU}` under
`U`: `T'_{uu}(u) = (U'(u))² T_{UU}(U(u)) + (c / 12) S(U, u)`. -/
def stressTensorTransform (T_UU U : ℝ → ℝ) (c u : ℝ) : ℝ :=
  deriv U u ^ 2 * T_UU (U u) + (c / 12) * Dynamics.schwarzian U u

/-- Defining formula for `stressTensorTransform`. -/
theorem stressTensorTransform_def :
    stressTensorTransform = fun (T_UU U : ℝ → ℝ) (c u : ℝ) ↦
      deriv U u ^ 2 * T_UU (U u) + (c / 12) * Dynamics.schwarzian U u := by rfl

/-- Pointwise evaluation of `stressTensorTransform`. -/
@[simp] theorem stressTensorTransform_apply (T_UU U : ℝ → ℝ) (c u : ℝ) :
    stressTensorTransform T_UU U c u =
      deriv U u ^ 2 * T_UU (U u) + (c / 12) * Dynamics.schwarzian U u := by rfl

/-- At `c = -ℏ / (2π)`, `stressTensorTransform` equals
`(U'(u))² T_{UU}(U(u)) - (ℏ / (24π)) S(U, u)`. -/
theorem stressTensorTransform_centralCharge (T_UU U : ℝ → ℝ) (ℏ u : ℝ) :
    stressTensorTransform T_UU U (centralCharge ℏ) u =
      deriv U u ^ 2 * T_UU (U u) - (ℏ / (24 * Real.pi)) * Dynamics.schwarzian U u := by
  rw [stressTensorTransform_apply, centralCharge_apply]; ring

/-- In a reference vacuum `T_{UU} ≡ 0`, the transformed stress tensor equals
`-(ℏ / (24π)) S(U, u)`. -/
theorem stressTensorTransform_vacuum (U : ℝ → ℝ) (ℏ u : ℝ) :
    stressTensorTransform (fun _ ↦ 0) U (centralCharge ℏ) u =
      -(ℏ / (24 * Real.pi)) * Dynamics.schwarzian U u := by
  rw [stressTensorTransform_centralCharge]; ring

/-- Whenever `S(U, u) = -a² / 2`, the vacuum-transformed stress tensor yields `ℏ a² / (48π)`. -/
theorem unruhFlux_eq (U : ℝ → ℝ) {ℏ a u : ℝ} (hS : Dynamics.schwarzian U u = -(a ^ 2) / 2) :
    stressTensorTransform (fun _ ↦ 0) U (centralCharge ℏ) u = ℏ * a ^ 2 / (48 * Real.pi) := by
  rw [stressTensorTransform_vacuum, hS]; ring

/-- Cocycle composition law for `stressTensorTransform` along `U ∘ u₁` at `u₂`. -/
theorem stressTensorTransform_comp_chain (T_UU U u₁ : ℝ → ℝ) {c u₂ : ℝ}
    (hu₁ : ContDiffAt ℝ 3 u₁ u₂) (hU : ContDiffAt ℝ 3 U (u₁ u₂)) (hU' : deriv U (u₁ u₂) ≠ 0) :
    stressTensorTransform T_UU (U ∘ u₁) c u₂ =
      stressTensorTransform (stressTensorTransform T_UU U c) u₁ c u₂ := by
  have hd : deriv (U ∘ u₁) u₂ = deriv U (u₁ u₂) * deriv u₁ u₂ :=
    deriv_comp u₂ (hU.differentiableAt (by simp)) (hu₁.differentiableAt (by simp))
  simp only [stressTensorTransform_apply, hd, Dynamics.schwarzian_comp hu₁ hU hU',
    Function.comp_apply]
  ring

/-! ### 3. Vacuum-Preserving and Constant-Flux Schwarzian Classifications -/

/-- On open connected `I`, for `ℏ ≠ 0` and `C³` noncritical `U`, vacuum preservation on `I` holds
iff `U` agrees on `I` with a nondegenerate Möbius transformation. -/
theorem vacuumPreserving_iff_moebius {I : Set ℝ} (hI : IsOpen I) (hIc : IsConnected I)
    {ℏ : ℝ} (hℏ : ℏ ≠ 0) {U : ℝ → ℝ} (hU : ∀ u ∈ I, ContDiffAt ℝ 3 U u)
    (hderiv : ∀ u ∈ I, deriv U u ≠ 0) :
    (∀ u ∈ I, stressTensorTransform (fun _ ↦ 0) U (centralCharge ℏ) u = 0) ↔
      ∃ a b c d : ℝ, a * d - b * c ≠ 0 ∧
        ∀ u ∈ I, c * u + d ≠ 0 ∧ U u = (a * u + b) / (c * u + d) := by
  have hcoeff : -(ℏ / (24 * Real.pi)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero hℏ (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  exact (forall₂_congr fun u _ ↦ by
    rw [stressTensorTransform_vacuum, mul_eq_zero, or_iff_right hcoeff]).trans
    (Dynamics.schwarzian_eq_zero_iff_eqOn_moebius hI hIc hU hderiv)

/-- On open connected `I`, for `a, ℏ ≠ 0` and `C³` noncritical `Y`, the vacuum stress tensor
equals `ℏ a² / (48π)` on `I` iff `Y` is a nondegenerate Möbius transform of `exp (a X)`. -/
theorem constantFlux_eq_iff_moebius_exp {I : Set ℝ} (hI : IsOpen I) (hIc : IsConnected I)
    {a ℏ : ℝ} (ha : a ≠ 0) (hℏ : ℏ ≠ 0) {Y : ℝ → ℝ} (hY : ∀ X ∈ I, ContDiffAt ℝ 3 Y X)
    (hderiv : ∀ X ∈ I, deriv Y X ≠ 0) :
    (∀ X ∈ I, stressTensorTransform (fun _ ↦ 0) Y (centralCharge ℏ) X =
        ℏ * a ^ 2 / (48 * Real.pi)) ↔
      ∃ A B C D : ℝ, A * D - B * C ≠ 0 ∧ ∀ X ∈ I, C * Real.exp (a * X) + D ≠ 0 ∧
        Y X = (A * Real.exp (a * X) + B) / (C * Real.exp (a * X) + D) := by
  have hiff : (∀ X ∈ I, stressTensorTransform (fun _ ↦ 0) Y (centralCharge ℏ) X =
        ℏ * a ^ 2 / (48 * Real.pi)) ↔ ∀ X ∈ I, Dynamics.schwarzian Y X = -(a ^ 2) / 2 := by
    refine forall₂_congr fun X _ ↦ ⟨fun h ↦ ?_,
      fun h ↦ by rw [stressTensorTransform_vacuum, h]; ring⟩
    rw [stressTensorTransform_vacuum] at h
    have hmul := congrArg (fun t ↦ -(24 * Real.pi / ℏ) * t) h
    have hL : -(24 * Real.pi / ℏ) * (-(ℏ / (24 * Real.pi)) * Dynamics.schwarzian Y X) =
        Dynamics.schwarzian Y X := by field_simp [hℏ, Real.pi_ne_zero]
    have hR : -(24 * Real.pi / ℏ) * (ℏ * a ^ 2 / (48 * Real.pi)) = -(a ^ 2) / 2 := by
      field_simp [hℏ, Real.pi_ne_zero]; ring
    exact hL.symm.trans (hmul.trans hR)
  exact hiff.trans (Dynamics.schwarzian_eq_neg_half_sq_iff hI hIc ha hY hderiv)

/-- Pointwise logarithmic-derivative identity `(log |Y'|)'(x) = Y''(x) / Y'(x)`. -/
theorem deriv_log_abs_deriv_eq {Y : ℝ → ℝ} {x : ℝ} (hY : ContDiffAt ℝ 2 Y x)
    (hderiv : deriv Y x ≠ 0) :
    deriv (fun y ↦ Real.log |deriv Y y|) x = iteratedDeriv 2 Y x / deriv Y x := by
  have hdf : ContDiffAt ℝ 1 (deriv Y) x := hY.derivWithin (by norm_num)
  have hlog : HasDerivAt (fun y ↦ Real.log (deriv Y y)) (deriv (deriv Y) x / deriv Y x) x :=
    (((hdf.differentiableAt (by norm_num)).hasDerivAt).log hderiv).congr_deriv (by ring)
  rw [show (fun y ↦ Real.log |deriv Y y|) = fun y ↦ Real.log (deriv Y y) from
      funext fun _ ↦ Real.log_abs _, hlog.deriv]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]

private lemma deriv_log_abs_deriv_eventuallyEq {Y : ℝ → ℝ} {x : ℝ}
    (hY : ContDiffAt ℝ 3 Y x) (hderiv : deriv Y x ≠ 0) :
    (fun y ↦ deriv (fun z ↦ Real.log |deriv Y z|) y) =ᶠ[𝓝 x]
      fun y ↦ iteratedDeriv 2 Y y / deriv Y y := by
  have hdf : ContDiffAt ℝ 2 (deriv Y) x := hY.derivWithin (by norm_num)
  exact (((hY.of_le (by norm_num)).eventually (by norm_num)).and
    (hdf.continuousAt.eventually_ne hderiv)).mono fun _ ⟨hy, hy'⟩ ↦
      deriv_log_abs_deriv_eq hy hy'

/-- Riccati reduction for `v(x) = (log |Y'|)'(x)` on `I`: `v' = S(Y) + v² / 2` on `I`. -/
theorem isRiccatiSolOn_log_abs_deriv {Y : ℝ → ℝ} {I : Set ℝ}
    (hY : ∀ x ∈ I, ContDiffAt ℝ 3 Y x) (hderiv : ∀ x ∈ I, deriv Y x ≠ 0) :
    ODE.IsRiccatiSolOn (fun x ↦ Dynamics.schwarzian Y x) 0 (fun _ ↦ 1 / 2)
      (fun x ↦ deriv (fun y ↦ Real.log |deriv Y y|) x) I := by
  rw [ODE.isRiccatiSolOn_iff]; intro x hx
  have hev := deriv_log_abs_deriv_eventuallyEq (hY x hx) (hderiv x hx)
  have hval : deriv (fun y ↦ Real.log |deriv Y y|) x = iteratedDeriv 2 Y x / deriv Y x :=
    hev.self_of_nhds
  refine ((Dynamics.schwarzian_riccati_reduction (hY x hx) (hderiv x hx)).congr_of_eventuallyEq
    hev).hasDerivWithinAt.congr_deriv ?_
  rw [hval]; simp

/-- On open `I`, `C³` noncritical `Y` satisfies `S(Y) = -a² / 2` on `I` iff `v = (log |Y'|)'`
solves `v' - v² / 2 = -a² / 2` on `I`. -/
theorem riccati_reduction_apn1 {Y : ℝ → ℝ} {I : Set ℝ} {a : ℝ} (hI : IsOpen I)
    (hY : ∀ x ∈ I, ContDiffAt ℝ 3 Y x) (hderiv : ∀ x ∈ I, deriv Y x ≠ 0) :
    (∀ x ∈ I, Dynamics.schwarzian Y x = -(a ^ 2) / 2) ↔
      ODE.IsRiccatiSolOn (fun _ ↦ -(a ^ 2) / 2) 0 (fun _ ↦ 1 / 2)
        (fun x ↦ deriv (fun y ↦ Real.log |deriv Y y|) x) I := by
  let v : ℝ → ℝ := fun x ↦ deriv (fun y ↦ Real.log |deriv Y y|) x
  refine ⟨fun hS ↦ (isRiccatiSolOn_log_abs_deriv hY hderiv).congr hS
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl), fun hv x hx ↦ ?_⟩
  have hev := deriv_log_abs_deriv_eventuallyEq (hY x hx) (hderiv x hx)
  have hval : v x = iteratedDeriv 2 Y x / deriv Y x := hev.self_of_nhds
  have h1 := (Dynamics.schwarzian_riccati_reduction (hY x hx) (hderiv x hx)).congr_of_eventuallyEq
    hev
  rw [← hval] at h1
  linarith [h1.unique ((((ODE.isRiccatiSolOn_iff.mp hv) x hx).hasDerivAt
    (hI.mem_nhds hx)).congr_deriv (by simp only [Pi.zero_apply, zero_mul, add_zero]; rfl))]

private lemma deriv_moebius_exp_mul_ne_zero {a A B C D X : ℝ} (ha : a ≠ 0)
    (hdet : A * D - B * C ≠ 0) (hden : C * Real.exp (a * X) + D ≠ 0) :
    deriv (fun y ↦ (A * Real.exp (a * y) + B) / (C * Real.exp (a * y) + D)) X ≠ 0 := by
  change deriv ((fun w ↦ (A * w + B) / (C * w + D)) ∘ fun y ↦ Real.exp (a * y)) X ≠ 0
  have hd_exp : deriv (fun y ↦ Real.exp (a * y)) X = a * Real.exp (a * X) :=
    ((((hasDerivAt_id' X).const_mul a).exp).congr_deriv (by ring)).deriv
  rw [deriv_comp X ((Dynamics.contDiffAt_three_moebius hden).differentiableAt (by norm_num))
      (by fun_prop), hd_exp]
  exact mul_ne_zero (Dynamics.deriv_moebius_ne_zero hdet hden) (mul_ne_zero ha (Real.exp_ne_zero _))

/-- Counterexample refuting `S(Y, X) = -a²` and `v' - v² / 2 = -a²` for every nondegenerate
Möbius-exponential map and `Y(X) = exp (a X)` when `a ≠ 0`. -/
theorem not_schwarzian_moebius_exp_eq_neg_sq {a A B C D X : ℝ} (ha : a ≠ 0)
    (hdet : A * D - B * C ≠ 0) (hden : C * Real.exp (a * X) + D ≠ 0) :
    let Y : ℝ → ℝ := fun y ↦ (A * Real.exp (a * y) + B) / (C * Real.exp (a * y) + D)
    let v : ℝ → ℝ := fun y ↦ deriv (fun z ↦ Real.log |deriv Y z|) y
    Dynamics.schwarzian Y X ≠ -(a ^ 2) ∧
      ¬ HasDerivAt v (-(a ^ 2) + (1 / 2 : ℝ) * v X ^ 2) X ∧
      (∀ {I : Set ℝ}, IsOpen I → X ∈ I →
        ¬ ODE.IsRiccatiSolOn (fun _ ↦ -(a ^ 2)) 0 (fun _ ↦ 1 / 2) v I) ∧
      Dynamics.schwarzian (fun y ↦ Real.exp (a * y)) 0 ≠ -(a ^ 2) := by
  intro Y v
  have hS : Dynamics.schwarzian Y X = -(a ^ 2) / 2 :=
    Dynamics.schwarzian_moebius_exp_mul ha hdet hden
  have hY_c3 : ContDiffAt ℝ 3 Y X := by fun_prop (disch := exact hden)
  have hY_d : deriv Y X ≠ 0 := deriv_moebius_exp_mul_ne_zero ha hdet hden
  have hev := deriv_log_abs_deriv_eventuallyEq hY_c3 hY_d
  have hval : v X = iteratedDeriv 2 Y X / deriv Y X := hev.self_of_nhds
  have hv_true := (Dynamics.schwarzian_riccati_reduction hY_c3 hY_d).congr_of_eventuallyEq hev
  rw [← hval, hS] at hv_true
  have hv_not : ¬ HasDerivAt v (-(a ^ 2) + (1 / 2 : ℝ) * v X ^ 2) X := fun hfalse ↦
    ha (sq_eq_zero_iff.mp (by linarith [hv_true.unique hfalse]))
  exact ⟨fun heq ↦ ha (sq_eq_zero_iff.mp (by linarith)), hv_not, fun hI hxI hric ↦
    hv_not ((((ODE.isRiccatiSolOn_iff.mp hric) X hxI).hasDerivAt (hI.mem_nhds hxI)).congr_deriv
      (by simp)), Dynamics.schwarzian_exp_mul_ne_neg_sq ha 0⟩

/-- Sharp repair for the Möbius-exponential family: `S(Y, X) = -a² / 2` and `v = (log |Y'|)'`
solves `v' - v² / 2 = -a² / 2` on `I`. -/
theorem schwarzian_moebius_exp_repair {a A B C D : ℝ} (ha : a ≠ 0) (hdet : A * D - B * C ≠ 0)
    {I : Set ℝ} (hden : ∀ X ∈ I, C * Real.exp (a * X) + D ≠ 0) :
    let Y : ℝ → ℝ := fun y ↦ (A * Real.exp (a * y) + B) / (C * Real.exp (a * y) + D)
    let v : ℝ → ℝ := fun y ↦ deriv (fun z ↦ Real.log |deriv Y z|) y
    (∀ X ∈ I, Dynamics.schwarzian Y X = -(a ^ 2) / 2) ∧
      ODE.IsRiccatiSolOn (fun _ ↦ -(a ^ 2) / 2) 0 (fun _ ↦ 1 / 2) v I := by
  intro Y v
  have hS : ∀ X ∈ I, Dynamics.schwarzian Y X = -(a ^ 2) / 2 := fun X hx ↦
    Dynamics.schwarzian_moebius_exp_mul ha hdet (hden X hx)
  exact ⟨hS, (isRiccatiSolOn_log_abs_deriv (fun X hx ↦ by fun_prop (disch := exact hden X hx))
    (fun X hx ↦ deriv_moebius_exp_mul_ne_zero ha hdet (hden X hx))).congr hS
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)⟩

/-! ### 4. Bogoliubov Mode Integrals, Planck Spectrum, and Conjugate Witnesses -/

section Bogoliubov

open Complex (I Gamma)

/-- Gaussian-regularized identity-sector Bogoliubov `α` kernel. -/
def bogoliubovIdAlphaReg (ν ω ε : ℝ) : ℂ := (2 * Real.pi : ℂ)⁻¹ *
  ∫ x : ℝ, Complex.exp (I * (((ν - ω) * x : ℝ) : ℂ)) * Complex.exp (-((ε : ℂ) * (x ^ 2 : ℝ)))

/-- Defining formula for `bogoliubovIdAlphaReg`. -/
theorem bogoliubovIdAlphaReg_def : bogoliubovIdAlphaReg = fun ν ω ε : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
    ∫ x : ℝ, Complex.exp (I * (((ν - ω) * x : ℝ) : ℂ)) *
      Complex.exp (-((ε : ℂ) * (x ^ 2 : ℝ))) := by rfl

/-- Pointwise evaluation of `bogoliubovIdAlphaReg`. -/
@[simp] theorem bogoliubovIdAlphaReg_apply (ν ω ε : ℝ) : bogoliubovIdAlphaReg ν ω ε =
    (2 * Real.pi : ℂ)⁻¹ * ∫ x : ℝ, Complex.exp (I * (((ν - ω) * x : ℝ) : ℂ)) *
      Complex.exp (-((ε : ℂ) * (x ^ 2 : ℝ))) := by rfl

/-- Identity-sector Dirac delta limit for `bogoliubovIdAlphaReg`. -/
theorem bogoliubovIdAlpha_tendsto {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (ν : ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ ω : ℝ, bogoliubovIdAlphaReg ν ω ε * f ω)
      (𝓝[>] (0 : ℝ)) (𝓝 (f ν)) := Complex.tendsto_fourier_gaussian_testFun hf_cont hf_supp ν

/-- Gaussian-regularized identity-sector Bogoliubov `β` integral. -/
def bogoliubovIdBetaReg (ν ω ε : ℝ) : ℂ := (2 * Real.pi : ℂ)⁻¹ *
  ∫ x : ℝ, Complex.exp (I * (((ν + ω) * x : ℝ) : ℂ)) * Complex.exp (-((ε : ℂ) * (x ^ 2 : ℝ)))

/-- Defining formula for `bogoliubovIdBetaReg`. -/
theorem bogoliubovIdBetaReg_def : bogoliubovIdBetaReg = fun ν ω ε : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
    ∫ x : ℝ, Complex.exp (I * (((ν + ω) * x : ℝ) : ℂ)) *
      Complex.exp (-((ε : ℂ) * (x ^ 2 : ℝ))) := by rfl

/-- Pointwise evaluation of `bogoliubovIdBetaReg`. -/
@[simp] theorem bogoliubovIdBetaReg_apply (ν ω ε : ℝ) : bogoliubovIdBetaReg ν ω ε =
    (2 * Real.pi : ℂ)⁻¹ * ∫ x : ℝ, Complex.exp (I * (((ν + ω) * x : ℝ) : ℂ)) *
      Complex.exp (-((ε : ℂ) * (x ^ 2 : ℝ))) := by rfl

/-- Identity-sector `β` vanishing for `ν > 0` and `ω > 0`. -/
theorem bogoliubovIdBeta_tendsto_zero {ν ω : ℝ} (hν : 0 < ν) (hω : 0 < ω) :
    Tendsto (fun ε : ℝ ↦ bogoliubovIdBetaReg ν ω ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  Complex.tendsto_fourier_gaussian_ne_zero (by linarith)

/-- Regularized Bogoliubov overlap integral `α*` for `Y(x) = -a⁻¹ exp (-a x)`. -/
def bogoliubovAlphaNegReg (a ω ω₀ δ ε : ℝ) : ℂ := (2 * Real.pi : ℂ)⁻¹ *
  (Real.sqrt (ω / ω₀) : ℂ) * ∫ x : ℝ, Complex.exp (I * ((ω * x : ℝ) : ℂ) -
    ((ε : ℂ) - I) * ((ω₀ / a * Real.exp (-a * x) : ℝ) : ℂ)) *
    ((ω₀ / a * Real.exp (-a * x) : ℝ) : ℂ) ^ (δ : ℂ)

/-- Defining formula for `bogoliubovAlphaNegReg`. -/
theorem bogoliubovAlphaNegReg_def : bogoliubovAlphaNegReg = fun a ω ω₀ δ ε : ℝ ↦
    (2 * Real.pi : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ) * ∫ x : ℝ, Complex.exp
      (I * ((ω * x : ℝ) : ℂ) - ((ε : ℂ) - I) * ((ω₀ / a * Real.exp (-a * x) : ℝ) : ℂ)) *
      ((ω₀ / a * Real.exp (-a * x) : ℝ) : ℂ) ^ (δ : ℂ) := by rfl

/-- Pointwise evaluation of `bogoliubovAlphaNegReg`. -/
@[simp] theorem bogoliubovAlphaNegReg_apply (a ω ω₀ δ ε : ℝ) : bogoliubovAlphaNegReg a ω ω₀ δ ε =
    (2 * Real.pi : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ) * ∫ x : ℝ, Complex.exp
      (I * ((ω * x : ℝ) : ℂ) - ((ε : ℂ) - I) * ((ω₀ / a * Real.exp (-a * x) : ℝ) : ℂ)) *
      ((ω₀ / a * Real.exp (-a * x) : ℝ) : ℂ) ^ (δ : ℂ) := by rfl

/-- Regularized Bogoliubov overlap integral `β*` for `Y(x) = -a⁻¹ exp (-a x)`. -/
def bogoliubovBetaNegReg (a ω ω₀ δ ε : ℝ) : ℂ := -((2 * Real.pi : ℂ)⁻¹ *
  (Real.sqrt (ω / ω₀) : ℂ)) * ∫ x : ℝ, Complex.exp (I * ((ω * x : ℝ) : ℂ) -
    ((ε : ℂ) + I) * ((ω₀ / a * Real.exp (-a * x) : ℝ) : ℂ)) *
    ((ω₀ / a * Real.exp (-a * x) : ℝ) : ℂ) ^ (δ : ℂ)

/-- Defining formula for `bogoliubovBetaNegReg`. -/
theorem bogoliubovBetaNegReg_def : bogoliubovBetaNegReg = fun a ω ω₀ δ ε : ℝ ↦
    -((2 * Real.pi : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ)) * ∫ x : ℝ, Complex.exp
      (I * ((ω * x : ℝ) : ℂ) - ((ε : ℂ) + I) * ((ω₀ / a * Real.exp (-a * x) : ℝ) : ℂ)) *
      ((ω₀ / a * Real.exp (-a * x) : ℝ) : ℂ) ^ (δ : ℂ) := by rfl

/-- Pointwise evaluation of `bogoliubovBetaNegReg`. -/
@[simp] theorem bogoliubovBetaNegReg_apply (a ω ω₀ δ ε : ℝ) : bogoliubovBetaNegReg a ω ω₀ δ ε =
    -((2 * Real.pi : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ)) * ∫ x : ℝ, Complex.exp
      (I * ((ω * x : ℝ) : ℂ) - ((ε : ℂ) + I) * ((ω₀ / a * Real.exp (-a * x) : ℝ) : ℂ)) *
      ((ω₀ / a * Real.exp (-a * x) : ℝ) : ℂ) ^ (δ : ℂ) := by rfl

/-- Regularized Bogoliubov overlap integral `α*` for `Y(x) = a⁻¹ exp (a x)`. -/
def bogoliubovAlphaPosReg (a ω ω₀ δ ε : ℝ) : ℂ := (2 * Real.pi : ℂ)⁻¹ *
  (Real.sqrt (ω / ω₀) : ℂ) * ∫ x : ℝ, Complex.exp (I * ((ω * x : ℝ) : ℂ) -
    ((ε : ℂ) + I) * ((ω₀ / a * Real.exp (a * x) : ℝ) : ℂ)) *
    ((ω₀ / a * Real.exp (a * x) : ℝ) : ℂ) ^ (δ : ℂ)

/-- Defining formula for `bogoliubovAlphaPosReg`. -/
theorem bogoliubovAlphaPosReg_def : bogoliubovAlphaPosReg = fun a ω ω₀ δ ε : ℝ ↦
    (2 * Real.pi : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ) * ∫ x : ℝ, Complex.exp
      (I * ((ω * x : ℝ) : ℂ) - ((ε : ℂ) + I) * ((ω₀ / a * Real.exp (a * x) : ℝ) : ℂ)) *
      ((ω₀ / a * Real.exp (a * x) : ℝ) : ℂ) ^ (δ : ℂ) := by rfl

/-- Pointwise evaluation of `bogoliubovAlphaPosReg`. -/
@[simp] theorem bogoliubovAlphaPosReg_apply (a ω ω₀ δ ε : ℝ) : bogoliubovAlphaPosReg a ω ω₀ δ ε =
    (2 * Real.pi : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ) * ∫ x : ℝ, Complex.exp
      (I * ((ω * x : ℝ) : ℂ) - ((ε : ℂ) + I) * ((ω₀ / a * Real.exp (a * x) : ℝ) : ℂ)) *
      ((ω₀ / a * Real.exp (a * x) : ℝ) : ℂ) ^ (δ : ℂ) := by rfl

/-- Regularized Bogoliubov overlap integral `β*` for `Y(x) = a⁻¹ exp (a x)`. -/
def bogoliubovBetaPosReg (a ω ω₀ δ ε : ℝ) : ℂ := -((2 * Real.pi : ℂ)⁻¹ *
  (Real.sqrt (ω / ω₀) : ℂ)) * ∫ x : ℝ, Complex.exp (I * ((ω * x : ℝ) : ℂ) -
    ((ε : ℂ) - I) * ((ω₀ / a * Real.exp (a * x) : ℝ) : ℂ)) *
    ((ω₀ / a * Real.exp (a * x) : ℝ) : ℂ) ^ (δ : ℂ)

/-- Defining formula for `bogoliubovBetaPosReg`. -/
theorem bogoliubovBetaPosReg_def : bogoliubovBetaPosReg = fun a ω ω₀ δ ε : ℝ ↦
    -((2 * Real.pi : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ)) * ∫ x : ℝ, Complex.exp
      (I * ((ω * x : ℝ) : ℂ) - ((ε : ℂ) - I) * ((ω₀ / a * Real.exp (a * x) : ℝ) : ℂ)) *
      ((ω₀ / a * Real.exp (a * x) : ℝ) : ℂ) ^ (δ : ℂ) := by rfl

/-- Pointwise evaluation of `bogoliubovBetaPosReg`. -/
@[simp] theorem bogoliubovBetaPosReg_apply (a ω ω₀ δ ε : ℝ) : bogoliubovBetaPosReg a ω ω₀ δ ε =
    -((2 * Real.pi : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ)) * ∫ x : ℝ, Complex.exp
      (I * ((ω * x : ℝ) : ℂ) - ((ε : ℂ) - I) * ((ω₀ / a * Real.exp (a * x) : ℝ) : ℂ)) *
      ((ω₀ / a * Real.exp (a * x) : ℝ) : ℂ) ^ (δ : ℂ) := by rfl

/-- Closed-form Bogoliubov amplitude `α*` for `Y(x) = -a⁻¹ exp (-a x)`. -/
def bogoliubovAlphaNegConj (a ω ω₀ : ℝ) : ℂ :=
  ((2 * Real.pi * a : ℝ) : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ) *
    ((ω₀ / a : ℝ) : ℂ) ^ (I * ((ω / a : ℝ) : ℂ)) *
    Complex.exp ((Real.pi * ω / (2 * a) : ℝ) : ℂ) * Gamma (-(I * ((ω / a : ℝ) : ℂ)))

/-- Defining formula for `bogoliubovAlphaNegConj`. -/
theorem bogoliubovAlphaNegConj_def : bogoliubovAlphaNegConj = fun a ω ω₀ : ℝ ↦
    ((2 * Real.pi * a : ℝ) : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ) *
      ((ω₀ / a : ℝ) : ℂ) ^ (I * ((ω / a : ℝ) : ℂ)) *
      Complex.exp ((Real.pi * ω / (2 * a) : ℝ) : ℂ) * Gamma (-(I * ((ω / a : ℝ) : ℂ))) := by rfl

/-- Pointwise evaluation of `bogoliubovAlphaNegConj`. -/
@[simp] theorem bogoliubovAlphaNegConj_apply (a ω ω₀ : ℝ) : bogoliubovAlphaNegConj a ω ω₀ =
    ((2 * Real.pi * a : ℝ) : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ) *
      ((ω₀ / a : ℝ) : ℂ) ^ (I * ((ω / a : ℝ) : ℂ)) *
      Complex.exp ((Real.pi * ω / (2 * a) : ℝ) : ℂ) * Gamma (-(I * ((ω / a : ℝ) : ℂ))) := by rfl

/-- Closed-form Bogoliubov amplitude `β*` for `Y(x) = -a⁻¹ exp (-a x)`. -/
def bogoliubovBetaNegConj (a ω ω₀ : ℝ) : ℂ :=
  -((2 * Real.pi * a : ℝ) : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ) *
    ((ω₀ / a : ℝ) : ℂ) ^ (I * ((ω / a : ℝ) : ℂ)) *
    Complex.exp ((-(Real.pi * ω / (2 * a)) : ℝ) : ℂ) * Gamma (-(I * ((ω / a : ℝ) : ℂ)))

/-- Defining formula for `bogoliubovBetaNegConj`. -/
theorem bogoliubovBetaNegConj_def : bogoliubovBetaNegConj = fun a ω ω₀ : ℝ ↦
    -((2 * Real.pi * a : ℝ) : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ) *
      ((ω₀ / a : ℝ) : ℂ) ^ (I * ((ω / a : ℝ) : ℂ)) *
      Complex.exp ((-(Real.pi * ω / (2 * a)) : ℝ) : ℂ) *
      Gamma (-(I * ((ω / a : ℝ) : ℂ))) := by rfl

/-- Pointwise evaluation of `bogoliubovBetaNegConj`. -/
@[simp] theorem bogoliubovBetaNegConj_apply (a ω ω₀ : ℝ) : bogoliubovBetaNegConj a ω ω₀ =
    -((2 * Real.pi * a : ℝ) : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ) *
      ((ω₀ / a : ℝ) : ℂ) ^ (I * ((ω / a : ℝ) : ℂ)) *
      Complex.exp ((-(Real.pi * ω / (2 * a)) : ℝ) : ℂ) *
      Gamma (-(I * ((ω / a : ℝ) : ℂ))) := by rfl

/-- Closed-form Bogoliubov amplitude `α*` for `Y(x) = a⁻¹ exp (a x)`. -/
def bogoliubovAlphaPosConj (a ω ω₀ : ℝ) : ℂ :=
  ((2 * Real.pi * a : ℝ) : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ) *
    ((ω₀ / a : ℝ) : ℂ) ^ (-(I * ((ω / a : ℝ) : ℂ))) *
    Complex.exp ((Real.pi * ω / (2 * a) : ℝ) : ℂ) * Gamma (I * ((ω / a : ℝ) : ℂ))

/-- Defining formula for `bogoliubovAlphaPosConj`. -/
theorem bogoliubovAlphaPosConj_def : bogoliubovAlphaPosConj = fun a ω ω₀ : ℝ ↦
    ((2 * Real.pi * a : ℝ) : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ) *
      ((ω₀ / a : ℝ) : ℂ) ^ (-(I * ((ω / a : ℝ) : ℂ))) *
      Complex.exp ((Real.pi * ω / (2 * a) : ℝ) : ℂ) * Gamma (I * ((ω / a : ℝ) : ℂ)) := by rfl

/-- Pointwise evaluation of `bogoliubovAlphaPosConj`. -/
@[simp] theorem bogoliubovAlphaPosConj_apply (a ω ω₀ : ℝ) : bogoliubovAlphaPosConj a ω ω₀ =
    ((2 * Real.pi * a : ℝ) : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ) *
      ((ω₀ / a : ℝ) : ℂ) ^ (-(I * ((ω / a : ℝ) : ℂ))) *
      Complex.exp ((Real.pi * ω / (2 * a) : ℝ) : ℂ) * Gamma (I * ((ω / a : ℝ) : ℂ)) := by rfl

/-- Closed-form Bogoliubov amplitude `β*` for `Y(x) = a⁻¹ exp (a x)`. -/
def bogoliubovBetaPosConj (a ω ω₀ : ℝ) : ℂ :=
  -((2 * Real.pi * a : ℝ) : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ) *
    ((ω₀ / a : ℝ) : ℂ) ^ (-(I * ((ω / a : ℝ) : ℂ))) *
    Complex.exp ((-(Real.pi * ω / (2 * a)) : ℝ) : ℂ) * Gamma (I * ((ω / a : ℝ) : ℂ))

/-- Defining formula for `bogoliubovBetaPosConj`. -/
theorem bogoliubovBetaPosConj_def : bogoliubovBetaPosConj = fun a ω ω₀ : ℝ ↦
    -((2 * Real.pi * a : ℝ) : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ) *
      ((ω₀ / a : ℝ) : ℂ) ^ (-(I * ((ω / a : ℝ) : ℂ))) *
      Complex.exp ((-(Real.pi * ω / (2 * a)) : ℝ) : ℂ) * Gamma (I * ((ω / a : ℝ) : ℂ)) := by rfl

/-- Pointwise evaluation of `bogoliubovBetaPosConj`. -/
@[simp] theorem bogoliubovBetaPosConj_apply (a ω ω₀ : ℝ) : bogoliubovBetaPosConj a ω ω₀ =
    -((2 * Real.pi * a : ℝ) : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ) *
      ((ω₀ / a : ℝ) : ℂ) ^ (-(I * ((ω / a : ℝ) : ℂ))) *
      Complex.exp ((-(Real.pi * ω / (2 * a)) : ℝ) : ℂ) * Gamma (I * ((ω / a : ℝ) : ℂ)) := by rfl

private lemma bogoliubov_prefactor_pos (a ω ω₀ : ℝ) (x y z : ℂ) :
    (2 * Real.pi : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ) * ((a : ℂ)⁻¹ * x * y * z) =
      ((2 * Real.pi * a : ℝ) : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ) * x * y * z := by
  push_cast; rw [mul_inv]; ring

private lemma bogoliubov_prefactor_neg (a ω ω₀ : ℝ) (x y z : ℂ) :
    -((2 * Real.pi : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ)) * ((a : ℂ)⁻¹ * x * y * z) =
      -((2 * Real.pi * a : ℝ) : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ) * x * y * z := by
  push_cast; rw [mul_inv]; ring

/-- Joint `(δ, ε) → (0⁺, 0⁺)` limit evaluating `bogoliubovAlphaNegReg`. -/
theorem tendsto_bogoliubovAlphaNegReg {a ω ω₀ : ℝ} (ha : 0 < a) (hω : ω ≠ 0) (hω₀ : 0 < ω₀) :
    Tendsto (fun p : ℝ × ℝ ↦ bogoliubovAlphaNegReg a ω ω₀ p.1 p.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovAlphaNegConj a ω ω₀)) := by
  have ht := (Complex.tendsto_integral_exp_fourier_mellin_neg_exp_sub_I
    ha (div_pos hω₀ ha) hω).const_mul ((2 * Real.pi : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ))
  rw [bogoliubov_prefactor_pos, ← bogoliubovAlphaNegConj_apply] at ht
  exact ht.congr fun p ↦ (bogoliubovAlphaNegReg_apply a ω ω₀ p.1 p.2).symm

/-- Joint `(δ, ε) → (0⁺, 0⁺)` limit evaluating `bogoliubovBetaNegReg`. -/
theorem tendsto_bogoliubovBetaNegReg {a ω ω₀ : ℝ} (ha : 0 < a) (hω : ω ≠ 0) (hω₀ : 0 < ω₀) :
    Tendsto (fun p : ℝ × ℝ ↦ bogoliubovBetaNegReg a ω ω₀ p.1 p.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovBetaNegConj a ω ω₀)) := by
  have ht := (Complex.tendsto_integral_exp_fourier_mellin_neg_exp_add_I
    ha (div_pos hω₀ ha) hω).const_mul (-((2 * Real.pi : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ)))
  rw [bogoliubov_prefactor_neg, ← bogoliubovBetaNegConj_apply] at ht
  exact ht.congr fun p ↦ (bogoliubovBetaNegReg_apply a ω ω₀ p.1 p.2).symm

/-- Joint `(δ, ε) → (0⁺, 0⁺)` limit evaluating `bogoliubovAlphaPosReg`. -/
theorem tendsto_bogoliubovAlphaPosReg {a ω ω₀ : ℝ} (ha : 0 < a) (hω : ω ≠ 0) (hω₀ : 0 < ω₀) :
    Tendsto (fun p : ℝ × ℝ ↦ bogoliubovAlphaPosReg a ω ω₀ p.1 p.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovAlphaPosConj a ω ω₀)) := by
  have ht := (Complex.tendsto_integral_exp_fourier_mellin_pos_exp_add_I
    ha (div_pos hω₀ ha) hω).const_mul ((2 * Real.pi : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ))
  rw [bogoliubov_prefactor_pos, ← bogoliubovAlphaPosConj_apply] at ht
  exact ht.congr fun p ↦ (bogoliubovAlphaPosReg_apply a ω ω₀ p.1 p.2).symm

/-- Joint `(δ, ε) → (0⁺, 0⁺)` limit evaluating `bogoliubovBetaPosReg`. -/
theorem tendsto_bogoliubovBetaPosReg {a ω ω₀ : ℝ} (ha : 0 < a) (hω : ω ≠ 0) (hω₀ : 0 < ω₀) :
    Tendsto (fun p : ℝ × ℝ ↦ bogoliubovBetaPosReg a ω ω₀ p.1 p.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (bogoliubovBetaPosConj a ω ω₀)) := by
  have ht := (Complex.tendsto_integral_exp_fourier_mellin_pos_exp_sub_I
    ha (div_pos hω₀ ha) hω).const_mul (-((2 * Real.pi : ℂ)⁻¹ * (Real.sqrt (ω / ω₀) : ℂ)))
  rw [bogoliubov_prefactor_neg, ← bogoliubovBetaPosConj_apply] at ht
  exact ht.congr fun p ↦ (bogoliubovBetaPosReg_apply a ω ω₀ p.1 p.2).symm

private lemma norm_bogoliubov_ratio_helper {p₁ p₂ : ℝ} (e : ℝ) {z g : ℂ} (hp₁ : p₁ ≠ 0)
    (hp₂ : p₂ ≠ 0) (hr : ‖z‖ = 1) (hg : g ≠ 0) (α β : ℂ)
    (hα : α = (p₁ : ℂ) * (p₂ : ℂ) * z * Complex.exp (e : ℂ) * g)
    (hβ : β = -((p₁ : ℂ) * (p₂ : ℂ)) * z * Complex.exp ((-e : ℝ) : ℂ) * g) :
    ‖α‖ ≠ 0 ∧ ‖β‖ ^ 2 / ‖α‖ ^ 2 = Real.exp (-(4 * e)) := by
  have h1 : ‖α‖ = |p₁| * |p₂| * Real.exp e * ‖g‖ := by
    rw [hα]; simp [Complex.norm_real, hr, Complex.norm_exp]
  have h2 : ‖β‖ = |p₁| * |p₂| * Real.exp (-e) * ‖g‖ := by
    rw [hβ, show -((p₁ : ℂ) * (p₂ : ℂ)) * z * Complex.exp ((-e : ℝ) : ℂ) * g =
      -((p₁ : ℂ) * (p₂ : ℂ) * z * Complex.exp ((-e : ℝ) : ℂ) * g) by ring]
    simp [Complex.norm_real, hr, Complex.norm_exp]
  refine ⟨by rw [h1]; positivity, ?_⟩
  rw [← div_pow, h2, h1, show |p₁| * |p₂| * Real.exp (-e) * ‖g‖ /
      (|p₁| * |p₂| * Real.exp e * ‖g‖) = Real.exp (-e) / Real.exp e by
        field_simp [abs_ne_zero.mpr hp₁, abs_ne_zero.mpr hp₂, norm_ne_zero_iff.mpr hg],
    ← Real.exp_sub, ← Real.exp_nat_mul]
  congr 1; push_cast; ring

private lemma planckNumberDensity_of_ratio {α β x : ℝ} (hα : α ≠ 0) (hx : 0 < x)
    (hratio : β / α = Real.exp (-x)) : β / (α - β) = 1 / (Real.exp x - 1) := by
  have hβ : β = α * Real.exp (-x) := ((div_eq_iff hα).mp hratio).trans (mul_comm _ _)
  have hdiff : α - β ≠ 0 := by
    rw [hβ, show α - α * Real.exp (-x) = α * (1 - Real.exp (-x)) by ring]
    exact mul_ne_zero hα (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)).ne')
  rw [div_eq_div_iff hdiff (sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hx).ne'), hβ]
  rw [show α * Real.exp (-x) * (Real.exp x - 1) = α * (Real.exp (x + -x) - Real.exp (-x)) by
      rw [Real.exp_add]; ring, add_neg_cancel, Real.exp_zero]; ring

private lemma neg_bogoliubov_norm_spec {a ω ω₀ : ℝ} (ha : 0 < a) (hω : 0 < ω) (hω₀ : 0 < ω₀) :
    ‖bogoliubovAlphaNegConj a ω ω₀‖ ≠ 0 ∧ ‖bogoliubovBetaNegConj a ω ω₀‖ ^ 2 /
      ‖bogoliubovAlphaNegConj a ω ω₀‖ ^ 2 = Real.exp (-(2 * Real.pi * ω / a)) := by
  have hp₁ : (2 * Real.pi * a)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have hr : ‖((ω₀ / a : ℝ) : ℂ) ^ (I * ((ω / a : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hω₀ ha)]; simp
  have hg : Gamma (-(I * ((ω / a : ℝ) : ℂ))) ≠ 0 := by
    rw [show -(I * ((ω / a : ℝ) : ℂ)) = I * ((-(ω / a) : ℝ) : ℂ) by push_cast; ring]
    exact Complex.Gamma_I_mul_ne_zero (neg_ne_zero.mpr (div_pos hω ha).ne')
  simpa [show 4 * (Real.pi * ω / (2 * a)) = 2 * Real.pi * ω / a by ring] using
    norm_bogoliubov_ratio_helper (Real.pi * ω / (2 * a)) hp₁
      (Real.sqrt_pos.mpr (div_pos hω hω₀)).ne' hr hg
      (bogoliubovAlphaNegConj a ω ω₀) (bogoliubovBetaNegConj a ω ω₀)
      (by rw [bogoliubovAlphaNegConj_apply, ← Complex.ofReal_inv])
      (by rw [bogoliubovBetaNegConj_apply, ← Complex.ofReal_inv]; ring)

private lemma pos_bogoliubov_norm_spec {a ω ω₀ : ℝ} (ha : 0 < a) (hω : 0 < ω) (hω₀ : 0 < ω₀) :
    ‖bogoliubovAlphaPosConj a ω ω₀‖ ≠ 0 ∧ ‖bogoliubovBetaPosConj a ω ω₀‖ ^ 2 /
      ‖bogoliubovAlphaPosConj a ω ω₀‖ ^ 2 = Real.exp (-(2 * Real.pi * ω / a)) := by
  have hp₁ : (2 * Real.pi * a)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have hr : ‖((ω₀ / a : ℝ) : ℂ) ^ (-(I * ((ω / a : ℝ) : ℂ)))‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hω₀ ha)]; simp
  simpa [show 4 * (Real.pi * ω / (2 * a)) = 2 * Real.pi * ω / a by ring] using
    norm_bogoliubov_ratio_helper (Real.pi * ω / (2 * a)) hp₁
      (Real.sqrt_pos.mpr (div_pos hω hω₀)).ne' hr
      (Complex.Gamma_I_mul_ne_zero (div_pos hω ha).ne')
      (bogoliubovAlphaPosConj a ω ω₀) (bogoliubovBetaPosConj a ω ω₀)
      (by rw [bogoliubovAlphaPosConj_apply, ← Complex.ofReal_inv])
      (by rw [bogoliubovBetaPosConj_apply, ← Complex.ofReal_inv]; ring)

/-- Planck Boltzmann ratio `|β|² / |α|² = exp (-2π ω / a)` for negative-exponential maps. -/
theorem planckRatio_neg {a ω ω₀ : ℝ} (ha : 0 < a) (hω : 0 < ω) (hω₀ : 0 < ω₀) :
    ‖bogoliubovBetaNegConj a ω ω₀‖ ^ 2 / ‖bogoliubovAlphaNegConj a ω ω₀‖ ^ 2 =
      Real.exp (-(2 * Real.pi * ω / a)) := (neg_bogoliubov_norm_spec ha hω hω₀).2

/-- Planck Boltzmann ratio `|β|² / |α|² = exp (-2π ω / a)` for positive-exponential maps. -/
theorem planckRatio_pos {a ω ω₀ : ℝ} (ha : 0 < a) (hω : 0 < ω) (hω₀ : 0 < ω₀) :
    ‖bogoliubovBetaPosConj a ω ω₀‖ ^ 2 / ‖bogoliubovAlphaPosConj a ω ω₀‖ ^ 2 =
      Real.exp (-(2 * Real.pi * ω / a)) := (pos_bogoliubov_norm_spec ha hω hω₀).2

/-- Bose-Einstein occupation number density for negative-exponential Bogoliubov coefficients. -/
theorem planckNumberDensity_neg {a ω ω₀ : ℝ} (ha : 0 < a) (hω : 0 < ω) (hω₀ : 0 < ω₀) :
    ‖bogoliubovBetaNegConj a ω ω₀‖ ^ 2 /
        (‖bogoliubovAlphaNegConj a ω ω₀‖ ^ 2 - ‖bogoliubovBetaNegConj a ω ω₀‖ ^ 2) =
      1 / (Real.exp (2 * Real.pi * ω / a) - 1) :=
  planckNumberDensity_of_ratio (pow_ne_zero 2 (neg_bogoliubov_norm_spec ha hω hω₀).1)
    (by positivity) (planckRatio_neg ha hω hω₀)

/-- Bose-Einstein occupation number density for positive-exponential Bogoliubov coefficients. -/
theorem planckNumberDensity_pos {a ω ω₀ : ℝ} (ha : 0 < a) (hω : 0 < ω) (hω₀ : 0 < ω₀) :
    ‖bogoliubovBetaPosConj a ω ω₀‖ ^ 2 /
        (‖bogoliubovAlphaPosConj a ω ω₀‖ ^ 2 - ‖bogoliubovBetaPosConj a ω ω₀‖ ^ 2) =
      1 / (Real.exp (2 * Real.pi * ω / a) - 1) :=
  planckNumberDensity_of_ratio (pow_ne_zero 2 (pos_bogoliubov_norm_spec ha hω hω₀).1)
    (by positivity) (planckRatio_pos ha hω hω₀)

/-- Unruh temperature `T = a / (2π)` associated to acceleration parameter `a`. -/
def unruhTemperature (a : ℝ) : ℝ := a / (2 * Real.pi)

/-- Defining formula for `unruhTemperature`. -/
theorem unruhTemperature_def : unruhTemperature = fun a : ℝ ↦ a / (2 * Real.pi) := by rfl

/-- Pointwise evaluation of `unruhTemperature`. -/
@[simp] theorem unruhTemperature_apply (a : ℝ) : unruhTemperature a = a / (2 * Real.pi) := by rfl

/-- Identification of the Planck exponent `2π ω / a = ω / unruhTemperature a`. -/
theorem planck_exponent_eq_div_unruhTemperature (a ω : ℝ) :
    2 * Real.pi * ω / a = ω / unruhTemperature a := by
  rw [unruhTemperature_apply, div_div_eq_mul_div]; ring

/-- Complex power inversion `((a / b) : ℂ) ^ (-z) = ((b / a) : ℂ) ^ z` for `a, b > 0`. -/
theorem cpow_div_neg_eq_cpow_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    ((a / b : ℝ) : ℂ) ^ (-z) = ((b / a : ℝ) : ℂ) ^ z := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos ha hb).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hb ha).ne'),
    ← Complex.ofReal_log (div_pos ha hb).le, ← Complex.ofReal_log (div_pos hb ha).le,
    show a / b = (b / a)⁻¹ by rw [inv_div], Real.log_inv]
  congr 1; push_cast; ring

/-- Counterexample refuting conjugated phase assignments `Γ(-i ω/a) (ω₀/a)^{i ω/a}` in
positive-exponential Bogoliubov amplitudes at `ω = ω₀ = a > 0`. -/
theorem bogoliubovPos_wrong_phase_ne {a : ℝ} (ha : 0 < a) :
    bogoliubovAlphaNegConj a a a ≠ bogoliubovAlphaPosConj a a a ∧
      bogoliubovBetaNegConj a a a ≠ bogoliubovBetaPosConj a a a ∧
      (-((2 * Real.pi * a : ℝ) : ℂ)⁻¹ * (Real.sqrt (a / a) : ℂ) *
          ((a / a : ℝ) : ℂ) ^ (-(I * ((a / a : ℝ) : ℂ))) *
          Complex.exp ((-(Real.pi * a / (2 * a)) : ℝ) : ℂ) * Gamma (-(I * ((a / a : ℝ) : ℂ))) ≠
        bogoliubovBetaPosConj a a a) := by
  have hpre : ((2 * Real.pi * a : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  have haa : a / a = 1 := div_self ha.ne'
  have hcancel (c : ℂ) (hc : c ≠ 0) : c * Gamma (-I) ≠ c * Gamma I := fun h ↦
    Complex.Gamma_I_ne_Gamma_neg_I (mul_left_cancel₀ hc h).symm
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [bogoliubovAlphaNegConj_apply, bogoliubovAlphaPosConj_apply, haa] at h
    simp only [Real.sqrt_one, Complex.ofReal_one, Complex.one_cpow, mul_one] at h
    exact hcancel _ (mul_ne_zero hpre (Complex.exp_ne_zero _)) h
  · rw [bogoliubovBetaNegConj_apply, bogoliubovBetaPosConj_apply, haa] at h
    simp only [Real.sqrt_one, Complex.ofReal_one, Complex.one_cpow, mul_one] at h
    exact hcancel _ (mul_ne_zero (neg_ne_zero.mpr hpre) (Complex.exp_ne_zero _)) h
  · rw [bogoliubovBetaPosConj_apply, haa] at h
    simp only [Real.sqrt_one, Complex.ofReal_one, Complex.one_cpow, mul_one] at h
    exact hcancel _ (mul_ne_zero (neg_ne_zero.mpr hpre) (Complex.exp_ne_zero _)) h

end Bogoliubov

end Papers.arxiv_2607_26693

end
