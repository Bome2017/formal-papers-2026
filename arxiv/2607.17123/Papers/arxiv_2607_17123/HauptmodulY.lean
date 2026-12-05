module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pang Ern Thang, "A Modular Form Proof of
   the Irrationality of $ζ\left(3\right)$", arXiv:2607.17123, https://arxiv.org/abs/2607.17123.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Basic
public import Papers.arxiv_2607_17123.ModularFunctions
public import TauCeti.Analysis.Complex.RiemannSurface.Degree

import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Manifold
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
import TauCeti.Analysis.Complex.UpperHalfPlane.LocalMultiplicity
import TauCeti.Analysis.Complex.UpperHalfPlane.Meromorphic
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.NumberTheory.ModularForms.AtkinLehner.Operator
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.Fricke.Operator

/-!
# The Level-$6$ Hauptmodul $y(\tau)$

This module formalizes Proposition 3 and the Hauptmodul properties of
$y(\tau) = \eta(6\tau)^8 \eta(\tau)^4 / (\eta(2\tau)^8 \eta(3\tau)^4)$ from
Pang Ern Thang's *A Modular Form Proof of the Irrationality of $\zeta(3)$*, proved under standard
Lean axioms:

1. **Modularity**: `yMod` is holomorphic, nowhere vanishing on `ℍ`, and modular on `Γ₀(6)` and
   `Γ₁(6)` (`yMod_isModularFunction_Gamma0_six`, `yMod_isModularFunction_Gamma1_six`).
2. **Cusp values and degree $1$**: on `X₀(6) = X₁(6)`, `yMero` has value `0` at `∞`, `1/9` at `0`,
   `1` at `1/3`, and a unique simple pole at `1/2`, inducing a biholomorphism
   `yBiholomorph : X₀(6) ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℙ¹(ℂ)` (`degree_yMero`, `yMero_injective`,
   `deriv_yMod_comp_ofComplex_ne_zero`).
3. **Fricke and Atkin–Lehner involutions**: `y(W₆τ) = (y(τ) - 1/9) / (y(τ) - 1)` (`yMod_fricke6`)
   and `y(W₂τ) = (1 - y(τ)) / (1 - 9y(τ))` (`yMod_w2Smul`).

## Source correspondence

- `main__2_.tex` (`arXiv:2607.17123v1`), Section 2, equation `(\ref{eqn: definition of y})` and
  Proposition `\ref{prop: y is modular gamma 1 6}` (lines 327–384): `yMod`,
  `yMod_isModularFunction_Gamma1_six`.
- `main__2_.tex` (`arXiv:2607.17123v1`), Section 2 (lines 385–387, 628–635, 681–687):
  `yMero_cuspInfty`, `yMero_cuspZero`, `yMero_cuspThird`, `yMero_cuspHalf`, `order_cuspHalf_yMero`,
  `degree_yMero`, `yBiholomorph`, `yMod_fricke6`, `yMod_w2Smul`.
-/

public noncomputable section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup MulAction OnePoint
open TauCeti.RiemannSurface TauCeti.Subgroup.CuspDatum Topology UpperHalfPlane
open CongruenceSubgroup Subgroup.CompactifiedQuotient
open scoped ContDiff Manifold MatrixGroups ModularForm Polynomial Real

namespace Papers.arxiv_2607_17123

/-! ### 1. Definition, Modularity, and Ligozat Orders of $y$ -/

/-- Eta-quotient exponent function for `y`: `1 ↦ 4`, `2 ↦ -8`, `3 ↦ -4`, `6 ↦ 8`, else `0`. -/
def yExp (d : ℕ) : ℤ :=
  if d = 1 then 4 else if d = 2 then -8 else if d = 3 then -4 else if d = 6 then 8 else 0

/-- Definitional equality for `yExp`. -/
theorem yExp_def (d : ℕ) :
    yExp d = if d = 1 then 4 else if d = 2 then -8
      else if d = 3 then -4 else if d = 6 then 8 else 0 := by rw [yExp]

@[simp] theorem yExp_one : yExp 1 = 4 := by rw [yExp_def]; norm_num
@[simp] theorem yExp_two : yExp 2 = -8 := by rw [yExp_def]; norm_num
@[simp] theorem yExp_three : yExp 3 = -4 := by rw [yExp_def]; norm_num
@[simp] theorem yExp_six : yExp 6 = 8 := by rw [yExp_def]; norm_num

/-- The level-$6$ modular function `y(τ) = η(6τ)^8 * η(τ)^4 / (η(2τ)^8 * η(3τ)^4)`. -/
def yMod (τ : ℍ) : ℂ := ModularForm.etaQuotient yExp 6 τ

/-- Definitional equality for `yMod`. -/
theorem yMod_def (τ : ℍ) : yMod τ = ModularForm.etaQuotient yExp 6 τ := by rw [yMod]

/-- Explicit Dedekind-eta formula for `yMod`. -/
@[simp]
theorem yMod_apply (τ : ℍ) :
    yMod τ = (ModularForm.eta (6 * (τ : ℂ)) ^ 8 * ModularForm.eta (τ : ℂ) ^ 4) /
      (ModularForm.eta (2 * (τ : ℂ)) ^ 8 * ModularForm.eta (3 * (τ : ℂ)) ^ 4) := by
  have hdiv : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
  rw [yMod_def, ModularForm.etaQuotient_def, hdiv]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, Nat.cast_one,
    one_mul, yExp_one, Nat.cast_ofNat, yExp_two, yExp_three, yExp_six,
    show (-8 : ℤ) = -(8 : ℕ) from rfl, show (-4 : ℤ) = -(4 : ℕ) from rfl, _root_.zpow_neg]
  norm_cast; ring

/-- `yMod` never vanishes on `ℍ`. -/
theorem yMod_ne_zero (τ : ℍ) : yMod τ ≠ 0 := by
  rw [yMod_def]; exact ModularForm.etaQuotient_ne_zero yExp 6 τ

/-- `yMod` is holomorphic on `ℍ`. -/
theorem yMod_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) yMod := by
  have hfun : yMod = ModularForm.etaQuotient yExp 6 := funext yMod_def
  rw [hfun]; exact ModularForm.etaQuotient_mdifferentiable yExp 6

private lemma yExp_newman : ModularForm.IsNewmanEtaQuotient yExp 6 0 := by
  refine ⟨by decide, ?_, ?_, ?_⟩ <;>
    simp [show (6 : ℕ).divisors = {1, 2, 3, 6} by decide, yExp_one, yExp_two, yExp_three, yExp_six]

private lemma yExp_disc_isSquare : IsSquare (ModularForm.etaQuotientDisc yExp 6 0) := by
  rw [ModularForm.etaQuotientDisc_def, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
  simp [yExp_one, yExp_two, yExp_three, yExp_six]

/-- `yMod` is invariant under `Γ₀(6)`. -/
theorem yMod_smul_Gamma0_six {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 6) (τ : ℍ) :
    yMod (γ • τ) = yMod τ := by
  have hslash := congrFun
    (ModularForm.etaQuotient_slash_Gamma0_of_isSquare yExp_newman yExp_disc_isSquare hγ) τ
  rw [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one] at hslash
  rw [yMod_def, yMod_def]; exact hslash

/-- Ligozat's unnormalized cusp order of `yExp` at `c = 1` (cusp `0`) is `0`. -/
theorem ligozatCuspOrder_yExp_one : ModularForm.ligozatCuspOrder yExp 6 1 = 0 := by
  rw [ModularForm.ligozatCuspOrder_def, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
  norm_num [yExp_one, yExp_two, yExp_three, yExp_six]

/-- Ligozat's unnormalized cusp order of `yExp` at `c = 2` (cusp `1/2`) is `-1/3`. -/
theorem ligozatCuspOrder_yExp_two : ModularForm.ligozatCuspOrder yExp 6 2 = -1 / 3 := by
  rw [ModularForm.ligozatCuspOrder_def, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
  norm_num [yExp_one, yExp_two, yExp_three, yExp_six]

/-- Ligozat's unnormalized cusp order of `yExp` at `c = 3` (cusp `1/3`) is `0`. -/
theorem ligozatCuspOrder_yExp_three : ModularForm.ligozatCuspOrder yExp 6 3 = 0 := by
  rw [ModularForm.ligozatCuspOrder_def, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
  norm_num [yExp_one, yExp_two, yExp_three, yExp_six]

/-- Ligozat's unnormalized cusp order of `yExp` at `c = 6` (cusp `∞`) is `1`. -/
theorem ligozatCuspOrder_yExp_six : ModularForm.ligozatCuspOrder yExp 6 6 = 1 := by
  rw [ModularForm.ligozatCuspOrder_def, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
  norm_num [yExp_one, yExp_two, yExp_three, yExp_six]

/-- `yMod` is a modular function on `Γ₀(6)`. -/
theorem yMod_isModularFunction_Gamma0_six : IsModularFunction (Gamma0 6) yMod := by
  have hfun : yMod = ModularForm.etaQuotient yExp 6 := funext yMod_def
  rw [hfun]; exact etaQuotient_weight0_isModularFunction yExp_newman yExp_disc_isSquare

/-- **Proposition 3**: `yMod` is a modular function on `Γ₁(6)`. -/
theorem yMod_isModularFunction_Gamma1_six : IsModularFunction (Gamma1 6) yMod :=
  isModularFunction_Gamma1_six_iff_Gamma0_six.mpr yMod_isModularFunction_Gamma0_six

/-! ### 2. Descent of $y$ to $X_0(6)$, Cusp Values, and Biholomorphism -/

/-- Meromorphic descent of `yMod` to the compactified modular curve `X₀(6) = X₁(6)`. -/
def yMero : TauCeti.RiemannSurface.MeromorphicFunction
    ((Gamma0 6).map sl2zToPSL2R).CompactifiedQuotient :=
  (exists_meromorphicFunction_of_isModularFunction yMod_isModularFunction_Gamma0_six).choose

/-- Generic descent specification of `yMero`. -/
theorem yMero_spec (z₀ : ℍ) :
    ∀ᶠ z : ℍ in 𝓝[≠] z₀, yMero (.ofQuotient (Quotient.mk _ z)) = (yMod z : OnePoint ℂ) :=
  (exists_meromorphicFunction_of_isModularFunction yMod_isModularFunction_Gamma0_six).choose_spec.1
    z₀

/-- Exact evaluation of `yMero` on interior points `z : ℍ`. -/
@[simp]
theorem yMero_ofQuotient_mk (z : ℍ) :
    yMero (.ofQuotient (Quotient.mk _ z)) = (yMod z : OnePoint ℂ) :=
  (exists_meromorphicFunction_of_isModularFunction yMod_isModularFunction_Gamma0_six).choose_spec.2
    z yMod_mdifferentiable.continuous.continuousAt

/-- `yMero` is not identically zero. -/
theorem yMero_ne_zero : yMero ≠ 0 := fun h0 ↦ by
  have h := yMero_ofQuotient_mk UpperHalfPlane.I
  rw [h0, TauCeti.RiemannSurface.MeromorphicFunction.coe_zero] at h
  exact yMod_ne_zero UpperHalfPlane.I (OnePoint.coe_injective h.symm)

private lemma yMero_descends (z : ℍ) :
    yMero (.ofQuotient (Quotient.mk _ z)) = (ModularForm.etaQuotient yExp 6 z : OnePoint ℂ) := by
  rw [yMero_ofQuotient_mk, yMod_def]

/-- `yMero` vanishes at `cuspInfty` (`y(∞) = 0`). -/
theorem yMero_cuspInfty : yMero (ofCusp cuspInfty) = ((0 : ℂ) : OnePoint ℂ) := by
  rw [cuspInfty_def]
  refine (etaQuotient_cusp_eq_zero_of_pos yExp_newman.sum_eq yMero_descends 1 ?_).1
  simp [ligozatCuspOrder_zero_eq, ligozatCuspOrder_yExp_six]

private lemma yMero_cuspZero_ne_infty : yMero (ofCusp cuspZero) ≠ (∞ : OnePoint ℂ) := by
  rw [cuspZero_def]
  refine TauCeti.RiemannSurface.MeromorphicFunction.order_nonneg_iff.mp ?_
  simpa using etaQuotient_order_ofCusp_ge yExp_newman.sum_eq yMero_descends
    (w := 6) (by decide) conj_T_zpow_mem_Gamma0_six_S (M := 0)
    (by simp [ModularGroup.S, ligozatCuspOrder_yExp_one])

private lemma yMero_cuspThird_ne_infty : yMero (ofCusp cuspThird) ≠ (∞ : OnePoint ℂ) := by
  rw [cuspThird_def]
  refine TauCeti.RiemannSurface.MeromorphicFunction.order_nonneg_iff.mp ?_
  simpa using etaQuotient_order_ofCusp_ge yExp_newman.sum_eq yMero_descends
    (w := 2) (by decide) conj_T_zpow_mem_Gamma0_six_third (M := 0)
    (by norm_num [ligozatCuspOrder_yExp_three])

/-- `yMero` has a pole at `cuspHalf` (`y(1/2) = ∞`). -/
theorem yMero_cuspHalf : yMero (ofCusp cuspHalf) = (∞ : OnePoint ℂ) := by
  rw [cuspHalf_def]
  refine (etaQuotient_cusp_eq_infty_of_neg yExp_newman.sum_eq yMero_descends cuspHalfSL ?_).1
  norm_num [ligozatCuspOrder_yExp_two]

/-- The pole of `yMero` at `cuspHalf` is simple: `order (ofCusp cuspHalf) yMero = -1`. -/
theorem order_cuspHalf_yMero :
    TauCeti.RiemannSurface.MeromorphicFunction.order (ofCusp cuspHalf) yMero = -1 := by
  rw [cuspHalf_def]
  have hge := etaQuotient_order_ofCusp_ge yExp_newman.sum_eq yMero_descends
    (w := 3) (by decide) conj_T_zpow_mem_Gamma0_six_half (M := 1)
    (by norm_num [ligozatCuspOrder_yExp_two])
  have hlt := (etaQuotient_cusp_eq_infty_of_neg yExp_newman.sum_eq yMero_descends cuspHalfSL
    (by norm_num [ligozatCuspOrder_yExp_two])).2
  cases ho : TauCeti.RiemannSurface.MeromorphicFunction.order
      (ofCusp ((Gamma0 6).cuspOrbitOfSL2Z cuspHalfSL)) yMero with
  | top => rw [ho] at hlt; simp at hlt
  | coe a =>
    rw [ho] at hge hlt
    have ha : a = -1 := by
      have := WithTop.coe_le_coe.mp hge
      have := WithTop.coe_lt_coe.mp hlt
      omega
    subst ha; rfl

private lemma yMero_ne_const :
    ∃ x₁ x₂ : ((Gamma0 6).map sl2zToPSL2R).CompactifiedQuotient, yMero x₁ ≠ yMero x₂ :=
  ⟨ofCusp cuspHalf, ofCusp cuspInfty, by
    rw [yMero_cuspHalf, yMero_cuspInfty]; exact (OnePoint.coe_ne_infty 0).symm⟩

/-- **Proposition 3**: `yMero : X₀(6) → ℙ¹(ℂ)` has topological degree `1`. -/
theorem degree_yMero :
    TauCeti.RiemannSurface.degree
      (yMero : ((Gamma0 6).map sl2zToPSL2R).CompactifiedQuotient → OnePoint ℂ) = 1 := by
  have : CompactSpace ((Gamma0 6).map sl2zToPSL2R).CompactifiedQuotient :=
    (Gamma0 6).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let φ := TauCeti.RiemannSurface.FiniteHolomorphicMap.ofMDifferentiable
    yMero.mdifferentiable yMero_ne_const
  have hφ : ⇑φ = ⇑yMero :=
    TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_ofMDifferentiable _ _
  have hdeg := TauCeti.RiemannSurface.degree_eq_fiber_sum φ ∞
  have hpre : (φ.finite_fiber ∞).toFinset = {ofCusp cuspHalf} := by
    ext x
    rw [Set.Finite.mem_toFinset, Finset.mem_singleton, Set.mem_preimage, Set.mem_singleton_iff, hφ]
    constructor
    · intro hx
      cases x with
      | ofQuotient p =>
        induction p using Quotient.inductionOn with
        | h z => rw [yMero_ofQuotient_mk] at hx; exact absurd hx (OnePoint.coe_ne_infty _)
      | ofCusp C =>
        rcases cuspOrbit_Gamma0_six_eq C with rfl | rfl | rfl | rfl
        · exfalso; rw [yMero_cuspInfty] at hx; exact OnePoint.coe_ne_infty _ hx
        · exact absurd hx yMero_cuspZero_ne_infty
        · rfl
        · exact absurd hx yMero_cuspThird_ne_infty
    · rintro rfl; exact yMero_cuspHalf
  have hmult : TauCeti.RiemannSurface.localMultiplicity (yMero : _ → OnePoint ℂ)
      (ofCusp cuspHalf) = 1 := by
    have hord :=
      TauCeti.RiemannSurface.MeromorphicFunction.order_eq_neg_localMultiplicity_of_eq_infty
        (t := yMero) (x₀ := ofCusp cuspHalf) yMero_cuspHalf
    rw [order_cuspHalf_yMero] at hord
    have hcoe : (-1 : ℤ) = -(TauCeti.RiemannSurface.localMultiplicity
        (yMero : _ → OnePoint ℂ) (ofCusp cuspHalf) : ℤ) :=
      WithTop.coe_injective (by simpa using hord)
    omega
  calc TauCeti.RiemannSurface.degree (yMero : _ → OnePoint ℂ)
      = TauCeti.RiemannSurface.degree ⇑φ := by rw [hφ]
    _ = ∑ x ∈ (φ.finite_fiber ∞).toFinset, TauCeti.RiemannSurface.localMultiplicity ⇑φ x := hdeg
    _ = TauCeti.RiemannSurface.localMultiplicity (yMero : _ → OnePoint ℂ) (ofCusp cuspHalf) := by
        rw [hpre, Finset.sum_singleton, hφ]
    _ = 1 := hmult

/-- **Proposition 3**: `yMero` induces a biholomorphism `X₀(6) ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ`. -/
def yBiholomorph :
    ((Gamma0 6).map sl2zToPSL2R).CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
  have : CompactSpace ((Gamma0 6).map sl2zToPSL2R).CompactifiedQuotient :=
    (Gamma0 6).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let φ := TauCeti.RiemannSurface.FiniteHolomorphicMap.ofMDifferentiable
    yMero.mdifferentiable yMero_ne_const
  have hdeg : TauCeti.RiemannSurface.degree φ = 1 := by
    rw [TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_ofMDifferentiable]; exact degree_yMero
  TauCeti.RiemannSurface.biholomorphOfDegreeEqOne φ hdeg

/-- Pointwise evaluation of `yBiholomorph`. -/
@[simp]
theorem yBiholomorph_apply (x : ((Gamma0 6).map sl2zToPSL2R).CompactifiedQuotient) :
    yBiholomorph x = yMero x := by
  have : CompactSpace ((Gamma0 6).map sl2zToPSL2R).CompactifiedQuotient :=
    (Gamma0 6).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  rw [yBiholomorph, TauCeti.RiemannSurface.biholomorphOfDegreeEqOne_toFun,
    TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_ofMDifferentiable]

/-- `yMero` is injective on `X₀(6) = X₁(6)`. -/
theorem yMero_injective :
    Function.Injective
      (yMero : ((Gamma0 6).map sl2zToPSL2R).CompactifiedQuotient → OnePoint ℂ) := by
  have hfun : (yMero : _ → OnePoint ℂ) = yBiholomorph := (funext yBiholomorph_apply).symm
  rw [hfun]; exact yBiholomorph.injective

/-- `yMod` is locally injective everywhere on `ℍ`, so `deriv (yMod ∘ ofComplex) τ ≠ 0`. -/
theorem deriv_yMod_comp_ofComplex_ne_zero (τ : ℍ) :
    deriv (yMod ∘ UpperHalfPlane.ofComplex) τ ≠ 0 := by
  obtain ⟨U, hU_nhds, hU_inj⟩ :=
    ((Gamma0 6).map sl2zToPSL2R).exists_injOn_nhds_quotientMk_iff_stabilizer_eq_bot τ |>.mpr
      (stabilizer_Gamma0_six_eq_bot τ)
  have hU' : U ∈ 𝓝 (UpperHalfPlane.ofComplex (τ : ℂ)) := by
    simpa [UpperHalfPlane.ofComplex_apply] using hU_nhds
  have hV_nhds : UpperHalfPlane.ofComplex ⁻¹' U ∈ 𝓝 (τ : ℂ) :=
    (UpperHalfPlane.mdifferentiableAt_ofComplex τ.im_pos).continuousAt.preimage_mem_nhds hU'
  have him_nhds : {w : ℂ | 0 < w.im} ∈ 𝓝 (τ : ℂ) :=
    isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos
  have hW_inj : Set.InjOn (yMod ∘ UpperHalfPlane.ofComplex)
      (UpperHalfPlane.ofComplex ⁻¹' U ∩ {w : ℂ | 0 < w.im}) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hy1 : yMero (.ofQuotient (Quotient.mk _ (UpperHalfPlane.ofComplex w₁))) =
        yMero (.ofQuotient (Quotient.mk _ (UpperHalfPlane.ofComplex w₂))) := by
      simpa [yMero_ofQuotient_mk] using congrArg OnePoint.some heq
    have hof := hU_inj hw₁.1 hw₂.1
      (Subgroup.CompactifiedQuotient.ofQuotient_injective (yMero_injective hy1))
    simpa [UpperHalfPlane.ofComplex_apply_of_im_pos hw₁.2,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw₂.2] using congrArg UpperHalfPlane.coe hof
  have han := TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex yMod_mdifferentiable τ.im_pos
  have hdiff_ev : ∀ᶠ w : ℂ in 𝓝 (τ : ℂ),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (yMod ∘ UpperHalfPlane.ofComplex) w :=
    Eventually.mono him_nhds fun w hw ↦
      (yMod_mdifferentiable _).comp w (UpperHalfPlane.mdifferentiableAt_ofComplex hw)
  have hmult : TauCeti.RiemannSurface.localMultiplicity (yMod ∘ UpperHalfPlane.ofComplex) (τ : ℂ) =
      1 := (TauCeti.RiemannSurface.localMultiplicity_eq_one_iff hdiff_ev).mpr
        ⟨_, Filter.inter_mem hV_nhds him_nhds, hW_inj⟩
  have hnc : ¬EventuallyConst (yMod ∘ UpperHalfPlane.ofComplex) (𝓝 (τ : ℂ)) :=
    (TauCeti.RiemannSurface.localMultiplicity_pos_iff hdiff_ev).mp
      (by rw [hmult]; exact zero_lt_one)
  have hord_ne_top : analyticOrderAt
      (fun w ↦ (yMod ∘ UpperHalfPlane.ofComplex) w - (yMod ∘ UpperHalfPlane.ofComplex) (τ : ℂ))
      (τ : ℂ) ≠ ⊤ := fun htop ↦ by
    have hev : (yMod ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (τ : ℂ)]
        fun _ ↦ (yMod ∘ UpperHalfPlane.ofComplex) (τ : ℂ) :=
      (analyticOrderAt_eq_top.mp htop).mono fun _ hw ↦ sub_eq_zero.mp hw
    exact hnc ((Filter.EventuallyConst.const _).congr hev.symm)
  have hnat := TauCeti.RiemannSurface.localMultiplicity_eq_analyticOrderNatAt_sub
    (yMod ∘ UpperHalfPlane.ofComplex) (τ : ℂ)
  rw [hmult] at hnat
  have hord1 : analyticOrderAt
      (fun w ↦ (yMod ∘ UpperHalfPlane.ofComplex) w - (yMod ∘ UpperHalfPlane.ofComplex) (τ : ℂ))
      (τ : ℂ) = 1 := by
    rw [← ENat.natCast_toNat hord_ne_top]
    change (analyticOrderNatAt _ (τ : ℂ) : ℕ∞) = 1
    rw [← hnat, Nat.cast_one]
  exact han.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero.mp hord1

/-! ### 3. Fricke and Atkin–Lehner Transformations of $y$ -/

/-- Dual Fricke exponent function `sExp d = yExp (6 / d)` (`1 ↦ 8, 2 ↦ -4, 3 ↦ -8, 6 ↦ 4`). -/
def sExp (d : ℕ) : ℤ := yExp (6 / d)

/-- Definitional equality for `sExp`. -/
theorem sExp_def (d : ℕ) : sExp d = yExp (6 / d) := by rw [sExp]

@[simp] theorem sExp_one : sExp 1 = 8 := by rw [sExp_def]; norm_num
@[simp] theorem sExp_two : sExp 2 = -4 := by rw [sExp_def]; norm_num
@[simp] theorem sExp_three : sExp 3 = -8 := by rw [sExp_def]; norm_num
@[simp] theorem sExp_six : sExp 6 = 4 := by rw [sExp_def]; norm_num

private def w2Exp (d : ℕ) : ℤ := yExp (ModularForm.atkinLehnerDivisor 2 d)

private lemma w2Exp_vals : w2Exp 1 = -8 ∧ w2Exp 2 = 4 ∧ w2Exp 3 = 8 ∧ w2Exp 6 = -4 := by
  simp [w2Exp, ModularForm.atkinLehnerDivisor_def]

private lemma sExp_newman : ModularForm.IsNewmanEtaQuotient sExp 6 0 := by
  refine ⟨by decide, ?_, ?_, ?_⟩ <;>
    simp [show (6 : ℕ).divisors = {1, 2, 3, 6} by decide, sExp_one, sExp_two, sExp_three, sExp_six]

private lemma sExp_disc_isSquare : IsSquare (ModularForm.etaQuotientDisc sExp 6 0) := by
  rw [ModularForm.etaQuotientDisc_def, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
  simp [sExp_one, sExp_two, sExp_three, sExp_six]

private lemma ligozatCuspOrder_sExp :
    ModularForm.ligozatCuspOrder sExp 6 1 = 1 / 6 ∧
      ModularForm.ligozatCuspOrder sExp 6 2 = 0 ∧
      ModularForm.ligozatCuspOrder sExp 6 3 = -1 / 2 ∧
      ModularForm.ligozatCuspOrder sExp 6 6 = 0 := by
  rw [ModularForm.ligozatCuspOrder_def, ModularForm.ligozatCuspOrder_def,
    ModularForm.ligozatCuspOrder_def, ModularForm.ligozatCuspOrder_def,
    show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [sExp_one, sExp_two, sExp_three, sExp_six]

private lemma yMod_fricke6_eq_sExp (τ : ℍ) :
    yMod (fricke6 τ) = (1 / 9 : ℂ) * ModularForm.etaQuotient sExp 6 τ := by
  have h := ModularForm.etaQuotient_slash_frickeGL (r := yExp) (N := 6) (k := 0)
    (by simpa using yExp_newman.sum_eq) τ
  have hdet := TauCeti.val_det_frickeGL_pos (K := ℝ) (N := 6)
  rw [ModularForm.slash_apply_of_det_pos (0 : ℤ) hdet, TauCeti.val_det_frickeGL] at h
  simp only [neg_zero, zpow_zero, mul_one, Nat.cast_ofNat, abs_of_pos (by norm_num : (0 : ℝ) < 6),
    Complex.ofReal_ofNat, zero_sub, _root_.zpow_neg_one, one_mul, ← yMod_def, ← fricke6_def] at h
  have hconst : (∏ d ∈ (6 : ℕ).divisors, ((Real.sqrt (6 / d : ℕ) : ℂ)) ^ yExp d) =
      (1 / 9 : ℂ) := by
    rw [show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, Nat.div_one,
      Nat.reduceDiv, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one,
      yExp_one, yExp_two, yExp_three, yExp_six, Nat.cast_ofNat]
    have h6 : (Real.sqrt 6 : ℂ) ^ (4 : ℤ) = 36 := by
      have hs : (Real.sqrt 6 : ℂ) ^ 2 = 6 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      calc (Real.sqrt 6 : ℂ) ^ (4 : ℤ) = ((Real.sqrt 6 : ℂ) ^ 2) ^ 2 := by
            rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast]; ring
        _ = 36 := by rw [hs]; norm_num
    have h3 : (Real.sqrt 3 : ℂ) ^ (-8 : ℤ) = 1 / 81 := by
      have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have h8 : (Real.sqrt 3 : ℂ) ^ (8 : ℤ) = 81 := by
        calc (Real.sqrt 3 : ℂ) ^ (8 : ℤ) = ((Real.sqrt 3 : ℂ) ^ 2) ^ 4 := by
              rw [show (8 : ℤ) = (8 : ℕ) from rfl, zpow_natCast]; ring
          _ = 81 := by rw [hs]; norm_num
      rw [show (-8 : ℤ) = -(8 : ℤ) from rfl, _root_.zpow_neg, h8]
      norm_num
    have h2 : (Real.sqrt 2 : ℂ) ^ (-4 : ℤ) = 1 / 4 := by
      have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have h4 : (Real.sqrt 2 : ℂ) ^ (4 : ℤ) = 4 := by
        calc (Real.sqrt 2 : ℂ) ^ (4 : ℤ) = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 := by
              rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast]; ring
          _ = 4 := by rw [hs]; norm_num
      rw [show (-4 : ℤ) = -(4 : ℤ) from rfl, _root_.zpow_neg, h4]
      norm_num
    rw [h6, h3, h2]; norm_num
  rw [hconst] at h
  have h6 : (6 : ℂ)⁻¹ ≠ 0 := by norm_num
  exact mul_left_cancel₀ h6 (by
    calc (6 : ℂ)⁻¹ * yMod (fricke6 τ) = yMod (fricke6 τ) * (6 : ℂ)⁻¹ := by ring
      _ = (6 : ℂ)⁻¹ * (1 / 9 : ℂ) * ModularForm.etaQuotient (fun d ↦ yExp (6 / d)) 6 τ := h
      _ = (6 : ℂ)⁻¹ * ((1 / 9 : ℂ) * ModularForm.etaQuotient sExp 6 τ) := by
          rw [mul_assoc]; rfl)

private lemma yMod_w2Smul_eq_w2Exp (τ : ℍ) :
    yMod (w2Smul τ) = ModularForm.etaQuotient w2Exp 6 τ := by
  have hQ := isAtkinLehnerMatrix_w2Mat.isExactDivisor (by decide) (by decide)
  have hc : 0 < w2Mat 1 0 := by rw [w2Mat_def]; decide
  have h := ModularForm.etaQuotient_slash_atkinLehnerGL (r := yExp) (N := 6) (Q := 2) (k := 0)
    (by simpa using yExp_newman.sum_eq) hQ isAtkinLehnerMatrix_w2Mat hc τ
  have hdet := TauCeti.val_det_atkinLehnerGL_pos (by decide : 0 < 2) isAtkinLehnerMatrix_w2Mat
  rw [ModularForm.slash_apply_of_det_pos (0 : ℤ) hdet,
    TauCeti.val_det_atkinLehnerGL (by decide : 0 < 2) isAtkinLehnerMatrix_w2Mat] at h
  simp only [neg_zero, zpow_zero, mul_one, Nat.cast_ofNat, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    Complex.ofReal_ofNat, zero_sub, _root_.zpow_neg_one, ← yMod_def, ← w2Smul_def] at h
  have hm00 : w2Mat 0 0 = 2 := by rw [w2Mat_def]; decide
  have hm01 : w2Mat 0 1 = -1 := by rw [w2Mat_def]; decide
  have hm10 : w2Mat 1 0 = 6 := by rw [w2Mat_def]; decide
  have hm11 : w2Mat 1 1 = -2 := by rw [w2Mat_def]; decide
  have hconst : (∏ d ∈ (6 : ℕ).divisors,
      (ModularForm.etaMult ((Nat.gcd 2 d : ℤ) * (w2Mat 0 0 / (2 : ℤ)))
        (((d / Nat.gcd 2 d : ℕ) : ℤ) * w2Mat 0 1)
        (((6 / (2 * (d / Nat.gcd 2 d)) : ℕ) : ℤ) * (w2Mat 1 0 / 6))
        (((2 / Nat.gcd 2 d : ℕ) : ℤ) * (w2Mat 1 1 / (2 : ℤ))) *
        (Real.sqrt (Nat.gcd 2 d) : ℂ)⁻¹) ^ yExp d) = 1 := by
    rw [show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, hm00, hm01, hm10,
      hm11, yExp_one, yExp_two, yExp_three, yExp_six]
    norm_num [ModularForm.etaMult_one_c]
    simp_rw [ModularForm.etaMult_of_odd_c (by decide : Odd (3 : ℤ)), ModularForm.etaMultOddC_def,
      show Int.natAbs 3 = 3 from rfl]
    have hj1 : jacobiSym (-2) 3 = 1 := by
      rw [jacobiSym.at_neg_two (by decide), ZMod.χ₈'_nat_eq_if_mod_eight]; decide
    have hj2 : jacobiSym (-1) 3 = -1 := by
      rw [jacobiSym.at_neg_one (by decide), ZMod.χ₄_nat_three_mod_four (by decide)]
    have hz1 : ((1 + -2 : ℤ) * 3 - -1 * -2 * (3 ^ 2 - 1) - 3 * 3) = -28 := by decide
    have hz2 : ((2 + -1 : ℤ) * 3 - -1 * -1 * (3 ^ 2 - 1) - 3 * 3) = -14 := by decide
    rw [hj1, hj2, hz1, hz2]
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hpow2 : (Real.sqrt 2 : ℂ)⁻¹ ^ 8 = 1 / 16 := by
      rw [inv_pow, show (Real.sqrt 2 : ℂ) ^ 8 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 4 by ring, hsq2]
      norm_num
    simp only [Int.cast_one, Int.cast_neg, Int.cast_ofNat, one_mul, mul_pow, hpow2]
    have hm1 : (-1 : ℂ) ^ 8 = 1 := by norm_num
    rw [hm1]
    simp only [one_mul, _root_.mul_inv_rev, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    calc _ = (cexp (4 * (↑π * Complex.I / 12 * -28)) *
          cexp (-(8 * (↑π * Complex.I / 12 * -14))) *
          cexp (-(4 * -(↑π * Complex.I / 12 * 4))) *
          cexp (8 * -(↑π * Complex.I / 12 * 2))) * ((1 / 16 : ℂ)⁻¹ * (1 / 16 : ℂ)) := by ring
      _ = 1 := by
          rw [show ((1 / 16 : ℂ)⁻¹ * (1 / 16 : ℂ)) = 1 by norm_num, mul_one,
            ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
            show 4 * (↑π * Complex.I / 12 * -28) + -(8 * (↑π * Complex.I / 12 * -14)) +
              -(4 * -(↑π * Complex.I / 12 * 4)) + 8 * -(↑π * Complex.I / 12 * 2) = 0 by ring,
            Complex.exp_zero]
  rw [hconst, mul_one] at h
  have h2 : (2 : ℂ)⁻¹ ≠ 0 := by norm_num
  exact mul_left_cancel₀ h2 (by
    calc (2 : ℂ)⁻¹ * yMod (w2Smul τ) = yMod (w2Smul τ) * (2 : ℂ)⁻¹ := by ring
      _ = (2 : ℂ)⁻¹ * ModularForm.etaQuotient (fun d ↦ yExp (ModularForm.atkinLehnerDivisor 2 d))
          6 τ := h
      _ = (2 : ℂ)⁻¹ * ModularForm.etaQuotient w2Exp 6 τ := rfl)

private lemma tendsto_etaQuotient_atImInfty_one {r : ℕ → ℤ}
    (hv : ∑ d ∈ (6 : ℕ).divisors, (d : ℤ) * r d = 0) :
    Tendsto (ModularForm.etaQuotient r 6) atImInfty (𝓝 1) := by
  have heq : ModularForm.etaQuotient r 6 = fun τ : ℍ ↦
      ∏ d ∈ (6 : ℕ).divisors,
        (∏' n : ℕ, (1 - (Function.Periodic.qParam 1 τ ^ d) ^ (n + 1) * 1)) ^ r d := by
    ext τ
    rw [ModularForm.etaQuotient_eq_qParam_zpow_mul_tprod (v := 0) (by simpa using hv) τ,
      zpow_zero, one_mul]
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    congr 1; exact tprod_congr fun n ↦ by rw [mul_one, ← pow_mul]
  rw [heq]
  have hq0 : Tendsto (fun z : ℍ ↦ Function.Periodic.qParam 1 z) atImInfty (𝓝 0) :=
    (TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty one_pos).mono_right nhdsWithin_le_nhds
  have hterm : ∀ d ∈ (6 : ℕ).divisors,
      Tendsto (fun τ : ℍ ↦
        (∏' n : ℕ, (1 - (Function.Periodic.qParam 1 τ ^ d) ^ (n + 1) * 1)) ^ r d)
        atImInfty (𝓝 ((1 : ℂ) ^ r d)) := fun d hd ↦ by
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    have hqd : Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ d) atImInfty (𝓝 0) := by
      simpa [zero_pow hd0] using hq0.pow d
    exact (TauCeti.tendsto_tprod_one_sub_pow_mul hqd (by simpa using hqd)).zpow₀ _
      (Or.inl one_ne_zero)
  have hlim : Tendsto (fun τ : ℍ ↦ ∏ d ∈ (6 : ℕ).divisors,
      (∏' n : ℕ, (1 - (Function.Periodic.qParam 1 τ ^ d) ^ (n + 1) * 1)) ^ r d) atImInfty
      (𝓝 ((1 : ℂ) ^ r 1 * ((1 : ℂ) ^ r 2 * ((1 : ℂ) ^ r 3 * (1 : ℂ) ^ r 6)))) := by
    simp only [show (6 : ℕ).divisors = {1, 2, 3, 6} by decide, Finset.mem_insert,
      Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
      Finset.prod_insert, Finset.prod_singleton]
    exact (hterm 1 (by decide)).mul ((hterm 2 (by decide)).mul
      ((hterm 3 (by decide)).mul (hterm 6 (by decide))))
  simpa using hlim

/-- `yMero` evaluates to `1 / 9` at `cuspZero` (`y(0) = 1/9`). -/
theorem yMero_cuspZero : yMero (ofCusp cuspZero) = ((1 / 9 : ℂ) : OnePoint ℂ) := by
  obtain ⟨D, hDC, hDσ⟩ := cuspDatum_of_SL ModularGroup.S
  let φ : ℍ → ℍ := fun τ ↦ ⟨6 * (τ : ℂ), by
    simpa [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat] using
      mul_pos (by norm_num : (0 : ℝ) < 6) τ.im_pos⟩
  have hsmul : ∀ τ : ℍ, D.scaling⁻¹ • φ τ = fricke6 τ := fun τ ↦ by
    rw [hDσ, map_inv, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]
    ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [ModularGroup.coe_S, φ, coe_fricke6]
  have him_φ : Tendsto (fun τ : ℍ ↦ (D.scaling • fricke6 τ).im) atImInfty atTop := by
    have heq : (fun τ : ℍ ↦ (D.scaling • fricke6 τ).im) = fun τ ↦ 6 * τ.im := funext fun τ ↦ by
      rw [← hsmul τ, smul_inv_smul]; simp [φ, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
    rw [heq]
    refine Tendsto.const_mul_atTop (by norm_num) ?_
    rw [UpperHalfPlane.atImInfty]; exact Filter.tendsto_comap
  have hlim2 : Tendsto (fun τ : ℍ ↦ yMero (.ofQuotient (Quotient.mk _ (fricke6 τ)))) atImInfty
      (𝓝 (yMero (ofCusp cuspZero))) := by
    rw [cuspZero_def, ← hDC]
    exact yMero.continuous.continuousAt.tendsto.comp
      ((tendsto_ofQuotient_quotientMk_nhds_ofCusp D).comp (tendsto_comap_iff.mpr him_φ))
  have hs0 : ∑ d ∈ (6 : ℕ).divisors, (d : ℤ) * sExp d = 0 := by
    simp [show (6 : ℕ).divisors = {1, 2, 3, 6} by decide, sExp_one, sExp_two, sExp_three,
      sExp_six]
  have hlim1 : Tendsto (fun τ : ℍ ↦ yMero (.ofQuotient (Quotient.mk _ (fricke6 τ)))) atImInfty
      (𝓝 ((1 / 9 : ℂ) : OnePoint ℂ)) := by
    have heq : (fun τ : ℍ ↦ yMero (.ofQuotient (Quotient.mk _ (fricke6 τ)))) =
        fun τ : ℍ ↦ (((1 / 9 : ℂ) * ModularForm.etaQuotient sExp 6 τ : ℂ) : OnePoint ℂ) :=
      funext fun τ ↦ by rw [yMero_ofQuotient_mk, yMod_fricke6_eq_sExp]
    rw [heq]
    refine OnePoint.continuous_coe.continuousAt.tendsto.comp ?_
    simpa using tendsto_const_nhds.mul (tendsto_etaQuotient_atImInfty_one hs0)
  exact (tendsto_nhds_unique hlim1 hlim2).symm

/-- `yMero` evaluates to `1` at `cuspThird` (`y(1/3) = 1`). -/
theorem yMero_cuspThird : yMero (ofCusp cuspThird) = ((1 : ℂ) : OnePoint ℂ) := by
  obtain ⟨D, hDC, hDσ⟩ := cuspDatum_of_SL cuspThirdSL
  let ψ : ℍ → ℍ := fun τ ↦ ⟨2 * (τ : ℂ) - 1, by
    simpa [Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat] using
      mul_pos (by norm_num : (0 : ℝ) < 2) τ.im_pos⟩
  have hsmul : ∀ τ : ℍ, D.scaling⁻¹ • ψ τ = w2Smul τ := fun τ ↦ by
    rw [hDσ, map_inv, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]
    ext
    simp [UpperHalfPlane.coe_specialLinearGroup_apply, coe_cuspThirdSL, coe_w2Smul, ψ]
    ring
  have him_ψ : Tendsto (fun τ : ℍ ↦ (D.scaling • w2Smul τ).im) atImInfty atTop := by
    have heq : (fun τ : ℍ ↦ (D.scaling • w2Smul τ).im) = fun τ ↦ 2 * τ.im := funext fun τ ↦ by
      rw [← hsmul τ, smul_inv_smul]
      simp [ψ, Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
    rw [heq]
    refine Tendsto.const_mul_atTop (by norm_num) ?_
    rw [UpperHalfPlane.atImInfty]; exact Filter.tendsto_comap
  have hlim2 : Tendsto (fun τ : ℍ ↦ yMero (.ofQuotient (Quotient.mk _ (w2Smul τ)))) atImInfty
      (𝓝 (yMero (ofCusp cuspThird))) := by
    rw [cuspThird_def, ← hDC]
    exact yMero.continuous.continuousAt.tendsto.comp
      ((tendsto_ofQuotient_quotientMk_nhds_ofCusp D).comp (tendsto_comap_iff.mpr him_ψ))
  have hw0 : ∑ d ∈ (6 : ℕ).divisors, (d : ℤ) * w2Exp d = 0 := by
    simp [show (6 : ℕ).divisors = {1, 2, 3, 6} by decide, w2Exp_vals.1, w2Exp_vals.2.1,
      w2Exp_vals.2.2.1, w2Exp_vals.2.2.2]
  have hlim1 : Tendsto (fun τ : ℍ ↦ yMero (.ofQuotient (Quotient.mk _ (w2Smul τ)))) atImInfty
      (𝓝 ((1 : ℂ) : OnePoint ℂ)) := by
    have heq : (fun τ : ℍ ↦ yMero (.ofQuotient (Quotient.mk _ (w2Smul τ)))) =
        fun τ : ℍ ↦ ((ModularForm.etaQuotient w2Exp 6 τ : ℂ) : OnePoint ℂ) :=
      funext fun τ ↦ by rw [yMero_ofQuotient_mk, yMod_w2Smul_eq_w2Exp]
    rw [heq]
    exact OnePoint.continuous_coe.continuousAt.tendsto.comp (tendsto_etaQuotient_atImInfty_one hw0)
  exact (tendsto_nhds_unique hlim1 hlim2).symm

/-- `yMod τ ≠ 1` on `ℍ`. -/
theorem yMod_ne_one (τ : ℍ) : yMod τ ≠ 1 := fun h1 ↦ by
  have heq : yMero (.ofQuotient (Quotient.mk _ τ)) = yMero (ofCusp cuspThird) := by
    rw [yMero_ofQuotient_mk, yMero_cuspThird, h1]
  cases yMero_injective heq

/-- `yMod τ ≠ 1 / 9` on `ℍ`. -/
theorem yMod_ne_one_ninth (τ : ℍ) : yMod τ ≠ 1 / 9 := fun h9 ↦ by
  have heq : yMero (.ofQuotient (Quotient.mk _ τ)) = yMero (ofCusp cuspZero) := by
    rw [yMero_ofQuotient_mk, yMero_cuspZero, h9]
  cases yMero_injective heq

private lemma exists_mero_etaQuotient {r : ℕ → ℤ}
    (hnew : ModularForm.IsNewmanEtaQuotient r 6 0)
    (hsq : IsSquare (ModularForm.etaQuotientDisc r 6 0)) :
    ∃ G : TauCeti.RiemannSurface.MeromorphicFunction
      ((Gamma0 6).map sl2zToPSL2R).CompactifiedQuotient,
      ∀ z : ℍ, G (.ofQuotient (Quotient.mk _ z)) = (ModularForm.etaQuotient r 6 z : OnePoint ℂ) :=
  let ⟨G, _, hG⟩ := exists_meromorphicFunction_of_isModularFunction
    (etaQuotient_weight0_isModularFunction hnew hsq)
  ⟨G, fun z ↦ hG z ((ModularForm.etaQuotient_mdifferentiable r 6).continuous.continuousAt)⟩

private lemma poly_degree_le_one_eq {t G : TauCeti.RiemannSurface.MeromorphicFunction
    ((Gamma0 6).map sl2zToPSL2R).CompactifiedQuotient}
    {P : ℂ[X]} (hP : P.natDegree ≤ 1) (hG : G = Polynomial.aeval t P) :
    G = algebraMap ℂ _ (P.coeff 1) * t + algebraMap ℂ _ (P.coeff 0) := by
  have hPeq := Polynomial.eq_X_add_C_of_natDegree_le_one hP
  conv_lhs => rw [hG, hPeq, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C,
    Polynomial.aeval_X]

private lemma sMero_identity :
    ∃ sM : TauCeti.RiemannSurface.MeromorphicFunction
        ((Gamma0 6).map sl2zToPSL2R).CompactifiedQuotient,
      (∀ z : ℍ, sM (.ofQuotient (Quotient.mk _ z)) =
        (ModularForm.etaQuotient sExp 6 z : OnePoint ℂ)) ∧
      (1 - yMero) * sM = 1 - algebraMap ℂ _ 9 * yMero := by
  have : CompactSpace ((Gamma0 6).map sl2zToPSL2R).CompactifiedQuotient :=
    (Gamma0 6).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  obtain ⟨sM, hsM⟩ := exists_mero_etaQuotient sExp_newman sExp_disc_isSquare
  let G := (1 - yMero) * sM
  have h1y_ord_half : (-1 : WithTop ℤ) ≤
      TauCeti.RiemannSurface.MeromorphicFunction.order (ofCusp cuspHalf) (1 - yMero) := by
    have h := (TauCeti.RiemannSurface.MeromorphicFunction.order (ofCusp cuspHalf)).map_sub
      1 yMero
    rw [(TauCeti.RiemannSurface.MeromorphicFunction.order (ofCusp cuspHalf)).map_one,
      order_cuspHalf_yMero] at h
    exact le_trans (by decide : (-1 : WithTop ℤ) ≤ min 0 (-1)) h
  have hsM_ord_half : (0 : WithTop ℤ) ≤
      TauCeti.RiemannSurface.MeromorphicFunction.order (ofCusp cuspHalf) sM := by
    rw [cuspHalf_def]
    simpa using etaQuotient_order_ofCusp_ge sExp_newman.sum_eq hsM (w := 3) (by decide)
      conj_T_zpow_mem_Gamma0_six_half (M := 0) (by norm_num [ligozatCuspOrder_sExp.2.1])
  have hG_half : ((-1 : ℤ) : WithTop ℤ) ≤
      TauCeti.RiemannSurface.MeromorphicFunction.order (ofCusp cuspHalf) G := by
    dsimp only [G]
    rw [(TauCeti.RiemannSurface.MeromorphicFunction.order _).map_mul]
    exact le_trans (by decide : (-1 : WithTop ℤ) ≤ -1 + 0) (add_le_add h1y_ord_half hsM_ord_half)
  have hG_pole : ∀ x ≠ ofCusp cuspHalf, G x ≠ (∞ : OnePoint ℂ) := fun x hx ↦ by
    cases x with
    | ofQuotient p =>
      induction p using Quotient.inductionOn with
      | h z =>
        have h1y : (1 - yMero) (.ofQuotient (Quotient.mk _ z)) =
            ((1 - yMod z : ℂ) : OnePoint ℂ) :=
          TauCeti.RiemannSurface.MeromorphicFunction.sub_apply_of_eq_coe
            (congrFun TauCeti.RiemannSurface.MeromorphicFunction.coe_one _)
            (yMero_ofQuotient_mk z)
        rw [TauCeti.RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe h1y (hsM z)]
        exact OnePoint.coe_ne_infty _
    | ofCusp C =>
      rcases cuspOrbit_Gamma0_six_eq C with rfl | rfl | rfl | rfl
      · have hs0 : (0 : WithTop ℤ) ≤
            TauCeti.RiemannSurface.MeromorphicFunction.order (ofCusp cuspInfty) sM := by
          rw [cuspInfty_def]
          simpa using etaQuotient_order_ofCusp_ge sExp_newman.sum_eq hsM (w := 1) (by decide)
            (by rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]; decide) (M := 0)
            (by simp [ligozatCuspOrder_zero_eq, ligozatCuspOrder_sExp.2.2.2])
        have h1y : (1 - yMero) (ofCusp cuspInfty) = ((1 : ℂ) : OnePoint ℂ) := by
          simpa using TauCeti.RiemannSurface.MeromorphicFunction.sub_apply_of_eq_coe
            (congrFun TauCeti.RiemannSurface.MeromorphicFunction.coe_one _) yMero_cuspInfty
        exact TauCeti.RiemannSurface.MeromorphicFunction.order_nonneg_iff.mp (by
          dsimp only [G]; rw [(TauCeti.RiemannSurface.MeromorphicFunction.order _).map_mul]
          exact add_nonneg (TauCeti.RiemannSurface.MeromorphicFunction.order_nonneg_iff.mpr
            (by rw [h1y]; exact OnePoint.coe_ne_infty 1)) hs0)
      · have hs0 : sM (ofCusp cuspZero) = ((0 : ℂ) : OnePoint ℂ) := by
          rw [cuspZero_def]
          exact (etaQuotient_cusp_eq_zero_of_pos sExp_newman.sum_eq hsM ModularGroup.S
            (by simp [ModularGroup.S, ligozatCuspOrder_sExp.1])).1
        have h1y : (1 - yMero) (ofCusp cuspZero) = ((1 - 1 / 9 : ℂ) : OnePoint ℂ) :=
          TauCeti.RiemannSurface.MeromorphicFunction.sub_apply_of_eq_coe
            (congrFun TauCeti.RiemannSurface.MeromorphicFunction.coe_one _) yMero_cuspZero
        rw [TauCeti.RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe h1y hs0]
        exact OnePoint.coe_ne_infty _
      · exact absurd rfl hx
      · have h1y_pos : 0 < TauCeti.RiemannSurface.MeromorphicFunction.order
            (ofCusp cuspThird) (1 - yMero) := by
          refine TauCeti.RiemannSurface.MeromorphicFunction.order_pos_iff.mpr ?_
          simpa using TauCeti.RiemannSurface.MeromorphicFunction.sub_apply_of_eq_coe
            (congrFun TauCeti.RiemannSurface.MeromorphicFunction.coe_one _) yMero_cuspThird
        have hs_ge : (-1 : WithTop ℤ) ≤
            TauCeti.RiemannSurface.MeromorphicFunction.order (ofCusp cuspThird) sM := by
          rw [cuspThird_def]
          simpa using etaQuotient_order_ofCusp_ge sExp_newman.sum_eq hsM (w := 2) (by decide)
            conj_T_zpow_mem_Gamma0_six_third (M := 1) (by norm_num [ligozatCuspOrder_sExp.2.2.1])
        refine TauCeti.RiemannSurface.MeromorphicFunction.order_nonneg_iff.mp ?_
        dsimp only [G]; rw [(TauCeti.RiemannSurface.MeromorphicFunction.order _).map_mul]
        cases h1o : TauCeti.RiemannSurface.MeromorphicFunction.order (ofCusp cuspThird)
            (1 - yMero) with
        | top => simp
        | coe a =>
          rw [h1o] at h1y_pos
          have ha : 1 ≤ a := by have := WithTop.coe_pos.mp h1y_pos; omega
          exact le_trans (by decide : (0 : WithTop ℤ) ≤ 1 + -1)
            (add_le_add (WithTop.coe_le_coe.mpr ha) hs_ge)
  obtain ⟨P, ⟨hPdeg, hGP⟩, _⟩ :=
    TauCeti.RiemannSurface.MeromorphicFunction.existsUnique_poly_of_degree_one
      yMero_cuspHalf degree_yMero hG_pole hG_half
  have hGlin := poly_degree_le_one_eq hPdeg hGP
  have hsM_infty : sM (ofCusp cuspInfty) = ((1 : ℂ) : OnePoint ℂ) := by
    obtain ⟨D, hDC, hDσ⟩ := cuspDatum_of_SL (1 : SL(2, ℤ))
    have hlim1 : Tendsto (fun τ : ℍ ↦ sM (.ofQuotient (Quotient.mk _ τ))) atImInfty
        (𝓝 ((1 : ℂ) : OnePoint ℂ)) := by
      have heq : (fun τ : ℍ ↦ sM (.ofQuotient (Quotient.mk _ τ))) =
          fun τ : ℍ ↦ ((ModularForm.etaQuotient sExp 6 τ : ℂ) : OnePoint ℂ) := funext hsM
      rw [heq]
      have hs0 : ∑ d ∈ (6 : ℕ).divisors, (d : ℤ) * sExp d = 0 := by
        simp [show (6 : ℕ).divisors = {1, 2, 3, 6} by decide, sExp_one, sExp_two, sExp_three,
          sExp_six]
      exact OnePoint.continuous_coe.continuousAt.tendsto.comp
        (tendsto_etaQuotient_atImInfty_one hs0)
    have hlim2 : Tendsto (fun τ : ℍ ↦ sM (.ofQuotient (Quotient.mk _ τ))) atImInfty
        (𝓝 (sM (ofCusp cuspInfty))) := by
      rw [cuspInfty_def, ← hDC]
      have hinv1 : D.scaling⁻¹ = 1 := by rw [hDσ, inv_one, map_one, inv_one]
      have hc := sM.continuous.continuousAt.tendsto.comp (tendsto_ofQuotient_inv_smul_ofCusp D)
      exact hc.congr fun τ ↦ by simp [hinv1]
    exact (tendsto_nhds_unique hlim1 hlim2).symm
  have hsM_zero : sM (ofCusp cuspZero) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [cuspZero_def]
    exact (etaQuotient_cusp_eq_zero_of_pos sExp_newman.sum_eq hsM ModularGroup.S
      (by simp [ModularGroup.S, ligozatCuspOrder_sExp.1])).1
  have hcoeff0 : P.coeff 0 = 1 := by
    have hev := congrFun (congrArg DFunLike.coe hGlin) (ofCusp cuspInfty)
    have hL : G (ofCusp cuspInfty) = ((1 : ℂ) : OnePoint ℂ) := by
      have h1y : (1 - yMero) (ofCusp cuspInfty) = ((1 : ℂ) : OnePoint ℂ) := by
        simpa using TauCeti.RiemannSurface.MeromorphicFunction.sub_apply_of_eq_coe
          (congrFun TauCeti.RiemannSurface.MeromorphicFunction.coe_one _) yMero_cuspInfty
      simpa using TauCeti.RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe h1y hsM_infty
    have hR : (algebraMap ℂ _ (P.coeff 1) * yMero + algebraMap ℂ _ (P.coeff 0))
        (ofCusp cuspInfty) = ((P.coeff 0 : ℂ) : OnePoint ℂ) := by
      have hm : (algebraMap ℂ _ (P.coeff 1) * yMero) (ofCusp cuspInfty) =
          ((0 : ℂ) : OnePoint ℂ) := by
        simpa using TauCeti.RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe
          (congrFun (TauCeti.RiemannSurface.MeromorphicFunction.coe_algebraMap _) _)
          yMero_cuspInfty
      simpa using TauCeti.RiemannSurface.MeromorphicFunction.add_apply_of_eq_coe hm
        (congrFun (TauCeti.RiemannSurface.MeromorphicFunction.coe_algebraMap _) _)
    rw [hL, hR] at hev
    exact (OnePoint.coe_injective hev).symm
  have hcoeff1 : P.coeff 1 = -9 := by
    have hev := congrFun (congrArg DFunLike.coe hGlin) (ofCusp cuspZero)
    have h1y : (1 - yMero) (ofCusp cuspZero) = ((1 - 1 / 9 : ℂ) : OnePoint ℂ) :=
      TauCeti.RiemannSurface.MeromorphicFunction.sub_apply_of_eq_coe
        (congrFun TauCeti.RiemannSurface.MeromorphicFunction.coe_one _) yMero_cuspZero
    have hL : G (ofCusp cuspZero) = ((0 : ℂ) : OnePoint ℂ) := by
      simpa using TauCeti.RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe h1y hsM_zero
    have hR : (algebraMap ℂ _ (P.coeff 1) * yMero + algebraMap ℂ _ (P.coeff 0))
        (ofCusp cuspZero) = ((P.coeff 1 * (1 / 9) + P.coeff 0 : ℂ) : OnePoint ℂ) := by
      have hm : (algebraMap ℂ _ (P.coeff 1) * yMero) (ofCusp cuspZero) =
          ((P.coeff 1 * (1 / 9) : ℂ) : OnePoint ℂ) :=
        TauCeti.RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe
          (congrFun (TauCeti.RiemannSurface.MeromorphicFunction.coe_algebraMap _) _) yMero_cuspZero
      exact TauCeti.RiemannSurface.MeromorphicFunction.add_apply_of_eq_coe hm
        (congrFun (TauCeti.RiemannSurface.MeromorphicFunction.coe_algebraMap _) _)
    rw [hL, hR, hcoeff0] at hev
    have h0 := OnePoint.coe_injective hev
    linear_combination -9 * h0
  refine ⟨sM, hsM, ?_⟩
  change G = 1 - algebraMap ℂ _ 9 * yMero
  rw [hGlin, hcoeff0, hcoeff1, map_one, map_neg, show (9 : ℂ) = ((9 : ℂ)) from rfl]
  ring

/-- Fricke transformation law for `y`: `y(-1 / (6τ)) = (y(τ) - 1/9) / (y(τ) - 1)`. -/
theorem yMod_fricke6 (τ : ℍ) : yMod (fricke6 τ) = (yMod τ - 1 / 9) / (yMod τ - 1) := by
  obtain ⟨sM, hsM, hid⟩ := sMero_identity
  have hev := congrFun (congrArg DFunLike.coe hid) (.ofQuotient (Quotient.mk _ τ))
  have h1y : (1 - yMero) (.ofQuotient (Quotient.mk _ τ)) = ((1 - yMod τ : ℂ) : OnePoint ℂ) :=
    TauCeti.RiemannSurface.MeromorphicFunction.sub_apply_of_eq_coe
      (congrFun TauCeti.RiemannSurface.MeromorphicFunction.coe_one _) (yMero_ofQuotient_mk τ)
  have hL : ((1 - yMero) * sM) (.ofQuotient (Quotient.mk _ τ)) =
      (((1 - yMod τ) * ModularForm.etaQuotient sExp 6 τ : ℂ) : OnePoint ℂ) :=
    TauCeti.RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe h1y (hsM τ)
  have hR : (1 - algebraMap ℂ _ 9 * yMero) (.ofQuotient (Quotient.mk _ τ)) =
      ((1 - 9 * yMod τ : ℂ) : OnePoint ℂ) := by
    have hm : (algebraMap ℂ _ 9 * yMero) (.ofQuotient (Quotient.mk _ τ)) =
        ((9 * yMod τ : ℂ) : OnePoint ℂ) :=
      TauCeti.RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe
        (congrFun (TauCeti.RiemannSurface.MeromorphicFunction.coe_algebraMap _) _)
        (yMero_ofQuotient_mk τ)
    exact TauCeti.RiemannSurface.MeromorphicFunction.sub_apply_of_eq_coe
      (congrFun TauCeti.RiemannSurface.MeromorphicFunction.coe_one _) hm
  rw [hL, hR] at hev
  have hrel := OnePoint.coe_injective hev
  rw [yMod_fricke6_eq_sExp]
  have hne : yMod τ - 1 ≠ 0 := sub_ne_zero.mpr (yMod_ne_one τ)
  field_simp [hne]
  linear_combination -hrel

/-- Explicit formula for the Fricke-dual eta quotient `sExp`:
`etaQuotient sExp 6 τ = (1 - 9 * y(τ)) / (1 - y(τ))`. -/
theorem etaQuotient_sExp_eq (τ : ℍ) :
    ModularForm.etaQuotient sExp 6 τ = (1 - 9 * yMod τ) / (1 - yMod τ) := by
  have h1 : (1 / 9 : ℂ) * ModularForm.etaQuotient sExp 6 τ = (yMod τ - 1 / 9) / (yMod τ - 1) := by
    rw [← yMod_fricke6_eq_sExp, yMod_fricke6]
  have h2 := congrArg (9 * ·) h1
  rw [← mul_assoc, show (9 : ℂ) * (1 / 9) = 1 by norm_num, one_mul] at h2
  rw [h2, mul_div_assoc']
  have hne1 : yMod τ - 1 ≠ 0 := sub_ne_zero.mpr (yMod_ne_one τ)
  have hne2 : 1 - yMod τ ≠ 0 := sub_ne_zero.mpr (yMod_ne_one τ).symm
  rw [div_eq_div_iff hne1 hne2]
  ring

/-- Atkin–Lehner transformation law for `y`: `y(W₂τ) = (1 - y(τ)) / (1 - 9 * y(τ))`. -/
theorem yMod_w2Smul (τ : ℍ) : yMod (w2Smul τ) = (1 - yMod τ) / (1 - 9 * yMod τ) := by
  have hw2 : ModularForm.etaQuotient w2Exp 6 τ = (ModularForm.etaQuotient sExp 6 τ)⁻¹ := by
    rw [ModularForm.etaQuotient_def, ModularForm.etaQuotient_def, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun d hd ↦ ?_
    rw [← _root_.zpow_neg]
    congr 1
    rw [show (6 : ℕ).divisors = {1, 2, 3, 6} by decide, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> simp [w2Exp_vals]
  rw [yMod_w2Smul_eq_w2Exp, hw2, etaQuotient_sExp_eq, inv_div]

end Papers.arxiv_2607_17123
