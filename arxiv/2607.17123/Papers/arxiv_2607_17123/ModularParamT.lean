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

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Papers.arxiv_2607_17123.HauptmodulY
public import Papers.arxiv_2607_17123.ModularFunctions
public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic
public import TauCeti.RingTheory.PowerSeries.Radius

import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
import TauCeti.Analysis.Complex.UpperHalfPlane.Meromorphic
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# The Level-$6$ Modular Parameter $t(\tau)$, Infinite Product, and Integral $q$-Series

This module formalizes the level-$6$ modular parameter
$t(\tau) = \eta(6\tau)^{12}\eta(\tau)^{12} / (\eta(3\tau)^{12}\eta(2\tau)^{12})$ from Section 2
of Pang Ern Thang's *A Modular Form Proof of the Irrationality of $\zeta(3)$*, proved under standard
Lean axioms:

1. **Modularity and algebraic relation**: `tMod` is a weight-$0$ modular function on `Γ₀(6)` and
   `Γ₁(6)`, satisfying `t(τ) = y(τ)(1 - 9y(τ)) / (1 - y(τ))` (`tMod_eq_yMod`).
2. **Symmetries and fibers**: `t(W₆τ) = t(τ)` (`tMod_fricke6`), `t(W₂τ) = t(τ)⁻¹` (`tMod_w2Smul`),
   the fiber equivalence `tMod_eq_iff` and `tMod_eq_iff_Gamma0_six`, and the discriminant relation
   `t(τ)^2 = Δ(6τ)Δ(τ)/(Δ(3τ)Δ(2τ))` (`tMod_sq_eq_discriminant`).
3. **Infinite product and integral $q$-series**: `t(τ) = tProdQ(q)` where
   `tProdQ(q) = q ∏_{n ≥ 0} (1 - q^{6n+1})^{12}(1 - q^{6n+5})^{12}`, holomorphy of `tProdQ` on
   `Metric.ball 0 1`, conjugation symmetry `tProdQ(q̄) = \overline{tProdQ(q)}`, positivity on
   `(0, 1)`, and its integral power series `tSeriesZ : PowerSeries ℤ` with `tSeriesZ.coeff 0 = 0`
   and `tSeriesZ.coeff 1 = 1` (`tFormalCoordZ : TauCeti.FormalCoordinate ℤ`).

## Source correspondence

- `main__2_.tex` (`arXiv:2607.17123v1`), Section 2, equations `(\ref{eqn: equation involving t})`,
  `(\ref{eqn: beukers formula for t})`, `(\ref{eqn: w2 transformation})`, and lines 388–397,
  636–650, 688–697, 739: `tMod`, `tMod_eq_yMod`, `tMod_fricke6`, `tMod_w2Smul`, `tMod_eq_iff`,
  `tMod_sq_eq_discriminant`, `tProdQ`, `tMod_eq_tProdQ`, `tSeriesZ`, `tFormalCoordZ`.

## Formalization notes

We formalize the corrected exponent `+12` for `1 - q^{6n+5}` as noted in `main__2_.tex`.
-/

public noncomputable section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup MulAction OnePoint
open TauCeti.RiemannSurface Topology UpperHalfPlane
open CongruenceSubgroup Subgroup.CompactifiedQuotient
open scoped ContDiff Manifold MatrixGroups ModularForm Real

namespace Papers.arxiv_2607_17123

/-! ### 1. Definition, Modularity, and Relations to $y$, $W_6$, $W_2$, and $\Delta$ -/

/-- Eta-quotient exponent function for `t`:
`1 ↦ 12`, `2 ↦ -12`, `3 ↦ -12`, `6 ↦ 12`, else `0`. -/
def tExp (d : ℕ) : ℤ :=
  if d = 1 then 12 else if d = 2 then -12 else if d = 3 then -12 else if d = 6 then 12 else 0

/-- Definitional equality for `tExp`. -/
theorem tExp_def (d : ℕ) :
    tExp d = if d = 1 then 12 else if d = 2 then -12
      else if d = 3 then -12 else if d = 6 then 12 else 0 := by rw [tExp]

@[simp] theorem tExp_one : tExp 1 = 12 := by rw [tExp_def]; norm_num
@[simp] theorem tExp_two : tExp 2 = -12 := by rw [tExp_def]; norm_num
@[simp] theorem tExp_three : tExp 3 = -12 := by rw [tExp_def]; norm_num
@[simp] theorem tExp_six : tExp 6 = 12 := by rw [tExp_def]; norm_num

/-- The level-$6$ modular function `t(τ) = η(6τ)^12 * η(τ)^12 / (η(3τ)^12 * η(2τ)^12)`. -/
def tMod (τ : ℍ) : ℂ := ModularForm.etaQuotient tExp 6 τ

/-- Definitional equality for `tMod`. -/
theorem tMod_def (τ : ℍ) : tMod τ = ModularForm.etaQuotient tExp 6 τ := by rw [tMod]

/-- Explicit Dedekind-eta formula for `tMod`. -/
@[simp]
theorem tMod_apply (τ : ℍ) :
    tMod τ = (ModularForm.eta (6 * (τ : ℂ)) ^ 12 * ModularForm.eta (τ : ℂ) ^ 12) /
      (ModularForm.eta (3 * (τ : ℂ)) ^ 12 * ModularForm.eta (2 * (τ : ℂ)) ^ 12) := by
  have hdiv : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
  rw [tMod_def, ModularForm.etaQuotient_def, hdiv]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, Nat.cast_one,
    one_mul, tExp_one, Nat.cast_ofNat, tExp_two, tExp_three, tExp_six,
    show (-12 : ℤ) = -(12 : ℕ) from rfl, _root_.zpow_neg]
  norm_cast; ring

/-- `tMod` never vanishes on `ℍ`. -/
theorem tMod_ne_zero (τ : ℍ) : tMod τ ≠ 0 := by
  rw [tMod_def]; exact ModularForm.etaQuotient_ne_zero tExp 6 τ

/-- `tMod` is holomorphic on `ℍ`. -/
theorem tMod_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) tMod := by
  have hfun : tMod = ModularForm.etaQuotient tExp 6 := funext tMod_def
  rw [hfun]; exact ModularForm.etaQuotient_mdifferentiable tExp 6

private lemma tExp_newman : ModularForm.IsNewmanEtaQuotient tExp 6 0 := by
  refine ⟨by decide, ?_, ?_, ?_⟩ <;>
    simp [show (6 : ℕ).divisors = {1, 2, 3, 6} by decide, tExp_one, tExp_two, tExp_three, tExp_six]

private lemma tExp_disc_isSquare : IsSquare (ModularForm.etaQuotientDisc tExp 6 0) := by
  rw [ModularForm.etaQuotientDisc_def, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
  simp [tExp_one, tExp_two, tExp_three, tExp_six]

private lemma tExp_sum_mul : ∑ d ∈ (6 : ℕ).divisors, (d : ℤ) * tExp d = 24 * (1 : ℕ) := by
  rw [show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
  norm_num [tExp_one, tExp_two, tExp_three, tExp_six]

/-- `tMod` is invariant under `Γ₀(6)`. -/
theorem tMod_smul_Gamma0_six {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 6) (τ : ℍ) :
    tMod (γ • τ) = tMod τ := by
  have hslash := congrFun
    (ModularForm.etaQuotient_slash_Gamma0_of_isSquare tExp_newman tExp_disc_isSquare hγ) τ
  rw [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one] at hslash
  rw [tMod_def, tMod_def]; exact hslash

/-- `tMod` is invariant under `Γ₁(6)`. -/
theorem tMod_smul_Gamma1_six {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 6) (τ : ℍ) :
    tMod (γ • τ) = tMod τ :=
  tMod_smul_Gamma0_six (Gamma1_in_Gamma0 6 hγ) τ

/-- Ligozat's unnormalized cusp order of `tExp` at `c = 1` (cusp `0`) is `1/6`. -/
theorem ligozatCuspOrder_tExp_one : ModularForm.ligozatCuspOrder tExp 6 1 = 1 / 6 := by
  rw [ModularForm.ligozatCuspOrder_def, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
  norm_num [tExp_one, tExp_two, tExp_three, tExp_six]

/-- Ligozat's unnormalized cusp order of `tExp` at `c = 2` (cusp `1/2`) is `-1/3`. -/
theorem ligozatCuspOrder_tExp_two : ModularForm.ligozatCuspOrder tExp 6 2 = -1 / 3 := by
  rw [ModularForm.ligozatCuspOrder_def, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
  norm_num [tExp_one, tExp_two, tExp_three, tExp_six]

/-- Ligozat's unnormalized cusp order of `tExp` at `c = 3` (cusp `1/3`) is `-1/2`. -/
theorem ligozatCuspOrder_tExp_three : ModularForm.ligozatCuspOrder tExp 6 3 = -1 / 2 := by
  rw [ModularForm.ligozatCuspOrder_def, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
  norm_num [tExp_one, tExp_two, tExp_three, tExp_six]

/-- Ligozat's unnormalized cusp order of `tExp` at `c = 6` (cusp `∞`) is `1`. -/
theorem ligozatCuspOrder_tExp_six : ModularForm.ligozatCuspOrder tExp 6 6 = 1 := by
  rw [ModularForm.ligozatCuspOrder_def, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
  norm_num [tExp_one, tExp_two, tExp_three, tExp_six]

/-- `tMod` is a modular function on `Γ₀(6)`. -/
theorem tMod_isModularFunction_Gamma0_six : IsModularFunction (Gamma0 6) tMod := by
  have hfun : tMod = ModularForm.etaQuotient tExp 6 := funext tMod_def
  rw [hfun]; exact etaQuotient_weight0_isModularFunction tExp_newman tExp_disc_isSquare

/-- `tMod` is a modular function on `Γ₁(6)`. -/
theorem tMod_isModularFunction_Gamma1_six : IsModularFunction (Gamma1 6) tMod :=
  isModularFunction_Gamma1_six_iff_Gamma0_six.mpr tMod_isModularFunction_Gamma0_six

/-- Meromorphic descent of `tMod` to the compactified modular curve `X₀(6) = X₁(6)`. -/
def tMero : TauCeti.RiemannSurface.MeromorphicFunction
    ((Gamma0 6).map sl2zToPSL2R).CompactifiedQuotient :=
  (exists_meromorphicFunction_of_isModularFunction tMod_isModularFunction_Gamma0_six).choose

/-- Generic descent specification of `tMero`. -/
theorem tMero_spec (z₀ : ℍ) :
    ∀ᶠ z : ℍ in 𝓝[≠] z₀, tMero (.ofQuotient (Quotient.mk _ z)) = (tMod z : OnePoint ℂ) :=
  (exists_meromorphicFunction_of_isModularFunction tMod_isModularFunction_Gamma0_six).choose_spec.1
    z₀

/-- Exact evaluation of `tMero` on interior points `z : ℍ`. -/
@[simp]
theorem tMero_ofQuotient_mk (z : ℍ) :
    tMero (.ofQuotient (Quotient.mk _ z)) = (tMod z : OnePoint ℂ) :=
  (exists_meromorphicFunction_of_isModularFunction tMod_isModularFunction_Gamma0_six).choose_spec.2
    z tMod_mdifferentiable.continuous.continuousAt

/-- `tMero` is not identically zero. -/
theorem tMero_ne_zero : tMero ≠ 0 := fun h0 ↦ by
  have h := tMero_ofQuotient_mk UpperHalfPlane.I
  rw [h0, TauCeti.RiemannSurface.MeromorphicFunction.coe_zero] at h
  exact tMod_ne_zero UpperHalfPlane.I (OnePoint.coe_injective h.symm)

/-- Rational relation `t(τ) = y(τ) * (1 - 9 * y(τ)) / (1 - y(τ))`. -/
theorem tMod_eq_yMod (τ : ℍ) :
    tMod τ = yMod τ * (1 - 9 * yMod τ) / (1 - yMod τ) := by
  have hst : yMod τ * ModularForm.etaQuotient sExp 6 τ = tMod τ := by
    rw [yMod_def, tMod_def, ModularForm.etaQuotient_def, ModularForm.etaQuotient_def,
      ModularForm.etaQuotient_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d hd ↦ ?_
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    rw [← zpow_add₀ (ModularForm.eta_ne_zero (ModularForm.im_nat_mul_pos hdpos τ))]
    congr 1
    rw [show (6 : ℕ).divisors = {1, 2, 3, 6} by decide, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · simp [yExp_one, sExp_one, tExp_one]
    · simp [yExp_two, sExp_two, tExp_two]
    · simp [yExp_three, sExp_three, tExp_three]
    · simp [yExp_six, sExp_six, tExp_six]
  rw [← hst, etaQuotient_sExp_eq]
  ring

/-- `tMod` is invariant under the Fricke involution `W₆`: `t(-1 / (6τ)) = t(τ)`. -/
theorem tMod_fricke6 (τ : ℍ) : tMod (fricke6 τ) = tMod τ := by
  rw [tMod_eq_yMod, tMod_eq_yMod, yMod_fricke6]
  have h1 : 1 - yMod τ ≠ 0 := sub_ne_zero.mpr (yMod_ne_one τ).symm
  have h2 : yMod τ - 1 ≠ 0 := sub_ne_zero.mpr (yMod_ne_one τ)
  have h3 : 1 - (yMod τ - 1 / 9) / (yMod τ - 1) ≠ 0 := by
    rw [one_sub_div h2]
    exact div_ne_zero (by norm_num) h2
  field_simp [h1, h2, h3]
  ring

/-- `tMod` is inverted by the Atkin–Lehner involution `W₂`: `t(W₂τ) = t(τ)⁻¹`. -/
theorem tMod_w2Smul (τ : ℍ) : tMod (w2Smul τ) = (tMod τ)⁻¹ := by
  rw [tMod_eq_yMod, tMod_eq_yMod, yMod_w2Smul]
  set Y := yMod τ
  have h9 : 1 - 9 * Y ≠ 0 := fun h ↦
    yMod_ne_one_ninth τ (by linear_combination -h / 9)
  have hy0 : Y ≠ 0 := yMod_ne_zero τ
  have hnum : (-8 * Y) ≠ 0 := mul_ne_zero (by norm_num) hy0
  have hA : 1 - 9 * ((1 - Y) / (1 - 9 * Y)) = (-8 : ℂ) / (1 - 9 * Y) := by
    rw [eq_div_iff h9, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ h9]; ring
  have hB : 1 - (1 - Y) / (1 - 9 * Y) = (-8 * Y) / (1 - 9 * Y) := by
    rw [eq_div_iff h9, sub_mul, one_mul, div_mul_cancel₀ _ h9]; ring
  have hC : ((1 - Y) / (1 - 9 * Y)) * ((-8 : ℂ) / (1 - 9 * Y)) =
      ((1 - Y) / (Y * (1 - 9 * Y))) * ((-8 * Y) / (1 - 9 * Y)) := by
    rw [div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero h9 h9) (mul_ne_zero (mul_ne_zero hy0 h9) h9)]
    ring
  rw [hA, hB, hC, mul_div_cancel_right₀ _ (div_ne_zero hnum h9), inv_div]

/-- Fiber characterization of `tMod` in terms of `yMod`:
`t(τ₁) = t(τ₂) ↔ y(τ₁) = y(τ₂) ∨ y(τ₁) = y(W₆ τ₂)`. -/
theorem tMod_eq_iff (τ₁ τ₂ : ℍ) :
    tMod τ₁ = tMod τ₂ ↔ yMod τ₁ = yMod τ₂ ∨ yMod τ₁ = yMod (fricke6 τ₂) := by
  have h1 : 1 - yMod τ₁ ≠ 0 := sub_ne_zero.mpr (yMod_ne_one τ₁).symm
  have h2 : 1 - yMod τ₂ ≠ 0 := sub_ne_zero.mpr (yMod_ne_one τ₂).symm
  have h2' : yMod τ₂ - 1 ≠ 0 := sub_ne_zero.mpr (yMod_ne_one τ₂)
  rw [tMod_eq_yMod τ₁, tMod_eq_yMod τ₂, div_eq_div_iff h1 h2, ← sub_eq_zero,
    show yMod τ₁ * (1 - 9 * yMod τ₁) * (1 - yMod τ₂) -
        yMod τ₂ * (1 - 9 * yMod τ₂) * (1 - yMod τ₁) =
      (yMod τ₁ - yMod τ₂) * (9 * yMod τ₁ * yMod τ₂ - 9 * yMod τ₁ - 9 * yMod τ₂ + 1) by ring,
    mul_eq_zero, sub_eq_zero, yMod_fricke6, eq_div_iff h2']
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linear_combination h / 9)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linear_combination 9 * h)

/-- Fiber characterization of `tMod` on `ℍ` under the extended group `⟨Γ₀(6), W₆⟩`:
`t(τ₁) = t(τ₂)` if and only if `τ₁` is `Γ₀(6)`-equivalent to `τ₂` or to `fricke6 τ₂`. -/
theorem tMod_eq_iff_Gamma0_six (τ₁ τ₂ : ℍ) :
    tMod τ₁ = tMod τ₂ ↔
      (∃ γ ∈ Gamma0 6, γ • τ₁ = τ₂) ∨ (∃ γ ∈ Gamma0 6, γ • τ₁ = fricke6 τ₂) := by
  have hy_iff : ∀ a b : ℍ, yMod a = yMod b ↔ ∃ γ ∈ Gamma0 6, γ • a = b := fun a b ↦ by
    constructor
    · intro hab
      have hm : yMero (.ofQuotient (Quotient.mk _ a)) = yMero (.ofQuotient (Quotient.mk _ b)) := by
        rw [yMero_ofQuotient_mk, yMero_ofQuotient_mk, hab]
      have hq : Quotient.mk (orbitRel ((Gamma0 6).map sl2zToPSL2R) ℍ) a =
          Quotient.mk (orbitRel ((Gamma0 6).map sl2zToPSL2R) ℍ) b :=
        Subgroup.CompactifiedQuotient.ofQuotient_injective (yMero_injective hm)
      obtain ⟨⟨g, γ, hγ, hg⟩, hsmul⟩ := Quotient.exact hq
      have hsmul' : (sl2zToPSL2R γ) • b = a := by
        change g • b = a at hsmul
        rwa [← hg] at hsmul
      refine ⟨γ⁻¹, inv_mem hγ, ?_⟩
      rw [← UpperHalfPlane.sl2zToPSL2R_smul, map_inv, ← hsmul', inv_smul_smul]
    · rintro ⟨γ, hγ, rfl⟩
      exact (yMod_smul_Gamma0_six hγ a).symm
  rw [tMod_eq_iff, hy_iff τ₁ τ₂, hy_iff τ₁ (fricke6 τ₂)]

/-- Discriminant formula: `t(τ)^2 = Δ(6τ) Δ(τ) / (Δ(3τ) Δ(2τ))`. -/
theorem tMod_sq_eq_discriminant (τ : ℍ) :
    tMod τ ^ 2 =
      (ModularForm.discriminant (UpperHalfPlane.ofComplex (6 * (τ : ℂ))) *
        ModularForm.discriminant τ) /
        (ModularForm.discriminant (UpperHalfPlane.ofComplex (3 * (τ : ℂ))) *
          ModularForm.discriminant (UpperHalfPlane.ofComplex (2 * (τ : ℂ)))) := by
  have him6 : 0 < (6 * (τ : ℂ)).im := by
    simpa using ModularForm.im_nat_mul_pos (by decide : 0 < 6) τ
  have him3 : 0 < (3 * (τ : ℂ)).im := by
    simpa using ModularForm.im_nat_mul_pos (by decide : 0 < 3) τ
  have him2 : 0 < (2 * (τ : ℂ)).im := by
    simpa using ModularForm.im_nat_mul_pos (by decide : 0 < 2) τ
  have h6 : (UpperHalfPlane.ofComplex (6 * (τ : ℂ)) : ℂ) = 6 * (τ : ℂ) := by
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos him6]
  have h3 : (UpperHalfPlane.ofComplex (3 * (τ : ℂ)) : ℂ) = 3 * (τ : ℂ) := by
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos him3]
  have h2 : (UpperHalfPlane.ofComplex (2 * (τ : ℂ)) : ℂ) = 2 * (τ : ℂ) := by
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos him2]
  rw [tMod_apply, div_pow, mul_pow, mul_pow, ModularForm.discriminant, ModularForm.discriminant,
    ModularForm.discriminant, ModularForm.discriminant, h6, h3, h2]
  simp only [← pow_mul]

/-! ### 2. Infinite Product Formula, Holomorphy on the Unit Disc, and Integer $q$-Series -/

/-- The infinite product defining `t` on the open unit disc `‖q‖ < 1`:
`tProdQ q = q ∏_{n ≥ 0} (1 - q^{6n+1})^{12} (1 - q^{6n+5})^{12}`. -/
def tProdQ (q : ℂ) : ℂ :=
  q * ∏' n : ℕ, ((1 - q ^ (6 * n + 1)) ^ 12 * (1 - q ^ (6 * n + 5)) ^ 12)

/-- Definitional equality for `tProdQ`. -/
theorem tProdQ_def (q : ℂ) :
    tProdQ q = q * ∏' n : ℕ, ((1 - q ^ (6 * n + 1)) ^ 12 * (1 - q ^ (6 * n + 5)) ^ 12) := by
  rw [tProdQ]

/-- Pointwise evaluation formula for `tProdQ`. -/
@[simp]
theorem tProdQ_apply (q : ℂ) :
    tProdQ q = q * ∏' n : ℕ, ((1 - q ^ (6 * n + 1)) ^ 12 * (1 - q ^ (6 * n + 5)) ^ 12) := by
  rw [tProdQ_def]

/-- `tProdQ 0 = 0`. -/
theorem tProdQ_zero : tProdQ 0 = 0 := by
  rw [tProdQ_apply, zero_mul]

private lemma multipliable_one_sub_pow_six_add {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (c : ℕ) :
    Multipliable fun n : ℕ ↦ 1 - q ^ (6 * n + c) := by
  refine multipliable_one_sub_of_summable ?_
  have hq6 : ‖q ^ 6‖ < 1 :=
    (norm_pow_le q 6).trans_lt (pow_lt_one₀ (norm_nonneg _) hq (by decide))
  refine ((summable_geometric_of_lt_one (norm_nonneg _) hq6).mul_left ‖q ^ c‖).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [pow_add, mul_comm (q ^ (6 * n)) (q ^ c)]
  calc ‖q ^ c * q ^ (6 * n)‖ ≤ ‖q ^ c‖ * ‖q ^ (6 * n)‖ := norm_mul_le _ _
    _ = ‖q ^ c‖ * ‖(q ^ 6) ^ n‖ := by rw [pow_mul]
    _ ≤ ‖q ^ c‖ * ‖q ^ 6‖ ^ n :=
        mul_le_mul_of_nonneg_left (norm_pow_le _ _) (norm_nonneg _)

private lemma tprod_one_sub_pow_six_add_split {q : ℂ} (hq : ‖q‖ < 1) (c : ℕ) :
    (∏' n : ℕ, (1 - q ^ (6 * n + c))) =
      (1 - q ^ c) * ∏' n : ℕ, (1 - (q ^ 6) ^ (n + 1) * q ^ c) := by
  have hm : Multipliable fun n : ℕ ↦ 1 - q ^ (6 * (n + 1) + c) :=
    (multipliable_one_sub_pow_six_add hq (c + 6)).congr fun n ↦ by
      rw [show 6 * n + (c + 6) = 6 * (n + 1) + c by ring]
  rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - q ^ (6 * n + c)) hm]
  simp only [mul_zero, zero_add]
  congr 1
  exact tprod_congr fun n ↦ by ring

private lemma tprod_one_sub_pow_odd_split {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - q ^ (2 * n + 1))) =
      (∏' k : ℕ, (1 - q ^ (6 * k + 1))) * (∏' k : ℕ, (1 - q ^ (6 * k + 3))) *
        (∏' k : ℕ, (1 - q ^ (6 * k + 5))) := by
  have hm_odd : Multipliable fun n : ℕ ↦ 1 - q ^ (2 * n + 1) :=
    TauCeti.multipliable_one_sub_pow_odd hq
  have hm1 := multipliable_one_sub_pow_six_add hq 1
  have hm3 := multipliable_one_sub_pow_six_add hq 3
  have hm5 := multipliable_one_sub_pow_six_add hq 5
  have hmul3 : Tendsto (fun M : ℕ ↦ 3 * M) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hlimL : Tendsto (fun M : ℕ ↦ ∏ n ∈ Finset.range (3 * M), (1 - q ^ (2 * n + 1))) atTop
      (𝓝 (∏' n : ℕ, (1 - q ^ (2 * n + 1)))) :=
    hm_odd.hasProd.tendsto_prod_nat.comp hmul3
  have hlimR : Tendsto (fun M : ℕ ↦
      (∏ k ∈ Finset.range M, (1 - q ^ (6 * k + 1))) *
        (∏ k ∈ Finset.range M, (1 - q ^ (6 * k + 3))) *
        (∏ k ∈ Finset.range M, (1 - q ^ (6 * k + 5)))) atTop
      (𝓝 ((∏' k : ℕ, (1 - q ^ (6 * k + 1))) * (∏' k : ℕ, (1 - q ^ (6 * k + 3))) *
        (∏' k : ℕ, (1 - q ^ (6 * k + 5))))) :=
    ((hm1.hasProd.tendsto_prod_nat.mul hm3.hasProd.tendsto_prod_nat).mul
      hm5.hasProd.tendsto_prod_nat)
  have hfin : ∀ M : ℕ, ∏ n ∈ Finset.range (3 * M), (1 - q ^ (2 * n + 1)) =
      (∏ k ∈ Finset.range M, (1 - q ^ (6 * k + 1))) *
        (∏ k ∈ Finset.range M, (1 - q ^ (6 * k + 3))) *
        (∏ k ∈ Finset.range M, (1 - q ^ (6 * k + 5))) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 3 * (M + 1) = 3 * M + 1 + 1 + 1 by ring,
        Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, ih,
        Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
      rw [show 2 * (3 * M) + 1 = 6 * M + 1 by ring,
        show 2 * (3 * M + 1) + 1 = 6 * M + 3 by ring,
        show 2 * (3 * M + 1 + 1) + 1 = 6 * M + 5 by ring]
      ring
  exact tendsto_nhds_unique hlimL (hlimR.congr fun M ↦ (hfin M).symm)

/-- Factored form of `tProdQ` on `‖q‖ < 1`:
`tProdQ q = q * (∏' n, (1 - q^(6n+1)))^12 * (∏' n, (1 - q^(6n+5)))^12`. -/
theorem tProdQ_eq_mul_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    tProdQ q =
      q * (∏' n : ℕ, (1 - q ^ (6 * n + 1))) ^ 12 * (∏' n : ℕ, (1 - q ^ (6 * n + 5))) ^ 12 := by
  have hm1 := multipliable_one_sub_pow_six_add hq 1
  have hm5 := multipliable_one_sub_pow_six_add hq 5
  rw [tProdQ_apply, ((hm1.pow 12).tprod_mul (hm5.pow 12)), hm1.tprod_pow, hm5.tprod_pow]
  ring

/-- `tProdQ` is nowhere vanishing on the punctured open unit disc `0 < ‖q‖ < 1`. -/
theorem tProdQ_ne_zero {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : tProdQ q ≠ 0 := by
  rw [tProdQ_eq_mul_tprod hq]
  have hq6 : ‖q ^ 6‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have h1 : ∏' n : ℕ, (1 - q ^ (6 * n + 1)) ≠ 0 := by
    have hsplit : ∏' n : ℕ, (1 - q ^ (6 * n + 1)) =
        (1 - q) * ∏' n : ℕ, (1 - (q ^ 6) ^ (n + 1) * q) := by
      simpa using tprod_one_sub_pow_six_add_split hq 1
    rw [hsplit]
    refine mul_ne_zero (sub_ne_zero.mpr fun h ↦ ?_)
      (TauCeti.tprod_one_sub_pow_mul_ne_zero hq6 fun n ↦ sub_ne_zero.mpr fun h ↦ ?_)
    · rw [← h] at hq; simp at hq
    · have hlt : ‖(q ^ 6) ^ (n + 1) * q‖ < 1 := by
        rw [norm_mul, norm_pow]
        calc ‖q ^ 6‖ ^ (n + 1) * ‖q‖ ≤ 1 * ‖q‖ :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hq6.le) (norm_nonneg _)
          _ < 1 := by simpa using hq
      rw [← h] at hlt; simp at hlt
  have h5 : ∏' n : ℕ, (1 - q ^ (6 * n + 5)) ≠ 0 := by
    have hsplit : ∏' n : ℕ, (1 - q ^ (6 * n + 5)) =
        (1 - q ^ 5) * ∏' n : ℕ, (1 - (q ^ 6) ^ (n + 1) * q ^ 5) :=
      tprod_one_sub_pow_six_add_split hq 5
    rw [hsplit]
    refine mul_ne_zero (sub_ne_zero.mpr fun h ↦ ?_)
      (TauCeti.tprod_one_sub_pow_mul_ne_zero hq6 fun n ↦ sub_ne_zero.mpr fun h ↦ ?_)
    · have hlt : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
      rw [← h] at hlt; simp at hlt
    · have hq5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
      have hlt : ‖(q ^ 6) ^ (n + 1) * q ^ 5‖ < 1 := by
        rw [norm_mul, norm_pow]
        calc ‖q ^ 6‖ ^ (n + 1) * ‖q ^ 5‖ ≤ 1 * ‖q ^ 5‖ :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hq6.le) (norm_nonneg _)
          _ < 1 := by simpa using hq5
      rw [← h] at hlt; simp at hlt
  exact mul_ne_zero (mul_ne_zero hq0 (pow_ne_zero 12 h1)) (pow_ne_zero 12 h5)

/-- Infinite-product representation `t(τ) = tProdQ (exp (2πiτ))` on `ℍ`. -/
theorem tMod_eq_tProdQ (τ : ℍ) : tMod τ = tProdQ (Function.Periodic.qParam 1 τ) := by
  let q := Function.Periodic.qParam 1 τ
  have hq : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have hdiv : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
  have heta := ModularForm.etaQuotient_eq_qParam_zpow_mul_tprod (v := (1 : ℤ))
    (by simpa using tExp_sum_mul) τ
  rw [← tMod_def, hdiv, zpow_one] at heta
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, one_mul, tExp_one,
    tExp_two, tExp_three, tExp_six] at heta
  let P₁ : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))
  let P₂ : ℂ := ∏' n : ℕ, (1 - q ^ (2 * (n + 1)))
  let P₃ : ℂ := ∏' n : ℕ, (1 - q ^ (3 * (n + 1)))
  let P₆ : ℂ := ∏' n : ℕ, (1 - q ^ (6 * (n + 1)))
  have hP2_eq : P₂ = ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1)) :=
    tprod_congr fun n ↦ by rw [← pow_mul]
  have hP6_eq : P₆ = ∏' n : ℕ, (1 - ((q ^ 3) ^ 2) ^ (n + 1)) :=
    tprod_congr fun n ↦ by rw [← pow_mul, ← pow_mul]; ring_nf
  have hP3_eq : P₃ = ∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1)) :=
    tprod_congr fun n ↦ by rw [← pow_mul]
  have h12 : P₁ = (∏' n : ℕ, (1 - q ^ (2 * n + 1))) * P₂ := by
    change ∏' n : ℕ, (1 - q ^ (n + 1)) = _
    rw [TauCeti.tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul hq, hP2_eq]
  have h36 : P₃ = (∏' k : ℕ, (1 - q ^ (6 * k + 3))) * P₆ := by
    rw [hP3_eq, TauCeti.tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul hq3, hP6_eq]
    congr 1
    exact tprod_congr fun k ↦ by rw [← pow_mul]; ring_nf
  have hsplit := tprod_one_sub_pow_odd_split hq
  change tMod τ = q * (P₁ ^ (12 : ℤ) * (P₂ ^ (-12 : ℤ) * (P₃ ^ (-12 : ℤ) * P₆ ^ (12 : ℤ))))
    at heta
  rw [heta, h12, hsplit, h36]
  simp only [show (12 : ℤ) = (12 : ℕ) from rfl, zpow_natCast, _root_.zpow_neg, mul_pow]
  have hP2_ne : P₂ ^ 12 ≠ 0 := pow_ne_zero 12 <| by
    rw [hP2_eq]
    exact TauCeti.tprod_one_sub_pow_ne_zero
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide : (2 : ℕ) ≠ 0))
  have hP6_ne : P₆ ^ 12 ≠ 0 := pow_ne_zero 12 <| by
    have h6eq : P₆ = ∏' n : ℕ, (1 - (q ^ 6) ^ (n + 1)) := tprod_congr fun n ↦ by rw [← pow_mul]
    rw [h6eq]
    exact TauCeti.tprod_one_sub_pow_ne_zero
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide : (6 : ℕ) ≠ 0))
  have h3_ne : (∏' k : ℕ, (1 - q ^ (6 * k + 3))) ^ 12 ≠ 0 := pow_ne_zero 12 <| by
    have heq : (∏' k : ℕ, (1 - q ^ (6 * k + 3))) = ∏' k : ℕ, (1 - (q ^ 3) ^ (2 * k + 1)) :=
      tprod_congr fun k ↦ by rw [← pow_mul]; ring_nf
    rw [heq]
    exact TauCeti.tprod_one_sub_pow_odd_ne_zero hq3
  rw [tProdQ_eq_mul_tprod hq, _root_.mul_inv]
  calc q * ((∏' k : ℕ, (1 - q ^ (6 * k + 1))) ^ 12 * (∏' k : ℕ, (1 - q ^ (6 * k + 3))) ^ 12 *
          (∏' k : ℕ, (1 - q ^ (6 * k + 5))) ^ 12 * P₂ ^ 12 *
        ((P₂ ^ 12)⁻¹ * (((∏' k : ℕ, (1 - q ^ (6 * k + 3))) ^ 12)⁻¹ * (P₆ ^ 12)⁻¹ * P₆ ^ 12)))
      = q * (∏' k : ℕ, (1 - q ^ (6 * k + 1))) ^ 12 * (∏' k : ℕ, (1 - q ^ (6 * k + 5))) ^ 12 *
          (P₂ ^ 12 * (P₂ ^ 12)⁻¹) * (P₆ ^ 12 * (P₆ ^ 12)⁻¹) *
          ((∏' k : ℕ, (1 - q ^ (6 * k + 3))) ^ 12 *
            ((∏' k : ℕ, (1 - q ^ (6 * k + 3))) ^ 12)⁻¹) := by
          ring
    _ = q * (∏' n : ℕ, (1 - q ^ (6 * n + 1))) ^ 12 * (∏' n : ℕ, (1 - q ^ (6 * n + 5))) ^ 12 := by
          rw [mul_inv_cancel₀ hP2_ne, mul_inv_cancel₀ hP6_ne, mul_inv_cancel₀ h3_ne,
            mul_one, mul_one, mul_one]

/-- `tProdQ` is complex differentiable on the open unit disc `Metric.ball 0 1`. -/
theorem differentiableOn_tProdQ : DifferentiableOn ℂ tProdQ (Metric.ball (0 : ℂ) 1) := by
  have hdiff_mul : ∀ (w : ℂ → ℂ), DifferentiableOn ℂ w (Metric.ball 0 1) →
      DifferentiableOn ℂ (fun q : ℂ ↦ ∏' n : ℕ, (1 - (q ^ 6) ^ (n + 1) * w q))
        (Metric.ball 0 1) := fun w hw ↦
    TauCeti.differentiableOn_tprod_one_sub_pow_mul Metric.isOpen_ball
      (differentiable_id.pow 6).differentiableOn
      (fun q hq ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hq
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide))
      hw
  have h1 : DifferentiableOn ℂ (fun q : ℂ ↦ ∏' n : ℕ, (1 - q ^ (6 * n + 1)))
      (Metric.ball (0 : ℂ) 1) := by
    refine ((differentiable_const 1 |>.sub differentiable_id).differentiableOn.mul
      (hdiff_mul id differentiable_id.differentiableOn)).congr fun q hq ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hq
    simpa using tprod_one_sub_pow_six_add_split hq 1
  have h5 : DifferentiableOn ℂ (fun q : ℂ ↦ ∏' n : ℕ, (1 - q ^ (6 * n + 5)))
      (Metric.ball (0 : ℂ) 1) := by
    refine ((differentiable_const 1 |>.sub (differentiable_id.pow 5)).differentiableOn.mul
      (hdiff_mul (fun q ↦ q ^ 5) (differentiable_id.pow 5).differentiableOn)).congr
        fun q hq ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hq
    exact tprod_one_sub_pow_six_add_split hq 5
  exact ((differentiable_id.differentiableOn.mul (h1.pow 12)).mul (h5.pow 12)).congr fun q hq ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hq
    exact tProdQ_eq_mul_tprod hq

/-- Conjugation symmetry of `tProdQ`: `tProdQ (star q) = star (tProdQ q)` on `‖q‖ < 1`. -/
theorem tProdQ_conj {q : ℂ} (hq : ‖q‖ < 1) :
    tProdQ (starRingEnd ℂ q) = starRingEnd ℂ (tProdQ q) := by
  have hm : Multipliable fun n : ℕ ↦ (1 - q ^ (6 * n + 1)) ^ 12 * (1 - q ^ (6 * n + 5)) ^ 12 :=
    ((multipliable_one_sub_pow_six_add hq 1).pow 12).mul
      ((multipliable_one_sub_pow_six_add hq 5).pow 12)
  have hprod : HasProd (fun n : ℕ ↦
      starRingEnd ℂ ((1 - q ^ (6 * n + 1)) ^ 12 * (1 - q ^ (6 * n + 5)) ^ 12))
      (starRingEnd ℂ (∏' n : ℕ, ((1 - q ^ (6 * n + 1)) ^ 12 * (1 - q ^ (6 * n + 5)) ^ 12))) :=
    hm.hasProd.map (starRingEnd ℂ) Complex.continuous_conj
  rw [tProdQ_apply, tProdQ_apply, map_mul, ← hprod.tprod_eq]
  congr 1
  refine tprod_congr fun n ↦ ?_
  simp only [map_mul, map_pow, map_sub, map_one]

/-- Real positivity on `(0, 1)`: for real `0 < q < 1`, `tProdQ q` is real and lies in `(0, 1)`. -/
theorem tProdQ_ofReal_mem_Ioo {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    tProdQ (q : ℂ) = ((tProdQ (q : ℂ)).re : ℂ) ∧
      0 < (tProdQ (q : ℂ)).re ∧ (tProdQ (q : ℂ)).re < 1 := by
  have hqc : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have hqr : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; exact hq1
  have hconj : starRingEnd ℂ (tProdQ (q : ℂ)) = tProdQ (q : ℂ) := by
    rw [← tProdQ_conj hqc, Complex.conj_ofReal]
  have him : (tProdQ (q : ℂ)).im = 0 := Complex.conj_eq_iff_im.mp hconj
  have hreal : tProdQ (q : ℂ) = ((tProdQ (q : ℂ)).re : ℂ) := Complex.ext rfl him
  let f : ℕ → ℝ := fun n ↦ (1 - q ^ (6 * n + 1)) ^ 12 * (1 - q ^ (6 * n + 5)) ^ 12
  have hf_mem : ∀ n : ℕ, 0 < f n ∧ f n < 1 := fun n ↦ by
    have hq1_pow : q ^ (6 * n + 1) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
    have hq5_pow : q ^ (6 * n + 5) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
    have hq1_pos : 0 < q ^ (6 * n + 1) := pow_pos hq0 _
    have hq5_pos : 0 < q ^ (6 * n + 5) := pow_pos hq0 _
    refine ⟨mul_pos (pow_pos (sub_pos.mpr hq1_pow) 12) (pow_pos (sub_pos.mpr hq5_pow) 12), ?_⟩
    have ha : (1 - q ^ (6 * n + 1)) ^ 12 < 1 :=
      pow_lt_one₀ (sub_nonneg.mpr hq1_pow.le) (sub_lt_self 1 hq1_pos) (by decide)
    have hb : (1 - q ^ (6 * n + 5)) ^ 12 ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr hq5_pow.le) (sub_le_self 1 hq5_pos.le)
    calc (1 - q ^ (6 * n + 1)) ^ 12 * (1 - q ^ (6 * n + 5)) ^ 12
        ≤ (1 - q ^ (6 * n + 1)) ^ 12 * 1 :=
          mul_le_mul_of_nonneg_left hb (pow_nonneg (sub_nonneg.mpr hq1_pow.le) 12)
      _ < 1 := by simpa using ha
  have hm_r : Multipliable f :=
    ((multipliable_one_sub_pow_six_add hqr 1).pow 12).mul
      ((multipliable_one_sub_pow_six_add hqr 5).pow 12)
  have hprod_eq : (∏' n : ℕ, (f n : ℂ)) = ((∏' n : ℕ, f n : ℝ) : ℂ) := by
    have hp := hm_r.hasProd.map Complex.ofRealHom Complex.continuous_ofReal
    simpa using hp.tprod_eq
  have hre : (tProdQ (q : ℂ)).re = q * ∏' n : ℕ, f n := by
    have hval : tProdQ (q : ℂ) = ((q * ∏' n : ℕ, f n : ℝ) : ℂ) := by
      rw [tProdQ_apply, Complex.ofReal_mul, ← hprod_eq]
      congr 1; exact tprod_congr fun n ↦ by simp [f]
    exact congrArg Complex.re hval
  have hle1 : ∏' n : ℕ, f n ≤ 1 :=
    le_of_tendsto hm_r.hasProd.tendsto_prod_nat (Eventually.of_forall fun N ↦
      Finset.prod_le_one₀ (fun n _ ↦ (hf_mem n).1.le) (fun n _ ↦ (hf_mem n).2.le))
  have hge0 : 0 ≤ ∏' n : ℕ, f n :=
    ge_of_tendsto hm_r.hasProd.tendsto_prod_nat (Eventually.of_forall fun N ↦
      Finset.prod_nonneg fun n _ ↦ (hf_mem n).1.le)
  have hne0 : ∏' n : ℕ, f n ≠ 0 := fun h0 ↦ by
    have hcz : tProdQ (q : ℂ) = 0 := by
      rw [hreal, hre, h0, mul_zero, Complex.ofReal_zero]
    exact tProdQ_ne_zero (Complex.ofReal_ne_zero.mpr hq0.ne') hqc hcz
  have hpos : 0 < ∏' n : ℕ, f n := lt_of_le_of_ne hge0 hne0.symm
  refine ⟨hreal, ?_, ?_⟩
  · rw [hre]; exact mul_pos hq0 hpos
  · rw [hre]; exact lt_of_le_of_lt (mul_le_of_le_one_right hq0.le hle1) hq1

/-- The integral power series `t(q) ∈ qℤ[[q]]` of `tMod`. -/
def tSeriesZ : PowerSeries ℤ := ModularForm.etaQuotientSeries tExp 6 1

/-- Definitional equality for `tSeriesZ`. -/
theorem tSeriesZ_def : tSeriesZ = ModularForm.etaQuotientSeries tExp 6 1 := by rw [tSeriesZ]

/-- The constant coefficient of `tSeriesZ` is `0`. -/
@[simp]
theorem coeff_zero_tSeriesZ : tSeriesZ.coeff 0 = 0 := by
  rw [tSeriesZ_def]
  exact ModularForm.coeff_etaQuotientSeries_of_lt tExp 6 (by decide)

/-- The linear coefficient of `tSeriesZ` is `1`. -/
@[simp]
theorem coeff_one_tSeriesZ : tSeriesZ.coeff 1 = 1 := by
  rw [tSeriesZ_def]
  exact ModularForm.coeff_etaQuotientSeries_self tExp 6 1

/-- `tSeriesZ` packaged as an element of `TauCeti.FormalCoordinate ℤ`. -/
def tFormalCoordZ : TauCeti.FormalCoordinate ℤ where
  toPowerSeries := tSeriesZ
  constantCoeff_toPowerSeries := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_tSeriesZ]
  isUnit_coeff_one := by
    rw [coeff_one_tSeriesZ]
    exact isUnit_one

/-- `toPowerSeries` of `tFormalCoordZ` equals `tSeriesZ`. -/
@[simp]
theorem toPowerSeries_tFormalCoordZ : tFormalCoordZ.toPowerSeries = tSeriesZ := (rfl)

/-- Exact width-$1$ `q`-expansion of `tMod` in terms of `tSeriesZ`. -/
theorem qExpansion_tMod_eq :
    UpperHalfPlane.qExpansion 1 tMod = tSeriesZ.map (Int.castRingHom ℂ) := by
  have hfun : tMod = ModularForm.etaQuotient tExp 6 := funext tMod_def
  rw [hfun, tSeriesZ_def]
  exact ModularForm.etaQuotient_qExpansion_eq tExp_sum_mul

/-- `tMod` is `1`-periodic as a function on `ℂ`. -/
theorem tMod_periodic : Function.Periodic (tMod ∘ UpperHalfPlane.ofComplex) 1 := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  rw [show (1 : ℝ) +ᵥ τ = ModularGroup.T • τ from (UpperHalfPlane.modular_T_smul τ).symm]
  exact tMod_smul_Gamma0_six (by rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]; decide) τ

/-- `tMod τ → 0` as `im τ → ∞`, so `tMod` is bounded at `∞`. -/
theorem tMod_tendsto_atImInfty_zero : Tendsto tMod atImInfty (𝓝 0) := by
  have heq : tMod = fun τ : ℍ ↦ tProdQ (Function.Periodic.qParam 1 τ) := funext tMod_eq_tProdQ
  rw [heq]
  have hcont : ContinuousAt tProdQ 0 :=
    (differentiableOn_tProdQ.differentiableAt (Metric.ball_mem_nhds 0 one_pos)).continuousAt
  have hlim : Tendsto (fun τ : ℍ ↦ tProdQ (Function.Periodic.qParam 1 τ)) atImInfty
      (𝓝 (tProdQ 0)) :=
    hcont.tendsto.comp
      ((TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty one_pos).mono_right nhdsWithin_le_nhds)
  rwa [tProdQ_zero] at hlim

/-- `tMod` is bounded at `∞`. -/
theorem tMod_isBoundedAtImInfty : IsBoundedAtImInfty tMod :=
  (show IsZeroAtImInfty tMod from tMod_tendsto_atImInfty_zero).isBoundedAtImInfty

/-- `UpperHalfPlane.cuspFunction 1 tMod` agrees with `tProdQ` on `Metric.ball 0 1`. -/
theorem cuspFunction_tMod_eqOn :
    Set.EqOn (UpperHalfPlane.cuspFunction 1 tMod) tProdQ (Metric.ball (0 : ℂ) 1) := by
  intro q hq
  by_cases hq0 : q = 0
  · subst hq0
    rw [tProdQ_zero, UpperHalfPlane.cuspFunction_apply_zero one_pos
      (UpperHalfPlane.analyticAt_cuspFunction_zero one_pos tMod_periodic tMod_mdifferentiable
        tMod_isBoundedAtImInfty) tMod_periodic]
    exact (show IsZeroAtImInfty tMod from tMod_tendsto_atImInfty_zero).valueAtInfty_eq_zero
  · rw [Metric.mem_ball, dist_zero_right] at hq
    have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0
    let τ : ℍ := ⟨Function.Periodic.invQParam 1 q, him⟩
    have hq_inv : Function.Periodic.qParam 1 τ = q :=
      Function.Periodic.qParam_right_inv one_ne_zero hq0
    have hcusp : UpperHalfPlane.cuspFunction 1 tMod q = tMod τ := by
      simp only [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero 1 _ hq0,
        Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos him]
      rfl
    rw [hcusp, tMod_eq_tProdQ, hq_inv]

/-- `tProdQ` has power series `tSeriesZ` on the open unit disc `Metric.ball 0 1`. -/
theorem hasFPowerSeriesOnBall_tProdQ :
    HasFPowerSeriesOnBall tProdQ
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (tSeriesZ.coeff n : ℂ)) 0 1 := by
  have han : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 tMod) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos tMod_periodic tMod_mdifferentiable
      tMod_isBoundedAtImInfty
  have hsum : ∀ τ : ℍ, HasSum (fun m : ℕ ↦
      ((UpperHalfPlane.qExpansion 1 tMod).coeff m : ℂ) • Function.Periodic.qParam 1 τ ^ m)
      (tMod τ) :=
    UpperHalfPlane.hasSum_qExpansion one_pos tMod_periodic tMod_mdifferentiable
      tMod_isBoundedAtImInfty
  have hfps := UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum
  have heball : ∀ y ∈ Metric.eball (0 : ℂ) 1,
      UpperHalfPlane.cuspFunction 1 tMod y = tProdQ y := fun y hy ↦ by
    apply cuspFunction_tMod_eqOn
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_eball, edist_zero_right] at hy
    exact ENNReal.ofReal_lt_one.mp (by simpa [edist_dist] using hy)
  have hs : (FormalMultilinearSeries.ofScalars ℂ fun n ↦
      (UpperHalfPlane.qExpansion 1 tMod).coeff n) =
      FormalMultilinearSeries.ofScalars ℂ fun n ↦ (tSeriesZ.coeff n : ℂ) := by
    congr 1; ext n
    rw [qExpansion_tMod_eq, PowerSeries.coeff_map, Int.coe_castRingHom]
  have hfps' : HasFPowerSeriesOnBall tProdQ
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ ((UpperHalfPlane.qExpansion 1 tMod).coeff n : ℂ))
      0 1 := by
    refine ⟨hfps.r_le, hfps.r_pos, fun {y} hy ↦ ?_⟩
    have hy' : y ∈ Metric.eball (0 : ℂ) 1 := by simpa [Metric.mem_eball, add_zero] using hy
    have hs1 := hfps.hasSum hy
    rw [zero_add, heball y hy'] at hs1
    simpa only [zero_add] using hs1
  rwa [← hs]

/-- Power-series convergence `∑' n, (tSeriesZ.coeff n : ℂ) * q^n = tProdQ q` on `‖q‖ < 1`. -/
theorem hasSum_tProdQ {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (tSeriesZ.coeff n : ℂ) * q ^ n) (tProdQ q) := by
  have hy : q ∈ Metric.eball (0 : ℂ) 1 := by
    simpa [Metric.mem_eball, edist_dist, dist_zero_right] using ENNReal.ofReal_lt_one.mpr hq
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
    hasFPowerSeriesOnBall_tProdQ.hasSum (by simpa using hy)

/-- The real power series `tSeriesZ.map (Int.castRingHom ℝ)` has radius of convergence `≥ 1`. -/
theorem one_le_radius_tSeriesZ :
    1 ≤ PowerSeries.radius (PowerSeries.map (Int.castRingHom ℝ) tSeriesZ) := by
  have hradC : 1 ≤ PowerSeries.radius (PowerSeries.map (Int.castRingHom ℂ) tSeriesZ) := by
    rw [PowerSeries.radius_eq_radius_ofScalars ℂ]
    convert hasFPowerSeriesOnBall_tProdQ.r_le using 2
    ext n
    simp [PowerSeries.coeff_map]
  have hmapR : PowerSeries.map (Int.castRingHom ℂ) tSeriesZ =
      PowerSeries.map Complex.ofRealHom (PowerSeries.map (Int.castRingHom ℝ) tSeriesZ) := by
    ext n; simp
  rw [hmapR, PowerSeries.radius_map _ (fun x ↦ Complex.norm_real x)] at hradC
  exact hradC

end Papers.arxiv_2607_17123
