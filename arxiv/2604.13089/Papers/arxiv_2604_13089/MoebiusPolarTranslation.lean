module

public import Papers.arxiv_2604_13089.ModelExtension

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm

/-!
# First-Order Polar Möbius Translations on Nonstandard Hyperbolic Planes

This module formalizes the first-order polar coordinate representation of hyperbolic translations
used in Section 6.1 of Alexander Shnirelman's paper *On the Structure of Asymptotic Space of the
Lobachevsky Plane* (`arXiv:2604.13089v1`, `main.tex:715–720`):
- **Polar coordinate relation (`MoebiusPolarTranslationRel`)**: expresses the Poincaré unit-disk
  Möbius translation $w = (z + a)/(1 + \bar{a} z)$ in polar coordinates $(\rho, \varphi)$ as an
  $\mathcal{L}$-definable formula `moebiusPolarFormula`.
- **Transfer of existence, uniqueness, surjectivity, and distance comparison**: proves these
  properties on $\mathbb{R}$ via `TauCeti.PoincareDisc.isometry_unitDiscMoebius` and transfers
  them via `nonstandardRealLanguage.ElementarilyEquivalent ℝ K` to any nonstandard model $K$
  elementarily equivalent to $\mathbb{R}$.

## Main declarations

- `Papers.«arxiv-2604.13089».MoebiusPolarTranslationRel`: polar coordinate relation for Poincaré
  disk translations $w = (z + a)/(1 + \bar{a} z)$ (`main.tex:715–717`).
- `Papers.«arxiv-2604.13089».moebiusPolarTranslationRel_exists_unique`: unique existence of
  $(\rho', \varphi')$ in any nonstandard model elementarily equivalent to $\mathbb{R}$.
- `Papers.«arxiv-2604.13089».moebiusPolarTranslationRel_surjective`: surjectivity of polar
  translations onto normalized polar coordinates.
- `Papers.«arxiv-2604.13089».moebiusPolarTranslationRel_dist_bounds`: multiplicative comparison of
  the distance kernel under polar translations.

## Source correspondence

- `main.tex`, Section 6.1 (`main.tex:715–720`, used in Theorem 6.1).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace Papers.arxiv_2604_13089

section MoebiusPolar

/-- Standard real instance of `NonstandardRealExt ℝ` used to formulate elementary transfer
from $\mathbb{R}$ to nonstandard models $K$. -/
@[instance_reducible]
noncomputable def realNonstandardRealExt : NonstandardRealExt ℝ where
  toReal := OrderRingHom.id ℝ
  starExp := Real.exp
  starLog := Real.log
  starCos := Real.cos
  starCosh := Real.cosh
  starSinh := Real.sinh
  starExp_toReal _ := rfl
  starLog_toReal _ := rfl
  starCos_toReal _ := rfl
  starExp_pos := Real.exp_pos
  starExp_add := Real.exp_add
  starExp_neg := Real.exp_neg
  starExp_zero := Real.exp_zero
  starExp_strictMono := Real.exp_strictMono
  starLog_starExp := Real.log_exp
  starExp_starLog := Real.exp_log
  starLog_mul hx hy := Real.log_mul hx.ne' hy.ne'
  starLog_inv := Real.log_inv
  starLog_one := Real.log_one
  starLog_le_starLog hx hxy := Real.log_le_log hx hxy
  starCos_zero := Real.cos_zero
  starCos_le_one := Real.cos_le_one
  neg_one_le_starCos := Real.neg_one_le_cos
  starCos_neg := Real.cos_neg
  starCos_sub_starCos_le := Real.abs_cos_sub_cos_le
  one_sub_sq_div_two_le_starCos _ := Real.one_sub_sq_div_two_le_cos
  quarter_sq_le_one_sub_starCos h0 h1 := quarter_sq_le_one_sub_cos_real h0 h1
  starCos_sub_two_pi_mul_int x k := by
    change Real.cos (x - (k : ℝ) * (2 * Real.pi)) = Real.cos x
    have h := Real.cos_sub_int_mul_two_pi x k
    convert h using 2
  starCosh_eq := Real.cosh_eq
  starSinh_eq := Real.sinh_eq

attribute [local instance] realNonstandardRealExt nonstandardRealStructure

universe u

variable (K : Type u) [LinearOrder K] [Field K] [IsOrderedRing K] [NonstandardRealExt K]

/-- Polar coordinate relation $(\rho', \varphi') = T_{(\rho_0, \varphi_0)}(\rho, \varphi)$
defined by the Poincaré unit-disk Möbius translation $w = (z + a) / (1 + \bar{a} z)$ where
$a = \tanh(\rho_0 / 2) e^{i\varphi_0}$ and $z = \tanh(\rho / 2) e^{i\varphi}$ (`main.tex:715–717`).
-/
def MoebiusPolarTranslationRel (ρ₀ φ₀ ρ φ ρ' φ' : K) : Prop :=
  0 ≤ ρ' ∧
  0 ≤ φ' ∧
  φ' < NonstandardRealExt.toReal (2 * Real.pi) ∧
  (ρ' = 0 → φ' = 0) ∧
  let t₀ := (NonstandardRealExt.starExp ρ₀ - 1) / (NonstandardRealExt.starExp ρ₀ + 1)
  let t := (NonstandardRealExt.starExp ρ - 1) / (NonstandardRealExt.starExp ρ + 1)
  let t' := (NonstandardRealExt.starExp ρ' - 1) / (NonstandardRealExt.starExp ρ' + 1)
  let x₀ := t₀ * NonstandardRealExt.starCos φ₀
  let y₀ := t₀ * NonstandardRealExt.starCos (φ₀ - NonstandardRealExt.toReal (Real.pi / 2))
  let x := t * NonstandardRealExt.starCos φ
  let y := t * NonstandardRealExt.starCos (φ - NonstandardRealExt.toReal (Real.pi / 2))
  let x' := t' * NonstandardRealExt.starCos φ'
  let y' := t' * NonstandardRealExt.starCos (φ' - NonstandardRealExt.toReal (Real.pi / 2))
  let dx := 1 + x₀ * x + y₀ * y
  let dy := x₀ * y - y₀ * x
  let d := dx ^ 2 + dy ^ 2
  d ≠ 0 ∧
  x' * d = (x + x₀) * dx + (y + y₀) * dy ∧
  y' * d = (y + y₀) * dx - (x + x₀) * dy

/-- Polar translation sends the origin $(0, 0)$ to $(\rho_0, \varphi_0)$ (with $\varphi_0$
normalized to $0$ when $\rho_0 = 0$). -/
theorem moebiusPolarTranslationRel_origin (ρ₀ φ₀ : K) (hρ₀ : 0 ≤ ρ₀)
    (hφ₀_nn : 0 ≤ φ₀) (hφ₀_lt : φ₀ < NonstandardRealExt.toReal (2 * Real.pi)) :
    MoebiusPolarTranslationRel K ρ₀ φ₀ 0 0 ρ₀ (if ρ₀ = 0 then 0 else φ₀) := by
  by_cases hρ₀0 : ρ₀ = 0
  · rw [ite_eq_left hρ₀0]
    refine ⟨hρ₀0.ge, le_rfl, two_pi_toReal_pos K, fun _ ↦ rfl, ?_⟩
    dsimp [MoebiusPolarTranslationRel]
    simp [hρ₀0, NonstandardRealExt.starExp_zero]
  · rw [ite_eq_right hρ₀0]
    refine ⟨hρ₀, hφ₀_nn, hφ₀_lt, fun h ↦ absurd h hρ₀0, ?_⟩
    dsimp [MoebiusPolarTranslationRel]
    simp [NonstandardRealExt.starExp_zero]

private lemma tanh_half_eq_exp_sub_div_add (ρ : ℝ) :
    Real.tanh (ρ / 2) = (Real.exp ρ - 1) / (Real.exp ρ + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  rw [div_div_div_cancel_right₀ (two_ne_zero (α := ℝ))]
  have h1 : Real.exp (ρ / 2) * Real.exp (ρ / 2) = Real.exp ρ := by
    rw [← Real.exp_add, add_halves]
  have h2 : Real.exp (-(ρ / 2)) * Real.exp (ρ / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos : 0 < Real.exp ρ + 1 := by positivity
  have hden : Real.exp (ρ / 2) + Real.exp (-(ρ / 2)) ≠ 0 := by positivity
  rw [div_eq_div_iff hden hpos.ne']
  calc
    (Real.exp (ρ / 2) - Real.exp (-(ρ / 2))) * (Real.exp ρ + 1)
      = (Real.exp (ρ / 2) - Real.exp (-(ρ / 2))) *
          (Real.exp (ρ / 2) * Real.exp (ρ / 2) + 1) := by rw [← h1]
    _ = Real.exp (ρ / 2) ^ 3 + Real.exp (ρ / 2) -
          (Real.exp (-(ρ / 2)) * Real.exp (ρ / 2)) * Real.exp (ρ / 2) -
          Real.exp (-(ρ / 2)) := by ring
    _ = Real.exp (ρ / 2) ^ 3 + Real.exp (ρ / 2) *
          (Real.exp (-(ρ / 2)) * Real.exp (ρ / 2)) -
          Real.exp (ρ / 2) - Real.exp (-(ρ / 2)) := by rw [h2]; ring
    _ = (Real.exp (ρ / 2) * Real.exp (ρ / 2) - 1) *
          (Real.exp (ρ / 2) + Real.exp (-(ρ / 2))) := by ring
    _ = (Real.exp ρ - 1) * (Real.exp (ρ / 2) + Real.exp (-(ρ / 2))) := by rw [h1]

private lemma complex_polar_re_im {z : ℂ} {ρ φ : ℝ}
    (hz : z = (Real.tanh (ρ / 2) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) :
    z.re = Real.tanh (ρ / 2) * Real.cos φ ∧
    z.im = Real.tanh (ρ / 2) * Real.cos (φ - Real.pi / 2) := by
  rw [hz]
  refine ⟨?_, ?_⟩
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
    ring
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
      Real.cos_sub_pi_div_two]
    ring

private lemma complex_cross_to_moebiusPolarTranslationRel
    {ρ₀ φ₀ ρ φ ρ' φ' : ℝ} {a z w : Complex.UnitDisc}
    (hρ'0 : ρ' = 0 → φ' = 0)
    (ha_val : (a : ℂ) = (Real.tanh (ρ₀ / 2) : ℂ) * Complex.exp ((φ₀ : ℂ) * Complex.I))
    (hz_val : (z : ℂ) = (Real.tanh (ρ / 2) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
    (hw_val : (w : ℂ) = (Real.tanh (ρ' / 2) : ℂ) * Complex.exp ((φ' : ℂ) * Complex.I))
    (hw_eq : (w : ℂ) = ((z : ℂ) + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * (z : ℂ))) :
    (ρ' = 0 → φ' = 0) ∧
    let t₀ := (Real.exp ρ₀ - 1) / (Real.exp ρ₀ + 1)
    let t := (Real.exp ρ - 1) / (Real.exp ρ + 1)
    let t' := (Real.exp ρ' - 1) / (Real.exp ρ' + 1)
    let x₀ := t₀ * Real.cos φ₀
    let y₀ := t₀ * Real.cos (φ₀ - Real.pi / 2)
    let x := t * Real.cos φ
    let y := t * Real.cos (φ - Real.pi / 2)
    let x' := t' * Real.cos φ'
    let y' := t' * Real.cos (φ' - Real.pi / 2)
    let dx := 1 + x₀ * x + y₀ * y
    let dy := x₀ * y - y₀ * x
    let d := dx ^ 2 + dy ^ 2
    d ≠ 0 ∧
    x' * d = (x + x₀) * dx + (y + y₀) * dy ∧
    y' * d = (y + y₀) * dx - (x + x₀) * dy := by
  refine ⟨hρ'0, ?_⟩
  have ⟨ha_re, ha_im⟩ := complex_polar_re_im ha_val
  have ⟨hz_re, hz_im⟩ := complex_polar_re_im hz_val
  have ⟨hw_re, hw_im⟩ := complex_polar_re_im hw_val
  have ht₀ : (Real.exp ρ₀ - 1) / (Real.exp ρ₀ + 1) = Real.tanh (ρ₀ / 2) :=
    (tanh_half_eq_exp_sub_div_add ρ₀).symm
  have ht : (Real.exp ρ - 1) / (Real.exp ρ + 1) = Real.tanh (ρ / 2) :=
    (tanh_half_eq_exp_sub_div_add ρ).symm
  have ht' : (Real.exp ρ' - 1) / (Real.exp ρ' + 1) = Real.tanh (ρ' / 2) :=
    (tanh_half_eq_exp_sub_div_add ρ').symm
  have hden_ne : (1 + starRingEnd ℂ (a : ℂ) * (z : ℂ)) ≠ 0 := by
    intro h0
    have hnorm : ‖starRingEnd ℂ (a : ℂ) * (z : ℂ)‖ = 1 := by
      have : starRingEnd ℂ (a : ℂ) * (z : ℂ) = -1 := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg, norm_one]
    rw [norm_mul, Complex.norm_conj] at hnorm
    have ha_lt := Complex.UnitDisc.norm_lt_one a
    have hz_lt := Complex.UnitDisc.norm_lt_one z
    nlinarith [norm_nonneg (a : ℂ), norm_nonneg (z : ℂ)]
  have hcross : (w : ℂ) * (1 + starRingEnd ℂ (a : ℂ) * (z : ℂ)) = (z : ℂ) + (a : ℂ) := by
    rw [hw_eq]
    exact div_mul_cancel₀ _ hden_ne
  dsimp only
  rw [ht₀, ht, ht', ← ha_re, ← ha_im, ← hz_re, ← hz_im, ← hw_re, ← hw_im]
  have hden_re : (1 + starRingEnd ℂ (a : ℂ) * (z : ℂ)).re =
      1 + (a : ℂ).re * (z : ℂ).re + (a : ℂ).im * (z : ℂ).im := by
    simp [Complex.add_re, Complex.mul_re]; ring
  have hden_im : (1 + starRingEnd ℂ (a : ℂ) * (z : ℂ)).im =
      (a : ℂ).re * (z : ℂ).im - (a : ℂ).im * (z : ℂ).re := by
    simp [Complex.add_im, Complex.mul_im]; ring
  have hd_pos : 0 < (1 + (a : ℂ).re * (z : ℂ).re + (a : ℂ).im * (z : ℂ).im) ^ 2 +
      ((a : ℂ).re * (z : ℂ).im - (a : ℂ).im * (z : ℂ).re) ^ 2 := by
    rw [← hden_re, ← hden_im, sq, sq, ← Complex.normSq_apply]
    exact Complex.normSq_pos.mpr hden_ne
  have hre_cross := congrArg Complex.re hcross
  have him_cross := congrArg Complex.im hcross
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    hden_re, hden_im] at hre_cross him_cross
  refine ⟨hd_pos.ne', ?_, ?_⟩
  · linear_combination
      (1 + (a : ℂ).re * (z : ℂ).re + (a : ℂ).im * (z : ℂ).im) * hre_cross +
      ((a : ℂ).re * (z : ℂ).im - (a : ℂ).im * (z : ℂ).re) * him_cross
  · linear_combination
      (1 + (a : ℂ).re * (z : ℂ).re + (a : ℂ).im * (z : ℂ).im) * him_cross -
      ((a : ℂ).re * (z : ℂ).im - (a : ℂ).im * (z : ℂ).re) * hre_cross

private lemma moebiusPolarTranslationRel_real_exists_unique :
    ∀ (ρ₀ φ₀ ρ φ : ℝ),
      0 ≤ ρ₀ → 0 ≤ φ₀ → φ₀ < 2 * Real.pi →
      0 ≤ ρ → 0 ≤ φ → φ < 2 * Real.pi →
      ∃! p : ℝ × ℝ, MoebiusPolarTranslationRel ℝ ρ₀ φ₀ ρ φ p.1 p.2 := by
  intro ρ₀ φ₀ ρ φ hρ₀ hφ₀_nn hφ₀_lt hρ hφ_nn hφ_lt
  let a : Complex.UnitDisc := TauCeti.PoincareDisc.toUnitDisc (poincarePolarPoint ρ₀ φ₀)
  let z : Complex.UnitDisc := TauCeti.PoincareDisc.toUnitDisc (poincarePolarPoint ρ φ)
  let w : Complex.UnitDisc := TauCeti.unitDiscMoebius (-a) z
  let ρ' : ℝ := 2 * Real.artanh ‖(w : ℂ)‖
  have hρ'_nn : 0 ≤ ρ' := by
    dsimp [ρ']
    have h0 : 0 ≤ Real.artanh ‖(w : ℂ)‖ := Real.artanh_nonneg (norm_nonneg _)
    linarith
  let argW : ℝ := Complex.arg (w : ℂ)
  let φ' : ℝ :=
    if (w : ℂ) = 0 then 0
    else if 0 ≤ argW then argW else argW + 2 * Real.pi
  have hφ'_nn : 0 ≤ φ' := by
    dsimp [φ']
    split_ifs with hw0 harg
    · exact le_rfl
    · exact harg
    · linarith [Complex.neg_pi_lt_arg (w : ℂ)]
  have hφ'_lt : φ' < 2 * Real.pi := by
    dsimp [φ']
    split_ifs with hw0 harg
    · exact Real.two_pi_pos
    · linarith [Complex.arg_le_pi (w : ℂ), Real.pi_pos]
    · linarith
  have hw_polar : (w : ℂ) =
      (Real.tanh (ρ' / 2) : ℂ) * Complex.exp ((φ' : ℂ) * Complex.I) := by
    have hhalf : ρ' / 2 = Real.artanh ‖(w : ℂ)‖ := by dsimp [ρ']; ring
    rw [hhalf, Real.tanh_artanh ⟨by linarith [norm_nonneg (w : ℂ)], Complex.UnitDisc.norm_lt_one w⟩]
    by_cases hw0 : (w : ℂ) = 0
    · simp [hw0]
    · have hexp_eq : Complex.exp ((φ' : ℂ) * Complex.I) =
          Complex.exp ((argW : ℂ) * Complex.I) := by
        dsimp [φ']
        rw [ite_eq_right hw0]
        split_ifs with harg
        · rfl
        · push_cast
          rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [hexp_eq]
      exact (Complex.norm_mul_exp_arg_mul_I (w : ℂ)).symm
  have hrel_hold : MoebiusPolarTranslationRel ℝ ρ₀ φ₀ ρ φ ρ' φ' := by
    refine ⟨hρ'_nn, hφ'_nn, hφ'_lt, complex_cross_to_moebiusPolarTranslationRel
      (fun hρ'0 ↦ by
        have hw0 : (w : ℂ) = 0 := by rw [hw_polar, hρ'0]; simp
        dsimp [φ']; rw [ite_eq_left hw0])
      (coe_toUnitDisc_poincarePolarPoint ρ₀ φ₀)
      (coe_toUnitDisc_poincarePolarPoint ρ φ)
      hw_polar
      (by
        dsimp [w]
        rw [TauCeti.coe_unitDiscMoebius]
        dsimp [z, a]
        simp [sub_eq_add_neg])⟩
  clear_value a z w argW ρ' φ'
  refine ⟨⟨ρ', φ'⟩, hrel_hold, ?_⟩
  rintro ⟨ρ₂, φ₂⟩ ⟨hρ₂_nn, hφ₂_nn, hφ₂_lt, hρ₂0, hd_ne, hxw₂, hyw₂⟩
  dsimp only at hρ₂_nn hφ₂_nn hφ₂_lt hρ₂0
  change φ₂ < 2 * Real.pi at hφ₂_lt
  have hrel' := hrel_hold.2.2.2.2
  have hxw₁ := hrel'.2.1
  have hyw₁ := hrel'.2.2
  have hcos_eq :
      (Real.exp ρ₂ - 1) / (Real.exp ρ₂ + 1) * Real.cos φ₂ =
        (Real.exp ρ' - 1) / (Real.exp ρ' + 1) * Real.cos φ' :=
    mul_right_cancel₀ hd_ne (hxw₂.trans hxw₁.symm)
  have hsin_eq :
      (Real.exp ρ₂ - 1) / (Real.exp ρ₂ + 1) * Real.cos (φ₂ - Real.pi / 2) =
        (Real.exp ρ' - 1) / (Real.exp ρ' + 1) * Real.cos (φ' - Real.pi / 2) :=
    mul_right_cancel₀ hd_ne (hyw₂.trans hyw₁.symm)
  have hsq : ((Real.exp ρ₂ - 1) / (Real.exp ρ₂ + 1)) ^ 2 =
      ((Real.exp ρ' - 1) / (Real.exp ρ' + 1)) ^ 2 := by
    have hcs₂ := Real.cos_sq_add_sin_sq φ₂
    have hcs₁ := Real.cos_sq_add_sin_sq φ'
    rw [← Real.cos_sub_pi_div_two] at hcs₂ hcs₁
    calc
      ((Real.exp ρ₂ - 1) / (Real.exp ρ₂ + 1)) ^ 2
        = ((Real.exp ρ₂ - 1) / (Real.exp ρ₂ + 1) * Real.cos φ₂) ^ 2 +
          ((Real.exp ρ₂ - 1) / (Real.exp ρ₂ + 1) * Real.cos (φ₂ - Real.pi / 2)) ^ 2 := by
            linear_combination ((Real.exp ρ₂ - 1) / (Real.exp ρ₂ + 1)) ^ 2 * hcs₂.symm
      _ = ((Real.exp ρ' - 1) / (Real.exp ρ' + 1) * Real.cos φ') ^ 2 +
          ((Real.exp ρ' - 1) / (Real.exp ρ' + 1) * Real.cos (φ' - Real.pi / 2)) ^ 2 := by
            rw [hcos_eq, hsin_eq]
      _ = ((Real.exp ρ' - 1) / (Real.exp ρ' + 1)) ^ 2 := by
            linear_combination ((Real.exp ρ' - 1) / (Real.exp ρ' + 1)) ^ 2 * hcs₁
  have ht₂_nn : 0 ≤ (Real.exp ρ₂ - 1) / (Real.exp ρ₂ + 1) := by
    have : 1 ≤ Real.exp ρ₂ := Real.one_le_exp hρ₂_nn
    positivity
  have ht₁_nn : 0 ≤ (Real.exp ρ' - 1) / (Real.exp ρ' + 1) := by
    have : 1 ≤ Real.exp ρ' := Real.one_le_exp hρ'_nn
    positivity
  have ht_eq : (Real.exp ρ₂ - 1) / (Real.exp ρ₂ + 1) = (Real.exp ρ' - 1) / (Real.exp ρ' + 1) :=
    (sq_eq_sq₀ ht₂_nn ht₁_nn).mp hsq
  have hexp_eq : Real.exp ρ₂ = Real.exp ρ' := by
    have hp₂ : 0 < Real.exp ρ₂ + 1 := by positivity
    have hp₁ : 0 < Real.exp ρ' + 1 := by positivity
    rw [div_eq_div_iff hp₂.ne' hp₁.ne'] at ht_eq
    linarith
  have hρ_eq : ρ₂ = ρ' := Real.exp_injective hexp_eq
  subst hρ_eq
  ext
  · rfl
  · rcases eq_or_lt_of_le hρ₂_nn with h0 | hpos
    · rw [hρ₂0 h0.symm, hrel_hold.2.2.2.1 h0.symm]
    · have ht_pos : 0 < (Real.exp ρ₂ - 1) / (Real.exp ρ₂ + 1) := by
        have : 1 < Real.exp ρ₂ := Real.one_lt_exp_iff.mpr hpos
        positivity
      have hc_eq : Real.cos φ₂ = Real.cos φ' := mul_left_cancel₀ ht_pos.ne' hcos_eq
      have hs_eq : Real.sin φ₂ = Real.sin φ' := by
        rw [← Real.cos_sub_pi_div_two, ← Real.cos_sub_pi_div_two]
        exact mul_left_cancel₀ ht_pos.ne' hsin_eq
      have hsub_cos : Real.cos (φ₂ - φ') = 1 := by
        rw [Real.cos_sub, hc_eq, hs_eq]
        simpa only [sq] using Real.cos_sq_add_sin_sq φ'
      have hlt_hi : φ₂ - φ' < 2 * Real.pi := by linarith
      have hgt_lo : -(2 * Real.pi) < φ₂ - φ' := by linarith
      linarith [(Real.cos_eq_one_iff_of_lt_of_lt hgt_lo hlt_hi).mp hsub_cos]

private lemma moebiusPolarTranslationRel_real_surjective :
    ∀ (ρ₀ φ₀ ρ' φ' : ℝ),
      0 ≤ ρ₀ → 0 ≤ φ₀ → φ₀ < 2 * Real.pi →
      0 ≤ ρ' → 0 ≤ φ' → φ' < 2 * Real.pi → (ρ' = 0 → φ' = 0) →
      ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 < 2 * Real.pi ∧
        MoebiusPolarTranslationRel ℝ ρ₀ φ₀ p.1 p.2 ρ' φ' := by
  intro ρ₀ φ₀ ρ' φ' hρ₀ hφ₀_nn hφ₀_lt hρ' hφ'_nn hφ'_lt hρ'0
  let a : Complex.UnitDisc := TauCeti.PoincareDisc.toUnitDisc (poincarePolarPoint ρ₀ φ₀)
  let w : Complex.UnitDisc := TauCeti.PoincareDisc.toUnitDisc (poincarePolarPoint ρ' φ')
  let z : Complex.UnitDisc := TauCeti.unitDiscMoebius a w
  let ρ : ℝ := 2 * Real.artanh ‖(z : ℂ)‖
  have hρ_nn : 0 ≤ ρ := by
    dsimp [ρ]
    have h0 : 0 ≤ Real.artanh ‖(z : ℂ)‖ := Real.artanh_nonneg (norm_nonneg _)
    linarith
  let argZ : ℝ := Complex.arg (z : ℂ)
  let φ : ℝ :=
    if (z : ℂ) = 0 then 0
    else if 0 ≤ argZ then argZ else argZ + 2 * Real.pi
  have hφ_nn : 0 ≤ φ := by
    dsimp [φ]
    split_ifs with hz0 harg
    · exact le_rfl
    · exact harg
    · linarith [Complex.neg_pi_lt_arg (z : ℂ)]
  have hφ_lt : φ < 2 * Real.pi := by
    dsimp [φ]
    split_ifs with hz0 harg
    · exact Real.two_pi_pos
    · linarith [Complex.arg_le_pi (z : ℂ), Real.pi_pos]
    · linarith
  have hz_polar : (z : ℂ) =
      (Real.tanh (ρ / 2) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    have hhalf : ρ / 2 = Real.artanh ‖(z : ℂ)‖ := by dsimp [ρ]; ring
    rw [hhalf, Real.tanh_artanh ⟨by linarith [norm_nonneg (z : ℂ)], Complex.UnitDisc.norm_lt_one z⟩]
    by_cases hz0 : (z : ℂ) = 0
    · simp [hz0]
    · have hexp_eq : Complex.exp ((φ : ℂ) * Complex.I) =
          Complex.exp ((argZ : ℂ) * Complex.I) := by
        dsimp [φ]
        rw [ite_eq_right hz0]
        split_ifs with harg
        · rfl
        · push_cast
          rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [hexp_eq]
      exact (Complex.norm_mul_exp_arg_mul_I (z : ℂ)).symm
  have hw_eq : (w : ℂ) = ((z : ℂ) + (a : ℂ)) / (1 + starRingEnd ℂ (a : ℂ) * (z : ℂ)) := by
    have hz_def : (z : ℂ) = ((w : ℂ) - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * (w : ℂ)) := by
      dsimp [z]; exact TauCeti.coe_unitDiscMoebius a w
    have hden1 : (1 - starRingEnd ℂ (a : ℂ) * (w : ℂ)) ≠ 0 := by
      intro h0
      have hnorm : ‖starRingEnd ℂ (a : ℂ) * (w : ℂ)‖ = 1 := by
        have : starRingEnd ℂ (a : ℂ) * (w : ℂ) = 1 := (sub_eq_zero.mp h0).symm
        rw [this, norm_one]
      rw [norm_mul, Complex.norm_conj] at hnorm
      have ha_lt := Complex.UnitDisc.norm_lt_one a
      have hw_lt := Complex.UnitDisc.norm_lt_one w
      nlinarith [norm_nonneg (a : ℂ), norm_nonneg (w : ℂ)]
    have hden2 : (1 + starRingEnd ℂ (a : ℂ) * (z : ℂ)) ≠ 0 := by
      intro h0
      have hnorm : ‖starRingEnd ℂ (a : ℂ) * (z : ℂ)‖ = 1 := by
        have : starRingEnd ℂ (a : ℂ) * (z : ℂ) = -1 := eq_neg_of_add_eq_zero_right h0
        rw [this, norm_neg, norm_one]
      rw [norm_mul, Complex.norm_conj] at hnorm
      have ha_lt := Complex.UnitDisc.norm_lt_one a
      have hz_lt := Complex.UnitDisc.norm_lt_one z
      nlinarith [norm_nonneg (a : ℂ), norm_nonneg (z : ℂ)]
    have hz_mul : (z : ℂ) * (1 - starRingEnd ℂ (a : ℂ) * (w : ℂ)) = (w : ℂ) - (a : ℂ) := by
      rw [hz_def]; exact div_mul_cancel₀ _ hden1
    rw [eq_div_iff hden2]
    linear_combination -hz_mul
  have hrel_hold : MoebiusPolarTranslationRel ℝ ρ₀ φ₀ ρ φ ρ' φ' :=
    ⟨hρ', hφ'_nn, hφ'_lt, complex_cross_to_moebiusPolarTranslationRel hρ'0
      (coe_toUnitDisc_poincarePolarPoint ρ₀ φ₀)
      hz_polar
      (coe_toUnitDisc_poincarePolarPoint ρ' φ')
      hw_eq⟩
  exact ⟨⟨ρ, φ⟩, hρ_nn, hφ_nn, hφ_lt, hrel_hold⟩

private lemma exp_cosh_sandwich {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (θ : ℝ) :
    let F := Real.exp (a - b) + Real.exp (b - a) + (1 - Real.cos θ) * Real.exp (a + b)
    let C := 2 * Real.cosh (2 * dist (poincarePolarPoint a 0) (poincarePolarPoint b (-θ)))
    F ≤ 4 * C + 4 ∧ C ≤ F + 1 := by
  intro F C
  let c := 1 - Real.cos θ
  let S := Real.exp (a - b) + Real.exp (b - a)
  let P := Real.exp (a + b)
  let Q := Real.exp (-(a + b))
  have hC_formula : C = (1 - c / 2) * Real.cosh (a - b) * 2 + (c / 2) * Real.cosh (a + b) * 2 := by
    dsimp only [C, c]
    rw [cosh_two_mul_dist_poincarePolarPoint a 0 b (-θ)]
    simp only [zero_sub, Real.cos_neg]
    ring
  have hcosh_sub : 2 * Real.cosh (a - b) = S := by
    dsimp only [S]; rw [Real.cosh_eq, neg_sub]; ring
  have hcosh_add : 2 * Real.cosh (a + b) = P + Q := by
    dsimp only [P, Q]; rw [Real.cosh_eq]; ring
  have h2C_eq : 2 * C = (2 - c) * S + c * P + c * Q := by
    calc
      2 * C = (2 - c) * (2 * Real.cosh (a - b)) + c * (2 * Real.cosh (a + b)) := by
        rw [hC_formula]; ring
      _ = (2 - c) * S + c * (P + Q) := by rw [hcosh_sub, hcosh_add]
      _ = (2 - c) * S + c * P + c * Q := by ring
  have hS_pos : 0 < S := by positivity
  have hP_pos : 0 < P := by positivity
  have hQ_pos : 0 < Q := by positivity
  have hQ_le : Q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hc_nn : 0 ≤ c := sub_nonneg.mpr (Real.cos_le_one θ)
  have hc_le : c ≤ 2 := by dsimp [c]; linarith [Real.neg_one_le_cos θ]
  have hc2_nn : 0 ≤ 2 - c := by linarith
  have h2C_nn : 0 ≤ 2 * C := by
    rw [h2C_eq]
    have h1 : 0 ≤ (2 - c) * S := mul_nonneg hc2_nn hS_pos.le
    have h2 : 0 ≤ c * P := mul_nonneg hc_nn hP_pos.le
    have h3 : 0 ≤ c * Q := mul_nonneg hc_nn hQ_pos.le
    linarith
  have hcP_le : c * P ≤ 2 * C := by
    have h1 : 0 ≤ (2 - c) * S := mul_nonneg hc2_nn hS_pos.le
    have h3 : 0 ≤ c * Q := mul_nonneg hc_nn hQ_pos.le
    linarith [h2C_eq]
  have hS_le_P1 : S ≤ P + 1 := by
    dsimp only [S, P]
    rcases le_total a b with hab | hba
    · have h1 : Real.exp (a - b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h2 : Real.exp (b - a) ≤ Real.exp (a + b) := Real.exp_le_exp.mpr (by linarith)
      linarith
    · have h1 : Real.exp (b - a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h2 : Real.exp (a - b) ≤ Real.exp (a + b) := Real.exp_le_exp.mpr (by linarith)
      linarith
  have hF_lb : F ≤ 4 * C + 4 := by
    change S + c * P ≤ 4 * C + 4
    by_cases hc1 : c ≤ 1
    · have hS_le : S ≤ (2 - c) * S := le_mul_of_one_le_left hS_pos.le (by linarith)
      have h3 : 0 ≤ c * Q := mul_nonneg hc_nn hQ_pos.le
      linarith [h2C_eq, hcP_le, h2C_nn]
    · have h1c : 1 ≤ c := le_of_not_ge hc1
      have hP_le : P ≤ c * P := le_mul_of_one_le_left hP_pos.le h1c
      linarith [hcP_le, hS_le_P1, h2C_nn]
  have hC_ub : C ≤ F + 1 := by
    change C ≤ (S + c * P) + 1
    have h2S : (2 - c) * S ≤ 2 * S := mul_le_mul_of_nonneg_right (by linarith) hS_pos.le
    have hcQ1 : c * Q ≤ 2 * Q := mul_le_mul_of_nonneg_right hc_le hQ_pos.le
    have hcQ2 : 2 * Q ≤ 2 := by linarith
    have hcP_nn : 0 ≤ c * P := mul_nonneg hc_nn hP_pos.le
    linarith [h2C_eq]
  exact ⟨hF_lb, hC_ub⟩

private lemma moebiusPolarTranslationRel_real_toPoincare
    {ρ₀ φ₀ r θ r' θ' : ℝ}
    (hrel : MoebiusPolarTranslationRel ℝ ρ₀ φ₀ r θ r' θ') :
    poincarePolarPoint r' θ' =
      Complex.UnitDisc.toPoincare
        (TauCeti.unitDiscMoebius (-(TauCeti.PoincareDisc.toUnitDisc (poincarePolarPoint ρ₀ φ₀)))
          (TauCeti.PoincareDisc.toUnitDisc (poincarePolarPoint r θ))) := by
  rcases hrel with ⟨_, _, _, _, hd_ne, hxw, hyw⟩
  have hcoe : ∀ u v : Complex.UnitDisc, (u : ℂ) = (v : ℂ) → u = v := fun _ _ h ↦ Subtype.ext h
  apply TauCeti.PoincareDisc.toUnitDisc.injective
  rw [TauCeti.PoincareDisc.toUnitDisc_toPoincare]
  apply hcoe
  rw [TauCeti.coe_unitDiscMoebius]
  set a := TauCeti.PoincareDisc.toUnitDisc (poincarePolarPoint ρ₀ φ₀)
  set z := TauCeti.PoincareDisc.toUnitDisc (poincarePolarPoint r θ)
  set w' := TauCeti.PoincareDisc.toUnitDisc (poincarePolarPoint r' θ')
  have ⟨ha_re0, ha_im0⟩ := complex_polar_re_im (coe_toUnitDisc_poincarePolarPoint ρ₀ φ₀)
  have ⟨hz_re0, hz_im0⟩ := complex_polar_re_im (coe_toUnitDisc_poincarePolarPoint r θ)
  have ⟨hw'_re0, hw'_im0⟩ := complex_polar_re_im (coe_toUnitDisc_poincarePolarPoint r' θ')
  have ha_re : (a : ℂ).re = (Real.exp ρ₀ - 1) / (Real.exp ρ₀ + 1) * Real.cos φ₀ := by
    rw [← tanh_half_eq_exp_sub_div_add]; exact ha_re0
  have ha_im : (a : ℂ).im = (Real.exp ρ₀ - 1) / (Real.exp ρ₀ + 1) *
      Real.cos (φ₀ - Real.pi / 2) := by
    rw [← tanh_half_eq_exp_sub_div_add]; exact ha_im0
  have hz_re : (z : ℂ).re = (Real.exp r - 1) / (Real.exp r + 1) * Real.cos θ := by
    rw [← tanh_half_eq_exp_sub_div_add]; exact hz_re0
  have hz_im : (z : ℂ).im = (Real.exp r - 1) / (Real.exp r + 1) *
      Real.cos (θ - Real.pi / 2) := by
    rw [← tanh_half_eq_exp_sub_div_add]; exact hz_im0
  have hw'_re : (w' : ℂ).re = (Real.exp r' - 1) / (Real.exp r' + 1) * Real.cos θ' := by
    rw [← tanh_half_eq_exp_sub_div_add]; exact hw'_re0
  have hw'_im : (w' : ℂ).im = (Real.exp r' - 1) / (Real.exp r' + 1) *
      Real.cos (θ' - Real.pi / 2) := by
    rw [← tanh_half_eq_exp_sub_div_add]; exact hw'_im0
  have hden_ne : (1 - starRingEnd ℂ (-(a : ℂ)) * (z : ℂ)) ≠ 0 := by
    intro h0
    have hnorm : ‖starRingEnd ℂ (-(a : ℂ)) * (z : ℂ)‖ = 1 := by
      have : starRingEnd ℂ (-(a : ℂ)) * (z : ℂ) = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one]
    rw [norm_mul, Complex.norm_conj, norm_neg] at hnorm
    have ha_lt := Complex.UnitDisc.norm_lt_one a
    have hz_lt := Complex.UnitDisc.norm_lt_one z
    nlinarith [norm_nonneg (a : ℂ), norm_nonneg (z : ℂ)]
  dsimp only [NonstandardRealExt.starExp, NonstandardRealExt.starCos,
    NonstandardRealExt.toReal, realNonstandardRealExt, OrderRingHom.id_apply] at hd_ne hxw hyw
  simp only [Complex.UnitDisc.coe_neg, sub_neg_eq_add]
  rw [eq_div_iff hden_ne]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.one_re,
      Complex.one_im, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
      Complex.conj_im]
    have h1 : (w' : ℂ).re * (1 + (a : ℂ).re * (z : ℂ).re + (a : ℂ).im * (z : ℂ).im) -
        (w' : ℂ).im * ((a : ℂ).re * (z : ℂ).im - (a : ℂ).im * (z : ℂ).re) =
        (z : ℂ).re + (a : ℂ).re := by
      rw [hw'_re, hw'_im, ha_re, ha_im, hz_re, hz_im]
      apply mul_right_cancel₀ hd_ne
      linear_combination
        (1 + ((Real.exp ρ₀ - 1) / (Real.exp ρ₀ + 1) * Real.cos φ₀) *
          ((Real.exp r - 1) / (Real.exp r + 1) * Real.cos θ) +
          ((Real.exp ρ₀ - 1) / (Real.exp ρ₀ + 1) * Real.cos (φ₀ - Real.pi / 2)) *
          ((Real.exp r - 1) / (Real.exp r + 1) * Real.cos (θ - Real.pi / 2))) * hxw -
        (((Real.exp ρ₀ - 1) / (Real.exp ρ₀ + 1) * Real.cos φ₀) *
          ((Real.exp r - 1) / (Real.exp r + 1) * Real.cos (θ - Real.pi / 2)) -
          ((Real.exp ρ₀ - 1) / (Real.exp ρ₀ + 1) * Real.cos (φ₀ - Real.pi / 2)) *
          ((Real.exp r - 1) / (Real.exp r + 1) * Real.cos θ)) * hyw
    linear_combination h1
  · simp only [Complex.mul_im, Complex.mul_re, Complex.sub_im, Complex.sub_re, Complex.add_im,
      Complex.one_im, Complex.one_re, Complex.neg_im, Complex.neg_re, Complex.conj_re,
      Complex.conj_im]
    have h2 : (w' : ℂ).re * ((a : ℂ).re * (z : ℂ).im - (a : ℂ).im * (z : ℂ).re) +
        (w' : ℂ).im * (1 + (a : ℂ).re * (z : ℂ).re + (a : ℂ).im * (z : ℂ).im) =
        (z : ℂ).im + (a : ℂ).im := by
      rw [hw'_re, hw'_im, ha_re, ha_im, hz_re, hz_im]
      apply mul_right_cancel₀ hd_ne
      linear_combination
        (((Real.exp ρ₀ - 1) / (Real.exp ρ₀ + 1) * Real.cos φ₀) *
          ((Real.exp r - 1) / (Real.exp r + 1) * Real.cos (θ - Real.pi / 2)) -
          ((Real.exp ρ₀ - 1) / (Real.exp ρ₀ + 1) * Real.cos (φ₀ - Real.pi / 2)) *
          ((Real.exp r - 1) / (Real.exp r + 1) * Real.cos θ)) * hxw +
        (1 + ((Real.exp ρ₀ - 1) / (Real.exp ρ₀ + 1) * Real.cos φ₀) *
          ((Real.exp r - 1) / (Real.exp r + 1) * Real.cos θ) +
          ((Real.exp ρ₀ - 1) / (Real.exp ρ₀ + 1) * Real.cos (φ₀ - Real.pi / 2)) *
          ((Real.exp r - 1) / (Real.exp r + 1) * Real.cos (θ - Real.pi / 2))) * hyw
    linear_combination h2

private lemma moebiusPolarTranslationRel_real_dist_bounds
    {ρ₀ φ₀ ρ₁ φ₁ ρ₂ φ₂ ρ'₁ φ'₁ ρ'₂ φ'₂ : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (h₁ : MoebiusPolarTranslationRel ℝ ρ₀ φ₀ ρ₁ φ₁ ρ'₁ φ'₁)
    (h₂ : MoebiusPolarTranslationRel ℝ ρ₀ φ₀ ρ₂ φ₂ ρ'₂ φ'₂) :
    Real.exp (ρ₁ - ρ₂) + Real.exp (ρ₂ - ρ₁) + (1 - Real.cos (φ₁ - φ₂)) * Real.exp (ρ₁ + ρ₂) ≤
      8 * (Real.exp (ρ'₁ - ρ'₂) + Real.exp (ρ'₂ - ρ'₁) +
        (1 - Real.cos (φ'₁ - φ'₂)) * Real.exp (ρ'₁ + ρ'₂)) + 8 ∧
    Real.exp (ρ'₁ - ρ'₂) + Real.exp (ρ'₂ - ρ'₁) +
      (1 - Real.cos (φ'₁ - φ'₂)) * Real.exp (ρ'₁ + ρ'₂) ≤
      8 * (Real.exp (ρ₁ - ρ₂) + Real.exp (ρ₂ - ρ₁) +
        (1 - Real.cos (φ₁ - φ₂)) * Real.exp (ρ₁ + ρ₂)) + 8 := by
  have hdist_eq : dist (poincarePolarPoint ρ'₁ φ'₁) (poincarePolarPoint ρ'₂ φ'₂) =
      dist (poincarePolarPoint ρ₁ φ₁) (poincarePolarPoint ρ₂ φ₂) := by
    rw [moebiusPolarTranslationRel_real_toPoincare h₁,
      moebiusPolarTranslationRel_real_toPoincare h₂]
    exact (TauCeti.PoincareDisc.isometry_unitDiscMoebius
      (-(TauCeti.PoincareDisc.toUnitDisc (poincarePolarPoint ρ₀ φ₀)))).dist_eq
      (poincarePolarPoint ρ₁ φ₁) (poincarePolarPoint ρ₂ φ₂)
  have hcosh_eq : Real.cosh (2 * dist (poincarePolarPoint ρ'₁ φ'₁) (poincarePolarPoint ρ'₂ φ'₂)) =
      Real.cosh (2 * dist (poincarePolarPoint ρ₁ φ₁) (poincarePolarPoint ρ₂ φ₂)) := by
    rw [hdist_eq]
  have hcos_shift1 :
      Real.cosh (2 * dist (poincarePolarPoint ρ₁ 0) (poincarePolarPoint ρ₂ (-(φ₁ - φ₂)))) =
      Real.cosh (2 * dist (poincarePolarPoint ρ₁ φ₁) (poincarePolarPoint ρ₂ φ₂)) := by
    rw [cosh_two_mul_dist_poincarePolarPoint, cosh_two_mul_dist_poincarePolarPoint]
    simp
  have hcos_shift2 :
      Real.cosh (2 * dist (poincarePolarPoint ρ'₁ 0) (poincarePolarPoint ρ'₂ (-(φ'₁ - φ'₂)))) =
      Real.cosh (2 * dist (poincarePolarPoint ρ'₁ φ'₁) (poincarePolarPoint ρ'₂ φ'₂)) := by
    rw [cosh_two_mul_dist_poincarePolarPoint, cosh_two_mul_dist_poincarePolarPoint]
    simp
  have hs1 := exp_cosh_sandwich hρ₁ hρ₂ (φ₁ - φ₂)
  have hs2 := exp_cosh_sandwich h₁.1 h₂.1 (φ'₁ - φ'₂)
  dsimp only at hs1 hs2
  rw [hcos_shift1] at hs1
  rw [hcos_shift2, hcosh_eq] at hs2
  have hE1_nn : 0 ≤ Real.exp (ρ₁ - ρ₂) + Real.exp (ρ₂ - ρ₁) +
      (1 - Real.cos (φ₁ - φ₂)) * Real.exp (ρ₁ + ρ₂) := by
    have h1 : 0 ≤ 1 - Real.cos (φ₁ - φ₂) := sub_nonneg.mpr (Real.cos_le_one _)
    positivity
  have hE2_nn : 0 ≤ Real.exp (ρ'₁ - ρ'₂) + Real.exp (ρ'₂ - ρ'₁) +
      (1 - Real.cos (φ'₁ - φ'₂)) * Real.exp (ρ'₁ + ρ'₂) := by
    have h1 : 0 ≤ 1 - Real.cos (φ'₁ - φ'₂) := sub_nonneg.mpr (Real.cos_le_one _)
    positivity
  exact ⟨by linarith [hs1.1, hs2.2, hE2_nn], by linarith [hs2.1, hs1.2, hE1_nn]⟩

private noncomputable def moebiusPolarTerm (t : nonstandardRealLanguage.Term (Fin 6))
    (f : NonstandardRealFunc 1) : nonstandardRealLanguage.Term (Fin 6) :=
  Functions.apply₁ (f : nonstandardRealLanguage.Functions 1) t

private noncomputable def moebiusPolarTerm₂ (t₁ t₂ : nonstandardRealLanguage.Term (Fin 6))
    (f : NonstandardRealFunc 2) : nonstandardRealLanguage.Term (Fin 6) :=
  Functions.apply₂ (f : nonstandardRealLanguage.Functions 2) t₁ t₂

private noncomputable def moebiusPolarConst (r : ℝ) : nonstandardRealLanguage.Term (Fin 6) :=
  Constants.term (NonstandardRealConst.realConst r)

private noncomputable def moebiusPolarFormula : nonstandardRealLanguage.Formula (Fin 6) :=
  let v₀ : nonstandardRealLanguage.Term (Fin 6) := Term.var 0
  let v₁ : nonstandardRealLanguage.Term (Fin 6) := Term.var 1
  let v₂ : nonstandardRealLanguage.Term (Fin 6) := Term.var 2
  let v₃ : nonstandardRealLanguage.Term (Fin 6) := Term.var 3
  let v₄ : nonstandardRealLanguage.Term (Fin 6) := Term.var 4
  let v₅ : nonstandardRealLanguage.Term (Fin 6) := Term.var 5
  let c0 := moebiusPolarConst 0
  let c1 := moebiusPolarConst 1
  let c2pi := moebiusPolarConst (2 * Real.pi)
  let cpi2 := moebiusPolarConst (Real.pi / 2)
  let sub (a b : nonstandardRealLanguage.Term (Fin 6)) :=
    moebiusPolarTerm₂ a (moebiusPolarTerm b NonstandardRealFunc.neg) NonstandardRealFunc.add
  let tanhOf (r : nonstandardRealLanguage.Term (Fin 6)) :=
    moebiusPolarTerm₂ (sub (moebiusPolarTerm r NonstandardRealFunc.starExp) c1)
      (moebiusPolarTerm (moebiusPolarTerm₂ (moebiusPolarTerm r NonstandardRealFunc.starExp) c1
        NonstandardRealFunc.add) NonstandardRealFunc.inv)
      NonstandardRealFunc.mul
  let t₀ := tanhOf v₀
  let t := tanhOf v₂
  let t' := tanhOf v₄
  let x₀ := moebiusPolarTerm₂ t₀ (moebiusPolarTerm v₁ NonstandardRealFunc.starCos)
    NonstandardRealFunc.mul
  let y₀ := moebiusPolarTerm₂ t₀ (moebiusPolarTerm (sub v₁ cpi2) NonstandardRealFunc.starCos)
    NonstandardRealFunc.mul
  let x := moebiusPolarTerm₂ t (moebiusPolarTerm v₃ NonstandardRealFunc.starCos)
    NonstandardRealFunc.mul
  let y := moebiusPolarTerm₂ t (moebiusPolarTerm (sub v₃ cpi2) NonstandardRealFunc.starCos)
    NonstandardRealFunc.mul
  let x' := moebiusPolarTerm₂ t' (moebiusPolarTerm v₅ NonstandardRealFunc.starCos)
    NonstandardRealFunc.mul
  let y' := moebiusPolarTerm₂ t' (moebiusPolarTerm (sub v₅ cpi2) NonstandardRealFunc.starCos)
    NonstandardRealFunc.mul
  let dx := moebiusPolarTerm₂ (moebiusPolarTerm₂ c1
    (moebiusPolarTerm₂ x₀ x NonstandardRealFunc.mul) NonstandardRealFunc.add)
    (moebiusPolarTerm₂ y₀ y NonstandardRealFunc.mul) NonstandardRealFunc.add
  let dy := sub (moebiusPolarTerm₂ x₀ y NonstandardRealFunc.mul)
    (moebiusPolarTerm₂ y₀ x NonstandardRealFunc.mul)
  let d := moebiusPolarTerm₂ (moebiusPolarTerm₂ dx dx NonstandardRealFunc.mul)
    (moebiusPolarTerm₂ dy dy NonstandardRealFunc.mul) NonstandardRealFunc.add
  let rhsX := moebiusPolarTerm₂
    (moebiusPolarTerm₂ (moebiusPolarTerm₂ x x₀ NonstandardRealFunc.add) dx NonstandardRealFunc.mul)
    (moebiusPolarTerm₂ (moebiusPolarTerm₂ y y₀ NonstandardRealFunc.add) dy NonstandardRealFunc.mul)
    NonstandardRealFunc.add
  let rhsY := sub
    (moebiusPolarTerm₂ (moebiusPolarTerm₂ y y₀ NonstandardRealFunc.add) dx NonstandardRealFunc.mul)
    (moebiusPolarTerm₂ (moebiusPolarTerm₂ x x₀ NonstandardRealFunc.add) dy NonstandardRealFunc.mul)
  let leF (a b : nonstandardRealLanguage.Term (Fin 6)) : nonstandardRealLanguage.Formula (Fin 6) :=
    Relations.formula₂ (NonstandardRealRel.le : nonstandardRealLanguage.Relations 2) a b
  let ltF (a b : nonstandardRealLanguage.Term (Fin 6)) : nonstandardRealLanguage.Formula (Fin 6) :=
    Relations.formula₂ (NonstandardRealRel.lt : nonstandardRealLanguage.Relations 2) a b
  leF c0 v₄ ⊓
    (leF c0 v₅ ⊓
      (ltF v₅ c2pi ⊓
        (((v₄.equal c0).imp (v₅.equal c0)) ⊓
          ((d.equal c0).not ⊓
            (((moebiusPolarTerm₂ x' d NonstandardRealFunc.mul).equal rhsX) ⊓
              ((moebiusPolarTerm₂ y' d NonstandardRealFunc.mul).equal rhsY))))))

private lemma relMap_nonstandardRealRel_le {M : Type*} [LinearOrder M] [Field M]
    [IsOrderedRing M] [NonstandardRealExt M] (x : Fin 2 → M) :
    Structure.RelMap (self := nonstandardRealStructure M) NonstandardRealRel.le x =
      (x 0 ≤ x 1) := rfl

private lemma relMap_nonstandardRealRel_lt {M : Type*} [LinearOrder M] [Field M]
    [IsOrderedRing M] [NonstandardRealExt M] (x : Fin 2 → M) :
    Structure.RelMap (self := nonstandardRealStructure M) NonstandardRealRel.lt x =
      (x 0 < x 1) := rfl

private lemma funMap_nonstandardReal_add {M : Type*} [LinearOrder M] [Field M]
    [IsOrderedRing M] [NonstandardRealExt M] (x : Fin 2 → M) :
    Structure.funMap (self := nonstandardRealStructure M) NonstandardRealFunc.add x =
      x 0 + x 1 := rfl

private lemma funMap_nonstandardReal_mul {M : Type*} [LinearOrder M] [Field M]
    [IsOrderedRing M] [NonstandardRealExt M] (x : Fin 2 → M) :
    Structure.funMap (self := nonstandardRealStructure M) NonstandardRealFunc.mul x =
      x 0 * x 1 := rfl

private lemma funMap_nonstandardReal_neg {M : Type*} [LinearOrder M] [Field M]
    [IsOrderedRing M] [NonstandardRealExt M] (x : Fin 1 → M) :
    Structure.funMap (self := nonstandardRealStructure M) NonstandardRealFunc.neg x =
      -x 0 := rfl

private lemma funMap_nonstandardReal_inv {M : Type*} [LinearOrder M] [Field M]
    [IsOrderedRing M] [NonstandardRealExt M] (x : Fin 1 → M) :
    Structure.funMap (self := nonstandardRealStructure M) NonstandardRealFunc.inv x =
      (x 0)⁻¹ := rfl

private lemma funMap_nonstandardReal_starExp {M : Type*} [LinearOrder M] [Field M]
    [IsOrderedRing M] [NonstandardRealExt M] (x : Fin 1 → M) :
    Structure.funMap (self := nonstandardRealStructure M) NonstandardRealFunc.starExp x =
      NonstandardRealExt.starExp (x 0) := rfl

private lemma funMap_nonstandardReal_starCos {M : Type*} [LinearOrder M] [Field M]
    [IsOrderedRing M] [NonstandardRealExt M] (x : Fin 1 → M) :
    Structure.funMap (self := nonstandardRealStructure M) NonstandardRealFunc.starCos x =
      NonstandardRealExt.starCos (x 0) := rfl

private lemma boundedFormula_realize_zero_iff {L : FirstOrder.Language} {α : Type*}
    {M : Type*} [L.Structure M] (φ : L.BoundedFormula α 0) (v : α → M) (ys : Fin 0 → M) :
    BoundedFormula.Realize φ v ys ↔ Formula.Realize φ v := by
  rw [Subsingleton.elim ys default]; rfl

private lemma vec1_0 {α : Type*} (a : α) : ![a] 0 = a := rfl
private lemma vec2_0 {α : Type*} (a b : α) : ![a, b] 0 = a := rfl
private lemma vec2_1 {α : Type*} (a b : α) : ![a, b] 1 = b := rfl
private lemma vec6_0 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 0 = a := rfl
private lemma vec6_1 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 1 = b := rfl
private lemma vec6_2 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 2 = c := rfl
private lemma vec6_3 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 3 = d := rfl
private lemma vec6_4 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 4 = e := rfl
private lemma vec6_5 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 5 = f := rfl

private lemma term_realize_realConst {M : Type*} [LinearOrder M] [Field M]
    [IsOrderedRing M] [NonstandardRealExt M] {α : Type*} (r : ℝ) (v : α → M) :
    Term.realize v (Constants.term (NonstandardRealConst.realConst r) :
        nonstandardRealLanguage.Term α) =
      NonstandardRealExt.toReal r := rfl

private lemma moebiusPolarFormula_realize_iff {M : Type*} [LinearOrder M] [Field M]
    [IsOrderedRing M] [NonstandardRealExt M] (ρ₀ φ₀ ρ φ ρ' φ' : M) :
    moebiusPolarFormula.Realize ![ρ₀, φ₀, ρ, φ, ρ', φ'] ↔
      MoebiusPolarTranslationRel M ρ₀ φ₀ ρ φ ρ' φ' := by
  simp only [moebiusPolarFormula, moebiusPolarTerm, moebiusPolarTerm₂, moebiusPolarConst,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_not,
    Formula.realize_equal, Formula.realize_rel₂, Term.realize_var, term_realize_realConst,
    Term.realize_functions_apply₁, Term.realize_functions_apply₂,
    relMap_nonstandardRealRel_le, relMap_nonstandardRealRel_lt,
    funMap_nonstandardReal_add, funMap_nonstandardReal_mul, funMap_nonstandardReal_neg,
    funMap_nonstandardReal_inv, funMap_nonstandardReal_starExp, funMap_nonstandardReal_starCos,
    vec1_0, vec2_0, vec2_1, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
    MoebiusPolarTranslationRel]
  rw [map_zero NonstandardRealExt.toReal, map_one NonstandardRealExt.toReal]
  simp only [div_eq_mul_inv, sq, ← sub_eq_add_neg]

private theorem sentence_transfer_from_real
    (helem : nonstandardRealLanguage.ElementarilyEquivalent ℝ K)
    (s : nonstandardRealLanguage.Sentence) (hR : ℝ ⊨ s) : K ⊨ s :=
  (Set.ext_iff.mp helem s).mp hR

/-- Unique existence of the translated polar point $(\rho', \varphi')$ in any nonstandard model
$K$ elementarily equivalent to $\mathbb{R}$ (`main.tex:715–718`). -/
theorem moebiusPolarTranslationRel_exists_unique
    (helem : nonstandardRealLanguage.ElementarilyEquivalent ℝ K)
    {ρ₀ φ₀ ρ φ : K} (hρ₀ : 0 ≤ ρ₀) (hφ₀_nn : 0 ≤ φ₀)
    (hφ₀_lt : φ₀ < NonstandardRealExt.toReal (2 * Real.pi))
    (hρ : 0 ≤ ρ) (hφ_nn : 0 ≤ φ)
    (hφ_lt : φ < NonstandardRealExt.toReal (2 * Real.pi)) :
    ∃! p : K × K, MoebiusPolarTranslationRel K ρ₀ φ₀ ρ φ p.1 p.2 := by
  let c0 : nonstandardRealLanguage.Term (Fin 6) := moebiusPolarConst 0
  let c2pi : nonstandardRealLanguage.Term (Fin 6) := moebiusPolarConst (2 * Real.pi)
  let leF (a b : nonstandardRealLanguage.Term (Fin 6)) : nonstandardRealLanguage.Formula (Fin 6) :=
    Relations.formula₂ (NonstandardRealRel.le : nonstandardRealLanguage.Relations 2) a b
  let ltF (a b : nonstandardRealLanguage.Term (Fin 6)) : nonstandardRealLanguage.Formula (Fin 6) :=
    Relations.formula₂ (NonstandardRealRel.lt : nonstandardRealLanguage.Relations 2) a b
  let prem : nonstandardRealLanguage.Formula (Fin 6) :=
    leF c0 (Term.var 0) ⊓ (leF c0 (Term.var 1) ⊓ (ltF (Term.var 1) c2pi ⊓
      (leF c0 (Term.var 2) ⊓ (leF c0 (Term.var 3) ⊓ ltF (Term.var 3) c2pi))))
  let exBody : nonstandardRealLanguage.BoundedFormula Empty 4 :=
    BoundedFormula.ex (BoundedFormula.ex
      (BoundedFormula.relabel
        (fun i : Fin 6 ↦ (Sum.inr i : Empty ⊕ Fin 6))
        moebiusPolarFormula))
  let sEx : nonstandardRealLanguage.Sentence :=
    BoundedFormula.alls (BoundedFormula.imp
      (BoundedFormula.relabel
        (fun i : Fin 6 ↦ (match i with
          | 0 => Sum.inr 0
          | 1 => Sum.inr 1
          | 2 => Sum.inr 2
          | 3 => Sum.inr 3
          | 4 => Sum.inr 0
          | 5 => Sum.inr 0 : Empty ⊕ Fin 4))
        prem)
      exBody)
  have hExR : ℝ ⊨ sEx := by
    simp only [sEx, Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_imp,
      BoundedFormula.realize_relabel, BoundedFormula.realize_ex, exBody, prem, leF, ltF, c0, c2pi,
      moebiusPolarConst, BoundedFormula.realize_inf]
    intro xs hpre
    obtain ⟨⟨r', t'⟩, hrt, _⟩ :=
      moebiusPolarTranslationRel_real_exists_unique (xs 0) (xs 1) (xs 2) (xs 3)
        hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hpre.2.2.2.2.1 hpre.2.2.2.2.2
    refine ⟨r', t', ?_⟩
    rw [boundedFormula_realize_zero_iff (α := Fin 6) (M := ℝ) moebiusPolarFormula]
    convert (moebiusPolarFormula_realize_iff (xs 0) (xs 1) (xs 2) (xs 3) r' t').mpr hrt using 2
    ext i; fin_cases i <;> rfl
  have hExK := sentence_transfer_from_real K helem sEx hExR
  simp only [sEx, Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_imp,
    BoundedFormula.realize_relabel, BoundedFormula.realize_ex, exBody, prem, leF, ltF, c0, c2pi,
    moebiusPolarConst, BoundedFormula.realize_inf] at hExK
  have hpreK : NonstandardRealExt.toReal (0 : ℝ) ≤ ρ₀ ∧
      NonstandardRealExt.toReal (0 : ℝ) ≤ φ₀ ∧
      φ₀ < NonstandardRealExt.toReal (2 * Real.pi) ∧
      NonstandardRealExt.toReal (0 : ℝ) ≤ ρ ∧
      NonstandardRealExt.toReal (0 : ℝ) ≤ φ ∧
      φ < NonstandardRealExt.toReal (2 * Real.pi) := by
    rw [map_zero NonstandardRealExt.toReal]
    exact ⟨hρ₀, hφ₀_nn, hφ₀_lt, hρ, hφ_nn, hφ_lt⟩
  obtain ⟨r'K, t'K, hrtK⟩ := hExK ![ρ₀, φ₀, ρ, φ] hpreK
  rw [boundedFormula_realize_zero_iff (α := Fin 6) (M := K) moebiusPolarFormula] at hrtK
  have hrtK' : MoebiusPolarTranslationRel K ρ₀ φ₀ ρ φ r'K t'K := by
    rw [← moebiusPolarFormula_realize_iff]
    convert hrtK using 2
    ext i; fin_cases i <;> rfl
  let c0_8 : nonstandardRealLanguage.Term (Fin 8) :=
    Constants.term (NonstandardRealConst.realConst 0)
  let premUniq : nonstandardRealLanguage.Formula (Fin 8) :=
    Relations.formula₂ (NonstandardRealRel.le : nonstandardRealLanguage.Relations 2)
      c0_8 (Term.var 0) ⊓
    Relations.formula₂ (NonstandardRealRel.le : nonstandardRealLanguage.Relations 2)
      c0_8 (Term.var 2)
  let sUniq : nonstandardRealLanguage.Sentence :=
    BoundedFormula.alls
      (BoundedFormula.imp
        (BoundedFormula.relabel (Sum.inr : Fin 8 → Empty ⊕ Fin 8) premUniq)
        (BoundedFormula.imp
          (BoundedFormula.relabel
            (fun i : Fin 6 ↦ match i with
              | 0 => Sum.inr 0 | 1 => Sum.inr 1 | 2 => Sum.inr 2
              | 3 => Sum.inr 3 | 4 => Sum.inr 4 | 5 => Sum.inr 5)
            moebiusPolarFormula)
          (BoundedFormula.imp
            (BoundedFormula.relabel
              (fun i : Fin 6 ↦ match i with
                | 0 => Sum.inr 0 | 1 => Sum.inr 1 | 2 => Sum.inr 2
                | 3 => Sum.inr 3 | 4 => Sum.inr 6 | 5 => Sum.inr 7)
              moebiusPolarFormula)
            (BoundedFormula.relabel (Sum.inr : Fin 8 → Empty ⊕ Fin 8)
              (((Term.var 4).equal (Term.var 6)) ⊓ ((Term.var 5).equal (Term.var 7)))))))
  have hUniqR : ℝ ⊨ sUniq := by
    simp only [sUniq, Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_imp,
      BoundedFormula.realize_relabel, BoundedFormula.realize_inf,
      Relations.formula₂, Relations.formula, BoundedFormula.realize_rel,
      relMap_nonstandardRealRel_le, Term.realize_relabel,
      Term.realize_var, Term.realize_constants, Matrix.cons_val_zero, Matrix.cons_val_one,
      Function.comp_apply, Sum.elim_inl, Sum.elim_inr, premUniq, c0_8]
    intro xs hpreU h1 h2
    have hρ₀R : (0 : ℝ) ≤ xs 0 := hpreU.1
    have hρR : (0 : ℝ) ≤ xs 2 := hpreU.2
    rw [boundedFormula_realize_zero_iff (α := Fin 6) (M := ℝ) moebiusPolarFormula] at h1 h2
    have h1' : moebiusPolarFormula.Realize ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] := by
      convert h1 using 2; ext i; fin_cases i <;> rfl
    have h2' : moebiusPolarFormula.Realize ![xs 0, xs 1, xs 2, xs 3, xs 6, xs 7] := by
      convert h2 using 2; ext i; fin_cases i <;> rfl
    rw [moebiusPolarFormula_realize_iff] at h1' h2'
    obtain ⟨a₁, ha₁_mem, ha₁_eq⟩ := AddCircle.eq_coe_Ico (hp := ⟨Real.two_pi_pos⟩)
      (xs 1 : AddCircle (2 * Real.pi))
    obtain ⟨a₃, ha₃_mem, ha₃_eq⟩ := AddCircle.eq_coe_Ico (hp := ⟨Real.two_pi_pos⟩)
      (xs 3 : AddCircle (2 * Real.pi))
    obtain ⟨n₁, hn₁⟩ :=
      AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp ha₁_eq)
    obtain ⟨n₃, hn₃⟩ :=
      AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp ha₃_eq)
    have heq₁ : xs 1 = a₁ + ((-n₁ : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [zsmul_eq_mul] at hn₁; push_cast; linarith
    have heq₃ : xs 3 = a₃ + ((-n₃ : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [zsmul_eq_mul] at hn₃; push_cast; linarith
    have hcos1 : Real.cos (xs 1) = Real.cos a₁ := by
      rw [heq₁]; exact Real.cos_add_int_mul_two_pi a₁ (-n₁)
    have hcos1' : Real.cos (xs 1 - Real.pi / 2) = Real.cos (a₁ - Real.pi / 2) := by
      have : xs 1 - Real.pi / 2 = (a₁ - Real.pi / 2) + ((-n₁ : ℤ) : ℝ) * (2 * Real.pi) := by
        linarith [heq₁]
      rw [this]; exact Real.cos_add_int_mul_two_pi _ (-n₁)
    have hcos3 : Real.cos (xs 3) = Real.cos a₃ := by
      rw [heq₃]; exact Real.cos_add_int_mul_two_pi a₃ (-n₃)
    have hcos3' : Real.cos (xs 3 - Real.pi / 2) = Real.cos (a₃ - Real.pi / 2) := by
      have : xs 3 - Real.pi / 2 = (a₃ - Real.pi / 2) + ((-n₃ : ℤ) : ℝ) * (2 * Real.pi) := by
        linarith [heq₃]
      rw [this]; exact Real.cos_add_int_mul_two_pi _ (-n₃)
    have h1a : MoebiusPolarTranslationRel ℝ (xs 0) a₁ (xs 2) a₃ (xs 4) (xs 5) := by
      rcases h1' with ⟨c1, c2, c3, c4, c5⟩
      refine ⟨c1, c2, c3, c4, ?_⟩
      dsimp only [MoebiusPolarTranslationRel, NonstandardRealExt.starCos,
        NonstandardRealExt.toReal, realNonstandardRealExt, OrderRingHom.id_apply] at c5 ⊢
      rwa [← hcos1, ← hcos1', ← hcos3, ← hcos3']
    have h2a : MoebiusPolarTranslationRel ℝ (xs 0) a₁ (xs 2) a₃ (xs 6) (xs 7) := by
      rcases h2' with ⟨c1, c2, c3, c4, c5⟩
      refine ⟨c1, c2, c3, c4, ?_⟩
      dsimp only [MoebiusPolarTranslationRel, NonstandardRealExt.starCos,
        NonstandardRealExt.toReal, realNonstandardRealExt, OrderRingHom.id_apply] at c5 ⊢
      rwa [← hcos1, ← hcos1', ← hcos3, ← hcos3']
    obtain ⟨_, _, hun⟩ :=
      moebiusPolarTranslationRel_real_exists_unique (xs 0) a₁ (xs 2) a₃
        hρ₀R ha₁_mem.1 ha₁_mem.2 hρR ha₃_mem.1 ha₃_mem.2
    have heq45 := hun (xs 4, xs 5) h1a
    have heq67 := hun (xs 6, xs 7) h2a
    have hpair := heq45.trans heq67.symm
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  have hUniqK := sentence_transfer_from_real K helem sUniq hUniqR
  simp only [sUniq, Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_imp,
    BoundedFormula.realize_relabel, BoundedFormula.realize_inf,
    Relations.formula₂, Relations.formula, BoundedFormula.realize_rel,
    relMap_nonstandardRealRel_le, Term.realize_relabel,
    Term.realize_var, Term.realize_constants, Matrix.cons_val_zero, Matrix.cons_val_one,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr, premUniq, c0_8] at hUniqK
  have hpreUK : NonstandardRealExt.toReal (0 : ℝ) ≤ ρ₀ ∧ NonstandardRealExt.toReal (0 : ℝ) ≤ ρ := by
    rw [map_zero NonstandardRealExt.toReal]
    exact ⟨hρ₀, hρ⟩
  refine ⟨⟨r'K, t'K⟩, hrtK', fun ⟨r₂, t₂⟩ hrt₂ ↦ ?_⟩
  have hres := hUniqK ![ρ₀, φ₀, ρ, φ, r₂, t₂, r'K, t'K] hpreUK
    (by
      rw [boundedFormula_realize_zero_iff (α := Fin 6) (M := K) moebiusPolarFormula]
      convert (moebiusPolarFormula_realize_iff ρ₀ φ₀ ρ φ r₂ t₂).mpr hrt₂ using 2
      ext i; fin_cases i <;> rfl)
    (by
      rw [boundedFormula_realize_zero_iff (α := Fin 6) (M := K) moebiusPolarFormula]
      convert (moebiusPolarFormula_realize_iff ρ₀ φ₀ ρ φ r'K t'K).mpr hrtK' using 2
      ext i; fin_cases i <;> rfl)
  exact Prod.ext hres.1 hres.2

/-- Surjectivity of `MoebiusPolarTranslationRel` onto normalized polar coordinates in $K$. -/
theorem moebiusPolarTranslationRel_surjective
    (helem : nonstandardRealLanguage.ElementarilyEquivalent ℝ K)
    {ρ₀ φ₀ ρ' φ' : K} (hρ₀ : 0 ≤ ρ₀) (hφ₀_nn : 0 ≤ φ₀)
    (hφ₀_lt : φ₀ < NonstandardRealExt.toReal (2 * Real.pi))
    (hρ' : 0 ≤ ρ') (hφ'_nn : 0 ≤ φ')
    (hφ'_lt : φ' < NonstandardRealExt.toReal (2 * Real.pi))
    (hρ'0 : ρ' = 0 → φ' = 0) :
    ∃ p : K × K, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 < NonstandardRealExt.toReal (2 * Real.pi) ∧
      MoebiusPolarTranslationRel K ρ₀ φ₀ p.1 p.2 ρ' φ' := by
  let c0 : nonstandardRealLanguage.Term (Fin 6) := moebiusPolarConst 0
  let c2pi : nonstandardRealLanguage.Term (Fin 6) := moebiusPolarConst (2 * Real.pi)
  let leF (a b : nonstandardRealLanguage.Term (Fin 6)) : nonstandardRealLanguage.Formula (Fin 6) :=
    Relations.formula₂ (NonstandardRealRel.le : nonstandardRealLanguage.Relations 2) a b
  let ltF (a b : nonstandardRealLanguage.Term (Fin 6)) : nonstandardRealLanguage.Formula (Fin 6) :=
    Relations.formula₂ (NonstandardRealRel.lt : nonstandardRealLanguage.Relations 2) a b
  let prem : nonstandardRealLanguage.Formula (Fin 6) :=
    leF c0 (Term.var 0) ⊓ (leF c0 (Term.var 1) ⊓ (ltF (Term.var 1) c2pi ⊓
      (leF c0 (Term.var 4) ⊓ (leF c0 (Term.var 5) ⊓ (ltF (Term.var 5) c2pi ⊓
        (((Term.var 4).equal c0).imp ((Term.var 5).equal c0)))))))
  let surjBodyF : nonstandardRealLanguage.Formula (Fin 6) :=
    (leF c0 (Term.var 2) ⊓ (leF c0 (Term.var 3) ⊓ ltF (Term.var 3) c2pi)) ⊓
      moebiusPolarFormula
  let exBody : nonstandardRealLanguage.BoundedFormula Empty 4 :=
    BoundedFormula.ex (BoundedFormula.ex
      (BoundedFormula.relabel
        (fun i : Fin 6 ↦ (match i with
          | 0 => Sum.inr 0
          | 1 => Sum.inr 1
          | 2 => Sum.inr 4
          | 3 => Sum.inr 5
          | 4 => Sum.inr 2
          | 5 => Sum.inr 3 : Empty ⊕ Fin 6))
        surjBodyF))
  let sSurj : nonstandardRealLanguage.Sentence :=
    BoundedFormula.alls (BoundedFormula.imp
      (BoundedFormula.relabel
        (fun i : Fin 6 ↦ (match i with
          | 0 => Sum.inr 0
          | 1 => Sum.inr 1
          | 2 => Sum.inr 0
          | 3 => Sum.inr 0
          | 4 => Sum.inr 2
          | 5 => Sum.inr 3 : Empty ⊕ Fin 4))
        prem)
      exBody)
  have hSurjR : ℝ ⊨ sSurj := by
    simp only [sSurj, Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_imp,
      BoundedFormula.realize_relabel, BoundedFormula.realize_ex, exBody, prem, leF, ltF, c0, c2pi,
      moebiusPolarConst, BoundedFormula.realize_inf]
    intro xs hpre
    obtain ⟨⟨r, t⟩, hr_nn, ht_nn, ht_lt, hrel⟩ :=
      moebiusPolarTranslationRel_real_surjective (xs 0) (xs 1) (xs 2) (xs 3)
        hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hpre.2.2.2.2.1 hpre.2.2.2.2.2.1
        hpre.2.2.2.2.2.2
    refine ⟨r, t, ?_⟩
    rw [boundedFormula_realize_zero_iff (α := Fin 6) (M := ℝ) surjBodyF]
    dsimp only [surjBodyF]
    rw [Formula.realize_inf]
    have hgoal : (leF c0 (Term.var 2) ⊓ (leF c0 (Term.var 3) ⊓ ltF (Term.var 3) c2pi)).Realize
          ![xs 0, xs 1, r, t, xs 2, xs 3] ∧
        moebiusPolarFormula.Realize ![xs 0, xs 1, r, t, xs 2, xs 3] := by
      refine ⟨?_, (moebiusPolarFormula_realize_iff (xs 0) (xs 1) r t (xs 2) (xs 3)).mpr hrel⟩
      simp only [leF, ltF, c0, c2pi, moebiusPolarConst, Formula.realize_inf, Formula.realize_rel₂,
        relMap_nonstandardRealRel_le, relMap_nonstandardRealRel_lt,
        Term.realize_var, Term.realize_constants, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail]
      exact ⟨hr_nn, ht_nn, ht_lt⟩
    convert hgoal using 2 <;> (ext i; fin_cases i <;> rfl)
  have hSurjK := sentence_transfer_from_real K helem sSurj hSurjR
  simp only [sSurj, Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_imp,
    BoundedFormula.realize_relabel, BoundedFormula.realize_ex, exBody, prem, leF, ltF, c0, c2pi,
    moebiusPolarConst, BoundedFormula.realize_inf] at hSurjK
  have hpreK : NonstandardRealExt.toReal (0 : ℝ) ≤ ρ₀ ∧
      NonstandardRealExt.toReal (0 : ℝ) ≤ φ₀ ∧
      φ₀ < NonstandardRealExt.toReal (2 * Real.pi) ∧
      NonstandardRealExt.toReal (0 : ℝ) ≤ ρ' ∧
      NonstandardRealExt.toReal (0 : ℝ) ≤ φ' ∧
      φ' < NonstandardRealExt.toReal (2 * Real.pi) ∧
      (ρ' = NonstandardRealExt.toReal (0 : ℝ) → φ' = NonstandardRealExt.toReal (0 : ℝ)) := by
    rw [map_zero NonstandardRealExt.toReal]
    exact ⟨hρ₀, hφ₀_nn, hφ₀_lt, hρ', hφ'_nn, hφ'_lt, hρ'0⟩
  obtain ⟨rK, tK, hrtK⟩ := hSurjK ![ρ₀, φ₀, ρ', φ'] hpreK
  rw [boundedFormula_realize_zero_iff (α := Fin 6) (M := K) surjBodyF] at hrtK
  have hrtK' : surjBodyF.Realize ![ρ₀, φ₀, rK, tK, ρ', φ'] := by
    convert hrtK using 2
    ext i; fin_cases i <;> rfl
  simp only [surjBodyF, Formula.realize_inf, Formula.realize_rel₂,
    relMap_nonstandardRealRel_le, relMap_nonstandardRealRel_lt,
    Term.realize_var, Term.realize_constants, leF, ltF, c0, c2pi, moebiusPolarConst,
    moebiusPolarFormula_realize_iff,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail] at hrtK'
  change (NonstandardRealExt.toReal (0 : ℝ) ≤ rK ∧
      NonstandardRealExt.toReal (0 : ℝ) ≤ tK ∧
      tK < NonstandardRealExt.toReal (2 * Real.pi)) ∧
    MoebiusPolarTranslationRel K ρ₀ φ₀ rK tK ρ' φ' at hrtK'
  rw [map_zero NonstandardRealExt.toReal] at hrtK'
  exact ⟨⟨rK, tK⟩, hrtK'.1.1, hrtK'.1.2.1, hrtK'.1.2.2, hrtK'.2⟩

/-- Transferred multiplicative bounds on the symmetric exponential distance kernel under
`MoebiusPolarTranslationRel`. -/
theorem moebiusPolarTranslationRel_dist_bounds
    (helem : nonstandardRealLanguage.ElementarilyEquivalent ℝ K)
    {ρ₀ φ₀ ρ₁ φ₁ ρ₂ φ₂ ρ'₁ φ'₁ ρ'₂ φ'₂ : K}
    (hρ₀ : 0 ≤ ρ₀) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (h₁ : MoebiusPolarTranslationRel K ρ₀ φ₀ ρ₁ φ₁ ρ'₁ φ'₁)
    (h₂ : MoebiusPolarTranslationRel K ρ₀ φ₀ ρ₂ φ₂ ρ'₂ φ'₂) :
    let E := NonstandardRealExt.starExp (ρ₁ - ρ₂) + NonstandardRealExt.starExp (ρ₂ - ρ₁) +
      (1 - NonstandardRealExt.starCos (φ₁ - φ₂)) * NonstandardRealExt.starExp (ρ₁ + ρ₂)
    let E' := NonstandardRealExt.starExp (ρ'₁ - ρ'₂) + NonstandardRealExt.starExp (ρ'₂ - ρ'₁) +
      (1 - NonstandardRealExt.starCos (φ'₁ - φ'₂)) * NonstandardRealExt.starExp (ρ'₁ + ρ'₂)
    E ≤ 8 * E' + 8 ∧ E' ≤ 8 * E + 8 := by
  let c0_10 : nonstandardRealLanguage.Term (Fin 10) :=
    Constants.term (NonstandardRealConst.realConst 0)
  let c8_10 : nonstandardRealLanguage.Term (Fin 10) :=
    Constants.term (NonstandardRealConst.realConst 8)
  let leF10 (a b : nonstandardRealLanguage.Term (Fin 10)) :
      nonstandardRealLanguage.Formula (Fin 10) :=
    Relations.formula₂ (NonstandardRealRel.le : nonstandardRealLanguage.Relations 2) a b
  let sub10 (a b : nonstandardRealLanguage.Term (Fin 10)) :=
    Functions.apply₂ (NonstandardRealFunc.add : nonstandardRealLanguage.Functions 2)
      a (Functions.apply₁ (NonstandardRealFunc.neg : nonstandardRealLanguage.Functions 1) b)
  let exprE (r₁ p₁ r₂ p₂ : nonstandardRealLanguage.Term (Fin 10)) :=
    Functions.apply₂ (NonstandardRealFunc.add : nonstandardRealLanguage.Functions 2)
      (Functions.apply₂ (NonstandardRealFunc.add : nonstandardRealLanguage.Functions 2)
        (Functions.apply₁ (NonstandardRealFunc.starExp : nonstandardRealLanguage.Functions 1)
          (sub10 r₁ r₂))
        (Functions.apply₁ (NonstandardRealFunc.starExp : nonstandardRealLanguage.Functions 1)
          (sub10 r₂ r₁)))
      (Functions.apply₂ (NonstandardRealFunc.mul : nonstandardRealLanguage.Functions 2)
        (sub10 (Constants.term (NonstandardRealConst.realConst 1))
          (Functions.apply₁ (NonstandardRealFunc.starCos : nonstandardRealLanguage.Functions 1)
            (sub10 p₁ p₂)))
        (Functions.apply₁ (NonstandardRealFunc.starExp : nonstandardRealLanguage.Functions 1)
          (Functions.apply₂ (NonstandardRealFunc.add : nonstandardRealLanguage.Functions 2)
            r₁ r₂)))
  let e12 := exprE (Term.var 2) (Term.var 3) (Term.var 4) (Term.var 5)
  let e12' := exprE (Term.var 6) (Term.var 7) (Term.var 8) (Term.var 9)
  let bound (a b : nonstandardRealLanguage.Term (Fin 10)) :
      nonstandardRealLanguage.Formula (Fin 10) :=
    leF10 a
      (Functions.apply₂ (NonstandardRealFunc.add : nonstandardRealLanguage.Functions 2)
        (Functions.apply₂ (NonstandardRealFunc.mul : nonstandardRealLanguage.Functions 2) c8_10 b)
        c8_10)
  let prem10 : nonstandardRealLanguage.Formula (Fin 10) :=
    leF10 c0_10 (Term.var 0) ⊓
      (leF10 c0_10 (Term.var 2) ⊓ leF10 c0_10 (Term.var 4))
  let concl10 : nonstandardRealLanguage.Formula (Fin 10) :=
    bound e12 e12' ⊓ bound e12' e12
  let sDist : nonstandardRealLanguage.Sentence :=
    BoundedFormula.alls
      (BoundedFormula.imp
        (BoundedFormula.relabel (Sum.inr : Fin 10 → Empty ⊕ Fin 10) prem10)
        (BoundedFormula.imp
          (BoundedFormula.relabel
            (fun i : Fin 6 ↦ match i with
              | 0 => Sum.inr 0 | 1 => Sum.inr 1 | 2 => Sum.inr 2
              | 3 => Sum.inr 3 | 4 => Sum.inr 6 | 5 => Sum.inr 7)
            moebiusPolarFormula)
          (BoundedFormula.imp
            (BoundedFormula.relabel
              (fun i : Fin 6 ↦ match i with
                | 0 => Sum.inr 0 | 1 => Sum.inr 1 | 2 => Sum.inr 4
                | 3 => Sum.inr 5 | 4 => Sum.inr 8 | 5 => Sum.inr 9)
              moebiusPolarFormula)
            (BoundedFormula.relabel (Sum.inr : Fin 10 → Empty ⊕ Fin 10) concl10))))
  have hDistR : ℝ ⊨ sDist := by
    simp only [sDist, Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_imp,
      BoundedFormula.realize_relabel, BoundedFormula.realize_inf,
      Relations.formula₂, Relations.formula, BoundedFormula.realize_rel,
      relMap_nonstandardRealRel_le, Term.realize_relabel,
      Term.realize_var, Term.realize_constants,
      Term.realize_functions_apply₁, Term.realize_functions_apply₂,
      funMap_nonstandardReal_add, funMap_nonstandardReal_mul, funMap_nonstandardReal_neg,
      funMap_nonstandardReal_starExp, funMap_nonstandardReal_starCos,
      Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
      prem10, concl10, leF10, c0_10, c8_10, bound, e12, e12', exprE, sub10]
    intro xs hpre h1 h2
    rw [boundedFormula_realize_zero_iff (α := Fin 6) (M := ℝ) moebiusPolarFormula] at h1 h2
    have h1' : moebiusPolarFormula.Realize ![xs 0, xs 1, xs 2, xs 3, xs 6, xs 7] := by
      convert h1 using 2; ext i; fin_cases i <;> rfl
    have h2' : moebiusPolarFormula.Realize ![xs 0, xs 1, xs 4, xs 5, xs 8, xs 9] := by
      convert h2 using 2; ext i; fin_cases i <;> rfl
    rw [moebiusPolarFormula_realize_iff] at h1' h2'
    change NonstandardRealExt.starExp (xs 2 + -xs 4) + NonstandardRealExt.starExp (xs 4 + -xs 2) +
        (1 + -NonstandardRealExt.starCos (xs 3 + -xs 5)) *
          NonstandardRealExt.starExp (xs 2 + xs 4) ≤
      8 * (NonstandardRealExt.starExp (xs 6 + -xs 8) + NonstandardRealExt.starExp (xs 8 + -xs 6) +
        (1 + -NonstandardRealExt.starCos (xs 7 + -xs 9)) *
          NonstandardRealExt.starExp (xs 6 + xs 8)) + 8 ∧
      NonstandardRealExt.starExp (xs 6 + -xs 8) + NonstandardRealExt.starExp (xs 8 + -xs 6) +
        (1 + -NonstandardRealExt.starCos (xs 7 + -xs 9)) *
          NonstandardRealExt.starExp (xs 6 + xs 8) ≤
      8 * (NonstandardRealExt.starExp (xs 2 + -xs 4) + NonstandardRealExt.starExp (xs 4 + -xs 2) +
        (1 + -NonstandardRealExt.starCos (xs 3 + -xs 5)) *
          NonstandardRealExt.starExp (xs 2 + xs 4)) + 8
    simpa [sub_eq_add_neg, NonstandardRealExt.starExp, NonstandardRealExt.starCos,
      realNonstandardRealExt] using
      moebiusPolarTranslationRel_real_dist_bounds hpre.2.1 hpre.2.2 h1' h2'
  have hDistK := sentence_transfer_from_real K helem sDist hDistR
  simp only [sDist, Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_imp,
    BoundedFormula.realize_relabel, BoundedFormula.realize_inf,
    Relations.formula₂, Relations.formula, BoundedFormula.realize_rel,
    relMap_nonstandardRealRel_le, Term.realize_relabel,
    Term.realize_var, Term.realize_constants,
    Term.realize_functions_apply₁, Term.realize_functions_apply₂,
    funMap_nonstandardReal_add, funMap_nonstandardReal_mul, funMap_nonstandardReal_neg,
    funMap_nonstandardReal_starExp, funMap_nonstandardReal_starCos,
    Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
    prem10, concl10, leF10, c0_10, c8_10, bound, e12, e12', exprE, sub10] at hDistK
  have hpreK : NonstandardRealExt.toReal (0 : ℝ) ≤ ρ₀ ∧
      NonstandardRealExt.toReal (0 : ℝ) ≤ ρ₁ ∧
      NonstandardRealExt.toReal (0 : ℝ) ≤ ρ₂ := by
    rw [map_zero NonstandardRealExt.toReal]
    exact ⟨hρ₀, hρ₁, hρ₂⟩
  have hres := hDistK ![ρ₀, φ₀, ρ₁, φ₁, ρ₂, φ₂, ρ'₁, φ'₁, ρ'₂, φ'₂] hpreK
    (by
      rw [boundedFormula_realize_zero_iff (α := Fin 6)]
      convert (moebiusPolarFormula_realize_iff ρ₀ φ₀ ρ₁ φ₁ ρ'₁ φ'₁).mpr h₁ using 2
      ext i; fin_cases i <;> rfl)
    (by
      rw [boundedFormula_realize_zero_iff (α := Fin 6)]
      convert (moebiusPolarFormula_realize_iff ρ₀ φ₀ ρ₂ φ₂ ρ'₂ φ'₂).mpr h₂ using 2
      ext i; fin_cases i <;> rfl)
  change NonstandardRealExt.starExp (ρ₁ + -ρ₂) + NonstandardRealExt.starExp (ρ₂ + -ρ₁) +
      (NonstandardRealExt.toReal 1 + -NonstandardRealExt.starCos (φ₁ + -φ₂)) *
        NonstandardRealExt.starExp (ρ₁ + ρ₂) ≤
    NonstandardRealExt.toReal 8 *
      (NonstandardRealExt.starExp (ρ'₁ + -ρ'₂) + NonstandardRealExt.starExp (ρ'₂ + -ρ'₁) +
        (NonstandardRealExt.toReal 1 + -NonstandardRealExt.starCos (φ'₁ + -φ'₂)) *
          NonstandardRealExt.starExp (ρ'₁ + ρ'₂)) + NonstandardRealExt.toReal 8 ∧
    NonstandardRealExt.starExp (ρ'₁ + -ρ'₂) + NonstandardRealExt.starExp (ρ'₂ + -ρ'₁) +
      (NonstandardRealExt.toReal 1 + -NonstandardRealExt.starCos (φ'₁ + -φ'₂)) *
        NonstandardRealExt.starExp (ρ'₁ + ρ'₂) ≤
    NonstandardRealExt.toReal 8 *
      (NonstandardRealExt.starExp (ρ₁ + -ρ₂) + NonstandardRealExt.starExp (ρ₂ + -ρ₁) +
        (NonstandardRealExt.toReal 1 + -NonstandardRealExt.starCos (φ₁ + -φ₂)) *
          NonstandardRealExt.starExp (ρ₁ + ρ₂)) + NonstandardRealExt.toReal 8 at hres
  rw [map_one NonstandardRealExt.toReal, map_ofNat NonstandardRealExt.toReal] at hres
  simpa [sub_eq_add_neg] using hres

end MoebiusPolar

end Papers.arxiv_2604_13089
