module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcin Kotowski and Michał Oszmaniec, "Tight bounds on recurrence time in closed quantum systems",
arXiv:2601.10409 (v3), https://arxiv.org/abs/2601.10409. Original paper copyright (c) 2026 Marcin
Kotowski and Michał Oszmaniec, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensors is implied. See README.md. -/

public import Papers.arxiv_2601_10409.StateRecurrence

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Effective-Support Recurrence Bounds

Formalization of the effective-support definitions, reduced-distance bounds, and reduced
recurrence-time bounds of Marcin Kotowski and Michał Oszmaniec, *"Tight bounds on recurrence time
in closed quantum systems"* (`arXiv:2601.10409v3`, `PRL_main.tex:433-444`):

1. Effective support `d_supp(δ)` (`PRL_main.tex:433-436`) and normalized reduced state `ψ^S`
   (`PRL_main.tex:437`).
2. Reduced-distance triangle inequalities (, `PRL_main.tex:438-440`:
   `pureTraceDist_le_reducedStateVec_add`, `pureTraceDist_reducedStateVec_le_add`) and the `d = 2`
   sharpness bound `counterexample_fidelityTriangle_and_reducedDist` showing why `+ 2 * √δ` cannot
   be sharpened to `+ √(2 * δ)` and why pure-state fidelity is non-multiplicative across `ψ_t^S`.
3. Exact  (`PRL_main.tex:441-444`) torus packing
   and recurrence bounds at scale `ε ^ 2 / 16` (`packingNumber_eigenStateTorus_le_effectiveSupport`,
   `packingNumber_stateTorus_le_effectiveSupport`, `eigen_recTime_le_effectiveSupport`,
   `state_recTime_le_effectiveSupport`), proved via explicit 1- and 2-point phase binning together
   with rank-1 Hilbert–Schmidt fiber bounds for `d_supp ≥ 3`.

## Main declarations

* `effectiveSupport`, `reducedStateVec`: `δ`-effective support and normalized truncated state.
* `pureTraceDist_le_reducedStateVec_add`, `pureTraceDist_reducedStateVec_le_add`: `+ 2 * √δ`
  reduced-distance triangle inequalities.
* `counterexample_fidelityTriangle_and_reducedDist`: `d = 2` sharpness bound showing that `+ 2√δ`
  cannot be tightened to `+ √(2δ)` and that pure-state fidelity is non-multiplicative across
  `ψ_t^S`.
* `packingNumber_eigenStateTorus_le_effectiveSupport`,
  `packingNumber_stateTorus_le_effectiveSupport`, `eigen_recTime_le_effectiveSupport`,
  `state_recTime_le_effectiveSupport`:
  effective-support packing and recurrence bounds at `ε ^ 2 / 16` with base `4 * π / ε + 1`.

## Source correspondence

* `PRL_main.tex:433-440` ↔
  `effectiveSupport`, `reducedStateVec`, `pureTraceDist_le_reducedStateVec_add`,
  `pureTraceDist_reducedStateVec_le_add`, `counterexample_fidelityTriangle_and_reducedDist`.
* `PRL_main.tex:441-444` ↔
  `packingNumber_eigenStateTorus_le_effectiveSupport`,
  `packingNumber_stateTorus_le_effectiveSupport`, `eigen_recTime_le_effectiveSupport`,
  `state_recTime_le_effectiveSupport`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_10409

open scoped InnerProductSpace Matrix

section EffectiveSupport

variable {d : ℕ}

private lemma norm_exp_I_ofReal (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_I_mul_mul (a b : ℝ) :
    ‖Complex.exp (-Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show -Complex.I * (a : ℂ) * (b : ℂ) = Complex.I * ((-(a * b) : ℝ) : ℂ) by
    push_cast; ring]
  exact norm_exp_I_ofReal (-(a * b))

private lemma one_sub_cos_eq_two_sin_sq (x : ℝ) :
    1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  nth_rw 1 [show x = 2 * (x / 2) by ring]
  rw [Real.cos_two_mul]
  linarith [Real.cos_sq_add_sin_sq (x / 2)]

private lemma four_mul_sin_half_sq_le (x : ℝ) :
    4 * Real.sin (x / 2) ^ 2 ≤ x ^ 2 := by
  have hsq : |Real.sin (x / 2)| ^ 2 ≤ |x / 2| ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  rw [sq_abs, sq_abs] at hsq
  linarith

private lemma exp_I_mul_ofReal_re_im (u : ℝ) :
    (Complex.exp (Complex.I * (u : ℂ))).re = Real.cos u ∧
      (Complex.exp (Complex.I * (u : ℂ))).im = Real.sin u := by
  rw [mul_comm, Complex.exp_ofReal_mul_I]
  exact ⟨by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im],
    by simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]⟩

/-- The `δ`-effective support `d_supp(δ)` (`PRL_main.tex:433-436`): the minimum cardinality of a
coordinate subset `S : Finset (Fin d)` carrying at least `1 - δ` of the squared amplitude mass. -/
@[expose]
noncomputable def effectiveSupport (a : EuclideanSpace ℂ (Fin d)) (δ : ℝ) : ℕ :=
  sInf { m : ℕ | ∃ S : Finset (Fin d), S.card = m ∧ 1 - δ ≤ ∑ i ∈ S, ‖a i‖ ^ 2 }

theorem effectiveSupport_def (a : EuclideanSpace ℂ (Fin d)) (δ : ℝ) :
    effectiveSupport a δ =
      sInf { m : ℕ | ∃ S : Finset (Fin d), S.card = m ∧ 1 - δ ≤ ∑ i ∈ S, ‖a i‖ ^ 2 } :=
  rfl

private theorem effectiveSupport_set_nonempty {a : EuclideanSpace ℂ (Fin d)}
    (ha : IsPureStateVec a) {δ : ℝ} (hδ : 0 ≤ δ) :
    { m : ℕ | ∃ S : Finset (Fin d), S.card = m ∧ 1 - δ ≤ ∑ i ∈ S, ‖a i‖ ^ 2 }.Nonempty := by
  refine ⟨d, Finset.univ, Finset.card_univ.trans (Fintype.card_fin d), ?_⟩
  rw [isPureStateVec_iff_sum_norm_sq.mp ha]; linarith

/-- If `a` is a pure state vector and `0 ≤ δ`, then `effectiveSupport a δ ≤ d`. -/
theorem effectiveSupport_le_dim {a : EuclideanSpace ℂ (Fin d)}
    (ha : IsPureStateVec a) {δ : ℝ} (hδ : 0 ≤ δ) :
    effectiveSupport a δ ≤ d := by
  refine Nat.sInf_le ⟨Finset.univ, Finset.card_univ.trans (Fintype.card_fin d), ?_⟩
  rw [isPureStateVec_iff_sum_norm_sq.mp ha]; linarith

/-- If `1 - δ ≤ ∑ i ∈ S, ‖a i‖ ^ 2`, then `effectiveSupport a δ ≤ S.card`. -/
theorem effectiveSupport_le_card_of_le {a : EuclideanSpace ℂ (Fin d)} {δ : ℝ}
    {S : Finset (Fin d)} (hS : 1 - δ ≤ ∑ i ∈ S, ‖a i‖ ^ 2) :
    effectiveSupport a δ ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- For a pure state vector `a` and `0 ≤ δ`, there exists a coordinate subset `S : Finset (Fin d)`
attaining `S.card = effectiveSupport a δ` and `1 - δ ≤ ∑ i ∈ S, ‖a i‖ ^ 2`. -/
theorem exists_finset_card_eq_effectiveSupport {a : EuclideanSpace ℂ (Fin d)}
    (ha : IsPureStateVec a) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ S : Finset (Fin d), S.card = effectiveSupport a δ ∧ 1 - δ ≤ ∑ i ∈ S, ‖a i‖ ^ 2 :=
  Nat.sInf_mem (effectiveSupport_set_nonempty ha hδ)

/-- The truncated normalized state vector `ψ^S` (`PRL_main.tex:437`) obtained by retaining only the
eigenbasis coefficients in `S` and normalizing. -/
@[expose]
noncomputable def reducedStateVec (a : EuclideanSpace ℂ (Fin d)) (S : Finset (Fin d)) :
    EuclideanSpace ℂ (Fin d) :=
  (Real.sqrt (∑ i ∈ S, ‖a i‖ ^ 2))⁻¹ •
    WithLp.toLp 2 (fun i ↦ if i ∈ S then a i else 0)

theorem reducedStateVec_def (a : EuclideanSpace ℂ (Fin d)) (S : Finset (Fin d)) :
    reducedStateVec a S =
      (Real.sqrt (∑ i ∈ S, ‖a i‖ ^ 2))⁻¹ •
        WithLp.toLp 2 (fun i ↦ if i ∈ S then a i else 0) :=
  rfl

@[simp, grind =]
theorem reducedStateVec_apply (a : EuclideanSpace ℂ (Fin d)) (S : Finset (Fin d)) (i : Fin d) :
    reducedStateVec a S i =
      (Real.sqrt (∑ j ∈ S, ‖a j‖ ^ 2))⁻¹ • (if i ∈ S then a i else 0) :=
  rfl

/-- When `S` carries positive mass, `reducedStateVec a S` is a unit pure state vector. -/
theorem isPureStateVec_reducedStateVec {a : EuclideanSpace ℂ (Fin d)} {S : Finset (Fin d)}
    (hpos : 0 < ∑ i ∈ S, ‖a i‖ ^ 2) :
    IsPureStateVec (reducedStateVec a S) := by
  rw [isPureStateVec_iff_sum_norm_sq]
  let s : ℝ := Real.sqrt (∑ i ∈ S, ‖a i‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  calc
    ∑ i : Fin d, ‖reducedStateVec a S i‖ ^ 2
        = ∑ i : Fin d, (s⁻¹) ^ 2 * (if i ∈ S then ‖a i‖ ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [reducedStateVec_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      by_cases hi : i ∈ S <;> simp [hi, s, mul_pow]
    _ = (s ^ 2)⁻¹ * ∑ i ∈ S, ‖a i‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, inv_pow]
    _ = 1 := by rw [Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Truncation commutes with eigenbasis Schrödinger time evolution (`PRL_main.tex:437`). -/
theorem eigenEvolveVec_reducedStateVec (lam : Fin d → ℝ) (t : ℝ)
    (a : EuclideanSpace ℂ (Fin d)) (S : Finset (Fin d)) :
    eigenEvolveVec lam t (reducedStateVec a S) =
      reducedStateVec (eigenEvolveVec lam t a) S := by
  have hnorm_sum : ∑ j ∈ S, ‖eigenEvolveVec lam t a j‖ ^ 2 = ∑ j ∈ S, ‖a j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eigenEvolveVec_apply, norm_mul, norm_exp_neg_I_mul_mul, mul_one]
  ext i
  rw [eigenEvolveVec_apply, reducedStateVec_apply, reducedStateVec_apply, hnorm_sum]
  by_cases hi : i ∈ S <;> simp [hi, Complex.real_smul]; ring

/-- Exact fidelity between `eigenEvolveVec lam t a` and `eigenEvolveVec lam t (reducedStateVec a S)`
equals `∑ i ∈ S, ‖a i‖ ^ 2` when the truncated mass is positive. -/
theorem pureFidelity_eigenEvolveVec_reducedStateVec (lam : Fin d → ℝ) (t : ℝ)
    {a : EuclideanSpace ℂ (Fin d)} {S : Finset (Fin d)} (hpos : 0 < ∑ i ∈ S, ‖a i‖ ^ 2) :
    pureFidelity (eigenEvolveVec lam t a) (eigenEvolveVec lam t (reducedStateVec a S)) =
      ∑ i ∈ S, ‖a i‖ ^ 2 := by
  rw [pureFidelity_eigenEvolveVec, pureFidelity_def]
  let s : ℝ := Real.sqrt (∑ i ∈ S, ‖a i‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_sq : s ^ 2 = ∑ i ∈ S, ‖a i‖ ^ 2 := Real.sq_sqrt hpos.le
  have hinner : ⟪a, reducedStateVec a S⟫_ℂ = (s : ℂ) := by
    simp only [PiLp.inner_apply, reducedStateVec_apply, RCLike.inner_apply, Complex.real_smul]
    calc
      ∑ i : Fin d, ((s⁻¹ : ℝ) : ℂ) * (if i ∈ S then a i else 0) * star (a i)
          = ((s⁻¹ : ℝ) : ℂ) * ∑ i : Fin d, (if i ∈ S then a i * star (a i) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ S <;> simp [hi, mul_assoc]
      _ = ((s⁻¹ : ℝ) : ℂ) * ∑ i ∈ S, ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
        congr 1
        rw [Finset.sum_ite_mem, Finset.univ_inter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
      _ = ((s⁻¹ * (s ^ 2) : ℝ) : ℂ) := by rw [← Complex.ofReal_sum, ← hs_sq, Complex.ofReal_mul]
      _ = (s : ℂ) := by congr 1; field_simp [hs_pos.ne']
  rw [hinner, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos, Real.sq_sqrt hpos.le]

/-- Fidelity lower bound `1 - δ ≤ F(ψ_t, ψ_t^S)` (`PRL_main.tex:437`). -/
theorem pureFidelity_reducedStateVec {a : EuclideanSpace ℂ (Fin d)}
    {δ : ℝ} {S : Finset (Fin d)} (hS : 1 - δ ≤ ∑ i ∈ S, ‖a i‖ ^ 2)
    (hpos : 0 < ∑ i ∈ S, ‖a i‖ ^ 2) (lam : Fin d → ℝ) (t : ℝ) :
    1 - δ ≤ pureFidelity (eigenEvolveVec lam t a) (eigenEvolveVec lam t (reducedStateVec a S)) := by
  rw [pureFidelity_eigenEvolveVec_reducedStateVec lam t hpos]; exact hS

/-- Trace distance bound `d_tr(ψ_t, ψ_t^S) ≤ √δ` between the full and truncated trajectories. -/
theorem pureTraceDist_reducedStateVec {a : EuclideanSpace ℂ (Fin d)}
    {δ : ℝ} {S : Finset (Fin d)} (hS : 1 - δ ≤ ∑ i ∈ S, ‖a i‖ ^ 2)
    (hpos : 0 < ∑ i ∈ S, ‖a i‖ ^ 2) (lam : Fin d → ℝ) (t : ℝ) :
    pureTraceDist (eigenEvolveVec lam t a) (eigenEvolveVec lam t (reducedStateVec a S)) ≤
      Real.sqrt δ := by
  rw [pureTraceDist_def]
  exact Real.sqrt_le_sqrt (by linarith [pureFidelity_reducedStateVec hS hpos lam t])

/-- Reduced-distance triangle inequality (,
`PRL_main.tex:438-440`): `d_tr(ψ₀, ψ_t) ≤ d_tr(ψ₀^S, ψ_t^S) + 2 √δ`. -/
theorem pureTraceDist_le_reducedStateVec_add {a : EuclideanSpace ℂ (Fin d)}
    (ha : IsPureStateVec a) {δ : ℝ} (hδ1 : δ < 1) {S : Finset (Fin d)}
    (hS : 1 - δ ≤ ∑ i ∈ S, ‖a i‖ ^ 2) (lam : Fin d → ℝ) (t : ℝ) :
    pureTraceDist a (eigenEvolveVec lam t a) ≤
      pureTraceDist (reducedStateVec a S) (eigenEvolveVec lam t (reducedStateVec a S)) +
        2 * Real.sqrt δ := by
  have hpos : 0 < ∑ i ∈ S, ‖a i‖ ^ 2 := by linarith
  have hred := isPureStateVec_reducedStateVec hpos
  have ha_t := isPureStateVec_eigenEvolveVec (lam := lam) (t := t) ha
  have hred_t := isPureStateVec_eigenEvolveVec (lam := lam) (t := t) hred
  have h0 : pureTraceDist a (reducedStateVec a S) ≤ Real.sqrt δ := by
    simpa [eigenEvolveVec_zero] using pureTraceDist_reducedStateVec hS hpos lam 0
  have ht : pureTraceDist (eigenEvolveVec lam t (reducedStateVec a S)) (eigenEvolveVec lam t a) ≤
      Real.sqrt δ := by
    rw [pureTraceDist_comm]; exact pureTraceDist_reducedStateVec hS hpos lam t
  linarith [pureTraceDist_triangle ha hred ha_t, pureTraceDist_triangle hred hred_t ha_t]

/-- Reverse reduced-distance triangle inequality (`PRL_main.tex:437-440`):
`d_tr(ψ₀^S, ψ_t^S) ≤ d_tr(ψ₀, ψ_t) + 2 √δ`. -/
theorem pureTraceDist_reducedStateVec_le_add {a : EuclideanSpace ℂ (Fin d)}
    (ha : IsPureStateVec a) {δ : ℝ} (hδ1 : δ < 1) {S : Finset (Fin d)}
    (hS : 1 - δ ≤ ∑ i ∈ S, ‖a i‖ ^ 2) (lam : Fin d → ℝ) (t : ℝ) :
    pureTraceDist (reducedStateVec a S) (eigenEvolveVec lam t (reducedStateVec a S)) ≤
      pureTraceDist a (eigenEvolveVec lam t a) + 2 * Real.sqrt δ := by
  have hpos : 0 < ∑ i ∈ S, ‖a i‖ ^ 2 := by linarith
  have hred := isPureStateVec_reducedStateVec hpos
  have ha_t := isPureStateVec_eigenEvolveVec (lam := lam) (t := t) ha
  have hred_t := isPureStateVec_eigenEvolveVec (lam := lam) (t := t) hred
  have h0 : pureTraceDist (reducedStateVec a S) a ≤ Real.sqrt δ := by
    rw [pureTraceDist_comm]
    simpa [eigenEvolveVec_zero] using pureTraceDist_reducedStateVec hS hpos lam 0
  have ht := pureTraceDist_reducedStateVec hS hpos lam t
  linarith [pureTraceDist_triangle hred ha hred_t, pureTraceDist_triangle ha ha_t hred_t]

/-- Sharpness bound in dimension `2` showing why `+ 2 * √δ` in
(`PRL_main.tex:438-440`) is sharp against `+ √(2 * δ)` and why pure-state fidelity is
non-multiplicative across `ψ_t^S`: for `0 < δ < 1 / 2`, `lam = ![0, π]`, `a = ![√(1 - δ), √δ]`,
`S = {0}`, and `t = 1`, we have
`pureFidelity a (eigenEvolveVec lam 1 a) = (1 - 2 * δ) ^ 2 < (1 - δ) ^ 2` and
`pureTraceDist (reducedStateVec a S) (eigenEvolveVec lam 1 (reducedStateVec a S)) + √(2 * δ) <
  pureTraceDist a (eigenEvolveVec lam 1 a)`. -/
theorem counterexample_fidelityTriangle_and_reducedDist {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let lam : Fin 2 → ℝ := ![0, Real.pi]
    let a : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ![((Real.sqrt (1 - δ) : ℝ) : ℂ), ((Real.sqrt δ : ℝ) : ℂ)]
    let S : Finset (Fin 2) := {0}
    IsPureStateVec a ∧
    1 - δ ≤ ∑ i ∈ S, ‖a i‖ ^ 2 ∧
    pureFidelity a (eigenEvolveVec lam 1 a) = (1 - 2 * δ) ^ 2 ∧
    (1 - 2 * δ) ^ 2 < (1 - δ) ^ 2 ∧
    pureTraceDist (reducedStateVec a S) (eigenEvolveVec lam 1 (reducedStateVec a S)) +
      Real.sqrt (2 * δ) = Real.sqrt (2 * δ) ∧
    Real.sqrt (2 * δ) < 2 * Real.sqrt (δ * (1 - δ)) ∧
    2 * Real.sqrt (δ * (1 - δ)) = pureTraceDist a (eigenEvolveVec lam 1 a) := by
  intro lam a S
  have h1δ_pos : 0 < 1 - δ := by linarith
  have ha0 : ‖a 0‖ ^ 2 = 1 - δ := by simp [a, Complex.norm_real, Real.sq_sqrt h1δ_pos.le]
  have ha1 : ‖a 1‖ ^ 2 = δ := by simp [a, Complex.norm_real, Real.sq_sqrt hδ0.le]
  have ha_pure : IsPureStateVec a := by
    rw [isPureStateVec_iff_sum_norm_sq, Fin.sum_univ_two, ha0, ha1]; ring
  have hS_mass : ∑ i ∈ S, ‖a i‖ ^ 2 = 1 - δ := by simp [S, ha0]
  have hinner : ⟪a, eigenEvolveVec lam 1 a⟫_ℂ = ((1 - 2 * δ : ℝ) : ℂ) := by
    rw [inner_eigenEvolveVec, Fin.sum_univ_two]
    have hlam0 : lam 0 = 0 := rfl
    have hlam1 : lam 1 = Real.pi := rfl
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ha0, ha1, hlam0, hlam1]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      Complex.ofReal_one]
    rw [show -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg_pi_mul_I]
    push_cast; ring
  have hfid : pureFidelity a (eigenEvolveVec lam 1 a) = (1 - 2 * δ) ^ 2 := by
    rw [pureFidelity_def, hinner, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hred_evolve : eigenEvolveVec lam 1 (reducedStateVec a S) = reducedStateVec a S := by
    ext i
    rw [eigenEvolveVec_apply, reducedStateVec_apply]
    fin_cases i
    · have hlam0 : lam 0 = 0 := rfl; simp [S, hlam0]
    · simp [S]
  have hdist_red : pureTraceDist (reducedStateVec a S)
      (eigenEvolveVec lam 1 (reducedStateVec a S)) = 0 := by
    rw [hred_evolve]
    exact pureTraceDist_self (isPureStateVec_reducedStateVec (by rw [hS_mass]; exact h1δ_pos))
  have hdist_full : pureTraceDist a (eigenEvolveVec lam 1 a) = 2 * Real.sqrt (δ * (1 - δ)) := by
    rw [pureTraceDist_def, hfid, show 1 - (1 - 2 * δ) ^ 2 = 2 ^ 2 * (δ * (1 - δ)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hsqrt_lt : Real.sqrt (2 * δ) < 2 * Real.sqrt (δ * (1 - δ)) := by
    rw [show 2 * Real.sqrt (δ * (1 - δ)) = Real.sqrt (4 * δ * (1 - δ)) by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by positivity)]; ring_nf]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  exact ⟨ha_pure, hS_mass.ge, hfid, by nlinarith, by rw [hdist_red, zero_add], hsqrt_lt,
    hdist_full.symm⟩

private lemma pureStateMatrix_mul_self {u : EuclideanSpace ℂ (Fin d)} (hu : IsPureStateVec u) :
    pureStateMatrix u * pureStateMatrix u = pureStateMatrix u := by
  ext i j
  simp only [Matrix.mul_apply, pureStateMatrix_apply]
  calc
    ∑ k : Fin d, u i * star (u k) * (u k * star (u j))
        = (∑ k : Fin d, ((‖u k‖ ^ 2 : ℝ) : ℂ)) * (u i * star (u j)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [RCLike.star_def, show u i * (starRingEnd ℂ) (u k) * (u k * (starRingEnd ℂ) (u j)) =
            u k * (starRingEnd ℂ) (u k) * (u i * (starRingEnd ℂ) (u j)) by ring,
            Complex.mul_conj', ← Complex.ofReal_pow]
    _ = u i * star (u j) := by
          rw [← Complex.ofReal_sum, isPureStateVec_iff_sum_norm_sq.mp hu, Complex.ofReal_one,
            one_mul]

private lemma trace_conjTranspose_mul_self_re_nonneg (X : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ ((Xᴴ * X).trace).re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ ?_
  rw [show star (X i j) * X i j = ((‖X i j‖ ^ 2 : ℝ) : ℂ) by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow], Complex.ofReal_re]
  exact sq_nonneg _

private lemma pureStateMatrix_mul_matrix_mul_pureStateMatrix (u : EuclideanSpace ℂ (Fin d))
    (B : Matrix (Fin d) (Fin d) ℂ) :
    pureStateMatrix u * B * pureStateMatrix u =
      ((B * pureStateMatrix u).trace) • pureStateMatrix u := by
  ext i j
  simp only [Matrix.mul_apply, pureStateMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply]
  calc
    ∑ x : Fin d, (∑ k : Fin d, u i * star (u k) * B k x) * (u x * star (u j))
        = ∑ x : Fin d, ∑ k : Fin d, (B k x * (u x * star (u k))) * (u i * star (u j)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : Fin d, (∑ x : Fin d, B k x * (u x * star (u k))) * (u i * star (u j)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
    _ = (∑ k : Fin d, ∑ x : Fin d, B k x * (u x * star (u k))) * (u i * star (u j)) :=
          (Finset.sum_mul _ _ _).symm

private lemma norm_trace_mul_pureStateMatrix_sq_le_trace_sq {u : EuclideanSpace ℂ (Fin d)}
    (hu : IsPureStateVec u) {B : Matrix (Fin d) (Fin d) ℂ} (hB : B.IsHermitian) :
    ‖(B * pureStateMatrix u).trace‖ ^ 2 ≤ ((B ^ 2).trace).re := by
  let P := pureStateMatrix u
  let c : ℂ := (B * P).trace
  let A : Matrix (Fin d) (Fin d) ℂ := P * B * P
  let C : Matrix (Fin d) (Fin d) ℂ := B - A
  have hPP : P * P = P := pureStateMatrix_mul_self hu
  have hP : P.IsHermitian := isHermitian_pureStateMatrix u
  have hc_star : star c = c := by
    change star (B * P).trace = (B * P).trace
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hP.eq, hB.eq,
      Matrix.trace_mul_comm]
  have hA_eq : A = c • P := pureStateMatrix_mul_matrix_mul_pureStateMatrix u B
  have hA_herm : Aᴴ = star c • P := by
    rw [hA_eq, Matrix.conjTranspose_smul, hP.eq]
  have hCA_tr : (Cᴴ * A).trace = 0 := by
    dsimp only [C]
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub, hA_herm, hA_eq,
      Matrix.mul_smul, Matrix.trace_smul, hB.eq, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, hPP, hc_star]
    have htr1 : (B * P).trace = c := rfl
    have htr2 : P.trace = 1 := hu.trace_pureStateMatrix
    simp only [htr1, htr2, smul_eq_mul, mul_one]; ring
  have hAC_tr : (Aᴴ * C).trace = 0 := by
    have hconj : star (Aᴴ * C).trace = (Cᴴ * A).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    rw [hCA_tr] at hconj
    exact star_eq_zero.mp hconj
  have hsplit : B ^ 2 = Aᴴ * A + Cᴴ * C + Aᴴ * C + Cᴴ * A := by
    have hBA : B = A + C := by dsimp [C]; exact (add_sub_cancel A B).symm
    calc
      B ^ 2 = Bᴴ * B := by rw [hB.eq, sq]
      _ = (A + C)ᴴ * (A + C) := by rw [← hBA]
      _ = Aᴴ * A + Cᴴ * C + Aᴴ * C + Cᴴ * A := by
          rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
  have hAA_tr : (Aᴴ * A).trace = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [hA_herm, hA_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      hPP, hu.trace_pureStateMatrix, smul_eq_mul, smul_eq_mul, mul_one, mul_comm, RCLike.star_def,
      Complex.mul_conj', Complex.ofReal_pow]
  rw [hsplit, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hAA_tr, hAC_tr, hCA_tr,
    add_zero, add_zero, Complex.add_re, Complex.ofReal_re]
  linarith [trace_conjTranspose_mul_self_re_nonneg C]

private lemma eq441_algebraic_contradiction {M ε h : ℝ} (hM : 3 ≤ M)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hh0 : 0 ≤ h) (hh_le : h ≤ (2 / 5 : ℝ) * ε)
    (hle : M ^ 2 * ((1 - ε ^ 2 / 16) * (1 - h ^ 2 / 2) ^ 2) ^ 2 ≤
      M + M * (M - 1) * (1 - ε ^ 2)) : False := by
  have hM2_pos : 0 < M ^ 2 := by nlinarith
  have hM_ge : (2 / 3 : ℝ) * M ^ 2 ≤ M * (M - 1) := by nlinarith
  have h1_rhs : M + M * (M - 1) * (1 - ε ^ 2) ≤ M ^ 2 * (1 - (2 / 3 : ℝ) * ε ^ 2) := by
    have hmul : (2 / 3 : ℝ) * M ^ 2 * ε ^ 2 ≤ M * (M - 1) * ε ^ 2 :=
      mul_le_mul_of_nonneg_right hM_ge (sq_nonneg ε)
    linarith
  have hdiv : ((1 - ε ^ 2 / 16) * (1 - h ^ 2 / 2) ^ 2) ^ 2 ≤ 1 - (2 / 3 : ℝ) * ε ^ 2 :=
    le_of_mul_le_mul_left (hle.trans h1_rhs) hM2_pos
  have hε2_le : ε ^ 2 ≤ 1 := by nlinarith
  have hh2_le : h ^ 2 ≤ (4 / 25 : ℝ) * ε ^ 2 := by
    have hsq := pow_le_pow_left₀ hh0 hh_le 2
    linarith [hsq, (by ring : ((2 / 5 : ℝ) * ε) ^ 2 = (4 / 25 : ℝ) * ε ^ 2)]
  have h1 : 1 - h ^ 2 ≤ (1 - h ^ 2 / 2) ^ 2 := by nlinarith [sq_nonneg (h ^ 2)]
  have h1h_nn : 0 ≤ 1 - h ^ 2 := by nlinarith
  have h2 : 1 - 2 * h ^ 2 ≤ (1 - h ^ 2) ^ 2 := by nlinarith [sq_nonneg (h ^ 2)]
  have h3 : (1 - h ^ 2) ^ 2 ≤ (1 - h ^ 2 / 2) ^ 4 := by
    rw [show (1 - h ^ 2 / 2) ^ 4 = ((1 - h ^ 2 / 2) ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ h1h_nn h1 2
  have hpow4 : 1 - (8 / 25 : ℝ) * ε ^ 2 ≤ (1 - h ^ 2 / 2) ^ 4 := by linarith
  have hsq1 : 1 - ε ^ 2 / 8 ≤ (1 - ε ^ 2 / 16) ^ 2 := by nlinarith [sq_nonneg (ε ^ 2)]
  have hprod : (1 - ε ^ 2 / 8) * (1 - (8 / 25 : ℝ) * ε ^ 2) ≤
      ((1 - ε ^ 2 / 16) * (1 - h ^ 2 / 2) ^ 2) ^ 2 := by
    rw [mul_pow, show ((1 - h ^ 2 / 2) ^ 2) ^ 2 = (1 - h ^ 2 / 2) ^ 4 by ring]
    exact mul_le_mul hsq1 hpow4 (by nlinarith) (by nlinarith)
  have hdiff : 0 < (1 - ε ^ 2 / 8) * (1 - (8 / 25 : ℝ) * ε ^ 2) -
      (1 - (2 / 3 : ℝ) * ε ^ 2) := by
    have heq : (1 - ε ^ 2 / 8) * (1 - (8 / 25 : ℝ) * ε ^ 2) - (1 - (2 / 3 : ℝ) * ε ^ 2) =
        (133 / 600 : ℝ) * ε ^ 2 + (1 / 25 : ℝ) * (ε ^ 2) ^ 2 := by ring
    rw [heq]
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
    positivity
  linarith

private lemma fiber_card_le_two_of_isPacking {ψ₀ : PureState d} {ε h : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hh0 : 0 ≤ h) (hh_le : h ≤ (2 / 5 : ℝ) * ε)
    {A F : Finset (PureState d)} (hFA : F ⊆ A) (hA : IsPackingOf (eigenStateTorus ψ₀) ε A)
    {u : EuclideanSpace ℂ (Fin d)} (hu : IsPureStateVec u)
    (hfid : ∀ ψ ∈ F, (1 - ε ^ 2 / 16) * (1 - h ^ 2 / 2) ^ 2 ≤ pureFidelity ψ.1 u) :
    F.card ≤ 2 := by
  classical
  by_contra! hgt
  have hF_ge3 : (3 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hgt
  have hF1 : 1 ≤ F.card := by omega
  let B : Matrix (Fin d) (Fin d) ℂ := ∑ ψ ∈ F, pureStateMatrix ψ.1
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun ψ _ ↦ (isHermitian_pureStateMatrix ψ.1).eq
  have hBP_ge : (F.card : ℝ) * ((1 - ε ^ 2 / 16) * (1 - h ^ 2 / 2) ^ 2) ≤
      ((B * pureStateMatrix u).trace).re := by
    have htr_eq : ((B * pureStateMatrix u).trace).re = ∑ ψ ∈ F, pureFidelity ψ.1 u := by
      simp only [B, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun ψ _ ↦ (pureFidelity_eq_re_trace ψ.1 u).symm
    rw [htr_eq]
    calc
      (F.card : ℝ) * ((1 - ε ^ 2 / 16) * (1 - h ^ 2 / 2) ^ 2)
          = ∑ _ψ ∈ F, (1 - ε ^ 2 / 16) * (1 - h ^ 2 / 2) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ψ ∈ F, pureFidelity ψ.1 u := Finset.sum_le_sum hfid
  have hB2_le : ((B ^ 2).trace).re ≤
      (F.card : ℝ) + (F.card : ℝ) * ((F.card : ℝ) - 1) * (1 - ε ^ 2) := by
    have htr2_eq : ((B ^ 2).trace).re = ∑ ψ ∈ F, ∑ φ ∈ F, pureFidelity ψ.1 φ.1 := by
      rw [show B ^ 2 = ∑ ψ ∈ F, ∑ φ ∈ F, pureStateMatrix ψ.1 * pureStateMatrix φ.1 by
        simp only [B, sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun ψ _ ↦ Finset.mul_sum _ _ _]
      simp only [Matrix.trace_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun ψ _ ↦ Finset.sum_congr rfl fun φ _ ↦
        (pureFidelity_eq_re_trace ψ.1 φ.1).symm
    rw [htr2_eq]
    have hterm : ∀ ψ ∈ F, ∑ φ ∈ F, pureFidelity ψ.1 φ.1 ≤
        1 + ((F.card : ℝ) - 1) * (1 - ε ^ 2) := fun ψ hψF ↦ by
      have hpair : ∀ φ ∈ F.erase ψ, pureFidelity ψ.1 φ.1 ≤ 1 - ε ^ 2 := fun φ hφ ↦ by
        have hne : ψ ≠ φ := (Finset.mem_erase.mp hφ).1.symm
        have hsep : ε ≤ dist ψ φ :=
          hA.2 ψ (hFA hψF) φ (hFA (Finset.mem_erase.mp hφ).2) hne
        rw [PureState.dist_eq, pureTraceDist_def] at hsep
        have hsq := pow_le_pow_left₀ hε.le hsep 2
        rw [Real.sq_sqrt (sub_nonneg.mpr (pureFidelity_le_one ψ.2 φ.2))] at hsq
        linarith
      rw [← Finset.add_sum_erase F (fun φ ↦ pureFidelity ψ.1 φ.1) hψF, pureFidelity_self ψ.2]
      have hsum_er : ∑ φ ∈ F.erase ψ, pureFidelity ψ.1 φ.1 ≤
          ∑ _φ ∈ F.erase ψ, (1 - ε ^ 2) := Finset.sum_le_sum hpair
      rw [Finset.sum_const, Finset.card_erase_of_mem hψF, nsmul_eq_mul,
        Nat.cast_sub hF1, Nat.cast_one] at hsum_er
      linarith
    calc
      ∑ ψ ∈ F, ∑ φ ∈ F, pureFidelity ψ.1 φ.1
          ≤ ∑ _ψ ∈ F, (1 + ((F.card : ℝ) - 1) * (1 - ε ^ 2)) := Finset.sum_le_sum hterm
      _ = (F.card : ℝ) + (F.card : ℝ) * ((F.card : ℝ) - 1) * (1 - ε ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hspec := norm_trace_mul_pureStateMatrix_sq_le_trace_sq hu hB
  have hre_sq : ((B * pureStateMatrix u).trace).re ^ 2 ≤ ((B ^ 2).trace).re :=
    (sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact Complex.abs_re_le_norm _)).trans
      hspec
  have hε_sq : ε ^ 2 ≤ 1 := by nlinarith
  have hnn : 0 ≤ (F.card : ℝ) * ((1 - ε ^ 2 / 16) * (1 - h ^ 2 / 2) ^ 2) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  have hBP_sq : (F.card : ℝ) ^ 2 * ((1 - ε ^ 2 / 16) * (1 - h ^ 2 / 2) ^ 2) ^ 2 ≤
      ((B * pureStateMatrix u).trace).re ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hnn hBP_ge 2
  exact eq441_algebraic_contradiction hF_ge3 hε hε1 hh0 hh_le (hBP_sq.trans (hre_sq.trans hB2_le))

private lemma exists_aligned_vector_for_bin {ψ₀ : PureState d} {S : Finset (Fin d)}
    {i₀ : Fin d} (hi₀ : i₀ ∈ S) {n : ℕ} (hn : 0 < n)
    (hmS_pos : 0 < ∑ i ∈ S, ‖ψ₀.1 i‖ ^ 2)
    (h1_hh_nn : 0 ≤ 1 - (Real.pi / (n : ℝ)) ^ 2 / 2)
    (phaseOf : PureState d → Fin d → ℝ)
    (hphaseOf : ∀ ψ ∈ eigenStateTorus ψ₀, ψ.1 = phaseModulateVec ψ₀.1 (phaseOf ψ))
    (b : ↥(S.erase i₀) → Fin n) :
    ∃ u : EuclideanSpace ℂ (Fin d), IsPureStateVec u ∧
      ∀ ψ ∈ eigenStateTorus ψ₀,
        (∀ k : ↥(S.erase i₀),
          ⌊(n : ℝ) * Int.fract ((phaseOf ψ k.1 - phaseOf ψ i₀) / (2 * Real.pi))⌋₊ =
            (b k : ℕ)) →
        (∑ i ∈ S, ‖ψ₀.1 i‖ ^ 2) * (1 - (Real.pi / (n : ℝ)) ^ 2 / 2) ^ 2 ≤
          pureFidelity ψ.1 u := by
  let mS : ℝ := ∑ i ∈ S, ‖ψ₀.1 i‖ ^ 2
  let h : ℝ := Real.pi / (n : ℝ)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let c : Fin d → ℝ := fun k ↦
    if hk0 : k = i₀ then 0
    else if hkS : k ∈ S then
      (2 * ((b ⟨k, Finset.mem_erase.mpr ⟨hk0, hkS⟩⟩ : ℕ) : ℝ) + 1) * Real.pi / (n : ℝ)
    else 0
  let u : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 fun k ↦
    if k ∈ S then ((1 / Real.sqrt mS : ℝ) : ℂ) * ψ₀.1 k *
      Complex.exp (Complex.I * (c k : ℂ)) else 0
  have hu_pure : IsPureStateVec u := by
    rw [isPureStateVec_iff_sum_norm_sq]
    have hu_sq : ∀ k : Fin d, ‖u k‖ ^ 2 = if k ∈ S then (1 / mS) * ‖ψ₀.1 k‖ ^ 2 else 0 := by
      intro k
      by_cases hk : k ∈ S
      · simp only [u, hk, ↓reduceIte, norm_mul, norm_exp_I_ofReal, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt mS), mul_pow, div_pow,
          one_pow]
        rw [Real.sq_sqrt hmS_pos.le]
      · simp [u, hk]
    simp_rw [hu_sq, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
    change (1 / mS) * mS = 1
    exact one_div_mul_cancel hmS_pos.ne'
  refine ⟨u, hu_pure, fun ψ hψT hfψ ↦ ?_⟩
  let φ : Fin d → ℝ := phaseOf ψ
  let α : Fin d → ℝ := fun k ↦
    if k ∈ S then 2 * Real.pi * Int.fract ((φ k - φ i₀) / (2 * Real.pi)) else φ k - φ i₀
  have hshift : phaseModulateVec ψ₀.1 α = Complex.exp (-Complex.I * (φ i₀ : ℂ)) • ψ.1 := by
    rw [hphaseOf ψ hψT]; exact phaseModulateVec_fract_shift φ S i₀
  have hnorm1 : ‖Complex.exp (-Complex.I * (φ i₀ : ℂ))‖ = 1 := by
    simpa using norm_exp_neg_I_mul_mul (φ i₀) 1
  have hinner_eq : ‖⟪u, ψ.1⟫_ℂ‖ = ‖⟪u, phaseModulateVec ψ₀.1 α⟫_ℂ‖ := by
    rw [hshift, inner_smul_right, norm_mul, hnorm1, one_mul]
  have hre_ge : Real.sqrt mS * (1 - h ^ 2 / 2) ≤ (⟪u, phaseModulateVec ψ₀.1 α⟫_ℂ).re := by
    rw [PiLp.inner_apply, Complex.re_sum]
    have hterm_re : ∀ k : Fin d,
        (⟪u k, phaseModulateVec ψ₀.1 α k⟫_ℂ).re =
          if k ∈ S then (1 / Real.sqrt mS) * ‖ψ₀.1 k‖ ^ 2 * Real.cos (α k - c k) else 0 := by
      intro k
      by_cases hk : k ∈ S
      · simp only [hk, ↓reduceIte, u, phaseModulateVec_apply, RCLike.inner_apply]
        rw [map_mul, map_mul, ← Complex.exp_conj]
        simp only [Complex.conj_ofReal, map_mul, Complex.conj_I]
        have hprod : ((ψ₀.1 k * Complex.exp (Complex.I * (α k : ℂ))) *
            (((1 / Real.sqrt mS : ℝ) : ℂ) * (starRingEnd ℂ) (ψ₀.1 k) *
              Complex.exp (-Complex.I * (c k : ℂ)))) =
            (((1 / Real.sqrt mS * ‖ψ₀.1 k‖ ^ 2 : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((α k - c k : ℝ) : ℂ))) := by
          rw [show (ψ₀.1 k * Complex.exp (Complex.I * (α k : ℂ))) *
              (((1 / Real.sqrt mS : ℝ) : ℂ) * (starRingEnd ℂ) (ψ₀.1 k) *
                Complex.exp (-Complex.I * (c k : ℂ))) =
              ((1 / Real.sqrt mS : ℝ) : ℂ) * (ψ₀.1 k * (starRingEnd ℂ) (ψ₀.1 k)) *
                (Complex.exp (Complex.I * (α k : ℂ)) *
                  Complex.exp (-Complex.I * (c k : ℂ))) by ring,
            Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.exp_add]
          congr 2; push_cast; ring
        rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          (exp_I_mul_ofReal_re_im _).1]
      · simp [u, hk]
    simp_rw [hterm_re, Finset.sum_ite_mem, Finset.univ_inter]
    have hcos_ge : ∀ k ∈ S, 1 - h ^ 2 / 2 ≤ Real.cos (α k - c k) := fun k hk ↦ by
      have hdiff : |α k - c k| ≤ h := by
        by_cases hk0 : k = i₀
        · subst hk0; simp [α, c, hi₀, show 0 ≤ h by positivity]
        · have hker : k ∈ S.erase i₀ := Finset.mem_erase.mpr ⟨hk0, hk⟩
          let t := Int.fract ((φ k - φ i₀) / (2 * Real.pi))
          have hbk : (b ⟨k, hker⟩ : ℕ) = ⌊(n : ℝ) * t⌋₊ := (hfψ ⟨k, hker⟩).symm
          have hlo : ((b ⟨k, hker⟩ : ℕ) : ℝ) ≤ (n : ℝ) * t := by
            rw [hbk]; exact Nat.floor_le (mul_nonneg hnR.le (Int.fract_nonneg _))
          have hhi : (n : ℝ) * t < ((b ⟨k, hker⟩ : ℕ) : ℝ) + 1 := by
            rw [hbk]; exact Nat.lt_floor_add_one _
          have hαk : α k = 2 * Real.pi * t := by simp [α, hk, t, φ]
          have hck : c k = (2 * ((b ⟨k, hker⟩ : ℕ) : ℝ) + 1) * Real.pi / (n : ℝ) := by
            simp [c, hk0, hk]
          have h2pi_t : 2 * Real.pi * ((n : ℝ) * t) / (n : ℝ) = 2 * Real.pi * t := by
            field_simp [hnR.ne']
          have hlower : -h ≤ α k - c k := by
            have hdiv := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2 * Real.pi)) hnR.le
            have h1 : (2 * ((b ⟨k, hker⟩ : ℕ) : ℝ) + 1) * Real.pi / (n : ℝ) - Real.pi / (n : ℝ) =
                2 * Real.pi * ((b ⟨k, hker⟩ : ℕ) : ℝ) / (n : ℝ) := by ring
            rw [hαk, hck, show h = Real.pi / (n : ℝ) from rfl]; linarith
          have hupper : α k - c k ≤ h := by
            have hdiv := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hhi.le (by positivity : 0 ≤ 2 * Real.pi)) hnR.le
            have h1 : (2 * ((b ⟨k, hker⟩ : ℕ) : ℝ) + 1) * Real.pi / (n : ℝ) + Real.pi / (n : ℝ) =
                2 * Real.pi * (((b ⟨k, hker⟩ : ℕ) : ℝ) + 1) / (n : ℝ) := by ring
            rw [hαk, hck, show h = Real.pi / (n : ℝ) from rfl]; linarith
          exact abs_le.mpr ⟨hlower, hupper⟩
      have hsq_le : (α k - c k) ^ 2 ≤ h ^ 2 := by
        rw [← sq_abs (α k - c k)]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      linarith [one_sub_cos_eq_two_sin_sq (α k - c k), four_mul_sin_half_sq_le (α k - c k)]
    have hm : Real.sqrt mS = (1 / Real.sqrt mS) * mS := by
      rw [one_div_mul_eq_div, eq_div_iff (Real.sqrt_pos.mpr hmS_pos).ne',
        Real.mul_self_sqrt hmS_pos.le]
    calc
      Real.sqrt mS * (1 - h ^ 2 / 2)
          = (1 / Real.sqrt mS) * mS * (1 - h ^ 2 / 2) := by rw [← hm]
      _ = ∑ k ∈ S, (1 / Real.sqrt mS) * ‖ψ₀.1 k‖ ^ 2 * (1 - h ^ 2 / 2) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ ∑ k ∈ S, (1 / Real.sqrt mS) * ‖ψ₀.1 k‖ ^ 2 * Real.cos (α k - c k) :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hcos_ge k hk) (by positivity)
  have hnorm_ge : Real.sqrt mS * (1 - h ^ 2 / 2) ≤ ‖⟪ψ.1, u⟫_ℂ‖ := by
    rw [norm_inner_symm ψ.1 u, hinner_eq]
    exact hre_ge.trans (Complex.re_le_norm _)
  rw [pureFidelity_def]
  have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) h1_hh_nn) hnorm_ge 2
  rwa [mul_pow, Real.sq_sqrt hmS_pos.le] at hsq

private lemma packingNumber_eigenStateTorus_le_of_card_two (ψ₀ : PureState d) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {i₀ i₁ : Fin d} (hne : i₀ ≠ i₁)
    (hmass : 1 - ε ^ 2 / 16 ≤ ‖ψ₀.1 i₀‖ ^ 2 + ‖ψ₀.1 i₁‖ ^ 2)
    (hi₁_le : ‖ψ₀.1 i₁‖ ^ 2 ≤ 1 / 2) :
    (packingNumber (eigenStateTorus ψ₀) ε : ℝ) ≤ 4 * Real.pi / ε + 1 := by
  classical
  let n : ℕ := ⌈2 * Real.pi * Real.sqrt (2 / 3) / ε⌉₊
  have hn_pos : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let phaseOf : PureState d → Fin d → ℝ := fun ψ ↦
    if hψ : ψ ∈ eigenStateTorus ψ₀ then Classical.choose hψ else 0
  have hphaseOf : ∀ ψ ∈ eigenStateTorus ψ₀, ψ.1 = phaseModulateVec ψ₀.1 (phaseOf ψ) :=
    fun ψ hψ ↦ by dsimp only [phaseOf]; split_ifs; exact Classical.choose_spec hψ
  let f : PureState d → Fin n := fun ψ ↦
    ⟨⌊(n : ℝ) * Int.fract ((phaseOf ψ i₁ - phaseOf ψ i₀) / (2 * Real.pi))⌋₊, by
      rw [Nat.floor_lt (mul_nonneg hnR.le (Int.fract_nonneg _))]
      exact mul_lt_of_lt_one_right hnR (Int.fract_lt_one _)⟩
  have hpart : ∀ ψ ∈ eigenStateTorus ψ₀, ∀ ψ' ∈ eigenStateTorus ψ₀,
      f ψ = f ψ' → dist ψ ψ' < ε := by
    intro ψ hψ ψ' hψ' hf
    let φ := phaseOf ψ
    let φ' := phaseOf ψ'
    let S : Finset (Fin d) := {i₀, i₁}
    let α : Fin d → ℝ := fun k ↦ if k ∈ S then
      2 * Real.pi * Int.fract ((φ k - φ i₀) / (2 * Real.pi)) else φ k - φ i₀
    let β : Fin d → ℝ := fun k ↦ if k ∈ S then
      2 * Real.pi * Int.fract ((φ' k - φ' i₀) / (2 * Real.pi)) else φ' k - φ' i₀
    have hα_shift : phaseModulateVec ψ₀.1 α =
        Complex.exp (-Complex.I * (φ i₀ : ℂ)) • ψ.1 := by
      rw [hphaseOf ψ hψ]; exact phaseModulateVec_fract_shift φ S i₀
    have hβ_shift : phaseModulateVec ψ₀.1 β =
        Complex.exp (-Complex.I * (φ' i₀ : ℂ)) • ψ'.1 := by
      rw [hphaseOf ψ' hψ']; exact phaseModulateVec_fract_shift φ' S i₀
    have hnorm1 : ‖Complex.exp (-Complex.I * (φ i₀ : ℂ))‖ = 1 := by
      simpa using norm_exp_neg_I_mul_mul (φ i₀) 1
    have hnorm2 : ‖Complex.exp (-Complex.I * (φ' i₀ : ℂ))‖ = 1 := by
      simpa using norm_exp_neg_I_mul_mul (φ' i₀) 1
    have hinner_eq : ‖⟪ψ.1, ψ'.1⟫_ℂ‖ =
        ‖⟪phaseModulateVec ψ₀.1 α, phaseModulateVec ψ₀.1 β⟫_ℂ‖ := by
      rw [hα_shift, hβ_shift, inner_smul_left, inner_smul_right, norm_mul, norm_mul,
        RCLike.norm_conj, hnorm1, hnorm2, one_mul, one_mul]
    have hre_eq : (⟪phaseModulateVec ψ₀.1 α, phaseModulateVec ψ₀.1 β⟫_ℂ).re =
        ∑ k : Fin d, ‖ψ₀.1 k‖ ^ 2 * Real.cos (α k - β k) := by
      rw [PiLp.inner_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [phaseModulateVec_apply, RCLike.inner_apply]
      rw [map_mul, ← Complex.exp_conj]
      simp only [Complex.conj_ofReal, map_mul, Complex.conj_I]
      have hprod : ψ₀.1 k * Complex.exp (Complex.I * (β k : ℂ)) *
          ((starRingEnd ℂ) (ψ₀.1 k) * Complex.exp (-Complex.I * (α k : ℂ))) =
          ((‖ψ₀.1 k‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((β k - α k : ℝ) : ℂ)) := by
        rw [show ψ₀.1 k * Complex.exp (Complex.I * (β k : ℂ)) *
            ((starRingEnd ℂ) (ψ₀.1 k) * Complex.exp (-Complex.I * (α k : ℂ))) =
            (ψ₀.1 k * (starRingEnd ℂ) (ψ₀.1 k)) * (Complex.exp (Complex.I * (β k : ℂ)) *
              Complex.exp (-Complex.I * (α k : ℂ))) by ring,
          Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        (exp_I_mul_ofReal_re_im _).1, ← Real.cos_neg (β k - α k), neg_sub]
    let u := Int.fract ((φ i₁ - φ i₀) / (2 * Real.pi))
    let u' := Int.fract ((φ' i₁ - φ' i₀) / (2 * Real.pi))
    have hfk : ⌊(n : ℝ) * u⌋₊ = ⌊(n : ℝ) * u'⌋₊ := congrArg Fin.val hf
    have hdiff_u : |u - u'| < 1 / (n : ℝ) := by
      have hm_le : (⌊(n : ℝ) * u⌋₊ : ℝ) ≤ (n : ℝ) * u :=
        Nat.floor_le (mul_nonneg hnR.le (Int.fract_nonneg _))
      have hm_lt : (n : ℝ) * u < (⌊(n : ℝ) * u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm'_le : (⌊(n : ℝ) * u⌋₊ : ℝ) ≤ (n : ℝ) * u' := by
        rw [show ⌊(n : ℝ) * u⌋₊ = ⌊(n : ℝ) * u'⌋₊ from hfk]
        exact Nat.floor_le (mul_nonneg hnR.le (Int.fract_nonneg _))
      have hm'_lt : (n : ℝ) * u' < (⌊(n : ℝ) * u⌋₊ : ℝ) + 1 := by
        rw [show ⌊(n : ℝ) * u⌋₊ = ⌊(n : ℝ) * u'⌋₊ from hfk]
        exact Nat.lt_floor_add_one _
      rw [abs_sub_lt_iff]
      constructor <;> nlinarith [inv_mul_cancel₀ hnR.ne', one_div (n : ℝ)]
    let δθ : ℝ := α i₁ - β i₁
    have hδθ_abs : |δθ| < 2 * Real.pi / (n : ℝ) := by
      have hi₁S : i₁ ∈ S := by simp [S]
      rw [show δθ = 2 * Real.pi * (u - u') by
          simp only [δθ, α, β, hi₁S, ↓reduceIte, u, u', φ, φ']; ring,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith [mul_lt_mul_of_pos_left hdiff_u (by positivity : 0 < 2 * Real.pi),
        show 2 * Real.pi * (1 / (n : ℝ)) = 2 * Real.pi / (n : ℝ) by ring]
    have hbin_sq : (2 * Real.pi / (n : ℝ)) ^ 2 ≤ (3 / 2 : ℝ) * ε ^ 2 := by
      have hceil : 2 * Real.pi * Real.sqrt (2 / 3) / ε ≤ (n : ℝ) :=
        Nat.le_ceil (2 * Real.pi * Real.sqrt (2 / 3) / ε)
      have hmul : 2 * Real.pi * Real.sqrt (2 / 3) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hceil
      have hsq : (2 * Real.pi * Real.sqrt (2 / 3)) ^ 2 ≤ ((n : ℝ) * ε) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hmul 2
      rw [mul_pow, Real.sq_sqrt (by norm_num), mul_pow] at hsq
      rw [div_pow, div_le_iff₀ (pow_pos hnR 2)]
      linarith
    have hδθ_sq : δθ ^ 2 < (3 / 2 : ℝ) * ε ^ 2 := by
      have hlt : δθ ^ 2 < (2 * Real.pi / (n : ℝ)) ^ 2 := by
        rw [← sq_abs δθ]; exact pow_lt_pow_left₀ hδθ_abs (abs_nonneg _) (by norm_num)
      exact hlt.trans_le hbin_sq
    have hcos_i₀ : Real.cos (α i₀ - β i₀) = 1 := by
      have hi₀S : i₀ ∈ S := by simp [S]
      simp [α, β, hi₀S]
    have hcos_i₁ : 1 - δθ ^ 2 / 2 ≤ Real.cos δθ := by
      linarith [one_sub_cos_eq_two_sin_sq δθ, four_mul_sin_half_sq_le δθ]
    have hi₁_term : ‖ψ₀.1 i₁‖ ^ 2 - (3 / 8 : ℝ) * ε ^ 2 <
        ‖ψ₀.1 i₁‖ ^ 2 * Real.cos δθ := by
      have h1 : ‖ψ₀.1 i₁‖ ^ 2 - ‖ψ₀.1 i₁‖ ^ 2 * (δθ ^ 2 / 2) ≤ ‖ψ₀.1 i₁‖ ^ 2 * Real.cos δθ := by
        nlinarith [sq_nonneg ‖ψ₀.1 i₁‖]
      have h2 : ‖ψ₀.1 i₁‖ ^ 2 * (δθ ^ 2 / 2) ≤ (1 / 2 : ℝ) * (δθ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hi₁_le (by positivity)
      linarith
    have hSc_sum :
        -(1 - (‖ψ₀.1 i₀‖ ^ 2 + ‖ψ₀.1 i₁‖ ^ 2)) ≤
          ∑ k ∈ Sᶜ, ‖ψ₀.1 k‖ ^ 2 * Real.cos (α k - β k) := by
      have hcomp : ∑ k ∈ Sᶜ, ‖ψ₀.1 k‖ ^ 2 = 1 - (‖ψ₀.1 i₀‖ ^ 2 + ‖ψ₀.1 i₁‖ ^ 2) := by
        have h := Finset.sum_add_sum_compl S (fun k ↦ ‖ψ₀.1 k‖ ^ 2)
        rw [isPureStateVec_iff_sum_norm_sq.mp ψ₀.2] at h
        have hSsum : ∑ k ∈ S, ‖ψ₀.1 k‖ ^ 2 = ‖ψ₀.1 i₀‖ ^ 2 + ‖ψ₀.1 i₁‖ ^ 2 :=
          Finset.sum_pair hne
        linarith
      calc
        -(1 - (‖ψ₀.1 i₀‖ ^ 2 + ‖ψ₀.1 i₁‖ ^ 2))
            = ∑ k ∈ Sᶜ, ‖ψ₀.1 k‖ ^ 2 * (-1) := by rw [← Finset.sum_mul, hcomp]; ring
        _ ≤ ∑ k ∈ Sᶜ, ‖ψ₀.1 k‖ ^ 2 * Real.cos (α k - β k) :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (Real.neg_one_le_cos _) (sq_nonneg _)
    have hS_sum : ‖ψ₀.1 i₀‖ ^ 2 + ‖ψ₀.1 i₁‖ ^ 2 - (3 / 8 : ℝ) * ε ^ 2 <
        ∑ k ∈ S, ‖ψ₀.1 k‖ ^ 2 * Real.cos (α k - β k) := by
      rw [show S = {i₀, i₁} from rfl, Finset.sum_pair hne, hcos_i₀]
      change _ < ‖ψ₀.1 i₀‖ ^ 2 * 1 + ‖ψ₀.1 i₁‖ ^ 2 * Real.cos δθ
      linarith
    have hre_gt : 1 - ε ^ 2 / 2 <
        (⟪phaseModulateVec ψ₀.1 α, phaseModulateVec ψ₀.1 β⟫_ℂ).re := by
      rw [hre_eq, ← Finset.sum_add_sum_compl S (fun k ↦ ‖ψ₀.1 k‖ ^ 2 * Real.cos (α k - β k))]
      linarith
    have hε_sq : ε ^ 2 ≤ 1 := by nlinarith
    have hre_nn : 0 ≤ 1 - ε ^ 2 / 2 := by linarith
    have hnorm_gt : 1 - ε ^ 2 / 2 < ‖⟪ψ.1, ψ'.1⟫_ℂ‖ := by
      rw [hinner_eq]
      exact hre_gt.trans_le (Complex.re_le_norm _)
    have hfid_gt : 1 - ε ^ 2 < pureFidelity ψ.1 ψ'.1 := by
      rw [pureFidelity_def]
      have hsq : (1 - ε ^ 2 / 2) ^ 2 < ‖⟪ψ.1, ψ'.1⟫_ℂ‖ ^ 2 :=
        pow_lt_pow_left₀ hnorm_gt hre_nn (by norm_num)
      nlinarith [sq_pos_of_pos hε]
    rw [PureState.dist_eq, pureTraceDist_def, ← Real.sqrt_sq hε.le]
    exact Real.sqrt_lt_sqrt (sub_nonneg.mpr (pureFidelity_le_one ψ.2 ψ'.2)) (by linarith)
  have hpack_nat : packingNumber (eigenStateTorus ψ₀) ε ≤ n := by
    have h1 := packingNumber_le_of_partition hpart
    simpa only [Fintype.card_fin] using h1
  have hpackR : (packingNumber (eigenStateTorus ψ₀) ε : ℝ) ≤ n := by exact_mod_cast hpack_nat
  have hceil_lt : (n : ℝ) < 2 * Real.pi * Real.sqrt (2 / 3) / ε + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hs23 : Real.sqrt (2 / 3) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
  have hnum : 2 * Real.pi * Real.sqrt (2 / 3) ≤ 4 * Real.pi := by
    nlinarith [Real.pi_pos]
  have hdiv : 2 * Real.pi * Real.sqrt (2 / 3) / ε ≤ 4 * Real.pi / ε :=
    div_le_div_of_nonneg_right hnum hε.le
  linarith

private lemma packingNumber_eigenStateTorus_le_effectiveSupport_small (ψ₀ : PureState d) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (packingNumber (eigenStateTorus ψ₀) ε : ℝ) ≤
      (4 * Real.pi / ε + 1) ^ (effectiveSupport ψ₀.1 (ε ^ 2 / 16) - 1) := by
  classical
  let δ : ℝ := ε ^ 2 / 16
  have hδ0 : 0 ≤ δ := by positivity
  have hε_sq : ε ^ 2 ≤ 1 := by nlinarith
  rcases exists_finset_card_eq_effectiveSupport ψ₀.2 hδ0 with ⟨S, hScard, hSmass⟩
  let mS : ℝ := ∑ i ∈ S, ‖ψ₀.1 i‖ ^ 2
  have hmS_pos : 0 < mS := by dsimp [mS, δ] at hSmass ⊢; linarith
  have hSne : S.Nonempty := by
    by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt; simp [mS, hmt] at hmS_pos
  rw [← hScard]
  by_cases hS_one : S.card ≤ 1
  · have hcard1 : S.card = 1 := Nat.le_antisymm hS_one (Finset.card_pos.mpr hSne)
    rcases Finset.card_eq_one.mp hcard1 with ⟨i₀, rfl⟩
    have hi₀_mass : 1 - ε ^ 2 / 16 ≤ ‖ψ₀.1 i₀‖ ^ 2 := by simpa [δ] using hSmass
    have hdist_lt : ∀ ψ ∈ eigenStateTorus ψ₀, ∀ ψ' ∈ eigenStateTorus ψ₀, dist ψ ψ' < ε := by
      rintro ψ ⟨θ, hψ⟩ ψ' ⟨θ', hψ'⟩
      rw [PureState.dist_eq, pureTraceDist_def]
      let γ : ℝ := θ i₀ - θ' i₀
      let z : ℂ := Complex.exp (Complex.I * (γ : ℂ)) * ⟪ψ.1, ψ'.1⟫_ℂ
      have hz_norm : ‖z‖ = ‖⟪ψ.1, ψ'.1⟫_ℂ‖ := by
        rw [norm_mul, norm_exp_I_ofReal, one_mul]
      have hz_re : 2 * ‖ψ₀.1 i₀‖ ^ 2 - 1 ≤ z.re := by
        rw [show z = ∑ k : Fin d, ((‖ψ₀.1 k‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((θ' k - θ k + γ : ℝ) : ℂ)) by
          simp only [z, PiLp.inner_apply, hψ, hψ', phaseModulateVec_apply,
            RCLike.inner_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_mul, ← Complex.exp_conj]
          simp only [Complex.conj_ofReal, map_mul, Complex.conj_I]
          rw [show Complex.exp (Complex.I * (γ : ℂ)) *
              (ψ₀.1 k * Complex.exp (Complex.I * (θ' k : ℂ)) *
                ((starRingEnd ℂ) (ψ₀.1 k) * Complex.exp (-Complex.I * (θ k : ℂ)))) =
              (ψ₀.1 k * (starRingEnd ℂ) (ψ₀.1 k)) * (Complex.exp (Complex.I * (γ : ℂ)) *
                Complex.exp (Complex.I * (θ' k : ℂ)) *
                Complex.exp (-Complex.I * (θ k : ℂ))) by ring,
            Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.exp_add, ← Complex.exp_add]
          congr 2; push_cast; ring]
        rw [Complex.re_sum]
        have hterm : ∀ k : Fin d, (((‖ψ₀.1 k‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((θ' k - θ k + γ : ℝ) : ℂ))).re =
            ‖ψ₀.1 k‖ ^ 2 * Real.cos (θ' k - θ k + γ) := fun k ↦ by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            (exp_I_mul_ofReal_re_im _).1]
        have hsum_compl : ∑ k ∈ ({i₀} : Finset (Fin d))ᶜ, ‖ψ₀.1 k‖ ^ 2 = 1 - ‖ψ₀.1 i₀‖ ^ 2 := by
          have h := Finset.sum_add_sum_compl ({i₀} : Finset (Fin d)) (fun k ↦ ‖ψ₀.1 k‖ ^ 2)
          rw [isPureStateVec_iff_sum_norm_sq.mp ψ₀.2, Finset.sum_singleton] at h; linarith
        have hcos0 : θ' i₀ - θ i₀ + γ = 0 := by dsimp [γ]; ring
        calc
          ∑ k : Fin d, (((‖ψ₀.1 k‖ ^ 2 : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((θ' k - θ k + γ : ℝ) : ℂ))).re
              = ∑ k : Fin d, ‖ψ₀.1 k‖ ^ 2 * Real.cos (θ' k - θ k + γ) :=
                Finset.sum_congr rfl fun k _ ↦ hterm k
          _ = ‖ψ₀.1 i₀‖ ^ 2 * Real.cos (θ' i₀ - θ i₀ + γ) +
                ∑ k ∈ ({i₀} : Finset (Fin d))ᶜ, ‖ψ₀.1 k‖ ^ 2 * Real.cos (θ' k - θ k + γ) := by
              rw [← Finset.sum_add_sum_compl ({i₀} : Finset (Fin d)), Finset.sum_singleton]
          _ ≥ ‖ψ₀.1 i₀‖ ^ 2 * 1 +
                ∑ k ∈ ({i₀} : Finset (Fin d))ᶜ, ‖ψ₀.1 k‖ ^ 2 * (-1) := by
              rw [hcos0, Real.cos_zero]
              gcongr; exact Real.neg_one_le_cos _
          _ = 2 * ‖ψ₀.1 i₀‖ ^ 2 - 1 := by
              rw [← Finset.sum_mul, hsum_compl]; ring
      have hre_ge : 1 - ε ^ 2 / 2 ≤ z.re := by linarith [sq_nonneg ε]
      have hre_nn : 0 ≤ 1 - ε ^ 2 / 2 := by linarith
      have hnorm_ge : 1 - ε ^ 2 / 2 ≤ ‖⟪ψ.1, ψ'.1⟫_ℂ‖ :=
        hre_ge.trans ((Complex.re_le_norm z).trans_eq hz_norm)
      have hfid_gt : 1 - ε ^ 2 < pureFidelity ψ.1 ψ'.1 := by
        rw [pureFidelity_def]
        have hsq := pow_le_pow_left₀ hre_nn hnorm_ge 2
        nlinarith [sq_pos_of_pos hε]
      rw [← Real.sqrt_sq hε.le]
      exact Real.sqrt_lt_sqrt (sub_nonneg.mpr (pureFidelity_le_one ψ.2 ψ'.2)) (by linarith)
    have hpart : packingNumber (eigenStateTorus ψ₀) ε ≤ 1 := by
      have h1 := packingNumber_le_of_partition (S := eigenStateTorus ψ₀) (ε := ε)
        (f := fun _ : PureState d ↦ ()) (fun ψ hψ ψ' hψ' _ ↦ hdist_lt ψ hψ ψ' hψ')
      simpa using h1
    have hle1 : (packingNumber (eigenStateTorus ψ₀) ε : ℝ) ≤ 1 := by exact_mod_cast hpart
    simpa [hcard1] using hle1
  · by_cases hS_two : S.card = 2
    · rcases Finset.card_eq_two.mp hS_two with ⟨i₀, i₁, hne, rfl⟩
      have hcard2 : ({i₀, i₁} : Finset (Fin d)).card = 2 := Finset.card_pair hne
      have hmass_pair : 1 - ε ^ 2 / 16 ≤ ‖ψ₀.1 i₀‖ ^ 2 + ‖ψ₀.1 i₁‖ ^ 2 := by
        simpa [δ, Finset.sum_pair hne] using hSmass
      have hsum_le1 : ‖ψ₀.1 i₀‖ ^ 2 + ‖ψ₀.1 i₁‖ ^ 2 ≤ 1 := by
        have hsub : ∑ i ∈ ({i₀, i₁} : Finset (Fin d)), ‖ψ₀.1 i‖ ^ 2 ≤
            ∑ i : Fin d, ‖ψ₀.1 i‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
        rw [Finset.sum_pair hne, isPureStateVec_iff_sum_norm_sq.mp ψ₀.2] at hsub
        exact hsub
      have hbound : (packingNumber (eigenStateTorus ψ₀) ε : ℝ) ≤ 4 * Real.pi / ε + 1 := by
        by_cases hi₁ : ‖ψ₀.1 i₁‖ ^ 2 ≤ 1 / 2
        · exact packingNumber_eigenStateTorus_le_of_card_two ψ₀ hε hε1 hne hmass_pair hi₁
        · have hi₀ : ‖ψ₀.1 i₀‖ ^ 2 ≤ 1 / 2 := by linarith
          exact packingNumber_eigenStateTorus_le_of_card_two ψ₀ hε hε1 hne.symm
            (by linarith) hi₀
      simpa [hcard2] using hbound
    · have hm_ge2 : 2 ≤ S.card - 1 := by omega
      let i₀ : Fin d := hSne.choose
      let n : ℕ := ⌊2 * Real.sqrt 2 * Real.pi / ε⌋₊
      have hs2 : (1.41 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
      have hn_ge8 : 8 ≤ n := by
        refine Nat.le_floor ?_
        rw [Nat.cast_ofNat, le_div_iff₀ hε]
        nlinarith [Real.pi_gt_three]
      have hn_pos : 0 < n := by omega
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hnR_ge8 : (8 : ℝ) ≤ n := by exact_mod_cast hn_ge8
      have hn_le_2s2pi : (n : ℝ) ≤ 2 * Real.sqrt 2 * Real.pi / ε := Nat.floor_le (by positivity)
      have h2s2pi_lt : 2 * Real.sqrt 2 * Real.pi / ε < (9 / 8 : ℝ) * (n : ℝ) := by
        linarith [Nat.lt_floor_add_one (2 * Real.sqrt 2 * Real.pi / ε)]
      let h : ℝ := Real.pi / (n : ℝ)
      have hh_nn : 0 ≤ h := by positivity
      have hh_le : h ≤ (2 / 5 : ℝ) * ε := by
        have hmul := (div_lt_iff₀ hε).mp h2s2pi_lt
        have hpi5 : 5 * Real.pi < (32 / 9 : ℝ) * Real.sqrt 2 * Real.pi := by
          nlinarith [Real.pi_pos]
        have hne : (32 / 9 : ℝ) * Real.sqrt 2 * Real.pi < 2 * (n : ℝ) * ε := by linarith
        rw [show h = Real.pi / (n : ℝ) from rfl, div_le_iff₀ hnR]
        linarith
      have h1_hh_nn : 0 ≤ 1 - h ^ 2 / 2 := by nlinarith
      let phaseOf : PureState d → Fin d → ℝ := fun ψ ↦
        if hψ : ψ ∈ eigenStateTorus ψ₀ then Classical.choose hψ else 0
      have hphaseOf : ∀ ψ ∈ eigenStateTorus ψ₀, ψ.1 = phaseModulateVec ψ₀.1 (phaseOf ψ) :=
        fun ψ hψ ↦ by dsimp only [phaseOf]; split_ifs; exact Classical.choose_spec hψ
      let f : PureState d → (↥(S.erase i₀) → Fin n) := fun ψ k ↦
        ⟨⌊(n : ℝ) * Int.fract ((phaseOf ψ k.1 - phaseOf ψ i₀) / (2 * Real.pi))⌋₊, by
          rw [Nat.floor_lt (mul_nonneg hnR.le (Int.fract_nonneg _))]
          exact mul_lt_of_lt_one_right hnR (Int.fract_lt_one _)⟩
      have hcard_map : Fintype.card (↥(S.erase i₀) → Fin n) = n ^ (S.card - 1) := by
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
          Finset.card_erase_of_mem hSne.choose_spec]
      have hpack_nat : ∀ A : Finset (PureState d),
          IsPackingOf (eigenStateTorus ψ₀) ε A → A.card ≤ 2 * n ^ (S.card - 1) := by
        intro A hA
        rw [← hcard_map]
        have hfiber_le : ∀ b : ↥(S.erase i₀) → Fin n,
            (A.filter fun ψ ↦ f ψ = b).card ≤ 2 := by
          intro b
          rcases exists_aligned_vector_for_bin hSne.choose_spec hn_pos hmS_pos h1_hh_nn
            phaseOf hphaseOf b with ⟨u, hu_pure, hu_fid⟩
          refine fiber_card_le_two_of_isPacking hε hε1 hh_nn hh_le
            (Finset.filter_subset _ _) hA hu_pure fun ψ hψ ↦ ?_
          have hψF := Finset.mem_filter.mp hψ
          have h1 : (1 - ε ^ 2 / 16) * (1 - h ^ 2 / 2) ^ 2 ≤ mS * (1 - h ^ 2 / 2) ^ 2 :=
            mul_le_mul_of_nonneg_right hSmass (sq_nonneg _)
          refine h1.trans (hu_fid ψ (hA.1 hψF.1) fun k ↦ ?_)
          exact congrArg Fin.val (congrFun hψF.2 k)
        have hsum : A.card = ∑ b ∈ Finset.univ, (A.filter fun ψ ↦ f ψ = b).card :=
          Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
        have hsum_le : ∑ b ∈ (Finset.univ : Finset (↥(S.erase i₀) → Fin n)),
            (A.filter fun ψ ↦ f ψ = b).card ≤
            ∑ _b ∈ (Finset.univ : Finset (↥(S.erase i₀) → Fin n)), 2 :=
          Finset.sum_le_sum fun b _ ↦ hfiber_le b
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hsum_le
        omega
      have hpack_nat_le : packingNumber (eigenStateTorus ψ₀) ε ≤ 2 * n ^ (S.card - 1) :=
        csSup_le (packingCardSet_nonempty _ _) fun _ ⟨A, hA, hcard⟩ ↦ hcard ▸ hpack_nat A hA
      have hpack_real : (packingNumber (eigenStateTorus ψ₀) ε : ℝ) ≤
          2 * (n : ℝ) ^ (S.card - 1) := by
        exact_mod_cast hpack_nat_le
      have hs2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by linarith
      have h2_le_pow : (2 : ℝ) ≤ (Real.sqrt 2) ^ (S.card - 1) := by
        calc
          (2 : ℝ) = (Real.sqrt 2) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
          _ ≤ (Real.sqrt 2) ^ (S.card - 1) := pow_le_pow_right₀ hs2_ge1 hm_ge2
      have hs2n_le : Real.sqrt 2 * (n : ℝ) ≤ 4 * Real.pi / ε + 1 := by
        have hmul : Real.sqrt 2 * (n : ℝ) ≤ Real.sqrt 2 * (2 * Real.sqrt 2 * Real.pi / ε) :=
          mul_le_mul_of_nonneg_left hn_le_2s2pi (Real.sqrt_nonneg 2)
        have heq : Real.sqrt 2 * (2 * Real.sqrt 2 * Real.pi / ε) = 4 * Real.pi / ε := by
          rw [show Real.sqrt 2 * (2 * Real.sqrt 2 * Real.pi / ε) =
              2 * (Real.sqrt 2 * Real.sqrt 2) * Real.pi / ε by ring,
            Real.mul_self_sqrt (by norm_num)]
          ring
        linarith
      calc
        (packingNumber (eigenStateTorus ψ₀) ε : ℝ)
            ≤ 2 * (n : ℝ) ^ (S.card - 1) := hpack_real
        _ ≤ (Real.sqrt 2) ^ (S.card - 1) * (n : ℝ) ^ (S.card - 1) :=
              mul_le_mul_of_nonneg_right h2_le_pow (by positivity)
        _ = (Real.sqrt 2 * (n : ℝ)) ^ (S.card - 1) := (mul_pow _ _ _).symm
        _ ≤ (4 * Real.pi / ε + 1) ^ (S.card - 1) :=
              pow_le_pow_left₀ (by positivity) hs2n_le _

/-- Reduced torus packing bound (,
`PRL_main.tex:441-444`): for `0 < ε`,
`packingNumber (eigenStateTorus ψ₀) ε ≤
  (4 * π / ε + 1) ^ (effectiveSupport ψ₀.1 (ε ^ 2 / 16) - 1)`. -/
theorem packingNumber_eigenStateTorus_le_effectiveSupport (ψ₀ : PureState d) {ε : ℝ}
    (hε : 0 < ε) :
    (packingNumber (eigenStateTorus ψ₀) ε : ℝ) ≤
      (4 * Real.pi / ε + 1) ^ (effectiveSupport ψ₀.1 (ε ^ 2 / 16) - 1) := by
  by_cases hε1 : ε ≤ 1
  · exact packingNumber_eigenStateTorus_le_effectiveSupport_small ψ₀ hε hε1
  · have hε_gt1 : 1 < ε := not_le.mp hε1
    have hpart : ∀ ψ ∈ eigenStateTorus ψ₀, ∀ ψ' ∈ eigenStateTorus ψ₀,
        (fun _ : PureState d ↦ ()) ψ = (fun _ : PureState d ↦ ()) ψ' → dist ψ ψ' < ε :=
      fun ψ _ ψ' _ _ ↦ by
        rw [PureState.dist_eq]; exact (pureTraceDist_le_one ψ.1 ψ'.1).trans_lt hε_gt1
    have h1 : packingNumber (eigenStateTorus ψ₀) ε ≤ 1 := by
      simpa using packingNumber_le_of_partition hpart
    have h1R : (packingNumber (eigenStateTorus ψ₀) ε : ℝ) ≤ 1 := by exact_mod_cast h1
    have hbase : (1 : ℝ) ≤ 4 * Real.pi / ε + 1 := by
      have : 0 ≤ 4 * Real.pi / ε := by positivity
      linarith
    exact h1R.trans (one_le_pow₀ hbase)

/-- General Hermitian reduced torus packing bound (,
`PRL_main.tex:441-444`): for `0 < ε`,
`packingNumber (stateTorus H hH ψ₀) ε ≤
  (4 * π / ε + 1) ^ (effectiveSupport (toEigenbasis H hH ψ₀.1) (ε ^ 2 / 16) - 1)`. -/
theorem packingNumber_stateTorus_le_effectiveSupport (H : Matrix (Fin d) (Fin d) ℂ)
    (hH : H.IsHermitian) (ψ₀ : PureState d) {ε : ℝ} (hε : 0 < ε) :
    (packingNumber (stateTorus H hH ψ₀) ε : ℝ) ≤
      (4 * Real.pi / ε + 1) ^ (effectiveSupport (toEigenbasis H hH ψ₀.1) (ε ^ 2 / 16) - 1) := by
  rw [packingNumber_stateTorus_eq]
  exact packingNumber_eigenStateTorus_le_effectiveSupport _ hε

/-- Reduced recurrence-time upper bound via effective support
(, `PRL_main.tex:441-444`): for `0 < ε`,
`recTime (fun t ↦ eigenEvolvePureState lam t ψ₀) ψ₀ ε ≤
  exitTime (fun t ↦ eigenEvolvePureState lam t ψ₀) ψ₀ ε *
    (4 * π / ε + 1) ^ (effectiveSupport ψ₀.1 (ε ^ 2 / 16) - 1)`. -/
theorem eigen_recTime_le_effectiveSupport (lam : Fin d → ℝ) (ψ₀ : PureState d) {ε : ℝ}
    (hε : 0 < ε) :
    recTime (fun t ↦ eigenEvolvePureState lam t ψ₀) ψ₀ ε ≤
      exitTime (fun t ↦ eigenEvolvePureState lam t ψ₀) ψ₀ ε *
        (4 * Real.pi / ε + 1) ^ (effectiveSupport ψ₀.1 (ε ^ 2 / 16) - 1) := by
  have h1 := recTime_le_exitTime_mul_packingNumber (isIsometricFlow_eigenEvolvePureState lam)
    (fun t ↦ eigenEvolvePureState_mem_eigenStateTorus lam t ψ₀)
    (continuous_eigenEvolvePureState lam ψ₀) hε (bddAbove_packingCardSet_eigenStateTorus ψ₀ hε)
  exact h1.trans (mul_le_mul_of_nonneg_left
    (packingNumber_eigenStateTorus_le_effectiveSupport ψ₀ hε) (exitTime_nonneg _ _ _))

/-- General Hermitian reduced recurrence-time upper bound via effective support
(, `PRL_main.tex:441-444`): for `0 < ε`,
`recTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε ≤
  exitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε *
    (4 * Real.pi / ε + 1) ^ (effectiveSupport (toEigenbasis H hH ψ₀.1) (ε ^ 2 / 16) - 1)`. -/
theorem state_recTime_le_effectiveSupport (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ₀ : PureState d) {ε : ℝ} (hε : 0 < ε) :
    recTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε ≤
      exitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε *
        (4 * Real.pi / ε + 1) ^ (effectiveSupport (toEigenbasis H hH ψ₀.1) (ε ^ 2 / 16) - 1) := by
  have h1 := recTime_le_exitTime_mul_packingNumber (isIsometricFlow_evolvePureState H hH)
    (fun t ↦ evolvePureState_mem_stateTorus H hH t ψ₀) (continuous_evolvePureState H hH ψ₀) hε
    (bddAbove_packingCardSet_stateTorus H hH ψ₀ hε)
  exact h1.trans (mul_le_mul_of_nonneg_left
    (packingNumber_stateTorus_le_effectiveSupport H hH ψ₀ hε) (exitTime_nonneg _ _ _))

end EffectiveSupport

end Papers.arxiv_2601_10409

end
