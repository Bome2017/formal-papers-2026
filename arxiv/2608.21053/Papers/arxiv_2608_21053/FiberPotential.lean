module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingchen Xia, Kewei Zhang, "A
   counterexample to the bounded mass property", arXiv:2608.21053,
   https://arxiv.org/abs/2608.21053. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21053.HeatFourier
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# Fiber Potential, Heat Identity, Energy Estimate, and Decay for `arXiv:2608.21053`

Elliptic fiber potential `F_η(t, w)`, joint `C^∞` smoothness, heat identity, Dirichlet energy
estimate, and uniform exponential decay (`arXiv:2608.21053`, §3.2).

## Source correspondence

Formalizes `\eqref{eq:heat-potential}`, `\cref{lem:heat-fiber}` (1), (3), (4), and
`\eqref{eq:heat-parseval}` from `main.tex` (§3.2).

## Main declarations

- `fiberPotential`, `fiberPotentialLift`, `contMDiffOn_fiberPotential`,
  `fiberPotential_eq_integral`
- `hasDerivAt_fiberPotential`, `fiberLaplacian_fiberPotential`,
  `hasDerivAt_fiberDelBar_fiberPotential`, `hasDerivAt_deriv_fiberPotential`
- `fiberIntegral_norm_fiberDel_fiberPotential_sq`, `exists_fiberEnergy_sub_two_mul_sq_log_le`
- `exists_norm_iteratedFDeriv_uncurry_fiberPotentialLift_le`,
  `exists_norm_iteratedFDeriv_iteratedDeriv_fiberPotentialLift_le`, and decay corollaries

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ComplexConjugate ContDiff Manifold Topology TauCeti.ComplexManifold

namespace Papers.arxiv_2608_21053

private abbrev NonzeroMode : Type := {pq : ℤ × ℤ // pq ≠ (0, 0)}

private lemma norm_nuCoeff_pos {p q : ℤ} (hpq : (p, q) ≠ (0, 0)) : 0 < ‖nuCoeff p q‖ := by
  have h := quarter_le_pi_sq_mul_norm_nuCoeff_sq hpq
  by_contra! hle
  rw [le_antisymm hle (norm_nonneg _), zero_pow two_ne_zero, mul_zero] at h; norm_num at h

private lemma inv_norm_nuCoeff_sq_le {p q : ℤ} (hpq : (p, q) ≠ (0, 0)) :
    (‖nuCoeff p q‖ ^ 2)⁻¹ ≤ 4 * Real.pi ^ 2 := by
  rw [inv_le_iff_one_le_mul₀ (sq_pos_of_pos (norm_nuCoeff_pos hpq))]
  linarith [quarter_le_pi_sq_mul_norm_nuCoeff_sq hpq]

private lemma norm_nuCoeff_neg (p q : ℤ) : ‖nuCoeff (-p) (-q)‖ = ‖nuCoeff p q‖ := by
  rw [show nuCoeff (-p) (-q) = -nuCoeff p q by rw [nuCoeff_def, nuCoeff_def]; push_cast; ring,
    norm_neg]

private lemma abs_re_ellipticChar_le_one' (p q : ℤ) (w : EllipticFiber) :
    |(ellipticChar p q w).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (norm_ellipticChar p q w)

private lemma norm_ellipticCharLift (p q : ℤ) (z : ℂ) : ‖ellipticCharLift p q z‖ = 1 := by
  simpa [ellipticChar_ellipticProj] using norm_ellipticChar p q (ellipticProj z)

private lemma norm_pi_I_mul_add_div_two (p q : ℤ) :
    ‖Real.pi * Complex.I * p + (q : ℂ) / 2‖ = Real.pi * ‖nuCoeff p q‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, norm_nuCoeff_sq]
  simp [sq]; field_simp; ring

private lemma norm_pi_I_mul_sub_div_two (p q : ℤ) :
    ‖Real.pi * Complex.I * p - (q : ℂ) / 2‖ = Real.pi * ‖nuCoeff p q‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, norm_nuCoeff_sq]
  simp [sq]; field_simp; ring

private lemma norm_two_pi_I_mul_le (p q : ℤ) :
    ‖(2 : ℂ) * Real.pi * Complex.I * p‖ ≤ 2 * Real.pi * ‖nuCoeff p q‖ := by
  have h1 : (Real.pi * Complex.I * p + (q : ℂ) / 2) +
      (Real.pi * Complex.I * p - (q : ℂ) / 2) = 2 * Real.pi * Complex.I * p := by ring
  simpa only [← h1, norm_pi_I_mul_add_div_two, norm_pi_I_mul_sub_div_two, ← two_mul, ← mul_assoc]
    using norm_add_le (Real.pi * Complex.I * p + (q : ℂ) / 2)
      (Real.pi * Complex.I * p - (q : ℂ) / 2)

private lemma norm_I_mul_le (p q : ℤ) : ‖Complex.I * q‖ ≤ 2 * Real.pi * ‖nuCoeff p q‖ := by
  have h1 : (Real.pi * Complex.I * p + (q : ℂ) / 2) -
      (Real.pi * Complex.I * p - (q : ℂ) / 2) = (q : ℂ) := by ring
  rw [norm_mul, Complex.norm_I, one_mul, ← h1]
  simpa only [norm_pi_I_mul_add_div_two, norm_pi_I_mul_sub_div_two, ← two_mul, ← mul_assoc]
    using norm_sub_le (Real.pi * Complex.I * p + (q : ℂ) / 2)
      (Real.pi * Complex.I * p - (q : ℂ) / 2)

private lemma exp_neg_pi_sq_nu_mul_le {p q : ℤ} (hpq : (p, q) ≠ (0, 0)) {t : ℝ} (ht : 1 ≤ t) :
    Real.exp (-Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 * t) ≤
      Real.exp (-t / 4) * Real.exp (1 / 4) * Real.exp (-Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [quarter_le_pi_sq_mul_norm_nuCoeff_sq hpq])

private lemma tendsto_exp_neg_div_four : Tendsto (fun r : ℝ ↦ Real.exp (-r / 4)) atTop (𝓝 0) :=
  (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))).congr fun r ↦ by
      dsimp; congr 1; ring

private def negModeEquiv : NonzeroMode ≃ NonzeroMode :=
  let f : NonzeroMode → NonzeroMode := fun pq ↦ ⟨(-pq.1.1, -pq.1.2), fun h ↦ pq.2 <|
    Prod.ext (neg_eq_zero.mp (congrArg Prod.fst h)) (neg_eq_zero.mp (congrArg Prod.snd h))⟩
  ⟨f, f, fun _ ↦ Subtype.ext (Prod.ext (neg_neg _) (neg_neg _)),
    fun _ ↦ Subtype.ext (Prod.ext (neg_neg _) (neg_neg _))⟩

private lemma tsum_nonzeroMode_add_zero {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    {f : ℤ × ℤ → F} (hf : Summable f) :
    f (0, 0) + ∑' pq : NonzeroMode, f pq.1 = ∑' pq : ℤ × ℤ, f pq := by
  have h1 := hf.sum_add_tsum_subtype_compl ({(0, 0)} : Finset (ℤ × ℤ))
  let e : {x : ℤ × ℤ // x ∉ ({(0, 0)} : Finset (ℤ × ℤ))} ≃ NonzeroMode :=
    Equiv.subtypeEquivRight fun x ↦ by simp [Finset.mem_singleton]
  rw [Finset.sum_singleton] at h1
  rw [← e.tsum_eq (fun pq : NonzeroMode ↦ f pq.1)]; exact h1

/-! ### 1. Fiber Potential `F_η`, Fourier Expansion, and Joint `C^∞` Smoothness -/

/-- Fourier-series definition of the fiber potential `F_η(t, w)` (`\eqref{eq:heat-potential}`). -/
def fiberPotential (η t : ℝ) (w : EllipticFiber) : ℝ :=
  -(η / Real.pi ^ 2) * ∑' pq : {pq : ℤ × ℤ // pq ≠ (0, 0)},
    (Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t) /
      ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2) * (ellipticChar pq.1.1 pq.1.2 w).re

/-- Definitional formula for `fiberPotential`. -/
theorem fiberPotential_def (η t : ℝ) (w : EllipticFiber) :
    fiberPotential η t w =
      -(η / Real.pi ^ 2) * ∑' pq : {pq : ℤ × ℤ // pq ≠ (0, 0)},
        (Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t) /
          ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2) * (ellipticChar pq.1.1 pq.1.2 w).re := by
  rw [fiberPotential]

/-- Lift to `ℂ` of the fiber potential `F_η(t, w)`. -/
def fiberPotentialLift (η t : ℝ) (z : ℂ) : ℝ :=
  -(η / Real.pi ^ 2) * ∑' pq : {pq : ℤ × ℤ // pq ≠ (0, 0)},
    (Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t) /
      ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2) * (ellipticCharLift pq.1.1 pq.1.2 z).re

/-- Definitional formula for `fiberPotentialLift`. -/
theorem fiberPotentialLift_def (η t : ℝ) (z : ℂ) :
    fiberPotentialLift η t z =
      -(η / Real.pi ^ 2) * ∑' pq : {pq : ℤ × ℤ // pq ≠ (0, 0)},
        (Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t) /
          ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2) * (ellipticCharLift pq.1.1 pq.1.2 z).re := by
  rw [fiberPotentialLift]

/-- Evaluating `fiberPotential η t` at `ellipticProj z`. -/
@[simp, grind =]
theorem fiberPotential_ellipticProj (η t : ℝ) (z : ℂ) :
    fiberPotential η t (ellipticProj z) = fiberPotentialLift η t z := by
  rw [fiberPotential_def, fiberPotentialLift_def]; simp_rw [ellipticChar_ellipticProj]

/-- Linearity of `fiberPotential` in `η`. -/
theorem fiberPotential_eq_mul_one (η t : ℝ) (w : EllipticFiber) :
    fiberPotential η t w = η * fiberPotential 1 t w := by
  rw [fiberPotential_def, fiberPotential_def]; ring

/-- Linearity of `fiberPotentialLift` in `η`. -/
theorem fiberPotentialLift_eq_mul_one (η t : ℝ) (z : ℂ) :
    fiberPotentialLift η t z = η * fiberPotentialLift 1 t z := by
  rw [fiberPotentialLift_def, fiberPotentialLift_def]; ring

/-- Polynomial-weighted summability over nonzero Fourier modes divided by `|ν_{p,q}|²`. -/
theorem summable_norm_nuCoeff_pow_mul_exp_div {t₀ : ℝ} (ht₀ : 0 < t₀) (k : ℕ) :
    Summable fun pq : {pq : ℤ × ℤ // pq ≠ (0, 0)} ↦
      ‖nuCoeff pq.1.1 pq.1.2‖ ^ k *
        (Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t₀) /
          ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2) := by
  refine (((summable_norm_nuCoeff_pow_mul_exp ht₀ k).subtype
    (fun pq : ℤ × ℤ ↦ pq ≠ (0, 0))).mul_left (4 * Real.pi ^ 2)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun pq ↦ ?_
  rw [div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inv_norm_nuCoeff_sq_le pq.2)
    (Real.exp_pos _).le) (by positivity)).trans_eq (by dsimp only [Function.comp_apply]; ring)

private lemma tsum_im_symm_eq_zero {c : NonzeroMode → ℝ}
    (hsymm : ∀ pq : NonzeroMode, c (negModeEquiv pq) = c pq) (w : EllipticFiber) :
    ∑' pq : NonzeroMode, c pq * (ellipticChar pq.1.1 pq.1.2 w).im = 0 := by
  have hneg : (∑' pq : NonzeroMode, c pq * (ellipticChar pq.1.1 pq.1.2 w).im) =
      -∑' pq : NonzeroMode, c pq * (ellipticChar pq.1.1 pq.1.2 w).im := by
    conv_lhs => rw [← negModeEquiv.tsum_eq]
    rw [← tsum_neg]; refine tsum_congr fun pq ↦ ?_
    have hsym := hsymm pq; dsimp only [negModeEquiv, Equiv.coe_fn_mk] at hsym ⊢
    rw [hsym, ellipticChar_neg, Complex.star_def, Complex.conj_im]; ring
  linarith

/-- Complex Fourier series representation of `fiberPotential η t w` for `0 < t`. -/
theorem fiberPotential_complex_eq_tsum (η : ℝ) {t : ℝ} (ht : 0 < t) (w : EllipticFiber) :
    (fiberPotential η t w : ℂ) =
      -(η / Real.pi ^ 2 : ℂ) * ∑' pq : {pq : ℤ × ℤ // pq ≠ (0, 0)},
        ((Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t) /
          ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 : ℝ) : ℂ) * ellipticChar pq.1.1 pq.1.2 w := by
  let c : NonzeroMode → ℝ := fun pq ↦
    Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t) / ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2
  have hc_norm : Summable fun pq : NonzeroMode ↦ |c pq| :=
    (summable_norm_nuCoeff_pow_mul_exp_div ht 0).congr fun pq ↦ by
      dsimp only [c]
      rw [pow_zero, one_mul, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg _))]
  have hc_C : Summable fun pq : NonzeroMode ↦ (c pq : ℂ) * ellipticChar pq.1.1 pq.1.2 w :=
    Summable.of_norm_bounded hc_norm fun pq ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ellipticChar, mul_one]
  have him := tsum_im_symm_eq_zero (c := c) (fun pq ↦ by
    dsimp [c, negModeEquiv, Equiv.coe_fn_mk]; rw [norm_nuCoeff_neg]) w
  rw [fiberPotential_def, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_pow, show (∑' pq : NonzeroMode, (c pq : ℂ) * ellipticChar pq.1.1 pq.1.2 w) =
      ((∑' pq : NonzeroMode, c pq * (ellipticChar pq.1.1 pq.1.2 w).re : ℝ) : ℂ) from
    Complex.ext (by rw [Complex.re_tsum hc_C, Complex.ofReal_re]
                    exact tsum_congr fun pq ↦ Complex.re_ofReal_mul _ _)
      (by rw [Complex.im_tsum hc_C, Complex.ofReal_im, ← him]
          exact tsum_congr fun pq ↦ Complex.im_ofReal_mul _ _)]

private def leftClamp (t₀ r : ℝ) : ℝ :=
  t₀ / 2 + (r - t₀ / 2) * Real.smoothTransition ((r - t₀ / 4) / (t₀ / 4))

private lemma contDiff_leftClamp (t₀ : ℝ) : ContDiff ℝ ∞ (leftClamp t₀) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

private lemma leftClamp_eq_self {t₀ r : ℝ} (ht₀ : 0 < t₀) (hr : t₀ / 2 ≤ r) :
    leftClamp t₀ r = r := by
  have h1 : 1 ≤ (r - t₀ / 4) / (t₀ / 4) := (one_le_div (by positivity)).mpr (by linarith)
  simp [leftClamp, Real.smoothTransition.one_of_one_le h1]

private lemma leftClamp_eq_const {t₀ r : ℝ} (ht₀ : 0 < t₀) (hr : r ≤ t₀ / 4) :
    leftClamp t₀ r = t₀ / 2 := by
  have h0 : (r - t₀ / 4) / (t₀ / 4) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  simp [leftClamp, Real.smoothTransition.zero_of_nonpos h0]

private lemma quarter_le_leftClamp {t₀ r : ℝ} (ht₀ : 0 < t₀) : t₀ / 4 ≤ leftClamp t₀ r := by
  rcases le_or_gt r (t₀ / 4) with hr | hr
  · rw [leftClamp_eq_const ht₀ hr]; linarith
  · rcases le_or_gt (t₀ / 2) r with hr2 | hr2
    · rw [leftClamp_eq_self ht₀ hr2]; linarith
    · dsimp only [leftClamp]; nlinarith [Real.smoothTransition.nonneg ((r - t₀ / 4) / (t₀ / 4)),
        Real.smoothTransition.le_one ((r - t₀ / 4) / (t₀ / 4))]

private lemma exists_bound_iteratedFDeriv_leftClamp {t₀ : ℝ} (ht₀ : 0 < t₀) {i : ℕ} (hi : 1 ≤ i) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, ‖iteratedFDeriv ℝ i (leftClamp t₀) r‖ ≤ M := by
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := t₀ / 4) (b := t₀ / 2)).exists_bound_of_continuousOn
    ((contDiff_leftClamp t₀).continuous_iteratedFDeriv (by simp)).norm.continuousOn
  refine ⟨max M₁ 1, by positivity, fun r ↦ ?_⟩
  by_cases hmem : r ∈ Set.Icc (t₀ / 4) (t₀ / 2)
  · exact le_trans (by simpa using hM₁ r hmem) (le_max_left _ _)
  · rcases lt_or_ge r (t₀ / 4) with hlt | hge
    · have hev : leftClamp t₀ =ᶠ[𝓝 r] fun _ ↦ t₀ / 2 :=
        Eventually.mono (isOpen_Iio.mem_nhds hlt) fun _ hu ↦ leftClamp_eq_const ht₀ hu.le
      rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        iteratedDeriv_const, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), norm_zero]
      exact le_trans zero_le_one (le_max_right _ _)
    · have hev : leftClamp t₀ =ᶠ[𝓝 r] id := Eventually.mono
        (isOpen_Ioi.mem_nhds (lt_of_not_ge fun h ↦ hmem ⟨hge, h⟩))
        fun _ hu ↦ leftClamp_eq_self ht₀ hu.le
      rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        iteratedDeriv_id]
      exact (show ‖if i = 0 then r else if i = 1 then (1 : ℝ) else 0‖ ≤ 1 by
        split_ifs <;> first | omega | norm_num).trans (le_max_right _ _)

private lemma iteratedDeriv_exp_neg_mul_real (c : ℝ) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun x : ℝ ↦ Real.exp (-c * x)) u = (-c) ^ k * Real.exp (-c * u) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun x : ℝ ↦ Real.exp (-c * x)) =
      fun x ↦ (-c) ^ k * Real.exp (-c * x) from funext ih]
    rw [((((hasDerivAt_id' u).const_mul (-c)).exp).const_mul ((-c) ^ k)).deriv]
    simp only [mul_one, pow_succ]; ring

private lemma exists_bound_iteratedFDeriv_exp_leftClamp {t₀ : ℝ} (ht₀ : 0 < t₀) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℝ), 0 ≤ c → ∀ r : ℝ,
      ‖iteratedFDeriv ℝ k (fun s ↦ Real.exp (-c * leftClamp t₀ s)) r‖ ≤
        C * (1 + c) ^ k * Real.exp (-c * (t₀ / 4)) := by
  let M_fn : ℕ → ℝ := fun i ↦ if hi : 1 ≤ i then
    (exists_bound_iteratedFDeriv_leftClamp ht₀ hi).choose else 0
  have hM0 (i : ℕ) : 0 ≤ M_fn i := by
    by_cases hi : 1 ≤ i
    · simpa [M_fn, hi] using (exists_bound_iteratedFDeriv_leftClamp ht₀ hi).choose_spec.1
    · simp [M_fn, hi]
  let D : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), M_fn i
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hM0 j)
  refine ⟨(k.factorial : ℝ) * D ^ k,
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_trans zero_le_one hD1) _), fun c hc r ↦ ?_⟩
  refine (norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := fun u : ℝ ↦ Real.exp (-c * u))
    (f := leftClamp t₀) ((contDiff_const.mul contDiff_id).exp) (contDiff_leftClamp t₀)
    (n := k) (by simp) r (C := (1 + c) ^ k * Real.exp (-c * (t₀ / 4))) (D := D)
    (fun i hi ↦ ?_) (fun i hi1 hi ↦ ?_)).trans_eq (by simp [mul_assoc, mul_left_comm, mul_comm])
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_neg_mul_real,
      Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg hc, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul ((pow_le_pow_left₀ hc (by linarith) i).trans (pow_le_pow_right₀ (by linarith)
      hi)) (Real.exp_le_exp.mpr (by nlinarith [quarter_le_leftClamp ht₀ (r := r)]))
      (Real.exp_pos _).le (by positivity)
  · have hM : ‖iteratedFDeriv ℝ i (leftClamp t₀) r‖ ≤ M_fn i := by
      simpa [M_fn, hi1] using (exists_bound_iteratedFDeriv_leftClamp ht₀ hi1).choose_spec.2 r
    have hMi : M_fn i ≤ D := by
      linarith [Finset.single_le_sum (fun j _ ↦ hM0 j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))]
    exact hM.trans (hMi.trans (le_self_pow₀ hD1 (Nat.one_le_iff_ne_zero.mp hi1)))

private def potCharPhaseCLM (p q : ℤ) : ℂ →L[ℝ] ℂ :=
  (2 * Real.pi * Complex.I * p) • (Complex.ofRealCLM.comp Complex.reCLM) +
    (Complex.I * q) • (Complex.ofRealCLM.comp Complex.imCLM)

private lemma potCharPhaseCLM_apply (p q : ℤ) (z : ℂ) :
    potCharPhaseCLM p q z = 2 * Real.pi * Complex.I * p * z.re + Complex.I * q * z.im := by
  simp [potCharPhaseCLM, smul_eq_mul, mul_assoc]

private lemma norm_potCharPhaseCLM_le (p q : ℤ) :
    ‖potCharPhaseCLM p q‖ ≤ 4 * Real.pi * ‖nuCoeff p q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  rw [potCharPhaseCLM_apply]
  have h1 : ‖2 * Real.pi * Complex.I * p * z.re‖ ≤ 2 * Real.pi * ‖nuCoeff p q‖ * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (norm_two_pi_I_mul_le p q) (Complex.abs_re_le_norm z) (abs_nonneg _)
      (by positivity)
  have h2 : ‖Complex.I * q * z.im‖ ≤ 2 * Real.pi * ‖nuCoeff p q‖ * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (norm_I_mul_le p q) (Complex.abs_im_le_norm z) (abs_nonneg _) (by positivity)
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private def potCharDerivOp (L : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip L).comp (ContinuousLinearMap.mul ℝ ℂ)

private lemma norm_iteratedFDeriv_ellipticCharLift_le' (p q : ℤ) (k : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ k (ellipticCharLift p q) z‖ ≤ ‖potCharPhaseCLM p q‖ ^ k := by
  induction k generalizing z with
  | zero => rw [norm_iteratedFDeriv_zero, pow_zero]; exact (norm_ellipticCharLift p q z).le
  | succ k ih =>
    have hfderiv : fderiv ℝ (ellipticCharLift p q) =
        potCharDerivOp (potCharPhaseCLM p q) ∘ ellipticCharLift p q := by
      ext u v
      have hfn : ellipticCharLift p q = fun y ↦ Complex.exp (potCharPhaseCLM p q y) :=
        funext fun y ↦ by rw [ellipticCharLift_def, potCharPhaseCLM_apply]
      rw [hfn, Function.comp_apply, ((potCharPhaseCLM p q).hasFDerivAt.cexp).fderiv,
        congrFun hfn.symm u]; simp [potCharDerivOp, smul_eq_mul]
    have hop : ‖potCharDerivOp (potCharPhaseCLM p q)‖ ≤ ‖potCharPhaseCLM p q‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
          change ‖w * potCharPhaseCLM p q v‖ ≤ ‖potCharPhaseCLM p q‖ * ‖w‖ * ‖v‖; rw [norm_mul]
          exact (mul_le_mul_of_nonneg_left ((potCharPhaseCLM p q).le_opNorm v)
            (norm_nonneg _)).trans_eq (by ring)
    rw [← norm_iteratedFDeriv_fderiv, hfderiv]
    exact ((potCharDerivOp (potCharPhaseCLM p q)).norm_iteratedFDeriv_comp_left
      ((contDiff_ellipticCharLift p q).contDiffAt (x := z)) (n := k) (by simp)).trans
      ((mul_le_mul hop (ih z) (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))

private lemma norm_iteratedFDeriv_ellipticCharLift_re_le' (p q : ℤ) (k : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ k (fun u ↦ (ellipticCharLift p q u).re) z‖ ≤
      (4 * Real.pi * ‖nuCoeff p q‖) ^ k :=
  (Complex.reCLM.norm_iteratedFDeriv_comp_left
    ((contDiff_ellipticCharLift p q).contDiffAt (x := z)) (n := k) (by simp)).trans
    ((mul_le_mul (Complex.reCLM.opNorm_le_bound zero_le_one fun w ↦ by
      simpa using Complex.abs_re_le_norm w) (norm_iteratedFDeriv_ellipticCharLift_le' p q k z)
      (norm_nonneg _) zero_le_one).trans
      (by rw [one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_potCharPhaseCLM_le p q) k))

private lemma norm_iteratedFDeriv_comp_clm_le' {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : G →L[ℝ] E) (hL : ∀ v : G, ‖L v‖ ≤ ‖v‖) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (x : G) : ‖iteratedFDeriv ℝ k (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ k f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right hf x (by simp)]
  exact ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦
    ((iteratedFDeriv ℝ k f (L x)).le_opNorm (fun i ↦ L (m i))).trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hL (m j)) (norm_nonneg _))

private lemma pow_add_le_two_pow_mul' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  refine (pow_le_pow_left₀ (add_nonneg ha hb)
    (by linarith [le_max_left a b, le_max_right a b] : a + b ≤ 2 * max a b) k).trans ?_
  rw [mul_pow]; gcongr
  rcases le_total a b with h1 | h1 <;> simp [h1, pow_nonneg ha, pow_nonneg hb]

private lemma pow_le_one_add_pow' {r : ℝ} (hr0 : 0 ≤ r) {a m : ℕ} (ham : a ≤ m) :
    r ^ a ≤ 1 + r ^ m := by
  rcases le_or_gt r 1 with hr | hr
  · exact le_add_of_le_of_nonneg (pow_le_one₀ hr0 hr) (pow_nonneg hr0 m)
  · exact le_add_of_nonneg_of_le zero_le_one (pow_le_pow_right₀ hr.le ham)

private lemma norm_iteratedFDeriv_exp_mul_char_le {k : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (pq : NonzeroMode) (x : ℝ × ℂ) {A : ℕ → ℝ} (hA : ∀ i, 0 ≤ A i) {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (hf_bd : ∀ i ≤ k,
      ‖iteratedFDeriv ℝ i (fun s ↦ Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * f s))
        x.1‖ ≤ A i * (1 + ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2) ^ i * E₀) :
    ‖iteratedFDeriv ℝ k (fun y : ℝ × ℂ ↦
        (Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * f y.1) /
          ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2) * (ellipticCharLift pq.1.1 pq.1.2 y.2).re) x‖ ≤
      (∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * A i * (4 * Real.pi) ^ (k - i) * 2 ^ (i + 1)) *
        (1 + ‖nuCoeff pq.1.1 pq.1.2‖ ^ (2 * k)) * (E₀ / ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2) := by
  let r := ‖nuCoeff pq.1.1 pq.1.2‖
  let a : ℝ × ℂ → ℝ := fun y ↦ Real.exp (-Real.pi ^ 2 * r ^ 2 * f y.1) / r ^ 2
  let b : ℝ × ℂ → ℝ := fun y ↦ (ellipticCharLift pq.1.1 pq.1.2 y.2).re
  refine (norm_iteratedFDeriv_mul_le ((contDiff_const.mul (hf.comp contDiff_fst)).exp.div_const _)
    (Complex.reCLM.contDiff.comp ((contDiff_ellipticCharLift pq.1.1 pq.1.2).comp contDiff_snd))
    x (by simp : (k : ℕ∞ω) ≤ ∞)).trans ?_
  have hfst {i : ℕ} (hi : i ≤ k) :
      ‖iteratedFDeriv ℝ i a x‖ ≤ A i * (1 + r ^ 2) ^ i * (E₀ / r ^ 2) := by
    have ha1 := (contDiff_const (c := -Real.pi ^ 2 * r ^ 2).mul hf).exp
    rw [show a = (r ^ 2)⁻¹ •
        ((fun s ↦ Real.exp (-Real.pi ^ 2 * r ^ 2 * f s)) ∘ ContinuousLinearMap.fst ℝ ℝ ℂ) from
      funext fun y ↦ by simp [a, div_eq_mul_inv, mul_comm], iteratedFDeriv_const_smul_apply
      ((ha1.comp (ContinuousLinearMap.fst ℝ ℝ ℂ).contDiff).contDiffAt.of_le (by simp)),
      norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((norm_iteratedFDeriv_comp_clm_le'
      (ContinuousLinearMap.fst ℝ ℝ ℂ) (fun y ↦ le_max_left ‖y.1‖ ‖y.2‖) ha1 i x).trans
      (hf_bd i hi)) (by positivity)).trans_eq (by rw [div_eq_mul_inv]; ring)
  have hsnd (i : ℕ) : ‖iteratedFDeriv ℝ (k - i) b x‖ ≤ (4 * Real.pi * r) ^ (k - i) :=
    (norm_iteratedFDeriv_comp_clm_le' (ContinuousLinearMap.snd ℝ ℝ ℂ)
      (fun y ↦ le_max_right ‖y.1‖ ‖y.2‖)
      (Complex.reCLM.contDiff.comp (contDiff_ellipticCharLift pq.1.1 pq.1.2)) (k - i) x).trans
      (norm_iteratedFDeriv_ellipticCharLift_re_le' pq.1.1 pq.1.2 (k - i) x.2)
  refine (Finset.sum_le_sum fun i hi ↦ ?_).trans_eq (by rw [← Finset.sum_mul, ← Finset.sum_mul])
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hr0 : 0 ≤ r := norm_nonneg _
  have hpow1 : (1 + r ^ 2) ^ i ≤ 2 ^ i * (1 + r ^ (2 * i)) := by
    simpa [← pow_mul, one_pow] using pow_add_le_two_pow_mul' zero_le_one (sq_nonneg r) i
  have hpow2 : (1 + r ^ (2 * i)) * r ^ (k - i) ≤ 2 * (1 + r ^ (2 * k)) := by
    have ha' := pow_le_one_add_pow' hr0 (show k - i ≤ 2 * k by omega)
    have hb' : r ^ (2 * i) * r ^ (k - i) ≤ 1 + r ^ (2 * k) := by
      rw [← pow_add]; exact pow_le_one_add_pow' hr0 (by omega)
    nlinarith
  have hprod : (1 + r ^ 2) ^ i * r ^ (k - i) ≤ 2 ^ (i + 1) * (1 + r ^ (2 * k)) :=
    (mul_le_mul_of_nonneg_right hpow1 (pow_nonneg hr0 _)).trans
      ((by ring : 2 ^ i * (1 + r ^ (2 * i)) * r ^ (k - i) =
        2 ^ i * ((1 + r ^ (2 * i)) * r ^ (k - i))).le.trans
        ((mul_le_mul_of_nonneg_left hpow2 (by positivity)).trans_eq (by ring)))
  have hAi := hA i
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hfst hik) (Nat.cast_nonneg _)) (hsnd i)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_pow, show (k.choose i : ℝ) * (A i * (1 + r ^ 2) ^ i * (E₀ / r ^ 2)) *
      ((4 * Real.pi) ^ (k - i) * r ^ (k - i)) = (k.choose i : ℝ) * A i *
        (4 * Real.pi) ^ (k - i) * ((1 + r ^ 2) ^ i * r ^ (k - i)) * (E₀ / r ^ 2) by ring]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by positivity))
    (by positivity)).trans_eq (by ring)

private def potClampTerm (t₀ : ℝ) (pq : NonzeroMode) (x : ℝ × ℂ) : ℝ :=
  (Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * leftClamp t₀ x.1) /
    ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2) * (ellipticCharLift pq.1.1 pq.1.2 x.2).re

private lemma contDiff_potClampTerm (t₀ : ℝ) (pq : NonzeroMode) :
    ContDiff ℝ ∞ (potClampTerm t₀ pq) :=
  (((contDiff_const.mul ((contDiff_leftClamp t₀).comp contDiff_fst)).exp).div_const _).mul
    (Complex.reCLM.contDiff.comp ((contDiff_ellipticCharLift pq.1.1 pq.1.2).comp contDiff_snd))

private lemma leftClamp_series_smooth_bounds {t₀ : ℝ} (ht₀ : 0 < t₀) (k : ℕ) :
    ∃ v : NonzeroMode → ℝ, Summable v ∧
      ∀ (pq : NonzeroMode) (x : ℝ × ℂ), ‖iteratedFDeriv ℝ k (potClampTerm t₀ pq) x‖ ≤ v pq := by
  choose Ck hCk0 hCk using fun i ↦ exists_bound_iteratedFDeriv_exp_leftClamp ht₀ i
  let A : ℕ → ℝ := fun i ↦ Ck i * Real.pi ^ (2 * i)
  let M : ℝ := ∑ i ∈ Finset.range (k + 1),
    (k.choose i : ℝ) * A i * (4 * Real.pi) ^ (k - i) * 2 ^ (i + 1)
  refine ⟨fun pq ↦ M * (1 + ‖nuCoeff pq.1.1 pq.1.2‖ ^ (2 * k)) *
      (Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * (t₀ / 4)) /
        ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2),
    (((summable_norm_nuCoeff_pow_mul_exp_div (by positivity : 0 < t₀ / 4) 0).add
      (summable_norm_nuCoeff_pow_mul_exp_div (by positivity : 0 < t₀ / 4) (2 * k))).mul_left
      M).congr fun pq ↦ by simp only [pow_zero, one_mul]; ring, fun pq x ↦ ?_⟩
  have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  refine norm_iteratedFDeriv_exp_mul_char_le (contDiff_leftClamp t₀) pq x
    (fun i ↦ by have := hCk0 i; positivity) (Real.exp_pos _).le fun i _ ↦ ?_
  have h1 := hCk i (Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2) (by positivity) x.1
  simp only [neg_mul] at h1 ⊢
  have hpow : (1 + Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2) ^ i ≤
      Real.pi ^ (2 * i) * (1 + ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2) ^ i := by
    rw [show Real.pi ^ (2 * i) * (1 + ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2) ^ i =
      (Real.pi ^ 2 * (1 + ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2)) ^ i by rw [pow_mul, mul_pow]]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) i
  exact h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (hCk0 i))
    (Real.exp_pos _).le).trans_eq (by dsimp only [A]; ring))

private lemma eventuallyEq_fiberPotentialLift_clamp (η : ℝ) {t₀ t : ℝ} (ht₀ : 0 < t₀)
    (ht : t₀ / 2 < t) (z : ℂ) :
    Function.uncurry (fiberPotentialLift η) =ᶠ[𝓝 (t, z)]
      fun x : ℝ × ℂ ↦ -(η / Real.pi ^ 2) * ∑' pq : NonzeroMode, potClampTerm t₀ pq x := by
  filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds
    (⟨Set.mem_Ioi.mpr ht, trivial⟩ : (t, z) ∈ Set.Ioi (t₀ / 2) ×ˢ Set.univ)] with x hx
  change fiberPotentialLift η x.1 x.2 = -(η / Real.pi ^ 2) * ∑' pq, potClampTerm t₀ pq x
  rw [fiberPotentialLift_def]; congr 2 with pq
  dsimp only [potClampTerm]; rw [leftClamp_eq_self ht₀ hx.1.le]

/-- Joint `C^∞` smoothness of `(t, z) ↦ fiberPotentialLift η t z` on `(0, ∞) × ℂ`. -/
theorem contDiffOn_fiberPotentialLift (η : ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (fiberPotentialLift η)) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  have h1 : ContDiffOn ℝ ∞ (Function.uncurry (fiberPotentialLift 1))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    intro ⟨t, z⟩ ⟨ht, _⟩; change 0 < t at ht
    choose v hv_sum hv_le using fun k ↦ leftClamp_series_smooth_bounds ht k
    exact (((contDiff_const.mul (contDiff_tsum (contDiff_potClampTerm t) (fun k _ ↦ hv_sum k)
      fun k pq x _ ↦ hv_le k pq x)).contDiffAt).congr_of_eventuallyEq
      (eventuallyEq_fiberPotentialLift_clamp 1 ht (half_lt_self ht) z)).contDiffWithinAt
  rw [show Function.uncurry (fiberPotentialLift η) =
      fun x : ℝ × ℂ ↦ η * Function.uncurry (fiberPotentialLift 1) x from
    funext fun ⟨t, z⟩ ↦ fiberPotentialLift_eq_mul_one η t z]
  exact contDiffOn_const.mul h1

/-- Joint `C^∞` smoothness of `(t, w) ↦ fiberPotential η t w` on `(0, ∞) × EllipticFiber`. -/
theorem contMDiffOn_fiberPotential (η : ℝ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (fiberPotential η))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  have hq_loc : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map (id : ℝ → ℝ) ellipticProj) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph.prodMap
      (isLocalDiffeomorph_ellipticProj.restrictScalars ℝ)
  intro ⟨t, w⟩ ⟨ht, _⟩
  induction w using Quotient.inductionOn with | h z =>
  have hloc := hq_loc (t, z)
  have hcomp : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (fiberPotentialLift η) ∘ hloc.localInverse) (t, ellipticProj z) :=
    ((show ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (fiberPotentialLift η))
        (hloc.localInverse (t, ellipticProj z)) by
      have hinv : hloc.localInverse (t, ellipticProj z) = (t, z) :=
        hloc.localInverse_left_inv hloc.localInverse_mem_target
      rw [hinv]
      exact ((contDiffOn_fiberPotentialLift η).contDiffAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)).contMDiffAt).comp
      (t, ellipticProj z) hloc.contMDiffAt_localInverse)
  have hev : Function.uncurry (fiberPotential η) =ᶠ[𝓝 (t, ellipticProj z)]
      Function.uncurry (fiberPotentialLift η) ∘ hloc.localInverse := by
    filter_upwards [hloc.localInverse_eventuallyEq_right] with y hy
    change fiberPotential η y.1 y.2 =
      fiberPotentialLift η (hloc.localInverse y).1 (hloc.localInverse y).2
    have hy1 : (hloc.localInverse y).1 = y.1 := congrArg Prod.fst hy
    have hy2 : ellipticProj (hloc.localInverse y).2 = y.2 := congrArg Prod.snd hy
    rw [← hy1, ← hy2, fiberPotential_ellipticProj]
  exact (hcomp.congr_of_eventuallyEq hev).contMDiffWithinAt

/-- Smoothness of `fiberPotential η t : EllipticFiber → ℝ` for fixed `0 < t`. -/
theorem contMDiff_fiberPotential (η : ℝ) {t : ℝ} (ht : 0 < t) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fiberPotential η t) := fun w ↦
  ((contMDiffOn_fiberPotential η).contMDiffAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨Set.mem_Ioi.mpr ht, trivial⟩)).comp w
    (contMDiffAt_const.prodMk contMDiffAt_id)

/-! ### 2. Heat Identity `\cref{lem:heat-fiber}` (1), Integral Formula, and `t`-Derivatives -/

private lemma heatKernel_sub_one_eq_tsum {t : ℝ} (ht : 0 < t) (w : EllipticFiber) :
    heatKernel t w - 1 =
      ∑' pq : NonzeroMode,
        Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t) *
          (ellipticChar pq.1.1 pq.1.2 w).re := by
  let f : ℤ × ℤ → ℝ := fun pq ↦
    Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 * t) * (ellipticChar pq.1 pq.2 w).re
  have hf_sum : Summable f := Summable.of_norm_bounded (summable_heatKernel_fourier_coeffs ht)
    fun pq ↦ by
      dsimp only [f]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_re_ellipticChar_le_one' _ _ w)
  have hts := tsum_nonzeroMode_add_zero hf_sum
  rw [show f (0, 0) = 1 by simp [f, nuCoeff_def], ← heatKernel_eq_tsum_fourier ht w] at hts
  linarith

private lemma hasDerivAt_tsum_exp_div_nuSq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {α t : ℝ} (hα : 0 < α) (ht : 0 < t) {K : ℝ} (_hK : 0 ≤ K) (m : ℕ)
    {a : NonzeroMode → F} (ha : ∀ pq : NonzeroMode, ‖a pq‖ ≤ K * ‖nuCoeff pq.1.1 pq.1.2‖ ^ m) :
    HasDerivAt (fun r : ℝ ↦ ∑' pq : NonzeroMode,
        (Real.exp (-α * Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * r) /
          ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2) • a pq)
      (∑' pq : NonzeroMode, (-α * Real.pi ^ 2 *
        Real.exp (-α * Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t)) • a pq) t := by
  let g : NonzeroMode → ℝ → F := fun pq r ↦ (Real.exp (-α * Real.pi ^ 2 *
    ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * r) / ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2) • a pq
  let g' : NonzeroMode → ℝ → F := fun pq r ↦ (-α * Real.pi ^ 2 *
    Real.exp (-α * Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * r)) • a pq
  let ug : NonzeroMode → ℝ := fun pq ↦ α * Real.pi ^ 2 * K * (‖nuCoeff pq.1.1 pq.1.2‖ ^ m *
    Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * (α * (t / 2))))
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioi (t / 2)) (g := g) (g' := g')
    (u := ug) (y₀ := t) (y := t)
    ((((summable_norm_nuCoeff_pow_mul_exp (by positivity : 0 < α * (t / 2)) m).subtype
      (fun pq : ℤ × ℤ ↦ pq ≠ (0, 0))).mul_left (α * Real.pi ^ 2 * K)).congr fun _ ↦ rfl)
    isOpen_Ioi (convex_Ioi (t / 2)).isPreconnected
    (fun pq r _ ↦ by
      have hnu : ‖nuCoeff pq.1.1 pq.1.2‖ ≠ 0 := (norm_nuCoeff_pos pq.2).ne'
      refine ((((hasDerivAt_id r).const_mul
        (-α * Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2)).exp).div_const
        (‖nuCoeff pq.1.1 pq.1.2‖ ^ 2) |>.smul_const (a pq)).congr_deriv ?_
      dsimp only [g']; congr 1; simp only [id_eq]; field_simp)
    (fun pq r hr ↦ by
      have hexp : Real.exp (-(α * Real.pi ^ 2) * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * r) ≤
          Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * (α * (t / 2))) :=
        Real.exp_le_exp.mpr ((mul_le_mul_of_nonpos_left (Set.mem_Ioi.mp hr).le
          (by rw [neg_mul, neg_nonpos]; positivity)).trans_eq (by ring))
      dsimp only [g', ug, Function.comp_apply]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, neg_mul, abs_neg,
        abs_of_pos (mul_pos hα (pow_pos Real.pi_pos 2)), abs_of_pos (Real.exp_pos _)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hexp (mul_nonneg hα.le (sq_nonneg _)))
        (ha pq) (norm_nonneg _) (by positivity)).trans_eq ?_; ring)
    (Set.mem_Ioi.mpr (by linarith))
    (Summable.of_norm_bounded ((summable_norm_nuCoeff_pow_mul_exp_div (mul_pos hα ht) m).mul_left
      K) fun pq ↦ by
        dsimp only [g]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg _)),
          show -α * Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t =
            -Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * (α * t) by ring]
        refine (mul_le_mul_of_nonneg_left (ha pq) (by positivity)).trans_eq ?_; ring)
    (Set.mem_Ioi.mpr (by linarith))

/-- Time derivative of `fiberPotential`: `HasDerivAt (r ↦ F_η(r, w)) (η * (k_t(w) - 1)) t`. -/
theorem hasDerivAt_fiberPotential (η : ℝ) {t : ℝ} (ht : 0 < t) (w : EllipticFiber) :
    HasDerivAt (fun r ↦ fiberPotential η r w) (η * (heatKernel t w - 1)) t := by
  have hd := (hasDerivAt_tsum_exp_div_nuSq (F := ℝ) one_pos ht zero_le_one 0
    (a := fun pq ↦ (ellipticChar pq.1.1 pq.1.2 w).re) fun pq ↦ by
      simpa using abs_re_ellipticChar_le_one' pq.1.1 pq.1.2 w).const_mul (-(η / Real.pi ^ 2))
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with r; symm; rw [fiberPotential_def]; congr 2 with pq
    simp only [smul_eq_mul, neg_one_mul]
  have hpi : Real.pi ^ 2 ≠ 0 := (pow_pos Real.pi_pos 2).ne'
  rw [show (∑' pq : NonzeroMode, (-1 * Real.pi ^ 2 *
        Real.exp (-1 * Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t)) •
        (ellipticChar pq.1.1 pq.1.2 w).re) = -Real.pi ^ 2 * (heatKernel t w - 1) by
      rw [heatKernel_sub_one_eq_tsum ht w, ← tsum_mul_left]
      exact tsum_congr fun pq ↦ by simp only [smul_eq_mul, neg_one_mul]; ring]
  field_simp

/-- Time derivative of `fiberPotential` (`\eqref{eq:heat-identity}`):
`(F_η)_t = η (k_t - 1)` for `0 < t`. -/
theorem deriv_fiberPotential (η : ℝ) {t : ℝ} (ht : 0 < t) (w : EllipticFiber) :
    deriv (fun r ↦ fiberPotential η r w) t = η * (heatKernel t w - 1) :=
  (hasDerivAt_fiberPotential η ht w).deriv

private lemma summable_char_deriv_terms {a : ℤ × ℤ → ℂ}
    (ha : Summable fun pq : ℤ × ℤ ↦ ‖a pq‖ * ‖nuCoeff pq.1 pq.2‖) (w : EllipticFiber) :
    (Summable fun pq : ℤ × ℤ ↦
        a pq * (2 * Real.pi * Complex.I * pq.1) * ellipticChar pq.1 pq.2 w) ∧
      (Summable fun pq : ℤ × ℤ ↦ a pq * (Complex.I * pq.2) * ellipticChar pq.1 pq.2 w) :=
  ⟨Summable.of_norm_bounded (ha.mul_left (2 * Real.pi)) fun ⟨p, q⟩ ↦ by
      rw [norm_mul, norm_mul, norm_ellipticChar, mul_one]
      exact (mul_le_mul_of_nonneg_left (norm_two_pi_I_mul_le p q) (norm_nonneg _)).trans_eq
        (by ring),
    Summable.of_norm_bounded (ha.mul_left (2 * Real.pi)) fun ⟨p, q⟩ ↦ by
      rw [norm_mul, norm_mul, norm_ellipticChar, mul_one]
      exact (mul_le_mul_of_nonneg_left (norm_I_mul_le p q) (norm_nonneg _)).trans_eq (by ring)⟩

private lemma fourier_fiberDerivRe_im {f : EllipticFiber → ℝ} {c : ℤ × ℤ → ℂ}
    (hc1 : Summable fun pq : ℤ × ℤ ↦ ‖c pq‖ * ‖nuCoeff pq.1 pq.2‖)
    (hc0 : Summable fun pq : ℤ × ℤ ↦ ‖c pq‖)
    (hf : ∀ z : ℂ, (f (ellipticProj z) : ℂ) = ∑' pq : ℤ × ℤ, c pq * ellipticCharLift pq.1 pq.2 z)
    (w : EllipticFiber) :
    (fiberDerivRe f w : ℂ) =
        ∑' pq : ℤ × ℤ, c pq * (2 * Real.pi * Complex.I * pq.1) * ellipticChar pq.1 pq.2 w ∧
      (fiberDerivIm f w : ℂ) =
        ∑' pq : ℤ × ℤ, c pq * (Complex.I * pq.2) * ellipticChar pq.1 pq.2 w := by
  induction w using Quotient.inductionOn with | h z =>
  let g : ℤ × ℤ → ℂ → ℂ := fun pq u ↦ c pq * ellipticCharLift pq.1 pq.2 u
  have hg1_sum : Summable fun pq : ℤ × ℤ ↦ ‖c pq‖ * (4 * Real.pi * ‖nuCoeff pq.1 pq.2‖) :=
    (hc1.mul_left (4 * Real.pi)).congr fun pq ↦ by ring
  have hg1_bd (pq : ℤ × ℤ) (u : ℂ) :
      ‖fderiv ℝ (g pq) u‖ ≤ ‖c pq‖ * (4 * Real.pi * ‖nuCoeff pq.1 pq.2‖) := by
    rw [← norm_iteratedFDeriv_one, show g pq = (c pq • ContinuousLinearMap.id ℝ ℂ) ∘
        ellipticCharLift pq.1 pq.2 from funext fun y ↦ by simp [g, smul_eq_mul]]
    exact ((c pq • ContinuousLinearMap.id ℝ ℂ).norm_iteratedFDeriv_comp_left
      ((contDiff_ellipticCharLift pq.1 pq.2).contDiffAt (x := u)) (n := 1) (by simp)).trans
      (mul_le_mul (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by simp)
        ((norm_iteratedFDeriv_ellipticCharLift_le' _ _ 1 u).trans
          (by simpa only [pow_one] using norm_potCharPhaseCLM_le pq.1 pq.2))
        (norm_nonneg _) (norm_nonneg _))
  have hsum_z : Summable fun pq : ℤ × ℤ ↦ c pq * ellipticCharLift pq.1 pq.2 z :=
    Summable.of_norm_bounded hc0 fun pq ↦ by rw [norm_mul, norm_ellipticCharLift, mul_one]
  have hfd_sum := hasFDerivAt_tsum (x₀ := z) hg1_sum (fun pq u ↦
    ((contDiff_const.mul (contDiff_ellipticCharLift pq.1 pq.2)).differentiable
      (by simp) u).hasFDerivAt) hg1_bd hsum_z z
  have hdiff_R : DifferentiableAt ℝ (fun u : ℂ ↦ f (ellipticProj u)) z :=
    (Complex.reCLM.differentiableAt.comp z hfd_sum.differentiableAt).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp [← funext hf])
  have h_re_C (v₀ : ℂ) : (fderiv ℝ (fun u : ℂ ↦ f (ellipticProj u)) z v₀ : ℂ) =
      ∑' pq : ℤ × ℤ, c pq * fderiv ℝ (ellipticCharLift pq.1 pq.2) z v₀ := by
    have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp z hdiff_R.hasFDerivAt).fderiv
    rw [show (Complex.ofRealCLM ∘ fun u : ℂ ↦ f (ellipticProj u)) = fun u ↦ ∑' pq, g pq u from
      funext hf, hfd_sum.fderiv] at hcomp
    change (Complex.ofRealCLM ∘SL fderiv ℝ (fun u : ℂ ↦ f (ellipticProj u)) z) v₀ = _
    rw [congrArg (· v₀) hcomp.symm]
    change (ContinuousLinearMap.apply ℝ ℂ v₀) (∑' pq : ℤ × ℤ, fderiv ℝ (g pq) z) = _
    rw [(ContinuousLinearMap.apply ℝ ℂ v₀).map_tsum
      (Summable.of_norm_bounded hg1_sum fun pq ↦ hg1_bd pq z)]
    refine tsum_congr fun pq ↦ ?_
    change (fderiv ℝ (fun u ↦ c pq * ellipticCharLift pq.1 pq.2 u) z) v₀ = _
    rw [(((contDiff_ellipticCharLift pq.1 pq.2).differentiable (by simp) z).hasFDerivAt.const_mul
      (c pq)).fderiv]; simp [smul_eq_mul]
  constructor
  · rw [fiberDerivRe_ellipticProj, h_re_C 1]; refine tsum_congr fun ⟨p, q⟩ ↦ ?_
    have hd := fiberDerivReC_ellipticChar p q (ellipticProj z)
    rw [fiberDerivReC_ellipticProj] at hd; simp_rw [ellipticChar_ellipticProj] at hd
    rw [hd, ellipticChar_ellipticProj]; ring
  · rw [fiberDerivIm_ellipticProj, h_re_C Complex.I]; refine tsum_congr fun ⟨p, q⟩ ↦ ?_
    have hd := fiberDerivImC_ellipticChar p q (ellipticProj z)
    rw [fiberDerivImC_ellipticProj] at hd; simp_rw [ellipticChar_ellipticProj] at hd
    rw [hd, ellipticChar_ellipticProj]; ring

private lemma fourier_fiberDel_delBar {f : EllipticFiber → ℝ} {c : ℤ × ℤ → ℂ}
    (hc1 : Summable fun pq : ℤ × ℤ ↦ ‖c pq‖ * ‖nuCoeff pq.1 pq.2‖)
    (hc0 : Summable fun pq : ℤ × ℤ ↦ ‖c pq‖)
    (hf : ∀ z : ℂ, (f (ellipticProj z) : ℂ) = ∑' pq : ℤ × ℤ, c pq * ellipticCharLift pq.1 pq.2 z)
    (w : EllipticFiber) :
    fiberDel f w = ∑' pq : ℤ × ℤ,
        c pq * (Real.pi * Complex.I * pq.1 + (pq.2 : ℂ) / 2) * ellipticChar pq.1 pq.2 w ∧
      fiberDelBar f w = ∑' pq : ℤ × ℤ,
        c pq * (Real.pi * Complex.I * pq.1 - (pq.2 : ℂ) / 2) * ellipticChar pq.1 pq.2 w := by
  have hd := fourier_fiberDerivRe_im hc1 hc0 hf w; have hs := summable_char_deriv_terms hc1 w
  constructor
  · rw [fiberDel_def, hd.1, hd.2, ← hs.2.tsum_mul_left,
      ← hs.1.tsum_sub (hs.2.mul_left Complex.I), ← tsum_mul_left]
    refine tsum_congr fun ⟨p, q⟩ ↦ ?_
    rw [show Complex.I * (c (p, q) * (Complex.I * ↑q) * ellipticChar p q w) =
      c (p, q) * Complex.I ^ 2 * ↑q * ellipticChar p q w by ring, Complex.I_sq]; ring
  · rw [fiberDelBar_def, hd.1, hd.2, ← hs.2.tsum_mul_left,
      ← hs.1.tsum_add (hs.2.mul_left Complex.I), ← tsum_mul_left]
    refine tsum_congr fun ⟨p, q⟩ ↦ ?_
    rw [show Complex.I * (c (p, q) * (Complex.I * ↑q) * ellipticChar p q w) =
      c (p, q) * Complex.I ^ 2 * ↑q * ellipticChar p q w by ring, Complex.I_sq]; ring

private lemma fourier_fiberLaplacian {f : EllipticFiber → ℝ} {c : ℤ × ℤ → ℂ}
    (hc2 : Summable fun pq : ℤ × ℤ ↦ ‖c pq‖ * ‖nuCoeff pq.1 pq.2‖ ^ 2)
    (hc1 : Summable fun pq : ℤ × ℤ ↦ ‖c pq‖ * ‖nuCoeff pq.1 pq.2‖)
    (hc0 : Summable fun pq : ℤ × ℤ ↦ ‖c pq‖)
    (hf : ∀ z : ℂ, (f (ellipticProj z) : ℂ) = ∑' pq : ℤ × ℤ, c pq * ellipticCharLift pq.1 pq.2 z)
    (w : EllipticFiber) :
    (fiberLaplacian f w : ℂ) = ∑' pq : ℤ × ℤ,
      (-((Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 : ℝ) : ℂ) * c pq) * ellipticChar pq.1 pq.2 w := by
  let cRe : ℤ × ℤ → ℂ := fun pq ↦ c pq * (2 * Real.pi * Complex.I * pq.1)
  let cIm : ℤ × ℤ → ℂ := fun pq ↦ c pq * (Complex.I * pq.2)
  have hsum_dir {d : ℤ × ℤ → ℂ}
      (hd : ∀ pq, ‖d pq‖ ≤ 2 * Real.pi * ‖c pq‖ * ‖nuCoeff pq.1 pq.2‖) :
      Summable (fun pq ↦ ‖d pq‖ * ‖nuCoeff pq.1 pq.2‖) ∧ Summable (fun pq ↦ ‖d pq‖) :=
    ⟨(hc2.mul_left (2 * Real.pi)).of_nonneg_of_le (fun _ ↦ by positivity) fun pq ↦
        (mul_le_mul_of_nonneg_right (hd pq) (norm_nonneg _)).trans_eq (by ring),
      (hc1.mul_left (2 * Real.pi)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun pq ↦
        (hd pq).trans_eq (by ring)⟩
  have hRe_s := hsum_dir (d := cRe) fun pq ↦ by
    rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (norm_two_pi_I_mul_le pq.1 pq.2)
      (norm_nonneg _)).trans_eq (by ring)
  have hIm_s := hsum_dir (d := cIm) fun pq ↦ by
    rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (norm_I_mul_le pq.1 pq.2)
      (norm_nonneg _)).trans_eq (by ring)
  have hRe := (fourier_fiberDerivRe_im (f := fiberDerivRe f) hRe_s.1 hRe_s.2 (fun z ↦ by
    simpa [ellipticChar_ellipticProj] using
      (fourier_fiberDerivRe_im hc1 hc0 hf (ellipticProj z)).1) w).1
  have hIm := (fourier_fiberDerivRe_im (f := fiberDerivIm f) hIm_s.1 hIm_s.2 (fun z ↦ by
    simpa [ellipticChar_ellipticProj] using
      (fourier_fiberDerivRe_im hc1 hc0 hf (ellipticProj z)).2) w).2
  rw [fiberLaplacian_def, ← fiberDerivRe_def, ← fiberDerivIm_def, Complex.ofReal_mul,
    Complex.ofReal_add, hRe, hIm, ← (summable_char_deriv_terms hRe_s.1 w).1.tsum_add
      (summable_char_deriv_terms hIm_s.1 w).2, ← tsum_mul_left]
  refine tsum_congr fun ⟨p, q⟩ ↦ ?_
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← show (4⁻¹ : ℂ) * ((2 * Real.pi * Complex.I * p) * (2 * Real.pi * Complex.I * p) +
        (Complex.I * q) * (Complex.I * q)) =
      -((Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 : ℝ) : ℂ) by
    rw [norm_nuCoeff_sq]; push_cast; field_simp; rw [Complex.I_sq]; ring]
  dsimp only [cRe, cIm]; push_cast; ring

private def potFourierCoeff (η t : ℝ) (pq : ℤ × ℤ) : ℂ :=
  if pq = (0, 0) then 0 else -(η / Real.pi ^ 2 : ℂ) *
    ((Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 * t) / ‖nuCoeff pq.1 pq.2‖ ^ 2 : ℝ) : ℂ)

private lemma summable_norm_potFourierCoeff_mul (η : ℝ) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Summable fun pq : ℤ × ℤ ↦ ‖potFourierCoeff η t pq‖ * ‖nuCoeff pq.1 pq.2‖ ^ k := by
  refine ((summable_norm_nuCoeff_pow_mul_exp ht k).mul_left (4 * |η|)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun pq ↦ ?_
  by_cases hpq : pq = (0, 0)
  · simp only [potFourierCoeff, hpq, ↓reduceIte, norm_zero, zero_mul]; positivity
  · dsimp only [potFourierCoeff]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq, norm_mul, norm_neg, Complex.norm_div,
      Complex.norm_real, Complex.norm_pow, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg _)), Real.norm_eq_abs,
      div_eq_mul_inv (Real.exp _)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (inv_norm_nuCoeff_sq_le hpq) (Real.exp_pos _).le) (by positivity))
      (by positivity)).trans_eq (by field_simp)

private lemma fiberPotential_complex_eq_tsum_all (η : ℝ) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    (fiberPotential η t (ellipticProj z) : ℂ) =
      ∑' pq : ℤ × ℤ, potFourierCoeff η t pq * ellipticCharLift pq.1 pq.2 z := by
  have hsum : Summable fun pq : ℤ × ℤ ↦ potFourierCoeff η t pq * ellipticCharLift pq.1 pq.2 z :=
    Summable.of_norm_bounded (by simpa using summable_norm_potFourierCoeff_mul η ht 0) fun pq ↦ by
      rw [norm_mul, norm_ellipticCharLift, mul_one]
  rw [fiberPotential_complex_eq_tsum η ht (ellipticProj z), ← tsum_nonzeroMode_add_zero hsum,
    show potFourierCoeff η t (0, 0) * ellipticCharLift 0 0 z = 0 by simp [potFourierCoeff],
    zero_add, ← tsum_mul_left]
  refine tsum_congr fun pq ↦ ?_; dsimp only [potFourierCoeff]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h pq.2, ellipticChar_ellipticProj]; ring

private lemma tsum_potFourierCoeff_mul (η : ℝ) {t : ℝ} (ht : 0 < t) {k : ℕ} {C : ℝ}
    (_hC : 0 ≤ C) (b : ℤ × ℤ → ℂ) (hb : ∀ p q : ℤ, ‖b (p, q)‖ ≤ C * ‖nuCoeff p q‖ ^ k)
    (w : EllipticFiber) :
    (∑' pq : ℤ × ℤ, potFourierCoeff η t pq * b pq * ellipticChar pq.1 pq.2 w) =
      -(η / Real.pi ^ 2 : ℂ) * ∑' pq : NonzeroMode,
        ((Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t) /
          ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 : ℝ) : ℂ) * b pq.1 * ellipticChar pq.1.1 pq.1.2 w := by
  have hsum : Summable fun pq : ℤ × ℤ ↦
      potFourierCoeff η t pq * b pq * ellipticChar pq.1 pq.2 w :=
    Summable.of_norm_bounded ((summable_norm_potFourierCoeff_mul η ht k).mul_left C)
      fun ⟨p, q⟩ ↦ by
        rw [norm_mul, norm_mul, norm_ellipticChar, mul_one]
        exact (mul_le_mul_of_nonneg_left (hb p q) (norm_nonneg _)).trans_eq (by ring)
  rw [← tsum_nonzeroMode_add_zero hsum,
    show potFourierCoeff η t (0, 0) * b (0, 0) * ellipticChar 0 0 w = 0 by simp [potFourierCoeff],
    zero_add, ← tsum_mul_left]
  refine tsum_congr fun pq ↦ ?_
  dsimp only [potFourierCoeff]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h pq.2]; ring

private lemma fiberDel_fiberPotential_eq_tsum_all (η : ℝ) {t : ℝ} (ht : 0 < t)
    (w : EllipticFiber) :
    fiberDel (fiberPotential η t) w = ∑' pq : ℤ × ℤ,
      potFourierCoeff η t pq * (Real.pi * Complex.I * pq.1 + (pq.2 : ℂ) / 2) *
        ellipticChar pq.1 pq.2 w :=
  (fourier_fiberDel_delBar (by simpa using summable_norm_potFourierCoeff_mul η ht 1)
    (by simpa using summable_norm_potFourierCoeff_mul η ht 0)
    (fiberPotential_complex_eq_tsum_all η ht) w).1

/-- Fourier series of `fiberDel (fiberPotential η t)` for `0 < t`. -/
theorem fiberDel_fiberPotential (η : ℝ) {t : ℝ} (ht : 0 < t) (w : EllipticFiber) :
    fiberDel (fiberPotential η t) w =
      -(η / Real.pi ^ 2 : ℂ) * ∑' pq : {pq : ℤ × ℤ // pq ≠ (0, 0)},
        ((Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t) /
          ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 : ℝ) : ℂ) *
          (Real.pi * Complex.I * pq.1.1 + (pq.1.2 : ℂ) / 2) *
          ellipticChar pq.1.1 pq.1.2 w :=
  (fiberDel_fiberPotential_eq_tsum_all η ht w).trans <| tsum_potFourierCoeff_mul η ht
    Real.pi_pos.le _ (fun p q ↦ by rw [norm_pi_I_mul_add_div_two, pow_one]) w

/-- Fourier series of `fiberDelBar (fiberPotential η t)` for `0 < t`. -/
theorem fiberDelBar_fiberPotential (η : ℝ) {t : ℝ} (ht : 0 < t) (w : EllipticFiber) :
    fiberDelBar (fiberPotential η t) w =
      -(η / Real.pi ^ 2 : ℂ) * ∑' pq : {pq : ℤ × ℤ // pq ≠ (0, 0)},
        ((Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t) /
          ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 : ℝ) : ℂ) *
          (Real.pi * Complex.I * pq.1.1 - (pq.1.2 : ℂ) / 2) *
          ellipticChar pq.1.1 pq.1.2 w := by
  rw [(fourier_fiberDel_delBar (by simpa using summable_norm_potFourierCoeff_mul η ht 1)
    (by simpa using summable_norm_potFourierCoeff_mul η ht 0)
    (fiberPotential_complex_eq_tsum_all η ht) w).2]
  exact tsum_potFourierCoeff_mul η ht Real.pi_pos.le _
    (fun p q ↦ by rw [norm_pi_I_mul_sub_div_two, pow_one]) w

/-- Fourier series of `fiberDelBar (heatKernel t)` for `0 < t`. -/
theorem fiberDelBar_heatKernel {t : ℝ} (ht : 0 < t) (w : EllipticFiber) :
    fiberDelBar (heatKernel t) w =
      ∑' pq : {pq : ℤ × ℤ // pq ≠ (0, 0)},
        (Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t) : ℂ) *
          (Real.pi * Complex.I * pq.1.1 - (pq.1.2 : ℂ) / 2) *
          ellipticChar pq.1.1 pq.1.2 w := by
  let c : ℤ × ℤ → ℂ := fun pq ↦ (Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 * t) : ℂ)
  have hc1 : Summable fun pq : ℤ × ℤ ↦ ‖c pq‖ * ‖nuCoeff pq.1 pq.2‖ :=
    (summable_norm_nuCoeff_pow_mul_exp ht 1).congr fun pq ↦ by
      dsimp only [c]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, pow_one, mul_comm]
  have hc0 : Summable fun pq : ℤ × ℤ ↦ ‖c pq‖ :=
    (summable_heatKernel_fourier_coeffs ht).congr fun pq ↦ by
      dsimp only [c]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsum : Summable fun pq : ℤ × ℤ ↦
      c pq * (Real.pi * Complex.I * pq.1 - (pq.2 : ℂ) / 2) * ellipticChar pq.1 pq.2 w :=
    Summable.of_norm_bounded (hc1.mul_left Real.pi) fun ⟨p, q⟩ ↦ by
      rw [norm_mul, norm_mul, norm_ellipticChar, mul_one, norm_pi_I_mul_sub_div_two]
      exact le_of_eq (by ring)
  rw [(fourier_fiberDel_delBar hc1 hc0 (fun z ↦ by
    rw [heatKernel_ellipticProj, heatKernelLift_complex_eq_tsum_fourier ht z]) w).2,
    ← tsum_nonzeroMode_add_zero hsum,
    show c (0, 0) * (Real.pi * Complex.I * (0 : ℤ) - ((0 : ℤ) : ℂ) / 2) *
      ellipticChar 0 0 w = 0 by simp [c], zero_add]

/-- Fiber Laplacian of `fiberPotential` (`\eqref{eq:heat-identity}`):
`(F_η)_{w\bar w} = η (k_t - 1)` for `0 < t`. -/
theorem fiberLaplacian_fiberPotential (η : ℝ) {t : ℝ} (ht : 0 < t) (w : EllipticFiber) :
    fiberLaplacian (fiberPotential η t) w = η * (heatKernel t w - 1) := by
  have hC := (fourier_fiberLaplacian (summable_norm_potFourierCoeff_mul η ht 2)
    (by simpa using summable_norm_potFourierCoeff_mul η ht 1)
    (by simpa using summable_norm_potFourierCoeff_mul η ht 0)
    (fiberPotential_complex_eq_tsum_all η ht) w).trans (tsum_congr fun pq ↦
      show (-((Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 : ℝ) : ℂ) * potFourierCoeff η t pq) *
          ellipticChar pq.1 pq.2 w =
        potFourierCoeff η t pq * (-((Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 : ℝ) : ℂ)) *
          ellipticChar pq.1 pq.2 w by ring)
  rw [tsum_potFourierCoeff_mul η ht (k := 2) (C := Real.pi ^ 2) (by positivity)
    (fun pq ↦ -((Real.pi ^ 2 * ‖nuCoeff pq.1 pq.2‖ ^ 2 : ℝ) : ℂ)) (fun p q ↦ by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]) w] at hC
  have hsum_nz : Summable fun pq : NonzeroMode ↦
      ((η * Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t) : ℝ) : ℂ) *
        ellipticChar pq.1.1 pq.1.2 w :=
    Summable.of_norm_bounded (((summable_heatKernel_fourier_coeffs ht).subtype
      (fun pq : ℤ × ℤ ↦ pq ≠ (0, 0))).mul_left |η|) fun pq ↦ by
      rw [Function.comp_apply, norm_mul, Complex.norm_real, norm_ellipticChar, mul_one,
        Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hre := congrArg Complex.re (show (fiberLaplacian (fiberPotential η t) w : ℂ) =
      ∑' pq : NonzeroMode, ((η * Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t) :
        ℝ) : ℂ) * ellipticChar pq.1.1 pq.1.2 w by
    rw [hC, ← tsum_mul_left]; refine tsum_congr fun pq ↦ ?_
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnu : (‖nuCoeff pq.1.1 pq.1.2‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_nuCoeff_pos pq.2).ne'
    push_cast; field_simp)
  rw [Complex.ofReal_re, Complex.re_tsum hsum_nz] at hre
  rw [hre, heatKernel_sub_one_eq_tsum ht w, ← tsum_mul_left]
  exact tsum_congr fun pq ↦ by rw [Complex.re_ofReal_mul]; ring

/-- Strict positivity `\eqref{eq:heat-identity}`: `1 - η < 1 + (F_η)_{w\bar w}` for `0 < η, t`. -/
theorem one_sub_lt_one_add_fiberLaplacian_fiberPotential {η t : ℝ} (hη : 0 < η) (ht : 0 < t)
    (w : EllipticFiber) : 1 - η < 1 + fiberLaplacian (fiberPotential η t) w := by
  rw [fiberLaplacian_fiberPotential η ht w]; linarith [mul_pos hη (heatKernel_pos ht w)]

/-- Time derivative of `∂_{\bar w} F_η(t, w)`:
`HasDerivAt (r ↦ fiberDelBar (fiberPotential η r) w) ((η : ℂ) * fiberDelBar (heatKernel t) w) t`.
-/
theorem hasDerivAt_fiberDelBar_fiberPotential (η : ℝ) {t : ℝ} (ht : 0 < t)
    (w : EllipticFiber) :
    HasDerivAt (fun r ↦ fiberDelBar (fiberPotential η r) w)
      ((η : ℂ) * fiberDelBar (heatKernel t) w) t := by
  have hd := (hasDerivAt_tsum_exp_div_nuSq (F := ℂ) one_pos ht Real.pi_pos.le 1
    (a := fun pq ↦ (Real.pi * Complex.I * pq.1.1 - (pq.1.2 : ℂ) / 2) *
      ellipticChar pq.1.1 pq.1.2 w) fun pq ↦ by
      rw [norm_mul, norm_ellipticChar, mul_one, norm_pi_I_mul_sub_div_two, pow_one]).const_mul
    (-(η / Real.pi ^ 2 : ℂ))
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr
    symm; rw [fiberDelBar_fiberPotential η hr w]; congr 2 with pq
    rw [Complex.real_smul, show (-1 * Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * r : ℝ) =
        -Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * r by ring, ← mul_assoc]
  have hpi : (Real.pi : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [show (∑' pq : NonzeroMode,
        (-1 * Real.pi ^ 2 * Real.exp (-1 * Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t)) •
          ((Real.pi * Complex.I * pq.1.1 - (pq.1.2 : ℂ) / 2) * ellipticChar pq.1.1 pq.1.2 w)) =
      ((-Real.pi ^ 2 : ℝ) : ℂ) * fiberDelBar (heatKernel t) w by
    rw [fiberDelBar_heatKernel ht w, ← tsum_mul_left]; refine tsum_congr fun pq ↦ ?_
    rw [Complex.real_smul, show (-1 * Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t : ℝ) =
        -Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t by ring]; push_cast; ring]
  push_cast; field_simp

/-- Time derivative of `∂_{\bar w} F_η(t, w)` for `0 < t`. -/
theorem deriv_fiberDelBar_fiberPotential (η : ℝ) {t : ℝ} (ht : 0 < t) (w : EllipticFiber) :
    deriv (fun r ↦ fiberDelBar (fiberPotential η r) w) t =
      (η : ℂ) * fiberDelBar (heatKernel t) w :=
  (hasDerivAt_fiberDelBar_fiberPotential η ht w).deriv

/-- Second time derivative `HasDerivAt` of `fiberPotential`:
`HasDerivAt (r ↦ deriv (s ↦ F_η(s, w)) r) (η * (k_t)_{w\bar w}(w)) t`. -/
theorem hasDerivAt_deriv_fiberPotential (η : ℝ) {t : ℝ} (ht : 0 < t) (w : EllipticFiber) :
    HasDerivAt (fun r ↦ deriv (fun s ↦ fiberPotential η s w) r)
      (η * fiberLaplacian (heatKernel t) w) t := by
  have hdk : HasDerivAt (fun r ↦ heatKernel r w) (fiberLaplacian (heatKernel t) w) t := by
    rw [← heat_equation_heatKernel ht w]
    have hmem : (t, w) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ := ⟨Set.mem_Ioi.mpr ht, trivial⟩
    exact ((contMDiffAt_iff_contDiffAt.mp ((contMDiffOn_heatKernel.contMDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds hmem)).comp t
      (contMDiffAt_id.prodMk contMDiffAt_const))).differentiableAt (by simp)).hasDerivAt
  refine ((hdk.sub_const 1).const_mul η).congr_of_eventuallyEq
    (Eventually.mono (isOpen_Ioi.mem_nhds ht) fun r hr ↦ deriv_fiberPotential η hr w)

/-- Second time derivative of `fiberPotential` for `0 < t`. -/
theorem deriv_deriv_fiberPotential (η : ℝ) {t : ℝ} (ht : 0 < t) (w : EllipticFiber) :
    deriv (fun r ↦ deriv (fun s ↦ fiberPotential η s w) r) t =
      η * fiberLaplacian (heatKernel t) w :=
  (hasDerivAt_deriv_fiberPotential η ht w).deriv

/-- Integrability of `r ↦ heatKernel r w - 1` on `[t, ∞)` for `0 < t`. -/
theorem integrableOn_heatKernel_sub_one {t : ℝ} (ht : 0 < t) (w : EllipticFiber) :
    IntegrableOn (fun r ↦ heatKernel r w - 1) (Set.Ici t) := by
  let S : ℝ := ∑' pq : NonzeroMode, Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t)
  have hS_sum : Summable fun pq : NonzeroMode ↦
      Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t) :=
    (summable_heatKernel_fourier_coeffs ht).subtype (fun pq : ℤ × ℤ ↦ pq ≠ (0, 0))
  have hexp_int : IntegrableOn (fun r : ℝ ↦ S * Real.exp (-(r - t) / 4)) (Set.Ici t) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hlim : Tendsto (fun r : ℝ ↦ -4 * S * Real.exp (-(r - t) / 4)) atTop (𝓝 0) := by
      rw [show (fun r : ℝ ↦ -4 * S * Real.exp (-(r - t) / 4)) =
          fun r ↦ (-4 * S * Real.exp (t / 4)) * Real.exp (-r / 4) from
        funext fun r ↦ by rw [mul_assoc (-4 * S), ← Real.exp_add]; congr 2; ring]
      simpa using tendsto_exp_neg_div_four.const_mul (-4 * S * Real.exp (t / 4))
    exact integrableOn_Ioi_deriv_of_nonneg (Continuous.continuousWithinAt (by fun_prop))
      (fun r _ ↦ (((((hasDerivAt_id' r).sub_const t).neg).div_const 4).exp.const_mul
        (-4 * S)).congr_deriv (by dsimp; ring))
      (fun _ _ ↦ mul_nonneg (tsum_nonneg fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le)
      (by simpa using hlim)
  refine hexp_int.mono' ((((contMDiffOn_heatKernel.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn fun r hr ↦ ⟨hr, trivial⟩).sub
      continuousOn_const).mono (Set.Ici_subset_Ioi.mpr ht)).aestronglyMeasurable
      measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
  have hr_pos : 0 < r := lt_of_lt_of_le ht hr
  rw [heatKernel_sub_one_eq_tsum hr_pos w, Real.norm_eq_abs]
  have hterm_sum : Summable fun pq : NonzeroMode ↦
      Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * r) *
        (ellipticChar pq.1.1 pq.1.2 w).re :=
    Summable.of_norm_bounded ((summable_heatKernel_fourier_coeffs hr_pos).subtype _) fun pq ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_re_ellipticChar_le_one' _ _ w)
  refine (norm_tsum_le_tsum_norm hterm_sum.norm).trans
    ((hterm_sum.norm.tsum_le_tsum (fun pq ↦ ?_) (hS_sum.mul_left _)).trans_eq
      (by rw [tsum_mul_left, mul_comm]))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine (mul_le_of_le_one_right (Real.exp_pos _).le
    (abs_re_ellipticChar_le_one' _ _ w)).trans (Real.exp_le_exp.mpr ?_)
  nlinarith [quarter_le_pi_sq_mul_norm_nuCoeff_sq pq.2, sub_nonneg.mpr hr]

/-! ### 3. Fiber Dirichlet Energy Estimate `\cref{lem:heat-fiber}` (3) -/

private lemma fiberFourierCoeff_tsum_char' {c : ℤ × ℤ → ℂ} (hc : Summable fun pq ↦ ‖c pq‖)
    (p q : ℤ) :
    fiberFourierCoeff (fun u ↦ ∑' pq : ℤ × ℤ, c pq * ellipticChar pq.1 pq.2 u) p q =
      c (p, q) := by
  let e := ellipticFiberDiffeomorphUnitTorus.symm
  let μ : Measure (UnitAddCircle × UnitAddCircle) :=
    AddCircle.haarAddCircle.prod AddCircle.haarAddCircle
  have hterm (u : EllipticFiber) : Summable fun pq : ℤ × ℤ ↦ c pq * ellipticChar pq.1 pq.2 u :=
    Summable.of_norm_bounded hc fun pq ↦ by rw [norm_mul, norm_ellipticChar, mul_one]
  have hint : ∫ u, ∑' pq : ℤ × ℤ, (c pq * ellipticChar pq.1 pq.2 (e u)) *
        star (ellipticChar p q (e u)) ∂μ =
      ∑' pq : ℤ × ℤ, ∫ u, (c pq * ellipticChar pq.1 pq.2 (e u)) *
        star (ellipticChar p q (e u)) ∂μ := by
    refine MeasureTheory.integral_tsum (fun pq ↦ (((continuous_const (y := c pq)).mul
      (continuous_ellipticChar pq.1 pq.2)).mul (continuous_ellipticChar p q).star |>.comp
      e.continuous).aestronglyMeasurable) ?_
    have hle (pq : ℤ × ℤ) : ∫⁻ u, ‖(c pq * ellipticChar pq.1 pq.2 (e u)) *
        star (ellipticChar p q (e u))‖ₑ ∂μ = ENNReal.ofReal ‖c pq‖ := by
      simp_rw [← ofReal_norm, norm_mul, norm_star, norm_ellipticChar, mul_one,
        lintegral_const, measure_univ, mul_one]
    simp_rw [hle, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hc]
    exact ENNReal.ofReal_ne_top
  rw [fiberFourierCoeff_def, fiberIntegral_eq_integral_unitTorus,
    show (fun u ↦ (∑' pq : ℤ × ℤ, c pq * ellipticChar pq.1 pq.2 (e u)) *
        star (ellipticChar p q (e u))) = fun u ↦ ∑' pq : ℤ × ℤ,
        (c pq * ellipticChar pq.1 pq.2 (e u)) * star (ellipticChar p q (e u)) from
      funext fun u ↦ ((hterm (e u)).tsum_mul_right _).symm, hint]
  simp_rw [show ∀ pq : ℤ × ℤ,
      ∫ u, (c pq * ellipticChar pq.1 pq.2 (e u)) * star (ellipticChar p q (e u)) ∂μ =
      if pq = (p, q) then c (p, q) else 0 from fun pq ↦ by
    rw [show (fun u ↦ (c pq * ellipticChar pq.1 pq.2 (e u)) * star (ellipticChar p q (e u))) =
        fun u ↦ c pq * (ellipticChar pq.1 pq.2 (e u) * star (ellipticChar p q (e u))) from
        funext fun u ↦ mul_assoc _ _ _,
      integral_const_mul, ← fiberIntegral_eq_integral_unitTorus
        (fun w ↦ ellipticChar pq.1 pq.2 w * star (ellipticChar p q w)),
      fiberIntegral_ellipticChar_mul_star]
    split_ifs with hpq
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq; simp
    · simp, tsum_ite_eq]

/-- Parseval identity `\eqref{eq:heat-parseval}` for `fiberDel (fiberPotential η t)` (`0 < t`). -/
theorem fiberIntegral_norm_fiberDel_fiberPotential_sq (η : ℝ) {t : ℝ} (ht : 0 < t) :
    fiberIntegral (fun w ↦ ‖fiberDel (fiberPotential η t) w‖ ^ 2) =
      (η ^ 2 / Real.pi ^ 2) * ∑' pq : {pq : ℤ × ℤ // pq ≠ (0, 0)},
        Real.exp (-2 * Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t) /
          ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 := by
  let c : ℤ × ℤ → ℂ := fun pq ↦
    potFourierCoeff η t pq * (Real.pi * Complex.I * pq.1 + (pq.2 : ℂ) / 2)
  have hcnorm (pq : ℤ × ℤ) :
      ‖c pq‖ = ‖potFourierCoeff η t pq‖ * (Real.pi * ‖nuCoeff pq.1 pq.2‖) := by
    rw [norm_mul, norm_pi_I_mul_add_div_two]
  have hc : Summable fun pq : ℤ × ℤ ↦ ‖c pq‖ :=
    ((summable_norm_potFourierCoeff_mul η ht 1).mul_left Real.pi).congr fun pq ↦ by
      rw [hcnorm, pow_one]; ring
  have hfun : fiberDel (fiberPotential η t) =
      fun w ↦ ∑' pq : ℤ × ℤ, c pq * ellipticChar pq.1 pq.2 w :=
    funext (fiberDel_fiberPotential_eq_tsum_all η ht)
  have hcont : Continuous (fiberDel (fiberPotential η t)) := by
    rw [hfun]; exact continuous_tsum (fun pq ↦ continuous_const.mul
      (continuous_ellipticChar pq.1 pq.2)) hc
      fun pq w ↦ by rw [norm_mul, norm_ellipticChar, mul_one]
  have hcoeff (pq : ℤ × ℤ) : fiberFourierCoeff (fiberDel (fiberPotential η t)) pq.1 pq.2 =
      c pq := by rw [hfun]; exact fiberFourierCoeff_tsum_char' hc pq.1 pq.2
  have hparse := (hasSum_sq_fiberFourierCoeff hcont).tsum_eq.symm
  simp_rw [hcoeff] at hparse
  rw [hparse, ← tsum_nonzeroMode_add_zero
      ((hasSum_sq_fiberFourierCoeff hcont).summable.congr fun pq ↦ by rw [hcoeff]),
    show ‖c (0, 0)‖ ^ 2 = 0 by simp [c, potFourierCoeff], zero_add, ← tsum_mul_left]
  refine tsum_congr fun pq ↦ ?_; rw [hcnorm]; dsimp only [potFourierCoeff]
  simp only [ite_eq_right_iff.mpr fun h ↦ absurd h pq.2, norm_mul, norm_neg, Complex.norm_div,
    Complex.norm_real, Complex.norm_pow, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le,
    abs_of_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg _))]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hnu : ‖nuCoeff pq.1.1 pq.1.2‖ ≠ 0 := (norm_nuCoeff_pos pq.2).ne'
  rw [mul_pow, mul_pow, div_pow, div_pow, sq_abs, show Real.exp (-Real.pi ^ 2 *
      ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t) ^ 2 =
    Real.exp (-2 * Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t) by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring, mul_pow]; field_simp

/-- Time derivative of the fiber Dirichlet energy `\eqref{eq:heat-parseval}` for `0 < t`:
`d/dt ∫_E |(F_η)_w|² dA_E = -2 η² (k_{2t}(0) - 1)`. -/
theorem hasDerivAt_fiberIntegral_norm_fiberDel_fiberPotential_sq (η : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r ↦ fiberIntegral (fun w ↦ ‖fiberDel (fiberPotential η r) w‖ ^ 2))
      (-2 * η ^ 2 * (heatKernel (2 * t) (ellipticProj 0) - 1)) t := by
  have hd := (hasDerivAt_tsum_exp_div_nuSq (F := ℝ) two_pos ht zero_le_one 0
    (a := fun _ ↦ (1 : ℝ)) fun _ ↦ by norm_num).const_mul (η ^ 2 / Real.pi ^ 2)
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr
    symm; rw [fiberIntegral_norm_fiberDel_fiberPotential_sq η hr]; simp_rw [smul_eq_mul, mul_one]
  have hpi : Real.pi ^ 2 ≠ 0 := (pow_pos Real.pi_pos 2).ne'
  rw [show (∑' pq : NonzeroMode, (-2 * Real.pi ^ 2 *
        Real.exp (-2 * Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * t)) • (1 : ℝ)) =
      -2 * Real.pi ^ 2 * (heatKernel (2 * t) (ellipticProj 0) - 1) by
    rw [heatKernel_sub_one_eq_tsum (by positivity : 0 < 2 * t) (ellipticProj 0), ← tsum_mul_left]
    refine tsum_congr fun pq ↦ ?_
    rw [smul_eq_mul, show (ellipticChar pq.1.1 pq.1.2 (ellipticProj 0)).re = 1 by
      rw [ellipticChar_ellipticProj, ellipticCharLift_def]; simp, mul_one, mul_one]
    congr 2; ring]
  field_simp

private lemma norm_lattice_ge_one {l : ellipticLattice} (hl : l ≠ 0) : 1 ≤ ‖(l : ℂ)‖ ^ 2 := by
  obtain ⟨m, n, hmn⟩ := (mem_ellipticLattice_iff l.1).mp l.2
  rw [show ‖(l : ℂ)‖ ^ 2 = (m : ℝ) ^ 2 + (2 * Real.pi * n) ^ 2 by
    rw [hmn, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]; ring]
  by_cases hm : m = 0
  · have hn : n ≠ 0 := fun h0 ↦ hl (Subtype.ext (by simp [hmn, hm, h0]))
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast (by
      rcases lt_or_gt_of_ne hn with h | h <;> nlinarith : (1 : ℤ) ≤ n ^ 2)
    have h4 : (4 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
    nlinarith [sq_nonneg (m : ℝ), mul_pow (2 * Real.pi) (n : ℝ) 2]
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast (by
      rcases lt_or_gt_of_ne hm with h | h <;> nlinarith : (1 : ℤ) ≤ m ^ 2)
    nlinarith [sq_nonneg (2 * Real.pi * n)]

private lemma heatKernel_two_mul_zero_sub_inv_le {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ heatKernel (2 * r) (ellipticProj 0) - r⁻¹ ∧
      heatKernel (2 * r) (ellipticProj 0) - r⁻¹ ≤
        4 * ∑' l : ellipticLattice, Real.exp (-‖(l : ℂ)‖ ^ 2 / 4) := by
  have hrpos : 0 < r := hr.1; have hr0 : r ≠ 0 := hrpos.ne'
  let Lnz := {l : ellipticLattice // l ∉ ({0} : Finset ellipticLattice)}
  have hsum_eq : heatKernel (2 * r) (ellipticProj 0) - r⁻¹ =
      r⁻¹ * ∑' l : Lnz, Real.exp (-‖(l.1 : ℂ)‖ ^ 2 / (2 * r)) := by
    have hsp := (summable_heatKernelLift (by positivity : 0 < 2 * r)
      0).sum_add_tsum_subtype_compl ({0} : Finset ellipticLattice)
    rw [heatKernel_ellipticProj, heatKernelLift_def, ← hsp, Finset.sum_singleton,
      show Real.exp (-‖(0 : ℂ) - ((0 : ellipticLattice) : ℂ)‖ ^ 2 / (2 * r)) = 1 by simp,
      show (2 : ℝ) / (2 * r) = r⁻¹ by field_simp]
    simp_rw [zero_sub, norm_neg]; ring
  rw [hsum_eq]
  refine ⟨mul_nonneg (inv_nonneg.mpr hrpos.le) (tsum_nonneg fun _ ↦ (Real.exp_pos _).le), ?_⟩
  have hS_lat : Summable fun l : ellipticLattice ↦ Real.exp (-‖(l : ℂ)‖ ^ 2 / 4) := by
    simpa using summable_heatKernelLift (by norm_num : (0 : ℝ) < 4) 0
  have hsub_le : (∑' l : Lnz, Real.exp (-‖(l.1 : ℂ)‖ ^ 2 / 4)) ≤
      ∑' l : ellipticLattice, Real.exp (-‖(l : ℂ)‖ ^ 2 / 4) := by
    have hsp := hS_lat.sum_add_tsum_subtype_compl ({0} : Finset ellipticLattice)
    simp only [Finset.sum_singleton, ZeroMemClass.coe_zero, norm_zero, zero_pow two_ne_zero,
      neg_zero, zero_div, Real.exp_zero] at hsp; linarith
  have hterm_le (l : Lnz) : Real.exp (-‖(l.1 : ℂ)‖ ^ 2 / (2 * r)) ≤
      Real.exp (-1 / (4 * r)) * Real.exp (-‖(l.1 : ℂ)‖ ^ 2 / 4) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hl1 := norm_lattice_ge_one (Finset.notMem_singleton.mp l.2)
    have h4r : 0 < 4 * r := by positivity
    have h1 := div_le_div_of_nonneg_right (by linarith : -‖(l.1 : ℂ)‖ ^ 2 ≤ -1) h4r.le
    have h2 := div_le_div_of_nonneg_left (sq_nonneg ‖(l.1 : ℂ)‖) h4r
      (by linarith [hr.2] : 4 * r ≤ 4)
    calc -‖(l.1 : ℂ)‖ ^ 2 / (2 * r)
        = -‖(l.1 : ℂ)‖ ^ 2 / (4 * r) - ‖(l.1 : ℂ)‖ ^ 2 / (4 * r) := by ring
      _ ≤ -1 / (4 * r) + -‖(l.1 : ℂ)‖ ^ 2 / 4 := by
        linarith [show -‖(l.1 : ℂ)‖ ^ 2 / 4 = -(‖(l.1 : ℂ)‖ ^ 2 / 4) by ring]
  have htsum_le : (∑' l : Lnz, Real.exp (-‖(l.1 : ℂ)‖ ^ 2 / (2 * r))) ≤
      Real.exp (-1 / (4 * r)) * ∑' l : ellipticLattice, Real.exp (-‖(l : ℂ)‖ ^ 2 / 4) :=
    (le_trans (((summable_heatKernelLift (by positivity : 0 < 2 * r) 0).subtype _ |>.congr fun _ ↦
      by simp).tsum_le_tsum hterm_le ((hS_lat.subtype _).mul_left _))
      (by rw [tsum_mul_left])).trans (mul_le_mul_of_nonneg_left hsub_le (Real.exp_pos _).le)
  have hexp_r : r⁻¹ * Real.exp (-1 / (4 * r)) ≤ 4 := by
    have hinv : Real.exp (-1 / (4 * r)) ≤ 4 * r := by
      rw [neg_div, Real.exp_neg]; refine (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr ?_
      nlinarith [Real.add_one_le_exp (1 / (4 * r)),
        show (1 / (4 * r)) * (4 * r) = 1 by field_simp]
    exact (mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr hrpos.le)).trans_eq (by field_simp)
  exact (mul_le_mul_of_nonneg_left htsum_le (inv_nonneg.mpr hrpos.le)).trans
    ((mul_assoc _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_right hexp_r (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)))

/-- Fiber Dirichlet energy estimate `\cref{lem:heat-fiber}` (3) (`\eqref{eq:heat-energy}`):
`∫_E |(F_η)_w|² dA_E = 2 η² log(1/t) + O(η²)` uniformly for `η ∈ (0, 1/10)` and `t ∈ (0, 1]`. -/
theorem exists_fiberEnergy_sub_two_mul_sq_log_le :
    ∃ C > 0, ∀ η ∈ Set.Ioo (0 : ℝ) (1 / 10), ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      |fiberIntegral (fun w ↦ ‖fiberDel (fiberPotential η t) w‖ ^ 2) -
          2 * η ^ 2 * Real.log (1 / t)| ≤ C * η ^ 2 := by
  let S_lat : ℝ := ∑' l : ellipticLattice, Real.exp (-‖(l : ℂ)‖ ^ 2 / 4)
  let C₁ : ℝ := (1 / Real.pi ^ 2) * ∑' pq : NonzeroMode,
    Real.exp (-2 * Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2) / ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2
  refine ⟨C₁ + 2 * (4 * S_lat + 1), by positivity, fun η _ t ht ↦ ?_⟩
  let E : ℝ → ℝ := fun r ↦ fiberIntegral (fun w ↦ ‖fiberDel (fiberPotential η r) w‖ ^ 2)
  let g : ℝ → ℝ := fun r ↦ E r + 2 * η ^ 2 * Real.log r
  let g' : ℝ → ℝ := fun r ↦ -2 * η ^ 2 * (heatKernel (2 * r) (ellipticProj 0) - r⁻¹ - 1)
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := 1) (f := g')
    (C := 2 * η ^ 2 * (4 * S_lat + 1)) fun r hr ↦ by
      rw [Set.uIoc_of_le ht.2] at hr
      have hkr := heatKernel_two_mul_zero_sub_inv_le ⟨lt_trans ht.1 hr.1, hr.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg (sq_nonneg η)]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
        (by rw [abs_of_nonneg hkr.1, abs_one]; linarith [hkr.2])) (by positivity)
  have hg'_cont : ContinuousOn g' (Set.Icc t 1) :=
    continuousOn_const.mul (((contMDiffOn_heatKernel.continuousOn.comp
      ((continuous_const.mul continuous_id).prodMk continuous_const).continuousOn
      (show Set.MapsTo (fun r ↦ (2 * r, ellipticProj 0)) (Set.Icc t 1)
          (Set.Ioi (0 : ℝ) ×ˢ Set.univ) from fun r hr ↦
        ⟨Set.mem_Ioi.mpr (show (0 : ℝ) < 2 * r by linarith [ht.1, hr.1]), trivial⟩)).sub
      (continuousOn_inv₀.mono (show Set.Icc t 1 ⊆ ({0} : Set ℝ)ᶜ from
        fun r hr ↦ (lt_of_lt_of_le ht.1 hr.1).ne'))).sub continuousOn_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr ↦ by
      rw [Set.uIcc_of_le ht.2] at hr; have hrpos : 0 < r := lt_of_lt_of_le ht.1 hr.1
      exact ((hasDerivAt_fiberIntegral_norm_fiberDel_fiberPotential_sq η hrpos).add
        ((Real.hasDerivAt_log hrpos.ne').const_mul (2 * η ^ 2))).congr_deriv
        (by dsimp only [g']; ring))
    (ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le ht.2])), Real.norm_eq_abs] at hint_le
  have hdiff_le : |g 1 - g t| ≤ 2 * (4 * S_lat + 1) * η ^ 2 := hint_le.trans
    ((mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]; linarith [ht.1] :
      |1 - t| ≤ 1) (by positivity)).trans_eq (by ring))
  have hg1 : g 1 = C₁ * η ^ 2 := by
    dsimp only [g, E, C₁]
    rw [fiberIntegral_norm_fiberDel_fiberPotential_sq η one_pos, Real.log_one, mul_zero, add_zero]
    simp_rw [mul_one]; ring
  rw [show E t - 2 * η ^ 2 * Real.log (1 / t) = g t by
    dsimp only [g]; rw [one_div, Real.log_inv]; ring]
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)
  calc |g t| = |g 1 - (g 1 - g t)| := by congr 1; ring
    _ ≤ |g 1| + |g 1 - g t| := abs_sub _ _
    _ ≤ C₁ * η ^ 2 + 2 * (4 * S_lat + 1) * η ^ 2 :=
      add_le_add (by rw [hg1, abs_of_nonneg (mul_nonneg hC₁_nn (sq_nonneg η))]) hdiff_le
    _ = _ := by ring

/-! ### 4. Uniform Exponential Decay `\cref{lem:heat-fiber}` (4) (`\eqref{eq:heat-flat-F}`) -/

/-- Uniform exponential decay (`\cref{lem:heat-fiber}` (4), `\eqref{eq:heat-flat-F}`) of all
joint `(t, z)` derivatives of `fiberPotentialLift η` for `η > 0` and `t ≥ 1`. -/
theorem exists_norm_iteratedFDeriv_uncurry_fiberPotentialLift_le (k : ℕ) :
    ∃ C > 0, ∀ η > 0, ∀ t ≥ 1, ∀ z : ℂ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (fiberPotentialLift η)) (t, z)‖ ≤
        C * η * Real.exp (-t / 4) := by
  choose v hv_sum hv_le using fun j ↦ leftClamp_series_smooth_bounds one_pos j
  let A : ℕ → ℝ := fun i ↦ Real.pi ^ (2 * i)
  let S₀ : ℝ := ∑ i ∈ Finset.range (k + 1),
    (k.choose i : ℝ) * A i * (4 * Real.pi) ^ (k - i) * 2 ^ (i + 1)
  let Fterm : NonzeroMode → ℝ := fun pq ↦ (1 + ‖nuCoeff pq.1.1 pq.1.2‖ ^ (2 * k)) *
    (Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2) / ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2)
  have hT_sum : Summable Fterm := ((summable_norm_nuCoeff_pow_mul_exp_div one_pos 0).add
    (summable_norm_nuCoeff_pow_mul_exp_div one_pos (2 * k))).congr fun pq ↦ by
      dsimp only [Fterm]; simp only [pow_zero, one_mul, mul_one]; ring
  have hT_pos : 0 < ∑' pq, Fterm pq := hT_sum.tsum_pos (fun _ ↦ by positivity) ⟨(1, 0), by simp⟩
    (mul_pos (by positivity) (div_pos (Real.exp_pos _)
      (sq_pos_of_pos (norm_nuCoeff_pos (by simp)))))
  have hS₀_pos : 0 < S₀ := Finset.sum_pos' (fun _ _ ↦ by positivity)
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k),
      by dsimp only [A]; rw [Nat.choose_zero_right]; positivity⟩
  refine ⟨((1 / Real.pi ^ 2) * Real.exp (1 / 4) * S₀) * ∑' pq, Fterm pq,
    by positivity, fun η hη t ht z ↦ ?_⟩
  let G : ℝ × ℂ → ℝ := fun x ↦ ∑' pq : NonzeroMode, potClampTerm 1 pq x
  have hG_cd : ContDiff ℝ ∞ G :=
    contDiff_tsum (contDiff_potClampTerm 1) (fun j _ ↦ hv_sum j) fun j pq x _ ↦ hv_le j pq x
  rw [((eventuallyEq_fiberPotentialLift_clamp η one_pos
      (by linarith : (1 / 2 : ℝ) < t) z).iteratedFDeriv ℝ k).eq_of_nhds,
    show (fun x ↦ (-(η / Real.pi ^ 2) : ℝ) * G x) = (-(η / Real.pi ^ 2) : ℝ) • G from rfl,
    iteratedFDeriv_const_smul_apply (hG_cd.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hη (pow_pos Real.pi_pos 2)),
    iteratedFDeriv_tsum_apply (contDiff_potClampTerm 1) (fun j _ ↦ hv_sum j)
      (fun j pq x _ ↦ hv_le j pq x) (by simp) (t, z)]
  have hts_norm : Summable fun pq ↦ ‖iteratedFDeriv ℝ k (potClampTerm 1 pq) (t, z)‖ :=
    (hv_sum k).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun pq ↦ hv_le k pq (t, z)
  have hpq_le (pq : NonzeroMode) : ‖iteratedFDeriv ℝ k (potClampTerm 1 pq) (t, z)‖ ≤
      (Real.exp (-t / 4) * Real.exp (1 / 4) * S₀) * Fterm pq := by
    let r := ‖nuCoeff pq.1.1 pq.1.2‖
    rw [(show potClampTerm 1 pq =ᶠ[𝓝 (t, z)] fun y : ℝ × ℂ ↦
          (Real.exp (-Real.pi ^ 2 * r ^ 2 * y.1) / r ^ 2) *
            (ellipticCharLift pq.1.1 pq.1.2 y.2).re by
        filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds
          (⟨Set.mem_Ioi.mpr (by linarith : (1 / 2 : ℝ) < t), trivial⟩ :
            (t, z) ∈ Set.Ioi (1 / 2 : ℝ) ×ˢ Set.univ)] with x hx
        dsimp only [potClampTerm]; rw [leftClamp_eq_self one_pos hx.1.le]).iteratedFDeriv
      ℝ k |>.eq_of_nhds]
    refine (norm_iteratedFDeriv_exp_mul_char_le (k := k) contDiff_id pq (t, z)
      (A := A) (fun _ ↦ by positivity) (E₀ := Real.exp (-Real.pi ^ 2 * r ^ 2 * t))
      (Real.exp_pos _).le fun i _ ↦ ?_).trans ?_
    · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; simp only [id_eq]
      rw [show (fun s : ℝ ↦ Real.exp (-Real.pi ^ 2 * ‖nuCoeff pq.1.1 pq.1.2‖ ^ 2 * s)) =
            fun s ↦ Real.exp (-(Real.pi ^ 2 * r ^ 2) * s) from
          funext fun s ↦ by dsimp only [r]; congr 1; ring, iteratedDeriv_exp_neg_mul_real,
        show -(Real.pi ^ 2 * r ^ 2) * t = -Real.pi ^ 2 * r ^ 2 * t by ring, Real.norm_eq_abs,
        abs_mul, abs_pow, abs_neg, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _),
        mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg _) (by linarith) i) (by positivity)) (Real.exp_pos _).le
    · rw [div_eq_mul_inv (Real.exp (-Real.pi ^ 2 * r ^ 2 * t))]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (exp_neg_pi_sq_nu_mul_le pq.2 ht) (by positivity)) (by positivity)).trans_eq
        (by dsimp only [Fterm, S₀, r]; rw [div_eq_mul_inv]; ring)
  exact (mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hts_norm).trans
    ((hts_norm.tsum_le_tsum hpq_le (hT_sum.mul_left _)).trans_eq (by rw [tsum_mul_left])))
    (by positivity)).trans_eq (by ring)

/-- Exponential decay of `|fiberPotential η t w|` for `0 < η` and `1 ≤ t`
(`\cref{lem:heat-fiber}` (4), zeroth-order case). -/
theorem exists_abs_fiberPotential_le_exp :
    ∃ C > 0, ∀ η > 0, ∀ t ≥ 1, ∀ w : EllipticFiber,
      |fiberPotential η t w| ≤ C * η * Real.exp (-t / 4) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_iteratedFDeriv_uncurry_fiberPotentialLift_le 0
  refine ⟨C, hC, fun η hη t ht w ↦ ?_⟩
  induction w using Quotient.inductionOn with | h z =>
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Function.uncurry_apply_pair,
    fiberPotential_ellipticProj] using hbd η hη t ht z

/-- Integral representation `\eqref{eq:heat-potential}`:
`F_η(t, w) = -η ∫_t^∞ (k_r(w) - 1) dr` for `0 < t`. -/
theorem fiberPotential_eq_integral (η : ℝ) {t : ℝ} (ht : 0 < t) (w : EllipticFiber) :
    fiberPotential η t w = -η * ∫ r in Set.Ici t, (heatKernel r w - 1) := by
  obtain ⟨C, _, hC⟩ := exists_abs_fiberPotential_le_exp
  have hzero : Tendsto (fun r : ℝ ↦ C * Real.exp (-r / 4)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_div_four.const_mul C
  have hr_bd {r : ℝ} (hr : 1 ≤ r) : |fiberPotential 1 r w| ≤ C * Real.exp (-r / 4) := by
    simpa only [mul_one] using hC 1 one_pos r hr w
  have htend : Tendsto (fun r ↦ fiberPotential 1 r w) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hzero.neg) hzero
      (Eventually.mono (Ici_mem_atTop 1) fun r hr ↦ by
        linarith [neg_abs_le (fiberPotential 1 r w), hr_bd hr])
      (Eventually.mono (Ici_mem_atTop 1) fun r hr ↦ by
        linarith [le_abs_self (fiberPotential 1 r w), hr_bd hr])
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun r hr ↦ by
      simpa only [one_mul] using hasDerivAt_fiberPotential 1 (lt_of_lt_of_le ht hr) w)
    ((integrableOn_heatKernel_sub_one ht w).mono_set Set.Ioi_subset_Ici_self) htend
  rw [integral_Ici_eq_integral_Ioi, hftc, zero_sub, fiberPotential_eq_mul_one η t w]; ring

private lemma norm_iteratedFDeriv_iteratedDeriv_le_of_contDiff {G : ℝ × ℂ → ℝ}
    (hG : ContDiff ℝ ∞ G) (a m : ℕ) (t : ℝ) (z : ℂ) :
    ‖iteratedFDeriv ℝ m (fun u : ℂ ↦ iteratedDeriv a (fun r ↦ G (r, u)) t) z‖ ≤
      ‖iteratedFDeriv ℝ (m + a) G (t, z)‖ := by
  induction a generalizing G with
  | zero =>
    simp only [iteratedDeriv_zero]
    let L := ContinuousLinearMap.inr ℝ ℝ ℂ
    rw [show (fun u : ℂ ↦ G (t, u)) = (fun x : ℝ × ℂ ↦ G ((t, 0) + x)) ∘ L from
      funext fun u ↦ by simp [L]]
    refine (norm_iteratedFDeriv_comp_clm_le' L (fun v ↦ by simp [L, Prod.norm_def])
      (hG.comp (contDiff_const.add contDiff_id)) m z).trans_eq ?_
    dsimp only [Function.comp_def, id_eq]; rw [iteratedFDeriv_comp_add_left]; simp [L]
  | succ a ih =>
    let G' : ℝ × ℂ → ℝ := fun x ↦ fderiv ℝ G x ((1 : ℝ), (0 : ℂ))
    have hG' : ContDiff ℝ ∞ G' := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℂ))).contDiff.comp
      (hG.fderiv_right (m := ∞) (by simp))
    rw [show (fun u : ℂ ↦ iteratedDeriv (a + 1) (fun r ↦ G (r, u)) t) =
        fun u ↦ iteratedDeriv a (fun s ↦ G' (s, u)) t from funext fun u ↦ by
      rw [iteratedDeriv_succ']; congr 1; ext s
      exact ((hG.differentiable (by simp) (s, u)).hasFDerivAt.comp_hasDerivAt s (by
        simpa using ((ContinuousLinearMap.inl ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_id s)).add_const ((0 : ℝ), u))).deriv]
    refine (ih hG').trans ?_; rw [← add_assoc]
    simpa [G', norm_iteratedFDeriv_fderiv, Prod.norm_def] using
      norm_iteratedFDeriv_clm_apply_const (𝕜 := ℝ) (c := ((1 : ℝ), (0 : ℂ)))
        ((hG.fderiv_right (m := ∞) (by simp)).contDiffAt (x := (t, z))) (n := m + a) (by simp)

/-- Uniform exponential decay (`\cref{lem:heat-fiber}` (4), `\eqref{eq:heat-flat-F}`) for mixed
order `(a, m)` derivatives `iteratedFDeriv ℝ m (u ↦ iteratedDeriv a (r ↦ F_η(r, u)) t) z`. -/
theorem exists_norm_iteratedFDeriv_iteratedDeriv_fiberPotentialLift_le (a m : ℕ) :
    ∃ C > 0, ∀ η > 0, ∀ t ≥ 1, ∀ z : ℂ,
      ‖iteratedFDeriv ℝ m
          (fun u : ℂ ↦ iteratedDeriv a (fun r ↦ fiberPotentialLift η r u) t) z‖ ≤
        C * η * Real.exp (-t / 4) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_iteratedFDeriv_uncurry_fiberPotentialLift_le (m + a)
  refine ⟨C, hC, fun η hη t ht z ↦ ?_⟩
  choose v hv_sum hv_le using fun j ↦ leftClamp_series_smooth_bounds one_pos j
  let G : ℝ × ℂ → ℝ := fun x ↦ -(η / Real.pi ^ 2) * ∑' pq : NonzeroMode, potClampTerm 1 pq x
  have hG : ContDiff ℝ ∞ G := contDiff_const.mul
    (contDiff_tsum (contDiff_potClampTerm 1) (fun j _ ↦ hv_sum j) fun j pq x _ ↦ hv_le j pq x)
  have hev (u : ℂ) := eventuallyEq_fiberPotentialLift_clamp η one_pos
    (by linarith : (1 / 2 : ℝ) < t) u
  rw [show (fun u : ℂ ↦ iteratedDeriv a (fun r ↦ fiberPotentialLift η r u) t) =
      fun u ↦ iteratedDeriv a (fun r ↦ G (r, u)) t from funext fun u ↦
    ((hev u).comp_tendsto ((continuous_id.prodMk continuous_const).tendsto t)).iteratedDeriv_eq a]
  refine (norm_iteratedFDeriv_iteratedDeriv_le_of_contDiff hG a m t z).trans ?_
  rw [((hev z).symm.iteratedFDeriv ℝ (m + a)).eq_of_nhds]; exact hbd η hη t ht z

/-- Exponential decay of `|(F_η)_t|` for `η > 0` and `t ≥ 1` (`\cref{lem:heat-fiber}` (4)). -/
theorem exists_abs_deriv_fiberPotential_le_exp :
    ∃ C > 0, ∀ η > 0, ∀ t ≥ 1, ∀ w : EllipticFiber,
      |deriv (fun r ↦ fiberPotential η r w) t| ≤ C * η * Real.exp (-t / 4) := by
  obtain ⟨C, hC, hbd⟩ := exists_heatKernel_sub_one_le_exp
  refine ⟨C, hC, fun η hη t ht w ↦ ?_⟩
  rw [deriv_fiberPotential η (lt_of_lt_of_le one_pos ht) w, abs_mul, abs_of_pos hη]
  exact (mul_le_mul_of_nonneg_left (hbd ht w) hη.le).trans_eq (by ring)

/-- Exponential decay of `|(F_η)_{tt}|` for `η > 0` and `t ≥ 1` (`\cref{lem:heat-fiber}` (4)). -/
theorem exists_abs_deriv_deriv_fiberPotential_le_exp :
    ∃ C > 0, ∀ η > 0, ∀ t ≥ 1, ∀ w : EllipticFiber,
      |deriv (fun r ↦ deriv (fun s ↦ fiberPotential η s w) r) t| ≤ C * η * Real.exp (-t / 4) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_iteratedFDeriv_iteratedDeriv_fiberPotentialLift_le 2 0
  refine ⟨C, hC, fun η hη t ht w ↦ ?_⟩
  induction w using Quotient.inductionOn with | h z =>
  have h0 := hbd η hη t ht z
  rw [norm_iteratedFDeriv_zero, iteratedDeriv_succ, iteratedDeriv_one, Real.norm_eq_abs] at h0
  simpa only [fiberPotential_ellipticProj] using h0

private lemma norm_fiberDel_sign_le_of_fderiv (s : ℝ) (hs : |s| ≤ 1) {f : EllipticFiber → ℝ}
    {C : ℝ} (hC : ∀ z : ℂ, ‖fderiv ℝ (fun u ↦ f (ellipticProj u)) z‖ ≤ C) (w : EllipticFiber) :
    ‖(2⁻¹ : ℂ) * ((fiberDerivRe f w : ℂ) + s * Complex.I * (fiberDerivIm f w : ℂ))‖ ≤ C := by
  induction w using Quotient.inductionOn with | h z =>
  rw [fiberDerivRe_ellipticProj, fiberDerivIm_ellipticProj, norm_mul,
    show ‖(2⁻¹ : ℂ)‖ = (2⁻¹ : ℝ) by norm_num]
  have h1 : ‖((fderiv ℝ (fun u ↦ f (ellipticProj u)) z) 1 : ℂ)‖ ≤ C := by
    rw [Complex.norm_real]
    exact ((fderiv ℝ (fun u ↦ f (ellipticProj u)) z).le_opNorm 1).trans (by simpa using hC z)
  have h2 :
      ‖(s : ℂ) * Complex.I * ((fderiv ℝ (fun u ↦ f (ellipticProj u)) z) Complex.I : ℂ)‖ ≤ C := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans (by
      simpa using ((fderiv ℝ (fun u ↦ f (ellipticProj u)) z).le_opNorm Complex.I).trans
        (by simpa using hC z))
  linarith [norm_add_le ((fderiv ℝ (fun u ↦ f (ellipticProj u)) z) 1 : ℂ)
    ((s : ℂ) * Complex.I * ((fderiv ℝ (fun u ↦ f (ellipticProj u)) z) Complex.I : ℂ))]

private lemma exists_norm_fiberDel_sign_le_exp (s : ℝ) (hs : |s| ≤ 1) :
    ∃ C > 0, ∀ η > 0, ∀ t ≥ 1, ∀ w : EllipticFiber,
      ‖(2⁻¹ : ℂ) * ((fiberDerivRe (fiberPotential η t) w : ℂ) +
        s * Complex.I * (fiberDerivIm (fiberPotential η t) w : ℂ))‖ ≤
        C * η * Real.exp (-t / 4) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_iteratedFDeriv_iteratedDeriv_fiberPotentialLift_le 0 1
  exact ⟨C, hC, fun η hη t ht w ↦ norm_fiberDel_sign_le_of_fderiv s hs (fun z ↦ by
    simpa only [iteratedDeriv_zero, norm_iteratedFDeriv_one, fiberPotential_ellipticProj] using
      hbd η hη t ht z) w⟩

/-- Exponential decay of `‖(F_η)_w‖` for `η > 0` and `t ≥ 1` (`\cref{lem:heat-fiber}` (4)). -/
theorem exists_norm_fiberDel_fiberPotential_le_exp :
    ∃ C > 0, ∀ η > 0, ∀ t ≥ 1, ∀ w : EllipticFiber,
      ‖fiberDel (fiberPotential η t) w‖ ≤ C * η * Real.exp (-t / 4) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_fiberDel_sign_le_exp (-1) (by norm_num)
  exact ⟨C, hC, fun η hη t ht w ↦ by
    rw [fiberDel_def]; simpa [sub_eq_add_neg, neg_mul] using hbd η hη t ht w⟩

/-- Exponential decay of `‖(F_η)_{\bar w}‖` for `η > 0` and `t ≥ 1`
(`\cref{lem:heat-fiber}` (4)). -/
theorem exists_norm_fiberDelBar_fiberPotential_le_exp :
    ∃ C > 0, ∀ η > 0, ∀ t ≥ 1, ∀ w : EllipticFiber,
      ‖fiberDelBar (fiberPotential η t) w‖ ≤ C * η * Real.exp (-t / 4) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_fiberDel_sign_le_exp 1 (by norm_num)
  exact ⟨C, hC, fun η hη t ht w ↦ by
    rw [fiberDelBar_def]; simpa using hbd η hη t ht w⟩

/-- Exponential decay of `‖∂_t (F_η)_{\bar w}‖` for `η > 0` and `t ≥ 1`
(`\cref{lem:heat-fiber}` (4)). -/
theorem exists_norm_deriv_fiberDelBar_fiberPotential_le_exp :
    ∃ C > 0, ∀ η > 0, ∀ t ≥ 1, ∀ w : EllipticFiber,
      ‖deriv (fun r ↦ fiberDelBar (fiberPotential η r) w) t‖ ≤ C * η * Real.exp (-t / 4) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_iteratedFDeriv_iteratedDeriv_fiberPotentialLift_le 1 1
  refine ⟨C, hC, fun η hη t ht w ↦ ?_⟩
  have htpos : 0 < t := lt_of_lt_of_le one_pos ht
  have hfderiv (z : ℂ) : ‖fderiv ℝ (fun u ↦ heatKernel t (ellipticProj u)) z‖ ≤
      C * Real.exp (-t / 4) := by
    have hcomp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry heatKernel ∘ fun u : ℂ ↦ (t, ellipticProj u)) z :=
      (contMDiffOn_heatKernel.contMDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        ⟨Set.mem_Ioi.mpr htpos, trivial⟩)).comp z ((contMDiffAt_const (c := t)).prodMk
          (isLocalDiffeomorph_ellipticProj.restrictScalars ℝ z).contMDiffAt)
    have hdiff : DifferentiableAt ℝ (fun u : ℂ ↦ heatKernel t (ellipticProj u)) z :=
      (contMDiffAt_iff_contDiffAt.mp hcomp).differentiableAt (by simp)
    have h0 := hbd 1 one_pos t ht z
    rw [norm_iteratedFDeriv_one, show (fun u : ℂ ↦
          iteratedDeriv 1 (fun r ↦ fiberPotentialLift 1 r u) t) =
        fun u ↦ heatKernel t (ellipticProj u) - 1 from funext fun u ↦ by
      simp [iteratedDeriv_one, ← fiberPotential_ellipticProj, deriv_fiberPotential 1 htpos],
      (hdiff.hasFDerivAt.sub_const 1).fderiv] at h0
    simpa only [mul_one] using h0
  rw [deriv_fiberDelBar_fiberPotential η htpos w, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hη.le, show fiberDelBar (heatKernel t) w =
      (2⁻¹ : ℂ) * ((fiberDerivRe (heatKernel t) w : ℂ) +
        (1 : ℝ) * Complex.I * (fiberDerivIm (heatKernel t) w : ℂ)) by simp [fiberDelBar_def]]
  exact (mul_le_mul_of_nonneg_left (norm_fiberDel_sign_le_of_fderiv 1 (by norm_num) hfderiv w)
    hη.le).trans_eq (by ring)

/-- Exponential decay of `|(F_η)_{w\bar w}|` for `η > 0` and `t ≥ 1`
(`\cref{lem:heat-fiber}` (4)). -/
theorem exists_abs_fiberLaplacian_fiberPotential_le_exp :
    ∃ C > 0, ∀ η > 0, ∀ t ≥ 1, ∀ w : EllipticFiber,
      |fiberLaplacian (fiberPotential η t) w| ≤ C * η * Real.exp (-t / 4) := by
  obtain ⟨C, hC, hbd⟩ := exists_heatKernel_sub_one_le_exp
  refine ⟨C, hC, fun η hη t ht w ↦ ?_⟩
  rw [fiberLaplacian_fiberPotential η (lt_of_lt_of_le one_pos ht) w, abs_mul, abs_of_pos hη]
  exact (mul_le_mul_of_nonneg_left (hbd ht w) hη.le).trans_eq (by ring)

end Papers.arxiv_2608_21053

end
