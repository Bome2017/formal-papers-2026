module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Reversed
   inequality of the Herbst-type and the related Euler-Lagrange system", arXiv:2607.05928,
   https://arxiv.org/abs/2607.05928. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.05928/README.md.
-/

public import Papers.arxiv_2607_05928.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Existence and Nonexistence for the Herbst-Type Integral System

Formalization of the subcritical nonexistence and critical radial power-profile existence results
for the Herbst-type integral system on $\mathbb{R}^n \setminus \{0\}$ from `arXiv:2607.05928v1`
(*Reversed inequality of the Herbst-type and the related Euler–Lagrange system* by Tiantian Zhou
and Yutian Lei), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.05928».no_pos_supersol_herbst_subcritical`: nonexistence of positive
  super-solutions in $L_{\mathrm{loc}}^\infty(\mathbb{R}^n \setminus \{0\})$ when
  $q_1 q_2 < 1$, $q_1 \le \gamma / (n - \gamma)$, or $q_2 \ge (n - \gamma) / \gamma$.
- `Papers.«arxiv-2607.05928».pos_herbstSystemSolution_exponent_bounds`: necessary strict
  exponent bounds $1 \le q_1 q_2$, $\gamma / (n - \gamma) < q_1$, and
  $q_2 < (n - \gamma) / \gamma$ for positive solutions in
  $L_{\mathrm{loc}}^\infty(\mathbb{R}^n \setminus \{0\})$.
- `Papers.«arxiv-2607.05928».exists_radial_supersol_and_subsol_herbst_critical`: existence of
  positive radially symmetric, radially decreasing power profiles in
  $L_{\mathrm{loc}}^\infty(\mathbb{R}^n \setminus \{0\})$ that are simultaneously super-solutions
  and lower solutions in the critical regime $q_1 q_2 = 1$ with
  $q_1 > \gamma / (n - \gamma)$ (equivalently $q_2 < (n - \gamma) / \gamma$).
- `Papers.«arxiv-2607.05928».exists_radial_supersol_and_subsol_herbst_critical_witness_dim3`:
  concrete non-vacuity witness on $(n = 3, \gamma = 1, q_1 = 1, q_2 = 1)$.
- `Papers.«arxiv-2607.05928».volume_real_annulus_pos`: positivity of the real Lebesgue volume of a
  nontrivial Euclidean annulus `r ≤ ‖x‖ ≤ R` (`0 < r < R`).

## Source correspondence

- `20246.tex` (`arXiv:2607.05928v1`):
  - Theorem 1.5(i) (`\label{th10}`, `L484-488`) & Section 6 Proof of (i) (`L1414-1500`):
    `no_pos_supersol_herbst_subcritical`, `pos_herbstSystemSolution_exponent_bounds`.
  - Theorem 1.5(ii) (`\label{th10}`, `L490-493`) & Section 6 Proof of (ii) (`L1504-1776`):
    `exists_radial_supersol_and_subsol_herbst_critical`,
    `exists_radial_supersol_and_subsol_herbst_critical_witness_dim3`.

-/

public section

noncomputable section

namespace Papers.arxiv_2607_05928

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

/-! ### Part 1: Euclidean geometry, Haar volume bounds, and radial symmetries -/

/-- First standard unit basis vector in `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`). -/
def unitBasis0 (n : ℕ) (hn : 1 ≤ n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single ⟨0, hn⟩ 1

/-- The standard unit basis vector `unitBasis0 n hn` has norm `1`. -/
lemma norm_unitBasis0 {n : ℕ} (hn : 1 ≤ n) : ‖unitBasis0 n hn‖ = 1 := by
  simp [unitBasis0, PiLp.norm_single]

private lemma unitBasis0_ne_zero {n : ℕ} (hn : 1 ≤ n) : unitBasis0 n hn ≠ 0 := by
  intro h; have h1 := norm_unitBasis0 hn; simp [h] at h1

private lemma exists_norm_eq {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = r :=
  ⟨r • unitBasis0 n hn, by rw [norm_smul, Real.norm_of_nonneg hr, norm_unitBasis0 hn, mul_one]⟩

private lemma nontrivial_euclidean (n : ℕ) (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨unitBasis0 n hn, 0, unitBasis0_ne_zero hn⟩⟩

private lemma finrank_euclidean (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin

private lemma volume_ball_eq {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r) :
    volume (ball x r) =
      ENNReal.ofReal (r ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have := nontrivial_euclidean n hn
  rw [Measure.addHaar_ball_of_pos volume x hr, finrank_euclidean]

/-- Real Lebesgue volume of an open ball `ball x r` (`0 < r`) in `ℝⁿ` (`1 ≤ n`). -/
lemma volume_real_ball_eq {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) =
      r ^ (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [Measure.real, volume_ball_eq hn x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le n), Real.rpow_natCast]; rfl

private lemma volume_real_ball_one_pos (n : ℕ) :
    0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne

private lemma volume_annulus_pos {n : ℕ} (hn : 1 ≤ n) {r R : ℝ} (hr0 : 0 < r) (hrR : r < R) :
    0 < volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 r) := by
  have := nontrivial_euclidean n hn
  have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) r ⊆ closedBall 0 R :=
    (ball_subset_ball hrR.le).trans ball_subset_closedBall
  have hmeas : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) R) =
      volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 r) +
        volume (ball (0 : EuclideanSpace ℝ (Fin n)) r) := by
    calc volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
        = volume ((closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 r) ∪ ball 0 r) := by
          rw [sdiff_union_of_subset hsub]
      _ = _ := measure_union disjoint_sdiff_self_left measurableSet_ball
  have hR0 : 0 < R := hr0.trans hrR
  have hlt : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r) <
      volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) R) := by
    have hv0 : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ 0 :=
      (measure_ball_pos volume 0 zero_lt_one).ne'
    have hvt : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ := measure_ball_lt_top.ne
    rw [Measure.addHaar_closedBall_eq_addHaar_ball, volume_ball_eq hn 0 hr0,
      volume_ball_eq hn 0 hR0, mul_comm _ (volume _), mul_comm _ (volume _)]
    exact ENNReal.mul_lt_mul_right hv0 hvt ((ENNReal.ofReal_lt_ofReal_iff (pow_pos hR0 n)).2
      (pow_lt_pow_left₀ hrR hr0.le (by omega)))
  rw [hmeas] at hlt
  by_contra h0; push Not at h0
  rw [nonpos_iff_eq_zero.1 h0, zero_add] at hlt; exact lt_irrefl _ hlt

/-- Positivity of the real Lebesgue volume of a nontrivial Euclidean annulus `r ≤ ‖x‖ ≤ R`
(`0 < r < R`). -/
lemma volume_real_annulus_pos {n : ℕ} (hn : 1 ≤ n) {r R : ℝ} (hr0 : 0 < r) (hrR : r < R) :
    0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 r) :=
  ENNReal.toReal_pos (volume_annulus_pos hn hr0 hrR).ne'
    (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono Set.sdiff_subset))

private lemma lintegral_smul_euclidean {n : ℕ} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y : EuclideanSpace ℝ (Fin n), f y) =
      ENNReal.ofReal (r ^ (n : ℝ)) * ∫⁻ w : EuclideanSpace ℝ (Fin n), f (r • w) := by
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    (Homeomorph.smulOfNeZero r hr.ne').toMeasurableEquiv
  have hmap : Measure.map e volume =
      ENNReal.ofReal ((r ^ n)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    have h1 := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin n))) hr.ne'
    have habs : |(r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹| = (r ^ n)⁻¹ := by
      rw [finrank_euclidean]; exact abs_of_pos (inv_pos.2 (pow_pos hr n))
    rwa [habs] at h1
  have hint_map : ∫⁻ y, f y ∂(Measure.map e volume) = ∫⁻ w, f (r • w) := by
    rw [lintegral_map hf e.measurable]; rfl
  rw [hmap, lintegral_smul_measure] at hint_map; simp only [smul_eq_mul] at hint_map
  have hcancel : ENNReal.ofReal (r ^ (n : ℝ)) * ENNReal.ofReal ((r ^ n)⁻¹) = 1 := by
    rw [Real.rpow_natCast, ← ENNReal.ofReal_mul (pow_nonneg hr.le n),
      mul_inv_cancel₀ (pow_pos hr n).ne', ENNReal.ofReal_one]
  rw [← hint_map, ← mul_assoc, hcancel, one_mul]

private def householderLinearMap {n : ℕ} (d : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun z := z - ((2 * inner ℝ d z) / ‖d‖ ^ 2) • d
  map_add' x y := by rw [inner_add_right, mul_add, add_div, add_smul]; abel
  map_smul' c x := by
    rw [inner_smul_right, RingHom.id_apply]
    have h : 2 * (c * inner ℝ d x) / ‖d‖ ^ 2 = c * (2 * inner ℝ d x / ‖d‖ ^ 2) := by ring
    rw [h, mul_smul, smul_sub]

private lemma householderLinearMap_involutive {n : ℕ} (d z : EuclideanSpace ℝ (Fin n)) :
    householderLinearMap d (householderLinearMap d z) = z := by
  by_cases hd : d = 0
  · subst hd; simp [householderLinearMap]
  · have hd2 : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hd)
    dsimp only [householderLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hcoeff :
        (2 * (inner ℝ d z - 2 * inner ℝ d z / ‖d‖ ^ 2 * ‖d‖ ^ 2)) / ‖d‖ ^ 2 =
          -((2 * inner ℝ d z) / ‖d‖ ^ 2) := by field_simp [hd2]; ring
    rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma norm_householderLinearMap {n : ℕ} (d z : EuclideanSpace ℝ (Fin n)) :
    ‖householderLinearMap d z‖ = ‖z‖ := by
  by_cases hd : d = 0
  · subst hd; simp [householderLinearMap]
  · have hd2 : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hd)
    have hsq : ‖householderLinearMap d z‖ ^ 2 = ‖z‖ ^ 2 := by
      dsimp only [householderLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_sub_sq_real, inner_smul_right, real_inner_comm z d, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      field_simp [hd2]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private def householderReflection {n : ℕ} (d : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearEquiv :=
    { householderLinearMap d with
      invFun := householderLinearMap d
      left_inv := householderLinearMap_involutive d
      right_inv := householderLinearMap_involutive d }
  norm_map' := norm_householderLinearMap d

private lemma householderReflection_apply {n : ℕ} (d z : EuclideanSpace ℝ (Fin n)) :
    householderReflection d z = z - ((2 * inner ℝ d z) / ‖d‖ ^ 2) • d := rfl

private lemma exists_linearIsometryEquiv_map_eq {n : ℕ}
    {e u : EuclideanSpace ℝ (Fin n)} (hnorm : ‖e‖ = ‖u‖) :
    ∃ T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), T e = u := by
  let d := e - u
  refine ⟨householderReflection d, ?_⟩
  by_cases hd : d = 0
  · have heu : e = u := sub_eq_zero.1 hd; subst heu; simp [d, householderReflection_apply]
  · have hd2 : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hd)
    have hinner : 2 * inner ℝ d e = ‖d‖ ^ 2 := by
      have h1 : inner ℝ (e - u) (e + u) = 0 := by
        rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm u e,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm]; ring
      have h2 : inner ℝ (e - u) (e - u) = ‖d‖ ^ 2 := real_inner_self_eq_norm_sq d
      have h3 : inner ℝ (e - u) (e + u) + inner ℝ (e - u) (e - u) = 2 * inner ℝ d e := by
        rw [← inner_add_right]
        have heq : e + u + (e - u) = (2 : ℝ) • e := by rw [two_smul]; abel
        rw [heq, inner_smul_right]
      linarith
    rw [householderReflection_apply, hinner, div_self hd2, one_smul]; simp [d]

/-! ### Part 2: Super-solution pointwise lower bounds and blow-up helpers -/

/-- Pointwise lower bound on `u x` from a lower bound on the integrand over a finite-measure set
`S` for a Herbst-system super-solution. -/
lemma supersol_u_bound {n : ℕ} {γ q₁ q₂ c₁ c₂ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsup : IsHerbstSuperSolution n γ q₁ q₂ c₁ c₂ u v) (hc₁ : 0 ≤ c₁)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_meas : MeasurableSet S) (hS_fin : volume S ≠ ⊤)
    {m : ℝ} (hm : 0 ≤ m)
    (hbound : ∀ y ∈ S, m ≤ v y ^ q₂ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ γ)) :
    c₁ * m * volume.real S ≤ u x := by
  rcases (isHerbstSuperSolution_def n γ q₁ q₂ c₁ c₂ u v).1 hsup with ⟨hu, _, h1, _⟩
  have hset : ENNReal.ofReal m * volume S ≤
      ∫⁻ y in S, ENNReal.ofReal (v y ^ q₂ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ γ)) := by
    rw [← setLIntegral_const S (ENNReal.ofReal m)]
    exact setLIntegral_mono' hS_meas fun y hy ↦ ENNReal.ofReal_le_ofReal (hbound y hy)
  refine (ENNReal.ofReal_le_ofReal_iff (hu x hx).le).1 ?_
  rw [Measure.real, ENNReal.ofReal_mul (mul_nonneg hc₁ hm),
    ENNReal.ofReal_mul hc₁, ENNReal.ofReal_toReal hS_fin, mul_assoc]
  exact (mul_le_mul_right (hset.trans (setLIntegral_le_lintegral _ _)) _).trans (h1 x hx)

/-- Pointwise lower bound on `v x` from a lower bound on the integrand over a finite-measure set
`S` for a Herbst-system super-solution. -/
lemma supersol_v_bound {n : ℕ} {γ q₁ q₂ c₁ c₂ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsup : IsHerbstSuperSolution n γ q₁ q₂ c₁ c₂ u v) (hc₂ : 0 ≤ c₂)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_meas : MeasurableSet S) (hS_fin : volume S ≠ ⊤)
    {m : ℝ} (hm : 0 ≤ m)
    (hbound : ∀ y ∈ S, m ≤ u y ^ q₁ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖x‖ ^ γ)) :
    c₂ * m * volume.real S ≤ v x := by
  rcases (isHerbstSuperSolution_def n γ q₁ q₂ c₁ c₂ u v).1 hsup with ⟨_, hv, _, h2⟩
  have hset : ENNReal.ofReal m * volume S ≤
      ∫⁻ y in S, ENNReal.ofReal (u y ^ q₁ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖x‖ ^ γ)) := by
    rw [← setLIntegral_const S (ENNReal.ofReal m)]
    exact setLIntegral_mono' hS_meas fun y hy ↦ ENNReal.ofReal_le_ofReal (hbound y hy)
  refine (ENNReal.ofReal_le_ofReal_iff (hv x hx).le).1 ?_
  rw [Measure.real, ENNReal.ofReal_mul (mul_nonneg hc₂ hm),
    ENNReal.ofReal_mul hc₂, ENNReal.ofReal_toReal hS_fin, mul_assoc]
  exact (mul_le_mul_right (hset.trans (setLIntegral_le_lintegral _ _)) _).trans (h2 x hx)

private lemma supersol_u_lintegral_lt_top {n : ℕ} {γ q₁ q₂ c₁ c₂ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsup : IsHerbstSuperSolution n γ q₁ q₂ c₁ c₂ u v) (hc₁ : 0 < c₁)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    (∫⁻ y, ENNReal.ofReal (v y ^ q₂ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ γ))) < ⊤ := by
  rcases (isHerbstSuperSolution_def n γ q₁ q₂ c₁ c₂ u v).1 hsup with ⟨_, _, h1, _⟩
  by_contra htop; rw [not_lt, top_le_iff] at htop; have hle := h1 x hx
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc₁).ne', top_le_iff] at hle
  exact ENNReal.ofReal_ne_top hle

private lemma supersol_v_lintegral_lt_top {n : ℕ} {γ q₁ q₂ c₁ c₂ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsup : IsHerbstSuperSolution n γ q₁ q₂ c₁ c₂ u v) (hc₂ : 0 < c₂)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    (∫⁻ y, ENNReal.ofReal (u y ^ q₁ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖x‖ ^ γ))) < ⊤ := by
  rcases (isHerbstSuperSolution_def n γ q₁ q₂ c₁ c₂ u v).1 hsup with ⟨_, _, _, h2⟩
  by_contra htop; rw [not_lt, top_le_iff] at htop; have hle := h2 x hx
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc₂).ne', top_le_iff] at hle
  exact ENNReal.ofReal_ne_top hle

private lemma lintegral_rpow_ball_eq_top {n : ℕ} (hn : 1 ≤ n) {s R : ℝ}
    (hR : 0 < R) (hs : s ≤ -(n : ℝ)) :
    (∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) R \ {(0 : EuclideanSpace ℝ (Fin n))},
      ENNReal.ofReal (‖y‖ ^ s)) = ⊤ := by
  have := nontrivial_euclidean n hn
  have hnot_int : ¬ IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ s)
      (ball 0 R) volume := by
    rw [TauCeti.integrableOn_norm_rpow_ball_iff (E := EuclideanSpace ℝ (Fin n))
      (mu := volume) hR, finrank_euclidean]; linarith
  have hball_top :
      (∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) R, ENNReal.ofReal (‖y‖ ^ s)) = ⊤ := by
    by_contra hne
    have hlt := lt_top_iff_ne_top.2 hne
    rw [← hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ Real.rpow_nonneg (norm_nonneg y) s)]
      at hlt
    exact hnot_int ⟨(by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ s)
      |>.aestronglyMeasurable, hlt⟩
  have hae : (ball (0 : EuclideanSpace ℝ (Fin n)) R \ {(0 : EuclideanSpace ℝ (Fin n))})
      =ᵐ[volume] ball (0 : EuclideanSpace ℝ (Fin n)) R :=
    sdiff_ae_eq_self.2 (measure_mono_null Set.inter_subset_right (measure_singleton 0))
  rw [Measure.restrict_congr_set hae, hball_top]

private lemma lintegral_rpow_compl_closedBall_eq_top {n : ℕ} (hn : 1 ≤ n) {s R : ℝ}
    (hR : 0 < R) (hs : -(n : ℝ) ≤ s) :
    (∫⁻ y in (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ, ENNReal.ofReal (‖y‖ ^ s)) = ⊤ := by
  have := nontrivial_euclidean n hn
  have hnot_int : ¬ IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ s)
      (closedBall 0 R)ᶜ volume := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := EuclideanSpace ℝ (Fin n))
      (mu := volume) hR, finrank_euclidean]; linarith
  by_contra hne
  have hlt := lt_top_iff_ne_top.2 hne
  rw [← hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ Real.rpow_nonneg (norm_nonneg y) s)]
    at hlt
  exact hnot_int ⟨(by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ s)
    |>.aestronglyMeasurable, hlt⟩

/-! ### Part 3: Subcritical nonexistence (Theorem 1.5(i)) -/

private lemma annulus_rpow_integral_pos {n : ℕ} (hn : 1 ≤ n) {q s : ℝ}
    (hq0 : 0 < q) (hs0 : 0 ≤ s)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_loc : MemLocLpTop {(0 : EuclideanSpace ℝ (Fin n))}ᶜ w)
    (hw_pos : ∀ x, x ≠ 0 → 0 < w x)
    {r R : ℝ} (hr0 : 0 < r) (hrR : r < R) :
    0 < (∫⁻ y in closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 r,
      ENNReal.ofReal (w y ^ q / ‖y‖ ^ s)).toReal := by
  let A := closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 r
  have hA_comp : IsCompact A := (isCompact_closedBall 0 R).diff isOpen_ball
  have hA_sub : A ⊆ {(0 : EuclideanSpace ℝ (Fin n))}ᶜ := by
    intro y hy h0; rw [mem_singleton_iff] at h0; subst h0; simp [A, mem_ball, hr0] at hy
  let g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (w y ^ q / ‖y‖ ^ s)
  have hg_res : AEMeasurable g (volume.restrict A) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      (((hw_loc.aestronglyMeasurable_compl_zero hn).aemeasurable.pow_const q).div
        ((continuous_norm.measurable.pow_const s).aemeasurable))).restrict
  have hpos : 0 < ∫⁻ y in A, g y := by
    let g' := hg_res.mk g
    rw [lintegral_congr_ae hg_res.ae_eq_mk, lintegral_pos_iff_support hg_res.measurable_mk]
    have hsupp : ∀ᵐ y ∂(volume.restrict A), y ∈ Function.support g' := by
      filter_upwards [ae_restrict_mem hA_comp.measurableSet, hg_res.ae_eq_mk] with y hyA heq
      rw [Function.mem_support]; dsimp only [g']; rw [← heq]; have hy0 : y ≠ 0 := hA_sub hyA
      exact (ENNReal.ofReal_pos.2 (div_pos (Real.rpow_pos_of_pos (hw_pos y hy0) q)
        (Real.rpow_pos_of_pos (norm_pos_iff.2 hy0) s))).ne'
    by_contra hzero; rw [not_lt, nonpos_iff_eq_zero] at hzero
    have hae_not : ∀ᵐ y ∂(volume.restrict A), y ∉ Function.support g' := by
      rw [ae_iff]; simpa only [Classical.not_not, Set.ofPred_mem_eq] using hzero
    have hempty : ∀ᵐ y ∂(volume.restrict A), False := by
      filter_upwards [hsupp, hae_not] with y h1 h2; exact h2 h1
    rw [ae_iff] at hempty
    simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hempty
    exact (volume_annulus_pos hn hr0 hrR).ne' hempty
  obtain ⟨M, hM0, hM_ae⟩ := hw_loc.exists_ae_bound hA_comp hA_sub
  have hA_fin : volume A < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_closedBall_lt_top
  have hlt : (∫⁻ y in A, g y) < ⊤ := by
    calc ∫⁻ y in A, g y
        ≤ ∫⁻ _ in A, ENNReal.ofReal (M ^ q / r ^ s) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem hA_comp.measurableSet, hM_ae] with y hyA hyM
          have hy0 : y ≠ 0 := hA_sub hyA
          have hwy_le : w y ≤ M := by
            simpa [Real.norm_of_nonneg (hw_pos y hy0).le] using hyM
          have hr_le : r ≤ ‖y‖ := by
            have hnot : ¬ dist y 0 < r := hyA.2; simpa [dist_zero_right] using hnot
          exact ENNReal.ofReal_le_ofReal (div_le_div₀ (Real.rpow_nonneg hM0 q)
            (Real.rpow_le_rpow (hw_pos y hy0).le hwy_le hq0.le)
            (Real.rpow_pos_of_pos hr0 s) (Real.rpow_le_rpow hr0.le hr_le hs0))
      _ = ENNReal.ofReal (M ^ q / r ^ s) * volume A := setLIntegral_const A _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA_fin
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

private lemma annulus_large_norm_lintegral_lb {n : ℕ} {γ q s c : ℝ}
    (hn : 1 ≤ n) (hγn : γ < (n : ℝ)) (hq0 : 0 < q) (hs0 : 0 ≤ s) (hc0 : 0 < c)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_loc : MemLocLpTop {(0 : EuclideanSpace ℝ (Fin n))}ᶜ w)
    (hw_pos : ∀ x, x ≠ 0 → 0 < w x) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin n), 4 ≤ ‖x‖ →
      ENNReal.ofReal (C * ‖x‖ ^ (-((n : ℝ) - γ))) ≤ ENNReal.ofReal c *
        ∫⁻ y, ENNReal.ofReal (w y ^ q / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ s)) := by
  let A := closedBall (0 : EuclideanSpace ℝ (Fin n)) 2 \ ball 0 1
  have hI := annulus_rpow_integral_pos hn hq0 hs0 hw_loc hw_pos zero_lt_one one_lt_two
  have hfin : (∫⁻ y in A, ENNReal.ofReal (w y ^ q / ‖y‖ ^ s)) ≠ ⊤ := by
    by_contra htop; rw [htop] at hI; simp at hI
  have hng : 0 < (n : ℝ) - γ := sub_pos.2 hγn
  refine ⟨c * ((3 / 2 : ℝ) ^ ((n : ℝ) - γ))⁻¹ *
    (∫⁻ y in A, ENNReal.ofReal (w y ^ q / ‖y‖ ^ s)).toReal, by positivity, fun x hx ↦ ?_⟩
  have hcoeff_nn : 0 ≤ c * ((3 / 2 : ℝ) ^ ((n : ℝ) - γ) * ‖x‖ ^ ((n : ℝ) - γ))⁻¹ := by positivity
  have hmono :
      ENNReal.ofReal (((3 / 2 : ℝ) ^ ((n : ℝ) - γ) * ‖x‖ ^ ((n : ℝ) - γ))⁻¹) *
        (∫⁻ y in A, ENNReal.ofReal (w y ^ q / ‖y‖ ^ s)) ≤
      ∫⁻ y, ENNReal.ofReal (w y ^ q / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ s)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' ((isCompact_closedBall 0 2).diff isOpen_ball).measurableSet
      fun y hy ↦ ?_).trans (setLIntegral_le_lintegral _ _)
    have hy0 : y ≠ 0 := by intro h0; subst h0; simp [mem_ball] at hy
    have hy2 : ‖y‖ ≤ 2 := by simpa [A, mem_closedBall] using hy.1
    have hwy_pos : 0 < w y := hw_pos y hy0
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have hxy : ‖x - y‖ ≤ (3 / 2 : ℝ) * ‖x‖ := by linarith [norm_sub_le x y]
    have hxy_pow : ‖x - y‖ ^ ((n : ℝ) - γ) ≤
        (3 / 2 : ℝ) ^ ((n : ℝ) - γ) * ‖x‖ ^ ((n : ℝ) - γ) := by
      rw [← Real.mul_rpow (by positivity) (by linarith)]
      exact Real.rpow_le_rpow (norm_nonneg _) hxy hng.le
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ((3 / 2 : ℝ) ^ ((n : ℝ) - γ) * ‖x‖ ^ ((n : ℝ) - γ))⁻¹ * (w y ^ q / ‖y‖ ^ s)
        = (w y ^ q / ‖y‖ ^ s) / ((3 / 2 : ℝ) ^ ((n : ℝ) - γ) * ‖x‖ ^ ((n : ℝ) - γ)) := by ring
      _ ≤ (w y ^ q / ‖y‖ ^ s) / ‖x - y‖ ^ ((n : ℝ) - γ) :=
          div_le_div_of_nonneg_left (by positivity)
            (Real.rpow_pos_of_pos (norm_sub_pos_iff.2 (by intro h; subst h; linarith)) _) hxy_pow
      _ = w y ^ q / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ s) := by rw [div_div, mul_comm]
  have hrew : c * ((3 / 2 : ℝ) ^ ((n : ℝ) - γ))⁻¹ *
      (∫⁻ y in A, ENNReal.ofReal (w y ^ q / ‖y‖ ^ s)).toReal * ‖x‖ ^ (-((n : ℝ) - γ)) =
      (c * ((3 / 2 : ℝ) ^ ((n : ℝ) - γ) * ‖x‖ ^ ((n : ℝ) - γ))⁻¹) *
        (∫⁻ y in A, ENNReal.ofReal (w y ^ q / ‖y‖ ^ s)).toReal := by
    rw [Real.rpow_neg (by linarith), mul_inv]; ring
  rw [hrew, ENNReal.ofReal_mul hcoeff_nn, ENNReal.ofReal_toReal hfin,
    ENNReal.ofReal_mul hc0.le, mul_assoc]
  gcongr

private lemma large_norm_initial_bounds {n : ℕ} {γ q₁ q₂ c₁ c₂ : ℝ}
    (hn : 1 ≤ n) (hγ0 : 0 < γ) (hγn : γ < (n : ℝ)) (hq₁0 : 0 < q₁) (hq₂0 : 0 < q₂)
    (hc₁0 : 0 < c₁) (hc₂0 : 0 < c₂)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_loc : MemLocLpTop {(0 : EuclideanSpace ℝ (Fin n))}ᶜ u)
    (hv_loc : MemLocLpTop {(0 : EuclideanSpace ℝ (Fin n))}ᶜ v)
    (hsup : IsHerbstSuperSolution n γ q₁ q₂ c₁ c₂ u v) :
    (∃ cv > 0, ∀ x : EuclideanSpace ℝ (Fin n), 4 ≤ ‖x‖ → cv * ‖x‖ ^ (-((n : ℝ) - γ)) ≤ u x) ∧
      (∃ cu > 0, ∀ x : EuclideanSpace ℝ (Fin n), 4 ≤ ‖x‖ → cu * ‖x‖ ^ (-(n : ℝ)) ≤ v x) := by
  rcases (isHerbstSuperSolution_def n γ q₁ q₂ c₁ c₂ u v).1 hsup with ⟨hu_pos, hv_pos, h1, h2⟩
  obtain ⟨cv, hcv, hcv_int⟩ :=
    annulus_large_norm_lintegral_lb hn hγn hq₂0 hγ0.le hc₁0 hv_loc hv_pos
  obtain ⟨cu, hcu, hcu_int⟩ :=
    annulus_large_norm_lintegral_lb hn hγn hq₁0 le_rfl hc₂0 hu_loc hu_pos
  refine ⟨⟨cv, hcv, fun x hx ↦ ?_⟩, ⟨cu, hcu, fun x hx ↦ ?_⟩⟩
  · have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (by linarith)
    exact (ENNReal.ofReal_le_ofReal_iff (hu_pos x hx0).le).1 ((hcv_int x hx).trans (h1 x hx0))
  · have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (by linarith)
    have hx_pos : 0 < ‖x‖ := by linarith
    have hmul : ENNReal.ofReal (cu * ‖x‖ ^ (-(n : ℝ))) ≤ ENNReal.ofReal (v x) := by
      have heq : cu * ‖x‖ ^ (-(n : ℝ)) = (cu * ‖x‖ ^ (-((n : ℝ) - γ))) * ‖x‖ ^ (-γ) := by
        rw [mul_assoc, ← Real.rpow_add hx_pos]; congr 2; ring
      rw [heq, ENNReal.ofReal_mul (by positivity)]
      calc ENNReal.ofReal (cu * ‖x‖ ^ (-((n : ℝ) - γ))) * ENNReal.ofReal (‖x‖ ^ (-γ))
          ≤ (ENNReal.ofReal c₂ *
              ∫⁻ y, ENNReal.ofReal (u y ^ q₁ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ (0 : ℝ)))) *
              ENNReal.ofReal (‖x‖ ^ (-γ)) := by gcongr; exact hcu_int x hx
        _ = ENNReal.ofReal c₂ *
              ∫⁻ y, ENNReal.ofReal (u y ^ q₁ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖x‖ ^ γ)) := by
            rw [mul_assoc, mul_comm _ (ENNReal.ofReal (‖x‖ ^ (-γ))),
              ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1; refine lintegral_congr fun y ↦ ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; rw [Real.rpow_zero, mul_one, Real.rpow_neg hx_pos.le]; ring
        _ ≤ ENNReal.ofReal (v x) := h2 x hx0
    exact (ENNReal.ofReal_le_ofReal_iff (hv_pos x hx0).le).1 hmul

private lemma ball_boost_step {n : ℕ} {q c D₀ C R₀ α : ℝ}
    (hn : 1 ≤ n) (hq0 : 0 < q) (hc0 : 0 < c)
    (hD₀ : 0 < D₀) (hC : 0 < C) (hR₀ : 4 ≤ R₀) (hα : 0 < α)
    {w z : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_lb : ∀ y : EuclideanSpace ℝ (Fin n), R₀ ≤ ‖y‖ → C * ‖y‖ ^ (-α) ≤ w y)
    (hsup_step : ∀ {x : EuclideanSpace ℝ (Fin n)} {m : ℝ},
      x ≠ 0 → 0 ≤ m →
      (∀ y ∈ ball x (‖x‖ / 2) \ {x}, m ≤ w y ^ q / (D₀ * ‖x‖ ^ (n : ℝ))) →
      c * m * volume.real (ball x (‖x‖ / 2) \ {x}) ≤ z x) :
    ∃ C' > 0, ∀ x : EuclideanSpace ℝ (Fin n), 2 * R₀ ≤ ‖x‖ → C' * ‖x‖ ^ (-(q * α)) ≤ z x := by
  have := nontrivial_euclidean n hn
  have hB1 := volume_real_ball_one_pos n
  let k := c * (C ^ q * (3 / 2 : ℝ) ^ (-(q * α)) / D₀) *
    ((1 / 2 : ℝ) ^ (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))
  refine ⟨k, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 hx_pos.ne'
  let m := (C ^ q * (3 / 2 : ℝ) ^ (-(q * α)) / D₀) * ‖x‖ ^ (-(q * α) - (n : ℝ))
  let S := ball x (‖x‖ / 2) \ {x}
  have hae : S =ᵐ[volume] ball x (‖x‖ / 2) :=
    sdiff_ae_eq_self.2 (measure_mono_null Set.inter_subset_right (measure_singleton x))
  have hvol : volume.real S =
      (‖x‖ / 2) ^ (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [Measure.real, measure_congr hae, ← Measure.real, volume_real_ball_eq hn x (by positivity)]
  have hsub := hsup_step hx0 (by positivity : 0 ≤ m) fun y hy ↦ ?_
  · change c * m * volume.real S ≤ z x at hsub
    rw [hvol, div_eq_mul_inv, mul_comm ‖x‖ 2⁻¹, Real.mul_rpow (by positivity) hx_pos.le] at hsub
    have hpow : ‖x‖ ^ (-(q * α) - (n : ℝ)) * ‖x‖ ^ (n : ℝ) = ‖x‖ ^ (-(q * α)) := by
      rw [← Real.rpow_add hx_pos, sub_add_cancel]
    have hrew : c * m * ((2⁻¹ : ℝ) ^ (n : ℝ) * ‖x‖ ^ (n : ℝ) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) = k * ‖x‖ ^ (-(q * α)) := by
      dsimp only [m, k]; rw [one_div 2]
      calc _ = (c * (C ^ q * (3 / 2 : ℝ) ^ (-(q * α)) / D₀) *
              ((2⁻¹ : ℝ) ^ (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))) *
              (‖x‖ ^ (-(q * α) - (n : ℝ)) * ‖x‖ ^ (n : ℝ)) := by ring
        _ = _ := by rw [hpow]
    rwa [hrew] at hsub
  · have hy_ball : ‖x - y‖ < ‖x‖ / 2 := by simpa [mem_ball, dist_comm, dist_eq_norm] using hy.1
    have hy_lo : ‖x‖ / 2 ≤ ‖y‖ := by
      have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa [sub_add_cancel] using norm_add_le (x - y) y
      linarith
    have hy_hi : ‖y‖ ≤ (3 / 2 : ℝ) * ‖x‖ := by
      have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
        calc ‖y‖ = ‖x - (x - y)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le x (x - y)
      linarith
    have hy_pos : 0 < ‖y‖ := by linarith
    have hw_pow : C ^ q * ((3 / 2 : ℝ) ^ (-(q * α)) * ‖x‖ ^ (-(q * α))) ≤ w y ^ q := by
      calc C ^ q * ((3 / 2 : ℝ) ^ (-(q * α)) * ‖x‖ ^ (-(q * α)))
          = C ^ q * ((3 / 2 : ℝ) * ‖x‖) ^ (-(q * α)) := by
            rw [Real.mul_rpow (by positivity) hx_pos.le]
        _ ≤ C ^ q * ‖y‖ ^ (-(q * α)) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hy_pos hy_hi (by nlinarith)) (by positivity)
        _ = (C * ‖y‖ ^ (-α)) ^ q := by
            rw [Real.mul_rpow hC.le (Real.rpow_nonneg hy_pos.le _),
              ← Real.rpow_mul hy_pos.le, neg_mul, mul_comm α q]
        _ ≤ w y ^ q := Real.rpow_le_rpow (by positivity) (hw_lb y (by linarith)) hq0.le
    calc m = (C ^ q * ((3 / 2 : ℝ) ^ (-(q * α)) * ‖x‖ ^ (-(q * α)))) / (D₀ * ‖x‖ ^ (n : ℝ)) := by
          dsimp only [m]
          rw [sub_eq_add_neg, Real.rpow_add hx_pos, Real.rpow_neg hx_pos.le (n : ℝ)]; ring
      _ ≤ w y ^ q / (D₀ * ‖x‖ ^ (n : ℝ)) :=
          div_le_div_of_nonneg_right hw_pow (by positivity)

private lemma ball_punctured_geom {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} (hx0 : x ≠ 0)
    (hy : y ∈ ball x (‖x‖ / 2) \ {x}) :
    x - y ≠ 0 ∧ 0 < ‖y‖ ∧ ‖x - y‖ < ‖x‖ / 2 ∧ ‖y‖ ≤ (3 / 2 : ℝ) * ‖x‖ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hy_ball : ‖x - y‖ < ‖x‖ / 2 := by simpa [mem_ball, dist_comm, dist_eq_norm] using hy.1
  have hy_lo : ‖x‖ / 2 ≤ ‖y‖ := by
    have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa [sub_add_cancel] using norm_add_le (x - y) y
    linarith
  have hy_hi : ‖y‖ ≤ (3 / 2 : ℝ) * ‖x‖ := by
    have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      simpa [sub_sub_cancel] using norm_sub_le x (x - y)
    linarith
  exact ⟨sub_ne_zero.2 (Ne.symm (by simpa using hy.2)), by linarith, hy_ball, hy_hi⟩

private lemma u_ball_boost_of_v_bound {n : ℕ} {γ q₁ q₂ c₁ c₂ C R₀ α : ℝ}
    (hn : 1 ≤ n) (hγ0 : 0 < γ) (hγn : γ < (n : ℝ)) (hq₂0 : 0 < q₂) (hc₁0 : 0 < c₁)
    (hC : 0 < C) (hR₀ : 4 ≤ R₀) (hα : 0 < α)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsup : IsHerbstSuperSolution n γ q₁ q₂ c₁ c₂ u v)
    (hv_lb : ∀ y : EuclideanSpace ℝ (Fin n), R₀ ≤ ‖y‖ → C * ‖y‖ ^ (-α) ≤ v y) :
    ∃ C' > 0, ∀ x : EuclideanSpace ℝ (Fin n), 2 * R₀ ≤ ‖x‖ → C' * ‖x‖ ^ (-(q₂ * α)) ≤ u x := by
  rcases (isHerbstSuperSolution_def n γ q₁ q₂ c₁ c₂ u v).1 hsup with ⟨_, hv_pos, _, _⟩
  have hng : 0 < (n : ℝ) - γ := sub_pos.2 hγn
  refine ball_boost_step hn hq₂0 hc₁0
    (D₀ := (1 / 2 : ℝ) ^ ((n : ℝ) - γ) * (3 / 2 : ℝ) ^ γ) (by positivity) hC hR₀ hα hv_lb ?_
  intro x m hx0 hm hbound
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  refine supersol_u_bound hsup hc₁0.le hx0 (measurableSet_ball.diff (measurableSet_singleton x))
    (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.sdiff_subset)) hm fun y hy ↦ ?_
  obtain ⟨hxy_ne, hy_pos, hy_ball, hy_hi⟩ := ball_punctured_geom hx0 hy
  have hvy_pos : 0 < v y := hv_pos y (norm_ne_zero_iff.1 hy_pos.ne')
  have hxy_pow : ‖x - y‖ ^ ((n : ℝ) - γ) ≤ (1 / 2 : ℝ) ^ ((n : ℝ) - γ) * ‖x‖ ^ ((n : ℝ) - γ) := by
    rw [← Real.mul_rpow (by positivity) hx_pos.le, one_div_mul_eq_div]
    exact Real.rpow_le_rpow (norm_nonneg _) hy_ball.le hng.le
  have hy_gam : ‖y‖ ^ γ ≤ (3 / 2 : ℝ) ^ γ * ‖x‖ ^ γ := by
    rw [← Real.mul_rpow (by positivity) hx_pos.le]; exact Real.rpow_le_rpow hy_pos.le hy_hi hγ0.le
  have hden : ‖x - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ γ ≤
      ((1 / 2 : ℝ) ^ ((n : ℝ) - γ) * (3 / 2 : ℝ) ^ γ) * ‖x‖ ^ (n : ℝ) := by
    calc ‖x - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ γ
        ≤ ((1 / 2 : ℝ) ^ ((n : ℝ) - γ) * ‖x‖ ^ ((n : ℝ) - γ)) * ((3 / 2 : ℝ) ^ γ * ‖x‖ ^ γ) :=
          mul_le_mul hxy_pow hy_gam (Real.rpow_nonneg hy_pos.le γ) (by positivity)
      _ = ((1 / 2 : ℝ) ^ ((n : ℝ) - γ) * (3 / 2 : ℝ) ^ γ) * (‖x‖ ^ ((n : ℝ) - γ) * ‖x‖ ^ γ) := by
          ring
      _ = _ := by rw [← Real.rpow_add hx_pos, sub_add_cancel]
  exact (hbound y hy).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)

private lemma v_ball_boost_of_u_bound {n : ℕ} {γ q₁ q₂ c₁ c₂ C R₀ α : ℝ}
    (hn : 1 ≤ n) (hγn : γ < (n : ℝ)) (hq₁0 : 0 < q₁) (hc₂0 : 0 < c₂)
    (hC : 0 < C) (hR₀ : 4 ≤ R₀) (hα : 0 < α)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsup : IsHerbstSuperSolution n γ q₁ q₂ c₁ c₂ u v)
    (hu_lb : ∀ y : EuclideanSpace ℝ (Fin n), R₀ ≤ ‖y‖ → C * ‖y‖ ^ (-α) ≤ u y) :
    ∃ C' > 0, ∀ x : EuclideanSpace ℝ (Fin n), 2 * R₀ ≤ ‖x‖ → C' * ‖x‖ ^ (-(q₁ * α)) ≤ v x := by
  rcases (isHerbstSuperSolution_def n γ q₁ q₂ c₁ c₂ u v).1 hsup with ⟨hu_pos, _, _, _⟩
  have hng : 0 < (n : ℝ) - γ := sub_pos.2 hγn
  refine ball_boost_step hn hq₁0 hc₂0
    (D₀ := (1 / 2 : ℝ) ^ ((n : ℝ) - γ)) (by positivity) hC hR₀ hα hu_lb ?_
  intro x m hx0 hm hbound
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  refine supersol_v_bound hsup hc₂0.le hx0 (measurableSet_ball.diff (measurableSet_singleton x))
    (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.sdiff_subset)) hm fun y hy ↦ ?_
  obtain ⟨hxy_ne, hy_pos, hy_ball, _⟩ := ball_punctured_geom hx0 hy
  have huy_pos : 0 < u y := hu_pos y (norm_ne_zero_iff.1 hy_pos.ne')
  have hxy_pow : ‖x - y‖ ^ ((n : ℝ) - γ) ≤ (1 / 2 : ℝ) ^ ((n : ℝ) - γ) * ‖x‖ ^ ((n : ℝ) - γ) := by
    rw [← Real.mul_rpow (by positivity) hx_pos.le, one_div_mul_eq_div]
    exact Real.rpow_le_rpow (norm_nonneg _) hy_ball.le hng.le
  have hden : ‖x - y‖ ^ ((n : ℝ) - γ) * ‖x‖ ^ γ ≤
      (1 / 2 : ℝ) ^ ((n : ℝ) - γ) * ‖x‖ ^ (n : ℝ) := by
    calc ‖x - y‖ ^ ((n : ℝ) - γ) * ‖x‖ ^ γ
        ≤ ((1 / 2 : ℝ) ^ ((n : ℝ) - γ) * ‖x‖ ^ ((n : ℝ) - γ)) * ‖x‖ ^ γ :=
          mul_le_mul_of_nonneg_right hxy_pow (Real.rpow_nonneg hx_pos.le γ)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hx_pos, sub_add_cancel]
  exact (hbound y hy).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)

private lemma false_of_u_large_rpow_bound {n : ℕ} {γ q₁ q₂ c₁ c₂ C R₀ α : ℝ}
    (hn : 1 ≤ n) (hγn : γ < (n : ℝ)) (hq₁0 : 0 < q₁) (hc₂0 : 0 < c₂)
    (hC : 0 < C) (hα_ub : q₁ * α ≤ γ)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsup : IsHerbstSuperSolution n γ q₁ q₂ c₁ c₂ u v)
    (hu_lb : ∀ y : EuclideanSpace ℝ (Fin n), R₀ ≤ ‖y‖ → C * ‖y‖ ^ (-α) ≤ u y) :
    False := by
  rcases (isHerbstSuperSolution_def n γ q₁ q₂ c₁ c₂ u v).1 hsup with ⟨hu_pos, _, _, _⟩
  have hng : 0 < (n : ℝ) - γ := sub_pos.2 hγn
  let R : ℝ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right R₀ 1
  have hR0 : R₀ ≤ R := le_max_left R₀ 1
  obtain ⟨x, hxR⟩ := exists_norm_eq hn (by linarith : 0 ≤ R)
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  let S := (closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R))ᶜ
  let c' := C ^ q₁ / ((3 / 2 : ℝ) ^ ((n : ℝ) - γ) * R ^ γ)
  have hc'_pos : 0 < c' := by positivity
  let s := γ - (n : ℝ) - q₁ * α
  have htop := lintegral_rpow_compl_closedBall_eq_top hn (by positivity : 0 < 2 * R)
    (by dsimp only [s]; linarith : -(n : ℝ) ≤ s)
  have hinf : (∫⁻ y, ENNReal.ofReal (u y ^ q₁ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖x‖ ^ γ))) = ⊤ := by
    rw [eq_top_iff]
    calc ⊤ = ENNReal.ofReal c' * (∫⁻ y in S, ENNReal.ofReal (‖y‖ ^ s)) := by
          rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc'_pos).ne']
      _ = ∫⁻ y in S, ENNReal.ofReal (c' * ‖y‖ ^ s) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact setLIntegral_congr_fun isClosed_closedBall.measurableSet.compl
            fun y _ ↦ (ENNReal.ofReal_mul hc'_pos.le).symm
      _ ≤ ∫⁻ y in S, ENNReal.ofReal (u y ^ q₁ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖x‖ ^ γ)) := by
          refine setLIntegral_mono' isClosed_closedBall.measurableSet.compl fun y hy ↦
            ENNReal.ofReal_le_ofReal ?_
          have hy2R : 2 * R < ‖y‖ := by simpa [S, mem_closedBall] using hy
          have hy_pos : 0 < ‖y‖ := by linarith
          have huy_pos : 0 < u y := hu_pos y (norm_ne_zero_iff.1 hy_pos.ne')
          have hxy_ne : x - y ≠ 0 := sub_ne_zero.2 (by intro h; subst h; linarith)
          have hu_pow : C ^ q₁ * ‖y‖ ^ (-(q₁ * α)) ≤ u y ^ q₁ := by
            calc C ^ q₁ * ‖y‖ ^ (-(q₁ * α))
                = (C * ‖y‖ ^ (-α)) ^ q₁ := by
                  rw [Real.mul_rpow hC.le (Real.rpow_nonneg hy_pos.le _),
                    ← Real.rpow_mul hy_pos.le, neg_mul, mul_comm α q₁]
              _ ≤ u y ^ q₁ := Real.rpow_le_rpow (by positivity) (hu_lb y (by linarith)) hq₁0.le
          have hxy : ‖x - y‖ ≤ (3 / 2 : ℝ) * ‖y‖ := by linarith [norm_sub_le x y]
          have hxy_pow : ‖x - y‖ ^ ((n : ℝ) - γ) ≤
              (3 / 2 : ℝ) ^ ((n : ℝ) - γ) * ‖y‖ ^ ((n : ℝ) - γ) := by
            rw [← Real.mul_rpow (by positivity) hy_pos.le]
            exact Real.rpow_le_rpow (norm_nonneg _) hxy hng.le
          have hsplit_s : ‖y‖ ^ s = ‖y‖ ^ (-(q₁ * α)) * ‖y‖ ^ (-((n : ℝ) - γ)) := by
            dsimp only [s]
            rw [show γ - (n : ℝ) - q₁ * α = -(q₁ * α) + -((n : ℝ) - γ) by ring,
              Real.rpow_add hy_pos]
          calc c' * ‖y‖ ^ s
              = (C ^ q₁ * ‖y‖ ^ (-(q₁ * α))) /
                  (((3 / 2 : ℝ) ^ ((n : ℝ) - γ) * ‖y‖ ^ ((n : ℝ) - γ)) * ‖x‖ ^ γ) := by
                dsimp only [c']; rw [hxR, hsplit_s, Real.rpow_neg hy_pos.le ((n : ℝ) - γ)]; ring
            _ ≤ u y ^ q₁ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖x‖ ^ γ) :=
                div_le_div₀ (by positivity) hu_pow (by positivity)
                  (mul_le_mul_of_nonneg_right hxy_pow (Real.rpow_nonneg (norm_nonneg x) γ))
      _ ≤ ∫⁻ y, ENNReal.ofReal (u y ^ q₁ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖x‖ ^ γ)) :=
          setLIntegral_le_lintegral _ _
  exact (supersol_v_lintegral_lt_top hsup hc₂0 hx0).ne hinf

private lemma false_of_q₂_ge {n : ℕ} {γ q₁ q₂ c₁ c₂ : ℝ}
    (hn : 1 ≤ n) (hγ0 : 0 < γ) (hγn : γ < (n : ℝ)) (hq₁0 : 0 < q₁) (hq₂0 : 0 < q₂)
    (hc₁0 : 0 < c₁) (hc₂0 : 0 < c₂) (hq₂_ge : ((n : ℝ) - γ) / γ ≤ q₂)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_loc : MemLocLpTop {(0 : EuclideanSpace ℝ (Fin n))}ᶜ v)
    (hsup : IsHerbstSuperSolution n γ q₁ q₂ c₁ c₂ u v) :
    False := by
  rcases (isHerbstSuperSolution_def n γ q₁ q₂ c₁ c₂ u v).1 hsup with ⟨hu_pos, hv_pos, h1, _⟩
  have hng : 0 < (n : ℝ) - γ := sub_pos.2 hγn
  let A₂₃ := closedBall (0 : EuclideanSpace ℝ (Fin n)) 3 \ ball 0 2
  have hIv := annulus_rpow_integral_pos hn hq₂0 hγ0.le hv_loc hv_pos zero_lt_two
    (by norm_num : (2 : ℝ) < 3)
  have hIv_fin : (∫⁻ z in A₂₃, ENNReal.ofReal (v z ^ q₂ / ‖z‖ ^ γ)) ≠ ⊤ := by
    by_contra htop; rw [htop] at hIv; simp at hIv
  let m₀ := c₁ * ((4 : ℝ) ^ ((n : ℝ) - γ))⁻¹ *
    (∫⁻ z in A₂₃, ENNReal.ofReal (v z ^ q₂ / ‖z‖ ^ γ)).toReal
  have hm₀_pos : 0 < m₀ := by positivity
  have hu_unit : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 → ‖y‖ ≤ 1 → m₀ ≤ u y := by
    intro y hy0 hy1
    have hcoeff_nn : 0 ≤ c₁ * ((4 : ℝ) ^ ((n : ℝ) - γ))⁻¹ := by positivity
    have hmono :
        ENNReal.ofReal (((4 : ℝ) ^ ((n : ℝ) - γ))⁻¹) *
          (∫⁻ z in A₂₃, ENNReal.ofReal (v z ^ q₂ / ‖z‖ ^ γ)) ≤
        ∫⁻ z, ENNReal.ofReal (v z ^ q₂ / (‖y - z‖ ^ ((n : ℝ) - γ) * ‖z‖ ^ γ)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (setLIntegral_mono' ((isCompact_closedBall 0 3).diff isOpen_ball).measurableSet
        fun z hz ↦ ?_).trans (setLIntegral_le_lintegral _ _)
      have hz0 : z ≠ 0 := by intro h0; subst h0; simp [mem_ball] at hz
      have hz3 : ‖z‖ ≤ 3 := by simpa [A₂₃, mem_closedBall] using hz.1
      have hvz_pos : 0 < v z := hv_pos z hz0
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hyz : ‖y - z‖ ≤ 4 := by linarith [norm_sub_le y z]
      have hyz_pow : ‖y - z‖ ^ ((n : ℝ) - γ) ≤ (4 : ℝ) ^ ((n : ℝ) - γ) :=
        Real.rpow_le_rpow (norm_nonneg _) hyz hng.le
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ((4 : ℝ) ^ ((n : ℝ) - γ))⁻¹ * (v z ^ q₂ / ‖z‖ ^ γ)
          = (v z ^ q₂ / ‖z‖ ^ γ) / (4 : ℝ) ^ ((n : ℝ) - γ) := by ring
        _ ≤ (v z ^ q₂ / ‖z‖ ^ γ) / ‖y - z‖ ^ ((n : ℝ) - γ) :=
            div_le_div_of_nonneg_left (by positivity)
              (Real.rpow_pos_of_pos (norm_sub_pos_iff.2 (by
                intro h; subst h
                have hz2 : 2 ≤ ‖y‖ := by simpa [A₂₃, mem_ball] using hz.2
                linarith)) _) hyz_pow
        _ = v z ^ q₂ / (‖y - z‖ ^ ((n : ℝ) - γ) * ‖z‖ ^ γ) := by rw [div_div, mul_comm]
    have hle : ENNReal.ofReal m₀ ≤ ENNReal.ofReal (u y) := by
      dsimp only [m₀]
      rw [ENNReal.ofReal_mul hcoeff_nn, ENNReal.ofReal_toReal hIv_fin,
        ENNReal.ofReal_mul hc₁0.le, mul_assoc]
      exact (mul_le_mul_right hmono _).trans (h1 y hy0)
    exact (ENNReal.ofReal_le_ofReal_iff (hu_pos y hy0).le).1 hle
  let A₁ := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ ball 0 (1 / 2)
  have hA₁_vol : 0 < volume.real A₁ := volume_real_annulus_pos hn (by norm_num) (by norm_num)
  let c₃ := c₂ * (m₀ ^ q₁ / (5 / 4 : ℝ) ^ ((n : ℝ) - γ)) * volume.real A₁
  have hc₃_pos : 0 < c₃ := by positivity
  have hv_small : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → ‖x‖ ≤ 1 / 4 →
      c₃ * ‖x‖ ^ (-γ) ≤ v x := by
    intro x hx0 hx4
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hsub := supersol_v_bound hsup hc₂0.le hx0
      ((isCompact_closedBall 0 1).diff isOpen_ball).measurableSet
      (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono Set.sdiff_subset))
      (m := (m₀ ^ q₁ / (5 / 4 : ℝ) ^ ((n : ℝ) - γ)) * ‖x‖ ^ (-γ)) (by positivity)
      (S := A₁) fun y hy ↦ ?_
    · have hrew : c₂ * ((m₀ ^ q₁ / (5 / 4 : ℝ) ^ ((n : ℝ) - γ)) * ‖x‖ ^ (-γ)) * volume.real A₁ =
          c₃ * ‖x‖ ^ (-γ) := by dsimp only [c₃]; ring
      rwa [hrew] at hsub
    · have hy0 : y ≠ 0 := by intro h0; subst h0; simp [A₁, mem_ball] at hy
      have hy1 : ‖y‖ ≤ 1 := by simpa [A₁, mem_closedBall] using hy.1
      have huy_pos : 0 < u y := hu_pos y hy0
      have hxy_ne : x - y ≠ 0 := by
        intro h0; have heq := sub_eq_zero.1 h0; subst heq; simp [A₁, mem_ball] at hy; linarith
      have hxy : ‖x - y‖ ≤ 5 / 4 := by linarith [norm_sub_le x y]
      calc (m₀ ^ q₁ / (5 / 4 : ℝ) ^ ((n : ℝ) - γ)) * ‖x‖ ^ (-γ)
          = m₀ ^ q₁ / ((5 / 4 : ℝ) ^ ((n : ℝ) - γ) * ‖x‖ ^ γ) := by
            rw [Real.rpow_neg hx_pos.le]; ring
        _ ≤ u y ^ q₁ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖x‖ ^ γ) :=
            div_le_div₀ (by positivity)
              (Real.rpow_le_rpow hm₀_pos.le (hu_unit y hy0 hy1) hq₁0.le)
              (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hxy_ne) _) (by positivity))
              (mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (norm_nonneg _) hxy hng.le) (Real.rpow_nonneg hx_pos.le γ))
  obtain ⟨x₀, hx₀⟩ := exists_norm_eq hn zero_le_one
  have hx₀0 : x₀ ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  let c₄ := c₃ ^ q₂ / (5 / 4 : ℝ) ^ ((n : ℝ) - γ)
  have hc₄_pos : 0 < c₄ := by positivity
  let s := -γ - q₂ * γ
  have hs_le : s ≤ -(n : ℝ) := by
    have hmul : (n : ℝ) - γ ≤ q₂ * γ := (div_le_iff₀ hγ0).1 hq₂_ge
    dsimp only [s]; linarith
  let B₀ := ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) \ {(0 : EuclideanSpace ℝ (Fin n))}
  have hB₀_meas : MeasurableSet B₀ := measurableSet_ball.diff (measurableSet_singleton 0)
  have htop := lintegral_rpow_ball_eq_top hn (by norm_num : (0 : ℝ) < 1 / 4) hs_le
  have hinf : (∫⁻ y, ENNReal.ofReal (v y ^ q₂ / (‖x₀ - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ γ))) = ⊤ := by
    rw [eq_top_iff]
    calc ⊤ = ENNReal.ofReal c₄ * (∫⁻ y in B₀, ENNReal.ofReal (‖y‖ ^ s)) := by
          rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc₄_pos).ne']
      _ = ∫⁻ y in B₀, ENNReal.ofReal (c₄ * ‖y‖ ^ s) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact setLIntegral_congr_fun hB₀_meas
            fun y _ ↦ (ENNReal.ofReal_mul hc₄_pos.le).symm
      _ ≤ ∫⁻ y in B₀, ENNReal.ofReal (v y ^ q₂ / (‖x₀ - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ γ)) := by
          refine setLIntegral_mono' hB₀_meas fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
          have hy0 : y ≠ 0 := by simpa [B₀] using hy.2
          have hy_lt : ‖y‖ < 1 / 4 := by simpa [B₀, mem_ball] using hy.1
          have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
          have hvy_pos : 0 < v y := hv_pos y hy0
          have hx₀y_ne : x₀ - y ≠ 0 := by
            intro h0; have heq := sub_eq_zero.1 h0; subst heq; linarith
          have hv_pow : c₃ ^ q₂ * ‖y‖ ^ (-(q₂ * γ)) ≤ v y ^ q₂ := by
            calc c₃ ^ q₂ * ‖y‖ ^ (-(q₂ * γ))
                = (c₃ * ‖y‖ ^ (-γ)) ^ q₂ := by
                  rw [Real.mul_rpow hc₃_pos.le (Real.rpow_nonneg hy_pos.le _),
                    ← Real.rpow_mul hy_pos.le, neg_mul, mul_comm γ q₂]
              _ ≤ v y ^ q₂ :=
                  Real.rpow_le_rpow (by positivity) (hv_small y hy0 hy_lt.le) hq₂0.le
          have hx₀y : ‖x₀ - y‖ ≤ 5 / 4 := by linarith [norm_sub_le x₀ y]
          have hsplit_s : ‖y‖ ^ s = ‖y‖ ^ (-(q₂ * γ)) * ‖y‖ ^ (-γ) := by
            dsimp only [s]; rw [show -γ - q₂ * γ = -(q₂ * γ) + -γ by ring, Real.rpow_add hy_pos]
          calc c₄ * ‖y‖ ^ s
              = (c₃ ^ q₂ * ‖y‖ ^ (-(q₂ * γ))) / ((5 / 4 : ℝ) ^ ((n : ℝ) - γ) * ‖y‖ ^ γ) := by
                dsimp only [c₄]; rw [hsplit_s, Real.rpow_neg hy_pos.le γ]; ring
            _ ≤ v y ^ q₂ / (‖x₀ - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ γ) :=
                div_le_div₀ (by positivity) hv_pow
                  (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hx₀y_ne) _) (by positivity))
                  (mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow (norm_nonneg _) hx₀y hng.le)
                    (Real.rpow_nonneg hy_pos.le γ))
      _ ≤ ∫⁻ y, ENNReal.ofReal (v y ^ q₂ / (‖x₀ - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ γ)) :=
          setLIntegral_le_lintegral _ _
  exact (supersol_u_lintegral_lt_top hsup hc₁0 hx₀0).ne hinf

/-- Nonexistence of positive super-solutions in
$L_{\mathrm{loc}}^\infty(\mathbb{R}^n \setminus \{0\})$ for the Herbst-type integral system in
the subcritical regimes $q_1 q_2 < 1$, $q_1 \le \gamma / (n - \gamma)$, or
$q_2 \ge (n - \gamma) / \gamma$. -/
theorem no_pos_supersol_herbst_subcritical {n : ℕ} {γ q₁ q₂ c₁ c₂ : ℝ}
    (hn : 1 ≤ n) (hγ0 : 0 < γ) (hγn : γ < (n : ℝ))
    (hq₁0 : 0 < q₁) (hq₂0 : 0 < q₂) (hc₁0 : 0 < c₁) (hc₂0 : 0 < c₂)
    (hsub : q₁ * q₂ < 1 ∨ q₁ ≤ γ / ((n : ℝ) - γ) ∨ ((n : ℝ) - γ) / γ ≤ q₂)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_loc : MemLocLpTop {(0 : EuclideanSpace ℝ (Fin n))}ᶜ u)
    (hv_loc : MemLocLpTop {(0 : EuclideanSpace ℝ (Fin n))}ᶜ v)
    (hsup : IsHerbstSuperSolution n γ q₁ q₂ c₁ c₂ u v) :
    False := by
  have hng : 0 < (n : ℝ) - γ := sub_pos.2 hγn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rcases hsub with hq12 | hq1_le | hq2_ge
  · obtain ⟨⟨cv, hcv, hcv_lb⟩, ⟨cu, hcu, hcu_lb⟩⟩ :=
      large_norm_initial_bounds hn hγ0 hγn hq₁0 hq₂0 hc₁0 hc₂0 hu_loc hv_loc hsup
    obtain ⟨cu2, hcu2, hcu2_lb⟩ :=
      u_ball_boost_of_v_bound hn hγ0 hγn hq₂0 hc₁0 hcu le_rfl hn_pos hsup hcu_lb
    let a₀ := min ((n : ℝ) - γ) (q₂ * (n : ℝ))
    have ha₀_pos : 0 < a₀ := lt_min hng (mul_pos hq₂0 hn_pos)
    have hind : ∀ k : ℕ, ∃ Ck > 0, ∃ Rk : ℝ, 8 ≤ Rk ∧
        ∀ x : EuclideanSpace ℝ (Fin n), Rk ≤ ‖x‖ → Ck * ‖x‖ ^ (-((q₁ * q₂) ^ k * a₀)) ≤ u x := by
      intro k
      induction k with
      | zero =>
        refine ⟨min cv cu2, lt_min hcv hcu2, 8, le_rfl, fun x hx ↦ ?_⟩
        simp only [pow_zero, one_mul]; dsimp only [a₀]
        rcases le_total ((n : ℝ) - γ) (q₂ * (n : ℝ)) with hle | hle
        · rw [min_eq_left hle]
          exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
            (Real.rpow_nonneg (by linarith) _)).trans (hcv_lb x (by linarith))
        · rw [min_eq_right hle]
          exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
            (Real.rpow_nonneg (by linarith) _)).trans (hcu2_lb x (by linarith))
      | succ k ih =>
        obtain ⟨Ck, hCk, Rk, hRk, hk_lb⟩ := ih
        have hak_pos : 0 < (q₁ * q₂) ^ k * a₀ := mul_pos (pow_pos (mul_pos hq₁0 hq₂0) k) ha₀_pos
        obtain ⟨Bk, hBk, hBk_lb⟩ :=
          v_ball_boost_of_u_bound hn hγn hq₁0 hc₂0 hCk (by linarith) hak_pos hsup hk_lb
        obtain ⟨Ck1, hCk1, hCk1_lb⟩ :=
          u_ball_boost_of_v_bound hn hγ0 hγn hq₂0 hc₁0 hBk (by linarith)
            (mul_pos hq₁0 hak_pos) hsup hBk_lb
        refine ⟨Ck1, hCk1, 2 * (2 * Rk), by linarith, fun x hx ↦ ?_⟩
        rw [show -((q₁ * q₂) ^ (k + 1) * a₀) = -(q₂ * (q₁ * ((q₁ * q₂) ^ k * a₀))) by
          rw [pow_succ']; ring]
        exact hCk1_lb x hx
    have htend : Tendsto (fun k : ℕ ↦ (q₁ * q₂) ^ k * a₀) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hq₁0.le hq₂0.le) hq12).mul_const a₀
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (div_pos hγ0 hq₁0))).exists
    obtain ⟨Ck, hCk, _, _, hk_lb⟩ := hind k
    exact false_of_u_large_rpow_bound hn hγn hq₁0 hc₂0 hCk (((lt_div_iff₀' hq₁0).1 hk).le)
      hsup hk_lb
  · obtain ⟨⟨cv, hcv, hcv_lb⟩, _⟩ :=
      large_norm_initial_bounds hn hγ0 hγn hq₁0 hq₂0 hc₁0 hc₂0 hu_loc hv_loc hsup
    exact false_of_u_large_rpow_bound hn hγn hq₁0 hc₂0 hcv ((le_div_iff₀ hng).1 hq1_le)
      hsup hcv_lb
  · exact false_of_q₂_ge hn hγ0 hγn hq₁0 hq₂0 hc₁0 hc₂0 hq2_ge hv_loc hsup

/-- Necessary exponent bounds $1 \le q_1 q_2$, $\gamma / (n - \gamma) < q_1$, and
$q_2 < (n - \gamma) / \gamma$ for any positive solution in
$L_{\mathrm{loc}}^\infty(\mathbb{R}^n \setminus \{0\})$ of the Herbst-type integral system. -/
theorem pos_herbstSystemSolution_exponent_bounds {n : ℕ} {γ q₁ q₂ : ℝ}
    (hn : 1 ≤ n) (hγ0 : 0 < γ) (hγn : γ < (n : ℝ)) (hq₁0 : 0 < q₁) (hq₂0 : 0 < q₂)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_loc : MemLocLpTop {(0 : EuclideanSpace ℝ (Fin n))}ᶜ u)
    (hv_loc : MemLocLpTop {(0 : EuclideanSpace ℝ (Fin n))}ᶜ v)
    (hsol : IsHerbstSystemSolution n γ q₁ q₂ u v) :
    1 ≤ q₁ * q₂ ∧ γ / ((n : ℝ) - γ) < q₁ ∧ q₂ < ((n : ℝ) - γ) / γ := by
  have hsup := hsol.to_superSolution
  refine ⟨by_contra fun h ↦ no_pos_supersol_herbst_subcritical hn hγ0 hγn hq₁0 hq₂0 zero_lt_one
      zero_lt_one (Or.inl (lt_of_not_ge h)) hu_loc hv_loc hsup,
    by_contra fun h ↦ no_pos_supersol_herbst_subcritical hn hγ0 hγn hq₁0 hq₂0 zero_lt_one
      zero_lt_one (Or.inr (Or.inl (le_of_not_gt h))) hu_loc hv_loc hsup,
    by_contra fun h ↦ no_pos_supersol_herbst_subcritical hn hγ0 hγn hq₁0 hq₂0 zero_lt_one
      zero_lt_one (Or.inr (Or.inr (le_of_not_gt h))) hu_loc hv_loc hsup⟩

/-! ### Part 4: Critical radial power-profile existence (Theorem 1.5(ii)) -/

private lemma single_kernel_lintegral_bounds {n : ℕ} (hn : 1 ≤ n) {γ α : ℝ}
    (hγ0 : 0 < γ) (hγn : γ < (n : ℝ)) (hγα : γ < α) (hαn : α < (n : ℝ)) :
    let e₀ := unitBasis0 n hn
    0 < (∫⁻ z : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖z‖ ^ (-α) / ‖e₀ - z‖ ^ ((n : ℝ) - γ))) ∧
      (∫⁻ z : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖z‖ ^ (-α) / ‖e₀ - z‖ ^ ((n : ℝ) - γ))) < ⊤ := by
  intro e₀
  have := nontrivial_euclidean n hn
  have hng : 0 < (n : ℝ) - γ := sub_pos.2 hγn
  have hα0 : 0 < α := hγ0.trans hγα
  have he₀_norm : ‖e₀‖ = 1 := norm_unitBasis0 hn
  let B₁ := ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)
  let B₂ := ball e₀ (1 / 2)
  let B₃ := (B₁ ∪ B₂)ᶜ
  have hB₃_meas : MeasurableSet B₃ := (isOpen_ball.union isOpen_ball).isClosed_compl.measurableSet
  have hB₃_sub : B₃ ⊆ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 3))ᶜ := by
    intro z hz hmem; apply hz; left
    rw [mem_closedBall, dist_zero_right] at hmem; rw [mem_ball, dist_zero_right]; linarith
  refine ⟨?_, ?_⟩
  · rw [lintegral_pos_iff_support (by fun_prop)]
    have hnull :
        volume ({(0 : EuclideanSpace ℝ (Fin n)), e₀} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
      rw [Set.insert_eq]; exact measure_union_null (measure_singleton 0) (measure_singleton e₀)
    have hsub : ({(0 : EuclideanSpace ℝ (Fin n)), e₀} : Set (EuclideanSpace ℝ (Fin n)))ᶜ ⊆
        Function.support (fun z : EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (‖z‖ ^ (-α) / ‖e₀ - z‖ ^ ((n : ℝ) - γ))) := by
      intro z hz
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
      exact (ENNReal.ofReal_pos.2 (div_pos
        (Real.rpow_pos_of_pos (norm_pos_iff.2 hz.1) _)
        (Real.rpow_pos_of_pos (norm_sub_pos_iff.2 (Ne.symm hz.2)) _))).ne'
    have huniv : 0 < volume (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
      lt_of_lt_of_le (measure_ball_pos volume 0 zero_lt_one) (measure_mono (subset_univ _))
    have hcompl_pos :
        0 < volume ({(0 : EuclideanSpace ℝ (Fin n)), e₀} : Set (EuclideanSpace ℝ (Fin n)))ᶜ := by
      rw [measure_compl (measurableSet_singleton _ |>.insert _) (by simp [hnull]),
        hnull, tsub_zero]
      exact huniv
    exact hcompl_pos.trans_le (measure_mono hsub)
  · have hsplit :
        (∫⁻ z, ENNReal.ofReal (‖z‖ ^ (-α) / ‖e₀ - z‖ ^ ((n : ℝ) - γ))) ≤
          (∫⁻ z in B₁, ENNReal.ofReal (‖z‖ ^ (-α) / ‖e₀ - z‖ ^ ((n : ℝ) - γ))) +
          (∫⁻ z in B₂, ENNReal.ofReal (‖z‖ ^ (-α) / ‖e₀ - z‖ ^ ((n : ℝ) - γ))) +
          (∫⁻ z in B₃, ENNReal.ofReal (‖z‖ ^ (-α) / ‖e₀ - z‖ ^ ((n : ℝ) - γ))) := by
      calc (∫⁻ z, ENNReal.ofReal (‖z‖ ^ (-α) / ‖e₀ - z‖ ^ ((n : ℝ) - γ)))
          = ∫⁻ z in B₁ ∪ B₂ ∪ B₃,
              ENNReal.ofReal (‖z‖ ^ (-α) / ‖e₀ - z‖ ^ ((n : ℝ) - γ)) := by
            rw [Set.union_compl_self, Measure.restrict_univ]
        _ ≤ (∫⁻ z in B₁ ∪ B₂, _) + (∫⁻ z in B₃, _) := lintegral_union_le _ _ _
        _ ≤ (∫⁻ z in B₁, _) + (∫⁻ z in B₂, _) + (∫⁻ z in B₃, _) := by
            gcongr; exact lintegral_union_le _ _ _
    refine lt_of_le_of_lt hsplit (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨?_, ?_⟩, ?_⟩)
    · have hint := TauCeti.integrableOn_norm_rpow_ball (E := EuclideanSpace ℝ (Fin n))
        (mu := volume) (s := -α) (by rw [finrank_euclidean]; linarith) (R := 1 / 2)
      let c := ((1 / 2 : ℝ) ^ ((n : ℝ) - γ))⁻¹
      have hfin := (hint.const_mul c).hasFiniteIntegral
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ mul_nonneg (by positivity)
        (Real.rpow_nonneg (norm_nonneg z) (-α)))] at hfin
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_ball fun z hz ↦
        ENNReal.ofReal_le_ofReal ?_) hfin
      rw [mem_ball, dist_zero_right] at hz
      have hez_lo : 1 / 2 ≤ ‖e₀ - z‖ := by
        have htri : ‖e₀‖ ≤ ‖e₀ - z‖ + ‖z‖ := by
          simpa [sub_add_cancel] using norm_add_le (e₀ - z) z
        linarith
      calc ‖z‖ ^ (-α) / ‖e₀ - z‖ ^ ((n : ℝ) - γ)
          ≤ ‖z‖ ^ (-α) / (1 / 2 : ℝ) ^ ((n : ℝ) - γ) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg (norm_nonneg z) _) (by positivity)
              (Real.rpow_le_rpow (by positivity) hez_lo hng.le)
        _ = c * ‖z‖ ^ (-α) := by dsimp only [c]; ring
    · have hint := TauCeti.integrableOn_norm_sub_rpow_ball (E := EuclideanSpace ℝ (Fin n))
        (mu := volume) (s := -((n : ℝ) - γ)) (by rw [finrank_euclidean]; linarith) e₀ (R := 1 / 2)
      let c := (1 / 2 : ℝ) ^ (-α)
      have hfin := (hint.const_mul c).hasFiniteIntegral
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ mul_nonneg (by positivity)
        (Real.rpow_nonneg (norm_nonneg _) _))] at hfin
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_ball fun z hz ↦
        ENNReal.ofReal_le_ofReal ?_) hfin
      rw [mem_ball, dist_eq_norm, norm_sub_rev] at hz
      have hz_lo : 1 / 2 ≤ ‖z‖ := by
        have htri : ‖e₀‖ ≤ ‖e₀ - z‖ + ‖z‖ := by
          simpa [sub_add_cancel] using norm_add_le (e₀ - z) z
        linarith
      calc ‖z‖ ^ (-α) / ‖e₀ - z‖ ^ ((n : ℝ) - γ)
          = ‖z‖ ^ (-α) * ‖e₀ - z‖ ^ (-((n : ℝ) - γ)) := by
            rw [div_eq_mul_inv, Real.rpow_neg (norm_nonneg (e₀ - z))]
        _ ≤ c * ‖e₀ - z‖ ^ (-((n : ℝ) - γ)) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos (by positivity) hz_lo (by linarith))
              (Real.rpow_nonneg (norm_nonneg _) _)
    · have hint := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
        (E := EuclideanSpace ℝ (Fin n)) (mu := volume) (s := -α - ((n : ℝ) - γ))
        (by norm_num : (0 : ℝ) < 1 / 3)).2 (by rw [finrank_euclidean]; linarith)
      let c := (3 : ℝ) ^ ((n : ℝ) - γ)
      have hfin := (hint.const_mul c).hasFiniteIntegral
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ mul_nonneg (by positivity)
        (Real.rpow_nonneg (norm_nonneg z) _))] at hfin
      calc (∫⁻ z in B₃, ENNReal.ofReal (‖z‖ ^ (-α) / ‖e₀ - z‖ ^ ((n : ℝ) - γ)))
          ≤ ∫⁻ z in B₃, ENNReal.ofReal (c * ‖z‖ ^ (-α - ((n : ℝ) - γ))) := by
            refine setLIntegral_mono' hB₃_meas fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
            have hz1 : 1 / 2 ≤ ‖z‖ := by
              have hnot : ¬ ‖z‖ < 1 / 2 := by simpa [B₁, mem_ball] using fun h ↦ hz (Or.inl h)
              linarith
            have hez1 : 1 / 2 ≤ ‖e₀ - z‖ := by
              have hnot : ¬ ‖e₀ - z‖ < 1 / 2 := by
                simpa [B₂, mem_ball, dist_eq_norm, norm_sub_rev] using fun h ↦ hz (Or.inr h)
              linarith
            have hz_pos : 0 < ‖z‖ := by linarith
            have hez_pos : 0 < ‖e₀ - z‖ := by linarith
            have htri : ‖z‖ ≤ ‖e₀‖ + ‖e₀ - z‖ := by
              calc ‖z‖ = ‖e₀ - (e₀ - z)‖ := by rw [sub_sub_cancel]
                _ ≤ ‖e₀‖ + ‖e₀ - z‖ := norm_sub_le e₀ (e₀ - z)
            have hrat : ‖z‖ ≤ 3 * ‖e₀ - z‖ := by linarith
            have hpow_rat : ‖z‖ ^ ((n : ℝ) - γ) ≤ c * ‖e₀ - z‖ ^ ((n : ℝ) - γ) := by
              dsimp only [c]; rw [← Real.mul_rpow (by positivity) hez_pos.le]
              exact Real.rpow_le_rpow hz_pos.le hrat hng.le
            calc ‖z‖ ^ (-α) / ‖e₀ - z‖ ^ ((n : ℝ) - γ)
                ≤ ‖z‖ ^ (-α) / (c⁻¹ * ‖z‖ ^ ((n : ℝ) - γ)) := by
                  refine div_le_div_of_nonneg_left (Real.rpow_nonneg hz_pos.le _)
                    (by positivity) ?_
                  rw [inv_mul_le_iff₀ (by positivity)]; exact hpow_rat
              _ = c * ‖z‖ ^ (-α - ((n : ℝ) - γ)) := by
                  rw [Real.rpow_sub hz_pos (-α) ((n : ℝ) - γ), div_eq_mul_inv, div_eq_mul_inv,
                    mul_inv, inv_inv]; ring
        _ ≤ ∫⁻ z in (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 3))ᶜ,
              ENNReal.ofReal (c * ‖z‖ ^ (-α - ((n : ℝ) - γ))) := lintegral_mono_set hB₃_sub
        _ < ⊤ := hfin

private lemma critical_kernel_lintegral_bounds {n : ℕ} (hn : 1 ≤ n) {γ σ₁ σ₂ : ℝ}
    (hγ0 : 0 < γ) (hγn : γ < (n : ℝ))
    (hσ₁_pos : 0 < σ₁) (hσ₁_hi : σ₁ < (n : ℝ) - γ)
    (hσ₂_lo : γ < σ₂) (hσ₂_hi : σ₂ < (n : ℝ)) :
    let e₀ := unitBasis0 n hn
    (0 < (∫⁻ z : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖z‖ ^ (-σ₁) / (‖e₀ - z‖ ^ ((n : ℝ) - γ) * ‖z‖ ^ γ))) ∧
      (∫⁻ z : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖z‖ ^ (-σ₁) / (‖e₀ - z‖ ^ ((n : ℝ) - γ) * ‖z‖ ^ γ))) < ⊤) ∧
    (0 < (∫⁻ z : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖z‖ ^ (-σ₂) / ‖e₀ - z‖ ^ ((n : ℝ) - γ))) ∧
      (∫⁻ z : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖z‖ ^ (-σ₂) / ‖e₀ - z‖ ^ ((n : ℝ) - γ))) < ⊤) := by
  intro e₀
  have := nontrivial_euclidean n hn
  have hae :
      (∫⁻ z : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖z‖ ^ (-σ₁) / (‖e₀ - z‖ ^ ((n : ℝ) - γ) * ‖z‖ ^ γ))) =
      (∫⁻ z : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖z‖ ^ (-(σ₁ + γ)) / ‖e₀ - z‖ ^ ((n : ℝ) - γ))) := by
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))]
      with z hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz
    congr 1; rw [neg_add, Real.rpow_add hz_pos, Real.rpow_neg hz_pos.le γ]; ring
  rw [hae]
  exact ⟨single_kernel_lintegral_bounds hn hγ0 hγn (by linarith) (by linarith),
    single_kernel_lintegral_bounds hn hγ0 hγn hσ₂_lo hσ₂_hi⟩

private lemma single_kernel_scaling_rotation {n : ℕ} (hn : 1 ≤ n) {γ α : ℝ}
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) :
    let e₀ := unitBasis0 n hn
    (∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖y‖ ^ (-α) / ‖x - y‖ ^ ((n : ℝ) - γ))) =
      ENNReal.ofReal (‖x‖ ^ (γ - α)) * (∫⁻ z : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖z‖ ^ (-α) / ‖e₀ - z‖ ^ ((n : ℝ) - γ))) := by
  intro e₀
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  let ux : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
  have hux_norm : ‖ux‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  obtain ⟨T, hTe⟩ := exists_linearIsometryEquiv_map_eq ((norm_unitBasis0 hn).trans hux_norm.symm)
  have hx_eq : x = ‖x‖ • ux := by
    dsimp only [ux]; rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
  rw [lintegral_smul_euclidean hx_pos (by fun_prop)]
  have hrot :
      (∫⁻ w, ENNReal.ofReal (‖‖x‖ • w‖ ^ (-α) / ‖x - ‖x‖ • w‖ ^ ((n : ℝ) - γ))) =
      ENNReal.ofReal (‖x‖ ^ (-α - ((n : ℝ) - γ))) *
        (∫⁻ z, ENNReal.ofReal (‖z‖ ^ (-α) / ‖e₀ - z‖ ^ ((n : ℝ) - γ))) := by
    have hscale :
        (fun w : EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (‖‖x‖ • w‖ ^ (-α) / ‖x - ‖x‖ • w‖ ^ ((n : ℝ) - γ))) =
        (fun w : EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (‖x‖ ^ (-α - ((n : ℝ) - γ))) *
            ENNReal.ofReal (‖w‖ ^ (-α) / ‖ux - w‖ ^ ((n : ℝ) - γ))) := by
      funext w
      have h1 : ‖‖x‖ • w‖ = ‖x‖ * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hx_pos.le]
      have h2 : ‖x - ‖x‖ • w‖ = ‖x‖ * ‖ux - w‖ := by
        have hsub : x - ‖x‖ • w = ‖x‖ • (ux - w) := by rw [smul_sub, ← hx_eq]
        rw [hsub, norm_smul, Real.norm_of_nonneg hx_pos.le]
      rw [h1, h2, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow hx_pos.le (norm_nonneg w), Real.mul_rpow hx_pos.le (norm_nonneg _),
        Real.rpow_sub hx_pos (-α) ((n : ℝ) - γ)]; ring
    rw [hscale, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    rw [← T.measurePreserving.lintegral_comp_emb T.toMeasurableEquiv.measurableEmbedding]
    refine lintegral_congr fun z ↦ ?_
    have hTez : ‖ux - T z‖ = ‖e₀ - z‖ := by rw [← hTe, ← map_sub, T.norm_map]
    simp only [T.norm_map, hTez]
  rw [hrot, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hx_pos]
  congr 3; ring

private lemma radial_power_exact_lintegrals {n : ℕ} (hn : 1 ≤ n) {γ q₁ q₂ σ₁ σ₂ : ℝ}
    (hq12 : q₁ * q₂ = 1) (hσ₂_def : σ₂ = q₁ * σ₁)
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) :
    let e₀ := unitBasis0 n hn
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ (-σ₁)
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ (-σ₂)
    (∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (v y ^ q₂ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ γ))) =
      ENNReal.ofReal (u x) * (∫⁻ z : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖z‖ ^ (-σ₁) / (‖e₀ - z‖ ^ ((n : ℝ) - γ) * ‖z‖ ^ γ))) ∧
    (∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (u y ^ q₁ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖x‖ ^ γ))) =
      ENNReal.ofReal (v x) * (∫⁻ z : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖z‖ ^ (-σ₂) / ‖e₀ - z‖ ^ ((n : ℝ) - γ))) := by
  intro e₀ u v
  have := nontrivial_euclidean n hn
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hq2σ2 : q₂ * σ₂ = σ₁ := by
    rw [hσ₂_def, ← mul_assoc, mul_comm q₂ q₁, hq12, one_mul]
  refine ⟨?_, ?_⟩
  · have hcongr1 :
        (∫⁻ y, ENNReal.ofReal (v y ^ q₂ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ γ))) =
        (∫⁻ y, ENNReal.ofReal (‖y‖ ^ (-(σ₁ + γ)) / ‖x - y‖ ^ ((n : ℝ) - γ))) := by
      refine lintegral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))]
        with y hy
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
      congr 1; dsimp only [v]
      rw [← Real.rpow_mul hy_pos.le, neg_mul, mul_comm σ₂ q₂, hq2σ2, neg_add,
        Real.rpow_add hy_pos, Real.rpow_neg hy_pos.le γ]; ring
    have hcongr2 :
        (∫⁻ z : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (‖z‖ ^ (-σ₁) / (‖e₀ - z‖ ^ ((n : ℝ) - γ) * ‖z‖ ^ γ))) =
        (∫⁻ z : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (‖z‖ ^ (-(σ₁ + γ)) / ‖e₀ - z‖ ^ ((n : ℝ) - γ))) := by
      refine lintegral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))]
        with z hz
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz
      congr 1; rw [neg_add, Real.rpow_add hz_pos, Real.rpow_neg hz_pos.le γ]; ring
    rw [hcongr1, hcongr2, single_kernel_scaling_rotation hn x hx]
    congr 2; dsimp only [u]; congr 1; ring
  · have hcongr :
        (∫⁻ y, ENNReal.ofReal (u y ^ q₁ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖x‖ ^ γ))) =
        ENNReal.ofReal (‖x‖ ^ (-γ)) * (∫⁻ y,
          ENNReal.ofReal (‖y‖ ^ (-σ₂) / ‖x - y‖ ^ ((n : ℝ) - γ))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))]
        with y hy
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [u]
      rw [← Real.rpow_mul hy_pos.le, neg_mul, mul_comm σ₁ q₁, ← hσ₂_def, Real.rpow_neg hx_pos.le]
      ring
    rw [hcongr, single_kernel_scaling_rotation hn x hx, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hx_pos]
    congr 2; dsimp only [v]; congr 1; ring

/-- Existence of positive radially symmetric, radially decreasing power profiles in
$L_{\mathrm{loc}}^\infty(\mathbb{R}^n \setminus \{0\})$ that are simultaneously super-solutions
and lower solutions of the Herbst-type integral system in the critical regime $q_1 q_2 = 1$
with $q_1 > \gamma / (n - \gamma)$ (equivalently $q_2 < (n - \gamma) / \gamma$). -/
theorem exists_radial_supersol_and_subsol_herbst_critical {n : ℕ} {γ q₁ q₂ : ℝ}
    (hn : 1 ≤ n) (hγ0 : 0 < γ) (hγn : γ < (n : ℝ)) (hq₁0 : 0 < q₁) (hq12 : q₁ * q₂ = 1)
    (hexp : γ / ((n : ℝ) - γ) < q₁ ∨ q₂ < ((n : ℝ) - γ) / γ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ u v : EuclideanSpace ℝ (Fin n) → ℝ,
      MemLocLpTop {(0 : EuclideanSpace ℝ (Fin n))}ᶜ u ∧
      MemLocLpTop {(0 : EuclideanSpace ℝ (Fin n))}ᶜ v ∧
      IsRadiallySymmetric u ∧ IsRadiallySymmetric v ∧
      IsRadiallyDecreasingOn {(0 : EuclideanSpace ℝ (Fin n))}ᶜ u ∧
      IsRadiallyDecreasingOn {(0 : EuclideanSpace ℝ (Fin n))}ᶜ v ∧
      IsHerbstSuperSolution n γ q₁ q₂ c₁ c₂ u v ∧
      IsHerbstSubSolution n γ q₁ q₂ c₁ c₂ u v := by
  have hng : 0 < (n : ℝ) - γ := sub_pos.2 hγn
  have hq1_gt : γ / ((n : ℝ) - γ) < q₁ := by
    rcases hexp with h1 | h2
    · exact h1
    · have h1 : q₂ * γ < (n : ℝ) - γ := (lt_div_iff₀ hγ0).1 h2
      rw [div_lt_iff₀ hng]; have hmul := mul_lt_mul_of_pos_left h1 hq₁0
      rw [← mul_assoc, hq12, one_mul] at hmul; linarith
  let lo := γ / q₁
  let hi := min ((n : ℝ) / q₁) ((n : ℝ) - γ)
  have hlo_hi : lo < hi := by
    refine lt_min (div_lt_div_of_pos_right hγn hq₁0) ?_
    rw [div_lt_iff₀ hq₁0]; have h1 := (div_lt_iff₀ hng).1 hq1_gt; linarith
  let σ₁ := (lo + hi) / 2
  let σ₂ := q₁ * σ₁
  have hσ₁_lo : γ / q₁ < σ₁ := by dsimp only [σ₁, lo]; linarith
  have hσ_lt_hi : σ₁ < hi := by dsimp only [σ₁]; linarith
  have hσ₁_hi1 : σ₁ < (n : ℝ) / q₁ := hσ_lt_hi.trans_le (min_le_left _ _)
  have hσ₁_hi2 : σ₁ < (n : ℝ) - γ := hσ_lt_hi.trans_le (min_le_right _ _)
  have hσ₁_pos : 0 < σ₁ := (div_pos hγ0 hq₁0).trans hσ₁_lo
  have hσ₂_lo : γ < σ₂ := (div_lt_iff₀' hq₁0).1 hσ₁_lo
  have hσ₂_hi : σ₂ < (n : ℝ) := (lt_div_iff₀' hq₁0).1 hσ₁_hi1
  obtain ⟨⟨hA₂_pos, hA₂_top⟩, ⟨hA₁_pos, hA₁_top⟩⟩ :=
    critical_kernel_lintegral_bounds hn hγ0 hγn hσ₁_pos hσ₁_hi2 hσ₂_lo hσ₂_hi
  let e₀ := unitBasis0 n hn
  let A₂ := (∫⁻ z : EuclideanSpace ℝ (Fin n),
    ENNReal.ofReal (‖z‖ ^ (-σ₁) / (‖e₀ - z‖ ^ ((n : ℝ) - γ) * ‖z‖ ^ γ))).toReal
  let A₁ := (∫⁻ z : EuclideanSpace ℝ (Fin n),
    ENNReal.ofReal (‖z‖ ^ (-σ₂) / ‖e₀ - z‖ ^ ((n : ℝ) - γ))).toReal
  have hA₂_real_pos : 0 < A₂ := ENNReal.toReal_pos hA₂_pos.ne' hA₂_top.ne
  have hA₁_real_pos : 0 < A₁ := ENNReal.toReal_pos hA₁_pos.ne' hA₁_top.ne
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ (-σ₁)
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ (-σ₂)
  refine ⟨A₂⁻¹, A₁⁻¹, inv_pos.2 hA₂_real_pos, inv_pos.2 hA₁_real_pos, u, v, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact MemLocLpTop.of_continuousOn
      (continuous_norm.continuousOn.rpow_const fun x hx ↦ Or.inl (norm_ne_zero_iff.2 hx))
  · exact MemLocLpTop.of_continuousOn
      (continuous_norm.continuousOn.rpow_const fun x hx ↦ Or.inl (norm_ne_zero_iff.2 hx))
  · rw [isRadiallySymmetric_iff]; intro x y hxy; dsimp only [u]; rw [hxy]
  · rw [isRadiallySymmetric_iff]; intro x y hxy; dsimp only [v]; rw [hxy]
  · rw [isRadiallyDecreasingOn_iff]
    exact fun x hx _ _ hxy ↦ Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 hx) hxy (by linarith)
  · rw [isRadiallyDecreasingOn_iff]
    exact fun x hx _ _ hxy ↦ Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 hx) hxy (by linarith)
  · rw [isHerbstSuperSolution_def]
    refine ⟨fun x hx ↦ Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _,
      fun x hx ↦ Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨heq2, _⟩ := radial_power_exact_lintegrals hn hq12 rfl x hx
      have hux_pos : 0 < u x := Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _
      rw [heq2, ← ENNReal.ofReal_toReal hA₂_top.ne, ← ENNReal.ofReal_mul hux_pos.le,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hA₂_real_pos.le)]
      exact ENNReal.ofReal_le_ofReal (by
        rw [mul_comm (u x) A₂, ← mul_assoc, inv_mul_cancel₀ hA₂_real_pos.ne', one_mul])
    · obtain ⟨_, heq1⟩ := radial_power_exact_lintegrals hn hq12 rfl x hx
      have hvx_pos : 0 < v x := Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _
      rw [heq1, ← ENNReal.ofReal_toReal hA₁_top.ne, ← ENNReal.ofReal_mul hvx_pos.le,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hA₁_real_pos.le)]
      exact ENNReal.ofReal_le_ofReal (by
        rw [mul_comm (v x) A₁, ← mul_assoc, inv_mul_cancel₀ hA₁_real_pos.ne', one_mul])
  · rw [isHerbstSubSolution_def]
    refine ⟨fun x hx ↦ Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _,
      fun x hx ↦ Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨heq2, _⟩ := radial_power_exact_lintegrals hn hq12 rfl x hx
      have hux_pos : 0 < u x := Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _
      have heq : ENNReal.ofReal (u x * A₂) =
          ∫⁻ y, ENNReal.ofReal (v y ^ q₂ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖y‖ ^ γ)) := by
        rw [heq2, ← ENNReal.ofReal_toReal hA₂_top.ne, ENNReal.ofReal_mul hux_pos.le]
      obtain ⟨hint, hval⟩ := (ofReal_eq_lintegral_ofReal_iff_integrable
        (mul_nonneg hux_pos.le hA₂_real_pos.le) (by fun_prop)
        (ae_of_all _ fun y ↦ div_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg y) _) _)
          (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.rpow_nonneg (norm_nonneg y) _)))).1 heq
      refine ⟨hint, ?_⟩
      rw [← hval, mul_comm (u x) A₂, ← mul_assoc, inv_mul_cancel₀ hA₂_real_pos.ne', one_mul]
    · obtain ⟨_, heq1⟩ := radial_power_exact_lintegrals hn hq12 rfl x hx
      have hvx_pos : 0 < v x := Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _
      have heq : ENNReal.ofReal (v x * A₁) =
          ∫⁻ y, ENNReal.ofReal (u y ^ q₁ / (‖x - y‖ ^ ((n : ℝ) - γ) * ‖x‖ ^ γ)) := by
        rw [heq1, ← ENNReal.ofReal_toReal hA₁_top.ne, ENNReal.ofReal_mul hvx_pos.le]
      obtain ⟨hint, hval⟩ := (ofReal_eq_lintegral_ofReal_iff_integrable
        (mul_nonneg hvx_pos.le hA₁_real_pos.le) (by fun_prop)
        (ae_of_all _ fun y ↦ div_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg y) _) _)
          (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.rpow_nonneg (norm_nonneg x) _)))).1 heq
      refine ⟨hint, ?_⟩
      rw [← hval, mul_comm (v x) A₁, ← mul_assoc, inv_mul_cancel₀ hA₁_real_pos.ne', one_mul]

/-- Concrete non-vacuity witness on $(n = 3, \gamma = 1, q_1 = 1, q_2 = 1)$ confirming joint
inhabitation of positive radially symmetric, radially decreasing super-solutions and lower
solutions in $L_{\mathrm{loc}}^\infty(\mathbb{R}^3 \setminus \{0\})$. -/
theorem exists_radial_supersol_and_subsol_herbst_critical_witness_dim3 :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ u v : EuclideanSpace ℝ (Fin 3) → ℝ,
      MemLocLpTop {(0 : EuclideanSpace ℝ (Fin 3))}ᶜ u ∧
      MemLocLpTop {(0 : EuclideanSpace ℝ (Fin 3))}ᶜ v ∧
      IsRadiallySymmetric u ∧ IsRadiallySymmetric v ∧
      IsRadiallyDecreasingOn {(0 : EuclideanSpace ℝ (Fin 3))}ᶜ u ∧
      IsRadiallyDecreasingOn {(0 : EuclideanSpace ℝ (Fin 3))}ᶜ v ∧
      IsHerbstSuperSolution 3 1 1 1 c₁ c₂ u v ∧
      IsHerbstSubSolution 3 1 1 1 c₁ c₂ u v :=
  exists_radial_supersol_and_subsol_herbst_critical
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))

end Papers.arxiv_2607_05928

end
